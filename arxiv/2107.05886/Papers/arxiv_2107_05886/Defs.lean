module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Atserias, Víctor Dalmau, "Promise
   Constraint Satisfaction and Width", arXiv:2107.05886, https://arxiv.org/abs/2107.05886.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Polymorphism
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.ModelTheory.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Promise Constraint Satisfaction and Width

Core relational-structure, homomorphism, polymorphism-minion, local-consistency (`k`-strategy),
Sherali-Adams relaxation, and Boolean PCSP template definitions for the formalization of
Albert Atserias and Víctor Dalmau, *Promise Constraint Satisfaction and Width*
(`arXiv:2107.05886`, Sections 2–3).

## Main definitions

* `RelSignature`, `RelStructure`: finite relational signatures and structures, with bridges to
  `SimpleGraph` (`RelStructure.ofSimpleGraph`, `completeGraphStruct`) and `FirstOrder.Language`
  (`RelStructure.ofFirstOrder`).
* `Hom`, `HasHom`, `Substructure`, `RelStructure.induce`, `RelStructure.pow`, `prodRel`,
  `binaryProj`, `relComp`, `structBinaryProjs`, `RelStructure.IsReflexive`.
* `IsPartialHom`, `IsKStrategy`, `KConsistent`, `HasWidth`, `HasBoundedWidth`,
  `HasSublinearWidth`: local consistency (`k`-strategies) and width classes for PCSP templates.
* `Minion`, `MinionHom`, `IsPCSPPolymorphism`, `polMinion`, `freeStructure`, `IsWNU`,
  `IsMajority`: polymorphism minions, free structures, and WNU/majority operations.
* `IsSASolution`, `SAFeasible`, `HasSAWidth`, `HasBoundedSAWidth`: the Sherali-Adams LP hierarchy
  relaxations for PCSPs.
* `exactlyStruct`, `naeStruct`: the Boolean templates `s-IN-r-SAT` and `r-NAE-SAT`.
-/

public section

namespace Papers.arxiv_2107_05886

open Filter Topology

/-! ### Relational Signatures and Structures -/

/-- A finite relational signature: a finite type of relation symbols with non-negative arities. -/
structure RelSignature where
  /-- The type of relation symbols. -/
  Sym : Type
  /-- Finiteness of the set of relation symbols. -/
  fintypeSym : Fintype Sym
  /-- The arity of each relation symbol. -/
  arity : Sym → ℕ

attribute [instance] RelSignature.fintypeSym

/-- A signature with a single relation symbol of arity `r`. -/
abbrev singleRelSig (r : ℕ) : RelSignature where
  Sym := Unit
  fintypeSym := inferInstance
  arity := fun _ ↦ r

/-- The signature of graphs and digraphs: a single binary relation symbol. -/
abbrev graphSig : RelSignature := singleRelSig 2

/-- A relational structure over signature `σ` with domain `A`. -/
@[ext]
structure RelStructure (σ : RelSignature) (A : Type*) where
  /-- The interpretation of each relation symbol as a set of tuples. -/
  rel : ∀ R : σ.Sym, Set (Fin (σ.arity R) → A)

/-- Build a structure over `singleRelSig r` from a single `r`-ary relation `R`. -/
@[expose, simps]
def RelStructure.ofSingleRel {r : ℕ} {A : Type*} (R : Set (Fin r → A)) :
    RelStructure (singleRelSig r) A where
  rel := fun _ ↦ R

/-- View a Mathlib `SimpleGraph` as a relational structure with a single binary relation. -/
@[expose, simps]
def RelStructure.ofSimpleGraph {V : Type*} (G : SimpleGraph V) : RelStructure graphSig V where
  rel := fun _ ↦ {t : Fin 2 → V | G.Adj (t 0) (t 1)}

/-- The complete graph `K_p` on `Fin p` as a relational structure. -/
@[expose] def completeGraphStruct (p : ℕ) : RelStructure graphSig (Fin p) :=
  RelStructure.ofSimpleGraph (⊤ : SimpleGraph (Fin p))

/-- Membership in the edge relation of `K_p`: the two coordinates are distinct. -/
@[simp]
theorem mem_completeGraphStruct_rel {p : ℕ} {t : Fin 2 → Fin p} :
    t ∈ (completeGraphStruct p).rel () ↔ t 0 ≠ t 1 := by
  change (⊤ : SimpleGraph (Fin p)).Adj (t 0) (t 1) ↔ t 0 ≠ t 1
  simp

/-- The relational signature associated to a first-order language with finitely many relation
symbols. -/
@[expose] def firstOrderSig (L : FirstOrder.Language) [Fintype (Σ r, L.Relations r)] :
    RelSignature where
  Sym := Σ r, L.Relations r
  fintypeSym := inferInstance
  arity := fun p ↦ p.1

/-- View a Mathlib `FirstOrder.Language.Structure` as a `RelStructure`. -/
@[expose, simps]
def RelStructure.ofFirstOrder (L : FirstOrder.Language) [Fintype (Σ r, L.Relations r)]
    (A : Type*) [L.Structure A] : RelStructure (firstOrderSig L) A where
  rel := fun p ↦ {t | FirstOrder.Language.Structure.RelMap p.2 t}

/-! ### Homomorphisms -/

/-- A homomorphism between `σ`-structures. -/
@[ext]
structure Hom {σ : RelSignature} {A B : Type*}
    (SA : RelStructure σ A) (SB : RelStructure σ B) where
  /-- Underlying function between domains. -/
  toFun : A → B
  /-- Preservation of every relation in the signature. -/
  map_rel : ∀ (R : σ.Sym) (t : Fin (σ.arity R) → A), t ∈ SA.rel R → (toFun ∘ t) ∈ SB.rel R

instance {σ : RelSignature} {A B : Type*} {SA : RelStructure σ A} {SB : RelStructure σ B} :
    FunLike (Hom SA SB) A B where
  coe := Hom.toFun
  coe_injective := fun _ _ h ↦ Hom.ext h

/-- The identity homomorphism on a relational structure. -/
@[expose, simps]
def Hom.id {σ : RelSignature} {A : Type*} (SA : RelStructure σ A) : Hom SA SA where
  toFun := _root_.id
  map_rel := fun _ _ ht ↦ ht

/-- Composition of relational structure homomorphisms. -/
@[expose, simps]
def Hom.comp {σ : RelSignature} {A B C : Type*}
    {SA : RelStructure σ A} {SB : RelStructure σ B} {SC : RelStructure σ C}
    (g : Hom SB SC) (f : Hom SA SB) : Hom SA SC where
  toFun := g.toFun ∘ f.toFun
  map_rel := fun R t ht ↦ g.map_rel R (f.toFun ∘ t) (f.map_rel R t ht)

/-- Existence of a homomorphism `SA → SB`. -/
@[expose] def HasHom {σ : RelSignature} {A B : Type*}
    (SA : RelStructure σ A) (SB : RelStructure σ B) : Prop :=
  Nonempty (Hom SA SB)

theorem HasHom.refl {σ : RelSignature} {A : Type*} (SA : RelStructure σ A) : HasHom SA SA :=
  ⟨Hom.id SA⟩

theorem HasHom.trans {σ : RelSignature} {A B C : Type*}
    {SA : RelStructure σ A} {SB : RelStructure σ B} {SC : RelStructure σ C}
    (h₁ : HasHom SA SB) (h₂ : HasHom SB SC) : HasHom SA SC :=
  let ⟨f⟩ := h₁
  let ⟨g⟩ := h₂
  ⟨g.comp f⟩

/-- Homomorphisms from a simple graph to `K_q` correspond bijectively to proper `q`-colorings. -/
def homCompleteGraphEquivColoring {V : Type*} (G : SimpleGraph V) (q : ℕ) :
    Hom (RelStructure.ofSimpleGraph G) (completeGraphStruct q) ≃ G.Coloring (Fin q) where
  toFun h := SimpleGraph.Coloring.mk h.toFun fun {u v} huv ↦ by
    have ht : ![u, v] ∈ (RelStructure.ofSimpleGraph G).rel () := by
      change G.Adj u v
      exact huv
    have hrel := h.map_rel () ![u, v] ht
    rw [mem_completeGraphStruct_rel] at hrel
    exact hrel
  invFun c :=
    { toFun := c
      map_rel := fun ⟨⟩ t ht ↦ by
        change G.Adj (t 0) (t 1) at ht
        rw [mem_completeGraphStruct_rel]
        exact c.valid ht }
  left_inv h := by ext x; rfl
  right_inv c := by ext x; rfl

/-- A simple graph admits a homomorphism to `K_q` iff it is `q`-colorable. -/
theorem hasHom_completeGraph_iff_colorable {V : Type*} (G : SimpleGraph V) (q : ℕ) :
    HasHom (RelStructure.ofSimpleGraph G) (completeGraphStruct q) ↔ G.Colorable q := by
  constructor
  · rintro ⟨h⟩
    exact ⟨homCompleteGraphEquivColoring G q h⟩
  · rintro ⟨c⟩
    exact ⟨(homCompleteGraphEquivColoring G q).symm c⟩

/-- An order-preserving inclusion `K_p → K_q` whenever `p ≤ q`. -/
def completeGraphHomOfLe {p q : ℕ} (hpq : p ≤ q) :
    Hom (completeGraphStruct p) (completeGraphStruct q) where
  toFun := Fin.castLE hpq
  map_rel := fun ⟨⟩ t ht ↦ by
    rw [mem_completeGraphStruct_rel] at ht ⊢
    intro h
    exact ht (Fin.castLE_injective hpq h)

/-- `K_p → K_q` whenever `p ≤ q`. -/
theorem completeGraph_hasHom_of_le {p q : ℕ} (hpq : p ≤ q) :
    HasHom (completeGraphStruct p) (completeGraphStruct q) :=
  ⟨completeGraphHomOfLe hpq⟩

/-! ### Substructures, Induced Substructures, Powers, Products, and Binary Projections -/

/-- The substructure of `SA` induced by a subset `X ⊆ A`. -/
@[expose, simps]
def RelStructure.induce {σ : RelSignature} {A : Type*}
    (SA : RelStructure σ A) (X : Set A) : RelStructure σ X where
  rel := fun R ↦ {t | (Subtype.val ∘ t) ∈ SA.rel R}

/-- A (not necessarily induced) substructure `J` of a relational structure `SA`. -/
@[ext]
structure Substructure {σ : RelSignature} {A : Type*} (SA : RelStructure σ A) where
  /-- Domain subset `J ⊆ A`. -/
  dom : Set A
  /-- Relations `R^J ⊆ R^{SA}` supported on `dom`. -/
  rel : ∀ R : σ.Sym, Set (Fin (σ.arity R) → A)
  /-- Each relation is a subset of the ambient relation. -/
  rel_subset : ∀ R : σ.Sym, rel R ⊆ SA.rel R
  /-- Every coordinate of every tuple in `rel R` lies in `dom`. -/
  rel_mem_dom : ∀ (R : σ.Sym) (t : Fin (σ.arity R) → A), t ∈ rel R → ∀ i, t i ∈ dom

/-- View a substructure `J` of `SA` as a `RelStructure` on the subtype `J.dom`. -/
@[expose, simps]
def Substructure.toRelStructure {σ : RelSignature} {A : Type*} {SA : RelStructure σ A}
    (J : Substructure SA) : RelStructure σ J.dom where
  rel := fun R ↦ {t | (Subtype.val ∘ t) ∈ J.rel R}

/-- Restrict a substructure `J` to the subset `X ⊆ A`, keeping tuples whose coordinates lie in
`X`. -/
@[expose, simps]
def Substructure.restrictDom {σ : RelSignature} {A : Type*} {SA : RelStructure σ A}
    (J : Substructure SA) (X : Set A) : Substructure SA where
  dom := J.dom ∩ X
  rel := fun R ↦ {t ∈ J.rel R | ∀ i, t i ∈ X}
  rel_subset := fun R _ ht ↦ J.rel_subset R ht.1
  rel_mem_dom := fun R t ht i ↦ ⟨J.rel_mem_dom R t ht.1 i, ht.2 i⟩

/-- Union of two substructures of `SA`. -/
@[expose, simps]
def Substructure.union {σ : RelSignature} {A : Type*} {SA : RelStructure σ A}
    (J₁ J₂ : Substructure SA) : Substructure SA where
  dom := J₁.dom ∪ J₂.dom
  rel := fun R ↦ J₁.rel R ∪ J₂.rel R
  rel_subset := fun R _ ht ↦ ht.elim (fun h ↦ J₁.rel_subset R h) (fun h ↦ J₂.rel_subset R h)
  rel_mem_dom := fun R t ht i ↦
    ht.elim (fun h ↦ Or.inl (J₁.rel_mem_dom R t h i)) (fun h ↦ Or.inr (J₂.rel_mem_dom R t h i))

/-- Finite indexed union of substructures of `SA`. -/
@[expose, simps]
def Substructure.iUnion {σ : RelSignature} {A ι : Type*} {SA : RelStructure σ A}
    (J : ι → Substructure SA) : Substructure SA where
  dom := ⋃ a, (J a).dom
  rel := fun R ↦ ⋃ a, (J a).rel R
  rel_subset := fun R _ ht ↦ by
    rcases Set.mem_iUnion.mp ht with ⟨a, ha⟩
    exact (J a).rel_subset R ha
  rel_mem_dom := fun R t ht i ↦ by
    rcases Set.mem_iUnion.mp ht with ⟨a, ha⟩
    exact Set.mem_iUnion.mpr ⟨a, (J a).rel_mem_dom R t ha i⟩

/-- The `m`-th power structure `SA^m` on domain `Fin m → A`. -/
@[expose, simps]
def RelStructure.pow {σ : RelSignature} {A : Type*}
    (SA : RelStructure σ A) (m : ℕ) : RelStructure σ (Fin m → A) where
  rel := fun R ↦ {t : Fin (σ.arity R) → Fin m → A | ∀ j : Fin m, (fun i ↦ t i j) ∈ SA.rel R}

/-- A structure `ST` is reflexive if some element `a ∈ B` forms a reflexive tuple `(a, …, a)` in
every relation of `ST`. -/
@[expose] def RelStructure.IsReflexive {σ : RelSignature} {B : Type*}
    (ST : RelStructure σ B) : Prop :=
  ∃ a : B, ∀ R : σ.Sym, (fun _ : Fin (σ.arity R) ↦ a) ∈ ST.rel R

/-- Total arity `∑_{R ∈ σ} arity(R)` of a finite relational signature. -/
@[expose] def totalArity (σ : RelSignature) : ℕ :=
  ∑ R : σ.Sym, σ.arity R

theorem totalArity_singleRelSig (r : ℕ) : totalArity (singleRelSig r) = r := by
  simp [totalArity]

theorem totalArity_graphSig : totalArity graphSig = 2 :=
  totalArity_singleRelSig 2

theorem totalArity_eq_zero_of_forall {σ : RelSignature} (h : ∀ R : σ.Sym, σ.arity R = 0) :
    totalArity σ = 0 :=
  Finset.sum_eq_zero fun R _ ↦ h R

/-- Canonical bijection between coordinates `Σ R, Fin (σ.arity R)` and `Fin (totalArity σ)`. -/
noncomputable def sigmaFinEquiv (σ : RelSignature) :
    (Σ R : σ.Sym, Fin (σ.arity R)) ≃ Fin (totalArity σ) :=
  Fintype.equivFinOfCardEq (by simp [totalArity, Fintype.card_sigma])

/-- The product relation `∏_{R ∈ σ} R^{SA}` of arity `totalArity σ`. -/
@[expose] def prodRel {σ : RelSignature} {A : Type*} (SA : RelStructure σ A) :
    Set (Fin (totalArity σ) → A) :=
  {t | ∀ R : σ.Sym, (fun i : Fin (σ.arity R) ↦ t (sigmaFinEquiv σ ⟨R, i⟩)) ∈ SA.rel R}

/-- The single-relation structure `(A, ∏_{R ∈ σ} R^{SA})`. -/
@[expose] def prodStruct {σ : RelSignature} {A : Type*} (SA : RelStructure σ A) :
    RelStructure (singleRelSig (totalArity σ)) A :=
  RelStructure.ofSingleRel (prodRel SA)

/-- Binary projection `pr_{i, j} R` of an `r`-ary relation `R` onto coordinates `(i, j)`. -/
@[expose] def binaryProj {r : ℕ} {A : Type*} (R : Set (Fin r → A)) (i j : Fin r) : Set (A × A) :=
  {p | ∃ t ∈ R, t i = p.1 ∧ t j = p.2}

theorem mem_binaryProj {r : ℕ} {A : Type*} {R : Set (Fin r → A)} {i j : Fin r} {p : A × A} :
    p ∈ binaryProj R i j ↔ ∃ t ∈ R, t i = p.1 ∧ t j = p.2 :=
  Iff.rfl

/-- Composition `U ∘ V` of binary relations over `A`. -/
@[expose] def relComp {A : Type*} (U V : Set (A × A)) : Set (A × A) :=
  {p | ∃ c : A, (p.1, c) ∈ U ∧ (c, p.2) ∈ V}

theorem mem_relComp {A : Type*} {U V : Set (A × A)} {p : A × A} :
    p ∈ relComp U V ↔ ∃ c : A, (p.1, c) ∈ U ∧ (c, p.2) ∈ V :=
  Iff.rfl

/-- The family `𝒢(R)` of all binary projections `pr_{i, j} R` with `i ≠ j`. -/
@[expose] def binaryProjs {r : ℕ} {A : Type*} (R : Set (Fin r → A)) : Set (Set (A × A)) :=
  {U | ∃ i j : Fin r, i ≠ j ∧ U = binaryProj R i j}

/-- The family `𝒢(SA) = 𝒢(∏_{R ∈ σ} R^{SA})` of binary projections of a structure `SA`. -/
@[expose] def structBinaryProjs {σ : RelSignature} {A : Type*} (SA : RelStructure σ A) :
    Set (Set (A × A)) :=
  binaryProjs (prodRel SA)

/-- Reindexing an `r`-ary relation by a bijection of coordinates preserves its set of binary
projections. -/
theorem binaryProjs_comp_equiv {r₁ r₂ : ℕ} {A : Type*} (e : Fin r₁ ≃ Fin r₂)
    (R : Set (Fin r₂ → A)) :
    binaryProjs {t : Fin r₁ → A | (t ∘ e.symm) ∈ R} = binaryProjs R := by
  ext U
  simp only [binaryProjs, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨e i, e j, e.injective.ne hij, ?_⟩
    ext ⟨a, b⟩
    simp only [binaryProj, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, hi, hj⟩
      exact ⟨t ∘ e.symm, ht, by simpa using hi, by simpa using hj⟩
    · rintro ⟨t, ht, hi, hj⟩
      refine ⟨t ∘ e, ?_, by simpa using hi, by simpa using hj⟩
      have hcomp : (t ∘ e) ∘ e.symm = t := by ext x; simp
      simpa [hcomp] using ht
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨e.symm i, e.symm j, e.symm.injective.ne hij, ?_⟩
    ext ⟨a, b⟩
    simp only [binaryProj, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, hi, hj⟩
      refine ⟨t ∘ e, ?_, by simpa using hi, by simpa using hj⟩
      have hcomp : (t ∘ e) ∘ e.symm = t := by ext x; simp
      simpa [hcomp] using ht
    · rintro ⟨t, ht, hi, hj⟩
      exact ⟨t ∘ e.symm, ht, by simpa using hi, by simpa using hj⟩

/-- For a single-relation structure `SA`, `𝒢(SA)` coincides with `𝒢(R^{SA})`. -/
theorem structBinaryProjs_ofSingleRel {r : ℕ} {A : Type*} (R : Set (Fin r → A)) :
    structBinaryProjs (RelStructure.ofSingleRel R) = binaryProjs R := by
  let e : Fin (totalArity (singleRelSig r)) ≃ Fin r :=
    (sigmaFinEquiv (singleRelSig r)).symm.trans
      { toFun := fun p ↦ p.2
        invFun := fun i ↦ ⟨(), i⟩
        left_inv := fun ⟨⟨⟩, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hprod : prodRel (RelStructure.ofSingleRel R) = {t | (t ∘ e.symm) ∈ R} := by
    ext t
    simp only [prodRel, RelStructure.ofSingleRel, Set.mem_ofPred_eq]
    have hfun : (fun i : Fin r ↦ t (sigmaFinEquiv (singleRelSig r) ⟨(), i⟩)) = t ∘ e.symm := rfl
    constructor
    · intro h; rw [← hfun]; exact h ()
    · intro h ⟨⟩; rw [hfun]; exact h
  rw [structBinaryProjs, hprod]
  exact binaryProjs_comp_equiv e R

/-! ### Partial Homomorphisms, `k`-Strategies, and Width -/

/-- The domain of a partial map `f : V → Option D` as a `Finset V`. -/
noncomputable def partialDom {V D : Type*} [Fintype V] (f : V → Option D) : Finset V :=
  by classical exact Finset.univ.filter fun x ↦ (f x).isSome

theorem mem_partialDom {V D : Type*} [Fintype V] {f : V → Option D} {x : V} :
    x ∈ partialDom f ↔ (f x).isSome := by
  classical
  simp [partialDom]

@[simp]
theorem partialDom_none {V D : Type*} [Fintype V] :
    partialDom (fun _ : V ↦ (none : Option D)) = ∅ := by
  ext x
  simp [mem_partialDom]

/-- Restriction of a partial map `f : V → Option D` to a subset `X ⊆ V`. -/
@[expose] noncomputable def restrictPartial {V D : Type*} (f : V → Option D) (X : Set V) :
    V → Option D :=
  by classical exact fun x ↦ if x ∈ X then f x else none

theorem restrictPartial_of_mem {V D : Type*} (f : V → Option D) {X : Set V} {x : V} (hx : x ∈ X) :
    restrictPartial f X x = f x := by
  classical
  simp [restrictPartial, hx]

theorem restrictPartial_of_notMem {V D : Type*} (f : V → Option D) {X : Set V} {x : V}
    (hx : x ∉ X) : restrictPartial f X x = none := by
  classical
  simp [restrictPartial, hx]

@[simp]
theorem restrictPartial_empty {V D : Type*} (f : V → Option D) :
    restrictPartial f ∅ = fun _ ↦ none := by
  funext x
  exact restrictPartial_of_notMem f (Set.notMem_empty x)

@[simp]
theorem restrictPartial_none {V D : Type*} (X : Set V) :
    restrictPartial (fun _ : V ↦ (none : Option D)) X = fun _ ↦ none := by
  funext x
  by_cases hx : x ∈ X
  · exact restrictPartial_of_mem _ hx
  · exact restrictPartial_of_notMem _ hx

theorem restrictPartial_eq_some_iff {V D : Type*} {f : V → Option D} {X : Set V} {x : V} {a : D} :
    restrictPartial f X x = some a ↔ x ∈ X ∧ f x = some a := by
  by_cases hx : x ∈ X
  · simp [restrictPartial_of_mem f hx, hx]
  · simp [restrictPartial_of_notMem f hx, hx]

theorem mem_partialDom_restrictPartial {V D : Type*} [Fintype V] {f : V → Option D} {X : Set V}
    {x : V} : x ∈ partialDom (restrictPartial f X) ↔ x ∈ X ∧ x ∈ partialDom f := by
  by_cases hx : x ∈ X
  · simp [mem_partialDom, restrictPartial_of_mem f hx, hx]
  · simp [mem_partialDom, restrictPartial_of_notMem f hx, hx]

/-- Update a partial map `f : V → Option D` by assigning `x ↦ some a`. -/
noncomputable def updatePartial {V D : Type*} (f : V → Option D) (x : V) (a : D) : V → Option D :=
  by classical exact Function.update f x (some a)

@[simp]
theorem updatePartial_self {V D : Type*} (f : V → Option D) (x : V) (a : D) :
    updatePartial f x a x = some a := by
  classical
  simp [updatePartial]

theorem updatePartial_of_ne {V D : Type*} (f : V → Option D) {x y : V} (hyx : y ≠ x) (a : D) :
    updatePartial f x a y = f y := by
  classical
  simp [updatePartial, Function.update_of_ne hyx]

theorem updatePartial_eq_update {V D : Type*} [DecidableEq V] (f : V → Option D) (x : V) (a : D) :
    updatePartial f x a = Function.update f x (some a) := by
  ext y
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [updatePartial_of_ne f hyx, Function.update_of_ne hyx]

/-- Partial map extension: `g` extends `f` (`f ⊆ g`). -/
@[expose] def ExtendsPartial {V D : Type*} (f g : V → Option D) : Prop :=
  ∀ x a, f x = some a → g x = some a

/-- A partial map `f : V → Option D` is a partial homomorphism from `I` to `S` if it preserves
every tuple whose entries all lie in its domain. -/
@[expose] def IsPartialHom {σ : RelSignature} {V D : Type*}
    (I : RelStructure σ V) (S : RelStructure σ D) (f : V → Option D) : Prop :=
  ∀ (R : σ.Sym) (t : Fin (σ.arity R) → V) (s : Fin (σ.arity R) → D),
    t ∈ I.rel R → (∀ i, f (t i) = some (s i)) → s ∈ S.rel R

theorem isPartialHom_restrict {σ : RelSignature} {V D : Type*}
    {I : RelStructure σ V} {S : RelStructure σ D} {f : V → Option D}
    (hf : IsPartialHom I S f) (X : Set V) :
    IsPartialHom I S (restrictPartial f X) := by
  classical
  intro R t s ht hts
  refine hf R t s ht fun i ↦ ?_
  have hi := hts i
  simp only [restrictPartial] at hi
  split_ifs at hi with hx
  · exact hi

/-- A `k`-strategy on `I` and `S` is a nonempty collection `H` of partial homomorphisms from `I`
to `S` that is closed under restrictions and satisfies the extension property up to `k`. -/
structure IsKStrategy {σ : RelSignature} {V D : Type*} [Fintype V]
    (I : RelStructure σ V) (S : RelStructure σ D) (k : ℕ)
    (H : Set (V → Option D)) : Prop where
  /-- The strategy is nonempty. -/
  nonempty : H.Nonempty
  /-- Every member is a partial homomorphism. -/
  isPartialHom : ∀ h ∈ H, IsPartialHom I S h
  /-- Closure under restricting to arbitrary subsets of the domain. -/
  restrict_mem : ∀ h ∈ H, ∀ X : Set V, restrictPartial h X ∈ H
  /-- Extension property up to `k`: any map of domain size `< k` extends to any new element. -/
  extend_mem : ∀ h ∈ H, (partialDom h).card < k → ∀ x : V, h x = none →
    ∃ a : D, updatePartial h x a ∈ H

/-- `KConsistent I S k` (`I ≤_k S`) means there exists a `k`-strategy on `I` and `S`. -/
@[expose] def KConsistent {σ : RelSignature} {V D : Type*} [Fintype V]
    (I : RelStructure σ V) (S : RelStructure σ D) (k : ℕ) : Prop :=
  ∃ H, IsKStrategy I S k H

/-- Monotonicity of `k`-consistency in the width parameter: `k₂ ≤ k₁` and `I ≤_{k₁} S` imply
`I ≤_{k₂} S`. -/
theorem KConsistent.mono {σ : RelSignature} {V D : Type*} [Fintype V]
    {I : RelStructure σ V} {S : RelStructure σ D} {k₁ k₂ : ℕ}
    (hle : k₂ ≤ k₁) (h : KConsistent I S k₁) : KConsistent I S k₂ := by
  rcases h with ⟨H, hH⟩
  exact ⟨H, hH.nonempty, hH.isPartialHom, hH.restrict_mem,
    fun f hf hcard x hx ↦ hH.extend_mem f hf (lt_of_lt_of_le hcard hle) x hx⟩

/-- Transport a `k`-strategy across an equivalence of instance domains. -/
theorem KConsistent.of_equiv {σ : RelSignature} {V W D : Type*} [Fintype V] [Fintype W]
    {I : RelStructure σ V} {I' : RelStructure σ W} {S : RelStructure σ D} {k : ℕ}
    (e : V ≃ W)
    (hrel : ∀ R t, t ∈ I.rel R ↔ (e ∘ t) ∈ I'.rel R)
    (h : KConsistent I S k) : KConsistent I' S k := by
  classical
  rcases h with ⟨H, hH⟩
  refine ⟨{g | (g ∘ e) ∈ H}, ?_, ?_, ?_, ?_⟩
  · rcases hH.nonempty with ⟨f, hf⟩
    refine ⟨f ∘ e.symm, ?_⟩
    have hcomp : (f ∘ e.symm) ∘ e = f := by ext x; simp
    simpa [hcomp] using hf
  · intro g hg R t s ht hts
    have ht' : (e.symm ∘ t) ∈ I.rel R := by
      rw [hrel R (e.symm ∘ t)]
      have hcomp : e ∘ (e.symm ∘ t) = t := by ext i; simp
      simpa [hcomp] using ht
    exact hH.isPartialHom (g ∘ e) hg R (e.symm ∘ t) s ht' fun i ↦ by
      simpa [Function.comp_apply] using hts i
  · intro g hg X
    have hEq : restrictPartial g X ∘ e = restrictPartial (g ∘ e) (e ⁻¹' X) := by
      ext x
      simp [restrictPartial]
    rw [Set.mem_ofPred_eq, hEq]
    exact hH.restrict_mem (g ∘ e) hg (e ⁻¹' X)
  · intro g hg hcard x hx
    have hcard' : (partialDom (g ∘ e)).card < k := by
      have hcard_eq : (partialDom (g ∘ e)).card = (partialDom g).card := by
        refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
        · intro v hv
          rw [mem_partialDom] at hv ⊢
          exact hv
        · intro _ _ _ _ h; exact e.injective h
        · intro w hw
          refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
          rw [mem_partialDom] at hw ⊢
          simpa using hw
      omega
    have hx' : (g ∘ e) (e.symm x) = none := by simpa using hx
    rcases hH.extend_mem (g ∘ e) hg hcard' (e.symm x) hx' with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hupd : updatePartial g x a ∘ e = updatePartial (g ∘ e) (e.symm x) a := by
      ext v
      by_cases hv : v = e.symm x
      · subst hv; simp
      · have hne : e v ≠ x := fun h ↦ hv (e.injective (by simpa using h))
        simp [updatePartial_of_ne _ hv, updatePartial_of_ne _ hne]
    simpa [Set.mem_ofPred_eq, hupd] using ha

/-- `PCSP(S, T)` is solvable in width `k(n)` if every `n`-element instance `I` that is
`k(n)`-consistent with `S` admits a homomorphism to `T`. -/
@[expose] def HasWidth {σ : RelSignature} {D₁ D₂ : Type*}
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) (k : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (I : RelStructure σ (Fin n)), KConsistent I S (k n) → HasHom I T

/-- `HasWidth` applies to any finite-domain instance `I`, not just `Fin n`. -/
theorem HasWidth.hasHom_of_fintype {σ : RelSignature} {V D₁ D₂ : Type*} [Fintype V]
    {S : RelStructure σ D₁} {T : RelStructure σ D₂} {k : ℕ → ℕ}
    (hw : HasWidth S T k) (I : RelStructure σ V)
    (hcons : KConsistent I S (k (Fintype.card V))) : HasHom I T := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let I' : RelStructure σ (Fin (Fintype.card V)) :=
    { rel := fun R ↦ {t | (e.symm ∘ t) ∈ I.rel R} }
  have hrel : ∀ R t, t ∈ I.rel R ↔ (e ∘ t) ∈ I'.rel R := fun R t ↦ by
    have hcomp : e.symm ∘ (e ∘ t) = t := by ext i; simp
    simp [I', hcomp]
  have hcons' : KConsistent I' S (k (Fintype.card V)) := hcons.of_equiv e hrel
  obtain ⟨h⟩ := hw (Fintype.card V) I' hcons'
  refine ⟨⟨h.toFun ∘ e, fun R t ht ↦ ?_⟩⟩
  have ht' : (e ∘ t) ∈ I'.rel R := (hrel R t).mp ht
  simpa [Function.comp_assoc] using h.map_rel R (e ∘ t) ht'

/-- `PCSP(S, T)` has bounded width if it is solvable in constant width `k`. -/
@[expose] def HasBoundedWidth {σ : RelSignature} {D₁ D₂ : Type*}
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) : Prop :=
  ∃ k : ℕ, HasWidth S T (fun _ ↦ k)

/-- `PCSP(S, T)` has sublinear width if it is solvable in width `k(n) = o(n)`. -/
@[expose] def HasSublinearWidth {σ : RelSignature} {D₁ D₂ : Type*}
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) : Prop :=
  ∃ k : ℕ → ℕ, Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧ HasWidth S T k

/-- Bounded width implies sublinear width. -/
theorem HasBoundedWidth.hasSublinearWidth {σ : RelSignature} {D₁ D₂ : Type*}
    {S : RelStructure σ D₁} {T : RelStructure σ D₂}
    (hb : HasBoundedWidth S T) : HasSublinearWidth S T := by
  rcases hb with ⟨k, hk⟩
  refine ⟨fun _ ↦ k, ?_, hk⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hn_pos.le)]
  have hlt : (k : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
  have hmul : (k : ℝ) < (n : ℝ) * ε := by
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  exact (div_lt_iff₀ hn_pos).mpr (by linarith)

/-- Total size of a finite relational structure: domain cardinality plus total tuple count. -/
@[expose] noncomputable def structTotalSize {σ : RelSignature} {V : Type*} [Fintype V]
    (I : RelStructure σ V) : ℕ :=
  Fintype.card V + ∑ R : σ.Sym, Nat.card (I.rel R)

theorem structTotalSize_fin {σ : RelSignature} {n : ℕ} (I : RelStructure σ (Fin n)) :
    structTotalSize I = n + ∑ R : σ.Sym, Nat.card (I.rel R) := by
  simp [structTotalSize]

/-- Sublinear width measured in total structure size `|I| + ∑_R |R^I|`. -/
@[expose] def HasTotalSizeSublinearWidth {σ : RelSignature} {D₁ D₂ : Type*}
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) : Prop :=
  ∃ k : ℕ → ℕ, Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
    ∀ (n : ℕ) (I : RelStructure σ (Fin n)), KConsistent I S (k (structTotalSize I)) → HasHom I T

/-! ### Minors, Minions, Polymorphisms, and Free Structures -/

/-- The `n`-ary minor `g_π` of an `m`-ary operation `g : (Fin m → A) → B` along
`π : Fin m → Fin n`. -/
@[expose] def minor {m n : ℕ} {A B : Type*} (g : (Fin m → A) → B) (π : Fin m → Fin n) :
    (Fin n → A) → B :=
  fun x ↦ g (x ∘ π)

@[simp]
theorem minor_apply {m n : ℕ} {A B : Type*} (g : (Fin m → A) → B) (π : Fin m → Fin n)
    (x : Fin n → A) : minor g π x = g (x ∘ π) :=
  rfl

theorem minor_comp {m n k : ℕ} {A B : Type*} (g : (Fin m → A) → B)
    (π : Fin m → Fin n) (τ : Fin n → Fin k) :
    minor (minor g π) τ = minor g (τ ∘ π) :=
  rfl

@[simp]
theorem minor_id {m : ℕ} {A B : Type*} (g : (Fin m → A) → B) :
    minor g _root_.id = g :=
  rfl

/-- A minion on `(A, B)`: a nonempty collection of positive-arity operations `A^n → B` closed
under taking minors. -/
@[ext]
structure Minion (A B : Type*) where
  /-- The set of `n`-ary operations in the minion, for each `n > 0`. -/
  ops : ∀ n : ℕ, 0 < n → Set ((Fin n → A) → B)
  /-- Nonemptiness of the minion. -/
  nonempty : ∃ (n : ℕ) (hn : 0 < n), (ops n hn).Nonempty
  /-- Closure under taking minors. -/
  minor_mem : ∀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {g : (Fin m → A) → B},
    g ∈ ops m hm → ∀ (π : Fin m → Fin n), minor g π ∈ ops n hn

/-- A minion homomorphism preserving arities and taking minors. -/
@[ext]
structure MinionHom {A₁ B₁ A₂ B₂ : Type*} (M : Minion A₁ B₁) (N : Minion A₂ B₂) where
  /-- Action on `n`-ary operations for each `n > 0`. -/
  toFun : ∀ {n : ℕ} (hn : 0 < n), M.ops n hn → N.ops n hn
  /-- Compatibility with taking minors. -/
  map_minor : ∀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (g : M.ops m hm) (π : Fin m → Fin n),
    (toFun hn ⟨minor g.1 π, M.minor_mem hm hn g.2 π⟩).1 = minor (toFun hm g).1 π

/-- An `n`-ary operation `f : (Fin n → D₁) → D₂` is a polymorphism of the PCSP template `(S, T)`
if it preserves every relation coordinatewise from `S` to `T`. -/
@[expose] def IsPCSPPolymorphism {σ : RelSignature} {D₁ D₂ : Type*}
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) {n : ℕ} (f : (Fin n → D₁) → D₂) : Prop :=
  ∀ (R : σ.Sym) (a : Fin n → Fin (σ.arity R) → D₁),
    (∀ j : Fin n, a j ∈ S.rel R) → (fun i ↦ f (fun j ↦ a j i)) ∈ T.rel R

/-- For a standard CSP template `(S, S)`, PCSP polymorphisms coincide with
`Cslib.Logic.IsPolymorphism` on every relation of `S`. -/
theorem isPCSPPolymorphism_self_iff {σ : RelSignature} {D : Type*}
    (S : RelStructure σ D) {n : ℕ} (f : (Fin n → D) → D) :
    IsPCSPPolymorphism S S f ↔ ∀ R : σ.Sym, Cslib.Logic.IsPolymorphism f (S.rel R) :=
  Iff.rfl

/-- An `n`-ary polymorphism of `(S, T)` is equivalent to a homomorphism `S^n → T`. -/
theorem isPCSPPolymorphism_iff_hom_pow {σ : RelSignature} {D₁ D₂ : Type*}
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) {n : ℕ} (f : (Fin n → D₁) → D₂) :
    IsPCSPPolymorphism S T f ↔ ∃ h : Hom (S.pow n) T, h.toFun = f := by
  constructor
  · intro hf
    exact ⟨⟨f, fun R t ht ↦ hf R (fun j i ↦ t i j) ht⟩, rfl⟩
  · rintro ⟨h, rfl⟩ R a ha
    exact h.map_rel R (fun i j ↦ a j i) ha

/-- The polymorphism minion `Pol(S, T)` of a PCSP template `(S, T)` with `S → T`. -/
@[expose, simps]
def polMinion {σ : RelSignature} {D₁ D₂ : Type*}
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) (hST : HasHom S T) : Minion D₁ D₂ where
  ops := fun n _ ↦ {f : (Fin n → D₁) → D₂ | IsPCSPPolymorphism S T f}
  nonempty := by
    obtain ⟨h⟩ := hST
    refine ⟨1, Nat.one_pos, fun x ↦ h (x 0), fun R a ha ↦ ?_⟩
    exact h.map_rel R (a 0) (ha 0)
  minor_mem := fun _ _ g hg π R a ha ↦ by
    exact hg R (fun j ↦ a (π j)) (fun j ↦ ha (π j))

/-- An `m`-ary operation `f : (Fin m → A) → B` is a weak near-unanimity (WNU) operation if
`f(y, x, …, x) = f(x, y, …, x) = ⋯ = f(x, …, x, y)` for all `x, y ∈ A`. -/
@[expose] def IsWNU {m : ℕ} {A B : Type*} (f : (Fin m → A) → B) : Prop :=
  ∀ (x y : A) (i j : Fin m),
    f (Function.update (fun _ ↦ x) i y) = f (Function.update (fun _ ↦ x) j y)

/-- A ternary operation `f : (Fin 3 → A) → A` is a majority operation if
`f(y, x, x) = f(x, y, x) = f(x, x, y) = x` for all `x, y ∈ A`. -/
@[expose] def IsMajority {A : Type*} (f : (Fin 3 → A) → A) : Prop :=
  ∀ x y : A, f ![y, x, x] = x ∧ f ![x, y, x] = x ∧ f ![x, x, y] = x

/-- The free structure `F(A; M)` of a finite nonempty `σ`-structure `A` generated by a minion `M`.
Its domain consists of the `|D|`-ary operations in `M`. -/
@[expose] noncomputable def freeStructure {σ : RelSignature} {D A' B' : Type*}
    [Fintype D] [Nonempty D] (SA : RelStructure σ D) (M : Minion A' B') :
    RelStructure σ (M.ops (Fintype.card D) Fintype.card_pos) where
  rel := fun R ↦ by
    classical
    let m := Fintype.card (SA.rel R)
    let eD := Fintype.equivFin D
    let eR := Fintype.equivFin (SA.rel R)
    exact {t | ∃ (hm : 0 < m) (g : M.ops m hm),
      ∀ i : Fin (σ.arity R), (t i).1 = minor g.1 (fun j ↦ eD ((eR.symm j).1 i))}

theorem mem_freeStructure_rel {σ : RelSignature} {D A' B' : Type*}
    [Fintype D] [Nonempty D] (SA : RelStructure σ D) (M : Minion A' B')
    (R : σ.Sym) [Fintype (SA.rel R)]
    {t : Fin (σ.arity R) → M.ops (Fintype.card D) Fintype.card_pos} :
    t ∈ (freeStructure SA M).rel R ↔
      ∃ (hm : 0 < Fintype.card (SA.rel R)) (g : M.ops (Fintype.card (SA.rel R)) hm),
        ∀ i : Fin (σ.arity R), (t i).1 = minor g.1
          (fun j ↦ (Fintype.equivFin D) (((Fintype.equivFin (SA.rel R)).symm j).1 i)) := by
  classical
  have hinst : (‹Fintype (SA.rel R)› : Fintype (SA.rel R)) =
      @Subtype.fintype _ _ (Classical.decPred _) _ := Subsingleton.elim _ _
  subst hinst
  rfl

/-! ### Sherali-Adams LP Relaxations -/

/-- Characteristic vector `v_t ∈ {0, 1}^{r × D}` of an `r`-tuple `t : Fin r → D`. -/
def charVec {r : ℕ} {D : Type*} [DecidableEq D] (t : Fin r → D) : Fin r × D → ℝ :=
  fun p ↦ if t p.1 = p.2 then 1 else 0

/-- The polytope `P_R = conv{v_t | t ∈ R} ⊆ ℝ^{r × D}`. -/
def relPolytope {r : ℕ} {D : Type*} [DecidableEq D] (R : Set (Fin r → D)) :
    Set (Fin r × D → ℝ) :=
  convexHull ℝ (charVec '' R)

/-- Helper evaluating `x_{f ∪ {u ↦ a}}` with the Sherali-Adams simplification rules
`x_{u ↦ a}^2 = x_{u ↦ a}` and `x_{u ↦ a} x_{u ↦ b} = 0` for `a ≠ b`. -/
@[expose] def saExtVal {V D : Type*} [DecidableEq V] [DecidableEq D]
    (x : (V → Option D) → ℝ) (f : V → Option D) (u : V) (a : D) : ℝ :=
  match f u with
  | some b => if b = a then x f else 0
  | none => x (Function.update f u (some a))

theorem saExtVal_of_some {V D : Type*} [DecidableEq V] [DecidableEq D]
    (x : (V → Option D) → ℝ) {f : V → Option D} {u : V} {b : D} (h : f u = some b) (a : D) :
    saExtVal x f u a = if b = a then x f else 0 := by
  simp [saExtVal, h]

theorem saExtVal_of_none {V D : Type*} [DecidableEq V] [DecidableEq D]
    (x : (V → Option D) → ℝ) {f : V → Option D} {u : V} (h : f u = none) (a : D) :
    saExtVal x f u a = x (Function.update f u (some a)) := by
  simp [saExtVal, h]

/-- A feasible solution to the `k`-th level Sherali-Adams relaxation `SA^k(I, S)` (conditions
`(T1)`–`(T4)` of Section 3.2). -/
structure IsSASolution {σ : RelSignature} {V D : Type*}
    [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (I : RelStructure σ V) (S : RelStructure σ D) (k : ℕ)
    (x : (V → Option D) → ℝ) : Prop where
  /-- `(T1)`: `x_∅ = 1`. -/
  empty_eq_one : x (fun _ ↦ none) = 1
  /-- `(T2)`: marginalization consistency for every `f ∈ M_{k-1}(V, D)` and `u ∉ dom(f)`. -/
  marginal : ∀ f : V → Option D, (partialDom f).card < k → ∀ u : V, f u = none →
    ∑ a : D, x (Function.update f u (some a)) = x f
  /-- `(T3)`: polytope constraint `x_{f, u} ∈ x_f · P_R` for every `f ∈ M_{k-1}(V, D)` and
  `u ∈ R^I`. -/
  polytope : ∀ f : V → Option D, (partialDom f).card < k →
    ∀ (R : σ.Sym) (u : Fin (σ.arity R) → V), u ∈ I.rel R →
      ∃ w : (Fin (σ.arity R) → D) → ℝ,
        (∀ t, 0 ≤ w t) ∧
        (∀ t, t ∉ S.rel R → w t = 0) ∧
        (∑ t, w t = x f) ∧
        ∀ (i : Fin (σ.arity R)) (a : D),
          saExtVal x f (u i) a = ∑ t : Fin (σ.arity R) → D, if t i = a then w t else 0
  /-- `(T4)`: box bounds `0 ≤ x_f ≤ 1` for every `f ∈ M_k(V, D)`. -/
  bounds : ∀ f : V → Option D, (partialDom f).card ≤ k → 0 ≤ x f ∧ x f ≤ 1

/-- Equivalence between the explicit conic-combination form of `(T3)` and membership of the
normalized vector `x_{f, u} / x_f` in `relPolytope (S.rel R)` when `x_f > 0`. -/
theorem saPolytope_iff_mem_relPolytope {r : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (R : Set (Fin r → D)) (y : Fin r × D → ℝ) {c : ℝ} (hc : 0 < c) :
    (∃ w : (Fin r → D) → ℝ,
        (∀ t, 0 ≤ w t) ∧ (∀ t, t ∉ R → w t = 0) ∧ (∑ t, w t = c) ∧
        ∀ (i : Fin r) (a : D), y (i, a) = ∑ t : Fin r → D, if t i = a then w t else 0) ↔
      (fun p ↦ y p / c) ∈ relPolytope R := by
  classical
  let e : (Fin r → D) ≃ Fin (Fintype.card (Fin r → D)) := Fintype.equivFin (Fin r → D)
  constructor
  · rintro ⟨w, hw0, hwR, hsum, hy⟩
    rw [relPolytope, convexHull_eq]
    let s : Finset (Fin (Fintype.card (Fin r → D))) :=
      Finset.univ.filter fun k ↦ e.symm k ∈ R
    have hsum_s : ∑ k ∈ s, w (e.symm k) = c := by
      calc
        ∑ k ∈ s, w (e.symm k)
            = ∑ k : Fin (Fintype.card (Fin r → D)), w (e.symm k) := by
              refine Finset.sum_subset (Finset.subset_univ s) fun k _ hks ↦ ?_
              simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hks
              exact hwR (e.symm k) hks
        _ = ∑ t : Fin r → D, w t := Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)
        _ = c := hsum
    have hwsum : ∑ k ∈ s, w (e.symm k) / c = 1 := by
      rw [← Finset.sum_div, hsum_s, div_self hc.ne']
    refine ⟨Fin (Fintype.card (Fin r → D)), s, fun k ↦ w (e.symm k) / c,
      fun k ↦ charVec (e.symm k), ?_, hwsum, ?_, ?_⟩
    · intro k _
      exact div_nonneg (hw0 (e.symm k)) hc.le
    · intro k hk
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨e.symm k, hk, rfl⟩
    · ext ⟨i, a⟩
      simp only [Finset.centerMass, hwsum, inv_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        one_mul]
      rw [hy i a, Finset.sum_div]
      symm
      calc
        ∑ t : Fin r → D, (if t i = a then w t else 0) / c
            = ∑ k : Fin (Fintype.card (Fin r → D)),
                (if (e.symm k) i = a then w (e.symm k) else 0) / c :=
              (Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)).symm
        _ = ∑ k ∈ s, (if (e.symm k) i = a then w (e.symm k) else 0) / c := by
              symm
              refine Finset.sum_subset (Finset.subset_univ s) fun k _ hks ↦ ?_
              simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hks
              simp [hwR (e.symm k) hks]
        _ = ∑ k ∈ s, w (e.symm k) / c * charVec (e.symm k) (i, a) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [charVec]
              split_ifs <;> ring
  · intro hmem
    rw [relPolytope, convexHull_eq] at hmem
    rcases hmem with ⟨ι, s, w, z, hw0, hwsum, hz, heq⟩
    choose g hgR hgz using hz
    let w' : (Fin r → D) → ℝ := fun t ↦
      ∑ j ∈ s, if hj : j ∈ s then (if g j hj = t then c * w j else 0) else 0
    refine ⟨w', ?_, ?_, ?_, ?_⟩
    · intro t
      refine Finset.sum_nonneg fun j hj ↦ ?_
      simp only [hj, dite_true]
      split_ifs
      · exact mul_nonneg hc.le (hw0 j hj)
      · exact le_rfl
    · intro t ht
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [hj, dite_true]
      split_ifs with hgt
      · exact False.elim (ht (hgt ▸ hgR j hj))
      · rfl
    · calc
        ∑ t : Fin r → D, w' t
            = ∑ j ∈ s, ∑ t : Fin r → D,
                (if hj : j ∈ s then (if g j hj = t then c * w j else 0) else 0) :=
              Finset.sum_comm
        _ = ∑ j ∈ s, c * w j := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              simp [hj]
        _ = c * ∑ j ∈ s, w j := by rw [← Finset.mul_sum]
        _ = c := by rw [hwsum, mul_one]
    · intro i a
      have heq_ia := congrFun heq (i, a)
      simp only [Finset.centerMass, hwsum, inv_one, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, one_mul] at heq_ia
      have hyc : y (i, a) = c * ∑ j ∈ s, w j * z j (i, a) := by
        have := congrArg (c * ·) heq_ia
        field_simp [hc.ne'] at this
        linarith
      rw [hyc, Finset.mul_sum]
      calc
        ∑ j ∈ s, c * (w j * z j (i, a))
            = ∑ j ∈ s, ∑ t : Fin r → D,
                (if t i = a then
                  (if hj : j ∈ s then (if g j hj = t then c * w j else 0) else 0)
                else 0) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [← hgz j hj]
              simp only [hj, dite_true, charVec]
              have hinner : ∑ t : Fin r → D,
                  (if t i = a then if g j hj = t then c * w j else 0 else 0) =
                  if (g j hj) i = a then c * w j else 0 := by
                rw [Finset.sum_eq_single (g j hj)]
                · simp
                · intro t _ hne
                  simp [hne.symm]
                · intro h; exact False.elim (h (Finset.mem_univ _))
              rw [hinner]
              split_ifs <;> ring
        _ = ∑ t : Fin r → D, if t i = a then w' t else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              split_ifs <;> simp [w']

/-- `SAFeasible I S k` (`I ≤_{SA^k} S`) means `SA^k(I, S)` admits a feasible solution. -/
@[expose] def SAFeasible {σ : RelSignature} {V D : Type*}
    [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (I : RelStructure σ V) (S : RelStructure σ D) (k : ℕ) : Prop :=
  ∃ x : (V → Option D) → ℝ, IsSASolution I S k x

/-- `PCSP(S, T)` has SA-width `k(n)` if every `n`-element instance `I` with `I ≤_{SA^{k(n)}} S`
admits a homomorphism to `T`. -/
@[expose] def HasSAWidth {σ : RelSignature} {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) (k : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (I : RelStructure σ (Fin n)), SAFeasible I S (k n) → HasHom I T

/-- `PCSP(S, T)` has bounded SA-width if it has constant SA-width `k`. -/
@[expose] def HasBoundedSAWidth {σ : RelSignature} {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) : Prop :=
  ∃ k : ℕ, HasSAWidth S T (fun _ ↦ k)

/-! ### Standard Boolean Templates (`s-IN-r-SAT` and `r-NAE-SAT`) -/

/-- The Boolean relational structure `s-IN-r-SAT`: domain `Bool` with a single `r`-ary relation
containing all tuples with exactly `s` occurrences of `true`. -/
@[expose] def exactlyStruct (s r : ℕ) : RelStructure (singleRelSig r) Bool :=
  RelStructure.ofSingleRel {t : Fin r → Bool | (Finset.univ.filter fun i ↦ t i = true).card = s}

/-- The Boolean relational structure `r-NAE-SAT`: domain `Bool` with a single `r`-ary relation
containing all non-constant Boolean `r`-tuples. -/
@[expose] def naeStruct (r : ℕ) : RelStructure (singleRelSig r) Bool :=
  RelStructure.ofSingleRel {t : Fin r → Bool | (∃ i, t i = false) ∧ (∃ j, t j = true)}

/-- The test structure `A` from Example 1 (`1-IN-m-SAT`), used to detect `m`-ary WNUs via
reflexive tuples of `F(A; M)`. -/
abbrev wnuTestStruct (m : ℕ) : RelStructure (singleRelSig m) Bool :=
  exactlyStruct 1 m

/-- Membership in `exactlyStruct s r`. -/
@[simp]
theorem mem_exactlyStruct_rel {s r : ℕ} {t : Fin r → Bool} :
    t ∈ (exactlyStruct s r).rel () ↔ (Finset.univ.filter fun i ↦ t i = true).card = s :=
  Iff.rfl

/-- Membership in `naeStruct r`. -/
@[simp]
theorem mem_naeStruct_rel {r : ℕ} {t : Fin r → Bool} :
    t ∈ (naeStruct r).rel () ↔ (∃ i, t i = false) ∧ (∃ j, t j = true) :=
  Iff.rfl

/-- For `0 < s < r`, the identity map is a homomorphism `s-IN-r-SAT → r-NAE-SAT`. -/
theorem exactly_hasHom_nae {s r : ℕ} (hs : 0 < s) (hsr : s < r) :
    HasHom (exactlyStruct s r) (naeStruct r) := by
  refine ⟨⟨_root_.id, fun ⟨⟩ t ht ↦ ?_⟩⟩
  rw [mem_exactlyStruct_rel] at ht
  rw [mem_naeStruct_rel]
  constructor
  · by_contra hno
    push Not at hno
    have hfilt : (Finset.univ.filter fun i : Fin r ↦ t i = true) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases hti : t i with
      | false => exact False.elim (hno i hti)
      | true => rfl
    rw [hfilt, Finset.card_univ, Fintype.card_fin] at ht
    omega
  · have hne : (Finset.univ.filter fun i : Fin r ↦ t i = true).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨j, hj⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- `r-NAE-SAT` is not reflexive for any `r`. -/
theorem not_isReflexive_nae (r : ℕ) : ¬ (naeStruct r).IsReflexive := by
  rintro ⟨a, ha⟩
  have h := ha ()
  rw [mem_naeStruct_rel] at h
  rcases h with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  cases a <;> simp at hi hj

end Papers.arxiv_2107_05886
