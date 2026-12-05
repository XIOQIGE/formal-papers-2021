module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti and Víctor Dalmau, "Fractional
   Homomorphism, Weisfeiler-Leman Invariance, and the Sherali-Adams Hierarchy for the Constraint
   Satisfaction Problem", lipics-mfcs-2021-27, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.27.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Relational Structures, Fractional Isomorphism, and Sherali-Adams Relaxations

Core definitions for the formalization of Butti and Dalmau (LIPIcs MFCS 2021,
`doi:10.4230/LIPIcs.MFCS.2021.27`):

- Finite relational signatures `RelSignature` (with positive arities) and relational structures
  `RelStructure`, constraints `Constraint`, homomorphisms `RelHom`, isomorphisms `RelIso`,
  loopless structures `IsLoopless`, and graphs `graphSignature` / `IsGraphStructure`.
- Factor graphs `factorGraph`, factor trees `IsFTree`, tree decompositions `TreeDecomposition`,
  and bounded treewidth `HasTreewidthLt`.
- Label incidence matrices `incMatrix`, rectangular left/right/doubly stochastic matrices,
  iterated degree sequences `iteratedDegree` / `SameIteratedDegreeSeq`, and common equitable
  partitions `HasCommonEquitablePartition`.
- The `k`-th level Sherali-Adams relaxation `SASolution` / `IsSAFeasible`, the basic linear
  programming relaxation `BLPSolution` / `IsBLPFeasible`, symmetric polymorphisms
  `IsSymmetricPolymorphism`, the star transformation `starSignature` / `starStructure`, and
  the strict Sherali-Adams hierarchy `HomPolytopeIneq` / `MemSheraliAdamsLift` /
  `MemSheraliAdamsPolytope`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.lipics_mfcs_2021_27

universe u v w

/-! ### 1. Relational Signatures and Structures -/

/-- A finite relational signature consists of a finite type of relation symbols with decidable
equality, each with a positive arity. -/
structure RelSignature where
  /-- The type of relation symbols. -/
  Rel : Type u
  /-- Finiteness of the set of relation symbols. -/
  fintypeRel : Fintype Rel
  /-- Decidable equality on relation symbols. -/
  decEqRel : DecidableEq Rel
  /-- The arity of each relation symbol. -/
  arity : Rel → ℕ
  /-- Every relation symbol has positive arity. -/
  arity_pos : ∀ R, 0 < arity R

attribute [instance] RelSignature.fintypeRel RelSignature.decEqRel

/-- The maximum arity among all relation symbols in a finite signature (returning `0` on an
empty signature). -/
def RelSignature.maxArity (σ : RelSignature.{u}) : ℕ :=
  Finset.univ.sup σ.arity

/-- Every relation symbol has arity at most `σ.maxArity`. -/
theorem RelSignature.arity_le_maxArity {σ : RelSignature.{u}} (R : σ.Rel) :
    σ.arity R ≤ σ.maxArity :=
  Finset.le_sup (f := σ.arity) (Finset.mem_univ R)

/-- On a nonempty finite signature, `σ.maxArity` is positive. -/
theorem RelSignature.maxArity_pos (σ : RelSignature.{u}) (hσ : Nonempty σ.Rel) :
    0 < σ.maxArity := by
  obtain ⟨R⟩ := hσ
  exact lt_of_lt_of_le (σ.arity_pos R) (σ.arity_le_maxArity R)

/-- A relational structure over signature `σ` with universe `α`, storing for each relation
symbol `R` a finite set of `arity R`-tuples over `α`. -/
@[ext]
structure RelStructure (σ : RelSignature.{u}) (α : Type v) where
  /-- The interpretation of each relation symbol as a finite set of tuples. -/
  rel : ∀ R : σ.Rel, Finset (Fin (σ.arity R) → α)

/-- A constraint `R(a)` of a relational structure `A`. -/
@[ext]
structure Constraint {σ : RelSignature.{u}} {α : Type v} (A : RelStructure σ α) where
  /-- The relation symbol of the constraint. -/
  rel : σ.Rel
  /-- The tuple of universe elements occurring in the constraint. -/
  tuple : Fin (σ.arity rel) → α
  /-- Membership of the tuple in the relation. -/
  mem : tuple ∈ A.rel rel

/-- Equivalence between `Constraint A` and the dependent sigma type of relation-tuple pairs. -/
def constraintEquivSigma {σ : RelSignature.{u}} {α : Type v} (A : RelStructure σ α) :
    Constraint A ≃ Σ R : σ.Rel, {t : Fin (σ.arity R) → α // t ∈ A.rel R} where
  toFun c := ⟨c.rel, ⟨c.tuple, c.mem⟩⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨R, ⟨t, ht⟩⟩; rfl

instance instFintypeConstraint {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) : Fintype (Constraint A) :=
  Fintype.ofEquiv _ (constraintEquivSigma A).symm

instance instDecidableEqConstraint {σ : RelSignature.{u}} {α : Type v}
    [DecidableEq α] (A : RelStructure σ α) : DecidableEq (Constraint A) :=
  (constraintEquivSigma A).decidableEq

/-- The finite set of universe elements occurring in a constraint `c`. -/
def constraintVars {σ : RelSignature.{u}} {α : Type v} [DecidableEq α]
    {A : RelStructure σ α} (c : Constraint A) : Finset α :=
  Finset.univ.image c.tuple

/-- Every coordinate of `c.tuple` belongs to `constraintVars c`. -/
theorem tuple_mem_constraintVars {σ : RelSignature.{u}} {α : Type v} [DecidableEq α]
    {A : RelStructure σ α} (c : Constraint A) (i : Fin (σ.arity c.rel)) :
    c.tuple i ∈ constraintVars c :=
  Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩

/-- An element belongs to `constraintVars c` iff it occurs as a coordinate of `c.tuple`. -/
theorem mem_constraintVars_iff {σ : RelSignature.{u}} {α : Type v} [DecidableEq α]
    {A : RelStructure σ α} {c : Constraint A} {a : α} :
    a ∈ constraintVars c ↔ ∃ i : Fin (σ.arity c.rel), c.tuple i = a := by
  simp only [constraintVars, Finset.mem_image, Finset.mem_univ, true_and]

/-- The set of variables occurring in any constraint is nonempty since arities are positive. -/
theorem constraintVars_nonempty {σ : RelSignature.{u}} {α : Type v} [DecidableEq α]
    {A : RelStructure σ α} (c : Constraint A) : (constraintVars c).Nonempty :=
  ⟨c.tuple ⟨0, σ.arity_pos c.rel⟩, tuple_mem_constraintVars c _⟩

/-- The number of distinct variables in a constraint is at most its relation's arity. -/
theorem card_constraintVars_le {σ : RelSignature.{u}} {α : Type v} [DecidableEq α]
    {A : RelStructure σ α} (c : Constraint A) : (constraintVars c).card ≤ σ.arity c.rel := by
  calc (constraintVars c).card
      ≤ (Finset.univ : Finset (Fin (σ.arity c.rel))).card := Finset.card_image_le
    _ = σ.arity c.rel := Finset.card_fin _

/-- A structure is loopless if no constraint contains repeated elements. -/
def IsLoopless {σ : RelSignature.{u}} {α : Type v} (A : RelStructure σ α) : Prop :=
  ∀ (R : σ.Rel) (t : Fin (σ.arity R) → α), t ∈ A.rel R → Function.Injective t

/-! ### 2. Homomorphisms and Isomorphisms -/

/-- A homomorphism between two `σ`-structures. -/
@[ext]
structure RelHom {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    (A : RelStructure σ α) (B : RelStructure σ β) where
  /-- The underlying map on universes. -/
  toFun : α → β
  /-- Preservation of every relation. -/
  map_rel : ∀ {R : σ.Rel} {t : Fin (σ.arity R) → α}, t ∈ A.rel R → (toFun ∘ t) ∈ B.rel R

instance instFunLikeRelHom {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    {A : RelStructure σ α} {B : RelStructure σ β} : FunLike (RelHom A B) α β where
  coe := RelHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The identity homomorphism on a relational structure. -/
def RelHom.id {σ : RelSignature.{u}} {α : Type v} (A : RelStructure σ α) : RelHom A A where
  toFun := _root_.id
  map_rel ht := ht

/-- Composition of relational structure homomorphisms. -/
def RelHom.comp {σ : RelSignature.{u}} {α β γ : Type*}
    {A : RelStructure σ α} {B : RelStructure σ β} {C : RelStructure σ γ}
    (g : RelHom B C) (f : RelHom A B) : RelHom A C where
  toFun := g.toFun ∘ f.toFun
  map_rel ht := g.map_rel (f.map_rel ht)

/-- Action of a homomorphism on constraints. -/
def RelHom.mapConstraint {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    {A : RelStructure σ α} {B : RelStructure σ β} (h : RelHom A B) (c : Constraint A) :
    Constraint B where
  rel := c.rel
  tuple := h.toFun ∘ c.tuple
  mem := h.map_rel c.mem

/-- `IsHomomorphic A B` holds when there exists a homomorphism from `A` to `B`. -/
def IsHomomorphic {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    (A : RelStructure σ α) (B : RelStructure σ β) : Prop :=
  Nonempty (RelHom A B)

/-- Reflexivity of `IsHomomorphic`. -/
theorem IsHomomorphic.refl {σ : RelSignature.{u}} {α : Type v} (A : RelStructure σ α) :
    IsHomomorphic A A :=
  ⟨RelHom.id A⟩

/-- Transitivity of `IsHomomorphic`. -/
theorem IsHomomorphic.trans {σ : RelSignature.{u}} {α β γ : Type*}
    {A : RelStructure σ α} {B : RelStructure σ β} {C : RelStructure σ γ}
    (h₁ : IsHomomorphic A B) (h₂ : IsHomomorphic B C) : IsHomomorphic A C :=
  let ⟨f⟩ := h₁
  let ⟨g⟩ := h₂
  ⟨g.comp f⟩

/-- The number of homomorphisms from `A` to `B`. -/
noncomputable def homCount {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    (A : RelStructure σ α) (B : RelStructure σ β) : ℕ :=
  Nat.card (RelHom A B)

/-- An isomorphism between two `σ`-structures. -/
@[ext]
structure RelIso {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    (A : RelStructure σ α) (B : RelStructure σ β) where
  /-- The underlying bijection on universes. -/
  toEquiv : α ≃ β
  /-- Preservation and reflection of every relation. -/
  map_rel_iff : ∀ {R : σ.Rel} {t : Fin (σ.arity R) → α},
    (toEquiv ∘ t) ∈ B.rel R ↔ t ∈ A.rel R

/-- The forward homomorphism of an isomorphism. -/
def RelIso.toRelHom {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    {A : RelStructure σ α} {B : RelStructure σ β} (e : RelIso A B) : RelHom A B where
  toFun := e.toEquiv
  map_rel ht := e.map_rel_iff.2 ht

/-- The inverse of a relational structure isomorphism. -/
def RelIso.symm {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    {A : RelStructure σ α} {B : RelStructure σ β} (e : RelIso A B) : RelIso B A where
  toEquiv := e.toEquiv.symm
  map_rel_iff {R t} := by
    have hcomp : e.toEquiv ∘ (e.toEquiv.symm ∘ t) = t := by
      funext i
      exact e.toEquiv.apply_symm_apply (t i)
    rw [← e.map_rel_iff, hcomp]

/-- Reindex a relational structure along an equivalence of universes. -/
noncomputable def RelStructure.reindex {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    (A : RelStructure σ α) (e : α ≃ β) : RelStructure σ β where
  rel R := by
    classical
    exact (A.rel R).image (fun t ↦ e ∘ t)

/-- A structure is isomorphic to its reindexing along any equivalence. -/
noncomputable def RelStructure.reindexIso {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    (A : RelStructure σ α) (e : α ≃ β) : RelIso A (A.reindex e) where
  toEquiv := e
  map_rel_iff {R t} := by
    classical
    simp only [RelStructure.reindex, Finset.mem_image]
    constructor
    · rintro ⟨t', ht', heq⟩
      have htt' : t' = t := funext fun i ↦ e.injective (congrFun heq i)
      exact htt' ▸ ht'
    · intro ht
      exact ⟨t, ht, rfl⟩

/-- Isomorphic structures have the same homomorphism counts from any source structure. -/
theorem homCount_congr_right {σ : RelSignature.{u}} {α β γ : Type*}
    (A : RelStructure σ α) {B : RelStructure σ β} {C : RelStructure σ γ} (e : RelIso B C) :
    homCount A B = homCount A C := by
  unfold homCount
  apply Nat.card_congr
  exact
    { toFun := fun f ↦ e.toRelHom.comp f
      invFun := fun g ↦ e.symm.toRelHom.comp g
      left_inv := fun f ↦ by
        ext a
        exact e.toEquiv.symm_apply_apply (f a)
      right_inv := fun g ↦ by
        ext a
        exact e.toEquiv.apply_symm_apply (g a) }

/-- Isomorphic source structures have the same homomorphism counts to any target structure. -/
theorem homCount_congr_left {σ : RelSignature.{u}} {α β γ : Type*}
    {A : RelStructure σ α} {B : RelStructure σ β} (e : RelIso A B) (C : RelStructure σ γ) :
    homCount A C = homCount B C := by
  unfold homCount
  apply Nat.card_congr
  exact
    { toFun := fun f ↦ f.comp e.symm.toRelHom
      invFun := fun g ↦ g.comp e.toRelHom
      left_inv := fun f ↦ by
        ext a
        exact congrArg f (e.toEquiv.symm_apply_apply a)
      right_inv := fun g ↦ by
        ext b
        exact congrArg g (e.toEquiv.apply_symm_apply b) }

/-! ### 3. Graphs as Relational Structures -/

/-- The signature of graphs: a single binary relation symbol. -/
abbrev graphSignature : RelSignature.{0} where
  Rel := Unit
  fintypeRel := inferInstance
  decEqRel := inferInstance
  arity _ := 2
  arity_pos _ := by omega

/-- A relational structure over `graphSignature` is a graph if its binary relation is symmetric
and irreflexive. -/
def IsGraphStructure {α : Type v} (A : RelStructure graphSignature α) : Prop :=
  (∀ u v : α, ![u, v] ∈ A.rel () → ![v, u] ∈ A.rel ()) ∧
    ∀ u : α, ![u, u] ∉ A.rel ()

/-- The 0-1 adjacency matrix of a structure over `graphSignature`. -/
noncomputable def adjMatrix {α : Type v} (A : RelStructure graphSignature α) :
    Matrix α α ℝ := by
  classical
  exact Matrix.of fun u v ↦ if ![u, v] ∈ A.rel () then 1 else 0

/-! ### 4. Factor Graphs, Factor Trees, and Tree Decompositions -/

/-- The bipartite factor graph of a relational structure `A` on `α ⊕ Constraint A`. -/
def factorGraph {σ : RelSignature.{u}} {α : Type v} (A : RelStructure σ α) :
    SimpleGraph (α ⊕ Constraint A) where
  Adj x y :=
    match x, y with
    | .inl a, .inr c => ∃ i : Fin (σ.arity c.rel), c.tuple i = a
    | .inr c, .inl a => ∃ i : Fin (σ.arity c.rel), c.tuple i = a
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- A relational structure is a factor tree (ftree) if its factor graph is a tree. -/
def IsFTree {σ : RelSignature.{u}} {α : Type v} (A : RelStructure σ α) : Prop :=
  (factorGraph A).IsTree

/-- A tree decomposition of a relational structure `A` indexed by a tree on `ι`. -/
@[ext]
structure TreeDecomposition {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (ι : Type w) where
  /-- The index tree. -/
  tree : SimpleGraph ι
  /-- The index graph is a tree. -/
  isTree : tree.IsTree
  /-- The bag of universe elements at each tree node. -/
  bag : ι → Finset α
  /-- Every universe element belongs to at least one bag. -/
  exists_mem_bag : ∀ a : α, ∃ v : ι, a ∈ bag v
  /-- Every constraint's elements are contained in at least one bag. -/
  exists_constraint_mem_bag : ∀ c : Constraint A, ∃ v : ι, ∀ i, c.tuple i ∈ bag v
  /-- For every universe element `a`, the nodes whose bags contain `a` induce a connected
  subtree. -/
  preconnected_bag : ∀ a : α, (tree.induce {v | a ∈ bag v}).Preconnected

/-- The width of a finite tree decomposition: maximum bag size minus one. -/
def TreeDecomposition.width {σ : RelSignature.{u}} {α : Type v} {ι : Type w} [Fintype ι]
    {A : RelStructure σ α} (D : TreeDecomposition A ι) : ℕ :=
  (Finset.univ.sup fun v ↦ (D.bag v).card) - 1

/-- For positive `k`, a finite tree decomposition has width `< k` iff every bag has cardinality
at most `k`. -/
theorem TreeDecomposition.width_lt_iff {σ : RelSignature.{u}} {α : Type v} {ι : Type w}
    [Fintype ι] {A : RelStructure σ α} (D : TreeDecomposition A ι) {k : ℕ} (hk : 0 < k) :
    D.width < k ↔ ∀ v : ι, (D.bag v).card ≤ k := by
  unfold TreeDecomposition.width
  constructor
  · intro h v
    have hle : (D.bag v).card ≤ Finset.univ.sup fun w ↦ (D.bag w).card :=
      Finset.le_sup (f := fun w ↦ (D.bag w).card) (Finset.mem_univ v)
    omega
  · intro h
    have hsup : (Finset.univ.sup fun w ↦ (D.bag w).card) ≤ k :=
      Finset.sup_le fun w _ ↦ h w
    omega

/-- A structure has treewidth strictly less than `k` if it admits a finite tree decomposition
of width `< k`. -/
def HasTreewidthLt {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (D : TreeDecomposition A (Fin n)), D.width < k

/-! ### 5. Labels, Incidence Matrices, and Stochastic Matrices -/

/-- A label `(S, R)` consists of a relation symbol `R` and a subset `S ⊆ Fin (arity R)` of
argument positions. -/
@[ext]
structure Label (σ : RelSignature.{u}) where
  /-- The relation symbol. -/
  rel : σ.Rel
  /-- The subset of argument positions. -/
  pos : Finset (Fin (σ.arity rel))

/-- Equivalence between `Label σ` and the dependent sigma type of relation-subset pairs. -/
def labelEquivSigma (σ : RelSignature.{u}) :
    Label σ ≃ Σ R : σ.Rel, Finset (Fin (σ.arity R)) where
  toFun l := ⟨l.rel, l.pos⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv l := by cases l; rfl
  right_inv p := by cases p; rfl

instance instFintypeLabel (σ : RelSignature.{u}) : Fintype (Label σ) :=
  Fintype.ofEquiv _ (labelEquivSigma σ).symm

instance instDecidableEqLabel (σ : RelSignature.{u}) :
    DecidableEq (Label σ) :=
  (labelEquivSigma σ).decidableEq

/-- `HasLabel A a c l` holds when `M_A[a, c] = l`, i.e., `c` has relation symbol `l.rel` and
the positions where `a` occurs in `c.tuple` are precisely `l.pos`. -/
def HasLabel {σ : RelSignature.{u}} {α : Type v} (A : RelStructure σ α)
    (a : α) (c : Constraint A) (l : Label σ) : Prop :=
  ∃ hR : c.rel = l.rel, ∀ i : Fin (σ.arity c.rel), c.tuple i = a ↔ (hR ▸ i) ∈ l.pos

/-- The exact label `M_A[a, c]` of a universe element `a` and a constraint `c`. -/
noncomputable def matrixLabel {σ : RelSignature.{u}} {α : Type v} (A : RelStructure σ α)
    (a : α) (c : Constraint A) : Label σ :=
  ⟨c.rel, @Finset.filter _ (fun i ↦ c.tuple i = a) (Classical.decPred _) Finset.univ⟩

/-- `HasLabel A a c l` holds iff `matrixLabel A a c = l`. -/
theorem hasLabel_iff_matrixLabel_eq {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (a : α) (c : Constraint A) (l : Label σ) :
    HasLabel A a c l ↔ matrixLabel A a c = l := by
  constructor
  · rintro ⟨hR, hpos⟩
    cases l with | mk R S =>
    dsimp only at hR hpos
    subst hR
    dsimp only [matrixLabel]
    congr 1
    ext i
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨fun h ↦ (hpos i).1 h.2, fun h ↦ ⟨Finset.mem_univ i, (hpos i).2 h⟩⟩
  · rintro rfl
    dsimp only [HasLabel, matrixLabel]
    refine ⟨rfl, fun i ↦ ?_⟩
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨fun h ↦ ⟨Finset.mem_univ i, h⟩, fun h ↦ h.2⟩

/-- The 0-1 incidence matrix `M_A^l` for a label `l`. -/
noncomputable def incMatrix {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (l : Label σ) : Matrix α (Constraint A) ℝ :=
  Matrix.of fun a c ↦ @ite ℝ (HasLabel A a c l) (Classical.propDecidable _) 1 0

/-- Evaluation of `incMatrix` at an entry `(a, c)`. -/
theorem incMatrix_apply_of_hasLabel {σ : RelSignature.{u}} {α : Type v}
    {A : RelStructure σ α} {l : Label σ} {a : α} {c : Constraint A} (h : HasLabel A a c l) :
    incMatrix A l a c = 1 := by
  simp [incMatrix, h]

/-- Evaluation of `incMatrix` when the entry does not carry label `l`. -/
theorem incMatrix_apply_of_not_hasLabel {σ : RelSignature.{u}} {α : Type v}
    {A : RelStructure σ α} {l : Label σ} {a : α} {c : Constraint A}
    (h : ¬HasLabel A a c l) : incMatrix A l a c = 0 := by
  simp [incMatrix, h]

/-- A real rectangular matrix is left (column) stochastic if all entries are nonnegative and
every column sums to `1`. -/
def IsLeftStochastic {β : Type w} {α : Type v} [Fintype β] (M : Matrix β α ℝ) : Prop :=
  (∀ b a, 0 ≤ M b a) ∧ ∀ a, ∑ b : β, M b a = 1

/-- A real rectangular matrix is right (row) stochastic if all entries are nonnegative and
every row sums to `1`. -/
def IsRightStochastic {β : Type w} {α : Type v} [Fintype α] (M : Matrix β α ℝ) : Prop :=
  (∀ b a, 0 ≤ M b a) ∧ ∀ b, ∑ a : α, M b a = 1

/-- A real matrix is doubly stochastic if it is both left and right stochastic. -/
def IsDoublyStochastic {β : Type w} {α : Type v} [Fintype α] [Fintype β]
    (M : Matrix β α ℝ) : Prop :=
  IsLeftStochastic M ∧ IsRightStochastic M

/-- The product of two left stochastic matrices is left stochastic. -/
theorem IsLeftStochastic.mul {α β γ : Type*} [Fintype β] [Fintype γ]
    {M : Matrix γ β ℝ} {N : Matrix β α ℝ}
    (hM : IsLeftStochastic M) (hN : IsLeftStochastic N) :
    IsLeftStochastic (M * N) := by
  refine ⟨fun c a ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hM.1 c b) (hN.1 b a), fun a ↦ ?_⟩
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  calc
    ∑ b : β, ∑ c : γ, M c b * N b a
        = ∑ b : β, (∑ c : γ, M c b) * N b a := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ b : β, N b a := by
          refine Finset.sum_congr rfl fun b _ ↦ by rw [hM.2 b, one_mul]
    _ = 1 := hN.2 a

/-- The transpose of a doubly stochastic matrix is doubly stochastic. -/
theorem IsDoublyStochastic.transpose {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix β α ℝ} (hM : IsDoublyStochastic M) :
    IsDoublyStochastic Mᵀ :=
  ⟨⟨fun a b ↦ hM.1.1 b a, fun b ↦ hM.2.2 b⟩, ⟨fun a b ↦ hM.1.1 b a, fun a ↦ hM.1.2 a⟩⟩

/-- The identity matrix is doubly stochastic. -/
theorem isDoublyStochastic_one {α : Type*} [Fintype α] [DecidableEq α] :
    IsDoublyStochastic (1 : Matrix α α ℝ) := by
  refine ⟨⟨fun i j ↦ ?_, fun j ↦ ?_⟩, ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply]
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply]

/-! ### 6. Iterated Degree Sequence, Equitable Partitions, and Fractional Isomorphism -/

/-- The color type at round `k` of the iterated degree refinement for signature `σ`. -/
@[expose] def IteratedColor (σ : RelSignature.{u}) : ℕ → Type u
  | 0 => PUnit.{u + 1} ⊕ PUnit.{u + 1}
  | k + 1 => Multiset (Label σ × IteratedColor σ k)

/-- The `k`-th iterated degree `δ_k^A(x)` of an element `x ∈ A ⊕ C_A`. -/
noncomputable def iteratedDegree {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) :
    (k : ℕ) → α ⊕ Constraint A → IteratedColor σ k
  | 0, .inl _ => .inl PUnit.unit
  | 0, .inr _ => .inr PUnit.unit
  | k + 1, .inl a =>
      (Finset.univ : Finset (Constraint A)).val.map fun c ↦
        (matrixLabel A a c, iteratedDegree A k (.inr c))
  | k + 1, .inr c =>
      (Finset.univ : Finset α).val.map fun a ↦
        (matrixLabel A a c, iteratedDegree A k (.inl a))

/-- Two structures `A` and `B` have the same iterated degree sequence if for every `k ≥ 0`
the multisets of round-`k` iterated degrees on `A ⊕ C_A` and `B ⊕ C_B` agree. -/
def SameIteratedDegreeSeq {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    (A : RelStructure σ α) (B : RelStructure σ β) : Prop :=
  ∀ k : ℕ,
    (Finset.univ : Finset (α ⊕ Constraint A)).val.map (iteratedDegree A k) =
      (Finset.univ : Finset (β ⊕ Constraint B)).val.map (iteratedDegree B k)

/-- `HasCommonEquitablePartition A B` holds if `A` and `B` admit equitable partitions with
the same index sets, matching block sizes, and identical parameters `c_{i,j}^l` and
`d_{j,i}^l`. -/
def HasCommonEquitablePartition {σ : RelSignature.{u}}
    {α : Type v} {β : Type w}
    (A : RelStructure σ α) (B : RelStructure σ β) : Prop :=
  ∃ (m n : ℕ) (pA : α → Fin m) (pB : β → Fin m)
    (qA : Constraint A → Fin n) (qB : Constraint B → Fin n)
    (cParam : Fin m → Fin n → Label σ → ℕ)
    (dParam : Fin n → Fin m → Label σ → ℕ),
    (∀ i, Nat.card {a : α // pA a = i} = Nat.card {b : β // pB b = i}) ∧
    (∀ j, Nat.card {c : Constraint A // qA c = j} =
          Nat.card {c : Constraint B // qB c = j}) ∧
    (∀ i a j l, pA a = i →
      Nat.card {c : Constraint A // qA c = j ∧ HasLabel A a c l} = cParam i j l) ∧
    (∀ i b j l, pB b = i →
      Nat.card {c : Constraint B // qB c = j ∧ HasLabel B b c l} = cParam i j l) ∧
    (∀ j c i l, qA c = j →
      Nat.card {a : α // pA a = i ∧ HasLabel A a c l} = dParam j i l) ∧
    (∀ j c i l, qB c = j →
      Nat.card {b : β // pB b = i ∧ HasLabel B b c l} = dParam j i l)

/-- Fractional isomorphism `A ≡_1 B` defined via doubly stochastic intertwining matrices. -/
def FracIso {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    (A : RelStructure σ α) (B : RelStructure σ β) : Prop :=
  ∃ (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
    IsDoublyStochastic X ∧ IsDoublyStochastic Y ∧
    ∀ l : Label σ,
      X * incMatrix A l = incMatrix B l * Y ∧
      incMatrix A l * Yᵀ = Xᵀ * incMatrix B l

/-! ### 7. The Sherali-Adams System `SA^k`, BLP, and Symmetric Polymorphisms -/

/-- A feasible solution to the `k`-th level Sherali-Adams relaxation `SA^k(A, B)` of the
homomorphism problem. -/
structure SASolution {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [Fintype β] [DecidableEq β] (k : ℕ)
    (A : RelStructure σ α) (B : RelStructure σ β) where
  /-- Local probability distribution on partial maps from `V` (`1 ≤ |V| ≤ k`) to `β`. -/
  pVar : ∀ (V : Finset α), 1 ≤ V.card → V.card ≤ k → (↥V → β) → ℝ
  /-- Local probability distribution on partial maps from a constraint's scope to `β`. -/
  pCon : ∀ (c : Constraint A), (↥(constraintVars c) → β) → ℝ
  /-- Nonnegativity of `pVar`. -/
  pVar_nonneg : ∀ V h1 hk f, 0 ≤ pVar V h1 hk f
  /-- Upper bound `≤ 1` on `pVar`. -/
  pVar_le_one : ∀ V h1 hk f, pVar V h1 hk f ≤ 1
  /-- Nonnegativity of `pCon`. -/
  pCon_nonneg : ∀ c f, 0 ≤ pCon c f
  /-- Upper bound `≤ 1` on `pCon`. -/
  pCon_le_one : ∀ c f, pCon c f ≤ 1
  /-- (SA1): normalization of `pVar`. -/
  sa1 : ∀ (V : Finset α) (h1 : 1 ≤ V.card) (hk : V.card ≤ k), ∑ f : ↥V → β, pVar V h1 hk f = 1
  /-- (SA2): marginal consistency among variable sets `U ⊆ V`. -/
  sa2 : ∀ (U V : Finset α) (hU1 : 1 ≤ U.card) (hVk : V.card ≤ k) (hUV : U ⊆ V) (f : ↥U → β),
    pVar U hU1 ((Finset.card_le_card hUV).trans hVk) f =
      ∑ g ∈ (Finset.univ : Finset (↥V → β)).filter
        (fun g ↦ ∀ u : ↥U, g ⟨u.1, hUV u.2⟩ = f u),
        pVar V (hU1.trans (Finset.card_le_card hUV)) hVk g
  /-- (SA3): marginal consistency between `pVar` and `pCon`. -/
  sa3 : ∀ (c : Constraint A) (U : Finset α) (hU1 : 1 ≤ U.card) (hUk : U.card ≤ k)
    (hUc : U ⊆ constraintVars c) (f : ↥U → β),
    pVar U hU1 hUk f =
      ∑ g ∈ (Finset.univ : Finset (↥(constraintVars c) → β)).filter
        (fun g ↦ ∀ u : ↥U, g ⟨u.1, hUc u.2⟩ = f u),
        pCon c g
  /-- (SA4): zero weight on constraint assignments that do not land in `B.rel c.rel`. -/
  sa4 : ∀ (c : Constraint A) (f : ↥(constraintVars c) → β),
    (fun i ↦ f ⟨c.tuple i, tuple_mem_constraintVars c i⟩) ∉ B.rel c.rel → pCon c f = 0

/-- `IsSAFeasible k A B` holds if `SA^k(A, B)` has a feasible solution. -/
def IsSAFeasible {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [Fintype β] [DecidableEq β] (k : ℕ)
    (A : RelStructure σ α) (B : RelStructure σ β) : Prop :=
  Nonempty (SASolution k A B)

/-- A feasible solution to the Basic Linear Programming relaxation `BLP(A, B)`. -/
structure BLPSolution {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [Fintype β] [DecidableEq β] (A : RelStructure σ α) (B : RelStructure σ β) where
  /-- Variable distributions `p_a(b)`. -/
  pVar : α → β → ℝ
  /-- Constraint distributions `p_{R(a)}(t)` over tuples `t ∈ R(B)`. -/
  pCon : ∀ (c : Constraint A), {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel} → ℝ
  /-- Nonnegativity of `pVar`. -/
  pVar_nonneg : ∀ a b, 0 ≤ pVar a b
  /-- Nonnegativity of `pCon`. -/
  pCon_nonneg : ∀ c t, 0 ≤ pCon c t
  /-- Normalization of `pVar`. -/
  pVar_sum : ∀ a, ∑ b : β, pVar a b = 1
  /-- Normalization of `pCon`. -/
  pCon_sum : ∀ c, ∑ t : {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel}, pCon c t = 1
  /-- Coordinatewise marginal consistency of `pCon` with `pVar`. -/
  marginal : ∀ (c : Constraint A) (i : Fin (σ.arity c.rel)) (b : β),
    pVar (c.tuple i) b =
      ∑ t : {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel},
        if t.1 i = b then pCon c t else 0

/-- `IsBLPFeasible A B` holds if `BLP(A, B)` has a feasible solution. -/
def IsBLPFeasible {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [Fintype β] [DecidableEq β] (A : RelStructure σ α) (B : RelStructure σ β) : Prop :=
  Nonempty (BLPSolution A B)

/-- An `m`-ary symmetric polymorphism of `B`: a map `f : (Fin m → β) → β` that is invariant
under permutations of its arguments and preserves every relation of `B` coordinatewise. -/
def IsSymmetricPolymorphism {σ : RelSignature.{u}} {β : Type w}
    (B : RelStructure σ β) (m : ℕ) (f : (Fin m → β) → β) : Prop :=
  (∀ (τ : Equiv.Perm (Fin m)) (x : Fin m → β), f (x ∘ τ) = f x) ∧
  (∀ (R : σ.Rel) (t : Fin m → Fin (σ.arity R) → β),
    (∀ i : Fin m, t i ∈ B.rel R) → (fun s ↦ f (fun i ↦ t i s)) ∈ B.rel R)

/-! ### 8. The Star Transformation `*_k` -/

/-- The relation symbols of the star-transformed signature `σ_k^*`. -/
inductive StarRel (σ : RelSignature.{u}) (k : ℕ) : Type u where
  /-- Unary equality-pattern relation `T_{j, S}` on `j`-tuples (`1 ≤ j ≤ k`). -/
  | tupleEq (j : Fin k) (S : Finset (Fin (j.1 + 1)))
  /-- Binary projection relation `T_{j, i}` from `j`-tuples to `j'`-tuples. -/
  | tupleProj (j j' : Fin k) (idx : Fin (j'.1 + 1) → Fin (j.1 + 1))
  /-- Unary equality-pattern relation `R_S` on `R`-constraints. -/
  | conEq (R : σ.Rel) (S : Finset (Fin (σ.arity R)))
  /-- Binary projection relation `R_i` from `R`-constraints to `j`-tuples. -/
  | conProj (R : σ.Rel) (j : Fin k) (idx : Fin (j.1 + 1) → Fin (σ.arity R))

/-- Equivalence of `StarRel σ k` with a finite nested sum of sigma types. -/
def starRelEquiv (σ : RelSignature.{u}) (k : ℕ) :
    StarRel σ k ≃
      ((Σ j : Fin k, Finset (Fin (j.1 + 1))) ⊕
        (Σ p : Fin k × Fin k, Fin (p.2.1 + 1) → Fin (p.1.1 + 1))) ⊕
      ((Σ R : σ.Rel, Finset (Fin (σ.arity R))) ⊕
        (Σ p : σ.Rel × Fin k, Fin (p.2.1 + 1) → Fin (σ.arity p.1))) where
  toFun
    | .tupleEq j S => .inl (.inl ⟨j, S⟩)
    | .tupleProj j j' idx => .inl (.inr ⟨(j, j'), idx⟩)
    | .conEq R S => .inr (.inl ⟨R, S⟩)
    | .conProj R j idx => .inr (.inr ⟨(R, j), idx⟩)
  invFun
    | .inl (.inl ⟨j, S⟩) => .tupleEq j S
    | .inl (.inr ⟨(j, j'), idx⟩) => .tupleProj j j' idx
    | .inr (.inl ⟨R, S⟩) => .conEq R S
    | .inr (.inr ⟨(R, j), idx⟩) => .conProj R j idx
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨j, S⟩ | ⟨⟨j, j'⟩, idx⟩) | (⟨R, S⟩ | ⟨⟨R, j⟩, idx⟩) <;> rfl

instance instFintypeStarRel (σ : RelSignature.{u}) (k : ℕ) :
    Fintype (StarRel σ k) :=
  Fintype.ofEquiv _ (starRelEquiv σ k).symm

instance instDecidableEqStarRel (σ : RelSignature.{u}) (k : ℕ) :
    DecidableEq (StarRel σ k) := by
  intro a b
  cases a <;> cases b
  · rename_i j₁ S₁ j₂ S₂
    by_cases hj : j₁ = j₂
    · subst hj
      by_cases hS : S₁ = S₂
      · exact isTrue (by rw [hS])
      · exact isFalse fun h ↦ hS (by cases h; rfl)
    · exact isFalse fun h ↦ hj (by cases h; rfl)
  · exact isFalse fun h ↦ by cases h
  · exact isFalse fun h ↦ by cases h
  · exact isFalse fun h ↦ by cases h
  · exact isFalse fun h ↦ by cases h
  · rename_i j₁ j₁' i₁ j₂ j₂' i₂
    by_cases hj : j₁ = j₂
    · subst hj
      by_cases hj' : j₁' = j₂'
      · subst hj'
        by_cases hi : i₁ = i₂
        · exact isTrue (by rw [hi])
        · exact isFalse fun h ↦ hi (by cases h; rfl)
      · exact isFalse fun h ↦ hj' (by cases h; rfl)
    · exact isFalse fun h ↦ hj (by cases h; rfl)
  · exact isFalse fun h ↦ by cases h
  · exact isFalse fun h ↦ by cases h
  · exact isFalse fun h ↦ by cases h
  · exact isFalse fun h ↦ by cases h
  · rename_i R₁ S₁ R₂ S₂
    by_cases hR : R₁ = R₂
    · subst hR
      by_cases hS : S₁ = S₂
      · exact isTrue (by rw [hS])
      · exact isFalse fun h ↦ hS (by cases h; rfl)
    · exact isFalse fun h ↦ hR (by cases h; rfl)
  · exact isFalse fun h ↦ by cases h
  · exact isFalse fun h ↦ by cases h
  · exact isFalse fun h ↦ by cases h
  · exact isFalse fun h ↦ by cases h
  · rename_i R₁ j₁ i₁ R₂ j₂ i₂
    by_cases hR : R₁ = R₂
    · subst hR
      by_cases hj : j₁ = j₂
      · subst hj
        by_cases hi : i₁ = i₂
        · exact isTrue (by rw [hi])
        · exact isFalse fun h ↦ hi (by cases h; rfl)
      · exact isFalse fun h ↦ hj (by cases h; rfl)
    · exact isFalse fun h ↦ hR (by cases h; rfl)

/-- The star-transformed signature `σ_k^*`. -/
abbrev starSignature (σ : RelSignature.{u}) (k : ℕ) : RelSignature.{u} where
  Rel := StarRel σ k
  fintypeRel := instFintypeStarRel σ k
  decEqRel := instDecidableEqStarRel σ k
  arity
    | .tupleEq _ _ => 1
    | .tupleProj _ _ _ => 2
    | .conEq _ _ => 1
    | .conProj _ _ _ => 2
  arity_pos R := by cases R <;> exact Nat.zero_lt_succ _

/-- The universe `A_k^* = (⋃_{1 ≤ j ≤ k} A^j) ∪ C_A` of the star-transformed structure. -/
inductive StarCarrier {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (k : ℕ) : Type (max u v) where
  /-- A `j`-tuple of elements of `A`, where `j = idx.1 + 1 ∈ {1, ..., k}`. -/
  | tuple (j : Fin k) (t : Fin (j.1 + 1) → α)
  /-- A constraint `R(a)` of `A`. -/
  | constraint (c : Constraint A)

/-- Equivalence of `StarCarrier A k` with `(Σ j : Fin k, Fin (j.1 + 1) → α) ⊕ Constraint A`. -/
def starCarrierEquiv {σ : RelSignature.{u}} {α : Type v} (A : RelStructure σ α) (k : ℕ) :
    StarCarrier A k ≃ (Σ j : Fin k, Fin (j.1 + 1) → α) ⊕ Constraint A where
  toFun
    | .tuple j t => .inl ⟨j, t⟩
    | .constraint c => .inr c
  invFun
    | .inl ⟨j, t⟩ => .tuple j t
    | .inr c => .constraint c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨j, t⟩ | c <;> rfl

instance instFintypeStarCarrier {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) (k : ℕ) :
    Fintype (StarCarrier A k) :=
  Fintype.ofEquiv _ (starCarrierEquiv A k).symm

instance instDecidableEqStarCarrier {σ : RelSignature.{u}}
    {α : Type v} [DecidableEq α] (A : RelStructure σ α) (k : ℕ) :
    DecidableEq (StarCarrier A k) :=
  (starCarrierEquiv A k).decidableEq

/-- The star-transformed structure `A_k^*` over `starSignature σ k`. -/
noncomputable def starStructure {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) (k : ℕ) :
    RelStructure (starSignature σ k) (StarCarrier A k) where
  rel
    | .tupleEq j S =>
      @Finset.filter _
        (fun u : Fin 1 → StarCarrier A k ↦
          ∃ t : Fin (j.1 + 1) → α, u 0 = .tuple j t ∧ ∀ i ∈ S, ∀ i' ∈ S, t i = t i')
        (Classical.decPred _) Finset.univ
    | .tupleProj j j' idx =>
      @Finset.filter _
        (fun u : Fin 2 → StarCarrier A k ↦
          ∃ t : Fin (j.1 + 1) → α, u 0 = .tuple j t ∧ u 1 = .tuple j' (t ∘ idx))
        (Classical.decPred _) Finset.univ
    | .conEq R S =>
      @Finset.filter _
        (fun u : Fin 1 → StarCarrier A k ↦
          ∃ (t : Fin (σ.arity R) → α) (ht : t ∈ A.rel R),
            u 0 = .constraint ⟨R, t, ht⟩ ∧ ∀ i ∈ S, ∀ i' ∈ S, t i = t i')
        (Classical.decPred _) Finset.univ
    | .conProj R j idx =>
      @Finset.filter _
        (fun u : Fin 2 → StarCarrier A k ↦
          ∃ (t : Fin (σ.arity R) → α) (ht : t ∈ A.rel R),
            u 0 = .constraint ⟨R, t, ht⟩ ∧ u 1 = .tuple j (t ∘ idx))
        (Classical.decPred _) Finset.univ

/-- The `k`-th level fractional isomorphism relation `A ≡_k B`, defined as `A_k^* ≡_1 B_k^*`. -/
def FracIsoK {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    (k : ℕ) (A : RelStructure σ α) (B : RelStructure σ β) : Prop :=
  FracIso (starStructure A k) (starStructure B k)

/-! ### 9. The Strict Sherali-Adams Hierarchy `P_L^k` and `P^k` (Appendix A) -/

/-- A linear inequality `∑ i, coeff i * x_i ≥ rhs` over variables `α × β` in the initial
homomorphism polytope `P(A, B)`. -/
inductive HomPolytopeIneq {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] (A : RelStructure σ α) (B : RelStructure σ β) where
  /-- Lower bound `x_{a,b} ≥ 0`. -/
  | nonneg (a : α) (b : β)
  /-- Upper bound `1 - x_{a,b} ≥ 0`. -/
  | leOne (a : α) (b : β)
  /-- Normalization lower bound `∑_b x_{a,b} - 1 ≥ 0`. -/
  | sumGe (a : α)
  /-- Normalization upper bound `1 - ∑_b x_{a,b} ≥ 0`. -/
  | sumLe (a : α)
  /-- Forbidden local assignment `(|{a}| - 1) - ∑_{a ∈ {a}} x_{a, f(a)} ≥ 0`. -/
  | forbid (c : Constraint A) (f : ↥(constraintVars c) → β)
      (hbad : (fun i ↦ f ⟨c.tuple i, tuple_mem_constraintVars c i⟩) ∉ B.rel c.rel)

/-- Linearization of `coeff * x_v` (or constant `rhs`) multiplied by
`∏_{i ∈ I} x_i ∏_{j ∈ J} (1 - x_j)` evaluated at `y : Finset (α × β) → ℝ`. -/
def evalLiftTerm {α : Type v} {β : Type w} [DecidableEq α] [DecidableEq β]
    (y : Finset (α × β) → ℝ) (I J : Finset (α × β)) (v : Option (α × β)) : ℝ :=
  ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card *
    match v with
    | none => y (I ∪ S)
    | some p => y (insert p (I ∪ S))

/-- Linearization of a base inequality of `P(A, B)` multiplied by
`∏_{i ∈ I} x_i ∏_{j ∈ J} (1 - x_j)` evaluated at `y`. -/
def evalLiftedIneq {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [DecidableEq β] [Fintype β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (y : Finset (α × β) → ℝ) (I J : Finset (α × β)) :
    HomPolytopeIneq A B → ℝ
  | .nonneg a b => evalLiftTerm y I J (some (a, b))
  | .leOne a b => evalLiftTerm y I J none - evalLiftTerm y I J (some (a, b))
  | .sumGe a => (∑ b : β, evalLiftTerm y I J (some (a, b))) - evalLiftTerm y I J none
  | .sumLe a => evalLiftTerm y I J none - ∑ b : β, evalLiftTerm y I J (some (a, b))
  | .forbid c f _ =>
      ((constraintVars c).card - 1 : ℝ) * evalLiftTerm y I J none -
        ∑ a : ↥(constraintVars c), evalLiftTerm y I J (some (a.1, f a))

/-- A point `y` lies in the `k`-th Sherali-Adams lift `P_L^k(A, B)` if `y ∅ = 1` and `y`
satisfies all linearized lifted inequalities for `I ∩ J = ∅` and `|I ∪ J| ≤ k - 1`. -/
def MemSheraliAdamsLift {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [DecidableEq β] [Fintype β]
    (k : ℕ) (A : RelStructure σ α) (B : RelStructure σ β)
    (y : Finset (α × β) → ℝ) : Prop :=
  y ∅ = 1 ∧
  ∀ (I J : Finset (α × β)), Disjoint I J → (I ∪ J).card ≤ k - 1 →
    ∀ ineq : HomPolytopeIneq A B, 0 ≤ evalLiftedIneq y I J ineq

/-- A point `x : α × β → ℝ` lies in the projected `k`-th Sherali-Adams polytope `P^k(A, B)`. -/
def MemSheraliAdamsPolytope {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [DecidableEq β] [Fintype β]
    (k : ℕ) (A : RelStructure σ α) (B : RelStructure σ β)
    (x : α × β → ℝ) : Prop :=
  ∃ y : Finset (α × β) → ℝ, MemSheraliAdamsLift k A B y ∧ ∀ p, y {p} = x p

/-! ### 10. Semantic API for Downstream Modules -/

/-- Characterization of `IsLoopless`. -/
theorem isLoopless_iff {σ : RelSignature.{u}} {α : Type v} {A : RelStructure σ α} :
    IsLoopless A ↔ ∀ (R : σ.Rel) (t : Fin (σ.arity R) → α), t ∈ A.rel R → Function.Injective t := by
  rfl

/-- Characterization of `IsHomomorphic`. -/
theorem isHomomorphic_iff {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    {A : RelStructure σ α} {B : RelStructure σ β} :
    IsHomomorphic A B ↔ Nonempty (RelHom A B) := by
  rfl

/-- Characterization of `homCount`. -/
theorem homCount_eq_card {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    (A : RelStructure σ α) (B : RelStructure σ β) :
    homCount A B = Nat.card (RelHom A B) := by
  rfl

/-- Characterization of `IsGraphStructure`. -/
theorem isGraphStructure_iff {α : Type v} {A : RelStructure graphSignature α} :
    IsGraphStructure A ↔
      (∀ u v : α, ![u, v] ∈ A.rel () → ![v, u] ∈ A.rel ()) ∧ ∀ u : α, ![u, u] ∉ A.rel () := by
  rfl

/-- Entrywise evaluation of `adjMatrix` when an edge is present. -/
theorem adjMatrix_apply_of_mem {α : Type v} {A : RelStructure graphSignature α} {u v : α}
    (h : ![u, v] ∈ A.rel ()) : adjMatrix A u v = 1 := by
  classical
  simp [adjMatrix, h]

/-- Entrywise evaluation of `adjMatrix` when an edge is absent. -/
theorem adjMatrix_apply_of_not_mem {α : Type v} {A : RelStructure graphSignature α} {u v : α}
    (h : ![u, v] ∉ A.rel ()) : adjMatrix A u v = 0 := by
  classical
  simp [adjMatrix, h]

/-- Characterization of `factorGraph` adjacency between a vertex and a constraint. -/
theorem factorGraph_adj_inl_inr {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (a : α) (c : Constraint A) :
    (factorGraph A).Adj (.inl a) (.inr c) ↔ ∃ i : Fin (σ.arity c.rel), c.tuple i = a := by
  rfl

/-- Characterization of `factorGraph` adjacency between a constraint and a vertex. -/
theorem factorGraph_adj_inr_inl {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (c : Constraint A) (a : α) :
    (factorGraph A).Adj (.inr c) (.inl a) ↔ ∃ i : Fin (σ.arity c.rel), c.tuple i = a := by
  rfl

/-- Vertices of the same side are never adjacent in `factorGraph`. -/
theorem not_factorGraph_adj_inl_inl {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (a a' : α) : ¬(factorGraph A).Adj (.inl a) (.inl a') := by
  exact id

/-- Constraints are never adjacent to constraints in `factorGraph`. -/
theorem not_factorGraph_adj_inr_inr {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (c c' : Constraint A) : ¬(factorGraph A).Adj (.inr c) (.inr c') := by
  exact id

/-- Characterization of `IsFTree`. -/
theorem isFTree_iff {σ : RelSignature.{u}} {α : Type v} {A : RelStructure σ α} :
    IsFTree A ↔ (factorGraph A).IsTree := by
  rfl

/-- Characterization of `HasTreewidthLt`. -/
theorem hasTreewidthLt_iff {σ : RelSignature.{u}} {α : Type v} {A : RelStructure σ α} {k : ℕ} :
    HasTreewidthLt A k ↔ ∃ (n : ℕ) (D : TreeDecomposition A (Fin n)), D.width < k := by
  rfl

/-- Characterization of `HasLabel`. -/
theorem hasLabel_iff {σ : RelSignature.{u}} {α : Type v}
    {A : RelStructure σ α} {a : α} {c : Constraint A} {l : Label σ} :
    HasLabel A a c l ↔
      ∃ hR : c.rel = l.rel, ∀ i : Fin (σ.arity c.rel), c.tuple i = a ↔ (hR ▸ i) ∈ l.pos := by
  rfl

/-- Characterization of `IsLeftStochastic`. -/
theorem isLeftStochastic_iff {β : Type w} {α : Type v} [Fintype β] {M : Matrix β α ℝ} :
    IsLeftStochastic M ↔ (∀ b a, 0 ≤ M b a) ∧ ∀ a, ∑ b : β, M b a = 1 := by
  rfl

/-- Characterization of `IsRightStochastic`. -/
theorem isRightStochastic_iff {β : Type w} {α : Type v} [Fintype α] {M : Matrix β α ℝ} :
    IsRightStochastic M ↔ (∀ b a, 0 ≤ M b a) ∧ ∀ b, ∑ a : α, M b a = 1 := by
  rfl

/-- Characterization of `IsDoublyStochastic`. -/
theorem isDoublyStochastic_iff {β : Type w} {α : Type v} [Fintype α] [Fintype β]
    {M : Matrix β α ℝ} :
    IsDoublyStochastic M ↔ IsLeftStochastic M ∧ IsRightStochastic M := by
  rfl

/-- Round-0 iterated degree of a vertex. -/
theorem iteratedDegree_zero_inl {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) (a : α) :
    iteratedDegree A 0 (.inl a) = .inl PUnit.unit := by
  rfl

/-- Round-0 iterated degree of a constraint. -/
theorem iteratedDegree_zero_inr {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) (c : Constraint A) :
    iteratedDegree A 0 (.inr c) = .inr PUnit.unit := by
  rfl

/-- Round-`k + 1` iterated degree of a vertex. -/
theorem iteratedDegree_succ_inl {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) (k : ℕ) (a : α) :
    iteratedDegree A (k + 1) (.inl a) =
      (Finset.univ : Finset (Constraint A)).val.map fun c ↦
        (matrixLabel A a c, iteratedDegree A k (.inr c)) := by
  rfl

/-- Round-`k + 1` iterated degree of a constraint. -/
theorem iteratedDegree_succ_inr {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) (k : ℕ) (c : Constraint A) :
    iteratedDegree A (k + 1) (.inr c) =
      (Finset.univ : Finset α).val.map fun a ↦
        (matrixLabel A a c, iteratedDegree A k (.inl a)) := by
  rfl

/-- Characterization of `SameIteratedDegreeSeq`. -/
theorem sameIteratedDegreeSeq_iff {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStructure σ α} {B : RelStructure σ β} :
    SameIteratedDegreeSeq A B ↔
      ∀ k : ℕ,
        (Finset.univ : Finset (α ⊕ Constraint A)).val.map (iteratedDegree A k) =
          (Finset.univ : Finset (β ⊕ Constraint B)).val.map (iteratedDegree B k) := by
  rfl

/-- Characterization of `HasCommonEquitablePartition`. -/
theorem hasCommonEquitablePartition_iff {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} {A : RelStructure σ α} {B : RelStructure σ β} :
    HasCommonEquitablePartition A B ↔
      ∃ (m n : ℕ) (pA : α → Fin m) (pB : β → Fin m)
        (qA : Constraint A → Fin n) (qB : Constraint B → Fin n)
        (cParam : Fin m → Fin n → Label σ → ℕ)
        (dParam : Fin n → Fin m → Label σ → ℕ),
        (∀ i, Nat.card {a : α // pA a = i} = Nat.card {b : β // pB b = i}) ∧
        (∀ j, Nat.card {c : Constraint A // qA c = j} =
              Nat.card {c : Constraint B // qB c = j}) ∧
        (∀ i a j l, pA a = i →
          Nat.card {c : Constraint A // qA c = j ∧ HasLabel A a c l} = cParam i j l) ∧
        (∀ i b j l, pB b = i →
          Nat.card {c : Constraint B // qB c = j ∧ HasLabel B b c l} = cParam i j l) ∧
        (∀ j c i l, qA c = j →
          Nat.card {a : α // pA a = i ∧ HasLabel A a c l} = dParam j i l) ∧
        (∀ j c i l, qB c = j →
          Nat.card {b : β // pB b = i ∧ HasLabel B b c l} = dParam j i l) := by
  rfl

/-- Characterization of `FracIso`. -/
theorem fracIso_iff {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStructure σ α} {B : RelStructure σ β} :
    FracIso A B ↔
      ∃ (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
        IsDoublyStochastic X ∧ IsDoublyStochastic Y ∧
        ∀ l : Label σ,
          X * incMatrix A l = incMatrix B l * Y ∧
          incMatrix A l * Yᵀ = Xᵀ * incMatrix B l := by
  rfl

/-- Characterization of `FracIsoK`. -/
theorem fracIsoK_iff {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {k : ℕ} {A : RelStructure σ α} {B : RelStructure σ β} :
    FracIsoK k A B ↔ FracIso (starStructure A k) (starStructure B k) := by
  rfl

/-- Characterization of `IsSAFeasible`. -/
theorem isSAFeasible_iff {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [Fintype β] [DecidableEq β] {k : ℕ}
    {A : RelStructure σ α} {B : RelStructure σ β} :
    IsSAFeasible k A B ↔ Nonempty (SASolution k A B) := by
  rfl

/-- Characterization of `IsBLPFeasible`. -/
theorem isBLPFeasible_iff {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [Fintype β] [DecidableEq β] {A : RelStructure σ α} {B : RelStructure σ β} :
    IsBLPFeasible A B ↔ Nonempty (BLPSolution A B) := by
  rfl

/-- Characterization of `IsSymmetricPolymorphism`. -/
theorem isSymmetricPolymorphism_iff {σ : RelSignature.{u}} {β : Type w}
    {B : RelStructure σ β} {m : ℕ} {f : (Fin m → β) → β} :
    IsSymmetricPolymorphism B m f ↔
      (∀ (τ : Equiv.Perm (Fin m)) (x : Fin m → β), f (x ∘ τ) = f x) ∧
      (∀ (R : σ.Rel) (t : Fin m → Fin (σ.arity R) → β),
        (∀ i : Fin m, t i ∈ B.rel R) → (fun s ↦ f (fun i ↦ t i s)) ∈ B.rel R) := by
  rfl

/-- Membership in `T_{j, S}(A_k^*)`. -/
theorem mem_starStructure_tupleEq {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) (k : ℕ)
    (j : Fin k) (S : Finset (Fin (j.1 + 1))) (u : Fin 1 → StarCarrier A k) :
    u ∈ (starStructure A k).rel (.tupleEq j S) ↔
      ∃ t : Fin (j.1 + 1) → α, u 0 = .tuple j t ∧ ∀ i ∈ S, ∀ i' ∈ S, t i = t i' := by
  change u ∈ @Finset.filter (Fin 1 → StarCarrier A k) _ (Classical.decPred _) Finset.univ ↔ _
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ u, h⟩⟩

/-- Membership in `T_{j, idx}(A_k^*)`. -/
theorem mem_starStructure_tupleProj {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) (k : ℕ)
    (j j' : Fin k) (idx : Fin (j'.1 + 1) → Fin (j.1 + 1)) (u : Fin 2 → StarCarrier A k) :
    u ∈ (starStructure A k).rel (.tupleProj j j' idx) ↔
      ∃ t : Fin (j.1 + 1) → α, u 0 = .tuple j t ∧ u 1 = .tuple j' (t ∘ idx) := by
  change u ∈ @Finset.filter (Fin 2 → StarCarrier A k) _ (Classical.decPred _) Finset.univ ↔ _
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ u, h⟩⟩

/-- Membership in `R_S(A_k^*)`. -/
theorem mem_starStructure_conEq {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) (k : ℕ)
    (R : σ.Rel) (S : Finset (Fin (σ.arity R))) (u : Fin 1 → StarCarrier A k) :
    u ∈ (starStructure A k).rel (.conEq R S) ↔
      ∃ (t : Fin (σ.arity R) → α) (ht : t ∈ A.rel R),
        u 0 = .constraint ⟨R, t, ht⟩ ∧ ∀ i ∈ S, ∀ i' ∈ S, t i = t i' := by
  change u ∈ @Finset.filter (Fin 1 → StarCarrier A k) _ (Classical.decPred _) Finset.univ ↔ _
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ u, h⟩⟩

/-- Membership in `R_{idx}(A_k^*)`. -/
theorem mem_starStructure_conProj {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) (k : ℕ)
    (R : σ.Rel) (j : Fin k) (idx : Fin (j.1 + 1) → Fin (σ.arity R))
    (u : Fin 2 → StarCarrier A k) :
    u ∈ (starStructure A k).rel (.conProj R j idx) ↔
      ∃ (t : Fin (σ.arity R) → α) (ht : t ∈ A.rel R),
        u 0 = .constraint ⟨R, t, ht⟩ ∧ u 1 = .tuple j (t ∘ idx) := by
  change u ∈ @Finset.filter (Fin 2 → StarCarrier A k) _ (Classical.decPred _) Finset.univ ↔ _
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ u, h⟩⟩

/-- Characterization of `evalLiftTerm` for `none`. -/
theorem evalLiftTerm_none {α : Type v} {β : Type w} [DecidableEq α] [DecidableEq β]
    (y : Finset (α × β) → ℝ) (I J : Finset (α × β)) :
    evalLiftTerm y I J none = ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card * y (I ∪ S) := by
  rfl

/-- Characterization of `evalLiftTerm` for `some p`. -/
theorem evalLiftTerm_some {α : Type v} {β : Type w} [DecidableEq α] [DecidableEq β]
    (y : Finset (α × β) → ℝ) (I J : Finset (α × β)) (p : α × β) :
    evalLiftTerm y I J (some p) = ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card * y (insert p (I ∪ S)) := by
  rfl

/-- Characterization of `evalLiftedIneq` for each base inequality. -/
theorem evalLiftedIneq_nonneg {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [DecidableEq β] [Fintype β] {A : RelStructure σ α} {B : RelStructure σ β}
    (y : Finset (α × β) → ℝ) (I J : Finset (α × β)) (a : α) (b : β) :
    evalLiftedIneq (A := A) (B := B) y I J (.nonneg a b) = evalLiftTerm y I J (some (a, b)) := by
  rfl

/-- Characterization of `evalLiftedIneq` for `leOne`. -/
theorem evalLiftedIneq_leOne {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [DecidableEq β] [Fintype β] {A : RelStructure σ α} {B : RelStructure σ β}
    (y : Finset (α × β) → ℝ) (I J : Finset (α × β)) (a : α) (b : β) :
    evalLiftedIneq (A := A) (B := B) y I J (.leOne a b) =
      evalLiftTerm y I J none - evalLiftTerm y I J (some (a, b)) := by
  rfl

/-- Characterization of `evalLiftedIneq` for `sumGe`. -/
theorem evalLiftedIneq_sumGe {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [DecidableEq β] [Fintype β] {A : RelStructure σ α} {B : RelStructure σ β}
    (y : Finset (α × β) → ℝ) (I J : Finset (α × β)) (a : α) :
    evalLiftedIneq (A := A) (B := B) y I J (.sumGe a) =
      (∑ b : β, evalLiftTerm y I J (some (a, b))) - evalLiftTerm y I J none := by
  rfl

/-- Characterization of `evalLiftedIneq` for `sumLe`. -/
theorem evalLiftedIneq_sumLe {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [DecidableEq β] [Fintype β] {A : RelStructure σ α} {B : RelStructure σ β}
    (y : Finset (α × β) → ℝ) (I J : Finset (α × β)) (a : α) :
    evalLiftedIneq (A := A) (B := B) y I J (.sumLe a) =
      evalLiftTerm y I J none - ∑ b : β, evalLiftTerm y I J (some (a, b)) := by
  rfl

/-- Characterization of `evalLiftedIneq` for `forbid`. -/
theorem evalLiftedIneq_forbid {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [DecidableEq β] [Fintype β] {A : RelStructure σ α} {B : RelStructure σ β}
    (y : Finset (α × β) → ℝ) (I J : Finset (α × β))
    (c : Constraint A) (f : ↥(constraintVars c) → β)
    (hbad : (fun i ↦ f ⟨c.tuple i, tuple_mem_constraintVars c i⟩) ∉ B.rel c.rel) :
    evalLiftedIneq (A := A) (B := B) y I J (.forbid c f hbad) =
      ((constraintVars c).card - 1 : ℝ) * evalLiftTerm y I J none -
        ∑ a : ↥(constraintVars c), evalLiftTerm y I J (some (a.1, f a)) := by
  rfl

/-- Characterization of `MemSheraliAdamsLift`. -/
theorem memSheraliAdamsLift_iff {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [DecidableEq β] [Fintype β]
    {k : ℕ} {A : RelStructure σ α} {B : RelStructure σ β} {y : Finset (α × β) → ℝ} :
    MemSheraliAdamsLift k A B y ↔
      y ∅ = 1 ∧
      ∀ (I J : Finset (α × β)), Disjoint I J → (I ∪ J).card ≤ k - 1 →
        ∀ ineq : HomPolytopeIneq A B, 0 ≤ evalLiftedIneq y I J ineq := by
  rfl

/-- Characterization of `MemSheraliAdamsPolytope`. -/
theorem memSheraliAdamsPolytope_iff {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [DecidableEq β] [Fintype β]
    {k : ℕ} {A : RelStructure σ α} {B : RelStructure σ β} {x : α × β → ℝ} :
    MemSheraliAdamsPolytope k A B x ↔
      ∃ y : Finset (α × β) → ℝ, MemSheraliAdamsLift k A B y ∧ ∀ p, y {p} = x p := by
  rfl

end Papers.lipics_mfcs_2021_27
