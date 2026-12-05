module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti, Victor Dalmau, "Fractional
   homomorphism, Weisfeiler-Leman invariance, and the Sherali-Adams hierarchy for the Constraint
   Satisfaction Problem", arXiv:2107.02956, https://arxiv.org/abs/2107.02956. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Polymorphism
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Core Definitions for Fractional Homomorphism, WL Invariance, and Sherali-Adams

Core definitions and foundational API for the formalization of Silvia Butti and Victor Dalmau,
*Fractional homomorphism, Weisfeiler-Leman invariance, and the Sherali-Adams hierarchy for the
Constraint Satisfaction Problem* (`arXiv:2107.02956`).

## Main definitions

* `RelSig`, `RelStruct`, `Constraint`, `RelHom`, `RelIso`, `homCount`: relational signatures,
  structures, constraints, homomorphisms, isomorphisms, and homomorphism counts.
* `factorGraph`, `IsFTree`, `IsTreeDecomposition`, `HasTreewidthLt`: factor graphs, factor trees
  (ftrees), tree decompositions, and treewidth bounds.
* `Label`, `labelMatrix`, `incidenceMatrix`, `IterDegree`, `iterDegree`, `HasSameIterDegreeSeq`,
  `EquitablePartition`, `HasCommonEquitablePartition`: incidence matrices, iterated degrees, and
  equitable partitions.
* `IsLeftStochastic`, `IsDoublyStochastic`, `FractionalIso`: stochastic matrices and fractional
  isomorphism for relational structures.
* `SASolution`, `SAFeasible`, `starSig`, `starStruct`, `WLEquiv`: the `SA^k` LP relaxation, the
  `*_k` star transformation, and `≡_k` equivalence.
* `BLPSolution`, `BLPFeasible`, `IsSymPolymorphism`, `SAPolytopeSol`, `SAPolytopeNonempty`:
  basic LP relaxation, symmetric polymorphisms, and the Sherali-Adams lift `P^k_L`/`P^k`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Finite sums without `DecidableEq` overhead -/

/-- The sum of a real-valued function over any finite type `ι`, avoiding `DecidableEq` arguments
in public signatures. -/
noncomputable def finSum {ι : Type*} [Finite ι] (f : ι → ℝ) : ℝ :=
  @Finset.sum ι ℝ _ (@Finset.univ ι (Fintype.ofFinite ι)) f

/-- `finSum` agrees with `Finset.univ.sum` whenever a `Fintype` instance is available. -/
theorem finSum_eq_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    finSum f = ∑ i : ι, f i := by
  unfold finSum
  have h : Fintype.ofFinite ι = ‹Fintype ι› := Subsingleton.elim _ _
  rw [h]

/-! ### Relational signatures and structures -/

/-- A relational signature consists of a type of relation symbols, each with positive arity. -/
structure RelSig where
  /-- The type of relation symbols. -/
  Rel : Type u
  /-- The arity of each relation symbol. -/
  arity : Rel → ℕ
  /-- Every relation symbol has positive arity. -/
  arity_pos : ∀ R, 0 < arity R

/-- A relational structure over signature `σ` on universe `α`, storing for each relation symbol
`R` a finite set of `arity R`-tuples over `α`. -/
@[ext]
structure RelStruct (σ : RelSig.{u}) (α : Type v) where
  /-- The finite relation interpreting each symbol `R`. -/
  rel : ∀ R : σ.Rel, Finset (Fin (σ.arity R) → α)

/-- The set of constraints `C_A = {(a, R) | a ∈ R(A), R ∈ σ}` of a relational structure `A`. -/
@[expose] def Constraint {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α) : Type (max u v) :=
  Σ R : σ.Rel, {t : Fin (σ.arity R) → α // t ∈ A.rel R}

instance Constraint.instFintype {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v}
    (A : RelStruct σ α) : Fintype (Constraint A) :=
  Sigma.instFintype

/-- Construct a constraint from a relation symbol, tuple, and membership proof. -/
@[expose] def Constraint.mk {σ : RelSig.{u}} {α : Type v} {A : RelStruct σ α}
    (R : σ.Rel) (t : Fin (σ.arity R) → α) (ht : t ∈ A.rel R) : Constraint A :=
  ⟨R, ⟨t, ht⟩⟩

/-- The relation symbol of a constraint. -/
@[expose] def Constraint.sym {σ : RelSig.{u}} {α : Type v} {A : RelStruct σ α}
    (c : Constraint A) : σ.Rel :=
  c.1

/-- The tuple of a constraint. -/
@[expose] def Constraint.tuple {σ : RelSig.{u}} {α : Type v} {A : RelStruct σ α}
    (c : Constraint A) : Fin (σ.arity c.sym) → α :=
  c.2.1

/-- Membership proof that a constraint's tuple belongs to its relation. -/
theorem Constraint.mem {σ : RelSig.{u}} {α : Type v} {A : RelStruct σ α}
    (c : Constraint A) : c.tuple ∈ A.rel c.sym :=
  c.2.2

/-- Symbol projection of `Constraint.mk`. -/
theorem Constraint.sym_mk {σ : RelSig.{u}} {α : Type v} {A : RelStruct σ α}
    (R : σ.Rel) (t : Fin (σ.arity R) → α) (ht : t ∈ A.rel R) :
    (Constraint.mk R t ht).sym = R :=
  rfl

/-- Tuple projection of `Constraint.mk`. -/
theorem Constraint.tuple_mk {σ : RelSig.{u}} {α : Type v} {A : RelStruct σ α}
    (R : σ.Rel) (t : Fin (σ.arity R) → α) (ht : t ∈ A.rel R) :
    (Constraint.mk R t ht).tuple = t :=
  rfl

/-- Symbol projection of a sigma-constructed constraint. -/
theorem Constraint.sym_sigma {σ : RelSig.{u}} {α : Type v} {A : RelStruct σ α}
    (R : σ.Rel) (t : {t : Fin (σ.arity R) → α // t ∈ A.rel R}) :
    Constraint.sym (⟨R, t⟩ : Constraint A) = R :=
  rfl

/-- Tuple projection of a sigma-constructed constraint. -/
theorem Constraint.tuple_sigma {σ : RelSig.{u}} {α : Type v} {A : RelStruct σ α}
    (R : σ.Rel) (t : {t : Fin (σ.arity R) → α // t ∈ A.rel R}) :
    Constraint.tuple (⟨R, t⟩ : Constraint A) = t.1 :=
  rfl

/-- The finite set `{a}` of universe elements occurring in a constraint's tuple. -/
noncomputable def Constraint.varFinset {σ : RelSig.{u}} {α : Type v} {A : RelStruct σ α}
    (c : Constraint A) : Finset α :=
  @Finset.image _ _ (Classical.decEq α) c.tuple Finset.univ

/-- Membership in `c.varFinset` is equivalent to occurring in `c.tuple`. -/
theorem Constraint.mem_varFinset_iff {σ : RelSig.{u}} {α : Type v} {A : RelStruct σ α}
    (c : Constraint A) (a : α) :
    a ∈ c.varFinset ↔ ∃ i : Fin (σ.arity c.sym), c.tuple i = a := by
  classical
  unfold Constraint.varFinset
  convert Finset.mem_image (f := c.tuple) (s := Finset.univ) (b := a) using 1
  simp only [Finset.mem_univ, true_and]

/-- Every tuple coordinate lies in `c.varFinset`. -/
theorem Constraint.tuple_mem_varFinset {σ : RelSig.{u}} {α : Type v} {A : RelStruct σ α}
    (c : Constraint A) (i : Fin (σ.arity c.sym)) :
    c.tuple i ∈ c.varFinset :=
  (c.mem_varFinset_iff _).2 ⟨i, rfl⟩

/-- Every constraint involves at least one element because every relation has positive arity. -/
theorem Constraint.varFinset_nonempty {σ : RelSig.{u}} {α : Type v} {A : RelStruct σ α}
    (c : Constraint A) : c.varFinset.Nonempty :=
  ⟨c.tuple ⟨0, σ.arity_pos c.sym⟩, c.tuple_mem_varFinset _⟩

/-- A structure `A` has no loops if no constraint tuple has repeated elements. -/
def IsLoopFree {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α) : Prop :=
  ∀ (R : σ.Rel) (t : Fin (σ.arity R) → α), t ∈ A.rel R → Function.Injective t

/-- The signature of graphs: a single binary relation symbol. -/
@[expose] def graphSig : RelSig.{0} where
  Rel := Unit
  arity := fun _ ↦ 2
  arity_pos := fun _ ↦ Nat.zero_lt_two

instance graphSig.instFintypeRel : Fintype graphSig.Rel :=
  inferInstanceAs (Fintype Unit)

/-- A `graphSig`-structure is a graph if its binary relation is symmetric and irreflexive. -/
def IsGraph {α : Type v} (A : RelStruct graphSig α) : Prop :=
  (∀ u v : α, ![u, v] ∈ A.rel () → ![v, u] ∈ A.rel ()) ∧
  (∀ u : α, ![u, u] ∉ A.rel ())

/-- The adjacency matrix `N_A` of a `graphSig`-structure `A`. -/
noncomputable def adjMatrix {α : Type v} (A : RelStruct graphSig α) : Matrix α α ℝ :=
  Matrix.of fun u v ↦ @ite ℝ (![u, v] ∈ A.rel ()) (Classical.propDecidable _) 1 0

/-- Characterization of when an entry of `adjMatrix A` equals `1`. -/
theorem adjMatrix_apply_eq_one_iff {α : Type v} (A : RelStruct graphSig α) (u v : α) :
    adjMatrix A u v = 1 ↔ ![u, v] ∈ A.rel () := by
  simp only [adjMatrix, Matrix.of_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not]

/-- Characterization of when an entry of `adjMatrix A` equals `0`. -/
theorem adjMatrix_apply_eq_zero_iff {α : Type v} (A : RelStruct graphSig α) (u v : α) :
    adjMatrix A u v = 0 ↔ ![u, v] ∉ A.rel () := by
  simp only [adjMatrix, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]

/-- Convert a finite `SimpleGraph` into a `graphSig`-structure. -/
noncomputable def RelStruct.ofSimpleGraph {α : Type v} [Fintype α] (G : SimpleGraph α) :
    RelStruct graphSig α where
  rel _ := @Finset.filter (Fin 2 → α) (fun t ↦ G.Adj (t 0) (t 1)) (Classical.decPred _)
    Finset.univ

/-- Membership in `RelStruct.ofSimpleGraph G`. -/
theorem RelStruct.mem_ofSimpleGraph_iff {α : Type v} [Fintype α] (G : SimpleGraph α)
    (t : Fin 2 → α) :
    t ∈ (RelStruct.ofSimpleGraph G).rel () ↔ G.Adj (t 0) (t 1) := by
  classical
  change t ∈ @Finset.filter (Fin 2 → α) (fun s ↦ G.Adj (s 0) (s 1)) (Classical.decPred _)
    Finset.univ ↔ _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- `RelStruct.ofSimpleGraph G` is always a graph in the sense of `IsGraph`. -/
theorem RelStruct.isGraph_ofSimpleGraph {α : Type v} [Fintype α] (G : SimpleGraph α) :
    IsGraph (RelStruct.ofSimpleGraph G) := by
  refine ⟨fun u v h ↦ ?_, fun u h ↦ ?_⟩
  · rw [RelStruct.mem_ofSimpleGraph_iff] at h ⊢
    exact G.symm.symm u v h
  · rw [RelStruct.mem_ofSimpleGraph_iff] at h
    exact G.loopless.irrefl u h

/-! ### Homomorphisms, isomorphisms, and disjoint unions -/

/-- A homomorphism between `σ`-structures `A` and `B`. -/
@[ext]
structure RelHom {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) where
  /-- The underlying map on universes. -/
  toFun : α → β
  /-- Preservation of all relations. -/
  map_rel' : ∀ (R : σ.Rel) (t : Fin (σ.arity R) → α), t ∈ A.rel R → (toFun ∘ t) ∈ B.rel R

instance {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} {B : RelStruct σ β} :
    FunLike (RelHom A B) α β where
  coe := RelHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Preservation of relations by a homomorphism. -/
theorem RelHom.map_rel {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} {B : RelStruct σ β} (h : RelHom A B)
    {R : σ.Rel} {t : Fin (σ.arity R) → α} (ht : t ∈ A.rel R) :
    (h ∘ t) ∈ B.rel R :=
  h.map_rel' R t ht

/-- Action of a homomorphism on constraints. -/
@[expose] def RelHom.mapConstraint {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} {B : RelStruct σ β} (h : RelHom A B) (c : Constraint A) :
    Constraint B :=
  Constraint.mk c.sym (h ∘ c.tuple) (h.map_rel c.mem)

/-- The identity homomorphism on a relational structure. -/
def RelHom.id {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α) : RelHom A A where
  toFun := _root_.id
  map_rel' _ _ ht := ht

/-- Application of the identity homomorphism. -/
@[simp] theorem RelHom.id_apply {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α) (a : α) :
    RelHom.id A a = a := by
  unfold RelHom.id
  rfl

/-- Composition of homomorphisms. -/
def RelHom.comp {σ : RelSig.{u}} {α : Type*} {β : Type*} {γ : Type*}
    {A : RelStruct σ α} {B : RelStruct σ β} {C : RelStruct σ γ}
    (g : RelHom B C) (f : RelHom A B) : RelHom A C where
  toFun := g ∘ f
  map_rel' _ _ ht := g.map_rel (f.map_rel ht)

/-- Application of composed homomorphisms. -/
@[simp] theorem RelHom.comp_apply {σ : RelSig.{u}} {α : Type*} {β : Type*} {γ : Type*}
    {A : RelStruct σ α} {B : RelStruct σ β} {C : RelStruct σ γ}
    (g : RelHom B C) (f : RelHom A B) (a : α) :
    g.comp f a = g (f a) := by
  unfold RelHom.comp
  rfl

/-- Functoriality of `RelHom.mapConstraint` under composition. -/
@[simp] theorem RelHom.comp_mapConstraint {σ : RelSig.{u}} {α : Type*} {β : Type*} {γ : Type*}
    {A : RelStruct σ α} {B : RelStruct σ β} {C : RelStruct σ γ}
    (g : RelHom B C) (f : RelHom A B) (c : Constraint A) :
    (g.comp f).mapConstraint c = g.mapConstraint (f.mapConstraint c) := by
  cases c with | mk R t =>
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  ext i
  exact RelHom.comp_apply g f (t.1 i)

/-- An isomorphism between `σ`-structures `A` and `B`. -/
@[ext]
structure RelIso {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) where
  /-- The underlying bijection on universes. -/
  toEquiv : α ≃ β
  /-- Preservation and reflection of all relations. -/
  map_rel_iff' : ∀ (R : σ.Rel) (t : Fin (σ.arity R) → α),
    (toEquiv ∘ t) ∈ B.rel R ↔ t ∈ A.rel R

instance {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} {B : RelStruct σ β} :
    EquivLike (RelIso A B) α β where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h

/-- Transport a relational structure along an equivalence. -/
noncomputable def RelStruct.comapEquiv {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (e : β ≃ α) : RelStruct σ β where
  rel R := @Finset.image _ _ (Classical.decEq _) (fun t ↦ e.symm ∘ t) (A.rel R)

/-- Membership in `A.comapEquiv e`. -/
theorem RelStruct.mem_comapEquiv_iff {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (e : β ≃ α) (R : σ.Rel) (t : Fin (σ.arity R) → β) :
    t ∈ (A.comapEquiv e).rel R ↔ (e ∘ t) ∈ A.rel R := by
  unfold RelStruct.comapEquiv
  dsimp only
  rw [@Finset.mem_image _ _ (Classical.decEq _)]
  constructor
  · rintro ⟨s, hs, rfl⟩
    convert hs using 1
    ext i
    simp
  · intro h
    refine ⟨e ∘ t, h, ?_⟩
    ext i
    simp

/-- The canonical isomorphism between `A.comapEquiv e` and `A`. -/
noncomputable def RelStruct.comapEquivIso {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (e : β ≃ α) : RelIso (A.comapEquiv e) A where
  toEquiv := e
  map_rel_iff' R t := (A.mem_comapEquiv_iff e R t).symm

/-- Application of `RelStruct.comapEquivIso`. -/
@[simp] theorem RelStruct.comapEquivIso_apply {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (e : β ≃ α) (b : β) :
    (A.comapEquivIso e) b = e b := by
  unfold RelStruct.comapEquivIso
  rfl

/-- View an isomorphism as a homomorphism. -/
def RelIso.toRelHom {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} {B : RelStruct σ β} (e : RelIso A B) : RelHom A B where
  toFun := e
  map_rel' R t ht := (e.map_rel_iff' R t).2 ht

/-- Application of `RelIso.toRelHom`. -/
@[simp] theorem RelIso.toRelHom_apply {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} {B : RelStruct σ β} (e : RelIso A B) (a : α) :
    e.toRelHom a = e a := by
  unfold RelIso.toRelHom
  rfl

/-- The inverse of an isomorphism. -/
def RelIso.symm {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} {B : RelStruct σ β} (e : RelIso A B) : RelIso B A where
  toEquiv := e.toEquiv.symm
  map_rel_iff' R t := by
    have h := e.map_rel_iff' R (e.toEquiv.symm ∘ t)
    have hcomp : e.toEquiv ∘ (e.toEquiv.symm ∘ t) = t := by
      ext i; exact e.toEquiv.apply_symm_apply (t i)
    rw [hcomp] at h
    exact h.symm

/-- Application of `RelIso.symm`. -/
theorem RelIso.symm_apply {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} {B : RelStruct σ β} (e : RelIso A B) (b : β) :
    e.symm b = e.toEquiv.symm b := by
  unfold RelIso.symm
  rfl

/-- Inverse application of `RelStruct.comapEquivIso`. -/
@[simp] theorem RelStruct.comapEquivIso_symm_apply {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (e : β ≃ α) (a : α) :
    (A.comapEquivIso e).symm a = e.symm a := by
  unfold RelStruct.comapEquivIso RelIso.symm
  rfl

/-- Cancellation `e (e.symm b) = b`. -/
@[simp] theorem RelIso.apply_symm_apply {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} {B : RelStruct σ β} (e : RelIso A B) (b : β) :
    e (e.symm b) = b := by
  rw [RelIso.symm_apply]
  exact e.toEquiv.apply_symm_apply b

/-- Cancellation `e.symm (e a) = a`. -/
@[simp] theorem RelIso.symm_apply_apply {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} {B : RelStruct σ β} (e : RelIso A B) (a : α) :
    e.symm (e a) = a := by
  rw [RelIso.symm_apply]
  exact e.toEquiv.symm_apply_apply a

/-- Cancellation of `mapConstraint` along `e.symm` and `e`. -/
@[simp] theorem RelIso.symm_mapConstraint_apply {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} {B : RelStruct σ β} (e : RelIso A B) (c : Constraint A) :
    e.symm.toRelHom.mapConstraint (e.toRelHom.mapConstraint c) = c := by
  cases c with | mk R t =>
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  ext i
  change e.symm.toRelHom (e.toRelHom (t.1 i)) = t.1 i
  rw [RelIso.toRelHom_apply, RelIso.toRelHom_apply, RelIso.symm_apply_apply]

/-- Cancellation of `mapConstraint` along `e` and `e.symm`. -/
@[simp] theorem RelIso.apply_mapConstraint_symm {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} {B : RelStruct σ β} (e : RelIso A B) (c : Constraint B) :
    e.toRelHom.mapConstraint (e.symm.toRelHom.mapConstraint c) = c := by
  cases c with | mk R t =>
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  ext i
  change e.toRelHom (e.symm.toRelHom (t.1 i)) = t.1 i
  rw [RelIso.toRelHom_apply, RelIso.toRelHom_apply, RelIso.apply_symm_apply]

/-- The number of homomorphisms `Hom(A; B)` from `A` to `B`. -/
noncomputable def homCount {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) : ℕ :=
  Nat.card (RelHom A B)

/-- `homCount` equals `Fintype.card` when `RelHom A B` is a `Fintype`. -/
theorem homCount_eq_fintype_card {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) [Fintype (RelHom A B)] :
    homCount A B = Fintype.card (RelHom A B) :=
  Nat.card_eq_fintype_card

/-- Isomorphic structures have equal homomorphism counts. -/
theorem homCount_congr {σ : RelSig.{u}} {α₁ α₂ β₁ β₂ : Type*}
    {A₁ : RelStruct σ α₁} {A₂ : RelStruct σ α₂}
    {B₁ : RelStruct σ β₁} {B₂ : RelStruct σ β₂}
    (eA : RelIso A₁ A₂) (eB : RelIso B₁ B₂) :
    homCount A₁ B₁ = homCount A₂ B₂ := by
  apply Nat.card_congr
  refine ⟨fun h ↦ eB.toRelHom.comp (h.comp eA.symm.toRelHom),
          fun h ↦ eB.symm.toRelHom.comp (h.comp eA.toRelHom), ?_, ?_⟩
  · intro h
    ext x
    change eB.symm (eB (h (eA.symm (eA x)))) = h x
    rw [RelIso.symm_apply_apply, RelIso.symm_apply_apply]
  · intro h
    ext x
    change eB (eB.symm (h (eA (eA.symm x)))) = h x
    rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply]

/-- The disjoint union `A ⊔ B` of two `σ`-structures on `α ⊕ β`. -/
noncomputable def RelStruct.sum {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) : RelStruct σ (α ⊕ β) where
  rel R := by
    classical
    exact (A.rel R).image (fun t ↦ (Sum.inl : α → α ⊕ β) ∘ t) ∪
      (B.rel R).image (fun t ↦ (Sum.inr : β → α ⊕ β) ∘ t)

/-- Characterization of tuples in a disjoint union `A.sum B`. -/
theorem RelStruct.mem_sum_iff {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) (R : σ.Rel) (t : Fin (σ.arity R) → α ⊕ β) :
    t ∈ (A.sum B).rel R ↔
      (∃ ta ∈ A.rel R, t = (Sum.inl : α → α ⊕ β) ∘ ta) ∨
      (∃ tb ∈ B.rel R, t = (Sum.inr : β → α ⊕ β) ∘ tb) := by
  classical
  unfold RelStruct.sum
  dsimp only
  simp only [Finset.mem_union, Finset.mem_image, eq_comm]

/-- Left inclusion into a disjoint union. -/
noncomputable def RelStruct.inlHom {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) : RelHom A (A.sum B) where
  toFun := Sum.inl
  map_rel' R t ht := (A.mem_sum_iff B R _).2 (Or.inl ⟨t, ht, rfl⟩)

/-- Application of `RelStruct.inlHom`. -/
@[simp] theorem RelStruct.inlHom_apply {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) (a : α) :
    A.inlHom B a = Sum.inl a := by
  unfold RelStruct.inlHom
  rfl

/-- Right inclusion into a disjoint union. -/
noncomputable def RelStruct.inrHom {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) : RelHom B (A.sum B) where
  toFun := Sum.inr
  map_rel' R t ht := (A.mem_sum_iff B R _).2 (Or.inr ⟨t, ht, rfl⟩)

/-- Application of `RelStruct.inrHom`. -/
@[simp] theorem RelStruct.inrHom_apply {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) (b : β) :
    A.inrHom B b = Sum.inr b := by
  unfold RelStruct.inrHom
  rfl

/-- Equivalence between constraints of `A.sum B` and `Constraint A ⊕ Constraint B`. -/
noncomputable def constraintSumEquiv {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) :
    Constraint A ⊕ Constraint B ≃ Constraint (A.sum B) where
  toFun
    | .inl c => (A.inlHom B).mapConstraint c
    | .inr c => (A.inrHom B).mapConstraint c
  invFun c := by
    classical
    have h := (A.mem_sum_iff B c.sym c.tuple).1 c.mem
    exact if hA : ∃ ta ∈ A.rel c.sym, c.tuple = (Sum.inl : α → α ⊕ β) ∘ ta then
      .inl (Constraint.mk c.sym hA.choose hA.choose_spec.1)
    else
      have hB : ∃ tb ∈ B.rel c.sym, c.tuple = (Sum.inr : β → α ⊕ β) ∘ tb := h.resolve_left hA
      .inr (Constraint.mk c.sym hB.choose hB.choose_spec.1)
  left_inv x := by
    classical
    cases x with
    | inl c =>
      have hA : ∃ ta ∈ A.rel c.sym,
          ((A.inlHom B).mapConstraint c).tuple = (Sum.inl : α → α ⊕ β) ∘ ta := by
        refine ⟨c.tuple, c.mem, ?_⟩
        ext i
        exact RelStruct.inlHom_apply A B (c.tuple i)
      dsimp only
      split_ifs with h
      · congr 1
        cases c with
        | mk R t =>
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          ext i
          have hi := congrFun h.choose_spec.2 i
          change Sum.inl (t.1 i) = Sum.inl (h.choose i) at hi
          exact Sum.inl.inj hi.symm
      · exact (h hA).elim
    | inr c =>
      have hnotA : ¬∃ ta ∈ A.rel c.sym,
          ((A.inrHom B).mapConstraint c).tuple = (Sum.inl : α → α ⊕ β) ∘ ta := by
        rintro ⟨ta, _, h⟩
        have hi := congrFun h ⟨0, σ.arity_pos c.sym⟩
        change Sum.inr (c.tuple ⟨0, σ.arity_pos c.sym⟩) = Sum.inl (ta ⟨0, σ.arity_pos c.sym⟩) at hi
        exact Sum.inr_ne_inl hi
      dsimp only
      split_ifs with h
      · exact (hnotA h).elim
      · congr 1
        cases c with
        | mk R t =>
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          ext i
          have hB := ((A.mem_sum_iff B R _).1 ((A.inrHom B).mapConstraint ⟨R, t⟩).mem).resolve_left
            h
          have hi := congrFun hB.choose_spec.2 i
          change Sum.inr (t.1 i) = Sum.inr (hB.choose i) at hi
          exact Sum.inr.inj hi.symm
  right_inv c := by
    classical
    dsimp only
    split_ifs with hA
    · cases c with
      | mk R t =>
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        ext i
        have hi := congrFun hA.choose_spec.2 i
        change t.1 i = Sum.inl (hA.choose i) at hi
        exact hi.symm
    · have hB := ((A.mem_sum_iff B c.sym c.tuple).1 c.mem).resolve_left hA
      cases c with
      | mk R t =>
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        ext i
        have hi := congrFun hB.choose_spec.2 i
        change t.1 i = Sum.inr (hB.choose i) at hi
        exact hi.symm

/-- Left application of `constraintSumEquiv`. -/
@[simp] theorem constraintSumEquiv_inl {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) (c : Constraint A) :
    constraintSumEquiv A B (.inl c) = (A.inlHom B).mapConstraint c := by
  unfold constraintSumEquiv
  rfl

/-- Right application of `constraintSumEquiv`. -/
@[simp] theorem constraintSumEquiv_inr {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) (c : Constraint B) :
    constraintSumEquiv A B (.inr c) = (A.inrHom B).mapConstraint c := by
  unfold constraintSumEquiv
  rfl

/-! ### Factor graphs, ftrees, and treewidth -/

/-- The factor graph of a `σ`-structure `A`: a bipartite simple graph on `α ⊕ Constraint A`
connecting `a` to `c` whenever `a` occurs in the tuple of `c`. -/
def factorGraph {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α) :
    SimpleGraph (α ⊕ Constraint A) where
  Adj x y := match x, y with
    | .inl a, .inr c => ∃ i, c.tuple i = a
    | .inr c, .inl a => ∃ i, c.tuple i = a
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- A `σ`-structure `T` is an ftree (factor tree) if its factor graph is a tree. -/
def IsFTree {σ : RelSig.{u}} {α : Type v} (T : RelStruct σ α) : Prop :=
  (factorGraph T).IsTree

/-- A tree decomposition `(G, β)` of a `σ`-structure `A`: `G` is a tree on `ι`, every element
of `A` belongs to some bag, every constraint's tuple elements lie inside some bag, and the
bags containing any element induce a connected subtree (running intersection). -/
structure IsTreeDecomposition {σ : RelSig.{u}} {α : Type v} {ι : Type w}
    (A : RelStruct σ α) (G : SimpleGraph ι) (β : ι → Set α) : Prop where
  /-- The decomposition graph `G` is a tree. -/
  isTree : G.IsTree
  /-- Every element of the universe belongs to at least one bag. -/
  cover_elem : ∀ a : α, ∃ v : ι, a ∈ β v
  /-- Every constraint's elements are contained in at least one bag. -/
  cover_constraint : ∀ c : Constraint A, ∃ v : ι, Set.range c.tuple ⊆ β v
  /-- Running intersection property along paths in `G`. -/
  running_intersection : ∀ ⦃u v : ι⦄ ⦃a : α⦄, a ∈ β u → a ∈ β v →
    ∀ ⦃p : G.Walk u v⦄, p.IsPath → ∀ ⦃w : ι⦄, w ∈ p.support → a ∈ β w

/-- A `σ`-structure `A` has treewidth strictly less than `k` if it admits a finite tree
decomposition whose bags all have cardinality at most `k`. -/
def HasTreewidthLt {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (β : Fin n → Finset α),
    IsTreeDecomposition A G (fun v ↦ (β v : Set α)) ∧ ∀ v : Fin n, (β v).card ≤ k

/-! ### Incidence labels, incidence matrices, and stochastic matrices -/

/-- The set of labels `L = {(S, R) | R ∈ σ, S ⊆ [arity R]}`. -/
abbrev Label (σ : RelSig.{u}) : Type u :=
  Σ R : σ.Rel, Finset (Fin (σ.arity R))

/-- Whether a label `(S, R)` has nonempty coordinate set `S`. -/
def Label.IsNonempty {σ : RelSig.{u}} (ℓ : Label σ) : Prop :=
  ℓ.2.Nonempty

/-- The set of coordinate positions where `a` occurs in the tuple of constraint `c`. -/
noncomputable def labelSet {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α)
    (a : α) (c : Constraint A) : Finset (Fin (σ.arity c.sym)) :=
  @Finset.filter (Fin (σ.arity c.sym)) (fun i ↦ c.tuple i = a) (Classical.decPred _) Finset.univ

/-- Membership in `labelSet A a c`. -/
theorem mem_labelSet_iff {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α)
    (a : α) (c : Constraint A) (i : Fin (σ.arity c.sym)) :
    i ∈ labelSet A a c ↔ c.tuple i = a := by
  classical
  unfold labelSet
  have h : i ∈ @Finset.filter _ (fun j ↦ c.tuple j = a) (Classical.decPred _) Finset.univ ↔
      i ∈ Finset.univ ∧ c.tuple i = a :=
    Finset.mem_filter
  rw [h]
  simp only [Finset.mem_univ, true_and]

/-- The matrix representation `M_A[a, c] = (S, R)` where `S = {i | c.tuple i = a}`. -/
@[expose] noncomputable def labelMatrix {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α)
    (a : α) (c : Constraint A) : Label σ :=
  ⟨c.sym, labelSet A a c⟩

/-- The 0-1 incidence matrix `M_A^ℓ ∈ {0, 1}^{A × C_A}` for a label `ℓ ∈ L`. -/
noncomputable def incidenceMatrix {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α)
    (ℓ : Label σ) : Matrix α (Constraint A) ℝ :=
  Matrix.of fun a c ↦ @ite ℝ (labelMatrix A a c = ℓ) (Classical.propDecidable _) 1 0

/-- Characterization of `1`-entries of `incidenceMatrix A ℓ`. -/
theorem incidenceMatrix_apply_eq_one_iff {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α)
    (ℓ : Label σ) (a : α) (c : Constraint A) :
    incidenceMatrix A ℓ a c = 1 ↔ labelMatrix A a c = ℓ := by
  simp only [incidenceMatrix, Matrix.of_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not]

/-- Characterization of `0`-entries of `incidenceMatrix A ℓ`. -/
theorem incidenceMatrix_apply_eq_zero_iff {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α)
    (ℓ : Label σ) (a : α) (c : Constraint A) :
    incidenceMatrix A ℓ a c = 0 ↔ labelMatrix A a c ≠ ℓ := by
  simp only [incidenceMatrix, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]

/-- Every entry of `incidenceMatrix A ℓ` is nonnegative. -/
theorem incidenceMatrix_nonneg {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α)
    (ℓ : Label σ) (a : α) (c : Constraint A) :
    0 ≤ incidenceMatrix A ℓ a c := by
  simp only [incidenceMatrix, Matrix.of_apply]
  split_ifs <;> norm_num

/-- A rectangular matrix `M : Matrix β α ℝ` is left stochastic (column stochastic) if all entries
are nonnegative and every column sums to `1`. -/
def IsLeftStochastic {α β : Type*} [Fintype β] (M : Matrix β α ℝ) : Prop :=
  (∀ b a, 0 ≤ M b a) ∧ ∀ a, ∑ b, M b a = 1

/-- A rectangular matrix `M : Matrix β α ℝ` is doubly stochastic if all entries are nonnegative
and all row sums and column sums equal `1` (which forces `|α| = |β|`). -/
def IsDoublyStochastic {α β : Type*} [Fintype α] [Fintype β] (M : Matrix β α ℝ) : Prop :=
  (∀ b a, 0 ≤ M b a) ∧ (∀ b, ∑ a, M b a = 1) ∧ (∀ a, ∑ b, M b a = 1)

/-- Every doubly stochastic matrix is left stochastic. -/
theorem IsDoublyStochastic.isLeftStochastic {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix β α ℝ} (hM : IsDoublyStochastic M) : IsLeftStochastic M :=
  ⟨hM.1, hM.2.2⟩

/-- The transpose of a doubly stochastic matrix is doubly stochastic. -/
theorem IsDoublyStochastic.transpose {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix β α ℝ} (hM : IsDoublyStochastic M) : IsDoublyStochastic Mᵀ :=
  ⟨fun _ _ ↦ hM.1 _ _, hM.2.2, hM.2.1⟩

/-- A doubly stochastic matrix forces equal row and column cardinalities. -/
theorem IsDoublyStochastic.card_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix β α ℝ} (hM : IsDoublyStochastic M) :
    Fintype.card β = Fintype.card α := by
  have h : (Fintype.card β : ℝ) = (Fintype.card α : ℝ) := by
    calc (Fintype.card β : ℝ)
        = ∑ _ : β, (1 : ℝ) := by simp
      _ = ∑ b : β, ∑ a : α, M b a := by simp_rw [hM.2.1]
      _ = ∑ a : α, ∑ b : β, M b a := Finset.sum_comm
      _ = ∑ _ : α, (1 : ℝ) := by simp_rw [hM.2.2]
      _ = (Fintype.card α : ℝ) := by simp
  exact_mod_cast h

/-- Equivalence with Mathlib's `doublyStochastic` submonoid for square matrices. -/
theorem isDoublyStochastic_iff_mem_mathlib {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) :
    IsDoublyStochastic M ↔ M ∈ doublyStochastic ℝ α := by
  rw [mem_doublyStochastic_iff_sum]
  rfl

/-- Product of left stochastic matrices is left stochastic. -/
theorem IsLeftStochastic.mul {α β γ : Type*} [Fintype β] [Fintype γ]
    {M : Matrix γ β ℝ} {N : Matrix β α ℝ}
    (hM : IsLeftStochastic M) (hN : IsLeftStochastic N) :
    IsLeftStochastic (M * N) := by
  refine ⟨fun c a ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hM.1 c b) (hN.1 b a), fun a ↦ ?_⟩
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  calc ∑ b : β, ∑ c : γ, M c b * N b a
      = ∑ b : β, (∑ c : γ, M c b) * N b a := by simp_rw [Finset.sum_mul]
    _ = ∑ b : β, N b a := by simp_rw [hM.2, one_mul]
    _ = 1 := hN.2 a

/-- Product of doubly stochastic matrices is doubly stochastic. -/
theorem IsDoublyStochastic.mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {M : Matrix γ β ℝ} {N : Matrix β α ℝ}
    (hM : IsDoublyStochastic M) (hN : IsDoublyStochastic N) :
    IsDoublyStochastic (M * N) := by
  refine ⟨fun c a ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hM.1 c b) (hN.1 b a),
    fun c ↦ ?_, (hM.isLeftStochastic.mul hN.isLeftStochastic).2⟩
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  calc ∑ b : β, ∑ a : α, M c b * N b a
      = ∑ b : β, M c b * ∑ a : α, N b a := by simp_rw [Finset.mul_sum]
    _ = ∑ b : β, M c b := by simp_rw [hN.2.1, mul_one]
    _ = 1 := hM.2.1 c

/-- Condition (1) of Theorem `le:digraph`: fractional isomorphism of `σ`-structures via doubly
stochastic matrices `X` and `Y` intertwining every `M^ℓ`. -/
def FractionalIso {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] (A : RelStruct σ α) (B : RelStruct σ β) : Prop :=
  ∃ (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
    IsDoublyStochastic X ∧ IsDoublyStochastic Y ∧
    ∀ ℓ : Label σ,
      X * incidenceMatrix A ℓ = incidenceMatrix B ℓ * Y ∧
      incidenceMatrix A ℓ * Yᵀ = Xᵀ * incidenceMatrix B ℓ

/-! ### Iterated degrees and equitable partitions -/

/-- The type of `k`-th iterated degree colors for signature `σ`. -/
@[expose] def IterDegree (σ : RelSig.{u}) : ℕ → Type u
  | 0 => ULift.{u} Bool
  | k + 1 => Multiset (Label σ × IterDegree σ k)

/-- The `k`-th iterated degree `δ_k^A(x)` for `x ∈ A ⊕ Constraint A`. -/
noncomputable def iterDegree {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (A : RelStruct σ α) : (k : ℕ) → α ⊕ Constraint A → IterDegree σ k
  | 0, .inl _ => ULift.up false
  | 0, .inr _ => ULift.up true
  | k + 1, .inl a =>
      (Finset.univ : Finset (Constraint A)).val.map fun c ↦
        (labelMatrix A a c, iterDegree A k (.inr c))
  | k + 1, .inr c =>
      (Finset.univ : Finset α).val.map fun a ↦
        (labelMatrix A a c, iterDegree A k (.inl a))

/-- Two `σ`-structures `A` and `B` have the same iterated degree sequence if for every `k ≥ 0`,
the multisets `{{δ_k^A(x) | x ∈ A ∪ C_A}}` and `{{δ_k^B(y) | y ∈ B ∪ C_B}}` coincide. -/
def HasSameIterDegreeSeq {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] (A : RelStruct σ α) (B : RelStruct σ β) : Prop :=
  ∀ k : ℕ,
    (Finset.univ : Finset (α ⊕ Constraint A)).val.map (iterDegree A k) =
    (Finset.univ : Finset (β ⊕ Constraint B)).val.map (iterDegree B k)

/-- An equitable partition `(P, Q)` of a `σ`-structure `A`, represented by class assignment maps
`elemClass : α → ι` and `constrClass : Constraint A → κ` together with parameters `c` and `d`. -/
structure EquitablePartition {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (A : RelStruct σ α) (ι : Type*) (κ : Type*) where
  /-- Assignment of universe elements to `P`-classes. -/
  elemClass : α → ι
  /-- Assignment of constraints to `Q`-classes. -/
  constrClass : Constraint A → κ
  /-- Parameter `c^ℓ_{i, j}` from condition `(P1)`. -/
  cParam : Label σ → ι → κ → ℕ
  /-- Parameter `d^ℓ_{j, i}` from condition `(P2)`. -/
  dParam : Label σ → κ → ι → ℕ
  /-- Condition `(P1)`: constant count of `Q_j`-constraints with label `ℓ` for each `a ∈ P_i`. -/
  eq_cParam : ∀ (i : ι) (a : α), elemClass a = i → ∀ (ℓ : Label σ) (j : κ),
    Nat.card {c : Constraint A // constrClass c = j ∧ labelMatrix A a c = ℓ} = cParam ℓ i j
  /-- Condition `(P2)`: constant count of `P_i`-elements with label `ℓ` for each `c ∈ Q_j`. -/
  eq_dParam : ∀ (j : κ) (c : Constraint A), constrClass c = j → ∀ (ℓ : Label σ) (i : ι),
    Nat.card {a : α // elemClass a = i ∧ labelMatrix A a c = ℓ} = dParam ℓ j i

/-- Two `σ`-structures `A` and `B` have a common equitable partition if they admit equitable
partitions indexed by common finite index sets with identical parameters and matching block
sizes. -/
def HasCommonEquitablePartition {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] (A : RelStruct σ α) (B : RelStruct σ β) : Prop :=
  ∃ (n m : ℕ) (PA : EquitablePartition A (Fin n) (Fin m))
    (PB : EquitablePartition B (Fin n) (Fin m)),
    PA.cParam = PB.cParam ∧ PA.dParam = PB.dParam ∧
    (∀ i : Fin n, Nat.card {a : α // PA.elemClass a = i} =
      Nat.card {b : β // PB.elemClass b = i}) ∧
    (∀ j : Fin m, Nat.card {c : Constraint A // PA.constrClass c = j} =
      Nat.card {c : Constraint B // PB.constrClass c = j})

/-! ### Sherali-Adams hierarchy `SA^k` and the star transformation `*_k` -/

/-- A feasible solution to the `k`-th level Sherali-Adams relaxation `SA^k(A, B)` (equations
`(SA1)`–`(SA4)` of `arXiv:2107.02956`). -/
structure SASolution {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    (k : ℕ) (A : RelStruct σ α) (B : RelStruct σ β) where
  /-- Variable `p_V(f)` for `V ⊆ A` with `1 ≤ |V| ≤ k` and `f : V → B`. -/
  pVar : ∀ (V : Finset α), 1 ≤ V.card → V.card ≤ k → (V → β) → ℝ
  /-- Variable `p_{R(a)}(f)` for `R(a) ∈ C_A` and `f : {a} → B`. -/
  pConstr : ∀ (c : Constraint A), (c.varFinset → β) → ℝ
  /-- Nonnegativity and upper bound `0 ≤ p_V(f) ≤ 1`. -/
  pVar_mem_Icc : ∀ V h1 hk f, 0 ≤ pVar V h1 hk f ∧ pVar V h1 hk f ≤ 1
  /-- Nonnegativity and upper bound `0 ≤ p_{R(a)}(f) ≤ 1`. -/
  pConstr_mem_Icc : ∀ c f, 0 ≤ pConstr c f ∧ pConstr c f ≤ 1
  /-- `(SA1)`: `∑_{f : V → B} p_V(f) = 1` for `1 ≤ |V| ≤ k`. -/
  sa1 : ∀ (V : Finset α) (h1 : 1 ≤ V.card) (hk : V.card ≤ k),
    finSum (fun f : V → β ↦ pVar V h1 hk f) = 1
  /-- `(SA2)`: marginal consistency `p_U(f) = ∑_{g|_U = f} p_V(g)` for `U ⊆ V`, `1 ≤ |U|`,
  `|V| ≤ k`. -/
  sa2 : ∀ (U V : Finset α) (hUV : U ⊆ V)
    (hU1 : 1 ≤ U.card) (hUk : U.card ≤ k) (hV1 : 1 ≤ V.card) (hVk : V.card ≤ k) (f : U → β),
    pVar U hU1 hUk f =
      finSum fun g : V → β ↦
        @ite ℝ (∀ u : U, g ⟨u.1, hUV u.2⟩ = f u)
          (Classical.propDecidable _) (pVar V hV1 hVk g) 0
  /-- `(SA3)`: constraint marginal consistency `p_U(f) = ∑_{g|_U = f} p_{R(a)}(g)`. -/
  sa3 : ∀ (c : Constraint A) (U : Finset α) (hUc : U ⊆ c.varFinset)
    (hU1 : 1 ≤ U.card) (hUk : U.card ≤ k) (f : U → β),
    pVar U hU1 hUk f =
      finSum fun g : c.varFinset → β ↦
        @ite ℝ (∀ u : U, g ⟨u.1, hUc u.2⟩ = f u)
          (Classical.propDecidable _) (pConstr c g) 0
  /-- `(SA4)`: `p_{R(a)}(f) = 0` whenever `f(a) ∉ R(B)`. -/
  sa4 : ∀ (c : Constraint A) (f : c.varFinset → β),
    (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∉ B.rel c.sym → pConstr c f = 0

/-- Feasibility of `SA^k(A, B)`. -/
def SAFeasible {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    (k : ℕ) (A : RelStruct σ α) (B : RelStruct σ β) : Prop :=
  Nonempty (SASolution k A B)

/-- Relation symbols of the star-transformed signature `σ*_k`. -/
inductive StarRel (σ : RelSig.{u}) (k : ℕ) : Type u
  /-- Unary tuple-equality relation `T_{j, S}` (`j + 1 ≤ k`, `S ⊆ [j + 1]`). -/
  | tupEq (j : Fin k) (S : Finset (Fin (j.val + 1)))
  /-- Binary tuple-projection relation `T_{j, i}` (`i : [j' + 1] → [j + 1]`). -/
  | tupProj (j j' : Fin k) (idx : Fin (j'.val + 1) → Fin (j.val + 1))
  /-- Unary constraint-equality relation `R_S` (`S ⊆ [arity R]`). -/
  | relEq (R : σ.Rel) (S : Finset (Fin (σ.arity R)))
  /-- Binary constraint-projection relation `R_i` (`i : [j + 1] → [arity R]`). -/
  | relProj (R : σ.Rel) (j : Fin k) (idx : Fin (j.val + 1) → Fin (σ.arity R))

noncomputable instance StarRel.instFintype (σ : RelSig.{u}) [Fintype σ.Rel] (k : ℕ) :
    Fintype (StarRel σ k) := by
  classical
  let e : StarRel σ k ≃
      (Σ j : Fin k, Finset (Fin (j.val + 1))) ⊕
      (Σ p : Fin k × Fin k, Fin (p.2.val + 1) → Fin (p.1.val + 1)) ⊕
      (Σ R : σ.Rel, Finset (Fin (σ.arity R))) ⊕
      (Σ p : σ.Rel × Fin k, Fin (p.2.val + 1) → Fin (σ.arity p.1)) :=
    { toFun
        | .tupEq j S => .inl ⟨j, S⟩
        | .tupProj j j' idx => .inr (.inl ⟨(j, j'), idx⟩)
        | .relEq R S => .inr (.inr (.inl ⟨R, S⟩))
        | .relProj R j idx => .inr (.inr (.inr ⟨(R, j), idx⟩))
      invFun
        | .inl ⟨j, S⟩ => .tupEq j S
        | .inr (.inl ⟨(j, j'), idx⟩) => .tupProj j j' idx
        | .inr (.inr (.inl ⟨R, S⟩)) => .relEq R S
        | .inr (.inr (.inr ⟨(R, j), idx⟩)) => .relProj R j idx
      left_inv x := by cases x <;> rfl
      right_inv x := by rcases x with ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- The star-transformed signature `σ*_k`. -/
@[expose] def starSig (σ : RelSig.{u}) (k : ℕ) : RelSig.{u} where
  Rel := StarRel σ k
  arity
    | .tupEq _ _ => 1
    | .tupProj _ _ _ => 2
    | .relEq _ _ => 1
    | .relProj _ _ _ => 2
  arity_pos R := by cases R <;> exact Nat.zero_lt_succ _

noncomputable instance starSig.instFintypeRel (σ : RelSig.{u}) [Fintype σ.Rel] (k : ℕ) :
    Fintype (starSig σ k).Rel :=
  StarRel.instFintype σ k

/-- Arity of `.tupEq` in `starSig`. -/
theorem starSig_arity_tupEq (σ : RelSig.{u}) (k : ℕ) (j : Fin k)
    (S : Finset (Fin (j.val + 1))) :
    (starSig σ k).arity (.tupEq j S) = 1 :=
  rfl

/-- Arity of `.tupProj` in `starSig`. -/
theorem starSig_arity_tupProj (σ : RelSig.{u}) (k : ℕ) (j j' : Fin k)
    (idx : Fin (j'.val + 1) → Fin (j.val + 1)) :
    (starSig σ k).arity (.tupProj j j' idx) = 2 :=
  rfl

/-- Arity of `.relEq` in `starSig`. -/
theorem starSig_arity_relEq (σ : RelSig.{u}) (k : ℕ) (R : σ.Rel)
    (S : Finset (Fin (σ.arity R))) :
    (starSig σ k).arity (.relEq R S) = 1 :=
  rfl

/-- Arity of `.relProj` in `starSig`. -/
theorem starSig_arity_relProj (σ : RelSig.{u}) (k : ℕ) (R : σ.Rel) (j : Fin k)
    (idx : Fin (j.val + 1) → Fin (σ.arity R)) :
    (starSig σ k).arity (.relProj R j idx) = 2 :=
  rfl

/-- The universe `A*_k = (⋃_{1 ≤ j ≤ k} A^j) ⊔ C_A` of the star-transformed structure. -/
@[expose] def StarElem {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α) (k : ℕ) :
    Type (max u v) :=
  (Σ j : Fin k, Fin (j.val + 1) → α) ⊕ Constraint A

instance StarElem.instFintype {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (A : RelStruct σ α) (k : ℕ) : Fintype (StarElem A k) :=
  @instFintypeSum _ _ Sigma.instFintype (Constraint.instFintype A)

/-- The star-transformed structure `A*_k` over signature `starSig σ k`. -/
noncomputable def starStruct {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (k : ℕ) (A : RelStruct σ α) : RelStruct (starSig σ k) (StarElem A k) where
  rel
    | .tupEq j S =>
        @Finset.filter (Fin 1 → StarElem A k)
          (fun t ↦ ∃ a : Fin (j.val + 1) → α, t 0 = .inl ⟨j, a⟩ ∧ ∀ i ∈ S, ∀ i' ∈ S, a i = a i')
          (Classical.decPred _) Finset.univ
    | .tupProj j j' idx =>
        @Finset.filter (Fin 2 → StarElem A k)
          (fun t ↦ ∃ a : Fin (j.val + 1) → α, t 0 = .inl ⟨j, a⟩ ∧ t 1 = .inl ⟨j', a ∘ idx⟩)
          (Classical.decPred _) Finset.univ
    | .relEq R S =>
        @Finset.filter (Fin 1 → StarElem A k)
          (fun t ↦ ∃ (a : Fin (σ.arity R) → α) (ha : a ∈ A.rel R),
            t 0 = .inr (Constraint.mk R a ha) ∧ ∀ i ∈ S, ∀ i' ∈ S, a i = a i')
          (Classical.decPred _) Finset.univ
    | .relProj R j idx =>
        @Finset.filter (Fin 2 → StarElem A k)
          (fun t ↦ ∃ (a : Fin (σ.arity R) → α) (ha : a ∈ A.rel R),
            t 0 = .inr (Constraint.mk R a ha) ∧ t 1 = .inl ⟨j, a ∘ idx⟩)
          (Classical.decPred _) Finset.univ

/-- Membership in `T_{j, S}(A*_k)`. -/
theorem mem_starStruct_tupEq_iff {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (k : ℕ) (A : RelStruct σ α) (j : Fin k) (S : Finset (Fin (j.val + 1)))
    (t : Fin 1 → StarElem A k) :
    t ∈ (starStruct k A).rel (.tupEq j S) ↔
      ∃ a : Fin (j.val + 1) → α, t 0 = .inl ⟨j, a⟩ ∧ ∀ i ∈ S, ∀ i' ∈ S, a i = a i' := by
  exact (@Finset.mem_filter (Fin 1 → StarElem A k) _ (Classical.decPred _) _ _).trans
    (and_iff_right (Finset.mem_univ t))

/-- Membership in `T_{j, idx}(A*_k)`. -/
theorem mem_starStruct_tupProj_iff {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (k : ℕ) (A : RelStruct σ α) (j j' : Fin k) (idx : Fin (j'.val + 1) → Fin (j.val + 1))
    (t : Fin 2 → StarElem A k) :
    t ∈ (starStruct k A).rel (.tupProj j j' idx) ↔
      ∃ a : Fin (j.val + 1) → α, t 0 = .inl ⟨j, a⟩ ∧ t 1 = .inl ⟨j', a ∘ idx⟩ := by
  exact (@Finset.mem_filter (Fin 2 → StarElem A k) _ (Classical.decPred _) _ _).trans
    (and_iff_right (Finset.mem_univ t))

/-- Membership in `R_S(A*_k)`. -/
theorem mem_starStruct_relEq_iff {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (k : ℕ) (A : RelStruct σ α) (R : σ.Rel) (S : Finset (Fin (σ.arity R)))
    (t : Fin 1 → StarElem A k) :
    t ∈ (starStruct k A).rel (.relEq R S) ↔
      ∃ (a : Fin (σ.arity R) → α) (ha : a ∈ A.rel R),
        t 0 = .inr (Constraint.mk R a ha) ∧ ∀ i ∈ S, ∀ i' ∈ S, a i = a i' := by
  exact (@Finset.mem_filter (Fin 1 → StarElem A k) _ (Classical.decPred _) _ _).trans
    (and_iff_right (Finset.mem_univ t))

/-- Membership in `R_idx(A*_k)`. -/
theorem mem_starStruct_relProj_iff {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (k : ℕ) (A : RelStruct σ α) (R : σ.Rel) (j : Fin k) (idx : Fin (j.val + 1) → Fin (σ.arity R))
    (t : Fin 2 → StarElem A k) :
    t ∈ (starStruct k A).rel (.relProj R j idx) ↔
      ∃ (a : Fin (σ.arity R) → α) (ha : a ∈ A.rel R),
        t 0 = .inr (Constraint.mk R a ha) ∧ t 1 = .inl ⟨j, a ∘ idx⟩ := by
  exact (@Finset.mem_filter (Fin 2 → StarElem A k) _ (Classical.decPred _) _ _).trans
    (and_iff_right (Finset.mem_univ t))

/-- The `k`-th level fractional-isomorphism equivalence `A ≡_k B`, defined as fractional
isomorphism of `A*_k` and `B*_k` (for `k ≥ 1`). -/
def WLEquiv {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] (k : ℕ) (A : RelStruct σ α) (B : RelStruct σ β) : Prop :=
  FractionalIso (starStruct k A) (starStruct k B)

/-! ### Basic Linear Programming (BLP), symmetric polymorphisms, and Sherali-Adams polytope `P^k` -/

/-- A feasible solution to the Basic Linear Programming relaxation `BLP(A, B)` of Kun et al.
(2012), coinciding with `SA^1(A, B)` on loop-free instances `A`. -/
structure BLPSolution {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    (A : RelStruct σ α) (B : RelStruct σ β) where
  /-- Assignment probability `p_a(b)` for `a ∈ A`, `b ∈ B`. -/
  pVar : α → β → ℝ
  /-- Constraint distribution `p_{R(a)}(b)` for `R(a) ∈ C_A`, `b ∈ R(B)`. -/
  pConstr : ∀ (c : Constraint A), {t : Fin (σ.arity c.sym) → β // t ∈ B.rel c.sym} → ℝ
  /-- Nonnegativity `0 ≤ p_a(b)`. -/
  pVar_nonneg : ∀ a b, 0 ≤ pVar a b
  /-- Nonnegativity `0 ≤ p_{R(a)}(b)`. -/
  pConstr_nonneg : ∀ c t, 0 ≤ pConstr c t
  /-- Normalization `∑_{b ∈ B} p_a(b) = 1` for every `a ∈ A`. -/
  sum_pVar : ∀ a : α, ∑ b : β, pVar a b = 1
  /-- Coordinate marginal consistency `p_{a[i]}(b) = ∑_{t ∈ R(B), t[i] = b} p_{R(a)}(t)`. -/
  marginal : ∀ (c : Constraint A) (i : Fin (σ.arity c.sym)) (b : β),
    pVar (c.tuple i) b =
      ∑ t : {t : Fin (σ.arity c.sym) → β // t ∈ B.rel c.sym},
        @ite ℝ (t.1 i = b) (Classical.propDecidable _) (pConstr c t) 0

/-- Feasibility of `BLP(A, B)`. -/
def BLPFeasible {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    (A : RelStruct σ α) (B : RelStruct σ β) : Prop :=
  Nonempty (BLPSolution A B)

/-- An `m`-ary symmetric polymorphism of a `σ`-structure `B`, reusing `Cslib.Logic.IsPolymorphism`.
-/
def IsSymPolymorphism {σ : RelSig.{u}} {β : Type w} (B : RelStruct σ β)
    (m : ℕ) (f : (Fin m → β) → β) : Prop :=
  (∀ R : σ.Rel, Cslib.Logic.IsPolymorphism f {t | t ∈ B.rel R}) ∧
  (∀ (τ : Equiv.Perm (Fin m)) (x : Fin m → β), f (x ∘ τ) = f x)

/-- `B` has symmetric polymorphisms of all positive arities. -/
def HasSymPolymorphisms {σ : RelSig.{u}} {β : Type w} (B : RelStruct σ β) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ f : (Fin m → β) → β, IsSymPolymorphism B m f

/-- The lifted Sherali-Adams polytope `P^k_L(A, B)` of Appendix A (`main.tex`, equations
`(eq:blp2)`–`(eq:blp3)` and Section 2's Sherali-Adams lift).
A linear inequality `∑_e c_e x_e ≥ d` multiplied by `∏_{i ∈ I} x_i ∏_{j ∈ J} (1 - x_j)`
(with `I ∩ J = ∅`, `|I ∪ J| ≤ k - 1`) and linearized (`x_e^2 ↦ x_e`, `∏_{e ∈ K} x_e ↦ y_K`)
gives `∑_{S ⊆ J} (-1)^{|S|} (∑_e c_e y_{I ∪ S ∪ {e}} - d · y_{I ∪ S}) ≥ 0`. -/
structure SAPolytopeSol {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    (k : ℕ) (A : RelStruct σ α) (B : RelStruct σ β) where
  /-- Linearized monomial variables `y_K` for subsets `K ⊆ A × B`. -/
  y : Set (α × β) → ℝ
  /-- Empty monomial normalization `y_∅ = 1`. -/
  y_empty : y ∅ = 1
  /-- Lifted nonnegativity `0 ≤ x_{a, b}`. -/
  lift_nonneg : ∀ (I J : Finset (α × β)), Disjoint I J → I.card + J.card ≤ k - 1 →
    ∀ (a : α) (b : β),
      0 ≤ ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card * y ((I : Set _) ∪ (S : Set _) ∪ {(a, b)})
  /-- Lifted upper bound `1 - x_{a, b} ≥ 0`. -/
  lift_le_one : ∀ (I J : Finset (α × β)), Disjoint I J → I.card + J.card ≤ k - 1 →
    ∀ (a : α) (b : β),
      0 ≤ ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card *
        (y ((I : Set _) ∪ (S : Set _)) - y ((I : Set _) ∪ (S : Set _) ∪ {(a, b)}))
  /-- Lifted equality `(eq:blp2)`: `∑_{b ∈ B} x_{a, b} = 1`. -/
  lift_sum_eq_one : ∀ (I J : Finset (α × β)), Disjoint I J → I.card + J.card ≤ k - 1 →
    ∀ (a : α),
      ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card *
        ((∑ b : β, y ((I : Set _) ∪ (S : Set _) ∪ {(a, b)})) - y ((I : Set _) ∪ (S : Set _))) = 0
  /-- Lifted forbidden-tuple inequality `(eq:blp3)`:
  `∑_{a ∈ {a_vec}} x_{a, f(a)} ≤ |{a_vec}| - 1` whenever `f(a_vec) ∉ R(B)`. -/
  lift_forbid : ∀ (I J : Finset (α × β)), Disjoint I J → I.card + J.card ≤ k - 1 →
    ∀ (c : Constraint A) (f : c.varFinset → β),
      (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∉ B.rel c.sym →
      0 ≤ ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card *
        (((c.varFinset.card : ℝ) - 1) * y ((I : Set _) ∪ (S : Set _)) -
          ∑ u : c.varFinset, y ((I : Set _) ∪ (S : Set _) ∪ {(u.1, f u)}))

/-- Nonemptiness of the Sherali-Adams polytope `P^k(A, B)` (equivalently `P^k_L(A, B)`). -/
def SAPolytopeNonempty {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    (k : ℕ) (A : RelStruct σ α) (B : RelStruct σ β) : Prop :=
  Nonempty (SAPolytopeSol k A B)

/-! ### Semantic API lemmas -/

/-- Characterization of adjacency in the factor graph `factorGraph A`. -/
theorem factorGraph_adj_inl_inr_iff {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α)
    (a : α) (c : Constraint A) :
    (factorGraph A).Adj (.inl a) (.inr c) ↔ ∃ i, c.tuple i = a :=
  Iff.rfl

/-- Characterization of adjacency in the factor graph `factorGraph A` (symmetric direction). -/
theorem factorGraph_adj_inr_inl_iff {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α)
    (c : Constraint A) (a : α) :
    (factorGraph A).Adj (.inr c) (.inl a) ↔ ∃ i, c.tuple i = a :=
  Iff.rfl

/-- No two universe elements are adjacent in `factorGraph A`. -/
@[simp] theorem not_factorGraph_adj_inl_inl {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α)
    (a₁ a₂ : α) : ¬(factorGraph A).Adj (.inl a₁) (.inl a₂) :=
  id

/-- No two constraints are adjacent in `factorGraph A`. -/
@[simp] theorem not_factorGraph_adj_inr_inr {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α)
    (c₁ c₂ : Constraint A) : ¬(factorGraph A).Adj (.inr c₁) (.inr c₂) :=
  id

/-- Characterization of `IsFTree`. -/
theorem isFTree_iff {σ : RelSig.{u}} {α : Type v} (T : RelStruct σ α) :
    IsFTree T ↔ (factorGraph T).IsTree :=
  Iff.rfl

/-- Extract `(factorGraph T).IsTree` from `IsFTree T`. -/
theorem IsFTree.isTree {σ : RelSig.{u}} {α : Type v} {T : RelStruct σ α}
    (hT : IsFTree T) : (factorGraph T).IsTree :=
  (isFTree_iff T).1 hT

/-- Symmetry of a graph's edge relation. -/
theorem IsGraph.symm {α : Type v} {A : RelStruct graphSig α} (hA : IsGraph A)
    {u v : α} (h : ![u, v] ∈ A.rel ()) : ![v, u] ∈ A.rel () :=
  hA.1 u v h

/-- Irreflexivity of a graph's edge relation. -/
theorem IsGraph.irrefl {α : Type v} {A : RelStruct graphSig α} (hA : IsGraph A) (u : α) :
    ![u, u] ∉ A.rel () :=
  hA.2 u

/-- Entries of a left stochastic matrix are nonnegative. -/
theorem IsLeftStochastic.nonneg {α β : Type*} [Fintype β] {M : Matrix β α ℝ}
    (hM : IsLeftStochastic M) (b : β) (a : α) : 0 ≤ M b a :=
  hM.1 b a

/-- Columns of a left stochastic matrix sum to `1`. -/
theorem IsLeftStochastic.sum_col {α β : Type*} [Fintype β] {M : Matrix β α ℝ}
    (hM : IsLeftStochastic M) (a : α) : ∑ b, M b a = 1 :=
  hM.2 a

/-- Entries of a doubly stochastic matrix are nonnegative. -/
theorem IsDoublyStochastic.nonneg {α β : Type*} [Fintype α] [Fintype β] {M : Matrix β α ℝ}
    (hM : IsDoublyStochastic M) (b : β) (a : α) : 0 ≤ M b a :=
  hM.1 b a

/-- Rows of a doubly stochastic matrix sum to `1`. -/
theorem IsDoublyStochastic.sum_row {α β : Type*} [Fintype α] [Fintype β] {M : Matrix β α ℝ}
    (hM : IsDoublyStochastic M) (b : β) : ∑ a, M b a = 1 :=
  hM.2.1 b

/-- Columns of a doubly stochastic matrix sum to `1`. -/
theorem IsDoublyStochastic.sum_col {α β : Type*} [Fintype α] [Fintype β] {M : Matrix β α ℝ}
    (hM : IsDoublyStochastic M) (a : α) : ∑ b, M b a = 1 :=
  hM.2.2 a

/-- The `0`-th endpoint of a graph constraint. -/
@[expose] def graphFst {α : Type v} {A : RelStruct graphSig α} (c : Constraint A) : α :=
  c.tuple ⟨0, by cases c.sym; decide⟩

/-- The `1`-st endpoint of a graph constraint. -/
@[expose] def graphSnd {α : Type v} {A : RelStruct graphSig α} (c : Constraint A) : α :=
  c.tuple ⟨1, by cases c.sym; decide⟩

/-- First endpoint of a sigma-constructed graph constraint. -/
theorem graphFst_sigma {α : Type v} {A : RelStruct graphSig α}
    (t : {t : Fin (graphSig.arity PUnit.unit) → α // t ∈ A.rel PUnit.unit}) :
    graphFst (⟨PUnit.unit, t⟩ : Constraint A) = t.1 (0 : Fin 2) :=
  rfl

/-- Second endpoint of a sigma-constructed graph constraint. -/
theorem graphSnd_sigma {α : Type v} {A : RelStruct graphSig α}
    (t : {t : Fin (graphSig.arity PUnit.unit) → α // t ∈ A.rel PUnit.unit}) :
    graphSnd (⟨PUnit.unit, t⟩ : Constraint A) = t.1 (1 : Fin 2) :=
  rfl

/-- Every graph constraint has `![graphFst c, graphSnd c] ∈ A.rel ()`. -/
theorem graphFst_graphSnd_mem {α : Type v} {A : RelStruct graphSig α} (c : Constraint A) :
    ![graphFst c, graphSnd c] ∈ A.rel () := by
  cases c with
  | mk R t =>
    cases R
    have h : ![graphFst (⟨(), t⟩ : Constraint A), graphSnd ⟨(), t⟩] = t.1 := by
      ext i
      fin_cases i <;> rfl
    exact h.symm ▸ t.2

/-- Characterization of `IsLoopFree`. -/
theorem isLoopFree_iff {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α) :
    IsLoopFree A ↔ ∀ (R : σ.Rel) (t : Fin (σ.arity R) → α), t ∈ A.rel R → Function.Injective t :=
  Iff.rfl

/-- Characterization of `IsGraph`. -/
theorem isGraph_iff {α : Type v} (A : RelStruct graphSig α) :
    IsGraph A ↔
      (∀ u v : α, ![u, v] ∈ A.rel () → ![v, u] ∈ A.rel ()) ∧
      (∀ u : α, ![u, u] ∉ A.rel ()) :=
  Iff.rfl

/-- Characterization of `HasTreewidthLt`. -/
theorem hasTreewidthLt_iff {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α) (k : ℕ) :
    HasTreewidthLt A k ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (β : Fin n → Finset α),
        IsTreeDecomposition A G (fun v ↦ (β v : Set α)) ∧ ∀ v : Fin n, (β v).card ≤ k :=
  Iff.rfl

/-- Characterization of `Label.IsNonempty`. -/
theorem label_isNonempty_iff {σ : RelSig.{u}} (ℓ : Label σ) :
    ℓ.IsNonempty ↔ ℓ.2.Nonempty :=
  Iff.rfl

/-- Characterization of `IsLeftStochastic`. -/
theorem isLeftStochastic_iff {α β : Type*} [Fintype β] (M : Matrix β α ℝ) :
    IsLeftStochastic M ↔ (∀ b a, 0 ≤ M b a) ∧ ∀ a, ∑ b, M b a = 1 :=
  Iff.rfl

/-- Characterization of `IsDoublyStochastic`. -/
theorem isDoublyStochastic_iff {α β : Type*} [Fintype α] [Fintype β] (M : Matrix β α ℝ) :
    IsDoublyStochastic M ↔ (∀ b a, 0 ≤ M b a) ∧ (∀ b, ∑ a, M b a = 1) ∧ (∀ a, ∑ b, M b a = 1) :=
  Iff.rfl

/-- Characterization of `FractionalIso`. -/
theorem fractionalIso_iff {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] (A : RelStruct σ α) (B : RelStruct σ β) :
    FractionalIso A B ↔
      ∃ (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
        IsDoublyStochastic X ∧ IsDoublyStochastic Y ∧
        ∀ ℓ : Label σ,
          X * incidenceMatrix A ℓ = incidenceMatrix B ℓ * Y ∧
          incidenceMatrix A ℓ * Yᵀ = Xᵀ * incidenceMatrix B ℓ :=
  Iff.rfl

/-- Base case of `iterDegree` on universe elements. -/
@[simp] theorem iterDegree_zero_inl {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (A : RelStruct σ α) (a : α) :
    iterDegree A 0 (.inl a) = ULift.up false := by
  unfold iterDegree; rfl

/-- Base case of `iterDegree` on constraints. -/
@[simp] theorem iterDegree_zero_inr {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (A : RelStruct σ α) (c : Constraint A) :
    iterDegree A 0 (.inr c) = ULift.up true := by
  unfold iterDegree; rfl

/-- Step case of `iterDegree` on universe elements. -/
@[simp] theorem iterDegree_succ_inl {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (A : RelStruct σ α) (k : ℕ) (a : α) :
    iterDegree A (k + 1) (.inl a) =
      (Finset.univ : Finset (Constraint A)).val.map fun c ↦
        (labelMatrix A a c, iterDegree A k (.inr c)) := by
  rw [iterDegree]

/-- Step case of `iterDegree` on constraints. -/
@[simp] theorem iterDegree_succ_inr {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (A : RelStruct σ α) (k : ℕ) (c : Constraint A) :
    iterDegree A (k + 1) (.inr c) =
      (Finset.univ : Finset α).val.map fun a ↦
        (labelMatrix A a c, iterDegree A k (.inl a)) := by
  rw [iterDegree]

/-- Characterization of `HasSameIterDegreeSeq`. -/
theorem hasSameIterDegreeSeq_iff {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] (A : RelStruct σ α) (B : RelStruct σ β) :
    HasSameIterDegreeSeq A B ↔
      ∀ k : ℕ,
        (Finset.univ : Finset (α ⊕ Constraint A)).val.map (iterDegree A k) =
        (Finset.univ : Finset (β ⊕ Constraint B)).val.map (iterDegree B k) :=
  Iff.rfl

/-- Characterization of `HasCommonEquitablePartition`. -/
theorem hasCommonEquitablePartition_iff {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] (A : RelStruct σ α) (B : RelStruct σ β) :
    HasCommonEquitablePartition A B ↔
      ∃ (n m : ℕ) (PA : EquitablePartition A (Fin n) (Fin m))
        (PB : EquitablePartition B (Fin n) (Fin m)),
        PA.cParam = PB.cParam ∧ PA.dParam = PB.dParam ∧
        (∀ i : Fin n, Nat.card {a : α // PA.elemClass a = i} =
          Nat.card {b : β // PB.elemClass b = i}) ∧
        (∀ j : Fin m, Nat.card {c : Constraint A // PA.constrClass c = j} =
          Nat.card {c : Constraint B // PB.constrClass c = j}) :=
  Iff.rfl

/-- Characterization of `SAFeasible`. -/
theorem saFeasible_iff {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    (k : ℕ) (A : RelStruct σ α) (B : RelStruct σ β) :
    SAFeasible k A B ↔ Nonempty (SASolution k A B) :=
  Iff.rfl

/-- Characterization of `WLEquiv`. -/
theorem wlEquiv_iff {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] (k : ℕ) (A : RelStruct σ α) (B : RelStruct σ β) :
    WLEquiv k A B ↔ FractionalIso (starStruct k A) (starStruct k B) :=
  Iff.rfl

/-- Characterization of `BLPFeasible`. -/
theorem blpFeasible_iff {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    (A : RelStruct σ α) (B : RelStruct σ β) :
    BLPFeasible A B ↔ Nonempty (BLPSolution A B) :=
  Iff.rfl

/-- Characterization of `IsSymPolymorphism`. -/
theorem isSymPolymorphism_iff {σ : RelSig.{u}} {β : Type w} (B : RelStruct σ β)
    (m : ℕ) (f : (Fin m → β) → β) :
    IsSymPolymorphism B m f ↔
      (∀ R : σ.Rel, Cslib.Logic.IsPolymorphism f {t | t ∈ B.rel R}) ∧
      (∀ (τ : Equiv.Perm (Fin m)) (x : Fin m → β), f (x ∘ τ) = f x) :=
  Iff.rfl

/-- Characterization of `HasSymPolymorphisms`. -/
theorem hasSymPolymorphisms_iff {σ : RelSig.{u}} {β : Type w} (B : RelStruct σ β) :
    HasSymPolymorphisms B ↔
      ∀ m : ℕ, 0 < m → ∃ f : (Fin m → β) → β, IsSymPolymorphism B m f :=
  Iff.rfl

/-- Characterization of `SAPolytopeNonempty`. -/
theorem saPolytopeNonempty_iff {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    (k : ℕ) (A : RelStruct σ α) (B : RelStruct σ β) :
    SAPolytopeNonempty k A B ↔ Nonempty (SAPolytopeSol k A B) :=
  Iff.rfl

/-- Explicit entry formula for `incidenceMatrix A ℓ`. -/
theorem incidenceMatrix_apply {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α)
    (ℓ : Label σ) (a : α) (c : Constraint A) :
    incidenceMatrix A ℓ a c =
      @ite ℝ (labelMatrix A a c = ℓ) (Classical.propDecidable _) 1 0 := by
  unfold incidenceMatrix
  rfl

/-- Explicit entry formula for `adjMatrix A`. -/
theorem adjMatrix_apply {α : Type v} (A : RelStruct graphSig α) (u v : α) :
    adjMatrix A u v = @ite ℝ (![u, v] ∈ A.rel ()) (Classical.propDecidable _) 1 0 := by
  unfold adjMatrix
  rfl

/-- Every entry of `incidenceMatrix A ℓ` is `0` or `1`, and summing over all `ℓ` with `ℓ.1 = c.sym`
yields `1`. -/
theorem sum_incidenceMatrix_eq_one {σ : RelSig.{u}} {α : Type v} (A : RelStruct σ α)
    (a : α) (c : Constraint A) :
    ∑ S : Finset (Fin (σ.arity c.sym)), incidenceMatrix A ⟨c.sym, S⟩ a c = 1 := by
  classical
  simp_rw [incidenceMatrix_apply]
  rw [Finset.sum_eq_single (labelSet A a c)]
  · simp [labelMatrix]
  · intro S _ hS
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    intro h
    exact hS (eq_of_heq (Sigma.mk.inj h).2).symm
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `FractionalIso` is reflexive. -/
theorem fractionalIso_refl {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (A : RelStruct σ α) : FractionalIso A A := by
  classical
  refine ⟨1, 1, ?_, ?_, fun ℓ ↦ ?_⟩
  · refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [Matrix.one_apply]; split_ifs <;> norm_num
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
  · refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [Matrix.one_apply]; split_ifs <;> norm_num
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
  · simp

/-- `FractionalIso` is symmetric. -/
theorem fractionalIso_symm {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] {A : RelStruct σ α} {B : RelStruct σ β}
    (h : FractionalIso A B) : FractionalIso B A := by
  rcases h with ⟨X, Y, hX, hY, hinter⟩
  refine ⟨Xᵀ, Yᵀ, hX.transpose, hY.transpose, fun ℓ ↦ ?_⟩
  rcases hinter ℓ with ⟨h1, h2⟩
  exact ⟨h2.symm, by simpa using h1.symm⟩

/-- `FractionalIso` is transitive. -/
theorem fractionalIso_trans {σ : RelSig.{u}} [Fintype σ.Rel] {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    {A : RelStruct σ α} {B : RelStruct σ β} {C : RelStruct σ γ}
    (hAB : FractionalIso A B) (hBC : FractionalIso B C) : FractionalIso A C := by
  rcases hAB with ⟨X₁, Y₁, hX₁, hY₁, hinter₁⟩
  rcases hBC with ⟨X₂, Y₂, hX₂, hY₂, hinter₂⟩
  refine ⟨X₂ * X₁, Y₂ * Y₁, hX₂.mul hX₁, hY₂.mul hY₁, fun ℓ ↦ ?_⟩
  rcases hinter₁ ℓ with ⟨h11, h12⟩
  rcases hinter₂ ℓ with ⟨h21, h22⟩
  refine ⟨?_, ?_⟩
  · calc (X₂ * X₁) * incidenceMatrix A ℓ
        = X₂ * (X₁ * incidenceMatrix A ℓ) := Matrix.mul_assoc _ _ _
      _ = X₂ * (incidenceMatrix B ℓ * Y₁) := by rw [h11]
      _ = (X₂ * incidenceMatrix B ℓ) * Y₁ := (Matrix.mul_assoc _ _ _).symm
      _ = (incidenceMatrix C ℓ * Y₂) * Y₁ := by rw [h21]
      _ = incidenceMatrix C ℓ * (Y₂ * Y₁) := Matrix.mul_assoc _ _ _
  · calc incidenceMatrix A ℓ * (Y₂ * Y₁)ᵀ
        = incidenceMatrix A ℓ * (Y₁ᵀ * Y₂ᵀ) := by rw [Matrix.transpose_mul]
      _ = (incidenceMatrix A ℓ * Y₁ᵀ) * Y₂ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (X₁ᵀ * incidenceMatrix B ℓ) * Y₂ᵀ := by rw [h12]
      _ = X₁ᵀ * (incidenceMatrix B ℓ * Y₂ᵀ) := Matrix.mul_assoc _ _ _
      _ = X₁ᵀ * (X₂ᵀ * incidenceMatrix C ℓ) := by rw [h22]
      _ = (X₁ᵀ * X₂ᵀ) * incidenceMatrix C ℓ := (Matrix.mul_assoc _ _ _).symm
      _ = (X₂ * X₁)ᵀ * incidenceMatrix C ℓ := by rw [Matrix.transpose_mul]

/-- An isomorphism induces a fractional isomorphism. -/
theorem fractionalIso_of_relIso {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] {A : RelStruct σ α} {B : RelStruct σ β}
    (e : RelIso A B) : FractionalIso A B := by
  classical
  let eC : Constraint A ≃ Constraint B :=
    { toFun := e.toRelHom.mapConstraint
      invFun := e.symm.toRelHom.mapConstraint
      left_inv c := by
        cases c with
        | mk R t =>
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          ext i; exact e.symm_apply_apply (t.1 i)
      right_inv c := by
        cases c with
        | mk R t =>
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          ext i; exact e.apply_symm_apply (t.1 i) }
  let X : Matrix β α ℝ := Matrix.of fun b a ↦ if e a = b then 1 else 0
  let Y : Matrix (Constraint B) (Constraint A) ℝ :=
    Matrix.of fun cB cA ↦ if eC cA = cB then 1 else 0
  have hlabel : ∀ a c, labelMatrix B (e a) (eC c) = labelMatrix A a c := by
    intro a c
    refine Sigma.ext rfl (heq_of_eq ?_)
    change labelSet B (e a) (eC c) = labelSet A a c
    ext i
    have h1 := mem_labelSet_iff B (e a) (eC c) i
    have h2 := mem_labelSet_iff A a c i
    exact h1.trans (e.toEquiv.injective.eq_iff.trans h2.symm)
  refine ⟨X, Y, ?_, ?_, fun ℓ ↦ ?_⟩
  · refine ⟨fun b a ↦ by simp only [X, Matrix.of_apply]; split_ifs <;> norm_num, fun b ↦ ?_,
      fun a ↦ ?_⟩
    · simp only [X, Matrix.of_apply]
      rw [Finset.sum_eq_single (e.symm b)]
      · simp only [RelIso.apply_symm_apply, ↓reduceIte]
      · intro a _ ha
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro h
        exact ha (e.toEquiv.injective (h.trans (e.apply_symm_apply b).symm))
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [X, Matrix.of_apply]
      rw [Finset.sum_eq_single (e a)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · refine ⟨fun cB cA ↦ by simp only [Y, Matrix.of_apply]; split_ifs <;> norm_num, fun cB ↦ ?_,
      fun cA ↦ ?_⟩
    · simp only [Y, Matrix.of_apply]
      rw [Finset.sum_eq_single (eC.symm cB)]
      · simp
      · intro cA _ hcA
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro h; exact hcA (eC.injective (by simp [h]))
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [Y, Matrix.of_apply]
      rw [Finset.sum_eq_single (eC cA)]
      · simp
      · intro cB _ hcB; simp [Ne.symm hcB]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · refine ⟨?_, ?_⟩
    · ext b cA
      simp only [Matrix.mul_apply, X, Y, Matrix.of_apply]
      rw [Finset.sum_eq_single (e.symm b), Finset.sum_eq_single (eC cA)]
      · simp only [RelIso.apply_symm_apply, ↓reduceIte, one_mul, mul_one]
        simp_rw [incidenceMatrix_apply]
        have h := hlabel (e.symm b) cA
        rw [RelIso.apply_symm_apply] at h
        rw [h]
      · intro cB _ hcB; simp [Ne.symm hcB]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha
        have hne : e a ≠ b := fun h ↦ ha (e.toEquiv.injective (h.trans (e.apply_symm_apply b).symm))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · ext a cB
      simp only [Matrix.mul_apply, Matrix.transpose_apply, X, Y, Matrix.of_apply]
      rw [Finset.sum_eq_single (eC.symm cB), Finset.sum_eq_single (e a)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one, one_mul]
        simp_rw [incidenceMatrix_apply]
        have h := hlabel a (eC.symm cB)
        rw [Equiv.apply_symm_apply] at h
        rw [h]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro cA _ hcA
        have hne : eC cA ≠ cB := fun h ↦ hcA (eC.injective (by simp [h]))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim

end Papers.arxiv_2107_02956
