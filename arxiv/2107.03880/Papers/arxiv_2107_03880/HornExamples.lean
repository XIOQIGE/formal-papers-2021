module
/- Source paper attribution (adapted work):
   Authors: Chase Ford, Stefan Milius, and Lutz Schröder.
   Title: "Monads on Categories of Relational Structures", arXiv:2107.03880 (v1),
   https://arxiv.org/abs/2107.03880.
   Copyright © Matthew C. Ford and Stefan Milius and Lutz Schröder (2021),
   retained under CC BY 4.0.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 disclaimer of warranties).
   Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adapted work does not imply endorsement by the authors or licensor. -/

public import Mathlib.Order.Category.PartOrd
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2107_03880.RelationalStructures

import Mathlib.SetTheory.Cardinal.Regular

/-!
# Examples of Infinitary Horn Theories and Categories of Models

Explicit equality extensions of `λ`-ary Horn theories and concrete categorical equivalences for the
paper's five benchmark classes of relational Horn categories: sets, partially ordered sets,
`1`-bounded metric spaces with non-expansive maps, complete-lattice-valued relations via meet-dense
subfamilies, and partial algebras over finitary operation signatures.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `RelSignature.withEq`, `HornTheory.withExplicitEquality`,
  `HornTheory.instExpressesEqualityWithExplicitEquality`,
  `HornTheory.withExplicitEqualityEquiv`: extending any `λ`-ary Horn theory `H` with
  an explicit binary equality predicate without changing its category of models or carriers.
- `emptyRelSignature`, `emptyHornTheory`, `hornModelEmptyEquivType`: the trivial Horn theory
  `(∅, ∅)` and its concrete equivalence with `Type u`.
- `posetRelSignature`, `posetHornTheory`, `instExpressesEqualityPosetHornTheory`,
  `hornModelPosetEquivPartOrd`: the `ℵ₀`-ary Horn theory of partially ordered sets, its
  `ExpressesEquality` instance via `{x ≤ y, y ≤ x}`, and its concrete equivalence with `PartOrd`.
- `OneBoundedMet`, `NonExpansiveHom`, `lipschitzWith_one_iff`, `UnitIntervalRat`,
  `metricRelSignature`, `metricHornTheory`, `instExpressesEqualityMetricHornTheory`,
  `metricHornTheory_entails_eq_of_inv_nat`, `models_metricEdge_iff_dist_le`,
  `hornModelMetricEquivOneBoundedMet`: the `ℵ₁`-ary Horn theory of `1`-bounded metric spaces,
  syntactic entailment of equality from `{x =_{1/(n+1)} y | n : ℕ}`, induced infimum metric, and
  concrete equivalence with `OneBoundedMet`.
- `LValuedRel`, `LValuedRelHom`, `IsMeetDenseSubfamily`, `isMeetDenseSubfamily_univ`,
  `latticeRelSignature`, `latticeHornTheory`, `hornModelLatticeEquivLValuedRel`: `L`-valued
  relations over a complete lattice `L` and concrete equivalence with models of the `λ`-ary Horn
  theory over a meet-dense `L₀ ⊆ L`.
- `PartialOpSignature`, `PartialAlgebra`, `PartialAlgebraHom`, `partialAlgRelSignature`,
  `partialAlgHornTheory`, `hornModelPartialAlgEquiv`: partial `P`-algebras and concrete
  equivalence with models of their `ℵ₀`-ary relational Horn theory.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Section 3 (`sec:relationalstructures`) and Appendix A (`sec:app-relationalstructures`):
- `RelSignature.withEq`, `HornTheory.withExplicitEquality`,
  `HornTheory.withExplicitEqualityEquiv` ↔ w.l.o.g. justification in `assn:equality`.
- `emptyRelSignature`, `emptyHornTheory`, `hornModelEmptyEquivType` ↔
  `E:HornCategories` (`E:item-relcat-set`).
- `posetRelSignature`, `posetHornTheory`, `instExpressesEqualityPosetHornTheory`,
  `hornModelPosetEquivPartOrd` ↔ `E:HornCategories` (`E:item-relcat-pos`).
- `OneBoundedMet`, `metricHornTheory`, `instExpressesEqualityMetricHornTheory`,
  `metricHornTheory_entails_eq_of_inv_nat`, `hornModelMetricEquivOneBoundedMet` ↔
  `E:HornCategories` (`E:item-relcat-met`) and Appendix A (`sec:app-relationalstructures`,
  metric spaces).
- `LValuedRel`, `IsMeetDenseSubfamily`, `latticeHornTheory`,
  `hornModelLatticeEquivLValuedRel` ↔ `E:HornCategories` (item 4) and Appendix A
  (`sec:app-relationalstructures`, `L`-valued relations).
- `PartialOpSignature`, `PartialAlgebra`, `partialAlgHornTheory`,
  `hornModelPartialAlgEquiv` ↔ `E:HornCategories` (item 5).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_03880

open CategoryTheory Limits

universe u v

/-! ### 0. Shared Variable Indexing, Congruence Formulas, and Binary Signatures -/

/-- `Cardinal.aleph0` is a regular cardinal, registered as a scoped `Fact` instance. -/
scoped instance instFactIsRegularAleph0 : Fact Cardinal.aleph0.{u}.IsRegular :=
  Cardinal.fact_isRegular_aleph0

/-- `Cardinal.aleph 1` (`ℵ₁`) is a regular cardinal, registered as a scoped `Fact` instance. -/
scoped instance instFactIsRegularAlephOne : Fact (Cardinal.aleph.{u} 1).IsRegular :=
  ⟨Cardinal.isRegular_aleph_one⟩

/-- Canonical injection `ℕ ↪ lam.ord.ToType` supplying distinct variables for `lam`-ary Horn
formulas when `lam` is regular. -/
noncomputable def hornVar (lam : Cardinal.{u}) [Fact lam.IsRegular] : ℕ ↪ lam.ord.ToType :=
  have : Infinite lam.ord.ToType := Cardinal.infinite_iff.2 (by
    rw [Cardinal.mk_toType, Cardinal.card_ord]; exact Cardinal.IsRegular.aleph0_le Fact.out)
  Infinite.natEmbedding lam.ord.ToType

lemma card_lt_of_finite_set {α : Type u} (S : Set α) [Finite S]
    (lam : Cardinal.{u}) [Fact lam.IsRegular] : Cardinal.mk S < lam :=
  (hasCardinalLT_iff_cardinal_mk_lt S lam).1
    (hasCardinalLT_of_finite S lam (Cardinal.IsRegular.aleph0_le Fact.out))

/-- Extension of `f : ℕ → X` along `hornVar lam` using a fallback element `d : X`. -/
noncomputable def evalHornVar {X : Type*} (lam : Cardinal.{u}) [Fact lam.IsRegular]
    (d : X) (f : ℕ → X) : lam.ord.ToType → X := Function.extend (hornVar lam) f (fun _ ↦ d)

@[simp, grind =] lemma evalHornVar_apply {X : Type*} (lam : Cardinal.{u}) [Fact lam.IsRegular]
    (d : X) (f : ℕ → X) (n : ℕ) : evalHornVar lam d f (hornVar lam n) = f n :=
  (hornVar lam).injective.extend_apply f (fun _ ↦ d) n

lemma HornModel.satisfiesConcl_of_mem {sig : RelSignature.{u}} {lam : Cardinal.{u}}
    {H : HornTheory sig lam} (M : HornModel H) {φ : HornFormula sig lam} (hφ : φ ∈ H.axioms)
    (κ : lam.ord.ToType → M) (hprem : ∀ e ∈ φ.premises, e.map κ ∈ M.obj.edges) :
    M.obj.SatisfiesConcl (φ.concl.map κ) := by
  have hm := M.property; rw [HornTheory.isModel_def] at hm
  have hs := hm φ hφ; rw [RelStr.satisfiesFormula_def] at hs
  exact hs κ fun e he ↦ (RelStr.models_iff M.obj _).2 (hprem e he)

/-- Left variable tuple `i ↦ hornVar lam (2 * i)` for explicit congruence axioms. -/
noncomputable def congrVarLeft (lam : Cardinal.{u}) [Fact lam.IsRegular] (k : ℕ)
    (i : Fin k) : lam.ord.ToType := hornVar lam (2 * i.1)

/-- Right variable tuple `i ↦ hornVar lam (2 * i + 1)` for explicit congruence axioms. -/
noncomputable def congrVarRight (lam : Cardinal.{u}) [Fact lam.IsRegular] (k : ℕ)
    (i : Fin k) : lam.ord.ToType := hornVar lam (2 * i.1 + 1)

lemma injective_sumElim_congrVar (lam : Cardinal.{u}) [Fact lam.IsRegular] (k : ℕ) :
    Function.Injective (Sum.elim (congrVarLeft lam k) (congrVarRight lam k)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (by have := (hornVar lam).injective h; omega))
  · exfalso; have := (hornVar lam).injective h; omega
  · exfalso; have := (hornVar lam).injective h; omega
  · exact congrArg Sum.inr (Fin.ext (by have := (hornVar lam).injective h; omega))

lemma card_congrPremises_lt {sig : RelSignature.{u}} (lam : Cardinal.{u}) [Fact lam.IsRegular]
    (eqEdges : Set (RelEdge sig Bool)) [Finite eqEdges] (α : sig.Symbol) :
    Cardinal.mk ((⋃ i : Fin (sig.arity α), eqEdges.image (fun ψ ↦
        ψ.map (substPair (congrVarLeft lam (sig.arity α) i)
          (congrVarRight lam (sig.arity α) i)))) ∪
      {⟨α, congrVarLeft lam (sig.arity α)⟩} : Set (RelEdge sig lam.ord.ToType)) < lam := by
  have _ : Finite ((⋃ i : Fin (sig.arity α), eqEdges.image (fun ψ ↦
        ψ.map (substPair (congrVarLeft lam (sig.arity α) i)
          (congrVarRight lam (sig.arity α) i)))) ∪
      {⟨α, congrVarLeft lam (sig.arity α)⟩} : Set (RelEdge sig lam.ord.ToType)) :=
    Set.Finite.union (Set.finite_iUnion fun _ ↦ (Set.toFinite eqEdges).image _)
      (Set.finite_singleton _)
  exact card_lt_of_finite_set _ lam

/-- Canonical explicit congruence Horn formula for symbol `α` with respect to `eqEdges`. -/
noncomputable def congrHornFormula {sig : RelSignature.{u}} (lam : Cardinal.{u})
    [Fact lam.IsRegular] (eqEdges : Set (RelEdge sig Bool)) [Finite eqEdges]
    (α : sig.Symbol) : HornFormula sig lam :=
  ⟨(⋃ i : Fin (sig.arity α), eqEdges.image (fun ψ ↦
      ψ.map (substPair (congrVarLeft lam (sig.arity α) i)
        (congrVarRight lam (sig.arity α) i)))) ∪ {⟨α, congrVarLeft lam (sig.arity α)⟩},
    card_congrPremises_lt lam eqEdges α, .rel ⟨α, congrVarRight lam (sig.arity α)⟩⟩

lemma satisfiesFormula_congrHornFormula {sig : RelSignature.{u}} {lam : Cardinal.{u}}
    [Fact lam.IsRegular] {eqEdges : Set (RelEdge sig Bool)} [Finite eqEdges]
    {X : RelStr sig} (heq : ∀ a b : X, (∀ ψ ∈ eqEdges, ψ.map (substPair a b) ∈ X.edges) → a = b)
    (α : sig.Symbol) : X.SatisfiesFormula (congrHornFormula lam eqEdges α) := by
  rw [RelStr.satisfiesFormula_def]; intro κ hprem
  have hxy : κ ∘ congrVarLeft lam (sig.arity α) = κ ∘ congrVarRight lam (sig.arity α) :=
    funext fun i ↦ heq _ _ fun ψ hψ ↦ by
      have hm := hprem (ψ.map (substPair (congrVarLeft lam (sig.arity α) i)
        (congrVarRight lam (sig.arity α) i))) (Or.inl (Set.mem_iUnion.2 ⟨i, ψ, hψ, rfl⟩))
      simpa [RelStr.models_iff, RelEdge.map_comp, comp_substPair] using hm
  have hα := (RelStr.models_iff X _).1 (hprem ⟨α, congrVarLeft lam (sig.arity α)⟩ (Or.inr rfl))
  simpa [congrHornFormula, RelStr.models_iff, RelEdge.map_def, hxy] using hα

/-- Binary tuple `Fin 2 → S` sending `0 ↦ x` and `1 ↦ y`, compatible with `substPair`. -/
def binArgs {S : Type*} (x y : S) : Fin 2 → S := fun i ↦ substPair x y (decide (i = 1))

lemma binArgs_def {S : Type*} (x y : S) :
    binArgs x y = fun i ↦ substPair x y (decide (i = 1)) := rfl
@[simp, grind =] lemma binArgs_zero {S : Type*} (x y : S) : binArgs x y 0 = x := rfl
@[simp, grind =] lemma binArgs_one {S : Type*} (x y : S) : binArgs x y 1 = y := rfl
@[simp, grind =] lemma comp_binArgs {S T : Type*} (g : S → T) (x y : S) :
    g ∘ binArgs x y = binArgs (g x) (g y) := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
lemma binArgs_apply_zero_one {S : Type*} (f : Fin 2 → S) : binArgs (f 0) (f 1) = f :=
  funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
@[grind =] lemma substPair_comp_binArgs_bool {S : Type*} (x y : S) :
    substPair x y ∘ binArgs false true = binArgs x y := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
@[grind =] lemma substPair_comp_binArgs_bool_swap {S : Type*} (x y : S) :
    substPair x y ∘ binArgs true false = binArgs y x := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
@[simp, grind =] lemma binArgs_inj {S : Type*} {x₁ y₁ x₂ y₂ : S} :
    binArgs x₁ y₁ = binArgs x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩

/-- Binary relational signature with symbol type `Sym` where every symbol has arity `2`. -/
@[reducible] def binRelSignature (Sym : Type u) : RelSignature.{u} :=
  ⟨Sym, fun _ ↦ 2, fun _ ↦ Nat.zero_lt_two⟩

/-- Binary edge `α(x, y)` over `binRelSignature Sym`. -/
def binRelEdge {Sym : Type u} {S : Type v} (α : Sym) (x y : S) : RelEdge (binRelSignature Sym) S :=
  ⟨α, binArgs x y⟩

lemma binRelEdge_def {Sym : Type u} {S : Type v} (α : Sym) (x y : S) :
    binRelEdge α x y = ⟨α, binArgs x y⟩ := rfl
@[simp, grind =] lemma binRelEdge_map {Sym : Type u} {S T : Type*} (g : S → T) (α : Sym) (x y : S) :
    (binRelEdge α x y).map g = binRelEdge α (g x) (g y) := by
  simp [binRelEdge_def, RelEdge.map_def]
@[simp, grind =] lemma binRelEdge_inj {Sym : Type u} {S : Type v} {α₁ α₂ : Sym} {x₁ y₁ x₂ y₂ : S} :
    binRelEdge α₁ x₁ y₁ = binRelEdge α₂ x₂ y₂ ↔ α₁ = α₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hα, hx, hy⟩ ↦ hα ▸ hx ▸ hy ▸ rfl⟩
  have hα : α₁ = α₂ := congrArg RelEdge.rel h; subst hα
  exact ⟨rfl, binArgs_inj.1 (RelEdge.mk_eq_mk_iff.1 h)⟩
lemma exists_binRelEdge {Sym : Type u} {S : Type v} (e : RelEdge (binRelSignature Sym) S) :
    ∃ (α : Sym) (x y : S), binRelEdge α x y = e :=
  ⟨e.rel, e.args 0, e.args 1,
    congrArg (RelEdge.mk (sig := binRelSignature Sym) e.rel) (binArgs_apply_zero_one e.args)⟩

/-- Edge set over `binRelSignature Sym` cut out by a symbol-indexed binary predicate `R`. -/
def binRelEdges {Sym : Type u} {X : Type u} (R : Sym → X → X → Prop) :
    Set (RelEdge (binRelSignature Sym) X) :=
  {e | ∃ (α : Sym) (x y : X), R α x y ∧ binRelEdge α x y = e}

@[simp] lemma mem_binRelEdges {Sym : Type u} {X : Type u} (R : Sym → X → X → Prop)
    (α : Sym) (x y : X) : binRelEdge α x y ∈ binRelEdges R ↔ R α x y :=
  ⟨by rintro ⟨β, a, b, hR, he⟩; rcases binRelEdge_inj.1 he with ⟨rfl, rfl, rfl⟩; exact hR,
   fun h ↦ ⟨α, x, y, h, rfl⟩⟩

/-- Relation-preserving morphism between `binRelEdges` structures from a pointwise implication. -/
def binRelHomMk {Sym : Type u} {X Y : Type u} {R : Sym → X → X → Prop} {S : Sym → Y → Y → Prop}
    (g : X → Y) (hg : ∀ α x y, R α x y → S α (g x) (g y)) :
    (⟨X, binRelEdges R⟩ : RelStr (binRelSignature Sym)) ⟶ ⟨Y, binRelEdges S⟩ :=
  ⟨g, by
    rintro _ ⟨α, x, y, hxy, rfl⟩
    exact ⟨α, g x, g y, hg α x y hxy, (binRelEdge_map g α x y).symm⟩⟩

/-! ### 1. Explicit Equality Extension of Horn Theories -/

/-- Extension of a relational signature `sig` by a fresh binary equality symbol `none`. -/
@[reducible] def RelSignature.withEq (sig : RelSignature.{u}) : RelSignature.{u} where
  Symbol := Option sig.Symbol
  arity | none => 2 | some α => sig.arity α
  arity_pos | none => Nat.zero_lt_two | some α => sig.arity_pos α

/-- Binary edge `none(x, y)` for the explicit equality symbol in `sig.withEq`. -/
def withEqEdge {sig : RelSignature.{u}} {S : Type v} (x y : S) : RelEdge sig.withEq S :=
  ⟨none, binArgs x y⟩

lemma withEqEdge_def {sig : RelSignature.{u}} {S : Type v} (x y : S) :
    withEqEdge (sig := sig) x y = ⟨none, binArgs x y⟩ := rfl
@[simp, grind =] lemma withEqEdge_map {sig : RelSignature.{u}} {S T : Type*}
    (g : S → T) (x y : S) : (withEqEdge (sig := sig) x y).map g = withEqEdge (g x) (g y) := by
  simp [withEqEdge_def, RelEdge.map_def]
@[simp, grind =] lemma withEqEdge_inj {sig : RelSignature.{u}} {S : Type v} {x₁ y₁ x₂ y₂ : S} :
    withEqEdge (sig := sig) x₁ y₁ = withEqEdge x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by simp [withEqEdge_def]

/-- Inclusion of a `sig`-edge into `sig.withEq` via `some`. -/
def RelEdge.toWithEq {sig : RelSignature.{u}} {S : Type v} (e : RelEdge sig S) :
    RelEdge sig.withEq S := ⟨some e.rel, e.args⟩

@[simp, grind =] lemma RelEdge.toWithEq_map {sig : RelSignature.{u}} {S T : Type*}
    (g : S → T) (e : RelEdge sig S) : (e.toWithEq).map g = (e.map g).toWithEq := rfl
@[simp, grind =] lemma RelEdge.toWithEq_inj {sig : RelSignature.{u}} {S : Type v}
    {e₁ e₂ : RelEdge sig S} : e₁.toWithEq = e₂.toWithEq ↔ e₁ = e₂ := by
  rcases e₁ with ⟨α₁, f₁⟩; rcases e₂ with ⟨α₂, f₂⟩
  refine ⟨fun h ↦ ?_, congrArg RelEdge.toWithEq⟩
  have hrel : α₁ = α₂ := Option.some.inj (congrArg RelEdge.rel h); subst hrel
  exact congrArg (RelEdge.mk α₁) ((RelEdge.mk_eq_mk_iff (sig := sig.withEq) (α := some α₁)).1 h)

/-- Inclusion of a `HornConcl sig V` into `HornConcl sig.withEq V`. -/
def HornConcl.toWithEq {sig : RelSignature.{u}} {V : Type v} :
    HornConcl sig V → HornConcl sig.withEq V
  | .rel e => .rel e.toWithEq | .eq lhs rhs => .eq lhs rhs

@[simp, grind =] lemma HornConcl.toWithEq_map {sig : RelSignature.{u}} {V W : Type*}
    (g : V → W) (c : HornConcl sig V) : (c.toWithEq).map g = (c.map g).toWithEq := by
  cases c <;> rfl

/-- Inclusion of a `HornFormula sig lam` into `HornFormula sig.withEq lam`. -/
def HornFormula.toWithEq {sig : RelSignature.{u}} {lam : Cardinal.{u}}
    (φ : HornFormula sig lam) : HornFormula sig.withEq lam :=
  ⟨RelEdge.toWithEq '' φ.premises, Cardinal.mk_image_le.trans_lt φ.card_premises_lt,
    φ.concl.toWithEq⟩

/-- Singleton binary-edge set `{none(false, true)}` expressing equality in `sig.withEq`. -/
def withEqEdges (sig : RelSignature.{u}) : Set (RelEdge sig.withEq Bool) := {withEqEdge false true}

/-- `withEqEdges sig` is finite. -/
instance instFiniteWithEqEdges (sig : RelSignature.{u}) : Finite (withEqEdges sig) :=
  Set.finite_singleton _

section WithExplicitEquality
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} [Fact lam.IsRegular]

/-- Axiom scheme of `H.withExplicitEquality`. -/
inductive WithExplicitEqualityAxiom (H : HornTheory sig lam) :
    HornFormula sig.withEq lam → Prop
  /-- Lifted axiom `φ.toWithEq` from `φ ∈ H.axioms`. -/
  | lifted {φ : HornFormula sig lam} (hφ : φ ∈ H.axioms) : WithExplicitEqualityAxiom H φ.toWithEq
  /-- Reflexivity `⇒ none(v₀, v₀)`. -/
  | refl : WithExplicitEqualityAxiom H
      ⟨∅, card_lt_of_finite_set _ lam, .rel (withEqEdge (hornVar lam 0) (hornVar lam 0))⟩
  /-- Formal equality entailment `none(v₀, v₁) ⇒ v₀ = v₁`. -/
  | eq : WithExplicitEqualityAxiom H
      ⟨{withEqEdge (hornVar lam 0) (hornVar lam 1)}, card_lt_of_finite_set _ lam,
        .eq (hornVar lam 0) (hornVar lam 1)⟩
  /-- Explicit congruence of `β : sig.withEq.Symbol` under `withEqEdges sig`. -/
  | congr (β : sig.withEq.Symbol) :
      WithExplicitEqualityAxiom H (congrHornFormula lam (withEqEdges sig) β)

/-- Extension of a `lam`-ary Horn theory `H` over `sig` to `sig.withEq` by adjoining explicit
reflexivity, equality entailment, and relation-congruence axioms for `none`. -/
def HornTheory.withExplicitEquality (H : HornTheory sig lam) : HornTheory sig.withEq lam :=
  ⟨{φ | WithExplicitEqualityAxiom H φ}⟩

/-- `H.withExplicitEquality` expresses equality via `{none(false, true)}`. -/
instance HornTheory.instExpressesEqualityWithExplicitEquality (H : HornTheory sig lam) :
    H.withExplicitEquality.ExpressesEquality where
  eqEdges := withEqEdges sig
  eqEdges_nonempty := ⟨withEqEdge false true, rfl⟩
  card_eqEdges_lt := card_lt_of_finite_set (withEqEdges sig) lam
  refl_axiom := by
    rintro ψ rfl
    have h : (withEqEdge (sig := sig) false true).map (fun _ ↦ hornVar lam 0) =
        withEqEdge (hornVar lam 0) (hornVar lam 0) := by simp
    exact ⟨hornVar lam 0, card_lt_of_finite_set _ lam, h ▸ WithExplicitEqualityAxiom.refl⟩
  entails_eq x y := by
    let κ := evalHornVar lam x fun n ↦ if n = 1 then y else x
    simpa [κ] using HornEntails.step (H := H.withExplicitEquality)
      (E := (withEqEdges sig).image (fun ψ ↦ ψ.map (substPair x y)))
      WithExplicitEqualityAxiom.eq κ
      (by rintro _ rfl; exact HornEntails.base ⟨withEqEdge false true, rfl, by simp [κ]⟩)
  congr_axiom β :=
    ⟨congrVarLeft lam _, congrVarRight lam _, card_congrPremises_lt lam (withEqEdges sig) β,
      injective_sumElim_congrVar lam _, WithExplicitEqualityAxiom.congr β⟩

/-- Edge set of the `sig`-reduct of `X : RelStr sig.withEq` discarding `none`-edges. -/
def dropExplicitEqEdges (X : RelStr sig.withEq) : Set (RelEdge sig X) :=
  {e | e.toWithEq ∈ X.edges}

/-- Edge set of the `sig.withEq`-expansion of `Y : RelStr sig` interpreting `none` as `=`. -/
def addExplicitEqEdges (Y : RelStr sig) : Set (RelEdge sig.withEq Y) :=
  {e | (∃ y : Y, withEqEdge y y = e) ∨ ∃ e₀ ∈ Y.edges, e₀.toWithEq = e}

lemma isModel_dropExplicitEq {H : HornTheory sig lam} {X : RelStr sig.withEq}
    (hX : H.withExplicitEquality.IsModel X) : H.IsModel ⟨X.carrier, dropExplicitEqEdges X⟩ := by
  rw [HornTheory.isModel_def] at hX ⊢; intro φ hφ; rw [RelStr.satisfiesFormula_def]; intro κ hprem
  have hsat := hX φ.toWithEq (.lifted hφ); rw [RelStr.satisfiesFormula_def] at hsat
  have hc := hsat κ (by rintro _ ⟨e, he, rfl⟩; exact hprem e he)
  rcases φ with ⟨_, _, _ | _⟩ <;> exact hc

lemma isModel_addExplicitEq {H : HornTheory sig lam} {Y : RelStr sig}
    (hY : H.IsModel Y) : H.withExplicitEquality.IsModel ⟨Y.carrier, addExplicitEqEdges Y⟩ := by
  let Z : RelStr sig.withEq := ⟨Y.carrier, addExplicitEqEdges Y⟩
  rw [HornTheory.isModel_def] at hY ⊢; rintro _ (@⟨ψ, hψ⟩ | _ | _ | ⟨β⟩)
  · rw [RelStr.satisfiesFormula_def]; intro κ hprem
    have hsat := hY ψ hψ; rw [RelStr.satisfiesFormula_def] at hsat
    have hc := hsat κ fun e he ↦ by
      rcases (RelStr.models_iff Z _).1 (hprem e.toWithEq ⟨e, he, rfl⟩) with
        ⟨y, hy⟩ | ⟨e₀, he₀, heq⟩
      · cases congrArg RelEdge.rel hy
      · rw [RelEdge.toWithEq_map] at heq
        exact (RelStr.models_iff Y _).2 ((RelEdge.toWithEq_inj.1 heq) ▸ he₀)
    rcases ψ with ⟨_, _, c | ⟨u, v⟩⟩
    · exact (RelStr.models_iff Z _).2 (Or.inr ⟨c.map κ, hc, rfl⟩)
    · exact hc
  · rw [RelStr.satisfiesFormula_def]; intro κ _
    exact (RelStr.models_iff Z _).2 (Or.inl ⟨κ (hornVar lam 0), by simp⟩)
  · rw [RelStr.satisfiesFormula_def]; intro κ hprem
    rcases (RelStr.models_iff Z _).1 (hprem _ (Set.mem_singleton _)) with ⟨y, hy⟩ | ⟨_, _, h⟩
    · rw [withEqEdge_map, withEqEdge_inj] at hy; exact hy.1.symm.trans hy.2
    · cases congrArg RelEdge.rel h
  · refine satisfiesFormula_congrHornFormula (X := Z) (fun a b h ↦ ?_) β
    rcases h (withEqEdge false true) rfl with ⟨y, hy⟩ | ⟨_, _, hc⟩
    · rw [withEqEdge_map, substPair_false, substPair_true, withEqEdge_inj] at hy
      exact hy.1.symm.trans hy.2
    · cases congrArg RelEdge.rel hc

lemma mem_withEq_edges_iff {H : HornTheory sig lam} (M : HornModel H.withExplicitEquality)
    (e : RelEdge sig.withEq M) :
    e ∈ addExplicitEqEdges ⟨M.obj.carrier, dropExplicitEqEdges M.obj⟩ ↔ e ∈ M.obj.edges := by
  rcases e with ⟨none | α, args⟩
  · have hargs : withEqEdge (sig := sig) (args 0) (args 1) = ⟨none, args⟩ :=
      congrArg (RelEdge.mk (sig := sig.withEq) none) (binArgs_apply_zero_one args)
    have hmod := HornTheory.models_eqEdges_iff_eq H.withExplicitEquality M (args 0) (args 1)
    rw [← hargs]; refine ⟨?_, fun hm ↦ ?_⟩
    · rintro (⟨y, hy⟩ | ⟨_, _, hc⟩)
      · rcases withEqEdge_inj.1 hy with ⟨h0, h1⟩
        simpa [RelStr.models_iff] using hmod.2 (h0.symm.trans h1) (withEqEdge false true) rfl
      · cases congrArg RelEdge.rel hc
    · have heq : args 0 = args 1 := hmod.1 (by rintro _ rfl; simpa [RelStr.models_iff] using hm)
      exact Or.inl ⟨args 0, by simp [heq]⟩
  · refine ⟨?_, fun hm ↦ Or.inr ⟨⟨α, args⟩, hm, rfl⟩⟩
    rintro (⟨y, hy⟩ | ⟨e₀, he₀, heq⟩)
    · cases congrArg RelEdge.rel hy
    · exact heq ▸ he₀

/-- Concrete categorical equivalence `HornModel H.withExplicitEquality ≌ HornModel H` preserving
underlying carrier types and functions on the nose. -/
def HornTheory.withExplicitEqualityEquiv (H : HornTheory sig lam) :
    HornModel H.withExplicitEquality ≌ HornModel H where
  functor :=
    { obj M := ⟨⟨M.obj.carrier, dropExplicitEqEdges M.obj⟩, isModel_dropExplicitEq M.property⟩
      map f := ObjectProperty.homMk ⟨f.hom, fun _ he ↦ f.hom.map_edges he⟩
      map_id _ := by ext1; ext x; rfl
      map_comp _ _ := by ext1; ext x; rfl }
  inverse :=
    { obj N := ⟨⟨N.obj.carrier, addExplicitEqEdges N.obj⟩, isModel_addExplicitEq N.property⟩
      map g := ObjectProperty.homMk ⟨g.hom, by
        rintro _ (⟨y, rfl⟩ | ⟨e₀, he₀, rfl⟩)
        · exact Or.inl ⟨g.hom y, (withEqEdge_map g.hom y y).symm⟩
        · exact Or.inr ⟨e₀.map g.hom, g.hom.map_edges he₀, rfl⟩⟩
      map_id _ := by ext1; ext x; rfl
      map_comp _ _ := by ext1; ext x; rfl }
  unitIso := NatIso.ofComponents
    (fun M ↦ (HornTheory.IsModel H.withExplicitEquality).isoMk
      (RelStr.isoMk (Equiv.refl M.obj.carrier) fun a ↦ by
        change a.map id ∈ addExplicitEqEdges ⟨M.obj.carrier, dropExplicitEqEdges M.obj⟩ ↔
          a ∈ M.obj.edges
        rw [RelEdge.map_id]; exact mem_withEq_edges_iff M a))
    (fun _ ↦ by ext1; ext x; rfl)
  counitIso := NatIso.ofComponents
    (fun N ↦ (HornTheory.IsModel H).isoMk (RelStr.isoMk (Equiv.refl N.obj.carrier) fun a ↦ by
      change a.map id ∈ N.obj.edges ↔
        a ∈ dropExplicitEqEdges ⟨N.obj.carrier, addExplicitEqEdges N.obj⟩
      rw [RelEdge.map_id]; refine ⟨fun ha ↦ Or.inr ⟨a, ha, rfl⟩, ?_⟩
      rintro (⟨y, hy⟩ | ⟨e₀, he₀, heq⟩)
      · cases congrArg RelEdge.rel hy
      · exact (RelEdge.toWithEq_inj.1 heq) ▸ he₀))
    (fun _ ↦ by ext1; ext x; rfl)
  functor_unitIso_comp _ := by ext1; ext x; rfl

@[simp, grind =] theorem HornTheory.withExplicitEqualityEquiv_functor_carrier
    (H : HornTheory sig lam) (M : HornModel H.withExplicitEquality) :
    (H.withExplicitEqualityEquiv.functor.obj M).obj.carrier = M.obj.carrier := rfl

@[simp, grind =] theorem HornTheory.withExplicitEqualityEquiv_inverse_carrier
    (H : HornTheory sig lam) (N : HornModel H) :
    (H.withExplicitEqualityEquiv.inverse.obj N).obj.carrier = N.obj.carrier := rfl

end WithExplicitEquality

/-! ### 2. Sets via the Empty Relational Signature and Trivial Horn Theory -/

/-- The empty relational signature with `PEmpty` relation symbols. -/
@[reducible] def emptyRelSignature : RelSignature.{u} :=
  ⟨PEmpty.{u + 1}, PEmpty.elim, fun α ↦ α.elim⟩

/-- The trivial `lam`-ary Horn theory `(∅, ∅)` over `emptyRelSignature`. -/
def emptyHornTheory (lam : Cardinal.{u}) : HornTheory emptyRelSignature.{u} lam := ⟨∅⟩

/-- Concrete categorical equivalence between models of `emptyHornTheory lam` and `Type u`. -/
def hornModelEmptyEquivType (lam : Cardinal.{u}) :
    HornModel (emptyHornTheory.{u} lam) ≌ Type u where
  functor := { obj M := M.obj.carrier, map f := TypeCat.ofHom f.hom }
  inverse :=
    { obj S := ⟨⟨S, ∅⟩, by rw [HornTheory.isModel_def]; rintro _ ⟨⟩⟩
      map g := ObjectProperty.homMk ⟨g, by rintro _ ⟨⟩⟩
      map_id _ := by ext1; ext x; rfl
      map_comp _ _ := by ext1; ext x; rfl }
  unitIso := NatIso.ofComponents
    (fun M ↦ (HornTheory.IsModel (emptyHornTheory.{u} lam)).isoMk
      (RelStr.isoMk (Equiv.refl M.obj.carrier) fun e ↦ e.rel.elim))
    (fun _ ↦ by ext1; ext x; rfl)
  counitIso := NatIso.ofComponents (fun S ↦ Iso.refl S) (fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

@[simp, grind =] theorem hornModelEmptyEquivType_functor_obj (lam : Cardinal.{u})
    (M : HornModel (emptyHornTheory.{u} lam)) :
    (hornModelEmptyEquivType lam).functor.obj M = M.obj.carrier := rfl
@[simp, grind =] theorem hornModelEmptyEquivType_inverse_carrier (lam : Cardinal.{u})
    (S : Type u) : ((hornModelEmptyEquivType lam).inverse.obj S).obj.carrier = S := rfl

/-! ### 3. Partially Ordered Sets (`PartOrd`) -/

/-- Relational signature of a single binary relation symbol `≤`. -/
abbrev posetRelSignature : RelSignature.{u} := binRelSignature PUnit.{u + 1}

/-- Binary edge `x ≤ y` over `posetRelSignature`. -/
abbrev posetEdge {S : Type v} (x y : S) : RelEdge posetRelSignature.{u} S :=
  binRelEdge PUnit.unit x y

/-- Binary-variable equality edges `{x ≤ y, y ≤ x}` for `posetHornTheory`. -/
def posetEqEdges : Set (RelEdge posetRelSignature.{u} Bool) :=
  {posetEdge false true, posetEdge true false}

/-- `posetEqEdges` is finite. -/
instance instFinitePosetEqEdges : Finite posetEqEdges.{u} := (Set.finite_singleton _).insert _

/-- Axiom scheme of `posetHornTheory`: reflexivity, transitivity, antisymmetry, and congruence. -/
inductive PosetAxiom : HornFormula posetRelSignature.{u} Cardinal.aleph0.{u} → Prop
  /-- Reflexivity `⇒ x ≤ x`. -/
  | refl : PosetAxiom ⟨∅, card_lt_of_finite_set _ _,
      .rel (posetEdge (hornVar _ 0) (hornVar _ 0))⟩
  /-- Transitivity `{x ≤ y, y ≤ z} ⇒ x ≤ z`. -/
  | trans : PosetAxiom
      ⟨{posetEdge (hornVar _ 0) (hornVar _ 1), posetEdge (hornVar _ 1) (hornVar _ 2)},
        card_lt_of_finite_set _ _, .rel (posetEdge (hornVar _ 0) (hornVar _ 2))⟩
  /-- Antisymmetry `{x ≤ y, y ≤ x} ⇒ x = y`. -/
  | antisymm : PosetAxiom
      ⟨{posetEdge (hornVar _ 0) (hornVar _ 1), posetEdge (hornVar _ 1) (hornVar _ 0)},
        card_lt_of_finite_set _ _, .eq (hornVar _ 0) (hornVar _ 1)⟩
  /-- Explicit congruence of `≤` under `posetEqEdges`. -/
  | congr : PosetAxiom (congrHornFormula Cardinal.aleph0.{u} posetEqEdges.{u} PUnit.unit)

/-- The `ℵ₀`-ary Horn theory of partially ordered sets. -/
def posetHornTheory : HornTheory posetRelSignature.{u} Cardinal.aleph0.{u} := ⟨{φ | PosetAxiom φ}⟩

/-- `posetHornTheory` expresses equality via `Eq(x, y) = {x ≤ y, y ≤ x}`. -/
instance instExpressesEqualityPosetHornTheory : posetHornTheory.{u}.ExpressesEquality where
  eqEdges := posetEqEdges.{u}
  eqEdges_nonempty := ⟨posetEdge false true, Or.inl rfl⟩
  card_eqEdges_lt := card_lt_of_finite_set posetEqEdges.{u} Cardinal.aleph0.{u}
  refl_axiom := by
    rintro ψ (rfl | rfl)
    · have h : (posetEdge.{u} false true).map (fun _ ↦ hornVar Cardinal.aleph0.{u} 0) =
          posetEdge (hornVar _ 0) (hornVar _ 0) := by simp
      exact ⟨hornVar _ 0, card_lt_of_finite_set _ _, h ▸ PosetAxiom.refl⟩
    · have h : (posetEdge.{u} true false).map (fun _ ↦ hornVar Cardinal.aleph0.{u} 0) =
          posetEdge (hornVar _ 0) (hornVar _ 0) := by simp
      exact ⟨hornVar _ 0, card_lt_of_finite_set _ _, h ▸ PosetAxiom.refl⟩
  entails_eq x y := by
    let κ := evalHornVar Cardinal.aleph0.{u} x fun n ↦ if n = 1 then y else x
    simpa [κ] using HornEntails.step (H := posetHornTheory.{u})
      (E := posetEqEdges.{u}.image (fun ψ ↦ ψ.map (substPair x y))) PosetAxiom.antisymm κ (by
        rintro _ (rfl | rfl)
        · exact HornEntails.base ⟨posetEdge false true, Or.inl rfl, by simp [κ]⟩
        · exact HornEntails.base ⟨posetEdge true false, Or.inr rfl, by simp [κ]⟩)
  congr_axiom | PUnit.unit => ⟨congrVarLeft _ 2, congrVarRight _ 2,
    card_congrPremises_lt _ posetEqEdges.{u} PUnit.unit, injective_sumElim_congrVar _ 2, .congr⟩

/-- `PartialOrder` induced on the carrier of any model `M : HornModel posetHornTheory`. -/
@[instance_reducible]
def HornModel.posetPartialOrder (M : HornModel posetHornTheory.{u}) :
    PartialOrder M.obj.carrier where
  le x y := posetEdge x y ∈ M.obj.edges
  le_refl x := by
    simpa [RelStr.models_iff] using M.satisfiesConcl_of_mem .refl (fun _ ↦ x) (by simp)
  le_trans x y z hxy hyz := by
    let κ := evalHornVar Cardinal.aleph0.{u} x fun | 0 => x | 1 => y | _ => z
    simpa [RelStr.models_iff, κ] using
      M.satisfiesConcl_of_mem .trans κ (by rintro _ (rfl | rfl) <;> simpa [κ])
  le_antisymm x y hxy hyx := by
    let κ := evalHornVar Cardinal.aleph0.{u} x fun | 0 => x | _ => y
    simpa [κ] using M.satisfiesConcl_of_mem .antisymm κ (by rintro _ (rfl | rfl) <;> simpa [κ])

lemma isModel_partOrd (P : PartOrd.{u}) :
    posetHornTheory.{u}.IsModel ⟨P, binRelEdges fun _ x y ↦ x ≤ y⟩ := by
  rw [HornTheory.isModel_def]; rintro _ (_ | _ | _ | _)
  · rw [RelStr.satisfiesFormula_def]; intro κ _
    exact (RelStr.models_iff ⟨P, binRelEdges _⟩ _).2 (by simp)
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    have h₁ : κ (hornVar _ 0) ≤ κ (hornVar _ 1) := by
      simpa [RelStr.models_iff] using hp _ (Or.inl rfl)
    have h₂ : κ (hornVar _ 1) ≤ κ (hornVar _ 2) := by
      simpa [RelStr.models_iff] using hp _ (Or.inr rfl)
    exact (RelStr.models_iff ⟨P, binRelEdges _⟩ _).2 (by simpa using h₁.trans h₂)
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    exact le_antisymm (by simpa [RelStr.models_iff] using hp _ (Or.inl rfl))
      (by simpa [RelStr.models_iff] using hp _ (Or.inr rfl))
  · refine satisfiesFormula_congrHornFormula (X := ⟨P, binRelEdges _⟩) (fun a b h ↦ ?_) PUnit.unit
    exact le_antisymm (by simpa using h (posetEdge false true) (Or.inl rfl))
      (by simpa using h (posetEdge true false) (Or.inr rfl))

/-- Concrete categorical equivalence between `HornModel posetHornTheory` and `PartOrd`. -/
def hornModelPosetEquivPartOrd : HornModel posetHornTheory.{u} ≌ PartOrd.{u} where
  functor :=
    { obj M := @PartOrd.of M.obj.carrier (HornModel.posetPartialOrder M)
      map {M N} f :=
        let _ := HornModel.posetPartialOrder M; let _ := HornModel.posetPartialOrder N
        PartOrd.ofHom ⟨f.hom, fun x y hxy ↦ by
          change posetEdge (f.hom x) (f.hom y) ∈ N.obj.edges
          simpa [binRelEdge_map] using f.hom.map_edges hxy⟩
      map_id _ := PartOrd.ext fun _ ↦ rfl
      map_comp _ _ := PartOrd.ext fun _ ↦ rfl }
  inverse :=
    { obj P := ⟨⟨P, binRelEdges fun _ x y ↦ x ≤ y⟩, isModel_partOrd P⟩
      map g := ObjectProperty.homMk (binRelHomMk g.hom fun _ _ _ h ↦ g.hom.monotone h)
      map_id _ := by ext1; ext x; rfl
      map_comp _ _ := by ext1; ext x; rfl }
  unitIso := NatIso.ofComponents
    (fun M ↦ (HornTheory.IsModel posetHornTheory.{u}).isoMk
      (RelStr.isoMk (Equiv.refl M.obj.carrier) fun e ↦ by
        let _ := HornModel.posetPartialOrder M
        obtain ⟨⟨⟩, x, y, rfl⟩ := exists_binRelEdge e
        change (posetEdge x y).map id ∈
          binRelEdges (X := @PartOrd.of M.obj.carrier (HornModel.posetPartialOrder M))
            (fun _ a b ↦ a ≤ b) ↔ posetEdge x y ∈ M.obj.edges
        rw [RelEdge.map_id, mem_binRelEdges]; rfl))
    (fun _ ↦ by ext1; ext x; rfl)
  counitIso := NatIso.ofComponents
    (fun P ↦
      let Q : PartOrd.{u} := @PartOrd.of P (HornModel.posetPartialOrder
        ⟨⟨P, binRelEdges fun _ x y ↦ x ≤ y⟩, isModel_partOrd P⟩)
      { hom := ConcreteCategory.ofHom (C := PartOrd.{u}) (X := Q) (Y := P)
          ⟨id, fun x y h ↦ (mem_binRelEdges _ PUnit.unit x y).1 h⟩
        inv := ConcreteCategory.ofHom (C := PartOrd.{u}) (X := P) (Y := Q)
          ⟨id, fun x y h ↦ (mem_binRelEdges _ PUnit.unit x y).2 h⟩
        hom_inv_id := PartOrd.ext fun _ ↦ rfl
        inv_hom_id := PartOrd.ext fun _ ↦ rfl })
    (fun _ ↦ PartOrd.ext fun _ ↦ rfl)
  functor_unitIso_comp _ := PartOrd.ext fun _ ↦ rfl

@[simp, grind =] theorem hornModelPosetEquivPartOrd_functor_carrier
    (M : HornModel posetHornTheory.{u}) :
    (hornModelPosetEquivPartOrd.functor.obj M).carrier = M.obj.carrier := rfl
@[simp, grind =] theorem hornModelPosetEquivPartOrd_inverse_carrier (P : PartOrd.{u}) :
    (hornModelPosetEquivPartOrd.inverse.obj P).obj.carrier = P := rfl

/-! ### 4. `1`-Bounded Metric Spaces and Non-Expansive Maps -/

/-- A `1`-bounded metric space, equipping `carrier : Type u` with a `MetricSpace` structure whose
pairwise distances satisfy `dist x y ≤ 1`. -/
structure OneBoundedMet : Type (u + 1) where
  /-- Underlying carrier type of the `1`-bounded metric space. -/
  carrier : Type u
  /-- Genuine `MetricSpace` structure on `carrier`. -/
  [instMetricSpace : MetricSpace carrier]
  /-- Global `1`-boundedness of the metric. -/
  dist_le_one : ∀ x y : carrier, dist x y ≤ 1

scoped[Papers.arxiv_2107_03880] attribute [instance] OneBoundedMet.instMetricSpace

/-- Coercion from `OneBoundedMet` to its underlying carrier type. -/
instance OneBoundedMet.instCoeSort : CoeSort OneBoundedMet.{u} (Type u) := ⟨OneBoundedMet.carrier⟩

/-- A map between pseudometric spaces is `1`-Lipschitz if and only if it is non-expansive. -/
@[scoped simp] theorem lipschitzWith_one_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (f : X → Y) :
    LipschitzWith 1 f ↔ ∀ x y : X, dist (f x) (f y) ≤ dist x y := by
  simp [lipschitzWith_iff_dist_le_mul]

/-- Non-expansive (`1`-Lipschitz) morphisms between `1`-bounded metric spaces. -/
@[ext] structure NonExpansiveHom (X Y : OneBoundedMet.{u}) : Type u where
  /-- Underlying function between carriers. -/
  toFun : X → Y
  /-- Distance non-expansiveness `dist (toFun x) (toFun y) ≤ dist x y`. -/
  dist_le : ∀ x y : X, dist (toFun x) (toFun y) ≤ dist x y

namespace NonExpansiveHom
variable {X Y : OneBoundedMet.{u}}

/-- `FunLike` instance coercing `NonExpansiveHom X Y` to `X → Y`. -/
instance instFunLike : FunLike (NonExpansiveHom X Y) X Y where
  coe := NonExpansiveHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] lemma mk_apply (f : X → Y)
    (hf : ∀ x y : X, dist (f x) (f y) ≤ dist x y) (x : X) :
    (⟨f, hf⟩ : NonExpansiveHom X Y) x = f x := rfl

/-- Every `NonExpansiveHom` is `LipschitzWith 1`. -/
theorem lipschitzWith_one (f : NonExpansiveHom X Y) : LipschitzWith 1 f :=
  (lipschitzWith_one_iff f).2 f.dist_le

/-- Equivalence between `NonExpansiveHom X Y` and `1`-Lipschitz maps. -/
def equivLipschitzWithOne (X Y : OneBoundedMet.{u}) :
    NonExpansiveHom X Y ≃ {f : X → Y // LipschitzWith 1 f} where
  toFun f := ⟨f, f.lipschitzWith_one⟩
  invFun g := ⟨g.1, (lipschitzWith_one_iff g.1).1 g.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

end NonExpansiveHom

/-- Category structure on `OneBoundedMet` with `NonExpansiveHom` morphisms. -/
instance instCategoryOneBoundedMet : Category.{u} OneBoundedMet.{u} where
  Hom X Y := NonExpansiveHom X Y
  id _ := ⟨id, fun _ _ ↦ le_rfl⟩
  comp f g := ⟨g ∘ f, fun x y ↦ (g.dist_le (f x) (f y)).trans (f.dist_le x y)⟩

/-- `FunLike` instance on categorical morphisms `X ⟶ Y` in `OneBoundedMet`. -/
instance OneBoundedMet.instFunLikeHom {X Y : OneBoundedMet.{u}} : FunLike (X ⟶ Y) X Y :=
  NonExpansiveHom.instFunLike

@[ext] lemma OneBoundedMet.hom_ext {X Y : OneBoundedMet.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h

/-- Rational numbers in the closed unit interval `ℚ ∩ [0, 1]`. -/
abbrev UnitIntervalRat : Type := {q : ℚ // 0 ≤ q ∧ q ≤ 1}

namespace UnitIntervalRat
/-- `0` in `ℚ ∩ [0, 1]`. -/
def zero : UnitIntervalRat := ⟨0, le_rfl, zero_le_one⟩
/-- `1` in `ℚ ∩ [0, 1]`. -/
def one : UnitIntervalRat := ⟨1, zero_le_one, le_rfl⟩
/-- `1 / (n + 1)` in `ℚ ∩ [0, 1]` for `n : ℕ`. -/
def invSucc (n : ℕ) : UnitIntervalRat :=
  ⟨1 / (n + 1 : ℚ), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
@[simp, grind =] lemma val_zero : zero.1 = 0 := rfl
@[simp, grind =] lemma val_one : one.1 = 1 := rfl
@[simp, grind =] lemma val_invSucc (n : ℕ) : (invSucc n).1 = 1 / (n + 1 : ℚ) := rfl
end UnitIntervalRat

private lemma exists_unitIntervalRat_btwn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {η : ℝ}
    (hη : 0 < η) : ∃ δ : UnitIntervalRat, r < (δ.1 : ℝ) ∧ (δ.1 : ℝ) < r + η := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right r hη) hr1)
  have hq1 : q ≤ 1 := by
    have hle : (q : ℝ) ≤ (1 : ℝ) := hq_lt.le.trans (min_le_right _ _); exact_mod_cast hle
  exact ⟨⟨q, Rat.cast_nonneg.1 (hr0.trans hq_gt.le), hq1⟩, hq_gt,
    hq_lt.trans_le (min_le_left _ _)⟩

/-- Relational signature of binary quantitative equality predicates `=_ε` for `ε ∈ ℚ ∩ [0, 1]`. -/
abbrev metricRelSignature : RelSignature.{u} := binRelSignature (ULift.{u} UnitIntervalRat)

/-- Binary edge `x =_ε y` over `metricRelSignature`. -/
abbrev metricEdge {S : Type v} (ε : UnitIntervalRat) (x y : S) : RelEdge metricRelSignature.{u} S :=
  binRelEdge (ULift.up ε) x y

/-- Binary-variable equality edge set `{x =_0 y}` for `metricHornTheory`. -/
def metricEqEdges : Set (RelEdge metricRelSignature.{u} Bool) :=
  {metricEdge UnitIntervalRat.zero false true}

/-- `metricEqEdges` is finite. -/
instance instFiniteMetricEqEdges : Finite metricEqEdges.{u} := Set.finite_singleton _

lemma card_metricArchPremises_lt (ε : UnitIntervalRat)
    (v₀ v₁ : (Cardinal.aleph.{u} 1).ord.ToType) :
    Cardinal.mk (Set.range fun δ : {δ : UnitIntervalRat // ε.1 < δ.1} ↦
      metricEdge.{u} δ.1 v₀ v₁) < Cardinal.aleph.{u} 1 := by
  have _ : Countable {δ : UnitIntervalRat // ε.1 < δ.1} :=
    Function.Injective.countable (f := fun δ ↦ (δ.1.1.num, δ.1.1.den)) fun _ _ h ↦
      Subtype.ext (Subtype.ext (Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
  have _ : Countable (Set.range fun δ : {δ : UnitIntervalRat // ε.1 < δ.1} ↦
      metricEdge.{u} δ.1 v₀ v₁) := (Set.countable_range _).to_subtype
  exact Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one

/-- Axiom scheme of `metricHornTheory`: `(Refl)`, `(Equal)`, `(Sym)`, `(Triang)`, `(Up)`, `(Arch)`,
and explicit congruence under `=_0`. -/
inductive MetricAxiom : HornFormula metricRelSignature.{u} (Cardinal.aleph.{u} 1) → Prop
  /-- `(Refl)`: `⇒ x =_0 x`. -/
  | refl : MetricAxiom ⟨∅, card_lt_of_finite_set _ _,
      .rel (metricEdge UnitIntervalRat.zero (hornVar _ 0) (hornVar _ 0))⟩
  /-- `(Equal)`: `x =_0 y ⇒ x = y`. -/
  | eq : MetricAxiom
      ⟨{metricEdge UnitIntervalRat.zero (hornVar _ 0) (hornVar _ 1)}, card_lt_of_finite_set _ _,
        .eq (hornVar _ 0) (hornVar _ 1)⟩
  /-- `(Sym)`: `x =_ε y ⇒ y =_ε x`. -/
  | symm (ε : UnitIntervalRat) : MetricAxiom
      ⟨{metricEdge ε (hornVar _ 0) (hornVar _ 1)}, card_lt_of_finite_set _ _,
        .rel (metricEdge ε (hornVar _ 1) (hornVar _ 0))⟩
  /-- `(Triang)`: `{x =_ε y, y =_δ z} ⇒ x =_{ε + δ} z` for `ε + δ ≤ 1`. -/
  | triang (ε δ : UnitIntervalRat) (hsum : ε.1 + δ.1 ≤ 1) : MetricAxiom
      ⟨{metricEdge ε (hornVar _ 0) (hornVar _ 1), metricEdge δ (hornVar _ 1) (hornVar _ 2)},
        card_lt_of_finite_set _ _,
        .rel (metricEdge ⟨ε.1 + δ.1, add_nonneg ε.2.1 δ.2.1, hsum⟩ (hornVar _ 0) (hornVar _ 2))⟩
  /-- `(Up)`: `x =_ε y ⇒ x =_δ y` for `ε ≤ δ`. -/
  | up (ε δ : UnitIntervalRat) (hle : ε.1 ≤ δ.1) : MetricAxiom
      ⟨{metricEdge ε (hornVar _ 0) (hornVar _ 1)}, card_lt_of_finite_set _ _,
        .rel (metricEdge δ (hornVar _ 0) (hornVar _ 1))⟩
  /-- `(Arch)`: `{x =_δ y | δ > ε} ⇒ x =_ε y` (at `ε = 1`, `∅ ⇒ x =_1 y`). -/
  | arch (ε : UnitIntervalRat) : MetricAxiom
      ⟨Set.range fun δ : {δ : UnitIntervalRat // ε.1 < δ.1} ↦
          metricEdge δ.1 (hornVar _ 0) (hornVar _ 1),
        card_metricArchPremises_lt ε (hornVar _ 0) (hornVar _ 1),
        .rel (metricEdge ε (hornVar _ 0) (hornVar _ 1))⟩
  /-- Explicit congruence of `α` under `metricEqEdges`. -/
  | congr (α : metricRelSignature.{u}.Symbol) :
      MetricAxiom (congrHornFormula (Cardinal.aleph.{u} 1) metricEqEdges.{u} α)

/-- The `ℵ₁`-ary Horn theory of `1`-bounded metric spaces over `metricRelSignature`. -/
def metricHornTheory : HornTheory metricRelSignature.{u} (Cardinal.aleph.{u} 1) :=
  ⟨{φ | MetricAxiom φ}⟩

/-- `metricHornTheory` expresses equality via `Eq(x, y) = {x =_0 y}`. -/
instance instExpressesEqualityMetricHornTheory : metricHornTheory.{u}.ExpressesEquality where
  eqEdges := metricEqEdges.{u}
  eqEdges_nonempty := ⟨metricEdge UnitIntervalRat.zero false true, rfl⟩
  card_eqEdges_lt := card_lt_of_finite_set metricEqEdges.{u} (Cardinal.aleph.{u} 1)
  refl_axiom := by
    rintro ψ rfl
    have h : (metricEdge.{u} UnitIntervalRat.zero false true).map
        (fun _ ↦ hornVar (Cardinal.aleph.{u} 1) 0) =
        metricEdge UnitIntervalRat.zero (hornVar _ 0) (hornVar _ 0) := by simp
    exact ⟨hornVar _ 0, card_lt_of_finite_set _ _, h ▸ MetricAxiom.refl⟩
  entails_eq x y := by
    let κ := evalHornVar (Cardinal.aleph.{u} 1) x fun n ↦ if n = 1 then y else x
    simpa [κ] using HornEntails.step (H := metricHornTheory.{u})
      (E := metricEqEdges.{u}.image (fun ψ ↦ ψ.map (substPair x y))) MetricAxiom.eq κ
      (by rintro _ rfl; exact HornEntails.base ⟨_, rfl, by simp [κ]⟩)
  congr_axiom α := ⟨congrVarLeft _ 2, congrVarRight _ 2,
    card_congrPremises_lt _ metricEqEdges.{u} α, injective_sumElim_congrVar _ 2, .congr α⟩

/-- Syntactic entailment `{x =_{1/(n+1)} y | n : ℕ} ⊢ x = y` under `metricHornTheory`. -/
theorem metricHornTheory_entails_eq_of_inv_nat {Z : Type v} (x y : Z) :
    HornEntails metricHornTheory.{u}
      (Set.range fun n : ℕ ↦ metricEdge.{u} (UnitIntervalRat.invSucc n) x y) (.eq x y) := by
  let E := Set.range fun n : ℕ ↦ metricEdge.{u} (UnitIntervalRat.invSucc n) x y
  let κ : (Cardinal.aleph.{u} 1).ord.ToType → Z :=
    evalHornVar (Cardinal.aleph.{u} 1) x fun n ↦ if n = 1 then y else x
  have hpos (δ : UnitIntervalRat) (hδ : 0 < δ.1) :
      HornEntails metricHornTheory.{u} E (.rel (metricEdge δ x y)) := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    simpa [κ] using HornEntails.step (H := metricHornTheory.{u}) (E := E)
      (MetricAxiom.up (UnitIntervalRat.invSucc n) δ hn.le) κ
      (by rintro _ rfl; simpa [κ] using HornEntails.base (E := E) ⟨n, rfl⟩)
  have hzero : HornEntails metricHornTheory.{u} E (.rel (metricEdge UnitIntervalRat.zero x y)) := by
    simpa [κ] using HornEntails.step (H := metricHornTheory.{u}) (E := E)
      (MetricAxiom.arch UnitIntervalRat.zero) κ
      (by rintro _ ⟨δ, rfl⟩; simpa [κ] using hpos δ.1 δ.2)
  simpa [κ] using HornEntails.step (H := metricHornTheory.{u}) (E := E) MetricAxiom.eq κ
    (by rintro _ rfl; simpa [κ] using hzero)

section MetricModelAPI
variable (M : HornModel metricHornTheory.{u})

lemma models_metric_arch (ε : UnitIntervalRat) (x y : M)
    (h : ∀ δ : UnitIntervalRat, ε.1 < δ.1 → metricEdge δ x y ∈ M.obj.edges) :
    metricEdge ε x y ∈ M.obj.edges := by
  let κ := evalHornVar (Cardinal.aleph.{u} 1) x fun | 0 => x | _ => y
  simpa [RelStr.models_iff, κ] using M.satisfiesConcl_of_mem (MetricAxiom.arch ε) κ
    (by rintro _ ⟨δ, rfl⟩; simpa [κ] using h δ.1 δ.2)

lemma models_metric_one (x y : M) : metricEdge UnitIntervalRat.one x y ∈ M.obj.edges :=
  models_metric_arch M UnitIntervalRat.one x y fun δ hδ ↦ absurd hδ (not_lt.2 δ.2.2)

/-- Set of real upper bounds `{(ε : ℝ) | x =_ε y ∈ M.edges}` for `x, y : M`. -/
def metricUpperSet (x y : M) : Set ℝ :=
  (fun ε : UnitIntervalRat ↦ (ε.1 : ℝ)) '' {ε : UnitIntervalRat | metricEdge ε x y ∈ M.obj.edges}

lemma metricUpperSet_nonempty (x y : M) : (metricUpperSet M x y).Nonempty :=
  ⟨1, UnitIntervalRat.one, models_metric_one M x y, by simp⟩
lemma metricUpperSet_bddBelow (x y : M) : BddBelow (metricUpperSet M x y) :=
  ⟨0, by rintro _ ⟨ε, _, rfl⟩; exact Rat.cast_nonneg.2 ε.2.1⟩

/-- Induced distance `d(x, y) = sInf {(ε : ℝ) | x =_ε y ∈ M.edges}` on `M`. -/
noncomputable def hornModelDist (x y : M) : ℝ := sInf (metricUpperSet M x y)
lemma hornModelDist_def (x y : M) : hornModelDist M x y = sInf (metricUpperSet M x y) := rfl
lemma hornModelDist_nonneg (x y : M) : 0 ≤ hornModelDist M x y :=
  le_csInf (metricUpperSet_nonempty M x y) (by rintro _ ⟨ε, _, rfl⟩; exact Rat.cast_nonneg.2 ε.2.1)
lemma hornModelDist_le_one (x y : M) : hornModelDist M x y ≤ 1 :=
  csInf_le (metricUpperSet_bddBelow M x y) ⟨UnitIntervalRat.one, models_metric_one M x y, by simp⟩

lemma models_metricEdge_iff_hornModelDist_le (ε : UnitIntervalRat) (x y : M) :
    metricEdge ε x y ∈ M.obj.edges ↔ hornModelDist M x y ≤ (ε.1 : ℝ) := by
  refine ⟨fun h ↦ csInf_le (metricUpperSet_bddBelow M x y) ⟨ε, h, rfl⟩, fun hle ↦ ?_⟩
  refine models_metric_arch M ε x y fun δ hδ ↦ ?_
  obtain ⟨_, ⟨η, hη, rfl⟩, hηδ⟩ := (csInf_lt_iff (metricUpperSet_bddBelow M x y)
    (metricUpperSet_nonempty M x y)).1 (hle.trans_lt (Rat.cast_lt.2 hδ))
  let κ := evalHornVar (Cardinal.aleph.{u} 1) x fun | 0 => x | _ => y
  simpa [RelStr.models_iff, κ] using M.satisfiesConcl_of_mem
    (MetricAxiom.up η δ (Rat.cast_lt.1 hηδ).le) κ (by rintro _ rfl; simpa [κ] using hη)

lemma hornModelDist_self (x : M) : hornModelDist M x x = 0 :=
  le_antisymm (by
    have hrefl : metricEdge UnitIntervalRat.zero x x ∈ M.obj.edges := by
      simpa [RelStr.models_iff] using M.satisfiesConcl_of_mem MetricAxiom.refl (fun _ ↦ x) (by simp)
    simpa using (models_metricEdge_iff_hornModelDist_le M UnitIntervalRat.zero x x).1 hrefl)
    (hornModelDist_nonneg M x x)

lemma hornModelDist_comm (x y : M) : hornModelDist M x y = hornModelDist M y x := by
  have hsymm {a b : M} {ε : UnitIntervalRat} (h : metricEdge ε a b ∈ M.obj.edges) :
      metricEdge ε b a ∈ M.obj.edges := by
    let κ := evalHornVar (Cardinal.aleph.{u} 1) a fun | 0 => a | _ => b
    simpa [RelStr.models_iff, κ] using
      M.satisfiesConcl_of_mem (MetricAxiom.symm ε) κ (by rintro _ rfl; simpa [κ] using h)
  have hset : metricUpperSet M x y = metricUpperSet M y x := by
    ext r; simp only [metricUpperSet, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ε, h, hr⟩ ↦ ⟨ε, hsymm h, hr⟩, fun ⟨ε, h, hr⟩ ↦ ⟨ε, hsymm h, hr⟩⟩
  simp [hornModelDist_def, hset]

lemma hornModelDist_triangle (x y z : M) :
    hornModelDist M x z ≤ hornModelDist M x y + hornModelDist M y z := by
  by_cases h1 : 1 ≤ hornModelDist M x y + hornModelDist M y z
  · exact (hornModelDist_le_one M x z).trans h1
  · push Not at h1; refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    let t := min (hornModelDist M x y + hornModelDist M y z + η) 1
    let gap := (t - (hornModelDist M x y + hornModelDist M y z)) / 2
    have hgap : 0 < gap := by
      have : hornModelDist M x y + hornModelDist M y z < t := lt_min (lt_add_of_pos_right _ hη) h1
      dsimp [gap]; linarith
    obtain ⟨ε₁, h₁_gt, h₁_lt⟩ := exists_unitIntervalRat_btwn (hornModelDist_nonneg M x y)
      (lt_of_le_of_lt (le_add_of_nonneg_right (hornModelDist_nonneg M y z)) h1) hgap
    obtain ⟨ε₂, h₂_gt, h₂_lt⟩ := exists_unitIntervalRat_btwn (hornModelDist_nonneg M y z)
      (lt_of_le_of_lt (le_add_of_nonneg_left (hornModelDist_nonneg M x y)) h1) hgap
    have hsum_lt_t : (ε₁.1 : ℝ) + (ε₂.1 : ℝ) < t := by
      calc (ε₁.1 : ℝ) + (ε₂.1 : ℝ)
        _ < (hornModelDist M x y + gap) + (hornModelDist M y z + gap) := add_lt_add h₁_lt h₂_lt
        _ = t := by dsimp [gap]; ring
    have hsum_le_one : ε₁.1 + ε₂.1 ≤ 1 := by
      have hle : (ε₁.1 : ℝ) + (ε₂.1 : ℝ) ≤ (1 : ℝ) := hsum_lt_t.le.trans (min_le_right _ _)
      exact_mod_cast hle
    have hm₁ := (models_metricEdge_iff_hornModelDist_le M ε₁ x y).2 h₁_gt.le
    have hm₂ := (models_metricEdge_iff_hornModelDist_le M ε₂ y z).2 h₂_gt.le
    let κ := evalHornVar (Cardinal.aleph.{u} 1) x fun | 0 => x | 1 => y | _ => z
    have hm₃ : metricEdge ⟨ε₁.1 + ε₂.1, add_nonneg ε₁.2.1 ε₂.2.1, hsum_le_one⟩ x z ∈ M.obj.edges :=
      by simpa [RelStr.models_iff, κ] using M.satisfiesConcl_of_mem
          (MetricAxiom.triang ε₁ ε₂ hsum_le_one) κ (by rintro _ (rfl | rfl) <;> simpa [κ])
    have hxz_le : hornModelDist M x z ≤ (ε₁.1 : ℝ) + (ε₂.1 : ℝ) := by
      simpa [Rat.cast_add] using (models_metricEdge_iff_hornModelDist_le M
        ⟨ε₁.1 + ε₂.1, add_nonneg ε₁.2.1 ε₂.2.1, hsum_le_one⟩ x z).1 hm₃
    exact hxz_le.trans_lt (hsum_lt_t.trans_le (min_le_left _ _))

lemma hornModelDist_eq_zero {x y : M} (h : hornModelDist M x y = 0) : x = y := by
  have hm := (models_metricEdge_iff_hornModelDist_le M UnitIntervalRat.zero x y).2
    (by simpa using h.le)
  let κ := evalHornVar (Cardinal.aleph.{u} 1) x fun | 0 => x | _ => y
  simpa [κ] using M.satisfiesConcl_of_mem MetricAxiom.eq κ (by rintro _ rfl; simpa [κ] using hm)

/-- Genuine `1`-bounded `MetricSpace` object induced by `M : HornModel metricHornTheory`. -/
noncomputable def hornModelToOneBoundedMet : OneBoundedMet.{u} where
  carrier := M.obj.carrier
  instMetricSpace :=
    { dist := hornModelDist M, dist_self := hornModelDist_self M,
      dist_comm := hornModelDist_comm M, dist_triangle := hornModelDist_triangle M,
      edist := fun x y ↦ ENNReal.ofReal (hornModelDist M x y), edist_dist := fun _ _ ↦ rfl,
      eq_of_dist_eq_zero := hornModelDist_eq_zero M }
  dist_le_one := hornModelDist_le_one M

/-- Satisfaction of `x =_ε y` in `M` is equivalent to `dist x y ≤ (ε.1 : ℝ)`. -/
@[grind =] theorem models_metricEdge_iff_dist_le (ε : UnitIntervalRat)
    (x y : hornModelToOneBoundedMet M) :
    M.obj.Models (metricEdge ε x y) ↔ dist x y ≤ (ε.1 : ℝ) :=
  models_metricEdge_iff_hornModelDist_le M ε x y

/-- Simp-normal edge-membership form of `models_metricEdge_iff_dist_le`. -/
@[simp, grind =] theorem mem_edges_metricEdge_iff_dist_le (ε : UnitIntervalRat)
    (x y : hornModelToOneBoundedMet M) :
    metricEdge ε x y ∈ M.obj.edges ↔ dist x y ≤ (ε.1 : ℝ) :=
  (RelStr.models_iff M.obj _).symm.trans (models_metricEdge_iff_dist_le M ε x y)

end MetricModelAPI

lemma isModel_oneBoundedMet (X : OneBoundedMet.{u}) :
    metricHornTheory.{u}.IsModel ⟨X, binRelEdges fun ε x y ↦ dist x y ≤ (ε.down.1 : ℝ)⟩ := by
  rw [HornTheory.isModel_def]
  rintro _ (_ | _ | ⟨ε⟩ | ⟨ε, δ, hsum⟩ | ⟨ε, δ, hle⟩ | ⟨ε⟩ | ⟨α⟩)
  · rw [RelStr.satisfiesFormula_def]; intro κ _
    exact (RelStr.models_iff ⟨X, binRelEdges _⟩ _).2 (by simp)
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    exact dist_le_zero.1 (by simpa [RelStr.models_iff] using hp _ (Set.mem_singleton _))
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    have hd : dist (κ (hornVar _ 0)) (κ (hornVar _ 1)) ≤ (ε.1 : ℝ) := by
      simpa [RelStr.models_iff] using hp _ (Set.mem_singleton _)
    exact (RelStr.models_iff ⟨X, binRelEdges _⟩ _).2 (by simpa [dist_comm] using hd)
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    have hd₁ : dist (κ (hornVar _ 0)) (κ (hornVar _ 1)) ≤ (ε.1 : ℝ) := by
      simpa [RelStr.models_iff] using hp _ (Or.inl rfl)
    have hd₂ : dist (κ (hornVar _ 1)) (κ (hornVar _ 2)) ≤ (δ.1 : ℝ) := by
      simpa [RelStr.models_iff] using hp _ (Or.inr rfl)
    exact (RelStr.models_iff ⟨X, binRelEdges _⟩ _).2
      (by simpa [Rat.cast_add] using (dist_triangle _ _ _).trans (add_le_add hd₁ hd₂))
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    have hd : dist (κ (hornVar _ 0)) (κ (hornVar _ 1)) ≤ (ε.1 : ℝ) := by
      simpa [RelStr.models_iff] using hp _ (Set.mem_singleton _)
    exact (RelStr.models_iff ⟨X, binRelEdges _⟩ _).2 (by simpa using hd.trans (Rat.cast_le.2 hle))
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    refine (RelStr.models_iff ⟨X, binRelEdges _⟩ _).2 ?_
    rw [binRelEdge_map, mem_binRelEdges]
    by_cases hε1 : ε.1 = 1
    · simpa [hε1] using X.dist_le_one (κ (hornVar _ 0)) (κ (hornVar _ 1))
    · have hε_lt : (ε.1 : ℝ) < 1 := by exact_mod_cast lt_of_le_of_ne ε.2.2 hε1
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      obtain ⟨δ, hδ_gt, hδ_lt⟩ := exists_unitIntervalRat_btwn (Rat.cast_nonneg.2 ε.2.1) hε_lt hη
      have hd : dist (κ (hornVar _ 0)) (κ (hornVar _ 1)) ≤ (δ.1 : ℝ) := by
        simpa [RelStr.models_iff] using hp _ ⟨⟨δ, Rat.cast_lt.1 hδ_gt⟩, rfl⟩
      exact hd.trans_lt hδ_lt
  · refine satisfiesFormula_congrHornFormula (X := ⟨X, binRelEdges _⟩) (fun a b h ↦ ?_) α
    exact dist_le_zero.1 (by simpa using h (metricEdge UnitIntervalRat.zero false true) rfl)

lemma dist_hornModelToOneBoundedMet (X : OneBoundedMet.{u}) (x y : X) :
    hornModelDist ⟨⟨X, binRelEdges fun ε x y ↦ dist x y ≤ (ε.down.1 : ℝ)⟩,
      isModel_oneBoundedMet X⟩ x y = dist x y := by
  let M : HornModel metricHornTheory.{u} := ⟨⟨X, binRelEdges _⟩, isModel_oneBoundedMet X⟩
  refine le_antisymm ?_ (le_csInf (metricUpperSet_nonempty M x y) (by
    rintro _ ⟨ε, hε, rfl⟩; exact (mem_binRelEdges _ (ULift.up ε) x y).1 hε))
  by_cases hd1 : dist x y = 1
  · simpa [hd1] using hornModelDist_le_one M x y
  · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨ε, hε_gt, hε_lt⟩ :=
      exists_unitIntervalRat_btwn dist_nonneg (lt_of_le_of_ne (X.dist_le_one x y) hd1) hη
    exact (csInf_le (metricUpperSet_bddBelow M x y)
      ⟨ε, (mem_binRelEdges _ (ULift.up ε) x y).2 hε_gt.le, rfl⟩).trans_lt hε_lt

/-- Concrete categorical equivalence between `HornModel metricHornTheory` and `OneBoundedMet`. -/
noncomputable def hornModelMetricEquivOneBoundedMet :
    HornModel metricHornTheory.{u} ≌ OneBoundedMet.{u} where
  functor :=
    { obj M := hornModelToOneBoundedMet M
      map {M N} f := ⟨f.hom, fun (x : M) (y : M) ↦ le_csInf (metricUpperSet_nonempty M x y) (by
        rintro _ ⟨ε, hε, rfl⟩
        have hfε := f.hom.map_edges hε; rw [binRelEdge_map] at hfε
        exact (models_metricEdge_iff_hornModelDist_le N ε (f.hom x) (f.hom y)).1 hfε)⟩
      map_id _ := by ext x; rfl
      map_comp _ _ := by ext x; rfl }
  inverse :=
    { obj X := ⟨⟨X, binRelEdges fun ε x y ↦ dist x y ≤ (ε.down.1 : ℝ)⟩, isModel_oneBoundedMet X⟩
      map g := ObjectProperty.homMk (binRelHomMk g fun _ x y h ↦ (g.dist_le x y).trans h)
      map_id _ := by ext1; ext x; rfl
      map_comp _ _ := by ext1; ext x; rfl }
  unitIso := NatIso.ofComponents
    (fun M ↦ (HornTheory.IsModel metricHornTheory.{u}).isoMk
      (RelStr.isoMk (Equiv.refl M.obj.carrier) fun e ↦ by
        obtain ⟨⟨ε⟩, x, y, rfl⟩ := exists_binRelEdge e
        change (metricEdge ε x y).map id ∈
          binRelEdges (X := hornModelToOneBoundedMet M) (fun δ a b ↦ dist a b ≤ (δ.down.1 : ℝ)) ↔
          metricEdge ε x y ∈ M.obj.edges
        rw [RelEdge.map_id]
        exact (mem_binRelEdges (X := hornModelToOneBoundedMet M) _ (ULift.up ε) x y).trans
          (models_metricEdge_iff_hornModelDist_le M ε x y).symm))
    (fun _ ↦ by ext1; ext x; rfl)
  counitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ⟨id, fun x y ↦ (dist_hornModelToOneBoundedMet X x y).ge⟩
        inv := ⟨id, fun x y ↦ (dist_hornModelToOneBoundedMet X x y).le⟩
        hom_inv_id := by ext x; rfl
        inv_hom_id := by ext x; rfl })
    (fun _ ↦ by ext x; rfl)
  functor_unitIso_comp _ := by ext x; rfl

@[simp, grind =] theorem hornModelMetricEquivOneBoundedMet_functor_carrier
    (M : HornModel metricHornTheory.{u}) :
    (hornModelMetricEquivOneBoundedMet.functor.obj M).carrier = M.obj.carrier := rfl
@[simp, grind =] theorem hornModelMetricEquivOneBoundedMet_inverse_carrier
    (X : OneBoundedMet.{u}) :
    (hornModelMetricEquivOneBoundedMet.inverse.obj X).obj.carrier = X.carrier := rfl

/-! ### 5. Complete-Lattice-Valued Relations via Meet-Dense Subfamilies -/

/-- An `L`-valued relation, consisting of a carrier `X : Type u` and a map `rel : X → X → L`. -/
structure LValuedRel (L : Type u) : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- `L`-valued binary relation on `carrier`. -/
  rel : carrier → carrier → L

/-- Coercion from `LValuedRel L` to its underlying carrier type. -/
instance LValuedRel.instCoeSort (L : Type u) : CoeSort (LValuedRel L) (Type u) :=
  ⟨LValuedRel.carrier⟩

/-- Morphism `(X, P) → (Y, Q)` of `L`-valued relations satisfying `Q (f x) (f y) ≤ P x y`. -/
@[ext] structure LValuedRelHom {L : Type u} [Preorder L] (P Q : LValuedRel L) : Type u where
  /-- Underlying function between carriers. -/
  toFun : P → Q
  /-- Contravariant relation inequality `Q.rel (toFun x) (toFun y) ≤ P.rel x y`. -/
  rel_map_le : ∀ x y : P, Q.rel (toFun x) (toFun y) ≤ P.rel x y

/-- `FunLike` instance coercing `LValuedRelHom P Q` to `P → Q`. -/
instance LValuedRelHom.instFunLike {L : Type u} [Preorder L] {P Q : LValuedRel L} :
    FunLike (LValuedRelHom P Q) P Q where
  coe := LValuedRelHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Category structure on `LValuedRel L`. -/
instance instCategoryLValuedRel (L : Type u) [Preorder L] : Category.{u} (LValuedRel L) where
  Hom P Q := LValuedRelHom P Q
  id _ := ⟨id, fun _ _ ↦ le_rfl⟩
  comp f g := ⟨g ∘ f, fun x y ↦ (g.rel_map_le (f x) (f y)).trans (f.rel_map_le x y)⟩

/-- `FunLike` instance on categorical morphisms `P ⟶ Q` in `LValuedRel L`. -/
instance LValuedRel.instFunLikeHom {L : Type u} [Preorder L] {P Q : LValuedRel L} :
    FunLike (P ⟶ Q) P Q := LValuedRelHom.instFunLike

@[ext] lemma LValuedRel.hom_ext {L : Type u} [Preorder L] {P Q : LValuedRel L} {f g : P ⟶ Q}
    (h : ∀ x : P, f x = g x) : f = g := DFunLike.ext f g h

/-- A subset `L₀ ⊆ L` of a complete lattice `L` is a meet-dense subfamily if every `l : L` is the
infimum of `{p ∈ L₀ | l ≤ p}` and whenever `q ∈ L₀` and `P ⊆ L₀` satisfy `sInf P ∉ L₀` and
`sInf P ≤ q`, there exists `p ∈ P` with `p ≤ q`. -/
def IsMeetDenseSubfamily {L : Type u} [CompleteLattice L] (L₀ : Set L) : Prop :=
  (∀ l : L, sInf {p ∈ L₀ | l ≤ p} = l) ∧
    ∀ q ∈ L₀, ∀ P ⊆ L₀, sInf P ∉ L₀ → sInf P ≤ q → ∃ p ∈ P, p ≤ q

lemma isMeetDenseSubfamily_def {L : Type u} [CompleteLattice L] (L₀ : Set L) :
    IsMeetDenseSubfamily L₀ ↔ (∀ l : L, sInf {p ∈ L₀ | l ≤ p} = l) ∧
      ∀ q ∈ L₀, ∀ P ⊆ L₀, sInf P ∉ L₀ → sInf P ≤ q → ∃ p ∈ P, p ≤ q := Iff.rfl

/-- The full lattice `Set.univ : Set L` is always a meet-dense subfamily of `L`. -/
theorem isMeetDenseSubfamily_univ (L : Type u) [CompleteLattice L] :
    IsMeetDenseSubfamily (Set.univ : Set L) :=
  ⟨fun l ↦ le_antisymm (sInf_le ⟨Set.mem_univ l, le_rfl⟩) (le_sInf fun _ hp ↦ hp.2),
   fun _ _ _ _ hnotMem _ ↦ absurd (Set.mem_univ _) hnotMem⟩

/-- Relational signature of binary symbols `α_p` indexed by `p : L₀`. -/
abbrev latticeRelSignature {L : Type u} (L₀ : Set L) : RelSignature.{u} := binRelSignature L₀

/-- Binary edge `α_p(x, y)` over `latticeRelSignature L₀`. -/
abbrev latticeEdge {L : Type u} {L₀ : Set L} {S : Type v} (p : L₀) (x y : S) :
    RelEdge (latticeRelSignature L₀) S := binRelEdge p x y

lemma card_latticeArch_lt {L : Type u} {lam : Cardinal.{u}} {L₀ : Set L}
    (hcard : Cardinal.mk L₀ < lam) {P : Set L} (hP : P ⊆ L₀) (v₀ v₁ : lam.ord.ToType) :
    Cardinal.mk (Set.range fun p : P ↦ latticeEdge ⟨p.1, hP p.2⟩ v₀ v₁) < lam :=
  Cardinal.mk_range_le.trans_lt
    ((Cardinal.mk_le_of_injective (Set.inclusion_injective hP)).trans_lt hcard)

section LatticeHornTheory
variable {L : Type u} [CompleteLattice L] {lam : Cardinal.{u}} [Fact lam.IsRegular]

/-- Axiom scheme of `latticeHornTheory`: `(Arch)` and `(Up)` over `L₀ ⊆ L`. -/
inductive LatticeAxiom (L₀ : Set L) (hcard : Cardinal.mk L₀ < lam) :
    HornFormula (latticeRelSignature L₀) lam → Prop
  /-- `(Arch)`: `{α_p(x, y) | p ∈ P} ⇒ α_{sInf P}(x, y)` whenever `P ⊆ L₀` and `sInf P ∈ L₀`. -/
  | arch (P : Set L) (hP : P ⊆ L₀) (hq : sInf P ∈ L₀) : LatticeAxiom L₀ hcard
      ⟨Set.range fun p : P ↦ latticeEdge ⟨p.1, hP p.2⟩ (hornVar lam 0) (hornVar lam 1),
        card_latticeArch_lt hcard hP (hornVar lam 0) (hornVar lam 1),
        .rel (latticeEdge ⟨sInf P, hq⟩ (hornVar lam 0) (hornVar lam 1))⟩
  /-- `(Up)`: `α_p(x, y) ⇒ α_q(x, y)` whenever `p ≤ q` in `L₀`. -/
  | up (p q : L₀) (hpq : p.1 ≤ q.1) : LatticeAxiom L₀ hcard
      ⟨{latticeEdge p (hornVar lam 0) (hornVar lam 1)}, card_lt_of_finite_set _ lam,
        .rel (latticeEdge q (hornVar lam 0) (hornVar lam 1))⟩

/-- The `lam`-ary Horn theory `H_L` over `L₀ ⊆ L` (`Cardinal.mk L₀ < lam`). -/
def latticeHornTheory (L₀ : Set L) (hcard : Cardinal.mk L₀ < lam) :
    HornTheory (latticeRelSignature L₀) lam := ⟨{φ | LatticeAxiom L₀ hcard φ}⟩

/-- `L`-valued relation map induced by `M : HornModel (latticeHornTheory L₀ hcard)`. -/
def hornModelLValuedRelFn {L₀ : Set L} {hcard : Cardinal.mk L₀ < lam}
    (M : HornModel (latticeHornTheory L₀ hcard)) (x y : M) : L :=
  sInf (Subtype.val '' {p : L₀ | latticeEdge p x y ∈ M.obj.edges})

lemma isModel_lValuedRel (L₀ : Set L) (hcard : Cardinal.mk L₀ < lam) (R : LValuedRel L) :
    (latticeHornTheory L₀ hcard).IsModel
      ⟨R.carrier, binRelEdges fun (p : L₀) x y ↦ R.rel x y ≤ p.1⟩ := by
  rw [HornTheory.isModel_def]; rintro _ (⟨P, hP, hq⟩ | ⟨p, q, hpq⟩)
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    refine (RelStr.models_iff ⟨R.carrier, binRelEdges _⟩ _).2 ?_
    rw [binRelEdge_map, mem_binRelEdges]
    exact le_sInf fun r hr ↦ by simpa [RelStr.models_iff] using hp _ ⟨⟨r, hr⟩, rfl⟩
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    have hle : R.rel (κ (hornVar lam 0)) (κ (hornVar lam 1)) ≤ p.1 := by
      simpa [RelStr.models_iff] using hp _ (Set.mem_singleton _)
    exact (RelStr.models_iff ⟨R.carrier, binRelEdges _⟩ _).2 (by simpa using hle.trans hpq)

lemma models_latticeEdge_iff {L₀ : Set L} (hdense : IsMeetDenseSubfamily L₀)
    {hcard : Cardinal.mk L₀ < lam} (M : HornModel (latticeHornTheory L₀ hcard))
    (q : L₀) (x y : M) : hornModelLValuedRelFn M x y ≤ q.1 ↔ latticeEdge q x y ∈ M.obj.edges := by
  let P : Set L := Subtype.val '' {p : L₀ | latticeEdge p x y ∈ M.obj.edges}
  have hP : P ⊆ L₀ := by rintro _ ⟨p, _, rfl⟩; exact p.2
  have hup {p : L₀} (hpq : p.1 ≤ q.1) (hp : latticeEdge p x y ∈ M.obj.edges) :
      latticeEdge q x y ∈ M.obj.edges := by
    let κ := evalHornVar lam x fun | 0 => x | _ => y
    simpa [RelStr.models_iff, κ] using
      M.satisfiesConcl_of_mem (LatticeAxiom.up p q hpq) κ (by rintro _ rfl; simpa [κ] using hp)
  refine ⟨fun hle ↦ ?_, fun hq ↦ sInf_le ⟨q, hq, rfl⟩⟩
  by_cases hmem : sInf P ∈ L₀
  · let κ := evalHornVar lam x fun | 0 => x | _ => y
    have harch : latticeEdge ⟨sInf P, hmem⟩ x y ∈ M.obj.edges := by
      simpa [RelStr.models_iff, κ] using M.satisfiesConcl_of_mem (LatticeAxiom.arch P hP hmem) κ
        (by rintro _ ⟨⟨_, p, hp, rfl⟩, rfl⟩; simpa [κ] using hp)
    exact hup hle harch
  · obtain ⟨_, ⟨p, hp, rfl⟩, hpq⟩ := hdense.2 q.1 q.2 P hP hmem hle
    exact hup hpq hp

/-- Concrete categorical equivalence between `HornModel (latticeHornTheory L₀ hcard)` and
`LValuedRel L` for any meet-dense subfamily `L₀ ⊆ L` with `Cardinal.mk L₀ < lam`. -/
def hornModelLatticeEquivLValuedRel (L₀ : Set L) (hdense : IsMeetDenseSubfamily L₀)
    (hcard : Cardinal.mk L₀ < lam) :
    HornModel (latticeHornTheory L₀ hcard) ≌ LValuedRel L where
  functor :=
    { obj M := ⟨M.obj.carrier, hornModelLValuedRelFn M⟩
      map {M N} f := ⟨f.hom, fun x y ↦ sInf_le_sInf (by
        rintro _ ⟨p, hp, rfl⟩
        have hf := f.hom.map_edges hp; rw [binRelEdge_map] at hf; exact ⟨p, hf, rfl⟩)⟩
      map_id _ := by ext x; rfl
      map_comp _ _ := by ext x; rfl }
  inverse :=
    { obj R := ⟨⟨R.carrier, binRelEdges fun (p : L₀) x y ↦ R.rel x y ≤ p.1⟩,
        isModel_lValuedRel L₀ hcard R⟩
      map g := ObjectProperty.homMk (binRelHomMk g fun _ x y h ↦ (g.rel_map_le x y).trans h)
      map_id _ := by ext1; ext x; rfl
      map_comp _ _ := by ext1; ext x; rfl }
  unitIso := NatIso.ofComponents
    (fun M ↦ (HornTheory.IsModel (latticeHornTheory L₀ hcard)).isoMk
      (RelStr.isoMk (Equiv.refl M.obj.carrier) fun e ↦ by
        obtain ⟨p, x, y, rfl⟩ := exists_binRelEdge e
        change (latticeEdge p x y).map id ∈
          binRelEdges (X := M.obj.carrier) (fun (q : L₀) a b ↦ hornModelLValuedRelFn M a b ≤ q.1) ↔
          latticeEdge p x y ∈ M.obj.edges
        rw [RelEdge.map_id, mem_binRelEdges]
        exact models_latticeEdge_iff hdense M p x y))
    (fun _ ↦ by ext1; ext x; rfl)
  counitIso := NatIso.ofComponents
    (fun R ↦
      have hrel (x y : R) :
          hornModelLValuedRelFn ⟨⟨R.carrier, binRelEdges fun (p : L₀) x y ↦ R.rel x y ≤ p.1⟩,
            isModel_lValuedRel L₀ hcard R⟩ x y = R.rel x y := by
        have hset : Subtype.val '' {p : L₀ |
            latticeEdge p x y ∈ binRelEdges fun (p : L₀) x y ↦ R.rel x y ≤ p.1} =
            {p ∈ L₀ | R.rel x y ≤ p} := by
          ext p; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_binRelEdges]
          exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ ⟨q.2, hq⟩, fun ⟨hp, hle⟩ ↦ ⟨⟨p, hp⟩, hle, rfl⟩⟩
        unfold hornModelLValuedRelFn; dsimp; rw [hset]; exact hdense.1 (R.rel x y)
      { hom := ⟨id, fun x y ↦ (hrel x y).ge⟩, inv := ⟨id, fun x y ↦ (hrel x y).le⟩,
        hom_inv_id := by ext x; rfl, inv_hom_id := by ext x; rfl })
    (fun _ ↦ by ext x; rfl)
  functor_unitIso_comp _ := by ext x; rfl

@[simp, grind =] theorem hornModelLatticeEquivLValuedRel_functor_carrier
    (L₀ : Set L) (hdense : IsMeetDenseSubfamily L₀) (hcard : Cardinal.mk L₀ < lam)
    (M : HornModel (latticeHornTheory L₀ hcard)) :
    ((hornModelLatticeEquivLValuedRel L₀ hdense hcard).functor.obj M).carrier = M.obj.carrier := rfl
@[simp, grind =] theorem hornModelLatticeEquivLValuedRel_inverse_carrier
    (L₀ : Set L) (hdense : IsMeetDenseSubfamily L₀) (hcard : Cardinal.mk L₀ < lam)
    (R : LValuedRel L) :
    ((hornModelLatticeEquivLValuedRel L₀ hdense hcard).inverse.obj R).obj.carrier = R.carrier := rfl

end LatticeHornTheory

/-! ### 6. Partial `P`-Algebras -/

/-- A signature of finitary partial operations, assigning a finite arity in `ℕ` to each symbol. -/
structure PartialOpSignature.{u'} where
  /-- Type of partial operation symbols. -/
  Op : Type u'
  /-- Finite arity of each operation symbol (allowing `0` for partial constants). -/
  arity : Op → ℕ

/-- A partial `P`-algebra, equipping `carrier : Type u` with partial operations modeled as maps
`(Fin (P.arity f) → carrier) → Option carrier`. -/
structure PartialAlgebra (P : PartialOpSignature.{u}) : Type (u + 1) where
  /-- Underlying carrier type of the partial algebra. -/
  carrier : Type u
  /-- Interpretation of each operation symbol `f` as an `Option`-valued partial map. -/
  op : ∀ f : P.Op, (Fin (P.arity f) → carrier) → Option carrier

/-- Coercion from `PartialAlgebra P` to its underlying carrier type. -/
instance PartialAlgebra.instCoeSort (P : PartialOpSignature.{u}) :
    CoeSort (PartialAlgebra P) (Type u) := ⟨PartialAlgebra.carrier⟩

/-- Homomorphisms of partial `P`-algebras preserving definedness and values of all operations. -/
@[ext]
structure PartialAlgebraHom {P : PartialOpSignature.{u}} (A B : PartialAlgebra P) : Type u where
  /-- Underlying function between carriers. -/
  toFun : A → B
  /-- Preservation of defined partial operation evaluations. -/
  map_op : ∀ (f : P.Op) (args : Fin (P.arity f) → A) (a : A),
    A.op f args = some a → B.op f (toFun ∘ args) = some (toFun a)

/-- `FunLike` instance coercing `PartialAlgebraHom A B` to `A → B`. -/
instance PartialAlgebraHom.instFunLike {P : PartialOpSignature.{u}} {A B : PartialAlgebra P} :
    FunLike (PartialAlgebraHom A B) A B where
  coe := PartialAlgebraHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Category structure on `PartialAlgebra P`. -/
instance instCategoryPartialAlgebra (P : PartialOpSignature.{u}) :
    Category.{u} (PartialAlgebra P) where
  Hom A B := PartialAlgebraHom A B
  id _ := ⟨id, fun _ _ _ h ↦ h⟩
  comp f g :=
    ⟨g ∘ f, fun opSym args a h ↦ g.map_op opSym (f ∘ args) (f a) (f.map_op opSym args a h)⟩

/-- `FunLike` instance on categorical morphisms `A ⟶ B` in `PartialAlgebra P`. -/
instance PartialAlgebra.instFunLikeHom {P : PartialOpSignature.{u}} {A B : PartialAlgebra P} :
    FunLike (A ⟶ B) A B := PartialAlgebraHom.instFunLike

@[ext] lemma PartialAlgebra.hom_ext {P : PartialOpSignature.{u}} {A B : PartialAlgebra P}
    {f g : A ⟶ B} (h : ∀ x : A, f x = g x) : f = g := DFunLike.ext f g h

/-- Relational signature associated to `P : PartialOpSignature`, replacing each `k`-ary operation
symbol `f` by a `(k + 1)`-ary relation symbol `α_f`. -/
@[reducible] def partialAlgRelSignature (P : PartialOpSignature.{u}) : RelSignature.{u} :=
  ⟨P.Op, fun f ↦ P.arity f + 1, fun f ↦ Nat.succ_pos (P.arity f)⟩

/-- Graph edge `α_f(x_1, …, x_k, y)` over `partialAlgRelSignature P` assembled via `Fin.snoc`. -/
def partialAlgEdge {P : PartialOpSignature.{u}} {S : Type v} (f : P.Op)
    (args : Fin (P.arity f) → S) (res : S) : RelEdge (partialAlgRelSignature P) S :=
  ⟨f, Fin.snoc args res⟩

lemma partialAlgEdge_def {P : PartialOpSignature.{u}} {S : Type v} (f : P.Op)
    (args : Fin (P.arity f) → S) (res : S) : partialAlgEdge f args res = ⟨f, Fin.snoc args res⟩ :=
  rfl
@[simp, grind =] lemma partialAlgEdge_map {P : PartialOpSignature.{u}} {S T : Type*}
    (g : S → T) (f : P.Op) (args : Fin (P.arity f) → S) (res : S) :
    (partialAlgEdge f args res).map g = partialAlgEdge f (g ∘ args) (g res) := by
  rw [partialAlgEdge_def, partialAlgEdge_def, RelEdge.map_def]
  refine congrArg (RelEdge.mk (sig := partialAlgRelSignature P) f) (funext fun i ↦ ?_)
  refine Fin.lastCases ?_ ?_ i <;> simp
@[simp, grind =] lemma partialAlgEdge_inj {P : PartialOpSignature.{u}} {S : Type v} {f : P.Op}
    {xs ys : Fin (P.arity f) → S} {a b : S} :
    partialAlgEdge f xs a = partialAlgEdge f ys b ↔ xs = ys ∧ a = b := by
  refine ⟨fun h ↦ ?_, fun ⟨hxy, hab⟩ ↦ hxy ▸ hab ▸ rfl⟩
  have hfn := (RelEdge.mk_eq_mk_iff (sig := partialAlgRelSignature P) (α := f)).1 h
  exact ⟨by simpa using congrArg Fin.init hfn, by simpa using congrFun hfn (Fin.last (P.arity f))⟩
lemma exists_partialAlgEdge {P : PartialOpSignature.{u}} {S : Type v}
    (e : RelEdge (partialAlgRelSignature P) S) :
    ∃ (f : P.Op) (args : Fin (P.arity f) → S) (a : S), partialAlgEdge f args a = e := by
  rcases e with ⟨f, t⟩
  exact ⟨f, Fin.init t, t (Fin.last (P.arity f)),
    congrArg (RelEdge.mk (sig := partialAlgRelSignature P) f) (Fin.snoc_init_self t)⟩

/-- Single-valuedness Horn axiom scheme `{α_f(x, y), α_f(x, z)} ⇒ y = z` for `P`. -/
inductive PartialAlgAxiom (P : PartialOpSignature.{u}) :
    HornFormula (partialAlgRelSignature P) Cardinal.aleph0.{u} → Prop
  /-- Functionality axiom for operation symbol `f : P.Op`. -/
  | func (f : P.Op) : PartialAlgAxiom P
      ⟨{partialAlgEdge f (fun i ↦ hornVar _ i.1) (hornVar _ (P.arity f)),
        partialAlgEdge f (fun i ↦ hornVar _ i.1) (hornVar _ (P.arity f + 1))},
        card_lt_of_finite_set _ _, .eq (hornVar _ (P.arity f)) (hornVar _ (P.arity f + 1))⟩

/-- The `ℵ₀`-ary Horn theory of partial `P`-algebras. -/
def partialAlgHornTheory (P : PartialOpSignature.{u}) :
    HornTheory (partialAlgRelSignature P) Cardinal.aleph0.{u} := ⟨{φ | PartialAlgAxiom P φ}⟩

section PartialAlgEquiv
variable (P : PartialOpSignature.{u})

lemma models_partialAlg_unique (M : HornModel (partialAlgHornTheory P))
    (f : P.Op) (args : Fin (P.arity f) → M) {a b : M}
    (ha : partialAlgEdge f args a ∈ M.obj.edges)
    (hb : partialAlgEdge f args b ∈ M.obj.edges) : a = b := by
  let κ := evalHornVar Cardinal.aleph0.{u} a fun n ↦
    if h : n < P.arity f then args ⟨n, h⟩ else if n = P.arity f then a else b
  have hx : κ ∘ (fun i : Fin (P.arity f) ↦ hornVar Cardinal.aleph0.{u} i.1) = args :=
    funext fun i ↦ by simp [κ, i.2]
  have hy : κ (hornVar Cardinal.aleph0.{u} (P.arity f)) = a := by simp [κ]
  have hz : κ (hornVar Cardinal.aleph0.{u} (P.arity f + 1)) = b := by
    have hlt : ¬ P.arity f + 1 < P.arity f := by omega
    simp [κ, hlt]
  simpa [hy, hz] using M.satisfiesConcl_of_mem (PartialAlgAxiom.func f) κ (by
    rintro _ (rfl | rfl)
    · simpa [partialAlgEdge_map, hx, hy] using ha
    · simpa [partialAlgEdge_map, hx, hz] using hb)

/-- Partial operation map induced on `M : HornModel (partialAlgHornTheory P)`. -/
noncomputable def hornModelPartialAlgOp (M : HornModel (partialAlgHornTheory P))
    (f : P.Op) (args : Fin (P.arity f) → M) : Option M := by
  classical
  exact if h : ∃ a : M, partialAlgEdge f args a ∈ M.obj.edges then some h.choose else none

lemma hornModelPartialAlgOp_eq_some_iff (M : HornModel (partialAlgHornTheory P))
    (f : P.Op) (args : Fin (P.arity f) → M) (a : M) :
    hornModelPartialAlgOp P M f args = some a ↔ partialAlgEdge f args a ∈ M.obj.edges := by
  classical
  dsimp [hornModelPartialAlgOp]; split_ifs with h
  · exact ⟨fun hs ↦ Option.some.inj hs ▸ h.choose_spec,
      fun ha ↦ congrArg some (models_partialAlg_unique P M f args h.choose_spec ha)⟩
  · exact ⟨fun hs ↦ (by cases hs), fun ha ↦ absurd ⟨a, ha⟩ h⟩

/-- Edge set over `partialAlgRelSignature P` induced by `A : PartialAlgebra P`. -/
def partialAlgebraEdges (A : PartialAlgebra P) :
    Set (RelEdge (partialAlgRelSignature P) A.carrier) :=
  {e | ∃ (f : P.Op) (args : Fin (P.arity f) → A) (a : A),
    A.op f args = some a ∧ partialAlgEdge f args a = e}

@[simp] lemma mem_partialAlgebraEdges_partialAlgEdge (A : PartialAlgebra P)
    (f : P.Op) (args : Fin (P.arity f) → A) (a : A) :
    partialAlgEdge f args a ∈ partialAlgebraEdges P A ↔ A.op f args = some a := by
  refine ⟨?_, fun h ↦ ⟨f, args, a, h, rfl⟩⟩
  rintro ⟨g, xs, b, hop, heq⟩
  have hfg : g = f := congrArg RelEdge.rel heq; subst hfg
  rcases partialAlgEdge_inj.1 heq with ⟨rfl, rfl⟩; exact hop

lemma isModel_partialAlgebra (A : PartialAlgebra P) :
    (partialAlgHornTheory P).IsModel ⟨A.carrier, partialAlgebraEdges P A⟩ := by
  rw [HornTheory.isModel_def]; rintro _ ⟨f⟩; rw [RelStr.satisfiesFormula_def]; intro κ hp
  have h₁ : A.op f (κ ∘ fun i ↦ hornVar _ i.1) = some (κ (hornVar _ (P.arity f))) := by
    simpa [RelStr.models_iff] using hp _ (Or.inl rfl)
  have h₂ : A.op f (κ ∘ fun i ↦ hornVar _ i.1) = some (κ (hornVar _ (P.arity f + 1))) := by
    simpa [RelStr.models_iff] using hp _ (Or.inr rfl)
  exact Option.some.inj (h₁.symm.trans h₂)

/-- Concrete categorical equivalence between `HornModel (partialAlgHornTheory P)` and
`PartialAlgebra P`. -/
noncomputable def hornModelPartialAlgEquiv :
    HornModel (partialAlgHornTheory P) ≌ PartialAlgebra P where
  functor :=
    { obj M := ⟨M.obj.carrier, hornModelPartialAlgOp P M⟩
      map {M N} g := ⟨g.hom, fun f args a ha ↦ by
        have hg := g.hom.map_edges ((hornModelPartialAlgOp_eq_some_iff P M f args a).1 ha)
        rw [partialAlgEdge_map] at hg
        exact (hornModelPartialAlgOp_eq_some_iff P N f (g.hom ∘ args) (g.hom a)).2 hg⟩
      map_id _ := by ext x; rfl
      map_comp _ _ := by ext x; rfl }
  inverse :=
    { obj A := ⟨⟨A.carrier, partialAlgebraEdges P A⟩, isModel_partialAlgebra P A⟩
      map h := ObjectProperty.homMk ⟨h, by
        rintro _ ⟨f, args, a, hop, rfl⟩
        exact ⟨f, h ∘ args, h a, h.map_op f args a hop, (partialAlgEdge_map h f args a).symm⟩⟩
      map_id _ := by ext1; ext x; rfl
      map_comp _ _ := by ext1; ext x; rfl }
  unitIso := NatIso.ofComponents
    (fun M ↦ (HornTheory.IsModel (partialAlgHornTheory P)).isoMk
      (RelStr.isoMk (Equiv.refl M.obj.carrier) fun e ↦ by
        obtain ⟨f, args, a, rfl⟩ := exists_partialAlgEdge e
        change (partialAlgEdge f args a).map id ∈
          partialAlgebraEdges P ⟨M.obj.carrier, hornModelPartialAlgOp P M⟩ ↔
          partialAlgEdge f args a ∈ M.obj.edges
        rw [RelEdge.map_id, mem_partialAlgebraEdges_partialAlgEdge]
        exact hornModelPartialAlgOp_eq_some_iff P M f args a))
    (fun _ ↦ by ext1; ext x; rfl)
  counitIso := NatIso.ofComponents
    (fun A ↦
      have hop (f : P.Op) (args : Fin (P.arity f) → A) (a : A) :
          hornModelPartialAlgOp P ⟨⟨A.carrier, partialAlgebraEdges P A⟩,
            isModel_partialAlgebra P A⟩ f args = some a ↔ A.op f args = some a :=
        (hornModelPartialAlgOp_eq_some_iff P
          ⟨⟨A.carrier, partialAlgebraEdges P A⟩, isModel_partialAlgebra P A⟩ f args a).trans
          (mem_partialAlgebraEdges_partialAlgEdge P A f args a)
      { hom := ⟨id, fun f args a ha ↦ (hop f args a).1 ha⟩
        inv := ⟨id, fun f args a ha ↦ (hop f args a).2 ha⟩
        hom_inv_id := by ext x; rfl
        inv_hom_id := by ext x; rfl })
    (fun _ ↦ by ext x; rfl)
  functor_unitIso_comp _ := by ext x; rfl

@[simp, grind =] theorem hornModelPartialAlgEquiv_functor_carrier
    (M : HornModel (partialAlgHornTheory P)) :
    ((hornModelPartialAlgEquiv P).functor.obj M).carrier = M.obj.carrier := rfl
@[simp, grind =] theorem hornModelPartialAlgEquiv_inverse_carrier (A : PartialAlgebra P) :
    ((hornModelPartialAlgEquiv P).inverse.obj A).obj.carrier = A.carrier := rfl

end PartialAlgEquiv

end Papers.arxiv_2107_03880
