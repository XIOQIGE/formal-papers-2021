module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó, "On
   Small Types in Univalent Foundations", arXiv:2111.00482 (v5),
   https://arxiv.org/abs/2111.00482, DOI: https://doi.org/10.46298/lmcs-19(2:8)2023. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Quot
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Propositional Truncation and Proposition Universes (`arXiv:2111.00482v5`, Section 2)

Foundational type-theoretic carriers for the formalization of Tom de Jong and Martín Hötzel
Escardó, *On Small Types in Univalent Foundations* (`arXiv:2111.00482v5`), building directly on
Mathlib's universe-preserving propositional truncation `Trunc`:

- Subsingleton equivalence `equivOfSubsingleton`, non-dependent subsingleton elimination
  `truncElim`, truncated existential `MereExists`, truncated disjunction `MereOr`, and Kraus
  et al.'s fixed-point truncation `FixedPointTrunc` for weakly constant endomaps.
- The universe $\Omega_{\mathcal{U}} : \mathcal{U}^+$ of propositions (subsingleton types in
  $\mathcal{U}$ modulo propositional extensionality), equipped with its implication partial
  order, bounded-order structure, logical connectives, and small suprema/infima.
- The subtype $\Omega_{\lnot\lnot,\mathcal{U}} : \mathcal{U}^+$ of $\lnot\lnot$-stable
  propositions in $\mathcal{U}$ with its partial order, bounded-order structure, and small
  suprema.

## Main declarations

- `Papers.arxiv_2111_00482.equivOfSubsingleton`
- `Papers.arxiv_2111_00482.truncElim`
- `Papers.arxiv_2111_00482.IsWeaklyConstant`
- `Papers.arxiv_2111_00482.FixedPointTrunc`
- `Papers.arxiv_2111_00482.MereExists`
- `Papers.arxiv_2111_00482.MereOr`
- `Papers.arxiv_2111_00482.Omega`
- `Papers.arxiv_2111_00482.IsNotNotStableType`
- `Papers.arxiv_2111_00482.IsNotNotStableOmega`
- `Papers.arxiv_2111_00482.OmegaNotNot`

## Source correspondence

- Section 2 preamble & Section 2.2 ($\Omega_{\mathcal{U}}$, $\Omega_{\lnot\lnot,\mathcal{U}}$,
  propositional truncation notation $\exists$, $\vee$, and Kraus et al.'s fixed-point truncation
  in Section 3 preamble).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_00482

universe v u w t

/-! ### Constructive Helpers on `Trunc` -/

/-- Any two logically equivalent subsingleton types are constructively equivalent. -/
def equivOfSubsingleton {P : Type u} {Q : Type v} [Subsingleton P] [Subsingleton Q]
    (f : P → Q) (g : Q → P) : P ≃ Q where
  toFun := f
  invFun := g
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
lemma equivOfSubsingleton_apply {P : Type u} {Q : Type v} [Subsingleton P] [Subsingleton Q]
    (f : P → Q) (g : Q → P) (p : P) : equivOfSubsingleton f g p = f p :=
  rfl

@[simp]
lemma equivOfSubsingleton_symm_apply {P : Type u} {Q : Type v} [Subsingleton P] [Subsingleton Q]
    (f : P → Q) (g : Q → P) (q : Q) : (equivOfSubsingleton f g).symm q = g q :=
  rfl

/-- Non-dependent elimination from `Trunc A` into any subsingleton type in any universe. -/
def truncElim {A : Type u} {P : Type v} [Subsingleton P] (f : A → P) : Trunc A → P :=
  Trunc.lift f (fun _ _ ↦ Subsingleton.elim _ _)

@[simp]
lemma truncElim_mk {A : Type u} {P : Type v} [Subsingleton P] (f : A → P) (a : A) :
    truncElim f (Trunc.mk a) = f a :=
  rfl

/-- Dependent elimination from `Trunc A` into any `Prop`-valued family. -/
theorem truncIndProp {A : Type u} {P : Trunc A → Prop}
    (f : ∀ a : A, P (Trunc.mk a)) (x : Trunc A) : P x :=
  Quot.ind f x

/-- Inhabitedness of `Trunc A` as a `Prop` is equivalent to `Nonempty A`. -/
lemma nonempty_trunc_iff {A : Type u} : Nonempty (Trunc A) ↔ Nonempty A :=
  ⟨fun ⟨x⟩ ↦ Quot.inductionOn x (fun a ↦ ⟨a⟩), fun ⟨a⟩ ↦ ⟨Trunc.mk a⟩⟩

/-- A map $g : A \to B$ is weakly constant if any two of its values are equal. -/
def IsWeaklyConstant {A : Type u} {B : Type v} (g : A → B) : Prop :=
  ∀ a₁ a₂ : A, g a₁ = g a₂

/-- Fixed-point propositional truncation $\Sigma_{x : X} (x = f(x))$ of a type $X$ equipped with
a weakly constant endofunction $f : X \to X$ (Kraus et al.). -/
def FixedPointTrunc {X : Type u} (f : X → X) : Type u :=
  { x : X // x = f x }

/-- When $f : X \to X$ is weakly constant, its fixed-point type $\Sigma_{x : X}(x = f(x))$ is a
subsingleton. -/
theorem subsingleton_fixedPointTrunc {X : Type u} {f : X → X} (hf : IsWeaklyConstant f) :
    Subsingleton (FixedPointTrunc f) :=
  ⟨fun x y ↦ Subtype.ext (x.2.trans ((hf x.1 y.1).trans y.2.symm))⟩

/-- Inclusion of $X$ into its fixed-point truncation for a weakly constant endomap $f$. -/
def fixedPointTruncMk {X : Type u} {f : X → X} (hf : IsWeaklyConstant f) (x : X) :
    FixedPointTrunc f :=
  ⟨f x, hf x (f x)⟩

/-- Universal elimination out of the fixed-point truncation into any type. -/
def fixedPointTruncLift {X : Type u} {f : X → X} {P : Type v}
    (g : X → P) (z : FixedPointTrunc f) : P :=
  g z.1

/-- Truncated existential $\exists_{a : A} B(a) : \mathcal{U} \sqcup \mathcal{V}$, defined as
$\|\Sigma_{a : A} B(a)\|$. -/
def MereExists {A : Type u} (B : A → Type v) : Type (max u v) :=
  Trunc (Σ a : A, B a)

namespace MereExists

/-- Constructor for `MereExists`. -/
def mk {A : Type u} {B : A → Type v} (a : A) (b : B a) : MereExists B :=
  Trunc.mk ⟨a, b⟩

instance instSubsingleton {A : Type u} {B : A → Type v} : Subsingleton (MereExists B) :=
  inferInstanceAs (Subsingleton (Trunc (Σ a : A, B a)))

/-- Elimination principle for `MereExists` into any subsingleton type in any universe. -/
def elim {A : Type u} {B : A → Type v} {P : Type w} [Subsingleton P]
    (h : MereExists B) (f : ∀ a : A, B a → P) : P :=
  truncElim (fun s ↦ f s.1 s.2) h

@[simp]
lemma elim_mk {A : Type u} {B : A → Type v} {P : Type w} [Subsingleton P]
    (a : A) (b : B a) (f : ∀ a : A, B a → P) : elim (mk a b) f = f a b :=
  rfl

@[simp]
lemma nonempty_iff {A : Type u} {B : A → Type v} :
    Nonempty (MereExists B) ↔ ∃ a : A, Nonempty (B a) := by
  simp only [MereExists, nonempty_trunc_iff]
  exact ⟨fun ⟨⟨a, b⟩⟩ ↦ ⟨a, ⟨b⟩⟩, fun ⟨a, ⟨b⟩⟩ ↦ ⟨⟨a, b⟩⟩⟩

end MereExists

/-- Truncated disjunction $A \vee B : \mathcal{U} \sqcup \mathcal{V}$, defined as $\|A + B\|$. -/
def MereOr (A : Type u) (B : Type v) : Type (max u v) :=
  Trunc (A ⊕ B)

namespace MereOr

/-- Left constructor for `MereOr`. -/
def inl {A : Type u} {B : Type v} (a : A) : MereOr A B :=
  Trunc.mk (Sum.inl a)

/-- Right constructor for `MereOr`. -/
def inr {A : Type u} {B : Type v} (b : B) : MereOr A B :=
  Trunc.mk (Sum.inr b)

instance instSubsingleton {A : Type u} {B : Type v} : Subsingleton (MereOr A B) :=
  inferInstanceAs (Subsingleton (Trunc (A ⊕ B)))

/-- Case analysis from `MereOr A B` into any subsingleton type in any universe. -/
def elim {A : Type u} {B : Type v} {P : Type w} [Subsingleton P]
    (h : MereOr A B) (fa : A → P) (fb : B → P) : P :=
  truncElim (Sum.elim fa fb) h

@[simp]
lemma elim_inl {A : Type u} {B : Type v} {P : Type w} [Subsingleton P]
    (a : A) (fa : A → P) (fb : B → P) : elim (inl a) fa fb = fa a :=
  rfl

@[simp]
lemma elim_inr {A : Type u} {B : Type v} {P : Type w} [Subsingleton P]
    (b : B) (fa : A → P) (fb : B → P) : elim (inr b) fa fb = fb b :=
  rfl

@[simp]
lemma nonempty_iff {A : Type u} {B : Type v} :
    Nonempty (MereOr A B) ↔ Nonempty A ∨ Nonempty B := by
  simp only [MereOr, nonempty_trunc_iff]
  exact ⟨fun ⟨s⟩ ↦ s.elim (fun a ↦ Or.inl ⟨a⟩) (fun b ↦ Or.inr ⟨b⟩),
    fun h ↦ h.elim (fun ⟨a⟩ ↦ ⟨Sum.inl a⟩) (fun ⟨b⟩ ↦ ⟨Sum.inr b⟩)⟩

end MereOr

/-! ### The Universe $\Omega_{\mathcal{U}}$ of Propositions -/

/-- The raw type of subsingleton types in universe $\mathcal{U}$ before quotienting by
propositional extensionality. -/
def RawProp : Type (u + 1) :=
  { P : Type u // Subsingleton P }

/-- Propositional extensionality relation on subsingleton types in $\mathcal{U}$: two
subsingletons are logically equivalent when their truth values coincide. -/
def rawPropSetoid : Setoid RawProp.{u} where
  r P Q := Nonempty P.1 ↔ Nonempty Q.1
  iseqv := {
    refl _ := Iff.rfl
    symm h := h.symm
    trans h₁ h₂ := h₁.trans h₂
  }

/-- The type $\Omega_{\mathcal{U}} : \mathcal{U}^+$ of propositions (subsingleton types) in a
universe $\mathcal{U}$ modulo propositional extensionality. -/
def Omega : Type (u + 1) :=
  Quotient rawPropSetoid.{u}

namespace Omega

/-- Construct an element of $\Omega_{\mathcal{U}}$ from a subsingleton type $P : \mathcal{U}$. -/
def ofType (P : Type u) [Subsingleton P] : Omega.{u} :=
  Quotient.mk rawPropSetoid ⟨P, inferInstance⟩

/-- Construct an element of $\Omega_{\mathcal{U}}$ from a Lean `Prop`. -/
def ofProp (p : Prop) : Omega.{u} :=
  ofType (ULift.{u} (PLift p))

/-- The underlying truth value `P.Holds : Prop` of a proposition $P : \Omega_{\mathcal{U}}$. -/
def Holds (P : Omega.{u}) : Prop :=
  Quotient.liftOn P (fun X ↦ Nonempty X.1) fun _ _ h ↦ propext h

/-- The canonical subsingleton carrier in $\mathcal{U}$ representing $P : \Omega_{\mathcal{U}}$. -/
def Carrier (P : Omega.{u}) : Type u :=
  ULift.{u} (PLift P.Holds)

instance instCoeSort : CoeSort Omega.{u} (Type u) where
  coe := Carrier

instance instSubsingletonCarrier (P : Omega.{u}) : Subsingleton P.Carrier :=
  inferInstanceAs (Subsingleton (ULift.{u} (PLift P.Holds)))

/-- Construct a term of `P.Carrier` from `P.Holds`. -/
def toCarrier {P : Omega.{u}} (h : P.Holds) : P.Carrier :=
  ⟨⟨h⟩⟩

/-- Extract `P.Holds` from a term of `P.Carrier`. -/
theorem ofCarrier {P : Omega.{u}} (x : P.Carrier) : P.Holds :=
  x.down.down

@[simp]
lemma nonempty_carrier_iff (P : Omega.{u}) : Nonempty P.Carrier ↔ P.Holds :=
  ⟨fun ⟨x⟩ ↦ x.down.down, fun h ↦ ⟨⟨⟨h⟩⟩⟩⟩

@[simp]
lemma holds_ofType (P : Type u) [Subsingleton P] : (ofType P).Holds ↔ Nonempty P :=
  Iff.rfl

@[simp]
lemma holds_ofProp (p : Prop) : (ofProp.{u} p).Holds ↔ p :=
  ⟨fun ⟨⟨⟨h⟩⟩⟩ ↦ h, fun h ↦ ⟨⟨⟨h⟩⟩⟩⟩

@[simp]
lemma ofType_carrier (P : Omega.{u}) : ofType P.Carrier = P :=
  Quotient.inductionOn P fun _ ↦ Quotient.sound
    ⟨fun ⟨⟨⟨h⟩⟩⟩ ↦ h, fun h ↦ ⟨⟨⟨h⟩⟩⟩⟩

@[simp]
lemma ofProp_holds (P : Omega.{u}) : ofProp.{u} P.Holds = P :=
  ofType_carrier P

/-- Propositional extensionality on $\Omega_{\mathcal{U}}$: two propositions are equal if and only
if their truth values are logically equivalent. -/
@[ext]
lemma ext {P Q : Omega.{u}} (h : P.Holds ↔ Q.Holds) : P = Q := by
  rw [← ofProp_holds P, ← ofProp_holds Q, propext h]

lemma eq_iff_holds_iff {P Q : Omega.{u}} : P = Q ↔ (P.Holds ↔ Q.Holds) :=
  ⟨fun h ↦ h ▸ Iff.rfl, ext⟩

/-- Constructive equivalence between `(P.Carrier ≃ Q.Carrier)` and `PLift (P = Q)`. -/
def carrierEquivEquivEq (P Q : Omega.{u}) : (P.Carrier ≃ Q.Carrier) ≃ PLift (P = Q) :=
  equivOfSubsingleton
    (fun e ↦ ⟨ext ⟨fun hp ↦ (e ⟨⟨hp⟩⟩).down.down, fun hq ↦ (e.symm ⟨⟨hq⟩⟩).down.down⟩⟩)
    (fun h ↦ h.down ▸ Equiv.refl P.Carrier)

/-- Implication ordering $P \sqsubseteq Q$ on $\Omega_{\mathcal{U}}$. -/
instance instPartialOrder : PartialOrder Omega.{u} where
  le P Q := P.Holds → Q.Holds
  le_refl _ := id
  le_trans _ _ _ f g := g ∘ f
  le_antisymm _ _ f g := ext ⟨f, g⟩

lemma le_def {P Q : Omega.{u}} : (P ≤ Q) ↔ (P.Holds → Q.Holds) :=
  Iff.rfl

/-- Constructive equivalence between `(P.Carrier → Q.Carrier)` and `ULift (PLift (P ≤ Q))`. -/
def carrierImpEquivLe (P Q : Omega.{u}) :
    (P.Carrier → Q.Carrier) ≃ ULift.{u} (PLift (P ≤ Q)) :=
  equivOfSubsingleton
    (fun f ↦ ⟨⟨fun hp ↦ (f ⟨⟨hp⟩⟩).down.down⟩⟩)
    (fun h hp ↦ ⟨⟨h.down.down hp.down.down⟩⟩)

/-- The false proposition $\mathsf{0}_{\mathcal{U}} : \Omega_{\mathcal{U}}$. -/
def false : Omega.{u} :=
  ofType PEmpty.{u + 1}

/-- The true proposition $\mathsf{1}_{\mathcal{U}} : \Omega_{\mathcal{U}}$. -/
def true : Omega.{u} :=
  ofType PUnit.{u + 1}

@[simp]
lemma holds_false : (false.{u}).Holds ↔ False :=
  ⟨fun ⟨x⟩ ↦ PEmpty.elim x, False.elim⟩

@[simp]
lemma holds_true : (true.{u}).Holds ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ ⟨PUnit.unit⟩⟩

instance instBoundedOrder : BoundedOrder Omega.{u} where
  top := true
  le_top _ _ := holds_true.mpr trivial
  bot := false
  bot_le _ h := False.elim (holds_false.mp h)

@[simp]
lemma bot_eq_false : (⊥ : Omega.{u}) = false :=
  rfl

@[simp]
lemma top_eq_true : (⊤ : Omega.{u}) = true :=
  rfl

/-- Negation $\lnot P : \Omega_{\mathcal{U}}$ of a proposition $P : \Omega_{\mathcal{U}}$. -/
def not (P : Omega.{u}) : Omega.{u} :=
  ofType (P.Carrier → PEmpty.{u + 1})

@[simp]
lemma holds_not (P : Omega.{u}) : (not P).Holds ↔ ¬ P.Holds :=
  ⟨fun ⟨f⟩ hp ↦ PEmpty.elim (f ⟨⟨hp⟩⟩), fun h ↦ ⟨fun x ↦ False.elim (h x.down.down)⟩⟩

/-- Conjunction $P \times Q : \Omega_{\mathcal{U}}$. -/
def and (P Q : Omega.{u}) : Omega.{u} :=
  ofType (P.Carrier × Q.Carrier)

@[simp]
lemma holds_and (P Q : Omega.{u}) : (and P Q).Holds ↔ (P.Holds ∧ Q.Holds) :=
  ⟨fun ⟨⟨p, q⟩⟩ ↦ ⟨p.down.down, q.down.down⟩, fun ⟨hp, hq⟩ ↦ ⟨⟨⟨⟨hp⟩⟩, ⟨⟨hq⟩⟩⟩⟩⟩

/-- Truncated disjunction $P \vee Q : \Omega_{\mathcal{U}}$. -/
def or (P Q : Omega.{u}) : Omega.{u} :=
  ofType (MereOr P.Carrier Q.Carrier)

@[simp]
lemma holds_or (P Q : Omega.{u}) : (or P Q).Holds ↔ (P.Holds ∨ Q.Holds) := by
  simp only [or, holds_ofType, MereOr.nonempty_iff, nonempty_carrier_iff]

/-- Existential supremum $\bigvee_{i : I} \alpha(i) : \Omega_{\mathcal{U}}$ for an indexing type
$I : \mathcal{U}$. -/
def iSup {I : Type u} (α : I → Omega.{u}) : Omega.{u} :=
  ofType (MereExists fun i : I ↦ (α i).Carrier)

@[simp]
lemma holds_iSup {I : Type u} (α : I → Omega.{u}) :
    (iSup α).Holds ↔ ∃ i : I, (α i).Holds := by
  simp only [iSup, holds_ofType, MereExists.nonempty_iff, nonempty_carrier_iff]

/-- Universal infimum $\bigwedge_{i : I} \alpha(i) : \Omega_{\mathcal{U}}$ for an indexing type
$I : \mathcal{U}$. -/
def iInf {I : Type u} (α : I → Omega.{u}) : Omega.{u} :=
  ofType (∀ i : I, (α i).Carrier)

@[simp]
lemma holds_iInf {I : Type u} (α : I → Omega.{u}) :
    (iInf α).Holds ↔ ∀ i : I, (α i).Holds :=
  ⟨fun ⟨f⟩ i ↦ (f i).down.down, fun h ↦ ⟨fun i ↦ ⟨⟨h i⟩⟩⟩⟩

lemma false_ne_true : (false.{u} : Omega.{u}) ≠ true.{u} := by
  intro h
  have hiff := eq_iff_holds_iff.mp h
  rw [holds_false, holds_true] at hiff
  exact hiff.mpr trivial

@[simp]
lemma eq_true_iff (P : Omega.{u}) : P = true.{u} ↔ P.Holds := by
  rw [eq_iff_holds_iff, holds_true, iff_true]

@[simp]
lemma eq_false_iff (P : Omega.{u}) : P = false.{u} ↔ ¬ P.Holds := by
  rw [eq_iff_holds_iff, holds_false, iff_false]

/-- Equivalence between a subsingleton type $P : \mathcal{U}$ and `(ofType P).Carrier` (using
classical choice to pass from `Nonempty P` to `P`). -/
noncomputable def equivCarrierOfType (P : Type u) [Subsingleton P] : P ≃ (ofType P).Carrier :=
  equivOfSubsingleton
    (fun p ↦ ⟨⟨⟨p⟩⟩⟩)
    (fun h ↦ h.down.down.some)

end Omega

/-! ### $\lnot\lnot$-Stable Propositions and $\Omega_{\lnot\lnot,\mathcal{U}}$ -/

/-- A type $P : \mathcal{U}$ is $\lnot\lnot$-stable if $((P \to \mathsf{0}) \to \mathsf{0}) \to P$
is inhabited. -/
def IsNotNotStableType (P : Type u) : Type u :=
  ((P → PEmpty.{u + 1}) → PEmpty.{u + 1}) → P

instance instSubsingletonIsNotNotStableType (P : Type u) [Subsingleton P] :
    Subsingleton (IsNotNotStableType P) :=
  inferInstanceAs (Subsingleton (((P → PEmpty.{u + 1}) → PEmpty.{u + 1}) → P))

/-- A proposition $P : \Omega_{\mathcal{U}}$ is $\lnot\lnot$-stable if $\lnot\lnot P \to P$. -/
def IsNotNotStableOmega (P : Omega.{u}) : Prop :=
  ¬¬ P.Holds → P.Holds

lemma isNotNotStableOmega_iff_nonempty_type (P : Omega.{u}) :
    IsNotNotStableOmega P ↔ Nonempty (IsNotNotStableType P.Carrier) := by
  constructor
  · intro h
    refine ⟨fun hn ↦ ⟨⟨h fun hp ↦ ?_⟩⟩⟩
    exact PEmpty.elim (hn fun x ↦ False.elim (hp x.down.down))
  · rintro ⟨f⟩ hn
    exact (f fun g ↦ False.elim (hn fun hp ↦ PEmpty.elim (g ⟨⟨hp⟩⟩))).down.down

/-- The type $\Omega_{\lnot\lnot,\mathcal{U}} : \mathcal{U}^+$ of all $\lnot\lnot$-stable
propositions in a universe $\mathcal{U}$. -/
def OmegaNotNot : Type (u + 1) :=
  { P : Omega.{u} // IsNotNotStableOmega P }

namespace OmegaNotNot

instance instPartialOrder : PartialOrder OmegaNotNot.{u} where
  le P Q := P.1 ≤ Q.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)

lemma le_def {P Q : OmegaNotNot.{u}} : (P ≤ Q) ↔ (P.1.Holds → Q.1.Holds) :=
  Iff.rfl

@[ext]
lemma ext {P Q : OmegaNotNot.{u}} (h : P.1.Holds ↔ Q.1.Holds) : P = Q :=
  Subtype.ext (Omega.ext h)

/-- The false $\lnot\lnot$-stable proposition $\mathsf{0}_{\mathcal{U}}$. -/
def false : OmegaNotNot.{u} :=
  ⟨Omega.false, fun h ↦ False.elim (h Omega.holds_false.mp)⟩

/-- The true $\lnot\lnot$-stable proposition $\mathsf{1}_{\mathcal{U}}$. -/
def true : OmegaNotNot.{u} :=
  ⟨Omega.true, fun _ ↦ Omega.holds_true.mpr trivial⟩

instance instBoundedOrder : BoundedOrder OmegaNotNot.{u} where
  top := true
  le_top _ _ := Omega.holds_true.mpr trivial
  bot := false
  bot_le _ h := False.elim (Omega.holds_false.mp h)

/-- Every negated proposition $\lnot P$ is $\lnot\lnot$-stable. -/
def ofNot (P : Omega.{u}) : OmegaNotNot.{u} :=
  ⟨Omega.not P, fun h ↦ (Omega.holds_not P).mpr fun hp ↦ h fun hnp ↦
    ((Omega.holds_not P).mp hnp) hp⟩

@[simp]
lemma holds_ofNot (P : Omega.{u}) : (ofNot P).1.Holds ↔ ¬ P.Holds :=
  Omega.holds_not P

/-- Supremum $\bigvee_{i : I} \alpha(i)$ in $\Omega_{\lnot\lnot,\mathcal{U}}$, given by
$\lnot\lnot \exists_{i : I} \alpha(i)$. -/
def iSup {I : Type u} (α : I → OmegaNotNot.{u}) : OmegaNotNot.{u} :=
  ofNot (Omega.not (Omega.iSup fun i ↦ (α i).1))

@[simp]
lemma holds_iSup {I : Type u} (α : I → OmegaNotNot.{u}) :
    (iSup α).1.Holds ↔ ¬¬ (∃ i : I, (α i).1.Holds) := by
  simp only [iSup, holds_ofNot, Omega.holds_not, Omega.holds_iSup]

lemma false_ne_true : (false.{u} : OmegaNotNot.{u}) ≠ true.{u} :=
  fun h ↦ Omega.false_ne_true (congrArg Subtype.val h)

end OmegaNotNot

end Papers.arxiv_2111_00482

end
