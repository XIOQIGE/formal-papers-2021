module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili,
   "Right-cancellable protomodular algebras", arXiv:2103.00278 (v1),
   https://arxiv.org/abs/2103.00278. Original paper copyright (c) 2021 Dali Zangurashvili,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.Group.OmegaGroup.Malcev
public import Mathlib.Basic.Finite.Defs

import Mathlib.Algebra.Group.Ext
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Core Definitions: Protomodular Algebras, Associative Mal'cev Operations, and Left Semi-Loops

Core algebraic structures and basic equivalences for right-cancellable protomodular algebras
(`arXiv:2103.00278v1`, Sections 1–3):

- **Protomodular algebras (`ProtomodularAlgebra n A`)**: `(n + 1)`-ary `theta`,
  `n` binary `alpha i`, and `n` constants `const i` satisfying `alpha_self` and `theta_alpha`,
  with morphisms `ProtomodularHom`, isomorphisms `ProtomodularEquiv`, basic cancellation properties
  (a)–(c), and the canonical induced Mal'cev operation `malcevOp` (property (d)).
- **Associative Mal'cev operations (`IsAssocMalcev`)**: constructive pointed group
  `groupOfAssocMalcev` and bijection `assocMalcevEquivGroupWithUnit` with pointed group structures.
- **Strict protomodular algebras and semi-loops**: `thetaAt`, `IsStrict`,
  `forall_bijective_thetaAt_iff_isStrict`, `isStrict_of_finite` (every finite `1`-ary
  protomodular algebra is strict), `LeftSemiloop`, `leftSemiloopEquivStrictProtomodular1`,
  and `RightSemiloop`.
- **Right-cancellable protomodular algebras**: `ProtomodularAlgebra.IsRightCancellable`.

## Main declarations

- `Papers.arxiv_2103_00278.ProtomodularAlgebra`,
  `Papers.arxiv_2103_00278.ProtomodularHom`,
  `Papers.arxiv_2103_00278.ProtomodularEquiv`,
  `Papers.arxiv_2103_00278.ProtomodularAlgebra.eq_of_forall_alpha_eq`,
  `Papers.arxiv_2103_00278.ProtomodularAlgebra.eq_of_forall_alpha_eq_const`,
  `Papers.arxiv_2103_00278.ProtomodularAlgebra.theta_const`,
  `Papers.arxiv_2103_00278.ProtomodularAlgebra.malcevOp`,
  `Papers.arxiv_2103_00278.ProtomodularAlgebra.isMalcevOperation_malcevOp`.
- `Papers.arxiv_2103_00278.IsAssocMalcev`,
  `Papers.arxiv_2103_00278.groupOfAssocMalcev`,
  `Papers.arxiv_2103_00278.assocMalcevEquivGroupWithUnit`.
- `Papers.arxiv_2103_00278.ProtomodularAlgebra.thetaAt`,
  `Papers.arxiv_2103_00278.ProtomodularAlgebra.IsStrict`,
  `Papers.arxiv_2103_00278.ProtomodularAlgebra.forall_bijective_thetaAt_iff_isStrict`,
  `Papers.arxiv_2103_00278.ProtomodularAlgebra.surjective_thetaAt`,
  `Papers.arxiv_2103_00278.ProtomodularAlgebra.isStrict_of_finite`,
  `Papers.arxiv_2103_00278.LeftSemiloop`,
  `Papers.arxiv_2103_00278.leftSemiloopEquivStrictProtomodular1`,
  `Papers.arxiv_2103_00278.RightSemiloop`.
- `Papers.arxiv_2103_00278.ProtomodularAlgebra.IsRightCancellable`.

## Source correspondence

`arXiv:2103.00278v1`:

- Section 1, eq. (1.1) and Section 2, l. 180: `IsAssocMalcev`, `groupOfAssocMalcev`,
  `assocMalcevEquivGroupWithUnit`.
- Section 2, eqs. (2.1)–(2.2), (2.8)–(2.9), properties (a)–(d): `ProtomodularAlgebra`,
  `eq_of_forall_alpha_eq`, `eq_of_forall_alpha_eq_const`, `theta_const`, `malcevOp`,
  `isMalcevOperation_malcevOp`.
- Section 2, ll. 156, 199–211, eq. (2.11): `thetaAt`, `IsStrict`,
  `forall_bijective_thetaAt_iff_isStrict`, `LeftSemiloop`, `leftSemiloopEquivStrictProtomodular1`,
  `RightSemiloop`.
- Section 3, Definition 3.1, eqs. (1.2), (3.1): `ProtomodularAlgebra.IsRightCancellable`.

-/

public section

namespace Papers.arxiv_2103_00278

open PaperLib

universe u v

/-! ### 1. Protomodular Algebras, Morphisms, and Basic Properties -/

/-- Concrete protomodular algebra of arity index `n` on `A` with `(n + 1)`-ary `theta`, `n` binary
`alpha i`, and `n` constants `const i` satisfying `alpha_self` and `theta_alpha`. -/
class ProtomodularAlgebra (n : ℕ) (A : Type*) where
  /-- The `(n + 1)`-ary reconstruction operation `θ(x₀, …, xₙ₋₁, y)`. -/ theta : (Fin n → A) → A → A
  /-- The `n` binary difference operations `αᵢ(x, y)`. -/ alpha : Fin n → A → A → A
  /-- The `n` distinguished constants `eᵢ`. -/ const : Fin n → A
  /-- Diagonal identity: `alpha i a a = const i`. -/
  alpha_self : ∀ (i : Fin n) (a : A), alpha i a a = const i
  /-- Reconstruction identity: `theta (fun i ↦ alpha i a b) b = a`. -/
  theta_alpha : ∀ a b : A, theta (fun i ↦ alpha i a b) b = a

attribute [local simp, local grind =] ProtomodularAlgebra.alpha_self
attribute [local simp] ProtomodularAlgebra.theta_alpha

namespace ProtomodularAlgebra

/-- Two `ProtomodularAlgebra n A` structures coincide when `theta`, `alpha`, and `const` agree. -/
@[ext] theorem ext {n : ℕ} {A : Type*} ⦃P₁ P₂ : ProtomodularAlgebra n A⦄
    (hθ : P₁.theta = P₂.theta) (hα : P₁.alpha = P₂.alpha) (hc : P₁.const = P₂.const) :
    P₁ = P₂ := by cases P₁; cases P₂; cases hθ; cases hα; cases hc; rfl

section Basic
variable {n : ℕ} {A : Type*} [ProtomodularAlgebra n A]

/-- If `alpha i a c = alpha i b c` for every `i : Fin n`, then `a = b`. -/
theorem eq_of_forall_alpha_eq {a b c : A} (h : ∀ i : Fin n, alpha i a c = alpha i b c) :
    a = b := by
  calc a = theta (fun i ↦ alpha i a c) c := (theta_alpha a c).symm
    _ = theta (fun i ↦ alpha i b c) c := by rw [funext h]
    _ = b := theta_alpha b c

/-- If `alpha i a b = const i` for every `i : Fin n`, then `a = b`. -/
theorem eq_of_forall_alpha_eq_const {a b : A} (h : ∀ i : Fin n, alpha i a b = const i) : a = b :=
  eq_of_forall_alpha_eq fun i ↦ (h i).trans (alpha_self i b).symm

/-- Applying `theta` to the tuple of constants `const` and `a` returns `a`. -/
@[simp, grind =] theorem theta_const (a : A) : theta (n := n) const a = a := by
  have hfun : (const (n := n) (A := A)) = fun i ↦ alpha i a a :=
    funext fun i ↦ (alpha_self i a).symm
  rw [hfun, theta_alpha]

end Basic

/-- Canonical ternary Mal'cev operation `malcevOp a b c = theta (fun i ↦ alpha i a b) c`. -/
@[expose] def malcevOp {n : ℕ} {A : Type*} [ProtomodularAlgebra n A] (a b c : A) : A :=
  theta (n := n) (fun i ↦ alpha i a b) c

section MalcevOp
variable {n : ℕ} {A : Type*} [ProtomodularAlgebra n A]

/-- Definitional unfolding of `ProtomodularAlgebra.malcevOp`. -/
theorem malcevOp_def :
    (malcevOp (n := n) (A := A)) = fun a b c ↦ theta (n := n) (fun i ↦ alpha i a b) c := rfl

/-- Right Mal'cev identity for `malcevOp`: `malcevOp a b b = a`. -/
@[simp, grind =] theorem malcevOp_self_right (a b : A) : malcevOp (n := n) a b b = a :=
  theta_alpha a b

/-- Left Mal'cev identity for `malcevOp`: `malcevOp a a c = c`. -/
@[simp, grind =] theorem malcevOp_self_left (a c : A) : malcevOp (n := n) a a c = c := by
  rw [malcevOp_def]; simp only [alpha_self, theta_const]

/-- The ternary operation `ProtomodularAlgebra.malcevOp` is a Mal'cev operation. -/
theorem isMalcevOperation_malcevOp : IsMalcevOperation (malcevOp (n := n) (A := A)) :=
  fun x y ↦ ⟨malcevOp_self_right x y, malcevOp_self_left x y⟩

end MalcevOp

section RightCancellable

variable (n : ℕ) (A : Type*) [ProtomodularAlgebra n A]

/-- A protomodular algebra `A` is *right-cancellable* if
`alpha i (theta a b) (theta a' b) = alpha i (theta a b') (theta a' b')`
for all `i : Fin n`, `a a' : Fin n → A`, and `b b' : A`. -/
@[expose] def IsRightCancellable : Prop :=
  ∀ (i : Fin n) (a a' : Fin n → A) (b b' : A),
    alpha i (theta a b) (theta a' b) = alpha i (theta a b') (theta a' b')

/-- Definitional unfolding of `ProtomodularAlgebra.IsRightCancellable`. -/
theorem isRightCancellable_def :
    IsRightCancellable n A =
      ∀ (i : Fin n) (a a' : Fin n → A) (b b' : A),
        alpha i (theta a b) (theta a' b) = alpha i (theta a b') (theta a' b') := rfl

/-- Unfolding equivalence for `ProtomodularAlgebra.IsRightCancellable`. -/
@[grind =] theorem isRightCancellable_iff :
    IsRightCancellable n A ↔
      ∀ (i : Fin n) (a a' : Fin n → A) (b b' : A),
        alpha i (theta a b) (theta a' b) = alpha i (theta a b') (theta a' b') := Iff.rfl

end RightCancellable

end ProtomodularAlgebra

/-- Bundled homomorphism between `n`-protomodular algebras `A` and `B`. -/
structure ProtomodularHom (n : ℕ) (A B : Type*)
    [ProtomodularAlgebra n A] [ProtomodularAlgebra n B] where
  /-- The underlying function `A → B`. -/ toFun : A → B
  /-- Preservation of `theta`. -/
  map_theta' : ∀ (a : Fin n → A) (b : A),
    toFun (ProtomodularAlgebra.theta a b) = ProtomodularAlgebra.theta (toFun ∘ a) (toFun b)
  /-- Preservation of `alpha`. -/
  map_alpha' : ∀ (i : Fin n) (a b : A),
    toFun (ProtomodularAlgebra.alpha i a b) = ProtomodularAlgebra.alpha i (toFun a) (toFun b)
  /-- Preservation of `const`. -/
  map_const' : ∀ i : Fin n, toFun (ProtomodularAlgebra.const i) = ProtomodularAlgebra.const i

namespace ProtomodularHom
section
variable {n : ℕ} {A B C D : Type*} [ProtomodularAlgebra n A] [ProtomodularAlgebra n B]
  [ProtomodularAlgebra n C] [ProtomodularAlgebra n D]

/-- `FunLike` instance for `ProtomodularHom`. -/
instance instFunLike : FunLike (ProtomodularHom n A B) A B where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

/-- Coercion of a `ProtomodularHom` agrees with `toFun`. -/
@[simp, grind =] theorem toFun_eq_coe (f : ProtomodularHom n A B) : f.toFun = f := rfl

/-- Coercion of `ProtomodularHom.mk` agrees with its underlying function. -/
@[simp, grind =] theorem coe_mk (f : A → B) (hθ hα hc) :
    ⇑(ProtomodularHom.mk (n := n) f hθ hα hc) = f := rfl

/-- Two `ProtomodularHom`s are equal if and only if they agree pointwise. -/
@[ext] theorem ext {f g : ProtomodularHom n A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every `ProtomodularHom` preserves `theta`. -/
@[simp, grind =] theorem map_theta (f : ProtomodularHom n A B) (a : Fin n → A) (b : A) :
    f (ProtomodularAlgebra.theta a b) = ProtomodularAlgebra.theta (f ∘ a) (f b) := f.map_theta' a b

/-- Every `ProtomodularHom` preserves `alpha`. -/
@[simp, grind =] theorem map_alpha (f : ProtomodularHom n A B) (i : Fin n) (a b : A) :
    f (ProtomodularAlgebra.alpha i a b) = ProtomodularAlgebra.alpha i (f a) (f b) :=
  f.map_alpha' i a b

/-- Every `ProtomodularHom` preserves `const`. -/
@[simp, grind =] theorem map_const (f : ProtomodularHom n A B) (i : Fin n) :
    f (ProtomodularAlgebra.const i) = ProtomodularAlgebra.const i := f.map_const' i

variable (n A) in
/-- Identity homomorphism on an `n`-protomodular algebra `A`. -/
@[expose] def id : ProtomodularHom n A A :=
  ⟨fun a ↦ a, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

variable (n A) in
/-- Definitional unfolding of `ProtomodularHom.id`. -/
theorem id_def : id n A = ⟨fun a ↦ a, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `ProtomodularHom.id` is the identity function. -/
@[simp, grind =] theorem id_apply (a : A) : id n A a = a := rfl

/-- Composition of `ProtomodularHom`s. -/
@[expose] def comp (g : ProtomodularHom n B C) (f : ProtomodularHom n A B) :
    ProtomodularHom n A C :=
  ⟨fun a ↦ g (f a), fun a b ↦ by rw [f.map_theta, g.map_theta]; rfl,
    fun i a b ↦ by rw [f.map_alpha, g.map_alpha], fun i ↦ by rw [f.map_const, g.map_const]⟩

/-- Definitional unfolding of `ProtomodularHom.comp`. -/
theorem comp_def (g : ProtomodularHom n B C) (f : ProtomodularHom n A B) :
    g.comp f = ⟨fun a ↦ g (f a), fun a b ↦ by rw [f.map_theta, g.map_theta]; rfl,
      fun i a b ↦ by rw [f.map_alpha, g.map_alpha],
      fun i ↦ by rw [f.map_const, g.map_const]⟩ := rfl

/-- Evaluation of `ProtomodularHom.comp` applies `f` then `g`. -/
@[simp, grind =] theorem comp_apply (g : ProtomodularHom n B C) (f : ProtomodularHom n A B)
    (a : A) : g.comp f a = g (f a) := rfl

/-- Right identity law for `ProtomodularHom.comp`. -/
@[simp, grind =] theorem comp_id (f : ProtomodularHom n A B) : f.comp (id n A) = f := by ext; rfl

/-- Left identity law for `ProtomodularHom.comp`. -/
@[simp, grind =] theorem id_comp (f : ProtomodularHom n A B) : (id n B).comp f = f := by ext; rfl

/-- Associativity of composition for `ProtomodularHom`. -/
theorem comp_assoc (h : ProtomodularHom n C D) (g : ProtomodularHom n B C)
    (f : ProtomodularHom n A B) : (h.comp g).comp f = h.comp (g.comp f) := rfl

end
end ProtomodularHom

/-- Bundled isomorphism between `n`-protomodular algebras `A` and `B` extending `A ≃ B`. -/
structure ProtomodularEquiv (n : ℕ) (A B : Type*)
    [ProtomodularAlgebra n A] [ProtomodularAlgebra n B] extends A ≃ B where
  /-- Preservation of `theta`. -/
  map_theta' : ∀ (a : Fin n → A) (b : A),
    toFun (ProtomodularAlgebra.theta a b) = ProtomodularAlgebra.theta (toFun ∘ a) (toFun b)
  /-- Preservation of `alpha`. -/
  map_alpha' : ∀ (i : Fin n) (a b : A),
    toFun (ProtomodularAlgebra.alpha i a b) = ProtomodularAlgebra.alpha i (toFun a) (toFun b)
  /-- Preservation of `const`. -/
  map_const' : ∀ i : Fin n, toFun (ProtomodularAlgebra.const i) = ProtomodularAlgebra.const i

namespace ProtomodularEquiv
section
variable {n : ℕ} {A B C : Type*} [ProtomodularAlgebra n A] [ProtomodularAlgebra n B]
  [ProtomodularAlgebra n C]

/-- `EquivLike` instance for `ProtomodularEquiv`. -/
instance instEquivLike : EquivLike (ProtomodularEquiv n A B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; simp only [mk.injEq]; ext x; exact congrFun h₁ x

/-- Coercion of `e.toEquiv` agrees with the coercion of `e`. -/
@[simp, grind =] theorem coe_toEquiv (e : ProtomodularEquiv n A B) : ⇑e.toEquiv = e := rfl

/-- Two `ProtomodularEquiv`s are equal if and only if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : ProtomodularEquiv n A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Every `ProtomodularEquiv` preserves `theta`. -/
@[simp, grind =] theorem map_theta (e : ProtomodularEquiv n A B) (a : Fin n → A) (b : A) :
    e (ProtomodularAlgebra.theta a b) = ProtomodularAlgebra.theta (e ∘ a) (e b) := e.map_theta' a b

/-- Every `ProtomodularEquiv` preserves `alpha`. -/
@[simp, grind =] theorem map_alpha (e : ProtomodularEquiv n A B) (i : Fin n) (a b : A) :
    e (ProtomodularAlgebra.alpha i a b) = ProtomodularAlgebra.alpha i (e a) (e b) :=
  e.map_alpha' i a b

/-- Every `ProtomodularEquiv` preserves `const`. -/
@[simp, grind =] theorem map_const (e : ProtomodularEquiv n A B) (i : Fin n) :
    e (ProtomodularAlgebra.const i) = ProtomodularAlgebra.const i := e.map_const' i

variable (n A) in
/-- Identity isomorphism on an `n`-protomodular algebra `A`. -/
@[refl] def refl : ProtomodularEquiv n A A :=
  ⟨Equiv.refl A, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

variable (n A) in
/-- Definitional unfolding of `ProtomodularEquiv.refl`. -/
theorem refl_def :
    refl n A = ⟨Equiv.refl A, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Evaluation of `ProtomodularEquiv.refl` is the identity function. -/
@[simp, grind =] theorem refl_apply (a : A) : refl n A a = a := by rfl

/-- Inverse of a `ProtomodularEquiv`. -/
@[symm] def symm (e : ProtomodularEquiv n A B) : ProtomodularEquiv n B A where
  toEquiv := e.toEquiv.symm
  map_theta' a b := e.toEquiv.injective <| by
    have hcomp : (⇑e ∘ (e.toEquiv.symm.toFun ∘ a)) = a :=
      funext fun i ↦ e.toEquiv.apply_symm_apply (a i)
    have hθ := e.map_theta (e.toEquiv.symm.toFun ∘ a) (e.toEquiv.symm.toFun b)
    have hb : e (e.toEquiv.symm.toFun b) = b := e.toEquiv.apply_symm_apply b
    have hlhs : e.toEquiv (e.toEquiv.symm.toFun (ProtomodularAlgebra.theta a b)) =
        ProtomodularAlgebra.theta a b := e.toEquiv.apply_symm_apply _
    exact hlhs.trans (by rw [coe_toEquiv, hθ, hcomp, hb])
  map_alpha' i a b := e.toEquiv.injective <| by
    have hα := e.map_alpha i (e.toEquiv.symm.toFun a) (e.toEquiv.symm.toFun b)
    have ha : e (e.toEquiv.symm.toFun a) = a := e.toEquiv.apply_symm_apply a
    have hb : e (e.toEquiv.symm.toFun b) = b := e.toEquiv.apply_symm_apply b
    have hlhs : e.toEquiv (e.toEquiv.symm.toFun (ProtomodularAlgebra.alpha i a b)) =
        ProtomodularAlgebra.alpha i a b := e.toEquiv.apply_symm_apply _
    exact hlhs.trans (by rw [coe_toEquiv, hα, ha, hb])
  map_const' i := e.toEquiv.injective <|
    (e.toEquiv.apply_symm_apply (ProtomodularAlgebra.const i)).trans (e.map_const i).symm

/-- Taking `symm` twice returns the original isomorphism. -/
@[simp, grind =] theorem symm_symm (e : ProtomodularEquiv n A B) :
    ProtomodularEquiv.symm (ProtomodularEquiv.symm e) = e := by rfl

/-- Forward-inverse cancellation for `ProtomodularEquiv`. -/
@[simp, grind =] theorem apply_symm_apply (e : ProtomodularEquiv n A B) (b : B) :
    e (ProtomodularEquiv.symm e b) = b := e.toEquiv.apply_symm_apply b

/-- Inverse-forward cancellation for `ProtomodularEquiv`. -/
@[simp, grind =] theorem symm_apply_apply (e : ProtomodularEquiv n A B) (a : A) :
    ProtomodularEquiv.symm e (e a) = a := e.toEquiv.symm_apply_apply a

/-- Composition of `ProtomodularEquiv`s from `A` to `B` and `B` to `C`. -/
@[trans] def trans (e₁ : ProtomodularEquiv n A B) (e₂ : ProtomodularEquiv n B C) :
    ProtomodularEquiv n A C :=
  ⟨e₁.toEquiv.trans e₂.toEquiv,
    fun a b ↦ by
      change e₂ (e₁ (ProtomodularAlgebra.theta a b)) =
        ProtomodularAlgebra.theta (fun i ↦ e₂ (e₁ (a i))) (e₂ (e₁ b))
      rw [e₁.map_theta, e₂.map_theta]; rfl,
    fun i a b ↦ by
      change e₂ (e₁ (ProtomodularAlgebra.alpha i a b)) =
        ProtomodularAlgebra.alpha i (e₂ (e₁ a)) (e₂ (e₁ b))
      rw [e₁.map_alpha, e₂.map_alpha],
    fun i ↦ by
      change e₂ (e₁ (ProtomodularAlgebra.const i)) = ProtomodularAlgebra.const i
      rw [e₁.map_const, e₂.map_const]⟩

/-- Evaluation of `ProtomodularEquiv.trans` applies `e₁` then `e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : ProtomodularEquiv n A B)
    (e₂ : ProtomodularEquiv n B C) (a : A) :
    ProtomodularEquiv.trans e₁ e₂ a = e₂ (e₁ a) := by rfl

/-- Underlying homomorphism of a `ProtomodularEquiv`. -/
def toHom (e : ProtomodularEquiv n A B) : ProtomodularHom n A B :=
  ⟨e, e.map_theta, e.map_alpha, e.map_const⟩

/-- Definitional unfolding of `ProtomodularEquiv.toHom`. -/
theorem toHom_def (e : ProtomodularEquiv n A B) :
    e.toHom = ⟨e, e.map_theta, e.map_alpha, e.map_const⟩ := by rfl

/-- Evaluation of `e.toHom` agrees with `e`. -/
@[simp, grind =] theorem toHom_apply (e : ProtomodularEquiv n A B) (a : A) :
    e.toHom a = e a := by rfl

/-- `toHom` sends `ProtomodularEquiv.refl` to `ProtomodularHom.id`. -/
@[simp] theorem refl_toHom : (refl n A).toHom = ProtomodularHom.id n A := by rfl

/-- `toHom` respects `trans` via `ProtomodularHom.comp`. -/
@[simp] theorem trans_toHom (e₁ : ProtomodularEquiv n A B) (e₂ : ProtomodularEquiv n B C) :
    (ProtomodularEquiv.trans e₁ e₂).toHom = e₂.toHom.comp e₁.toHom := by rfl

/-- `(ProtomodularEquiv.symm e).toHom` is a left inverse of `e.toHom`. -/
@[simp] theorem symm_toHom_comp_toHom (e : ProtomodularEquiv n A B) :
    (ProtomodularEquiv.symm e).toHom.comp e.toHom = ProtomodularHom.id n A := by
  ext a; exact symm_apply_apply e a

/-- `(ProtomodularEquiv.symm e).toHom` is a right inverse of `e.toHom`. -/
@[simp] theorem toHom_comp_symm_toHom (e : ProtomodularEquiv n A B) :
    e.toHom.comp (ProtomodularEquiv.symm e).toHom = ProtomodularHom.id n B := by
  ext b; exact apply_symm_apply e b

end
end ProtomodularEquiv

/-! ### 2. Associative Mal'cev Operations and Bijection with Pointed Groups -/

/-- A ternary operation `p : A → A → A → A` is *associative* if
`p x t (p s y z) = p (p x t s) y z` for all `x, t, s, y, z : A`. -/
@[expose] def IsAssocMalcev {A : Type*} (p : A → A → A → A) : Prop :=
  ∀ x t s y z : A, p x t (p s y z) = p (p x t s) y z

/-- Definitional unfolding of `IsAssocMalcev`. -/
theorem isAssocMalcev_def {A : Type*} (p : A → A → A → A) :
    IsAssocMalcev p = ∀ x t s y z : A, p x t (p s y z) = p (p x t s) y z := rfl

/-- Unfolding equivalence for `IsAssocMalcev`. -/
@[grind =] theorem isAssocMalcev_iff {A : Type*} {p : A → A → A → A} :
    IsAssocMalcev p ↔ ∀ x t s y z : A, p x t (p s y z) = p (p x t s) y z := Iff.rfl

/-- Given an associative Mal'cev operation `p` on `A` and a basepoint `u : A`, `a * b := p a u b`
defines a `Group` structure on `A` with identity `u` and inverse `p u a u`. -/
@[expose, instance_reducible]
def groupOfAssocMalcev {A : Type*} (p : A → A → A → A) (hM : IsMalcevOperation p)
    (hA : IsAssocMalcev p) (u : A) : Group A where
  mul a b := p a u b; one := u; inv a := p u a u
  mul_assoc a b c := (hA a u b u c).symm
  one_mul a := hM.apply_self_left u a; mul_one a := hM.apply_self_right a u
  inv_mul_cancel a := by
    change p (p u a u) u a = u
    rw [← hA u a u u a, hM.apply_self_left u a, hM.apply_self_right u a]

section AssocMalcevGroup
variable {A : Type*} (p : A → A → A → A) (hM : IsMalcevOperation p) (hA : IsAssocMalcev p) (u : A)

/-- Multiplication in `groupOfAssocMalcev p hM hA u` is `p · u ·`. -/
@[simp] theorem groupOfAssocMalcev_mul (a b : A) :
    @HMul.hMul A A A (@instHMul A (groupOfAssocMalcev p hM hA u).toMul) a b = p a u b := rfl

/-- Identity element in `groupOfAssocMalcev p hM hA u` is `u`. -/
@[simp] theorem groupOfAssocMalcev_one :
    @One.one A (groupOfAssocMalcev p hM hA u).toOne = u := rfl

/-- Inversion in `groupOfAssocMalcev p hM hA u` is `p u · u`. -/
@[simp] theorem groupOfAssocMalcev_inv (a : A) :
    @Inv.inv A (groupOfAssocMalcev p hM hA u).toInv a = p u a u := rfl

/-- Reconstruction of an associative Mal'cev operation `p` from `groupOfAssocMalcev p hM hA u`. -/
theorem groupOfAssocMalcev_reconstruct (a b c : A) :
    @groupMalcevOp A (groupOfAssocMalcev p hM hA u) a b c = p a b c := by
  let _ : Group A := groupOfAssocMalcev p hM hA u
  rw [groupMalcevOp_apply, div_eq_mul_inv]
  change p (p a u (p u b u)) u c = p a b c
  calc p (p a u (p u b u)) u c = p a u (p (p u b u) u c) := (hA a u (p u b u) u c).symm
    _ = p a u (p u b (p u u c)) := by rw [← hA u b u u c]
    _ = p a u (p u b c) := by rw [hM.apply_self_left u c]
    _ = p (p a u u) b c := hA a u u b c
    _ = p a b c := by rw [hM.apply_self_right a u]

end AssocMalcevGroup

/-- The canonical Mal'cev operation `x / y * z` of any group `G` satisfies `IsAssocMalcev`. -/
theorem isAssocMalcev_groupMalcevOp {G : Type*} [Group G] :
    IsAssocMalcev (groupMalcevOp (G := G)) := by
  intro x t s y z; simp only [groupMalcevOp_apply, div_eq_mul_inv, mul_assoc]

/-- Bijection between associative Mal'cev operations on `A` and group structures with unit `u`. -/
def assocMalcevEquivGroupWithUnit {A : Type*} (u : A) :
    {p : A → A → A → A // IsMalcevOperation p ∧ IsAssocMalcev p} ≃
      {inst : Group A // @One.one A inst.toOne = u} where
  toFun p := ⟨groupOfAssocMalcev p.1 p.2.1 p.2.2 u, rfl⟩
  invFun inst := ⟨@groupMalcevOp A inst.1, @isMalcevOperation_groupMalcevOp A inst.1,
    @isAssocMalcev_groupMalcevOp A inst.1⟩
  left_inv p := by ext a b c; exact groupOfAssocMalcev_reconstruct p.1 p.2.1 p.2.2 u a b c
  right_inv inst := by
    rcases inst with ⟨g₂, rfl⟩; apply Subtype.ext; refine Group.ext ?_; funext a b
    let _ : Group A := g₂; change a / (1 : A) * b = a * b; rw [div_one]

/-- Forward map of `assocMalcevEquivGroupWithUnit u` builds `groupOfAssocMalcev`. -/
@[simp] theorem assocMalcevEquivGroupWithUnit_apply_coe {A : Type*} (u : A)
    (p : {p : A → A → A → A // IsMalcevOperation p ∧ IsAssocMalcev p}) :
    (assocMalcevEquivGroupWithUnit u p).1 = groupOfAssocMalcev p.1 p.2.1 p.2.2 u := by rfl

/-- Inverse map of `assocMalcevEquivGroupWithUnit u` yields `groupMalcevOp`. -/
@[simp] theorem assocMalcevEquivGroupWithUnit_symm_apply_coe {A : Type*} (u : A)
    (inst : {inst : Group A // @One.one A inst.toOne = u}) :
    ((assocMalcevEquivGroupWithUnit u).symm inst).1 = @groupMalcevOp A inst.1 := by rfl

/-! ### 3. Strict Protomodular Algebras and Semi-Loops -/

namespace ProtomodularAlgebra

/-- The map `a ↦ theta a b : (Fin n → A) → A` obtained by fixing the last argument `b`. -/
@[expose] def thetaAt {n : ℕ} {A : Type*} [ProtomodularAlgebra n A] (b : A) (a : Fin n → A) : A :=
  theta (n := n) a b

section Strict
variable {n : ℕ} {A : Type*} [ProtomodularAlgebra n A]

/-- Definitional unfolding of `ProtomodularAlgebra.thetaAt`. -/
theorem thetaAt_def : (thetaAt (n := n) (A := A)) = fun b a ↦ theta (n := n) a b := rfl

/-- Evaluation rule for `ProtomodularAlgebra.thetaAt`. -/
@[simp, grind =] theorem thetaAt_apply (b : A) (a : Fin n → A) :
    thetaAt (n := n) b a = theta (n := n) a b := rfl

variable (n A) in
/-- A protomodular algebra is *strict* if `alpha i (theta a b) b = a i` for all `i, a, b`. -/
@[expose] def IsStrict : Prop :=
  ∀ (i : Fin n) (a : Fin n → A) (b : A), alpha i (theta a b) b = a i

variable (n A) in
/-- Definitional unfolding of `ProtomodularAlgebra.IsStrict`. -/
theorem isStrict_def :
    IsStrict n A = ∀ (i : Fin n) (a : Fin n → A) (b : A), alpha i (theta a b) b = a i := rfl

variable (n A) in
/-- Unfolding equivalence for `ProtomodularAlgebra.IsStrict`. -/
@[grind =] theorem isStrict_iff :
    IsStrict n A ↔ ∀ (i : Fin n) (a : Fin n → A) (b : A), alpha i (theta a b) b = a i := Iff.rfl

/-- A protomodular algebra is strict iff `thetaAt b` is bijective for every `b : A`. -/
theorem forall_bijective_thetaAt_iff_isStrict :
    (∀ b : A, Function.Bijective (thetaAt (n := n) (A := A) b)) ↔ IsStrict n A := by
  constructor
  · intro h i a b
    have hθ : thetaAt (n := n) b (fun j ↦ alpha j (theta a b) b) = thetaAt (n := n) b a := by
      simp only [thetaAt_apply, theta_alpha]
    exact congrFun ((h b).1 hθ) i
  · intro h b
    refine ⟨fun a₁ a₂ ha ↦ funext fun i ↦ ?_, fun c ↦ ⟨fun i ↦ alpha i c b, ?_⟩⟩
    · calc a₁ i = alpha i (theta a₁ b) b := (h i a₁ b).symm
        _ = alpha i (theta a₂ b) b := by simp only [thetaAt_apply] at ha; rw [ha]
        _ = a₂ i := h i a₂ b
    · simp only [thetaAt_apply, theta_alpha]

/-- In any protomodular algebra, `thetaAt b` is surjective for every `b : A`. -/
theorem surjective_thetaAt (b : A) : Function.Surjective (thetaAt (n := n) (A := A) b) :=
  fun c ↦ ⟨fun i ↦ alpha i c b, by simp only [thetaAt_apply, theta_alpha]⟩

end Strict

/-- Every finite `1`-ary protomodular algebra is automatically strict (since `thetaAt b` is a
surjective self-map on a finite set). -/
theorem isStrict_of_finite {A : Type*} [ProtomodularAlgebra 1 A] [Finite A] :
    IsStrict 1 A := by
  refine forall_bijective_thetaAt_iff_isStrict.mp fun b ↦ ?_
  let _ : Finite (Fin 1 → A) := Finite.of_equiv A (Equiv.funUnique (Fin 1) A).symm
  have hsurj : Function.Surjective (thetaAt (n := 1) b) := surjective_thetaAt b
  exact ⟨hsurj.injective_of_finite (Equiv.funUnique (Fin 1) A), hsurj⟩

end ProtomodularAlgebra

/-- A *left semi-loop* is a carrier `A` with `*`, `/`, and `1` satisfying `a / a = 1`,
`(a / b) * b = a`, and `(a * b) / b = a`. -/
class LeftSemiloop (A : Type*) extends Mul A, Div A, One A where
  /-- Dividing any element by itself yields `1`. -/ div_self : ∀ a : A, a / a = 1
  /-- Right multiplication cancels right division: `(a / b) * b = a`. -/
  div_mul_cancel : ∀ a b : A, (a / b) * b = a
  /-- Right division cancels right multiplication: `(a * b) / b = a`. -/
  mul_div_cancel : ∀ a b : A, (a * b) / b = a

attribute [local simp, local grind =] LeftSemiloop.div_self LeftSemiloop.div_mul_cancel
  LeftSemiloop.mul_div_cancel

namespace LeftSemiloop

/-- Two `LeftSemiloop A` structures coincide if their multiplication, division, and unit agree. -/
@[ext] theorem ext {A : Type*} ⦃L₁ L₂ : LeftSemiloop A⦄
    (hmul : L₁.toMul = L₂.toMul) (hdiv : L₁.toDiv = L₂.toDiv) (hone : L₁.toOne = L₂.toOne) :
    L₁ = L₂ := by cases L₁; cases L₂; cases hmul; cases hdiv; cases hone; rfl

section
variable {A : Type*} [LeftSemiloop A]

/-- In any left semi-loop, `1` is a left identity: `1 * a = a`. -/
@[simp, grind =] theorem one_mul (a : A) : (1 : A) * a = a := by rw [← div_self a, div_mul_cancel]

/-- Every left semi-loop `A` carries a canonical `1`-ary protomodular algebra structure. -/
instance toProtomodularAlgebra : ProtomodularAlgebra 1 A where
  theta a b := a 0 * b; alpha _ a b := a / b; const _ := 1
  alpha_self _ a := div_self a; theta_alpha a b := div_mul_cancel a b

/-- Evaluation of `theta` in `LeftSemiloop.toProtomodularAlgebra`. -/
@[simp, grind =] theorem toProtomodularAlgebra_theta (a : Fin 1 → A) (b : A) :
    ProtomodularAlgebra.theta (n := 1) a b = a 0 * b := rfl

/-- Evaluation of `alpha` in `LeftSemiloop.toProtomodularAlgebra`. -/
@[simp, grind =] theorem toProtomodularAlgebra_alpha (i : Fin 1) (a b : A) :
    ProtomodularAlgebra.alpha i a b = a / b := rfl

/-- Evaluation of `const` in `LeftSemiloop.toProtomodularAlgebra`. -/
@[simp, grind =] theorem toProtomodularAlgebra_const (i : Fin 1) :
    ProtomodularAlgebra.const i = (1 : A) := rfl

/-- The `1`-ary protomodular algebra associated with any left semi-loop is strict. -/
theorem isStrict_toProtomodularAlgebra : ProtomodularAlgebra.IsStrict 1 A := by
  intro i a b; fin_cases i; exact mul_div_cancel (a 0) b

end
end LeftSemiloop

namespace ProtomodularAlgebra

/-- Any strict `1`-ary protomodular algebra determines a `LeftSemiloop`. -/
@[expose, instance_reducible]
def toLeftSemiloop {A : Type*} [ProtomodularAlgebra 1 A] (h : IsStrict 1 A) : LeftSemiloop A where
  mul x y := theta (n := 1) (fun _ ↦ x) y
  div x y := alpha (0 : Fin 1) x y; one := const (0 : Fin 1)
  div_self a := alpha_self (0 : Fin 1) a
  div_mul_cancel a b := by
    change theta (n := 1) (fun _ ↦ alpha (0 : Fin 1) a b) b = a
    have hfun : (fun _ : Fin 1 ↦ alpha (0 : Fin 1) a b) = fun i : Fin 1 ↦ alpha i a b := by
      funext i; fin_cases i; rfl
    rw [hfun, theta_alpha]
  mul_div_cancel a b := h (0 : Fin 1) (fun _ ↦ a) b

/-- Multiplication in `ProtomodularAlgebra.toLeftSemiloop` is `theta (fun _ ↦ x) y`. -/
@[simp] theorem toLeftSemiloop_mul {A : Type*} [ProtomodularAlgebra 1 A] (h : IsStrict 1 A)
    (x y : A) : @HMul.hMul A A A (@instHMul A (toLeftSemiloop h).toMul) x y =
      theta (n := 1) (fun _ ↦ x) y := rfl

/-- Division in `ProtomodularAlgebra.toLeftSemiloop` is `alpha 0 x y`. -/
@[simp] theorem toLeftSemiloop_div {A : Type*} [ProtomodularAlgebra 1 A] (h : IsStrict 1 A)
    (x y : A) : @HDiv.hDiv A A A (@instHDiv A (toLeftSemiloop h).toDiv) x y =
      alpha (0 : Fin 1) x y := rfl

/-- Unit in `ProtomodularAlgebra.toLeftSemiloop` is `const 0`. -/
@[simp] theorem toLeftSemiloop_one {A : Type*} [ProtomodularAlgebra 1 A] (h : IsStrict 1 A) :
    @One.one A (toLeftSemiloop h).toOne = const (0 : Fin 1) := rfl

end ProtomodularAlgebra

/-- Bundled equivalence between `LeftSemiloop A` and strict `ProtomodularAlgebra 1 A` on `A`. -/
def leftSemiloopEquivStrictProtomodular1 (A : Type*) :
    LeftSemiloop A ≃
      {inst : ProtomodularAlgebra 1 A // @ProtomodularAlgebra.IsStrict 1 A inst} where
  toFun L := ⟨@LeftSemiloop.toProtomodularAlgebra A L,
    @LeftSemiloop.isStrict_toProtomodularAlgebra A L⟩
  invFun p := @ProtomodularAlgebra.toLeftSemiloop A p.1 p.2
  left_inv L := by cases L; exact LeftSemiloop.ext rfl rfl rfl
  right_inv p := by
    apply Subtype.ext; refine ProtomodularAlgebra.ext ?_ ?_ ?_
    · funext a b; exact congrArg (fun u ↦ p.1.theta u b) (funext fun i ↦ by fin_cases i; rfl)
    · funext i a b; fin_cases i; rfl
    · funext i; fin_cases i; rfl

/-- Forward map of `leftSemiloopEquivStrictProtomodular1`. -/
@[simp] theorem leftSemiloopEquivStrictProtomodular1_apply_coe {A : Type*} (L : LeftSemiloop A) :
    (leftSemiloopEquivStrictProtomodular1 A L).1 = @LeftSemiloop.toProtomodularAlgebra A L := by
  rfl

/-- Inverse map of `leftSemiloopEquivStrictProtomodular1`. -/
@[simp] theorem leftSemiloopEquivStrictProtomodular1_symm_apply {A : Type*}
    (p : {inst : ProtomodularAlgebra 1 A // @ProtomodularAlgebra.IsStrict 1 A inst}) :
    (leftSemiloopEquivStrictProtomodular1 A).symm p =
      @ProtomodularAlgebra.toLeftSemiloop A p.1 p.2 := by rfl

/-- A *right semi-loop* is a carrier `A` with `*`, left division `ldiv`, and `1` satisfying
`ldiv a a = 1`, `b * ldiv b a = a`, and `ldiv b (b * a) = a`. -/
class RightSemiloop (A : Type*) extends Mul A, One A where
  /-- Left division operation `ldiv x y`, solving `x * z = y`. -/ ldiv : A → A → A
  /-- Left division of an element by itself is `1`. -/ ldiv_self : ∀ a : A, ldiv a a = 1
  /-- Left multiplication cancels left division: `b * ldiv b a = a`. -/
  mul_ldiv_cancel : ∀ a b : A, b * ldiv b a = a
  /-- Left division cancels left multiplication: `ldiv b (b * a) = a`. -/
  ldiv_mul_cancel : ∀ a b : A, ldiv b (b * a) = a

attribute [local simp, local grind =] RightSemiloop.ldiv_self RightSemiloop.mul_ldiv_cancel
  RightSemiloop.ldiv_mul_cancel

namespace RightSemiloop

/-- Two `RightSemiloop A` structures coincide if their multiplication, `ldiv`, and unit agree. -/
@[ext] theorem ext {A : Type*} ⦃R₁ R₂ : RightSemiloop A⦄
    (hmul : R₁.toMul = R₂.toMul) (hldiv : R₁.ldiv = R₂.ldiv) (hone : R₁.toOne = R₂.toOne) :
    R₁ = R₂ := by cases R₁; cases R₂; cases hmul; cases hldiv; cases hone; rfl

section
variable {A : Type*} [RightSemiloop A]

/-- In any right semi-loop, `1` is a right identity: `a * 1 = a`. -/
@[simp, grind =] theorem mul_one (a : A) : a * (1 : A) = a := by
  rw [← ldiv_self a, mul_ldiv_cancel]

/-- Every right semi-loop `A` carries a canonical strict `1`-ary protomodular algebra structure
with `theta a b = b * a 0`, `alpha _ a b = ldiv b a`, and `const _ = 1`. -/
instance toProtomodularAlgebra : ProtomodularAlgebra 1 A where
  theta a b := b * a 0; alpha _ a b := ldiv b a; const _ := 1
  alpha_self _ a := ldiv_self a; theta_alpha a b := mul_ldiv_cancel a b

/-- The `1`-ary protomodular algebra associated with any right semi-loop is strict. -/
theorem isStrict_toProtomodularAlgebra : ProtomodularAlgebra.IsStrict 1 A := by
  intro i a b; fin_cases i; exact ldiv_mul_cancel (a 0) b

end
end RightSemiloop

end Papers.arxiv_2103_00278
