module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John R. Doyle, Paul Fili, Trevor Hyde,
   "Dynatomic polynomials, necklace operators, and universal relations for dynamical units",
   arXiv:2108.09333 (v1), https://arxiv.org/abs/2108.09333. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.Congruence.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ScopedNS

/-!
# Composition Rings, Free Composition Rings, and Cyclic Quotient Rings

This module formalizes composition rings, morphisms of composition rings, the free $S$-composition
ring $\mathbb{Z}\{S\}$ on a multiplicative monoid $S$, functoriality and right monoid-endomorphism
evaluations on $\mathbb{Z}\{S\}$, the explicit composition calculation in the free monoid on two
generators, the embedding of the monoid ring $\mathbb{Z}[S]$ into $\mathbb{Z}\{S\}$ as degree-one
elements under $\circ$ (Remark 2.4), and the cyclic quotient composition rings
$\mathbb{Z}_{m,n}\{f\}$ associated to $\langle f : f^{m+n} = f^m \rangle$.

## Main declarations
- `Papers.arxiv_2108_09333.CompositionRing`: typeclass of non-unital commutative rings equipped
  with an associative left-distributive composition operation and a two-sided compositional
  identity.
- `Papers.arxiv_2108_09333.CompositionRingHom`: structure of ring homomorphisms preserving
  composition and the compositional identity.
- `Papers.arxiv_2108_09333.FreeCompositionRing`: the free $S$-composition ring $\mathbb{Z}\{S\}$
  realized on `MvPolynomial S ℤ`, together with generator `[s]`, composition `∘`, functorial lift
  `FreeCompositionRing.map`, right-action extension `FreeCompositionRing.evalAction`, and
  generator associativity `FreeCompositionRing.evalAction_comp_gen`.
- `Papers.arxiv_2108_09333.example_comp_free_monoid`: explicit expansion of $\alpha \circ \beta$
  in the free composition ring on two generators.
- `Papers.arxiv_2108_09333.monoidAlgebraEmbed`: additive injective embedding
  $\mathbb{Z}[S] \hookrightarrow \mathbb{Z}\{S\}$ onto degree-one linear combinations carrying
  $1$ to `compOne` and multiplication to composition $\circ$ (Remark 2.4).
- `Papers.arxiv_2108_09333.cyclicTailCon`, `Papers.arxiv_2108_09333.QuotCyclicMonoid`,
  `Papers.arxiv_2108_09333.QuotCyclicCompRing`,
  `Papers.arxiv_2108_09333.toQuotCyclicCompRing`: the eventual-periodicity congruence
  $f^{m+n} = f^m$ on the free cyclic monoid and the induced composition ring quotient
  $\mathbb{Z}\{f\} \to \mathbb{Z}_{m,n}\{f\}$.
- `Papers.arxiv_2108_09333.CompositionAlgebra`: typeclass of $C$-composition algebras.

## Source correspondence
- Section 2.1 (``, ``): `CompositionRing`,
  `CompositionRingHom`, `FreeCompositionRing`, `FreeCompositionRing.gen`,
  `FreeCompositionRing.comp`, `FreeCompositionRing.map`, `FreeCompositionRing.evalAction`,
  `FreeCompositionRing.evalAction_comp_gen`, `example_comp_free_monoid`, `monoidAlgebraEmbed`,
  `cyclicTailCon`, `QuotCyclicMonoid`, `QuotCyclicCompRing`, `toQuotCyclicCompRing`.
- Section 2.5: `CompositionAlgebra`, `compAct_zero`, `compAct_sub`.
-/

public section

namespace Papers.arxiv_2108_09333

/-- A composition ring is a (potentially non-unital) commutative ring equipped with an associative
composition operation `comp` that distributes on the left over addition and multiplication and
admits a two-sided compositional identity `compOne`. -/
class CompositionRing (C : Type*) extends NonUnitalCommRing C where
  /-- The composition operation on `C`. -/
  comp : C → C → C
  /-- The two-sided compositional identity in `C`. -/
  compOne : C
  /-- Associativity of composition: `(f ∘ g) ∘ h = f ∘ (g ∘ h)`. -/
  comp_assoc : ∀ f g h : C, comp (comp f g) h = comp f (comp g h)
  /-- Left distributivity of composition over addition: `(f + g) ∘ h = (f ∘ h) + (g ∘ h)`. -/
  add_comp : ∀ f g h : C, comp (f + g) h = comp f h + comp g h
  /-- Left distributivity of composition over multiplication:
  `(f * g) ∘ h = (f ∘ h) * (g ∘ h)`. -/
  mul_comp : ∀ f g h : C, comp (f * g) h = comp f h * comp g h
  /-- Left compositional identity law: `compOne ∘ f = f`. -/
  compOne_comp : ∀ f : C, comp compOne f = f
  /-- Right compositional identity law: `f ∘ compOne = f`. -/
  comp_compOne : ∀ f : C, comp f compOne = f

/-- A morphism of composition rings is a non-unital ring homomorphism that preserves composition
and the compositional identity. -/
@[ext]
structure CompositionRingHom (C D : Type*) [CompositionRing C] [CompositionRing D] extends
    C →ₙ+* D where
  /-- Preservation of composition. -/
  map_comp' : ∀ f g : C, toFun (CompositionRing.comp f g) =
    CompositionRing.comp (toFun f) (toFun g)
  /-- Preservation of the compositional identity. -/
  map_compOne' : toFun CompositionRing.compOne = CompositionRing.compOne

namespace CompositionRingHom

variable {C D E : Type*} [CompositionRing C] [CompositionRing D] [CompositionRing E]

/-- Coercion from `CompositionRingHom C D` to underlying functions `C → D`. -/
@[expose, instance_reducible]
def instFunLike : FunLike (CompositionRingHom C D) C D where
  coe φ := φ.toFun
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.ext' h

scoped[Papers.arxiv_2108_09333] attribute [instance] CompositionRingHom.instFunLike

open scoped Papers.arxiv_2108_09333

/-- Evaluation of a composition ring homomorphism preserves composition. -/
@[simp]
lemma map_comp (φ : CompositionRingHom C D) (f g : C) :
    φ (CompositionRing.comp f g) = CompositionRing.comp (φ f) (φ g) :=
  φ.map_comp' f g

/-- Evaluation of a composition ring homomorphism preserves the compositional identity. -/
@[simp]
lemma map_compOne (φ : CompositionRingHom C D) :
    φ CompositionRing.compOne = CompositionRing.compOne :=
  φ.map_compOne'

/-- Evaluation of a composition ring homomorphism preserves addition. -/
@[simp]
lemma map_add (φ : CompositionRingHom C D) (f g : C) : φ (f + g) = φ f + φ g :=
  φ.map_add' f g

/-- Evaluation of a composition ring homomorphism preserves multiplication. -/
@[simp]
lemma map_mul (φ : CompositionRingHom C D) (f g : C) : φ (f * g) = φ f * φ g :=
  φ.map_mul' f g

/-- Evaluation of a composition ring homomorphism preserves zero. -/
@[simp]
lemma map_zero (φ : CompositionRingHom C D) : φ 0 = 0 :=
  φ.map_zero'

/-- Composition of two composition ring homomorphisms. -/
def compHom (ψ : CompositionRingHom D E) (φ : CompositionRingHom C D) :
    CompositionRingHom C E where
  toNonUnitalRingHom := ψ.toNonUnitalRingHom.comp φ.toNonUnitalRingHom
  map_comp' f g := by
    change ψ (φ (CompositionRing.comp f g)) = CompositionRing.comp (ψ (φ f)) (ψ (φ g))
    rw [map_comp, map_comp]
  map_compOne' := by
    change ψ (φ CompositionRing.compOne) = CompositionRing.compOne
    rw [map_compOne, map_compOne]

end CompositionRingHom

open scoped Papers.arxiv_2108_09333

/-- The free `S`-composition ring `ℤ{S}` on a multiplicative monoid `S`, realized as an explicit
wrapper around the integer polynomial ring `MvPolynomial S ℤ` generated by formal symbols `[s]`
for `s ∈ S`. -/
@[ext]
structure FreeCompositionRing (S : Type*) : Type _ where
  /-- Underlying multivariate polynomial over `ℤ` in the formal generators `[s]`. -/
  toMvPolynomial : MvPolynomial S ℤ

namespace FreeCompositionRing

/-- The underlying map `toMvPolynomial` is injective. -/
lemma toMvPolynomial_injective {S : Type*} :
    Function.Injective (toMvPolynomial (S := S)) :=
  fun _ _ h ↦ FreeCompositionRing.ext h

/-- Commutative ring structure on `FreeCompositionRing S` transported from `MvPolynomial S ℤ`. -/
@[expose, instance_reducible]
noncomputable def instCommRing {S : Type*} :
    CommRing (FreeCompositionRing S) :=
  let : Add (FreeCompositionRing S) := ⟨fun x y ↦ ⟨x.toMvPolynomial + y.toMvPolynomial⟩⟩
  let : Mul (FreeCompositionRing S) := ⟨fun x y ↦ ⟨x.toMvPolynomial * y.toMvPolynomial⟩⟩
  let : Zero (FreeCompositionRing S) := ⟨⟨0⟩⟩
  let : One (FreeCompositionRing S) := ⟨⟨1⟩⟩
  let : Neg (FreeCompositionRing S) := ⟨fun x ↦ ⟨-x.toMvPolynomial⟩⟩
  let : Sub (FreeCompositionRing S) := ⟨fun x y ↦ ⟨x.toMvPolynomial - y.toMvPolynomial⟩⟩
  let : SMul ℕ (FreeCompositionRing S) := ⟨fun n x ↦ ⟨n • x.toMvPolynomial⟩⟩
  let : SMul ℤ (FreeCompositionRing S) := ⟨fun n x ↦ ⟨n • x.toMvPolynomial⟩⟩
  let : Pow (FreeCompositionRing S) ℕ := ⟨fun x n ↦ ⟨x.toMvPolynomial ^ n⟩⟩
  let : NatCast (FreeCompositionRing S) := ⟨fun n ↦ ⟨(n : MvPolynomial S ℤ)⟩⟩
  let : IntCast (FreeCompositionRing S) := ⟨fun n ↦ ⟨MvPolynomial.C n⟩⟩
  Function.Injective.commRing toMvPolynomial toMvPolynomial_injective
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

scoped[Papers.arxiv_2108_09333] attribute [instance] FreeCompositionRing.instCommRing

open scoped Papers.arxiv_2108_09333

section API

variable {S : Type*}

@[simp]
lemma toMvPolynomial_mk (p : MvPolynomial S ℤ) :
    (⟨p⟩ : FreeCompositionRing S).toMvPolynomial = p :=
  rfl

@[simp]
lemma mk_toMvPolynomial (f : FreeCompositionRing S) :
    (⟨f.toMvPolynomial⟩ : FreeCompositionRing S) = f :=
  rfl

@[simp]
lemma toMvPolynomial_zero : (0 : FreeCompositionRing S).toMvPolynomial = 0 :=
  rfl

@[simp]
lemma toMvPolynomial_one : (1 : FreeCompositionRing S).toMvPolynomial = 1 :=
  rfl

@[simp]
lemma toMvPolynomial_add (f g : FreeCompositionRing S) :
    (f + g).toMvPolynomial = f.toMvPolynomial + g.toMvPolynomial :=
  rfl

@[simp]
lemma toMvPolynomial_mul (f g : FreeCompositionRing S) :
    (f * g).toMvPolynomial = f.toMvPolynomial * g.toMvPolynomial :=
  rfl

@[simp]
lemma toMvPolynomial_neg (f : FreeCompositionRing S) :
    (-f).toMvPolynomial = -f.toMvPolynomial :=
  rfl

@[simp]
lemma toMvPolynomial_sub (f g : FreeCompositionRing S) :
    (f - g).toMvPolynomial = f.toMvPolynomial - g.toMvPolynomial :=
  rfl

@[simp]
lemma toMvPolynomial_pow (f : FreeCompositionRing S) (n : ℕ) :
    (f ^ n).toMvPolynomial = f.toMvPolynomial ^ n :=
  rfl

@[simp]
lemma toMvPolynomial_nsmul (n : ℕ) (f : FreeCompositionRing S) :
    (n • f).toMvPolynomial = n • f.toMvPolynomial :=
  rfl

@[simp]
lemma toMvPolynomial_zsmul (n : ℤ) (f : FreeCompositionRing S) :
    (n • f).toMvPolynomial = n • f.toMvPolynomial :=
  rfl

@[simp]
lemma toMvPolynomial_natCast (n : ℕ) :
    ((n : FreeCompositionRing S)).toMvPolynomial = (n : MvPolynomial S ℤ) :=
  rfl

@[simp]
lemma toMvPolynomial_intCast (n : ℤ) :
    ((n : FreeCompositionRing S)).toMvPolynomial = (n : MvPolynomial S ℤ) :=
  rfl

/-- Ring isomorphism `FreeCompositionRing S ≃+* MvPolynomial S ℤ` exposing the underlying
multivariate polynomial ring. -/
@[expose]
noncomputable def equivMvPolynomial (S : Type*) :
    FreeCompositionRing S ≃+* MvPolynomial S ℤ where
  toFun := toMvPolynomial
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma equivMvPolynomial_apply (f : FreeCompositionRing S) :
    equivMvPolynomial S f = f.toMvPolynomial :=
  rfl

@[simp]
lemma equivMvPolynomial_symm_apply (p : MvPolynomial S ℤ) :
    (equivMvPolynomial S).symm p = ⟨p⟩ :=
  rfl

/-- Constant element `n ∈ ℤ` embedded into `ℤ{S}`. -/
@[expose]
noncomputable def C (n : ℤ) : FreeCompositionRing S :=
  ⟨MvPolynomial.C n⟩

@[simp]
lemma toMvPolynomial_C (n : ℤ) :
    (C (S := S) n).toMvPolynomial = MvPolynomial.C n :=
  rfl

lemma C_eq_intCast (n : ℤ) :
    (C n : FreeCompositionRing S) = (n : FreeCompositionRing S) :=
  rfl

lemma C_mul (a b : ℤ) : (C (a * b) : FreeCompositionRing S) = C a * C b := by
  ext
  simp

lemma C_add (a b : ℤ) : (C (a + b) : FreeCompositionRing S) = C a + C b := by
  ext
  simp

lemma C_sub (a b : ℤ) : (C (a - b) : FreeCompositionRing S) = C a - C b := by
  ext
  simp

@[simp]
lemma C_zero : (C 0 : FreeCompositionRing S) = 0 := by
  ext
  simp

@[simp]
lemma C_one : (C 1 : FreeCompositionRing S) = 1 := by
  ext
  simp

lemma C_neg (a : ℤ) : (C (-a) : FreeCompositionRing S) = -C a := by
  ext
  simp

lemma smul_eq_C_mul (n : ℤ) (f : FreeCompositionRing S) : n • f = C n * f := by
  ext
  simp [zsmul_eq_mul]

/-- The coefficient map `(S →₀ ℕ) →₀ ℤ` of an element in `ℤ{S}`. -/
@[expose]
noncomputable def coeff (p : FreeCompositionRing S) : (S →₀ ℕ) →₀ ℤ :=
  p.toMvPolynomial.coeff

lemma coeff_def (p : FreeCompositionRing S) : p.coeff = p.toMvPolynomial.coeff :=
  rfl

@[simp]
lemma coeff_zero : (0 : FreeCompositionRing S).coeff = 0 := by
  ext m
  simp [coeff]

lemma coeff_add (p q : FreeCompositionRing S) : (p + q).coeff = p.coeff + q.coeff := by
  ext m
  simp [coeff]

lemma coeff_C_mul (m : S →₀ ℕ) (a : ℤ) (p : FreeCompositionRing S) :
    (C a * p).coeff m = a * p.coeff m :=
  MvPolynomial.coeff_C_mul m a p.toMvPolynomial

/-- Functorial ring homomorphism `ℤ{S} →+* ℤ{T}` induced by a map `f : S → T` on generators. -/
@[expose]
noncomputable def rename {S T : Type*} (f : S → T) :
    FreeCompositionRing S →+* FreeCompositionRing T where
  toFun p := ⟨MvPolynomial.rename f p.toMvPolynomial⟩
  map_one' := by
    ext
    simp
  map_mul' p q := by
    ext
    simp
  map_zero' := by
    ext
    simp
  map_add' p q := by
    ext
    simp

@[simp]
lemma toMvPolynomial_rename {S T : Type*} (f : S → T) (p : FreeCompositionRing S) :
    (rename f p).toMvPolynomial = MvPolynomial.rename f p.toMvPolynomial :=
  rfl

@[simp]
lemma rename_C {S T : Type*} (f : S → T) (n : ℤ) : rename f (C n) = C n := by
  ext
  simp

@[simp]
lemma rename_id (p : FreeCompositionRing S) : rename id p = p := by
  ext
  simp

lemma rename_rename {S T U : Type*} (f : S → T) (g : T → U) (p : FreeCompositionRing S) :
    rename g (rename f p) = rename (g ∘ f) p := by
  ext
  simp [MvPolynomial.rename_rename]

end API

section Operations

variable {S : Type*}

/-- The formal generator `[s] ∈ ℤ{S}` associated to `s ∈ S`. -/
@[expose]
noncomputable def gen (s : S) : FreeCompositionRing S :=
  ⟨MvPolynomial.X s⟩

/-- Definitional unfolding of `FreeCompositionRing.gen`. -/
lemma gen_def (s : S) : gen s = ⟨MvPolynomial.X s⟩ :=
  rfl

@[simp]
lemma toMvPolynomial_gen (s : S) : (gen s).toMvPolynomial = MvPolynomial.X s :=
  rfl

@[simp]
lemma rename_gen {S T : Type*} (f : S → T) (s : S) : rename f (gen s) = gen (f s) := by
  ext
  simp

lemma coeff_gen [DecidableEq S] (s : S) (m : S →₀ ℕ) :
    (gen s).coeff m = if Finsupp.single s 1 = m then 1 else 0 :=
  MvPolynomial.coeff_X s m

/-- Pre-composition `[s] ∘ g` of a generator `[s]` with `g ∈ ℤ{S}`, defined by renaming
each variable `[t]` in `g` to `[s * t]`. -/
@[expose]
noncomputable def genComp [Mul S] (s : S) (g : FreeCompositionRing S) : FreeCompositionRing S :=
  rename (fun t : S ↦ s * t) g

/-- Definitional unfolding of `FreeCompositionRing.genComp`. -/
lemma genComp_def [Mul S] (s : S) (g : FreeCompositionRing S) :
    genComp s g = rename (fun t : S ↦ s * t) g :=
  rfl

/-- Pre-composition `[s] ∘ -` as a unital ring endomorphism of `ℤ{S}`. -/
@[expose]
noncomputable def genCompHom [Mul S] (s : S) : FreeCompositionRing S →+* FreeCompositionRing S :=
  rename (fun t : S ↦ s * t)

@[simp]
lemma genComp_add [Mul S] (s : S) (f g : FreeCompositionRing S) :
    genComp s (f + g) = genComp s f + genComp s g :=
  map_add (rename (fun t : S ↦ s * t)) f g

@[simp]
lemma genComp_mul [Mul S] (s : S) (f g : FreeCompositionRing S) :
    genComp s (f * g) = genComp s f * genComp s g :=
  map_mul (rename (fun t : S ↦ s * t)) f g

@[simp]
lemma genComp_zero [Mul S] (s : S) : genComp s 0 = 0 :=
  map_zero (rename (fun t : S ↦ s * t))

@[simp]
lemma genComp_one [Mul S] (s : S) : genComp s 1 = 1 :=
  map_one (rename (fun t : S ↦ s * t))

@[simp]
lemma genComp_C [Mul S] (s : S) (n : ℤ) : genComp s (C n) = C n :=
  rename_C (fun t : S ↦ s * t) n

@[simp]
lemma genComp_gen [Mul S] (s t : S) : genComp s (gen t) = gen (s * t) :=
  rename_gen (fun u : S ↦ s * u) t

/-- Composition `f ∘ g` on `ℤ{S}`, uniquely determined by left ring-homomorphism properties
in `f` and `[s] ∘ g = genComp s g` on generators. -/
@[expose]
noncomputable def comp [Mul S] (f g : FreeCompositionRing S) : FreeCompositionRing S :=
  MvPolynomial.eval₂ (Int.castRingHom (FreeCompositionRing S)) (fun s : S ↦ genComp s g)
    f.toMvPolynomial

/-- Definitional unfolding of `FreeCompositionRing.comp`. -/
lemma comp_def [Mul S] (f g : FreeCompositionRing S) :
    comp f g = MvPolynomial.eval₂ (Int.castRingHom (FreeCompositionRing S))
      (fun s : S ↦ genComp s g) f.toMvPolynomial :=
  rfl

/-- Left-evaluation `f ↦ f ∘ g` as a unital ring homomorphism `ℤ{S} →+* ℤ{S}`. -/
@[expose]
noncomputable def compRightHom [Mul S] (g : FreeCompositionRing S) :
    FreeCompositionRing S →+* FreeCompositionRing S :=
  (MvPolynomial.eval₂Hom (Int.castRingHom (FreeCompositionRing S))
    (fun s : S ↦ genComp s g)).comp (equivMvPolynomial S).toRingHom

@[simp]
lemma comp_add [Mul S] (f₁ f₂ g : FreeCompositionRing S) :
    comp (f₁ + f₂) g = comp f₁ g + comp f₂ g :=
  MvPolynomial.eval₂_add _ _

@[simp]
lemma comp_mul [Mul S] (f₁ f₂ g : FreeCompositionRing S) :
    comp (f₁ * f₂) g = comp f₁ g * comp f₂ g :=
  MvPolynomial.eval₂_mul _ _

@[simp]
lemma comp_zero [Mul S] (g : FreeCompositionRing S) : comp 0 g = 0 :=
  MvPolynomial.eval₂_zero _ _

@[simp]
lemma comp_one [Mul S] (g : FreeCompositionRing S) : comp 1 g = 1 :=
  MvPolynomial.eval₂_one _ _

lemma comp_C [Mul S] (n : ℤ) (g : FreeCompositionRing S) :
    comp (C n) g = C n := by
  rw [comp_def, toMvPolynomial_C, MvPolynomial.eval₂_C]
  rfl

@[simp]
lemma comp_intCast [Mul S] (n : ℤ) (g : FreeCompositionRing S) :
    comp (n : FreeCompositionRing S) g = n :=
  comp_C n g

@[simp]
lemma gen_comp [Mul S] (s : S) (g : FreeCompositionRing S) :
    comp (gen s) g = genComp s g :=
  MvPolynomial.eval₂_X _ _ s

lemma genComp_comp [Semigroup S] (s : S) (g h : FreeCompositionRing S) :
    genComp s (comp g h) = comp (genComp s g) h := by
  have h1 : genComp s (comp g h) =
      MvPolynomial.eval₂
        ((genCompHom s).comp (Int.castRingHom (FreeCompositionRing S)))
        ((genCompHom s) ∘ fun t : S ↦ genComp t h) g.toMvPolynomial := by
    simpa [genComp_def, genCompHom, comp_def] using
      (MvPolynomial.eval₂_comp_left (genCompHom s)
        (Int.castRingHom (FreeCompositionRing S)) (fun t : S ↦ genComp t h) g.toMvPolynomial)
  have h2 : comp (genComp s g) h =
      MvPolynomial.eval₂ (Int.castRingHom (FreeCompositionRing S))
        (fun t : S ↦ genComp (s * t) h) g.toMvPolynomial := by
    change MvPolynomial.eval₂ (Int.castRingHom (FreeCompositionRing S))
      (fun u : S ↦ genComp u h) (MvPolynomial.rename (fun t : S ↦ s * t) g.toMvPolynomial) = _
    rw [MvPolynomial.eval₂_rename]
    rfl
  have hring : (genCompHom s).comp (Int.castRingHom (FreeCompositionRing S)) =
      Int.castRingHom (FreeCompositionRing S) := by
    ext n
    simp
  rw [h1, hring, h2]
  refine MvPolynomial.eval₂_congr _ _ _ fun {t _} _ _ ↦ ?_
  change rename (fun u : S ↦ s * u) (rename (fun u : S ↦ t * u) h) =
    rename (fun u : S ↦ s * t * u) h
  rw [rename_rename]
  exact congr_arg (fun fn ↦ rename fn h) (funext fun u ↦ (mul_assoc s t u).symm)

lemma comp_assoc [Semigroup S] (f g h : FreeCompositionRing S) :
    comp (comp f g) h = comp f (comp g h) := by
  have hleft : comp (comp f g) h =
      MvPolynomial.eval₂
        ((compRightHom h).comp (Int.castRingHom (FreeCompositionRing S)))
        ((compRightHom h) ∘ fun s : S ↦ genComp s g) f.toMvPolynomial := by
    simpa [compRightHom, comp_def] using
      (MvPolynomial.eval₂_comp_left (compRightHom h)
        (Int.castRingHom (FreeCompositionRing S)) (fun s : S ↦ genComp s g) f.toMvPolynomial)
  have hring : (compRightHom h).comp (Int.castRingHom (FreeCompositionRing S)) =
      Int.castRingHom (FreeCompositionRing S) := by
    ext n
    simp
  rw [hleft, hring, comp_def]
  refine MvPolynomial.eval₂_congr _ _ _ fun {s _} _ _ ↦ ?_
  change comp (genComp s g) h = genComp s (comp g h)
  exact (genComp_comp s g h).symm

lemma one_comp [Monoid S] (g : FreeCompositionRing S) :
    comp (gen (1 : S)) g = g := by
  rw [gen_comp, genComp_def]
  have hid : (fun t : S ↦ (1 : S) * t) = id := by
    ext t
    exact one_mul t
  rw [hid, rename_id]

lemma comp_one_gen [Monoid S] (f : FreeCompositionRing S) :
    comp f (gen (1 : S)) = f := by
  apply toMvPolynomial_injective
  rw [comp_def]
  have h1 : (MvPolynomial.eval₂ (Int.castRingHom (FreeCompositionRing S))
      (fun s : S ↦ genComp s (gen (1 : S))) f.toMvPolynomial).toMvPolynomial =
      MvPolynomial.eval₂
        ((equivMvPolynomial S).toRingHom.comp (Int.castRingHom (FreeCompositionRing S)))
        ((equivMvPolynomial S).toRingHom ∘ fun s : S ↦ genComp s (gen (1 : S)))
        f.toMvPolynomial :=
    MvPolynomial.eval₂_comp_left (equivMvPolynomial S).toRingHom
      (Int.castRingHom (FreeCompositionRing S)) (fun s : S ↦ genComp s (gen (1 : S)))
      f.toMvPolynomial
  have hring : (equivMvPolynomial S).toRingHom.comp (Int.castRingHom (FreeCompositionRing S)) =
      MvPolynomial.C := by
    ext n
    simp
  have hgen : ((equivMvPolynomial S).toRingHom ∘ fun s : S ↦ genComp s (gen (1 : S))) =
      MvPolynomial.X := by
    ext s
    simp [genComp_gen, mul_one]
  rw [h1, hring, hgen, MvPolynomial.eval₂_eta]

/-- Composition ring structure on `FreeCompositionRing S` for a multiplicative monoid `S`. -/
@[expose, instance_reducible]
noncomputable def instCompositionRing [Monoid S] :
    CompositionRing (FreeCompositionRing S) where
  toNonUnitalCommRing := CommRing.toNonUnitalCommRing
  comp := comp
  compOne := gen 1
  comp_assoc := comp_assoc
  add_comp := comp_add
  mul_comp := comp_mul
  compOne_comp := one_comp
  comp_compOne := comp_one_gen

scoped[Papers.arxiv_2108_09333] attribute [instance] FreeCompositionRing.instCompositionRing

open scoped Papers.arxiv_2108_09333

/-- Functorial lift of a monoid homomorphism `σ : S →* T` to a composition ring homomorphism
`ℤ{S} → ℤ{T}`. -/
@[expose]
noncomputable def map {S T : Type*} [Monoid S] [Monoid T] (σ : S →* T) :
    CompositionRingHom (FreeCompositionRing S) (FreeCompositionRing T) where
  toNonUnitalRingHom := (rename σ).toNonUnitalRingHom
  map_comp' f g := by
    change rename σ (comp f g) = comp (rename σ f) (rename σ g)
    have hleft : rename σ (comp f g) =
        MvPolynomial.eval₂
          ((rename σ).comp (Int.castRingHom (FreeCompositionRing S)))
          ((rename σ) ∘ fun s : S ↦ genComp s g) f.toMvPolynomial := by
      simpa [comp_def] using
        (MvPolynomial.eval₂_comp_left (rename σ)
          (Int.castRingHom (FreeCompositionRing S)) (fun s : S ↦ genComp s g) f.toMvPolynomial)
    have hring :
        (rename σ).comp (Int.castRingHom (FreeCompositionRing S)) =
          Int.castRingHom (FreeCompositionRing T) := by
      ext n
      simp
    have hright : comp (rename σ f) (rename σ g) =
        MvPolynomial.eval₂ (Int.castRingHom (FreeCompositionRing T))
          (fun t : T ↦ genComp t (rename σ g)) (MvPolynomial.rename σ f.toMvPolynomial) := rfl
    rw [hleft, hring, hright, MvPolynomial.eval₂_rename]
    refine MvPolynomial.eval₂_congr _ _ _ fun {s _} _ _ ↦ ?_
    change rename σ (rename (fun u : S ↦ s * u) g) =
      rename (fun t : T ↦ σ s * t) (rename σ g)
    rw [rename_rename, rename_rename]
    exact congr_arg (fun fn ↦ rename fn g) (funext fun u ↦ map_mul σ s u)
  map_compOne' := by
    change rename σ (gen 1) = gen 1
    rw [rename_gen, map_one]

lemma map_def {S T : Type*} [Monoid S] [Monoid T] (σ : S →* T) (f : FreeCompositionRing S) :
    map σ f = rename σ f :=
  rfl

@[simp]
lemma map_gen {S T : Type*} [Monoid S] [Monoid T] (σ : S →* T) (s : S) :
    map σ (gen s) = gen (σ s) :=
  rename_gen σ s

@[simp]
lemma map_C {S T : Type*} [Monoid S] [Monoid T] (σ : S →* T) (n : ℤ) :
    map σ (C n) = C n :=
  rename_C σ n

@[simp]
lemma map_id {S : Type*} [Monoid S] (f : FreeCompositionRing S) :
    map (MonoidHom.id S) f = f :=
  rename_id f

lemma map_comp_apply {S T U : Type*} [Monoid S] [Monoid T] [Monoid U]
    (τ : T →* U) (σ : S →* T) (f : FreeCompositionRing S) :
    map (τ.comp σ) f = map τ (map σ f) :=
  (rename_rename σ τ f).symm

/-- Universal ring homomorphism `ℤ{S} →+* R` sending `C n` to `f n` and `[s]` to `g s`. -/
@[expose]
noncomputable def eval₂Hom {R : Type*} [CommRing R] (f : ℤ →+* R) (g : S → R) :
    FreeCompositionRing S →+* R :=
  (MvPolynomial.eval₂Hom f g).comp (equivMvPolynomial S).toRingHom

@[simp]
lemma eval₂Hom_gen {R : Type*} [CommRing R] (f : ℤ →+* R) (g : S → R) (s : S) :
    eval₂Hom f g (gen s) = g s :=
  MvPolynomial.eval₂Hom_X' f g s

@[simp]
lemma eval₂Hom_C {R : Type*} [CommRing R] (f : ℤ →+* R) (g : S → R) (n : ℤ) :
    eval₂Hom f g (C n) = f n :=
  MvPolynomial.eval₂_C f g n

lemma eval₂Hom_rename {R T : Type*} [CommRing R] (f : ℤ →+* R) (g : T → R) (h : S → T)
    (p : FreeCompositionRing S) :
    eval₂Hom f g (rename h p) = eval₂Hom f (g ∘ h) p :=
  MvPolynomial.eval₂_rename f h g p.toMvPolynomial

/-- Given a commutative ring `R` and a family of values `act : S → R`
(such as `s ↦ r ^ s` for a right monoid action by ring endomorphisms), `evalAction act`
evaluates `ℤ{S}` in `R` as a unital ring homomorphism sending `[s]` to `act s`. -/
@[expose]
noncomputable def evalAction {R : Type*} [CommRing R] (act : S → R) :
    FreeCompositionRing S →+* R :=
  eval₂Hom (Int.castRingHom R) act

@[simp]
lemma evalAction_gen {R : Type*} [CommRing R] (act : S → R) (s : S) :
    evalAction act (gen s) = act s :=
  eval₂Hom_gen (Int.castRingHom R) act s

@[simp]
lemma evalAction_C {R : Type*} [CommRing R] (act : S → R) (n : ℤ) :
    evalAction act (C n) = (n : R) := by
  rw [evalAction, eval₂Hom_C, eq_intCast]

lemma evalAction_rename {R T : Type*} [CommRing R] (act : T → R) (f : S → T)
    (p : FreeCompositionRing S) :
    evalAction act (rename f p) = evalAction (act ∘ f) p :=
  eval₂Hom_rename (Int.castRingHom R) act f p

lemma ringHom_comp_evalAction {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (act : S → R) (p : FreeCompositionRing S) :
    φ (evalAction act p) = evalAction (φ ∘ act) p := by
  change φ (MvPolynomial.eval₂ (Int.castRingHom R) act p.toMvPolynomial) =
    MvPolynomial.eval₂ (Int.castRingHom R') (φ ∘ act) p.toMvPolynomial
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  ext n
  simp

/-- Generator mixed associativity for `evalAction`: evaluating `(act · r)` on `[s] ∘ g`
agrees with evaluating `(act · (act s r))` on `g`. (Note that mixed associativity holds
for generators `[s]`, whereas for general sums/products `f ∈ ℤ{S}` the two sides differ when
`2 • r ^ 2 ≠ 0`.) -/
lemma evalAction_comp_gen {R : Type*} [CommRing R] [Monoid S]
    (act : S → R →+* R) (hmul : ∀ s t : S, ∀ r : R, act t (act s r) = act (s * t) r)
    (r : R) (s : S) (g : FreeCompositionRing S) :
    evalAction (fun u ↦ act u r) (genComp s g) =
      evalAction (fun t ↦ act t (act s r)) g := by
  rw [genComp_def, evalAction_rename]
  refine MvPolynomial.eval₂_congr _ _ _ fun {t _} _ _ ↦ ?_
  exact (hmul s t r).symm

end Operations

end FreeCompositionRing

open scoped Papers.arxiv_2108_09333

/-- Explicit expansion in the free composition ring `ℤ{S}` on a monoid `S` with generators `f, g`:
for `α = 3[f^2][f] + 2[1][g]` and `β = [f][g] + [f*g]`,
`α ∘ β = 3([f^3][f^2*g] + [f^3*g])([f^2][f*g] + [f^2*g]) + 2([f][g] + [f*g])([g*f][g^2] + [g*f*g])`.
-/
theorem example_comp_free_monoid {S : Type*} [Monoid S] (f g : S) :
    let α : FreeCompositionRing S :=
      3 * FreeCompositionRing.gen (f ^ 2) * FreeCompositionRing.gen f +
        2 * FreeCompositionRing.gen 1 * FreeCompositionRing.gen g
    let β : FreeCompositionRing S :=
      FreeCompositionRing.gen f * FreeCompositionRing.gen g + FreeCompositionRing.gen (f * g)
    CompositionRing.comp α β =
      3 * (FreeCompositionRing.gen (f ^ 3) * FreeCompositionRing.gen (f ^ 2 * g) +
          FreeCompositionRing.gen (f ^ 3 * g)) *
        (FreeCompositionRing.gen (f ^ 2) * FreeCompositionRing.gen (f * g) +
          FreeCompositionRing.gen (f ^ 2 * g)) +
      2 * (FreeCompositionRing.gen f * FreeCompositionRing.gen g +
          FreeCompositionRing.gen (f * g)) *
        (FreeCompositionRing.gen (g * f) * FreeCompositionRing.gen (g ^ 2) +
          FreeCompositionRing.gen (g * f * g)) := by
  dsimp only [CompositionRing.comp]
  rw [FreeCompositionRing.comp_add,
    FreeCompositionRing.comp_mul, FreeCompositionRing.comp_mul,
    FreeCompositionRing.comp_mul, FreeCompositionRing.comp_mul,
    FreeCompositionRing.gen_comp, FreeCompositionRing.gen_comp,
    FreeCompositionRing.gen_comp, FreeCompositionRing.gen_comp,
    show (3 : FreeCompositionRing S) = FreeCompositionRing.C 3 from by
      rw [FreeCompositionRing.C_eq_intCast]; norm_num,
    show (2 : FreeCompositionRing S) = FreeCompositionRing.C 2 from by
      rw [FreeCompositionRing.C_eq_intCast]; norm_num,
    FreeCompositionRing.comp_C, FreeCompositionRing.comp_C]
  simp only [FreeCompositionRing.genComp_add, FreeCompositionRing.genComp_mul,
    FreeCompositionRing.genComp_gen, one_mul, ← mul_assoc, ← pow_succ, ← pow_two,
    Nat.reduceAdd]

/-- Remark 2.4: the additive embedding `ℤ[S] →+ ℤ{S}` sending `[s]` to `gen s` maps the monoid
ring `ℤ[S]` onto the linear combinations of degree-one elements in `ℤ{S}`, carrying `1` to
`compOne` and monoid-ring multiplication to composition `∘`. -/
@[expose]
noncomputable def monoidAlgebraEmbed (S : Type*) :
    MonoidAlgebra ℤ S →+ FreeCompositionRing S :=
  MonoidAlgebra.liftNC (Int.castRingHom (FreeCompositionRing S)).toAddMonoidHom
    FreeCompositionRing.gen

@[simp]
lemma monoidAlgebraEmbed_single {S : Type*} (s : S) (a : ℤ) :
    monoidAlgebraEmbed S (MonoidAlgebra.single s a) =
      FreeCompositionRing.C a * FreeCompositionRing.gen s := by
  simp only [monoidAlgebraEmbed, MonoidAlgebra.liftNC_single, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, eq_intCast, FreeCompositionRing.C_eq_intCast]

@[simp]
lemma monoidAlgebraEmbed_one {S : Type*} [Monoid S] :
    monoidAlgebraEmbed S 1 = CompositionRing.compOne := by
  rw [MonoidAlgebra.one_def, monoidAlgebraEmbed_single, FreeCompositionRing.C_one, one_mul]
  rfl

private lemma genComp_C_mul_gen {S : Type*} [Mul S] (s : S) (a : ℤ)
    (g : FreeCompositionRing S) :
    FreeCompositionRing.comp (FreeCompositionRing.C a * FreeCompositionRing.gen s) g =
      FreeCompositionRing.C a * FreeCompositionRing.genComp s g := by
  rw [FreeCompositionRing.comp_mul, FreeCompositionRing.comp_C, FreeCompositionRing.gen_comp]

lemma monoidAlgebraEmbed_mul {S : Type*} [Monoid S] (α β : MonoidAlgebra ℤ S) :
    monoidAlgebraEmbed S (α * β) =
      CompositionRing.comp (monoidAlgebraEmbed S α) (monoidAlgebraEmbed S β) := by
  change monoidAlgebraEmbed S (α * β) =
    FreeCompositionRing.comp (monoidAlgebraEmbed S α) (monoidAlgebraEmbed S β)
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    rw [add_mul, map_add, map_add, FreeCompositionRing.comp_add, hx₁, hx₂]
  | single s r =>
    induction β using MonoidAlgebra.induction_linear with
    | zero =>
      rw [mul_zero, map_zero, monoidAlgebraEmbed_single, genComp_C_mul_gen,
        FreeCompositionRing.genComp_zero, mul_zero]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [mul_add, map_add, map_add, monoidAlgebraEmbed_single, genComp_C_mul_gen,
        FreeCompositionRing.genComp_add, mul_add, ← genComp_C_mul_gen, ← genComp_C_mul_gen,
        ← monoidAlgebraEmbed_single, hy₁, hy₂]
    | single t q =>
      rw [MonoidAlgebra.single_mul_single, monoidAlgebraEmbed_single,
        monoidAlgebraEmbed_single, monoidAlgebraEmbed_single, genComp_C_mul_gen,
        FreeCompositionRing.genComp_mul, FreeCompositionRing.genComp_gen,
        FreeCompositionRing.genComp_C, ← mul_assoc, ← FreeCompositionRing.C_mul]

lemma monoidAlgebraEmbed_coeff {S : Type*} (α : MonoidAlgebra ℤ S) (s : S) :
    (monoidAlgebraEmbed S α).coeff (Finsupp.single s 1) = α.coeff s := by
  classical
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, FreeCompositionRing.coeff_add, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hx₁, hx₂]
  | single t r =>
    rw [monoidAlgebraEmbed_single, FreeCompositionRing.coeff_C_mul,
      FreeCompositionRing.coeff_gen, MonoidAlgebra.coeff_single]
    by_cases h : t = s
    · subst h; simp
    · simp [Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0), h, Ne.symm h]

lemma monoidAlgebraEmbed_injective (S : Type*) :
    Function.Injective (monoidAlgebraEmbed S) := by
  intro α β h
  apply MonoidAlgebra.ext
  ext s
  have h1 := congr_arg (fun p : FreeCompositionRing S ↦ p.coeff (Finsupp.single s 1)) h
  rwa [monoidAlgebraEmbed_coeff, monoidAlgebraEmbed_coeff] at h1

/-! ### Cyclic quotient monoids and composition rings `ℤ_{m,n}{f}` -/

/-- Canonical normal-form reduction on `ℕ` modulo the eventual-periodicity relation `m + n = m`
(for `n ≥ 1`): integers `< m` remain unchanged while integers `≥ m` wrap modulo `n` into
`[m, m + n)`. -/
@[expose]
def reduceCyclicTail (m n a : ℕ) : ℕ :=
  if a < m then a else m + (a - m) % n

lemma reduceCyclicTail_def (m n a : ℕ) :
    reduceCyclicTail m n a = if a < m then a else m + (a - m) % n :=
  rfl

lemma reduceCyclicTail_lt {m n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    reduceCyclicTail m n a < m + n := by
  unfold reduceCyclicTail
  split_ifs with h
  · omega
  · have hmod := Nat.mod_lt (a - m) (by omega : 0 < n)
    omega

lemma reduceCyclicTail_idempotent {m n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    reduceCyclicTail m n (reduceCyclicTail m n a) = reduceCyclicTail m n a := by
  unfold reduceCyclicTail
  split_ifs with h1 h2
  · rfl
  · omega
  · have hmod := Nat.mod_lt (a - m) (by omega : 0 < n)
    simp only [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hmod]

/-- Equivalence relation on `ℕ` identifying `a` and `b` iff `a = b` or both `a, b ≥ m` with
`a ≡ b [MOD n]`. -/
@[expose]
def cyclicTailRel (m n a b : ℕ) : Prop :=
  a = b ∨ (m ≤ a ∧ m ≤ b ∧ a ≡ b [MOD n])

lemma cyclicTailRel_iff_reduce_eq {m n : ℕ} (a b : ℕ) :
    cyclicTailRel m n a b ↔ reduceCyclicTail m n a = reduceCyclicTail m n b := by
  unfold cyclicTailRel reduceCyclicTail
  split_ifs with ha hb hb
  · constructor
    · rintro (rfl | ⟨h1, _, _⟩)
      · rfl
      · omega
    · intro h
      exact Or.inl h
  · constructor
    · rintro (rfl | ⟨h1, _, _⟩) <;> omega
    · intro h
      omega
  · constructor
    · rintro (rfl | ⟨_, h2, _⟩) <;> omega
    · intro h
      omega
  · push Not at ha hb
    have hsub : (a - m) % n = (b - m) % n ↔ a ≡ b [MOD n] := by
      have hiff : (a - m) + m ≡ (b - m) + m [MOD n] ↔ a - m ≡ b - m [MOD n] :=
        Nat.ModEq.add_iff_right rfl
      rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at hiff
      exact hiff.symm
    constructor
    · rintro (rfl | ⟨_, _, hmod⟩)
      · rfl
      · congr 1
        exact hsub.mpr hmod
    · intro h
      have h' : (a - m) % n = (b - m) % n := by omega
      exact Or.inr ⟨ha, hb, hsub.mp h'⟩

/-- The multiplicative congruence on `Multiplicative ℕ` (the free cyclic monoid `⟨f⟩`) generated
by `f ^ (m + n) = f ^ m`. -/
@[expose]
def cyclicTailCon (m n : ℕ) : Con (Multiplicative ℕ) where
  r x y := cyclicTailRel m n (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (h | ⟨ha, hb, hmod⟩)
        · exact Or.inl h.symm
        · exact Or.inr ⟨hb, ha, hmod.symm⟩
      trans := by
        rintro x y z (h1 | ⟨ha, hb, hab⟩) (h2 | ⟨hb', hc, hbc⟩)
        · exact Or.inl (h1.trans h2)
        · exact Or.inr ⟨h1 ▸ hb', hc, h1 ▸ hbc⟩
        · exact Or.inr ⟨ha, h2 ▸ hb, h2 ▸ hab⟩
        · exact Or.inr ⟨ha, hc, hab.trans hbc⟩ }
  mul' := by
    rintro x₁ x₂ y₁ y₂ (hx | ⟨ha₁, ha₂, ha⟩) (hy | ⟨hb₁, hb₂, hb⟩)
    · exact Or.inl (by simp [hx, hy])
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · simp only [toAdd_mul]
        omega
      · simp only [toAdd_mul]
        omega
      · simp only [toAdd_mul, hx]
        exact Nat.ModEq.add_left _ hb
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · simp only [toAdd_mul]
        omega
      · simp only [toAdd_mul]
        omega
      · simp only [toAdd_mul, hy]
        exact Nat.ModEq.add_right _ ha
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · simp only [toAdd_mul]
        omega
      · simp only [toAdd_mul]
        omega
      · simp only [toAdd_mul]
        exact ha.add hb

lemma cyclicTailCon_apply (m n : ℕ) (x y : Multiplicative ℕ) :
    cyclicTailCon m n x y ↔ cyclicTailRel m n (Multiplicative.toAdd x) (Multiplicative.toAdd y) :=
  Iff.rfl

lemma cyclicTailCon_pow_add_eq (m n : ℕ) :
    cyclicTailCon m n (Multiplicative.ofAdd (m + n)) (Multiplicative.ofAdd m) := by
  rw [cyclicTailCon_apply]
  refine Or.inr ⟨Nat.le_add_right m n, le_rfl, ?_⟩
  simp only [toAdd_ofAdd]
  exact Nat.modEq_iff_dvd.mpr ⟨-1, by omega⟩

/-- The quotient cyclic monoid `⟨f : f ^ (m + n) = f ^ m⟩`. -/
abbrev QuotCyclicMonoid (m n : ℕ) : Type :=
  (cyclicTailCon m n).Quotient

/-- The quotient monoid homomorphism from the free cyclic monoid `Multiplicative ℕ` to
`QuotCyclicMonoid m n`. -/
@[expose]
def toQuotCyclicMonoid (m n : ℕ) : Multiplicative ℕ →* QuotCyclicMonoid m n :=
  (cyclicTailCon m n).mk'

lemma toQuotCyclicMonoid_pow_add_eq (m n : ℕ) :
    toQuotCyclicMonoid m n (Multiplicative.ofAdd (m + n)) =
      toQuotCyclicMonoid m n (Multiplicative.ofAdd m) :=
  (cyclicTailCon m n).eq.mpr (cyclicTailCon_pow_add_eq m n)

/-- The quotient composition ring `ℤ_{m,n}{f} := ℤ{⟨f : f^{m+n} = f^m⟩}`. -/
abbrev QuotCyclicCompRing (m n : ℕ) : Type :=
  FreeCompositionRing (QuotCyclicMonoid m n)

/-- The canonical quotient composition ring homomorphism `ℤ{f} → ℤ_{m,n}{f}`. -/
@[expose]
noncomputable def toQuotCyclicCompRing (m n : ℕ) :
    CompositionRingHom (FreeCompositionRing (Multiplicative ℕ)) (QuotCyclicCompRing m n) :=
  FreeCompositionRing.map (toQuotCyclicMonoid m n)

/-- Congruence `α ≡ β mod ℤ_{m,n}{f}` in the free cyclic composition ring `ℤ{f}`. -/
@[expose]
def QuotCompEq (m n : ℕ) (α β : FreeCompositionRing (Multiplicative ℕ)) : Prop :=
  toQuotCyclicCompRing m n α = toQuotCyclicCompRing m n β

/-- Definitional unfolding of `QuotCompEq`. -/
lemma quotCompEq_def (m n : ℕ) (α β : FreeCompositionRing (Multiplicative ℕ)) :
    QuotCompEq m n α β ↔ toQuotCyclicCompRing m n α = toQuotCyclicCompRing m n β :=
  Iff.rfl

/-- A `C`-composition algebra is a commutative ring `R` equipped with a right action
`compAct : R → C → R` satisfying mixed associativity, additivity and multiplicativity in `C`,
and preservation of the compositional identity `compOne` (Definition 2.17). -/
class CompositionAlgebra (C : Type*) [CompositionRing C] (R : Type*) [CommRing R] where
  /-- The composition action `r ∘ g` of `C` on `R`. -/
  compAct : R → C → R
  /-- Composition associativity: `r ∘ (g ∘ h) = (r ∘ g) ∘ h` (Definition 2.17(1)). -/
  compAct_comp : ∀ (r : R) (g h : C),
    compAct r (CompositionRing.comp g h) = compAct (compAct r g) h
  /-- Right additivity in the composition-ring argument: `r ∘ (g + h) = (r ∘ g) + (r ∘ h)`. -/
  compAct_add : ∀ (r : R) (g h : C), compAct r (g + h) = compAct r g + compAct r h
  /-- Right multiplicativity in the composition-ring argument: `r ∘ (g * h) = (r ∘ g) * (r ∘ h)`. -/
  compAct_mul : ∀ (r : R) (g h : C), compAct r (g * h) = compAct r g * compAct r h
  /-- Identity law: `r ∘ compOne = r`. -/
  compAct_compOne : ∀ r : R, compAct r CompositionRing.compOne = r

@[simp]
lemma compAct_zero (C : Type*) {R : Type*} [CompositionRing C] [CommRing R] [CompositionAlgebra C R]
    (r : R) : CompositionAlgebra.compAct r (0 : C) = 0 := by
  have h := CompositionAlgebra.compAct_add r (0 : C) 0
  rw [add_zero] at h
  calc CompositionAlgebra.compAct r (0 : C)
      = CompositionAlgebra.compAct r (0 : C) + CompositionAlgebra.compAct r (0 : C) -
          CompositionAlgebra.compAct r (0 : C) := (add_sub_cancel_right _ _).symm
    _ = 0 := by rw [← h, sub_self]

@[simp]
lemma compAct_sub (C : Type*) {R : Type*} [CompositionRing C] [CommRing R] [CompositionAlgebra C R]
    (r : R) (g h : C) :
    CompositionAlgebra.compAct r (g - h) =
      CompositionAlgebra.compAct r g - CompositionAlgebra.compAct r h := by
  apply eq_sub_of_add_eq
  rw [← CompositionAlgebra.compAct_add, sub_add_cancel]

example : ∃ (instC : CompositionRing (Fin 2 → ZMod 2)),
    Nonempty (@CompositionAlgebra (Fin 2 → ZMod 2) instC (Fin 2 → ZMod 2) inferInstance) := by
  have hz2 : ∀ x : ZMod 2, x * x = x := by decide
  have hsq : ∀ h : Fin 2 → ZMod 2, h * h = h := fun h ↦ by
    ext i
    exact hz2 (h i)
  let instC : CompositionRing (Fin 2 → ZMod 2) :=
    { toNonUnitalCommRing := CommRing.toNonUnitalCommRing
      comp := (· * ·)
      compOne := 1
      comp_assoc := fun f g h ↦ mul_assoc f g h
      add_comp := fun f g h ↦ add_mul f g h
      mul_comp := fun f g h ↦ by rw [mul_mul_mul_comm, hsq h]
      compOne_comp := fun f ↦ one_mul f
      comp_compOne := fun f ↦ mul_one f }
  refine ⟨instC, ⟨@CompositionAlgebra.mk (Fin 2 → ZMod 2) instC (Fin 2 → ZMod 2) inferInstance
    (· * ·) (fun r g h ↦ (mul_assoc r g h).symm) (fun r g h ↦ mul_add r g h)
    (fun r g h ↦ by
      change r * (g * h) = (r * g) * (r * h)
      calc r * (g * h) = (r * r) * (g * h) := by rw [hsq r]
        _ = (r * g) * (r * h) := mul_mul_mul_comm r r g h)
    (fun r ↦ mul_one r)⟩⟩

end Papers.arxiv_2108_09333
