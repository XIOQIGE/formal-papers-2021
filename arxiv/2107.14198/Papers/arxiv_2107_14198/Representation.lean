module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Busaniche, Nikolaos Galatos, and
   Miguel Andrés Marcos, "Twist structures and Nelson conuclei", arXiv:2107.14198 (v1),
   https://arxiv.org/abs/2107.14198. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Papers.arxiv_2107_14198.Defs

/-!
# Twist-Representation and Categorical Adjunction for Nelson Conucleus Algebras

This module formalizes Section 3.2 of Manuela Busaniche, Nikolaos Galatos, and Miguel Andrés
Marcos, *Twist structures and Nelson conuclei* (`arXiv:2107.14198v1`), under standard Lean axioms:
categories $\mathcal{RL}_{\mathrm{cy}}$ (`CyclicRLObj`) and $\mathcal{NCA}$ (`NCAObj`), the twist
and conucleus-image functors (`twistFunctor`, `conucleusFunctor`), the isomorphism $\psi$ and
$\mathbf{R}\mathbf{T} \cong \mathbf{1}$ (`psiEquiv`, `conucleusTwistNatIso`), twist-products and
the representation theorem (`TwistProduct`, `ncaPhi`, `ncaPhi_injective`, `ncaEquivTwistProduct`),
the four-element subalgebra $\mathrm{Tw}(\mathbf{G}_3, 0) \setminus \{(0, 0)\}$ witnessing
non-surjectivity (`godelSubTwistProduct`, `not_surjective_ncaPhi_godelSubTwistProduct`), and the
categorical adjunction $\mathbf{R} \dashv \mathbf{T}$ (`conucleusTwistAdjunction`,
`not_isIso_phiNatTrans`).

## Main declarations

- `Papers.arxiv_2107_14198.CyclicRLHom`, `Papers.arxiv_2107_14198.CyclicRLEquiv`,
  `Papers.arxiv_2107_14198.CyclicRLObj`, `Papers.arxiv_2107_14198.NCAObj`.
- `Papers.arxiv_2107_14198.twistFunctor`, `Papers.arxiv_2107_14198.conucleusFunctor`,
  `Papers.arxiv_2107_14198.psiEquiv`, `Papers.arxiv_2107_14198.conucleusTwistNatIso`.
- `Papers.arxiv_2107_14198.TwistProduct`, `Papers.arxiv_2107_14198.ncaPhi`,
  `Papers.arxiv_2107_14198.ncaPhi_injective`, `Papers.arxiv_2107_14198.ncaTwistProduct`,
  `Papers.arxiv_2107_14198.ncaEquivTwistProduct`,
  `Papers.arxiv_2107_14198.godelSubTwistProduct`.
- `Papers.arxiv_2107_14198.phiNatTrans`, `Papers.arxiv_2107_14198.conucleusTwistAdjunction`,
  `Papers.arxiv_2107_14198.not_isIso_phiNatTrans`.

## Source correspondence

From `main.tex` (`arXiv:2107.14198v1`, Section 3.2):
- Categories $\mathcal{RL}_{\mathrm{cy}}, \mathcal{NCA}$ and functors $\mathbf{T}, \mathbf{R}$
  (`main.tex:1524-1540`): `CyclicRLHom`, `CyclicRLEquiv`, `CyclicRLObj`, `NCAObj`, `twistFunctor`,
  `conucleusFunctor`.
- Theorem 16 (`main.tex:1549-1568`): `psiEquiv`, `psiInvNatTrans`, `conucleusTwistNatIso`.
- Definition 17 (`main.tex:1573`), Theorem 18 (`main.tex:1579-1614`), and counterexample
  (`main.tex:1616`): `TwistProduct`, `ncaPhi`, `ncaPhi_injective`, `ncaTwistProduct`,
  `ncaEquivTwistProduct`, `godelSubTwistProduct`, `not_surjective_ncaPhi_godelSubTwistProduct`.
- Theorem 19 (`main.tex:1620-1648`): `phiNatTrans`, `conucleusTwistAdjunction`,
  `conucleusTwistAdjunction_unit`, `conucleusTwistAdjunction_counit`, `not_isIso_phiNatTrans`.
-/

public section

namespace Papers.arxiv_2107_14198

open Order ResiduatedLattice CategoryTheory
open NelsonConucleusAlgebra (conucleus Image invOneImage val_invOneImage isCyclicElement_invOneImage
  conucleus_idem conucleus_sup conucleus_inf conucleus_mul conucleus_one conucleus_mono
  conucleus_wldiv conucleus_wrdiv conucleus_ldiv_left rdiv_eq_wrdiv_inf_wldiv)
open InvolutiveResiduatedLattice (inv_inv inv_sup inv_inf ldiv_eq_inv_mul rdiv_eq_inv_mul
  inv_eq_ldiv_inv_one)

universe u

/-! ### 1. Morphisms and the Category $\mathcal{RL}_{\mathrm{cy}}$ -/

/-- Morphism in $\mathcal{RL}_{\mathrm{cy}}$ between pointed residuated lattices $(L, i)$ and
$(M, j)$, preserving all residuated lattice operations and the distinguished constant. -/
structure CyclicRLHom (L M : Type*) [ResiduatedLattice L] [ResiduatedLattice M] (i : L) (j : M)
    extends ResiduatedLatticeHom L M where
  /-- Preservation of the distinguished cyclic constant: $f(i) = j$. -/
  map_cyclic' : toFun i = j

namespace CyclicRLHom
variable {L M N : Type*} [ResiduatedLattice L] [ResiduatedLattice M] [ResiduatedLattice N]
  {i : L} {j : M} {k : N}

/-- `FunLike` instance on `CyclicRLHom L M i j`. -/
instance instFunLike : FunLike (CyclicRLHom L M i j) L M where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact ResiduatedLatticeHom.ext (congrFun h)

@[ext] theorem ext {f g : CyclicRLHom L M i j} (h : ∀ x : L, f x = g x) : f = g :=
  DFunLike.ext f g h

section MapSimp
variable (f : CyclicRLHom L M i j)
@[simp, grind =] lemma toResiduatedLatticeHom_apply (x : L) :
    f.toResiduatedLatticeHom x = f x := by rfl
@[simp, grind =] theorem map_sup (x y : L) : f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y
@[simp, grind =] theorem map_inf (x y : L) : f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y
@[simp, grind =] theorem map_mul (x y : L) : f (x * y) = f x * f y := f.map_mul' x y
@[simp, grind =] theorem map_one : f 1 = 1 := f.map_one'
@[simp, grind =] theorem map_ldiv (x y : L) : f (ldiv x y) = ldiv (f x) (f y) := f.map_ldiv' x y
@[simp, grind =] theorem map_rdiv (x y : L) : f (rdiv x y) = rdiv (f x) (f y) := f.map_rdiv' x y
@[simp, grind =] theorem map_cyclic : f i = j := f.map_cyclic'

/-- Every `CyclicRLHom` is monotone. -/
theorem monotone : Monotone f :=
  fun x y hxy ↦ sup_eq_right.mp (by rw [← f.map_sup, sup_eq_right.mpr hxy])
end MapSimp

variable (L i) in
/-- Identity morphism on $(L, i)$ in $\mathcal{RL}_{\mathrm{cy}}$. -/
protected def id : CyclicRLHom L L i i := { ResiduatedLatticeHom.id L with map_cyclic' := rfl }

@[simp, grind =] theorem id_apply (x : L) : CyclicRLHom.id L i x = x := by rfl

/-- Composition of morphisms in $\mathcal{RL}_{\mathrm{cy}}$. -/
def comp (g : CyclicRLHom M N j k) (f : CyclicRLHom L M i j) : CyclicRLHom L N i k :=
  { g.toResiduatedLatticeHom.comp f.toResiduatedLatticeHom with
    map_cyclic' := by change g (f i) = k; rw [f.map_cyclic, g.map_cyclic] }

@[simp, grind =] theorem comp_apply (g : CyclicRLHom M N j k) (f : CyclicRLHom L M i j) (x : L) :
    g.comp f x = g (f x) := by rfl
@[simp] theorem comp_id (f : CyclicRLHom L M i j) : f.comp (CyclicRLHom.id L i) = f :=
  ext fun _ ↦ by simp
@[simp] theorem id_comp (f : CyclicRLHom L M i j) : (CyclicRLHom.id M j).comp f = f :=
  ext fun _ ↦ by simp
end CyclicRLHom

/-- Isomorphism in $\mathcal{RL}_{\mathrm{cy}}$ between $(L, i)$ and $(M, j)$. -/
structure CyclicRLEquiv (L M : Type*) [ResiduatedLattice L] [ResiduatedLattice M] (i : L) (j : M)
    extends ResiduatedLatticeEquiv L M where
  /-- Preservation of the distinguished cyclic constant: $e(i) = j$. -/
  map_cyclic' : toFun i = j

namespace CyclicRLEquiv
variable {L M N : Type*} [ResiduatedLattice L] [ResiduatedLattice M] [ResiduatedLattice N]
  {i : L} {j : M} {k : N}

/-- `EquivLike` instance on `CyclicRLEquiv L M i j`. -/
instance instEquivLike : EquivLike (CyclicRLEquiv L M i j) L M where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact ResiduatedLatticeEquiv.ext (congrFun h₁)

@[ext] theorem ext {e₁ e₂ : CyclicRLEquiv L M i j} (h : ∀ x : L, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

section MapSimp
variable (e : CyclicRLEquiv L M i j)
/-- Underlying `CyclicRLHom` of a `CyclicRLEquiv`. -/
def toCyclicRLHom : CyclicRLHom L M i j :=
  { e.toResiduatedLatticeEquiv.toResiduatedLatticeHom with map_cyclic' := e.map_cyclic' }

@[simp, grind =] lemma toCyclicRLHom_apply (x : L) : e.toCyclicRLHom x = e x := by rfl
@[simp, grind =] theorem map_sup (x y : L) : e (x ⊔ y) = e x ⊔ e y := e.map_sup' x y
@[simp, grind =] theorem map_inf (x y : L) : e (x ⊓ y) = e x ⊓ e y := e.map_inf' x y
@[simp, grind =] theorem map_mul (x y : L) : e (x * y) = e x * e y := e.map_mul' x y
@[simp, grind =] theorem map_one : e 1 = 1 := e.map_one'
@[simp, grind =] theorem map_ldiv (x y : L) : e (ldiv x y) = ldiv (e x) (e y) := e.map_ldiv' x y
@[simp, grind =] theorem map_rdiv (x y : L) : e (rdiv x y) = rdiv (e x) (e y) := e.map_rdiv' x y
@[simp, grind =] theorem map_cyclic : e i = j := e.map_cyclic'
end MapSimp

variable (L i) in
/-- Reflexive isomorphism on $(L, i)$ in $\mathcal{RL}_{\mathrm{cy}}$. -/
def refl : CyclicRLEquiv L L i i := { ResiduatedLatticeEquiv.refl L with map_cyclic' := rfl }

/-- Inverse isomorphism in $\mathcal{RL}_{\mathrm{cy}}$. -/
def symm (e : CyclicRLEquiv L M i j) : CyclicRLEquiv M L j i :=
  have hr : ∀ y : M, e (e.toResiduatedLatticeEquiv.symm y) = y := e.right_inv
  { e.toResiduatedLatticeEquiv.symm with
    map_cyclic' := EquivLike.injective e <| by
      change e (e.toResiduatedLatticeEquiv.symm j) = e i; rw [hr, e.map_cyclic] }

@[simp, grind =] theorem symm_apply_apply (e : CyclicRLEquiv L M i j) (x : L) :
    e.symm (e x) = x := e.left_inv x
@[simp, grind =] theorem apply_symm_apply (e : CyclicRLEquiv L M i j) (y : M) :
    e (e.symm y) = y := e.right_inv y

/-- Transitive composition of isomorphisms in $\mathcal{RL}_{\mathrm{cy}}$. -/
def trans (e₁ : CyclicRLEquiv L M i j) (e₂ : CyclicRLEquiv M N j k) : CyclicRLEquiv L N i k :=
  { e₁.toResiduatedLatticeEquiv.trans e₂.toResiduatedLatticeEquiv with
    map_cyclic' := by change e₂ (e₁ i) = k; rw [e₁.map_cyclic, e₂.map_cyclic] }
end CyclicRLEquiv

/-- Bundled object $(\mathbf{L}, \imath)$ of the category $\mathcal{RL}_{\mathrm{cy}}$. -/
structure CyclicRLObj where
  /-- Underlying residuated lattice carrier. -/
  carrier : Type u
  /-- Residuated lattice instance on `carrier`. -/
  [instResiduatedLattice : ResiduatedLattice carrier]
  /-- Distinguished cyclic element $\imath \in L$. -/
  cyclic : carrier
  /-- Proof that `cyclic` satisfies $x \backslash \imath = \imath / x$ for all $x$. -/
  isCyclic : IsCyclicElement cyclic

namespace CyclicRLObj
/-- Sort coercion sending an object of $\mathcal{RL}_{\mathrm{cy}}$ to its carrier type. -/
instance instCoeSort : CoeSort CyclicRLObj.{u} (Type u) := ⟨CyclicRLObj.carrier⟩
/-- Residuated lattice structure on the carrier of `X : CyclicRLObj`. -/
instance instResiduatedLatticeCarrier (X : CyclicRLObj.{u}) : ResiduatedLattice X.carrier :=
  X.instResiduatedLattice

/-- Large category structure on $\mathcal{RL}_{\mathrm{cy}}$. -/
instance instCategory : Category.{u, u + 1} CyclicRLObj.{u} where
  Hom X Y := CyclicRLHom X.carrier Y.carrier X.cyclic Y.cyclic
  id X := CyclicRLHom.id X.carrier X.cyclic
  comp f g := CyclicRLHom.comp g f
  id_comp _ := CyclicRLHom.comp_id _
  comp_id _ := CyclicRLHom.id_comp _
  assoc _ _ _ := CyclicRLHom.ext fun _ ↦ by simp

/-- `FunLike` instance on morphisms in `CyclicRLObj`. -/
instance instFunLikeHom (X Y : CyclicRLObj.{u}) : FunLike (X ⟶ Y) X.carrier Y.carrier :=
  CyclicRLHom.instFunLike

@[ext] theorem hom_ext {X Y : CyclicRLObj.{u}} {f g : X ⟶ Y} (h : ∀ x : X.carrier, f x = g x) :
    f = g := CyclicRLHom.ext h

@[simp] lemma hom_apply {X Y : CyclicRLObj.{u}} (f : X ⟶ Y) (x : X.carrier) :
    @DFunLike.coe (X ⟶ Y) _ _ (instFunLikeHom X Y) f x =
      @DFunLike.coe (CyclicRLHom X.carrier Y.carrier X.cyclic Y.cyclic) _ _
        CyclicRLHom.instFunLike f x := by rfl
@[simp] lemma id_eq (X : CyclicRLObj.{u}) :
    (𝟙 X : X ⟶ X) = CyclicRLHom.id X.carrier X.cyclic := by rfl
@[simp] lemma comp_eq {X Y Z : CyclicRLObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) = CyclicRLHom.comp g f := by rfl
end CyclicRLObj

/-- Promote a `CyclicRLEquiv` between object carriers to a categorical isomorphism `X ≅ Y`. -/
def CyclicRLEquiv.toIso {X Y : CyclicRLObj.{u}}
    (e : CyclicRLEquiv X.carrier Y.carrier X.cyclic Y.cyclic) : X ≅ Y :=
  { hom := e.toCyclicRLHom, inv := e.symm.toCyclicRLHom
    hom_inv_id := by ext x; simp
    inv_hom_id := by ext y; simp }

/-! ### 2. The Category $\mathcal{NCA}$ -/

/-- Bundled object $(\mathbf{A}, \mathbf{n})$ of the category $\mathcal{NCA}$. -/
structure NCAObj where
  /-- Underlying carrier type of the Nelson conucleus algebra. -/
  carrier : Type u
  /-- Nelson conucleus algebra instance on `carrier`. -/
  [instNCA : NelsonConucleusAlgebra carrier]

namespace NCAObj
/-- Sort coercion sending an object of $\mathcal{NCA}$ to its carrier type. -/
instance instCoeSort : CoeSort NCAObj.{u} (Type u) := ⟨NCAObj.carrier⟩
/-- Nelson conucleus algebra structure on the carrier of `X : NCAObj`. -/
instance instNelsonConucleusAlgebraCarrier (X : NCAObj.{u}) : NelsonConucleusAlgebra X.carrier :=
  X.instNCA

/-- Large category structure on $\mathcal{NCA}$ with algebraic homomorphisms `NCAHom`. -/
instance instCategory : Category.{u, u + 1} NCAObj.{u} where
  Hom X Y := NCAHom X.carrier Y.carrier
  id X := NCAHom.id X.carrier
  comp f g := NCAHom.comp g f
  id_comp _ := NCAHom.comp_id _
  comp_id _ := NCAHom.id_comp _
  assoc _ _ _ := NCAHom.ext fun _ ↦ by simp

/-- `FunLike` instance on morphisms in `NCAObj`. -/
instance instFunLikeHom (X Y : NCAObj.{u}) : FunLike (X ⟶ Y) X.carrier Y.carrier :=
  NCAHom.instFunLike

@[ext] theorem hom_ext {X Y : NCAObj.{u}} {f g : X ⟶ Y} (h : ∀ x : X.carrier, f x = g x) :
    f = g := NCAHom.ext h

@[simp] lemma hom_apply {X Y : NCAObj.{u}} (f : X ⟶ Y) (x : X.carrier) :
    @DFunLike.coe (X ⟶ Y) _ _ (instFunLikeHom X Y) f x =
      @DFunLike.coe (NCAHom X.carrier Y.carrier) _ _ NCAHom.instFunLike f x := by rfl
@[simp] lemma id_eq (X : NCAObj.{u}) : (𝟙 X : X ⟶ X) = NCAHom.id X.carrier := by rfl
@[simp] lemma comp_eq {X Y Z : NCAObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) = NCAHom.comp g f := by rfl
end NCAObj

/-- Promote an `NCAEquiv` between object carriers to a categorical isomorphism `X ≅ Y`. -/
def NCAEquiv.toIso {X Y : NCAObj.{u}} (e : NCAEquiv X.carrier Y.carrier) : X ≅ Y :=
  { hom := e.toNCAHom, inv := e.symm.toNCAHom
    hom_inv_id := by ext x; simp
    inv_hom_id := by ext y; simp }

/-- Canonical exposed `NelsonConucleusAlgebra` structure on $\mathbf{Tw}(L, \imath)$ for cyclic
$\imath \in L$. -/
@[expose, instance_reducible]
def twistCyclicNCA {L : Type*} [ResiduatedLattice L] {i : L} (hi : IsCyclicElement i) :
    NelsonConucleusAlgebra (Twist L i) where
  conucleus := twistConucleus i
  isNelsonConucleus := isNelsonConucleus_twistConucleus hi

@[simp, grind =] lemma twistCyclicNCA_conucleus {L : Type*} [ResiduatedLattice L] {i : L}
    (hi : IsCyclicElement i) (x : Twist L i) :
    @conucleus (Twist L i) (twistCyclicNCA hi) x = twistConucleus i x := rfl

/-- Canonical `NelsonConucleusAlgebra` instance on $\mathbf{Tw}(X, \imath_X)$. -/
instance CyclicRLObj.instNelsonConucleusAlgebraTwist (X : CyclicRLObj.{u}) :
    NelsonConucleusAlgebra (Twist X.carrier X.cyclic) := twistCyclicNCA X.isCyclic

/-- Canonical `NelsonConucleusAlgebra` instance on
$\mathbf{Tw}(A_{\mathbf{n}}, \mathbf{n}({\sim}1))$ for any Nelson conucleus algebra $A$. -/
instance instNelsonConucleusAlgebraTwistImage (A : Type*) [NelsonConucleusAlgebra A] :
    NelsonConucleusAlgebra (Twist (Image A) invOneImage) :=
  twistCyclicNCA isCyclicElement_invOneImage

/-! ### 3. The Functors $\mathbf{T}$ and $\mathbf{R}$ -/

/-- Action of the twist functor $\mathbf{T}$ on $f : (L, i) \to (M, j)$ in
$\mathcal{RL}_{\mathrm{cy}}$, sending $(a, b) \mapsto (f(a), f(b))$. -/
def twistMap {L M : Type*} [ResiduatedLattice L] [ResiduatedLattice M] {i : L} {j : M}
    (hi : IsCyclicElement i) (hj : IsCyclicElement j) (f : CyclicRLHom L M i j) :
    @NCAHom (Twist L i) (Twist M j) (twistCyclicNCA hi) (twistCyclicNCA hj) :=
  let _ : NelsonConucleusAlgebra (Twist L i) := twistCyclicNCA hi
  let _ : NelsonConucleusAlgebra (Twist M j) := twistCyclicNCA hj
  { toFun := fun x ↦ ⟨f x.fst, f x.snd, by
      calc f x.fst * f x.snd ⊔ f x.snd * f x.fst
          = f (x.fst * x.snd ⊔ x.snd * x.fst) := by rw [f.map_sup, f.map_mul, f.map_mul]
        _ ≤ f i := f.monotone x.mul_sup_mul_le
        _ = j := f.map_cyclic⟩
    map_sup' := fun _ _ ↦ by apply Twist.ext <;> simp
    map_inf' := fun _ _ ↦ by apply Twist.ext <;> simp
    map_mul' := fun _ _ ↦ by apply Twist.ext <;> simp
    map_one' := by apply Twist.ext <;> simp
    map_ldiv' := fun _ _ ↦ by apply Twist.ext <;> simp
    map_rdiv' := fun _ _ ↦ by apply Twist.ext <;> simp
    map_inv' := fun _ ↦ by apply Twist.ext <;> simp
    map_conucleus' := fun _ ↦ by apply Twist.ext <;> simp [fst_twistConucleus, snd_twistConucleus] }

@[simp, grind =] lemma fst_twistMap {L M : Type*} [ResiduatedLattice L] [ResiduatedLattice M]
    {i : L} {j : M} (hi : IsCyclicElement i) (hj : IsCyclicElement j)
    (f : CyclicRLHom L M i j) (x : Twist L i) : (twistMap hi hj f x).fst = f x.fst := by rfl
@[simp, grind =] lemma snd_twistMap {L M : Type*} [ResiduatedLattice L] [ResiduatedLattice M]
    {i : L} {j : M} (hi : IsCyclicElement i) (hj : IsCyclicElement j)
    (f : CyclicRLHom L M i j) (x : Twist L i) : (twistMap hi hj f x).snd = f x.snd := by rfl

/-- The twist functor $\mathbf{T} : \mathcal{RL}_{\mathrm{cy}} \to \mathcal{NCA}$ mapping
$(\mathbf{L}, \imath)$ to $(\mathbf{Tw}(L, \imath), \mathbf{n}_{\mathrm{Tw}})$ and $f$ to
$(a, b) \mapsto (f(a), f(b))$. -/
@[expose]
def twistFunctor : CyclicRLObj.{u} ⥤ NCAObj.{u} where
  obj X := @NCAObj.mk (Twist X.carrier X.cyclic) (twistCyclicNCA X.isCyclic)
  map {X Y} f := twistMap X.isCyclic Y.isCyclic f
  map_id _ := by apply NCAHom.ext; intro x; apply Twist.ext <;> simp
  map_comp _ _ := by apply NCAHom.ext; intro x; apply Twist.ext <;> simp

/-- Action of the conucleus-image functor $\mathbf{R}$ on an $\mathcal{NCA}$-homomorphism
$f : A \to B$ by restriction to $A_{\mathbf{n}}$. -/
def conucleusImageHom {A B : Type*} [NelsonConucleusAlgebra A] [NelsonConucleusAlgebra B]
    (f : NCAHom A B) : CyclicRLHom (Image A) (Image B) invOneImage invOneImage where
  toFun x := Subtype.mk (f x.1) (by rw [← f.map_conucleus, x.2])
  map_sup' x y := Subtype.ext (f.map_sup x.1 y.1)
  map_inf' x y := Subtype.ext <| by
    change f (conucleus (x.1 ⊓ y.1)) = conucleus (f x.1 ⊓ f y.1); rw [f.map_conucleus, f.map_inf]
  map_mul' x y := Subtype.ext (f.map_mul x.1 y.1)
  map_one' := Subtype.ext f.map_one
  map_ldiv' x y := Subtype.ext <| by
    change f (conucleus (ldiv x.1 y.1)) = conucleus (ldiv (f x.1) (f y.1))
    rw [f.map_conucleus, f.map_ldiv]
  map_rdiv' x y := Subtype.ext <| by
    change f (conucleus (rdiv x.1 y.1)) = conucleus (rdiv (f x.1) (f y.1))
    rw [f.map_conucleus, f.map_rdiv]
  map_cyclic' := Subtype.ext <| by
    change f (invOneImage (A := A)).1 = (invOneImage (A := B)).1
    rw [val_invOneImage, f.map_conucleus, f.map_inv, f.map_one, ← val_invOneImage]

@[simp, grind =] lemma val_conucleusImageHom {A B : Type*} [NelsonConucleusAlgebra A]
    [NelsonConucleusAlgebra B] (f : NCAHom A B) (x : Image A) :
    (conucleusImageHom f x).1 = f x.1 := by rfl

/-- The conucleus-image functor $\mathbf{R} : \mathcal{NCA} \to \mathcal{RL}_{\mathrm{cy}}$
mapping $(\mathbf{A}, \mathbf{n})$ to $(\mathbf{A}_{\mathbf{n}}, \mathbf{n}({\sim}1))$. -/
@[expose]
def conucleusFunctor : NCAObj.{u} ⥤ CyclicRLObj.{u} where
  obj A := ⟨Image A.carrier, invOneImage, isCyclicElement_invOneImage⟩
  map f := conucleusImageHom f
  map_id _ := by apply CyclicRLHom.ext; intro x; exact Subtype.ext (by simp)
  map_comp _ _ := by apply CyclicRLHom.ext; intro x; exact Subtype.ext (by simp)

/-! ### 4. Isomorphism $\psi_{(\mathbf{L}, \imath)}$ and $\mathbf{R}\mathbf{T} \cong \mathbf{1}$ -/

private lemma ldiv_le_rdiv_ldiv {L : Type*} [ResiduatedLattice L] (a b i : L) :
    ldiv a b ≤ rdiv (ldiv a i) (ldiv b i) := by
  rw [le_rdiv_iff, le_ldiv_iff, ← mul_assoc]
  exact (ResiduatedLattice.mul_le_mul_right (mul_ldiv_le a b) _).trans (mul_ldiv_le b i)

private lemma rdiv_le_ldiv_ldiv {L : Type*} [ResiduatedLattice L] {i : L}
    (hi : IsCyclicElement i) (a b : L) : rdiv b a ≤ ldiv (ldiv b i) (ldiv a i) := by
  rw [hi b, hi a, le_ldiv_iff, le_rdiv_iff, mul_assoc]
  exact (ResiduatedLattice.mul_le_mul_left (rdiv_mul_le a b) _).trans (rdiv_mul_le b i)

private lemma conucleusImage_twist_ext {L : Type*} [ResiduatedLattice L] {i : L}
    {x y : ConucleusImage (twistConucleus i)} (h : x.1.fst = y.1.fst) : x = y := by
  apply Subtype.ext; rw [← x.2, ← y.2]; apply Twist.ext
  · simpa using h
  · simp [h]

private def psiEquivAux {L : Type u} [ResiduatedLattice L] {i : L} (hi : IsCyclicElement i) :
    let _ : NelsonConucleusAlgebra (Twist L i) := twistCyclicNCA hi
    CyclicRLEquiv L (Image (Twist L i)) i invOneImage :=
  let _ : NelsonConucleusAlgebra (Twist L i) := twistCyclicNCA hi
  { toFun := fun a ↦ Subtype.mk (Twist.mkOfCyclic hi a (ldiv a i) (mul_ldiv_le a i)) <| by
      change twistConucleus i (Twist.mkOfCyclic hi a (ldiv a i) (mul_ldiv_le a i)) = _
      apply Twist.ext
      · simp
      · simpa using snd_twistConucleus_of_cyclic hi
          (Twist.mkOfCyclic hi a (ldiv a i) (mul_ldiv_le a i))
    invFun := fun p ↦ p.1.fst
    left_inv := fun a ↦ Twist.fst_mkOfCyclic hi a (ldiv a i) (mul_ldiv_le a i)
    right_inv := fun p ↦ Subtype.ext <|
      Twist.ext (Twist.fst_mkOfCyclic hi p.1.fst (ldiv p.1.fst i) (mul_ldiv_le p.1.fst i)) <|
        (Twist.snd_mkOfCyclic hi p.1.fst (ldiv p.1.fst i) (mul_ldiv_le p.1.fst i)).trans <|
          (snd_twistConucleus_of_cyclic hi p.1).symm.trans (congrArg Twist.snd p.2)
    map_sup' := fun a b ↦ conucleusImage_twist_ext <| by
      change _ = (Twist.mkOfCyclic hi a (ldiv a i) (mul_ldiv_le a i) ⊔
        Twist.mkOfCyclic hi b (ldiv b i) (mul_ldiv_le b i)).fst; simp
    map_inf' := fun _ _ ↦ conucleusImage_twist_ext <| by
      change _ = (twistConucleus i (_ ⊓ _)).fst; simp
    map_mul' := fun a b ↦ conucleusImage_twist_ext <| by
      change _ = (Twist.mkOfCyclic hi a (ldiv a i) (mul_ldiv_le a i) *
        Twist.mkOfCyclic hi b (ldiv b i) (mul_ldiv_le b i)).fst; simp
    map_one' := conucleusImage_twist_ext <| by change _ = (1 : Twist L i).fst; simp
    map_ldiv' := fun a b ↦ conucleusImage_twist_ext <| by
      change _ = (twistConucleus i (ldiv _ _)).fst
      simp only [fst_twistConucleus, Twist.fst_ldiv, Twist.fst_mkOfCyclic, Twist.snd_mkOfCyclic]
      exact (inf_eq_left.mpr (ldiv_le_rdiv_ldiv a b i)).symm
    map_rdiv' := fun b a ↦ conucleusImage_twist_ext <| by
      change _ = (twistConucleus i (rdiv _ _)).fst
      simp only [fst_twistConucleus, Twist.fst_rdiv, Twist.fst_mkOfCyclic, Twist.snd_mkOfCyclic]
      exact (inf_eq_left.mpr (rdiv_le_ldiv_ldiv hi a b)).symm
    map_cyclic' := conucleusImage_twist_ext <| by
      rw [Twist.fst_mkOfCyclic, val_invOneImage]
      change i = (twistConucleus i (InvolutiveResiduatedLattice.inv (1 : Twist L i))).fst
      rw [fst_twistConucleus, Twist.fst_inv, Twist.snd_one] }

/-- For $(\mathbf{L}, \imath) \in \mathcal{RL}_{\mathrm{cy}}$, the map
$\psi_{(\mathbf{L}, \imath)}(a) = (a, a \backslash \imath)$ is an isomorphism in
$\mathcal{RL}_{\mathrm{cy}}$ from $(\mathbf{L}, \imath)$ onto
$\mathbf{R}\mathbf{T}(\mathbf{L}, \imath)$. -/
def psiEquiv {L : Type u} [ResiduatedLattice L] {i : L} (hi : IsCyclicElement i) :
    CyclicRLEquiv L (conucleusFunctor.obj (twistFunctor.obj ⟨L, i, hi⟩)).carrier
      i (conucleusFunctor.obj (twistFunctor.obj ⟨L, i, hi⟩)).cyclic :=
  psiEquivAux hi

@[simp, grind =] lemma fst_val_psiEquiv {L : Type u} [ResiduatedLattice L] {i : L}
    (hi : IsCyclicElement i) (a : L) : (Subtype.val (psiEquiv hi a)).fst = a := by
  unfold psiEquiv psiEquivAux; exact Twist.fst_mkOfCyclic hi a (ldiv a i) (mul_ldiv_le a i)

@[simp, grind =] lemma snd_val_psiEquiv {L : Type u} [ResiduatedLattice L] {i : L}
    (hi : IsCyclicElement i) (a : L) : (Subtype.val (psiEquiv hi a)).snd = ldiv a i := by
  unfold psiEquiv psiEquivAux; exact Twist.snd_mkOfCyclic hi a (ldiv a i) (mul_ldiv_le a i)

@[simp, grind =] lemma psiEquiv_symm_apply {L : Type u} [ResiduatedLattice L] {i : L}
    (hi : IsCyclicElement i)
    (p : (conucleusFunctor.obj (twistFunctor.obj ⟨L, i, hi⟩)).carrier) :
    (psiEquiv hi).symm p = (Subtype.val p).fst := by
  apply EquivLike.injective (psiEquiv hi)
  rw [CyclicRLEquiv.apply_symm_apply]
  exact conucleusImage_twist_ext (fst_val_psiEquiv hi _).symm

/-- Natural transformation $\psi^{-1} : \mathbf{R}\mathbf{T} \Rightarrow
\mathbf{1}_{\mathcal{RL}_{\mathrm{cy}}}$ projecting $(a, a \backslash \imath) \mapsto a$. -/
def psiInvNatTrans : twistFunctor.{u} ⋙ conucleusFunctor.{u} ⟶ 𝟭 CyclicRLObj.{u} where
  app X := (@psiEquiv X.carrier X.instResiduatedLattice X.cyclic X.isCyclic).symm.toCyclicRLHom
  naturality X Y f := by
    rcases X with ⟨L, i, hi⟩; rcases Y with ⟨M, j, hj⟩
    apply CyclicRLHom.ext; intro p
    simp only [Functor.comp_map, Functor.id_map, CyclicRLObj.comp_eq, CyclicRLHom.comp_apply,
      CyclicRLEquiv.toCyclicRLHom_apply]
    dsimp [Functor.comp] at p ⊢
    rw [psiEquiv_symm_apply, psiEquiv_symm_apply]; rfl

/-- Natural transformation $\psi : \mathbf{1}_{\mathcal{RL}_{\mathrm{cy}}} \Rightarrow
\mathbf{R}\mathbf{T}$ inverse to `psiInvNatTrans`. -/
def psiNatTrans : 𝟭 CyclicRLObj.{u} ⟶ twistFunctor.{u} ⋙ conucleusFunctor.{u} where
  app X := (@psiEquiv X.carrier X.instResiduatedLattice X.cyclic X.isCyclic).toCyclicRLHom
  naturality X Y f := by
    apply CyclicRLHom.ext; intro a; apply conucleusImage_twist_ext
    change (psiEquiv Y.isCyclic (f a)).1.fst = f (psiEquiv X.isCyclic a).1.fst
    rw [fst_val_psiEquiv, fst_val_psiEquiv]

/-- The composite functor $\mathbf{R}\mathbf{T}$ is naturally isomorphic to the identity functor
on $\mathcal{RL}_{\mathrm{cy}}$ via $\psi^{-1}$. -/
def conucleusTwistNatIso : twistFunctor.{u} ⋙ conucleusFunctor.{u} ≅ 𝟭 CyclicRLObj.{u} where
  hom := psiInvNatTrans
  inv := psiNatTrans
  hom_inv_id := by
    ext X p; exact (@psiEquiv X.carrier X.instResiduatedLattice X.cyclic X.isCyclic).right_inv p
  inv_hom_id := by
    ext X a; exact (@psiEquiv X.carrier X.instResiduatedLattice X.cyclic X.isCyclic).left_inv a

/-! ### 5. Twist-Products and the Representation Theorem -/

/-- A twist-product over $(\mathbf{L}, \imath) \in \mathcal{RL}_{\mathrm{cy}}$ is a subalgebra of
$(\mathbf{Tw}(L, \imath), \mathbf{n}_{\mathrm{Tw}})$ containing
$\mathbf{n}_{\mathrm{Tw}}[\mathrm{Tw}(L, \imath)]$. -/
structure TwistProduct (L : Type*) [ResiduatedLattice L] {i : L} (hi : IsCyclicElement i) where
  /-- Underlying subset of $\mathrm{Tw}(L, \imath)$. -/
  carrier : Set (Twist L i)
  /-- Closure under binary joins. -/
  sup_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → x ⊔ y ∈ carrier
  /-- Closure under binary meets. -/
  inf_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → x ⊓ y ∈ carrier
  /-- Closure under multiplication. -/
  mul_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier
  /-- Membership of $(1, \imath)$. -/
  one_mem' : (1 : Twist L i) ∈ carrier
  /-- Closure under left division. -/
  ldiv_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → ldiv x y ∈ carrier
  /-- Closure under right division. -/
  rdiv_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → rdiv x y ∈ carrier
  /-- Closure under twist involution. -/
  inv_mem' : ∀ {x}, x ∈ carrier → InvolutiveResiduatedLattice.inv x ∈ carrier
  /-- Containment of $\mathbf{n}_{\mathrm{Tw}}[\mathrm{Tw}(L, \imath)]$. -/
  range_twistConucleus_subset' : Set.range (twistConucleus i) ⊆ carrier

namespace TwistProduct
variable {L : Type u} [ResiduatedLattice L] {i : L} {hi : IsCyclicElement i}

/-- `SetLike` instance viewing a `TwistProduct L hi` as a subset of `Twist L i`. -/
instance instSetLike : SetLike (TwistProduct L hi) (Twist L i) where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

@[ext] theorem ext {S₁ S₂ : TwistProduct L hi} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- Every twist-product contains $\mathbf{n}_{\mathrm{Tw}}(x)$ for every $x$. -/
theorem twistConucleus_mem (S : TwistProduct L hi) (x : Twist L i) : twistConucleus i x ∈ S :=
  S.range_twistConucleus_subset' ⟨x, rfl⟩

/-- Every twist-product contains $(a, (\imath / a) \sqcap (a \backslash \imath))$ for $a \in L$. -/
theorem polarPair_mem (S : TwistProduct L hi) (a : L) :
    (⟨a, twistPolar i a, by rw [sup_comm, ← le_twistPolar_iff_mul_sup_mul_le]⟩ : Twist L i) ∈
      S := by
  let p : Twist L i := ⟨a, twistPolar i a, by rw [sup_comm, ← le_twistPolar_iff_mul_sup_mul_le]⟩
  have hp : twistConucleus i p = p := by apply Twist.ext <;> simp [p, twistPolar_def]
  change p ∈ S; rw [← hp]; exact S.twistConucleus_mem p

/-- Canonical `InvolutiveResiduatedLattice` structure on a twist-product subalgebra. -/
instance instInvolutiveResiduatedLattice (S : TwistProduct L hi) :
    InvolutiveResiduatedLattice S :=
  { le x y := x.1 ≤ y.1, lt x y := x.1 < y.1
    le_refl x := le_refl x.1, le_trans _ _ _ := le_trans, lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
    le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
    sup x y := ⟨x.1 ⊔ y.1, S.sup_mem' x.2 y.2⟩
    le_sup_left _ _ := le_sup_left, le_sup_right _ _ := le_sup_right, sup_le _ _ _ := sup_le
    inf x y := ⟨x.1 ⊓ y.1, S.inf_mem' x.2 y.2⟩
    inf_le_left _ _ := inf_le_left, inf_le_right _ _ := inf_le_right, le_inf _ _ _ := le_inf
    mul x y := ⟨x.1 * y.1, S.mul_mem' x.2 y.2⟩, one := ⟨1, S.one_mem'⟩
    mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
    one_mul x := Subtype.ext (one_mul x.1), mul_one x := Subtype.ext (mul_one x.1)
    ldiv x y := ⟨ldiv x.1 y.1, S.ldiv_mem' x.2 y.2⟩
    rdiv y x := ⟨rdiv y.1 x.1, S.rdiv_mem' y.2 x.2⟩
    mul_le_iff_le_rdiv x y z := mul_le_iff_le_rdiv x.1 y.1 z.1
    mul_le_iff_le_ldiv x y z := mul_le_iff_le_ldiv x.1 y.1 z.1
    inv x := ⟨InvolutiveResiduatedLattice.inv x.1, S.inv_mem' x.2⟩
    inv_inv x := Subtype.ext (inv_inv x.1)
    ldiv_inv_eq_rdiv_inv x y :=
      Subtype.ext (InvolutiveResiduatedLattice.ldiv_inv_eq_rdiv_inv x.1 y.1) }

/-- Canonical `NelsonConucleusAlgebra` structure on a twist-product subalgebra. -/
instance instNelsonConucleusAlgebra (S : TwistProduct L hi) : NelsonConucleusAlgebra S where
  conucleus x := ⟨twistConucleus i x.1, S.twistConucleus_mem x.1⟩
  isNelsonConucleus := by
    have hn := isNelsonConucleus_twistConucleus hi
    have hwu := hn.isWeakUnitalConucleus
    rw [isNelsonConucleus_iff, isWeakUnitalConucleus_iff,
      ResiduatedLatticeSemigroup.isWeakConucleus_iff]
    exact ⟨⟨⟨⟨fun _ _ h ↦ hn.monotone h, fun x ↦ Subtype.ext (hn.idempotent x.1),
      fun x ↦ hn.apply_le x.1⟩, fun x y ↦ hwu.mul_le x.1 y.1⟩,
      fun x ↦ ⟨Subtype.ext (hwu.map_one_mul_apply x.1), Subtype.ext (hwu.mul_map_one_apply x.1)⟩⟩,
      fun x y ↦ Subtype.ext (hn.map_sup x.1 y.1), fun x y ↦ Subtype.ext (hn.map_mul x.1 y.1),
      fun x y ↦ hn.mul_le_sup x.1 y.1⟩

@[simp, grind =] lemma val_conucleus (S : TwistProduct L hi) (x : S) :
    (conucleus x).1 = twistConucleus i x.1 := by rfl

/-- Canonical injective subalgebra inclusion of a twist-product into $\mathbf{Tw}(L, \imath)$. -/
def subtypeHom (S : TwistProduct L hi) : @NCAHom S (Twist L i) inferInstance (twistCyclicNCA hi) :=
  let _ : NelsonConucleusAlgebra (Twist L i) := twistCyclicNCA hi
  { toFun := Subtype.val, map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl, map_one' := rfl, map_ldiv' := fun _ _ ↦ rfl
    map_rdiv' := fun _ _ ↦ rfl, map_inv' := fun _ ↦ rfl, map_conucleus' := fun _ ↦ rfl }

/-- For any twist-product $S$ over $(L, \imath)$, $(S_{\mathbf{n}}, \mathbf{n}({\sim}1)) \cong
(L, \imath)$ in $\mathcal{RL}_{\mathrm{cy}}$. -/
def imageEquiv (S : TwistProduct L hi) : CyclicRLEquiv (Image S) L invOneImage i :=
  let e : CyclicRLEquiv (Image S) (conucleusFunctor.obj (twistFunctor.obj ⟨L, i, hi⟩)).carrier
      invOneImage (conucleusFunctor.obj (twistFunctor.obj ⟨L, i, hi⟩)).cyclic :=
    { toFun := fun u ↦ Subtype.mk u.1.1 (congrArg Subtype.val u.2)
      invFun := fun v ↦ Subtype.mk ⟨v.1, (Subtype.prop v) ▸ S.twistConucleus_mem v.1⟩
        (Subtype.ext (Subtype.prop v))
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl
      map_sup' := fun _ _ ↦ Subtype.ext rfl, map_inf' := fun _ _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl, map_one' := Subtype.ext rfl
      map_ldiv' := fun _ _ ↦ Subtype.ext rfl, map_rdiv' := fun _ _ ↦ Subtype.ext rfl
      map_cyclic' := Subtype.ext <| (congrArg Subtype.val (val_invOneImage (A := S))).trans
        (@val_invOneImage (Twist L i) (twistCyclicNCA hi)).symm }
  e.trans (psiEquiv hi).symm
end TwistProduct

private def conucleusToImage {A : Type*} [NelsonConucleusAlgebra A] (x : A) : Image A :=
  Subtype.mk (conucleus x) (conucleus_idem x)

private def ncaPhiFun (A : Type*) [NelsonConucleusAlgebra A] (x : A) :
    Twist (Image A) invOneImage :=
  Twist.mkOfCyclic isCyclicElement_invOneImage (conucleusToImage x)
    (conucleusToImage (InvolutiveResiduatedLattice.inv x)) <| by
      change conucleus x * conucleus (InvolutiveResiduatedLattice.inv x) ≤ (invOneImage (A := A)).1
      rw [← conucleus_mul, val_invOneImage, inv_eq_ldiv_inv_one x]
      exact conucleus_mono (mul_ldiv_le x _)

private lemma ncaPhiFun_mul {A : Type*} [NelsonConucleusAlgebra A] (x y : A) :
    ncaPhiFun A (x * y) = ncaPhiFun A x * ncaPhiFun A y := by
  apply Twist.ext (Subtype.ext (conucleus_mul x y)); apply Subtype.ext
  change conucleus (InvolutiveResiduatedLattice.inv (x * y)) =
    conucleus (conucleus (rdiv (conucleus (InvolutiveResiduatedLattice.inv y)) (conucleus x)) ⊓
      conucleus (ldiv (conucleus y) (conucleus (InvolutiveResiduatedLattice.inv x))))
  rw [← conucleus_wrdiv, ← conucleus_wldiv, ← conucleus_inf]
  have hrdiv := rdiv_eq_wrdiv_inf_wldiv x (InvolutiveResiduatedLattice.inv y)
  rw [InvolutiveResiduatedLattice.inv_inv] at hrdiv
  rw [← hrdiv, rdiv_eq_inv_mul, InvolutiveResiduatedLattice.inv_inv]

private lemma ncaPhiFun_inv {A : Type*} [NelsonConucleusAlgebra A] (x : A) :
    ncaPhiFun A (InvolutiveResiduatedLattice.inv x) =
      InvolutiveResiduatedLattice.inv (ncaPhiFun A x) :=
  Twist.ext rfl (Subtype.ext (congrArg conucleus (inv_inv x)))

variable (A : Type*) [NelsonConucleusAlgebra A] in
/-- The representation homomorphism $\phi_{(\mathbf{A}, \mathbf{n})} : A \to
\mathrm{Tw}(A_{\mathbf{n}}, \mathbf{n}({\sim}1))$ given by
$x \mapsto (\mathbf{n}(x), \mathbf{n}({\sim}x))$. -/
def ncaPhi : NCAHom A (Twist (Image A) invOneImage) where
  toFun := ncaPhiFun A
  map_sup' x y := Twist.ext (Subtype.ext (conucleus_sup x y)) <| Subtype.ext <| by
    change conucleus (InvolutiveResiduatedLattice.inv (x ⊔ y)) = conucleus
      (conucleus (InvolutiveResiduatedLattice.inv x) ⊓
        conucleus (InvolutiveResiduatedLattice.inv y))
    rw [inv_sup, ← conucleus_inf]
  map_inf' x y := Twist.ext (Subtype.ext (conucleus_inf x y)) <| Subtype.ext <| by
    change conucleus (InvolutiveResiduatedLattice.inv (x ⊓ y)) =
      conucleus (InvolutiveResiduatedLattice.inv x) ⊔ conucleus (InvolutiveResiduatedLattice.inv y)
    rw [inv_inf, conucleus_sup]
  map_mul' := ncaPhiFun_mul
  map_one' := Twist.ext (Subtype.ext conucleus_one) (Subtype.ext val_invOneImage.symm)
  map_ldiv' x y := by
    rw [ldiv_eq_inv_mul, ncaPhiFun_inv, ncaPhiFun_mul, ncaPhiFun_inv, ← ldiv_eq_inv_mul]
  map_rdiv' x y := by
    rw [rdiv_eq_inv_mul, ncaPhiFun_inv, ncaPhiFun_mul, ncaPhiFun_inv, ← rdiv_eq_inv_mul]
  map_inv' := ncaPhiFun_inv
  map_conucleus' x := Twist.ext
    (by
      change (ncaPhiFun A (conucleus x)).fst = (twistConucleus invOneImage (ncaPhiFun A x)).fst
      rw [fst_twistConucleus]; exact Subtype.ext (conucleus_idem x)) <|
    Subtype.ext <| by
      have hsnd := snd_twistConucleus_of_cyclic (isCyclicElement_invOneImage (A := A))
        (ncaPhiFun A x)
      change conucleus (InvolutiveResiduatedLattice.inv (conucleus x)) =
        ((twistConucleus invOneImage (ncaPhiFun A x)).snd).1
      rw [hsnd]
      change _ = conucleus (ldiv (conucleus x) (invOneImage (A := A)).1)
      rw [val_invOneImage, inv_eq_ldiv_inv_one (conucleus x), conucleus_ldiv_left]

@[simp, grind =] lemma val_fst_ncaPhi {A : Type*} [NelsonConucleusAlgebra A] (x : A) :
    ((ncaPhi A x).fst).1 = conucleus x := by rfl
@[simp, grind =] lemma val_snd_ncaPhi {A : Type*} [NelsonConucleusAlgebra A] (x : A) :
    ((ncaPhi A x).snd).1 = conucleus (InvolutiveResiduatedLattice.inv x) := by rfl

/-- The representation homomorphism $\phi_{(\mathbf{A}, \mathbf{n})}$ is injective for every
Nelson conucleus algebra $A$. -/
theorem ncaPhi_injective (A : Type*) [NelsonConucleusAlgebra A] :
    Function.Injective (ncaPhi A) := fun _ _ h ↦
  NelsonConucleusAlgebra.isNelsonConucleus.eq_of_map_eq_and_map_inv_eq
    (congrArg (fun p ↦ p.fst.1) h) (congrArg (fun p ↦ p.snd.1) h)

variable (A : Type*) [NelsonConucleusAlgebra A] in
/-- The canonical twist-product over $(A_{\mathbf{n}}, \mathbf{n}({\sim}1))$ given by the image of
$\phi_{(\mathbf{A}, \mathbf{n})}$. -/
def ncaTwistProduct : TwistProduct (Image A) (isCyclicElement_invOneImage (A := A)) where
  carrier := Set.range (ncaPhi A)
  sup_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x ⊔ y, (ncaPhi A).map_sup x y⟩
  inf_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x ⊓ y, (ncaPhi A).map_inf x y⟩
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, (ncaPhi A).map_mul x y⟩
  one_mem' := ⟨1, (ncaPhi A).map_one⟩
  ldiv_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨ldiv x y, (ncaPhi A).map_ldiv x y⟩
  rdiv_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨rdiv x y, (ncaPhi A).map_rdiv x y⟩
  inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨_, (ncaPhi A).map_inv x⟩
  range_twistConucleus_subset' := by
    rintro _ ⟨p, rfl⟩; refine ⟨p.fst.1, ?_⟩
    have hp : ncaPhi A p.fst.1 = twistConucleus invOneImage (ncaPhi A p.fst.1) := by
      conv_lhs => rw [← p.fst.2]
      exact (ncaPhi A).map_conucleus p.fst.1
    have hfst : (ncaPhi A p.fst.1).fst = p.fst := Subtype.ext p.fst.2
    rw [hp]; apply Twist.ext <;> simp [hfst]

variable (A : Type*) [NelsonConucleusAlgebra A] in
/-- Representation theorem: every Nelson conucleus algebra $A$ is isomorphic to the twist-product
`ncaTwistProduct A` over $(A_{\mathbf{n}}, \mathbf{n}({\sim}1))$. -/
noncomputable def ncaEquivTwistProduct : NCAEquiv A (ncaTwistProduct A) :=
  NCAEquiv.ofBijective
    { toFun := fun x ↦ ⟨ncaPhi A x, ⟨x, rfl⟩⟩
      map_sup' := fun x y ↦ Subtype.ext ((ncaPhi A).map_sup x y)
      map_inf' := fun x y ↦ Subtype.ext ((ncaPhi A).map_inf x y)
      map_mul' := fun x y ↦ Subtype.ext ((ncaPhi A).map_mul x y)
      map_one' := Subtype.ext (ncaPhi A).map_one
      map_ldiv' := fun x y ↦ Subtype.ext ((ncaPhi A).map_ldiv x y)
      map_rdiv' := fun x y ↦ Subtype.ext ((ncaPhi A).map_rdiv x y)
      map_inv' := fun x ↦ Subtype.ext ((ncaPhi A).map_inv x)
      map_conucleus' := fun x ↦ Subtype.ext ((ncaPhi A).map_conucleus x) }
    ⟨fun _ _ h ↦ ncaPhi_injective A (congrArg Subtype.val h),
     fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-! ### 6. Non-Surjectivity Counterexample on $\mathrm{Tw}(\mathbf{G}_3, 0)$ -/

private lemma twist_godelZero_ne_iff (p : Twist GodelThree .zero) :
    p ≠ ⟨.zero, .zero, by decide⟩ ↔ ¬ (p.fst = .zero ∧ p.snd = .zero) :=
  ⟨fun h ⟨h1, h2⟩ ↦ h (Twist.ext h1 h2),
   fun h hp ↦ h ⟨congrArg Twist.fst hp, congrArg Twist.snd hp⟩⟩

/-- The four-element twist-product $S = \mathrm{Tw}(\mathbf{G}_3, 0) \setminus \{(0, 0)\}$. -/
def godelSubTwistProduct :
    TwistProduct GodelThree (CommResiduatedLattice.isCyclicElement GodelThree.zero) :=
  have hinv : ∀ {x : Twist GodelThree .zero}, x ≠ ⟨.zero, .zero, by decide⟩ →
      InvolutiveResiduatedLattice.inv x ≠ ⟨.zero, .zero, by decide⟩ := fun {x} hx ↦ by
    rw [twist_godelZero_ne_iff] at hx ⊢
    rcases x with ⟨a, b, hab⟩
    simp only [Twist.fst_inv, Twist.snd_inv] at hx ⊢
    cases a <;> cases b <;> revert hab hx <;> decide
  have hmul : ∀ {x y : Twist GodelThree .zero}, x ≠ ⟨.zero, .zero, by decide⟩ →
      y ≠ ⟨.zero, .zero, by decide⟩ → x * y ≠ ⟨.zero, .zero, by decide⟩ := fun {x y} hx hy ↦ by
    rw [twist_godelZero_ne_iff] at hx hy ⊢
    rcases x with ⟨a, b, hab⟩; rcases y with ⟨c, d, hcd⟩
    simp only [Twist.fst_mul, Twist.snd_mul, CommResiduatedLattice.ldiv_eq_himp,
      CommResiduatedLattice.rdiv_eq_himp] at hx hy ⊢
    cases a <;> cases b <;> cases c <;> cases d <;> revert hab hcd hx hy <;> decide
  { carrier := {p : Twist GodelThree .zero | p ≠ ⟨.zero, .zero, by decide⟩}
    sup_mem' := fun {x y} hx hy ↦ by
      rw [Set.mem_ofPred_eq, twist_godelZero_ne_iff] at hx hy ⊢
      rcases x with ⟨a, b, hab⟩; rcases y with ⟨c, d, hcd⟩
      simp only [Twist.fst_sup, Twist.snd_sup] at hx hy ⊢
      cases a <;> cases b <;> cases c <;> cases d <;> revert hab hcd hx hy <;> decide
    inf_mem' := fun {x y} hx hy ↦ by
      rw [Set.mem_ofPred_eq, twist_godelZero_ne_iff] at hx hy ⊢
      rcases x with ⟨a, b, hab⟩; rcases y with ⟨c, d, hcd⟩
      simp only [Twist.fst_inf, Twist.snd_inf] at hx hy ⊢
      cases a <;> cases b <;> cases c <;> cases d <;> revert hab hcd hx hy <;> decide
    mul_mem' := hmul
    one_mem' := fun h ↦
      absurd ((Twist.fst_one (L := GodelThree) (i := .zero)).symm.trans (congrArg Twist.fst h))
        (by decide)
    ldiv_mem' := fun {x y} hx hy ↦ by
      rw [Set.mem_ofPred_eq, ldiv_eq_inv_mul]; exact hinv (hmul (hinv hy) hx)
    rdiv_mem' := fun {x y} hx hy ↦ by
      rw [Set.mem_ofPred_eq, rdiv_eq_inv_mul y x]; exact hinv (hmul hy (hinv hx))
    inv_mem' := hinv
    range_twistConucleus_subset' := by
      rintro _ ⟨x, rfl⟩ h
      have h1 : x.fst = .zero := by simpa using congrArg Twist.fst h
      have h2 : rdiv GodelThree.zero x.fst ⊓ ldiv x.fst GodelThree.zero = .zero := by
        simpa only [snd_twistConucleus] using congrArg Twist.snd h
      rw [h1] at h2; exact absurd h2 (by decide) }

@[simp, grind =] lemma mem_godelSubTwistProduct_iff {p : Twist GodelThree .zero} :
    p ∈ godelSubTwistProduct ↔ p ≠ ⟨.zero, .zero, by decide⟩ := by rfl

/-- Decidable membership predicate on `godelSubTwistProduct`. -/
instance instDecidablePredGodelSubTwistProduct : DecidablePred (· ∈ godelSubTwistProduct) :=
  fun p ↦ decidable_of_iff (¬ (p.fst = .zero ∧ p.snd = .zero))
    ⟨fun h ↦ mem_godelSubTwistProduct_iff.mpr fun hp ↦
        h ⟨congrArg Twist.fst hp, congrArg Twist.snd hp⟩,
     fun h ⟨h1, h2⟩ ↦ mem_godelSubTwistProduct_iff.mp h (Twist.ext h1 h2)⟩

private def godelSubTwistEquiv :
    godelSubTwistProduct ≃
      {ab : GodelThree × GodelThree //
        ab.1 * ab.2 ⊔ ab.2 * ab.1 ≤ .zero ∧ ¬ (ab.1 = .zero ∧ ab.2 = .zero)} where
  toFun p := ⟨(p.1.fst, p.1.snd), p.1.mul_sup_mul_le, (twist_godelZero_ne_iff p.1).mp p.2⟩
  invFun ab := ⟨⟨ab.1.1, ab.1.2, ab.2.1⟩, (twist_godelZero_ne_iff _).mpr ab.2.2⟩
  left_inv _ := Subtype.ext (Twist.ext rfl rfl)
  right_inv _ := Subtype.ext (Prod.ext rfl rfl)

/-- The twist-product $S = \mathrm{Tw}(\mathbf{G}_3, 0) \setminus \{(0, 0)\}$ has $4$ elements,
strictly fewer than $|\mathrm{Tw}(\mathbf{G}_3, 0)| = 5$. -/
theorem card_godelSubTwistProduct :
    Fintype.card godelSubTwistProduct = 4 ∧ Fintype.card (Twist GodelThree .zero) = 5 :=
  ⟨(Fintype.card_congr godelSubTwistEquiv).trans (by decide), card_twist_godelThree.1⟩

/-- The conucleus image of `godelSubTwistProduct` is isomorphic in $\mathcal{RL}_{\mathrm{cy}}$
to $(\mathbf{G}_3, 0)$ (of cardinality $3$). -/
def godelSubImageEquiv : CyclicRLEquiv (Image godelSubTwistProduct) GodelThree invOneImage .zero :=
  godelSubTwistProduct.imageEquiv

/-- The representation embedding $\phi$ on $S = \mathrm{Tw}(\mathbf{G}_3, 0) \setminus \{(0, 0)\}$
is not surjective: the pair $(\imath, \imath)$ in $\mathrm{Tw}(S_{\mathbf{n}}, \imath)$ has no
preimage. -/
theorem not_surjective_ncaPhi_godelSubTwistProduct :
    ¬ Function.Surjective (ncaPhi godelSubTwistProduct) := by
  intro hsurj
  have hmul : (invOneImage (A := godelSubTwistProduct)) * invOneImage ≤ invOneImage := by
    change (invOneImage (A := godelSubTwistProduct)).1.1 *
      (invOneImage (A := godelSubTwistProduct)).1.1 ≤ (invOneImage (A := godelSubTwistProduct)).1.1
    rw [val_invOneImage]
    change twistConucleus GodelThree.zero
          (InvolutiveResiduatedLattice.inv (1 : Twist GodelThree .zero)) *
        twistConucleus GodelThree.zero
          (InvolutiveResiduatedLattice.inv (1 : Twist GodelThree .zero)) ≤
      twistConucleus GodelThree.zero (InvolutiveResiduatedLattice.inv (1 : Twist GodelThree .zero))
    rw [Twist.le_iff]; simp [snd_twistConucleus]
  rcases hsurj (Twist.mkOfCyclic isCyclicElement_invOneImage invOneImage invOneImage hmul) with
    ⟨x, hx⟩
  have hfst : x.1.fst = (InvolutiveResiduatedLattice.inv (1 : godelSubTwistProduct)).1.fst := by
    simpa only [val_fst_ncaPhi, TwistProduct.val_conucleus, fst_twistConucleus,
      Twist.fst_mkOfCyclic, val_invOneImage] using congrArg (fun p ↦ p.fst.1.1.fst) hx
  have hsnd : (InvolutiveResiduatedLattice.inv x).1.fst =
      (InvolutiveResiduatedLattice.inv (1 : godelSubTwistProduct)).1.fst := by
    simpa only [val_snd_ncaPhi, TwistProduct.val_conucleus, fst_twistConucleus,
      Twist.snd_mkOfCyclic, val_invOneImage] using congrArg (fun p ↦ p.snd.1.1.fst) hx
  exact x.2 (Twist.ext hfst hsnd)

/-! ### 7. Categorical Adjunction $\mathbf{R} \dashv \mathbf{T}$ -/

/-- Unit natural transformation $\phi : \mathbf{1}_{\mathcal{NCA}} \Rightarrow \mathbf{T}\mathbf{R}$
with components `ncaPhi`. -/
def phiNatTrans : 𝟭 NCAObj.{u} ⟶ conucleusFunctor.{u} ⋙ twistFunctor.{u} where
  app A := ncaPhi A.carrier
  naturality X Y f := by
    apply NCAHom.ext; intro x
    change NCAHom.comp (ncaPhi Y.carrier) f x =
      NCAHom.comp (twistMap (isCyclicElement_invOneImage (A := X.carrier))
        (isCyclicElement_invOneImage (A := Y.carrier)) (conucleusImageHom f)) (ncaPhi X.carrier) x
    exact Twist.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))

/-- The functor $\mathbf{R}$ is left adjoint to $\mathbf{T}$, forming an adjunction between
$\mathcal{NCA}$ and $\mathcal{RL}_{\mathrm{cy}}$ with unit $\phi$ and counit $\psi^{-1}$. -/
def conucleusTwistAdjunction : conucleusFunctor.{u} ⊣ twistFunctor.{u} :=
  Adjunction.mkOfUnitCounit
    { unit := phiNatTrans
      counit := psiInvNatTrans
      left_triangle := by
        ext A x; rcases A with ⟨A⟩; apply Subtype.ext
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
          Functor.whiskerLeft_app, CyclicRLObj.id_eq, CyclicRLObj.comp_eq,
          CyclicRLObj.hom_apply, CyclicRLHom.id_apply, CyclicRLHom.comp_apply]
        let q : (conucleusFunctor.obj (twistFunctor.obj (conucleusFunctor.obj ⟨A⟩))).carrier :=
          conucleusImageHom (ncaPhi A) x
        change ((psiEquiv (conucleusFunctor.obj ⟨A⟩).isCyclic).symm q).1 = x.1
        rw [psiEquiv_symm_apply]; exact x.2
      right_triangle := by
        ext L p; rcases L with ⟨L, i, hi⟩; dsimp [NatTrans.id]
        simp only [NCAObj.id_eq, NCAObj.comp_eq, NCAObj.hom_apply, NCAHom.id_apply,
          NCAHom.comp_apply]
        let p' : Twist L i := p
        let ufst : (conucleusFunctor.obj (twistFunctor.obj ⟨L, i, hi⟩)).carrier :=
          (@ncaPhi (Twist L i) (twistCyclicNCA hi) p').fst
        let usnd : (conucleusFunctor.obj (twistFunctor.obj ⟨L, i, hi⟩)).carrier :=
          (@ncaPhi (Twist L i) (twistCyclicNCA hi) p').snd
        apply Twist.ext
        · change (psiEquiv hi).symm ufst = p'.fst
          rw [psiEquiv_symm_apply]; exact fst_twistConucleus i p'
        · change (psiEquiv hi).symm usnd = p'.snd
          rw [psiEquiv_symm_apply]; exact (fst_twistConucleus i _).trans (Twist.fst_inv p') }

/-- The unit of `conucleusTwistAdjunction` is `phiNatTrans`. -/
@[simp] theorem conucleusTwistAdjunction_unit :
    conucleusTwistAdjunction.{u}.unit = phiNatTrans.{u} := by rfl

/-- The counit of `conucleusTwistAdjunction` is `psiInvNatTrans`. -/
@[simp] theorem conucleusTwistAdjunction_counit :
    conucleusTwistAdjunction.{u}.counit = psiInvNatTrans.{u} := by rfl

/-- At the four-element twist-product $S = \mathrm{Tw}(\mathbf{G}_3, 0) \setminus \{(0, 0)\}$, the
unit component $\phi_S$ is not a categorical isomorphism in $\mathcal{NCA}$. -/
theorem not_isIso_phiNatTrans_godel : ¬ IsIso (phiNatTrans.app ⟨godelSubTwistProduct⟩) := by
  intro h
  let SObj : NCAObj.{0} := ⟨godelSubTwistProduct⟩
  rcases h.out with ⟨g, _, hg⟩
  refine not_surjective_ncaPhi_godelSubTwistProduct fun y ↦ ⟨g y, ?_⟩
  let y' : ((conucleusFunctor.{0} ⋙ twistFunctor.{0}).obj SObj).carrier := y
  have hy : NCAHom.comp (phiNatTrans.app SObj) g y' =
      NCAHom.id ((conucleusFunctor.{0} ⋙ twistFunctor.{0}).obj SObj).carrier y' :=
    congrArg (fun (k : NCAHom _ _) ↦ k y') hg
  rwa [NCAHom.comp_apply, NCAHom.id_apply] at hy

/-- The unit natural transformation $\phi$ on `NCAObj.{0}` is not a natural isomorphism, so
$\mathbf{R}$ and $\mathbf{T}$ do not form an equivalence of categories. -/
theorem not_isIso_phiNatTrans : ¬ IsIso phiNatTrans.{0} := by
  intro h; rcases h.out with ⟨g, hg1, hg2⟩
  let SObj : NCAObj.{0} := ⟨godelSubTwistProduct⟩
  exact not_isIso_phiNatTrans_godel ⟨⟨g.app SObj,
    by simpa only [NatTrans.comp_app, NatTrans.id_app] using congrArg (fun t ↦ t.app SObj) hg1,
    by simpa only [NatTrans.comp_app, NatTrans.id_app] using congrArg (fun t ↦ t.app SObj) hg2⟩⟩

end Papers.arxiv_2107_14198
