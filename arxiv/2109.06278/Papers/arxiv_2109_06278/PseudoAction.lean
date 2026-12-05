module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Martins-Ferreira, "Semi-biproducts
   of monoids", arXiv:2109.06278, https://arxiv.org/abs/2109.06278. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Papers.arxiv_2109_06278.SemiBiproduct

/-!
# Pseudo-Actions of Monoids and the Synthetic Semi-Biproduct

This module formalizes pseudo-actions of monoids (`PseudoAction`), their derived correction
identities (Remark `` and equations ``–
``), morphisms of pseudo-actions (`PseudoActionHom`), the category
`PseudoActionObj`, and the synthetic semi-biproduct construction `SyntheticCarrier`
($R_{\rho,\varphi,\gamma}$) from Sections 2.2 and 2.3 of Nelson Martins-Ferreira's
*Semi-biproducts of monoids* (`arXiv:2109.06278`).

## Main declarations

- `Papers.arxiv_2109_06278.PseudoAction`: triple `(corr, act, factor)` of a correction system
  `X → B → X`, a pre-action `B → X → X`, and a factor system `B → B → X` satisfying unit/zero
  normalization, the associativity compatibility law, and the two fixed-point laws
  `(b • x)^b = b • x` and `(b × b')^(b * b') = b × b'`.
- `Papers.arxiv_2109_06278.PseudoAction.corr_corr`, `corr_add_right`, `corr_corr_add_act`,
  `corr_act_add`, `factor_cocycle_corr`, `corr_add_factor`, `corr_eq_self_of_isRightCancel`,
  `act_act_corr`, `act_act_eq_conj`: derived identities of Remark ``.
- `Papers.arxiv_2109_06278.PseudoActionHom`, `PseudoActionObj`: morphisms and category of
  pseudo-actions.
- `Papers.arxiv_2109_06278.SyntheticCarrier`, `SyntheticCarrier.semiBiproduct`: the monoid
  `R_{ρ,φ,γ} = {(x, b) ∈ X × B | x^b = x}` and its synthetic semi-biproduct structure.

## Source correspondence

- Definition ``: `PseudoAction`.
- Equations ``–``:
  `PseudoAction.corr_act_add`, `PseudoAction.corr_add_right`, `PseudoAction.corr_corr_add_act`.
- Remark `` items 1–6: `PseudoAction.factor_cocycle_corr`,
  `PseudoAction.corr_add_factor`, `PseudoAction.corr_eq_self_of_isRightCancel`,
  `PseudoAction.act_act_corr`, `PseudoAction.act_act_eq_conj`, `PseudoAction.corr_add_right`,
  `PseudoAction.corr_corr_add_act`, `PseudoAction.corr_act_add_aux`.
- Diagram `` and equation
  ``: `SyntheticCarrier`,
  `SyntheticCarrier.semiBiproduct`.
- Morphisms of pseudo-actions and ``: `PseudoActionHom`,
  `PseudoActionHom.map_synthetic_fst`, `PseudoActionObj`.

## Formalization Notes

- In Remark `` item 1 (``), the source writes
  `(b' \times b'')^{bb'}` instead of `(b' \times b'')^{b'b''}` when substituting
  `x = x' = x'' = 0` into ``. `PseudoAction.factor_cocycle_corr` proves
  the corrected identity with `b' * b''` (see `README.md#formalization-notes` and the
  counterexample in `Papers.arxiv_2109_06278.Examples`).
- In the proof of Theorem ``, the source prints the
  neutral element of `R_{ρ,φ,γ}` as `(1, 0)` instead of `(0, 1)`; `SyntheticCarrier` uses `(0, 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2109_06278

universe u

/-- A pseudo-action of a multiplicative monoid `B` on an additive monoid `X`, consisting of a
correction system `corr`, a pre-action `act`, and a factor system `factor`. -/
@[ext]
structure PseudoAction (X B : Type u) [AddMonoid X] [Monoid B] where
  /-- The correction system `(x, b) ↦ x^b`. -/
  corr : X → B → X
  /-- The pre-action `(b, x) ↦ b • x`. -/
  act : B → X → X
  /-- The factor system `(b, b') ↦ b × b'`. -/
  factor : B → B → X
  /-- Normalization `x^1 = x`. -/
  corr_one : ∀ x : X, corr x 1 = x
  /-- Normalization `0^b = 0`. -/
  zero_corr : ∀ b : B, corr 0 b = 0
  /-- Normalization `1 • x = x`. -/
  one_act : ∀ x : X, act 1 x = x
  /-- Normalization `b • 0 = 0`. -/
  act_zero : ∀ b : B, act b 0 = 0
  /-- Normalization `1 × b = 0`. -/
  one_factor : ∀ b : B, factor 1 b = 0
  /-- Normalization `b × 1 = 0`. -/
  factor_one : ∀ b : B, factor b 1 = 0
  /-- Associativity compatibility condition for `(corr, act, factor)`. -/
  assoc_cond : ∀ (x x' x'' : X) (b b' b'' : B),
    corr (x + act b (corr (x' + act b' x'' + factor b' b'') (b' * b'')) + factor b (b' * b''))
      (b * b' * b'') =
    corr (corr (x + act b x' + factor b b') (b * b') + act (b * b') x'' + factor (b * b') b'')
      (b * b' * b'')
  /-- Compatibility `(b • x)^b = b • x`. -/
  corr_act : ∀ (b : B) (x : X), corr (act b x) b = act b x
  /-- Compatibility `(b × b')^(b * b') = b × b'`. -/
  corr_factor : ∀ (b b' : B), corr (factor b b') (b * b') = factor b b'

namespace PseudoAction

section Identities

variable {X B : Type u} [AddMonoid X] [Monoid B] (P : PseudoAction X B)

attribute [simp] corr_one zero_corr one_act act_zero one_factor factor_one corr_act corr_factor

/-- Idempotence of the correction system: `(x^b)^b = x^b`. -/
@[simp, grind =]
theorem corr_corr (x : X) (b : B) : P.corr (P.corr x b) b = P.corr x b := by
  have h := P.assoc_cond x 0 0 b 1 1
  simpa using h.symm

/-- Equation `(x + y)^b = (x + y^b)^b`. -/
theorem corr_add_right (x y : X) (b : B) :
    P.corr (x + y) b = P.corr (x + P.corr y b) b := by
  have h := P.assoc_cond x y 0 1 1 b
  simpa using h.symm

/-- Equation `(x^b + b • y)^b = (x + (b • y)^b)^b`. -/
theorem corr_corr_add_act (x y : X) (b : B) :
    P.corr (P.corr x b + P.act b y) b = P.corr (x + P.corr (P.act b y) b) b := by
  have h := P.assoc_cond x 0 y 1 b 1
  simpa using h.symm

/-- Equation `(b • (x + y))^b = ((b • x)^b + b • y)^b`. -/
theorem corr_act_add_aux (b : B) (x y : X) :
    P.corr (P.act b (x + y)) b = P.corr (P.corr (P.act b x) b + P.act b y) b := by
  have h := P.assoc_cond 0 x y b 1 1
  simpa using h

/-- Equation `(b • (x + y))^b = (b • x + b • y)^b`. -/
theorem corr_act_add (b : B) (x y : X) :
    P.corr (P.act b (x + y)) b = P.corr (P.act b x + P.act b y) b := by
  rw [P.corr_act_add_aux, P.corr_act]

/-- Factor system cocycle identity obtained at `x = x' = x'' = 0`:
`(b • (b' × b'')^(b'*b'') + b × (b'*b''))^(b*b'*b'') = ((b × b')^(b*b') + (b*b') × b'')^(b*b'*b'')`.
-/
theorem factor_cocycle_corr (b b' b'' : B) :
    P.corr (P.act b (P.corr (P.factor b' b'') (b' * b'')) + P.factor b (b' * b''))
        (b * b' * b'') =
      P.corr (P.corr (P.factor b b') (b * b') + P.factor (b * b') b'') (b * b' * b'') := by
  have h := P.assoc_cond 0 0 0 b b' b''
  simpa using h

/-- Simplified cocycle identity for `factor`:
`(b • (b' × b'') + b × (b'*b''))^(b*b'*b'') = (b × b' + (b*b') × b'')^(b*b'*b'')`. -/
theorem factor_cocycle (b b' b'' : B) :
    P.corr (P.act b (P.factor b' b'') + P.factor b (b' * b'')) (b * b' * b'') =
      P.corr (P.factor b b' + P.factor (b * b') b'') (b * b' * b'') := by
  simpa using P.factor_cocycle_corr b b' b''

/-- Identity `(x^b + b × b')^(b*b') = (x + b × b')^(b*b')`. -/
theorem corr_add_factor (x : X) (b b' : B) :
    P.corr (P.corr x b + P.factor b b') (b * b') =
      P.corr (x + P.factor b b') (b * b') := by
  have h := P.assoc_cond 0 x 0 1 b b'
  simpa using h.symm

/-- Conjugation-type identity for nested pre-actions:
`(b • (b' • x)^b' + b × b')^(b*b') = ((b × b')^(b*b') + (b*b') • x)^(b*b')`. -/
theorem act_act_corr (b b' : B) (x : X) :
    P.corr (P.act b (P.corr (P.act b' x) b') + P.factor b b') (b * b') =
      P.corr (P.corr (P.factor b b') (b * b') + P.act (b * b') x) (b * b') := by
  have h := P.assoc_cond 0 0 x b b' 1
  simpa using h

end Identities

section GroupSpecializations

/-- If `X` is right cancellative and `B` is a group, then the correction system is trivial
(`x^b = x`). -/
theorem corr_eq_self_of_isRightCancel {X B : Type u} [AddMonoid X] [IsRightCancelAdd X]
    [Group B] (P : PseudoAction X B) (x : X) (b : B) : P.corr x b = x := by
  have h := P.corr_add_factor x b b⁻¹
  rw [mul_inv_cancel, P.corr_one, P.corr_one] at h
  exact add_right_cancel h

/-- For groups `X` and `B`, `b • (b' • x) = (b × b') + (b * b') • x - (b × b')`. -/
theorem act_act_eq_conj {X B : Type u} [AddGroup X] [Group B]
    (P : PseudoAction X B) (b b' : B) (x : X) :
    P.act b (P.act b' x) = P.factor b b' + P.act (b * b') x - P.factor b b' := by
  have h := P.act_act_corr b b' x
  simp only [P.corr_act, P.corr_factor] at h
  rw [P.corr_eq_self_of_isRightCancel, P.corr_eq_self_of_isRightCancel] at h
  exact eq_sub_of_add_eq h

end GroupSpecializations

end PseudoAction

section Category

open CategoryTheory

/-- A morphism of pseudo-actions is a pair `(f, g)` of monoid homomorphisms `f : X →+ X'` and
`g : B →* B'` preserving the correction system, pre-action, and factor system. -/
@[ext]
structure PseudoActionHom {X B X' B' : Type u}
    [AddMonoid X] [Monoid B] [AddMonoid X'] [Monoid B']
    (P : PseudoAction X B) (P' : PseudoAction X' B') where
  /-- Additive monoid homomorphism `X →+ X'`. -/
  f : X →+ X'
  /-- Multiplicative monoid homomorphism `B →* B'`. -/
  g : B →* B'
  /-- Preservation of the correction system. -/
  map_corr : ∀ (x : X) (b : B), f (P.corr x b) = P'.corr (f x) (g b)
  /-- Preservation of the pre-action. -/
  map_act : ∀ (b : B) (x : X), f (P.act b x) = P'.act (g b) (f x)
  /-- Preservation of the factor system. -/
  map_factor : ∀ (b b' : B), f (P.factor b b') = P'.factor (g b) (g b')

namespace PseudoActionHom

attribute [simp] map_corr map_act map_factor

/-- Preservation of the synthetic addition first coordinate under a pseudo-action morphism. -/
theorem map_synthetic_fst {X B X' B' : Type u}
    [AddMonoid X] [Monoid B] [AddMonoid X'] [Monoid B']
    {P : PseudoAction X B} {P' : PseudoAction X' B'}
    (h : PseudoActionHom P P') (x x' : X) (b b' : B) :
    h.f (P.corr (x + P.act b x' + P.factor b b') (b * b')) =
      P'.corr (h.f x + P'.act (h.g b) (h.f x') + P'.factor (h.g b) (h.g b'))
        (h.g (b * b')) := by
  simp [h.map_corr, map_add, h.map_act, h.map_factor]

/-- The identity morphism of a pseudo-action. -/
def id {X B : Type u} [AddMonoid X] [Monoid B] (P : PseudoAction X B) :
    PseudoActionHom P P where
  f := AddMonoidHom.id X
  g := MonoidHom.id B
  map_corr _ _ := rfl
  map_act _ _ := rfl
  map_factor _ _ := rfl

/-- Composition of morphisms of pseudo-actions. -/
def comp {X B X' B' X'' B'' : Type u}
    [AddMonoid X] [Monoid B] [AddMonoid X'] [Monoid B'] [AddMonoid X''] [Monoid B'']
    {P : PseudoAction X B} {P' : PseudoAction X' B'} {P'' : PseudoAction X'' B''}
    (ψ : PseudoActionHom P' P'') (φ : PseudoActionHom P P') :
    PseudoActionHom P P'' where
  f := ψ.f.comp φ.f
  g := ψ.g.comp φ.g
  map_corr x b := by simp [φ.map_corr, ψ.map_corr]
  map_act b x := by simp [φ.map_act, ψ.map_act]
  map_factor b b' := by simp [φ.map_factor, ψ.map_factor]

/-- First component of `PseudoActionHom.id`. -/
@[simp]
theorem id_f {X B : Type u} [AddMonoid X] [Monoid B] (P : PseudoAction X B) :
    (id P).f = AddMonoidHom.id X := rfl

/-- Second component of `PseudoActionHom.id`. -/
@[simp]
theorem id_g {X B : Type u} [AddMonoid X] [Monoid B] (P : PseudoAction X B) :
    (id P).g = MonoidHom.id B := rfl

/-- First component of `PseudoActionHom.comp`. -/
@[simp]
theorem comp_f {X B X' B' X'' B'' : Type u}
    [AddMonoid X] [Monoid B] [AddMonoid X'] [Monoid B'] [AddMonoid X''] [Monoid B'']
    {P : PseudoAction X B} {P' : PseudoAction X' B'} {P'' : PseudoAction X'' B''}
    (ψ : PseudoActionHom P' P'') (φ : PseudoActionHom P P') :
    (comp ψ φ).f = ψ.f.comp φ.f := rfl

/-- Second component of `PseudoActionHom.comp`. -/
@[simp]
theorem comp_g {X B X' B' X'' B'' : Type u}
    [AddMonoid X] [Monoid B] [AddMonoid X'] [Monoid B'] [AddMonoid X''] [Monoid B'']
    {P : PseudoAction X B} {P' : PseudoAction X' B'} {P'' : PseudoAction X'' B''}
    (ψ : PseudoActionHom P' P'') (φ : PseudoActionHom P P') :
    (comp ψ φ).g = ψ.g.comp φ.g := rfl

end PseudoActionHom

/-- Objects of the category of pseudo-actions of monoids. -/
structure PseudoActionObj : Type (u + 1) where
  /-- The acted-on additive monoid `X`. -/
  X : Type u
  /-- The acting multiplicative monoid `B`. -/
  B : Type u
  [instX : AddMonoid X]
  [instB : Monoid B]
  /-- The pseudo-action structure on `(X, B)`. -/
  struct : PseudoAction X B

attribute [instance] PseudoActionObj.instX PseudoActionObj.instB

/-- Category instance on `PseudoActionObj`. -/
instance instCategoryPseudoActionObj : CategoryTheory.Category PseudoActionObj.{u} where
  Hom P Q := PseudoActionHom P.struct Q.struct
  id P := PseudoActionHom.id P.struct
  comp φ ψ := PseudoActionHom.comp ψ φ
  id_comp _ := by ext <;> rfl
  comp_id _ := by ext <;> rfl
  assoc _ _ _ := by ext <;> rfl

/-- First component of the identity morphism in `PseudoActionObj`. -/
@[simp]
theorem pseudoActionObj_id_f (P : PseudoActionObj.{u}) :
    (𝟙 P : P ⟶ P).f = AddMonoidHom.id P.X := rfl

/-- Second component of the identity morphism in `PseudoActionObj`. -/
@[simp]
theorem pseudoActionObj_id_g (P : PseudoActionObj.{u}) :
    (𝟙 P : P ⟶ P).g = MonoidHom.id P.B := rfl

/-- First component of morphism composition in `PseudoActionObj`. -/
@[simp]
theorem pseudoActionObj_comp_f {P Q R : PseudoActionObj.{u}} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    (φ ≫ ψ).f = ψ.f.comp φ.f := rfl

/-- Second component of morphism composition in `PseudoActionObj`. -/
@[simp]
theorem pseudoActionObj_comp_g {P Q R : PseudoActionObj.{u}} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    (φ ≫ ψ).g = ψ.g.comp φ.g := rfl

end Category

section Synthetic

variable {X B : Type u} [AddMonoid X] [Monoid B]

/-- The carrier `R_{ρ,φ,γ} = {(x, b) ∈ X × B | x^b = x}` of the synthetic semi-biproduct
associated to a pseudo-action `P`. -/
@[ext]
structure SyntheticCarrier (P : PseudoAction X B) where
  /-- First coordinate in `X`. -/
  fst : X
  /-- Second coordinate in `B`. -/
  snd : B
  /-- Defining fixed-point condition `fst ^ snd = fst`. -/
  corr_eq : P.corr fst snd = fst

namespace SyntheticCarrier

variable (P : PseudoAction X B)

attribute [simp] corr_eq

/-- Synthetic addition on `SyntheticCarrier P`. -/
instance : Add (SyntheticCarrier P) where
  add u v :=
    ⟨P.corr (u.fst + P.act u.snd v.fst + P.factor u.snd v.snd) (u.snd * v.snd),
      u.snd * v.snd,
      P.corr_corr _ _⟩

/-- Neutral element `(0, 1)` in `SyntheticCarrier P`. -/
instance : Zero (SyntheticCarrier P) where
  zero := ⟨0, 1, P.zero_corr 1⟩

/-- First coordinate of `0 : SyntheticCarrier P`. -/
@[simp, grind =]
theorem zero_fst : (0 : SyntheticCarrier P).fst = 0 := rfl

/-- Second coordinate of `0 : SyntheticCarrier P`. -/
@[simp, grind =]
theorem zero_snd : (0 : SyntheticCarrier P).snd = 1 := rfl

/-- First coordinate of `u + v` in `SyntheticCarrier P`. -/
@[simp, grind =]
theorem add_fst (u v : SyntheticCarrier P) :
    (u + v).fst = P.corr (u.fst + P.act u.snd v.fst + P.factor u.snd v.snd) (u.snd * v.snd) :=
  rfl

/-- Second coordinate of `u + v` in `SyntheticCarrier P`. -/
@[simp, grind =]
theorem add_snd (u v : SyntheticCarrier P) : (u + v).snd = u.snd * v.snd := rfl

/-- Additive monoid structure on `SyntheticCarrier P`. -/
instance instAddMonoid : AddMonoid (SyntheticCarrier P) where
  add_assoc u v w := by
    ext
    · simp only [add_fst, add_snd]
      rw [← mul_assoc]
      exact (P.assoc_cond u.fst v.fst w.fst u.snd v.snd w.snd).symm
    · simp [mul_assoc]
  zero_add u := by
    ext
    · simp
    · simp
  add_zero u := by
    ext
    · simp
    · simp
  nsmul := nsmulRec

/-- The inclusion homomorphism `⟨1, 0⟩ : X →+ SyntheticCarrier P`, sending `x` to `(x, 1)`. -/
def inlHom : X →+ SyntheticCarrier P where
  toFun x := ⟨x, 1, P.corr_one x⟩
  map_zero' := rfl
  map_add' x y := by ext <;> simp

/-- First coordinate of `inlHom P x`. -/
@[simp, grind =]
theorem inlHom_apply_fst (x : X) : (inlHom P x).fst = x := rfl

/-- Second coordinate of `inlHom P x`. -/
@[simp, grind =]
theorem inlHom_apply_snd (x : X) : (inlHom P x).snd = 1 := rfl

/-- The projection homomorphism `π_B : SyntheticCarrier P →+ Additive B`. -/
def projBHom : SyntheticCarrier P →+ Additive B where
  toFun u := Additive.ofMul u.snd
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation formula for `projBHom P u`. -/
@[simp, grind =]
theorem projBHom_apply (u : SyntheticCarrier P) :
    projBHom P u = Additive.ofMul u.snd := rfl

/-- The zero-preserving retraction `π_X : ZeroHom (SyntheticCarrier P) X`. -/
def projXHom : ZeroHom (SyntheticCarrier P) X where
  toFun u := u.fst
  map_zero' := rfl

/-- Evaluation formula for `projXHom P u`. -/
@[simp, grind =]
theorem projXHom_apply (u : SyntheticCarrier P) : projXHom P u = u.fst := rfl

/-- The zero-preserving section `⟨0, 1⟩ : ZeroHom (Additive B) (SyntheticCarrier P)`. -/
def inrHom : ZeroHom (Additive B) (SyntheticCarrier P) where
  toFun b := ⟨0, Additive.toMul b, P.zero_corr (Additive.toMul b)⟩
  map_zero' := rfl

/-- First coordinate of `inrHom P b`. -/
@[simp, grind =]
theorem inrHom_apply_fst (b : Additive B) : (inrHom P b).fst = 0 := rfl

/-- Second coordinate of `inrHom P b`. -/
@[simp, grind =]
theorem inrHom_apply_snd (b : Additive B) : (inrHom P b).snd = Additive.toMul b := rfl

/-- The synthetic semi-biproduct constructed from a pseudo-action `P`. -/
def semiBiproduct : SemiBiproduct X (SyntheticCarrier P) (Additive B) where
  k := inlHom P
  p := projBHom P
  q := projXHom P
  s := inrHom P
  p_s _ := rfl
  q_k _ := rfl
  k_q_add_s_p u := by ext <;> simp
  p_k _ := rfl
  q_s _ := rfl

/-- Inclusion map `k` of `SyntheticCarrier.semiBiproduct P`. -/
@[simp]
theorem semiBiproduct_k : (semiBiproduct P).k = inlHom P := rfl

/-- Projection map `p` of `SyntheticCarrier.semiBiproduct P`. -/
@[simp]
theorem semiBiproduct_p : (semiBiproduct P).p = projBHom P := rfl

/-- Retraction map `q` of `SyntheticCarrier.semiBiproduct P`. -/
@[simp]
theorem semiBiproduct_q : (semiBiproduct P).q = projXHom P := rfl

/-- Section map `s` of `SyntheticCarrier.semiBiproduct P`. -/
@[simp]
theorem semiBiproduct_s : (semiBiproduct P).s = inrHom P := rfl

end SyntheticCarrier

end Synthetic

end Papers.arxiv_2109_06278
