module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Martins-Ferreira, "Semi-biproducts
   of monoids", arXiv:2109.06278, https://arxiv.org/abs/2109.06278. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Set.Image

/-!
# Semi-Biproducts of Monoids

This module formalizes semi-biproducts of monoids (`SemiBiproduct`), their associated pre-action,
correction system, and factor system, the structure decomposition theorem (`thm: semi-biproducts`),
Schreier extension characterization, morphisms of semi-biproducts, and the category
`SemiBiproductObj` of semi-biproducts of monoids from Sections 1, 2.1, 2.3, and 3 of Nelson
Martins-Ferreira's *Semi-biproducts of monoids* (`arXiv:2109.06278`).

## Main declarations

- `Papers.arxiv_2109_06278.SemiBiproduct`: diagram `(k, p, q, s)` of additive monoids
  `X`, `A`, `B` where `k : X →+ A` and `p : A →+ B` are monoid homomorphisms and
  `q : ZeroHom A X`, `s : ZeroHom B A` are zero-preserving maps satisfying the five
  semi-biproduct identities.
- `Papers.arxiv_2109_06278.SemiBiproduct.act`, `corr`, `factor`: extracted pre-action,
  correction system, and factor system.
- `Papers.arxiv_2109_06278.SemiBiproduct.add_eq`, `add_eq_corr`, `beta`, `beta_injective`,
  `mem_range_beta_iff`, `alpha`, `equivImSet`, `q_corr_p`: decomposition and bijection theorems.
- `Papers.arxiv_2109_06278.SemiBiproduct.IsSchreierExtension`,
  `SemiBiproduct.isSchreierExtension_iff_corr_eq`, `SemiBiproduct.factor_eq_zero_of_s_add`,
  `schreierSemiBiproduct`: Schreier extension characterization and constructor.
- `Papers.arxiv_2109_06278.SemiBiproductHom`,
  `Papers.arxiv_2109_06278.SemiBiproductObj`: morphisms and category of semi-biproducts.

## Source correspondence

- Diagram `` and defining conditions: `SemiBiproduct`.
- Theorem ``: `SemiBiproduct.act`, `SemiBiproduct.corr`,
  `SemiBiproduct.factor`, `SemiBiproduct.add_eq`, `SemiBiproduct.add_eq_corr`,
  `SemiBiproduct.beta`, `SemiBiproduct.beta_injective`, `SemiBiproduct.mem_range_beta_iff`,
  `SemiBiproduct.alpha`, `SemiBiproduct.equivImSet`, `SemiBiproduct.q_corr_p`.
- Sections 1 and 3 (``–``, ``):
  `SemiBiproduct.IsSchreierExtension`, `SemiBiproduct.isSchreierExtension_def`,
  `SemiBiproduct.isSchreierExtension_iff_corr_eq`, `SemiBiproduct.factor_eq_zero_of_s_add`,
  `schreierSemiBiproduct`.
- Diagram ``: `SemiBiproductHom`, `SemiBiproductObj`.

## Formalization Notes

None in this module (in the proof of Theorem ``, the source
print `s(pa+pa')` is a harmless notation slip for `s(p(a)p(a'))`; the theorem statement is exact).
-/

@[expose] public section

namespace Papers.arxiv_2109_06278

universe u

/-- A semi-biproduct of monoids consists of monoid homomorphisms `k : X →+ A` and `p : A →+ B`
together with zero-preserving maps `q : ZeroHom A X` and `s : ZeroHom B A` satisfying the five
biproduct identities `p ∘ s = id`, `q ∘ k = id`, `k ∘ q + s ∘ p = id`, `p ∘ k = 0`, and
`q ∘ s = 0`. -/
@[ext]
structure SemiBiproduct (X A B : Type u) [AddMonoid X] [AddMonoid A] [AddMonoid B] where
  /-- The kernel-side monoid homomorphism `k : X →+ A`. -/
  k : X →+ A
  /-- The cokernel-side monoid homomorphism `p : A →+ B`. -/
  p : A →+ B
  /-- The zero-preserving retraction `q : ZeroHom A X`. -/
  q : ZeroHom A X
  /-- The zero-preserving section `s : ZeroHom B A`. -/
  s : ZeroHom B A
  /-- `p ∘ s = id_B`. -/
  p_s : ∀ b : B, p (s b) = b
  /-- `q ∘ k = id_X`. -/
  q_k : ∀ x : X, q (k x) = x
  /-- `k ∘ q + s ∘ p = id_A`. -/
  k_q_add_s_p : ∀ a : A, k (q a) + s (p a) = a
  /-- `p ∘ k = 0`. -/
  p_k : ∀ x : X, p (k x) = 0
  /-- `q ∘ s = 0`. -/
  q_s : ∀ b : B, q (s b) = 0

namespace SemiBiproduct

section Operations

variable {X A B : Type u} [AddMonoid X] [AddMonoid A] [AddMonoid B]
variable (S : SemiBiproduct X A B)

attribute [simp] p_s q_k k_q_add_s_p p_k q_s

/-- The pre-action `b • x = q (s b + k x)` extracted from a semi-biproduct. -/
def act (b : B) (x : X) : X :=
  S.q (S.s b + S.k x)

/-- Definitional formula for `SemiBiproduct.act`. -/
theorem act_def (b : B) (x : X) : S.act b x = S.q (S.s b + S.k x) := rfl

/-- The correction system `x^b = q (k x + s b)` extracted from a semi-biproduct. -/
def corr (x : X) (b : B) : X :=
  S.q (S.k x + S.s b)

/-- Definitional formula for `SemiBiproduct.corr`. -/
theorem corr_def (x : X) (b : B) : S.corr x b = S.q (S.k x + S.s b) := rfl

/-- The factor system `b × b' = q (s b + s b')` extracted from a semi-biproduct. -/
def factor (b b' : B) : X :=
  S.q (S.s b + S.s b')

/-- Definitional formula for `SemiBiproduct.factor`. -/
theorem factor_def (b b' : B) : S.factor b b' = S.q (S.s b + S.s b') := rfl

/-- `0 • x = x` in any semi-biproduct. -/
@[simp, grind =]
theorem zero_act (x : X) : S.act 0 x = x := by
  simp [act]

/-- `b • 0 = 0` in any semi-biproduct. -/
@[simp, grind =]
theorem act_zero (b : B) : S.act b 0 = 0 := by
  simp [act]

/-- `x^0 = x` in any semi-biproduct. -/
@[simp, grind =]
theorem corr_zero (x : X) : S.corr x 0 = x := by
  simp [corr]

/-- `0^b = 0` in any semi-biproduct. -/
@[simp, grind =]
theorem zero_corr (b : B) : S.corr 0 b = 0 := by
  simp [corr]

/-- `0 × b = 0` in any semi-biproduct. -/
@[simp, grind =]
theorem zero_factor (b : B) : S.factor 0 b = 0 := by
  simp [factor]

/-- `b × 0 = 0` in any semi-biproduct. -/
@[simp, grind =]
theorem factor_zero (b : B) : S.factor b 0 = 0 := by
  simp [factor]

/-- `q a = q(a)^{p(a)}` for every `a : A`. -/
theorem q_corr_p (a : A) : S.q a = S.corr (S.q a) (S.p a) := by
  rw [corr_def, S.k_q_add_s_p]

/-- `k x + s b = k (x^b) + s b` for every `x : X` and `b : B`. -/
theorem k_add_s_eq (x : X) (b : B) :
    S.k x + S.s b = S.k (S.corr x b) + S.s b := by
  have h := (S.k_q_add_s_p (S.k x + S.s b)).symm
  rw [map_add S.p, S.p_k, S.p_s, zero_add] at h
  exact h

/-- `s b + k x = k (b • x) + s b` for every `b : B` and `x : X`. -/
theorem s_add_k_eq (b : B) (x : X) :
    S.s b + S.k x = S.k (S.act b x) + S.s b := by
  have h := (S.k_q_add_s_p (S.s b + S.k x)).symm
  rw [map_add S.p, S.p_s, S.p_k, add_zero] at h
  exact h

/-- `s b + s b' = k (b × b') + s (b + b')` for every `b, b' : B`. -/
theorem s_add_s_eq (b b' : B) :
    S.s b + S.s b' = S.k (S.factor b b') + S.s (b + b') := by
  have h := (S.k_q_add_s_p (S.s b + S.s b')).symm
  rw [map_add S.p, S.p_s, S.p_s] at h
  exact h

/-- Addition formula in `A` in terms of `q`, `p`, `act`, and `factor`. -/
theorem add_eq (a a' : A) :
    a + a' =
      S.k (S.q a + S.act (S.p a) (S.q a') + S.factor (S.p a) (S.p a')) +
        S.s (S.p (a + a')) := by
  calc
    a + a' = S.k (S.q a) + S.s (S.p a) + (S.k (S.q a') + S.s (S.p a')) := by
      rw [S.k_q_add_s_p, S.k_q_add_s_p]
    _ = S.k (S.q a) + (S.s (S.p a) + S.k (S.q a')) + S.s (S.p a') := by
      simp only [add_assoc]
    _ = S.k (S.q a) + (S.k (S.act (S.p a) (S.q a')) + S.s (S.p a)) + S.s (S.p a') := by
      rw [S.s_add_k_eq]
    _ = S.k (S.q a) + S.k (S.act (S.p a) (S.q a')) + (S.s (S.p a) + S.s (S.p a')) := by
      simp only [add_assoc]
    _ = S.k (S.q a) + S.k (S.act (S.p a) (S.q a')) +
          (S.k (S.factor (S.p a) (S.p a')) + S.s (S.p a + S.p a')) := by
      rw [S.s_add_s_eq]
    _ = S.k (S.q a + S.act (S.p a) (S.q a') + S.factor (S.p a) (S.p a')) +
          S.s (S.p (a + a')) := by
      simp only [map_add, add_assoc]

/-- Corrected normal-form addition formula `a + a' = k (u^v) + s v`. -/
theorem add_eq_corr (a a' : A) :
    let u := S.q a + S.act (S.p a) (S.q a') + S.factor (S.p a) (S.p a')
    let v := S.p (a + a')
    a + a' = S.k (S.corr u v) + S.s v := by
  intro u v
  rw [S.add_eq a a']
  exact S.k_add_s_eq u v

/-- The canonical embedding `β : A → X × B` given by `a ↦ (q a, p a)`. -/
def beta (a : A) : X × B :=
  (S.q a, S.p a)

/-- Coordinate formula for `SemiBiproduct.beta`. -/
@[simp, grind =]
theorem beta_apply (a : A) : S.beta a = (S.q a, S.p a) := rfl

/-- `SemiBiproduct.beta` is always injective. -/
theorem beta_injective : Function.Injective S.beta := by
  intro a a' h
  have hq : S.q a = S.q a' := congrArg Prod.fst h
  have hp : S.p a = S.p a' := congrArg Prod.snd h
  calc
    a = S.k (S.q a) + S.s (S.p a) := (S.k_q_add_s_p a).symm
    _ = S.k (S.q a') + S.s (S.p a') := by rw [hq, hp]
    _ = a' := S.k_q_add_s_p a'

/-- The image subset `{(x^b, b) | (x, b) ∈ X × B} ⊆ X × B`. -/
def imSet : Set (X × B) :=
  {p | ∃ x : X, p.1 = S.corr x p.2}

/-- Membership characterization for `SemiBiproduct.imSet`. -/
theorem mem_imSet_iff (y : X) (b : B) :
    (y, b) ∈ S.imSet ↔ ∃ x : X, y = S.corr x b := Iff.rfl

/-- An element `(y, b) ∈ X × B` lies in the range of `β` if and only if `y = x^b` for some
`x : X`. -/
theorem mem_range_beta_iff (y : X) (b : B) :
    (y, b) ∈ Set.range S.beta ↔ ∃ x : X, y = S.corr x b := by
  constructor
  · rintro ⟨a, ha⟩
    have hq : S.q a = y := congrArg Prod.fst ha
    have hp : S.p a = b := congrArg Prod.snd ha
    refine ⟨S.q a, ?_⟩
    rw [← hq, ← hp]
    exact S.q_corr_p a
  · rintro ⟨x, rfl⟩
    refine ⟨S.k x + S.s b, ?_⟩
    ext
    · simp [beta, corr]
    · simp [beta]

/-- For `(y, b) ∈ imSet`, the map `α (y, b) = k y + s b`. -/
def alpha (yb : S.imSet) : A :=
  S.k yb.1.1 + S.s yb.1.2

/-- Coordinate formula for `SemiBiproduct.alpha`. -/
@[simp, grind =]
theorem alpha_apply (yb : S.imSet) : S.alpha yb = S.k yb.1.1 + S.s yb.1.2 := rfl

/-- On `(x^b, b)`, `α` also satisfies `α (x^b, b) = k x + s b`. -/
theorem alpha_corr_eq (x : X) (b : B) :
    S.alpha ⟨(S.corr x b, b), ⟨x, rfl⟩⟩ = S.k x + S.s b := by
  simp [alpha, (S.k_add_s_eq x b).symm]

/-- The bijection `A ≃ {(x^b, b) | (x, b) ∈ X × B}` induced by `β` and `α`. -/
def equivImSet : A ≃ S.imSet where
  toFun a := ⟨S.beta a, S.q a, S.q_corr_p a⟩
  invFun := S.alpha
  left_inv a := by simp [alpha, beta]
  right_inv := by
    rintro ⟨⟨y, b⟩, h⟩
    rcases h with ⟨x, hxy⟩
    dsimp only at hxy
    subst hxy
    ext
    · have hp : S.p (S.k x + S.s b) = b := by simp
      simpa [alpha, beta, corr_def, hp] using (S.q_corr_p (S.k x + S.s b)).symm
    · simp [alpha, beta]

/-- Underlying pair of `S.equivImSet a`. -/
@[simp, grind =]
theorem equivImSet_apply (a : A) :
    (S.equivImSet a).1 = (S.q a, S.p a) := rfl

/-- Inverse of `S.equivImSet` evaluates as `k y + s b`. -/
@[simp, grind =]
theorem equivImSet_symm_apply (yb : S.imSet) :
    S.equivImSet.symm yb = S.k yb.1.1 + S.s yb.1.2 := rfl

end Operations

section Schreier

/-- A semi-biproduct is a Schreier extension if `(x, b) ↦ k x + s b` is bijective. -/
def IsSchreierExtension {X A B : Type u} [AddMonoid X] [AddMonoid A] [AddMonoid B]
    (S : SemiBiproduct X A B) : Prop :=
  Function.Bijective (fun xb : X × B ↦ S.k xb.1 + S.s xb.2)

/-- Definitional characterization of `SemiBiproduct.IsSchreierExtension`. -/
theorem isSchreierExtension_def {X A B : Type u} [AddMonoid X] [AddMonoid A] [AddMonoid B]
    (S : SemiBiproduct X A B) :
    S.IsSchreierExtension ↔ Function.Bijective (fun xb : X × B ↦ S.k xb.1 + S.s xb.2) :=
  Iff.rfl

/-- A semi-biproduct is a Schreier extension if and only if its correction system is trivial. -/
theorem isSchreierExtension_iff_corr_eq {X A B : Type u}
    [AddMonoid X] [AddMonoid A] [AddMonoid B] (S : SemiBiproduct X A B) :
    S.IsSchreierExtension ↔ ∀ (x : X) (b : B), S.corr x b = x := by
  constructor
  · intro hbij x b
    have heq :
        (fun xb : X × B ↦ S.k xb.1 + S.s xb.2) (x, b) =
          (fun xb : X × B ↦ S.k xb.1 + S.s xb.2) (S.corr x b, b) :=
      S.k_add_s_eq x b
    have hinj := hbij.1 heq
    exact (congrArg Prod.fst hinj).symm
  · intro hcorr
    refine ⟨fun xb₁ xb₂ h ↦ ?_, fun a ↦ ⟨(S.q a, S.p a), S.k_q_add_s_p a⟩⟩
    have hq : S.q (S.k xb₁.1 + S.s xb₁.2) = S.q (S.k xb₂.1 + S.s xb₂.2) := congrArg S.q h
    have hp : S.p (S.k xb₁.1 + S.s xb₁.2) = S.p (S.k xb₂.1 + S.s xb₂.2) := congrArg S.p h
    change S.corr xb₁.1 xb₁.2 = S.corr xb₂.1 xb₂.2 at hq
    rw [hcorr, hcorr] at hq
    simp only [map_add, S.p_k, S.p_s, zero_add] at hp
    exact Prod.ext hq hp

/-- If `s` is a monoid homomorphism in a semi-biproduct (Schreier split extension), then the
factor system vanishes identically (`b × b' = 0`). -/
theorem factor_eq_zero_of_s_add {X A B : Type u} [AddMonoid X] [AddMonoid A]
    [AddMonoid B] (S : SemiBiproduct X A B)
    (hs : ∀ b b' : B, S.s (b + b') = S.s b + S.s b') (b b' : B) :
    S.factor b b' = 0 := by
  rw [SemiBiproduct.factor_def, ← hs b b', S.q_s]

end Schreier

end SemiBiproduct

section SchreierConstructor

/-- Every Schreier extension `(k, p, s)` (with `p ∘ k = 0`, zero-preserving section `p ∘ s = id`,
and `(x, b) ↦ k x + s b` bijective) forms a `SemiBiproduct`. -/
noncomputable def schreierSemiBiproduct {X A B : Type u} [AddMonoid X] [AddMonoid A] [AddMonoid B]
    (k : X →+ A) (p : A →+ B) (s : ZeroHom B A)
    (p_s : ∀ b : B, p (s b) = b) (p_k : ∀ x : X, p (k x) = 0)
    (hbij : Function.Bijective (fun xb : X × B ↦ k xb.1 + s xb.2)) :
    SemiBiproduct X A B :=
  let e : X × B ≃ A := Equiv.ofBijective _ hbij
  have he : ∀ x b, e (x, b) = k x + s b := fun _ _ ↦ rfl
  have hzero : e (0, 0) = 0 := by simp [he]
  have hsymm_zero : e.symm 0 = (0, 0) := by
    apply e.injective
    rw [e.apply_symm_apply, hzero]
  let q : ZeroHom A X :=
    { toFun := fun a ↦ (e.symm a).1
      map_zero' := by simp [hsymm_zero] }
  have hp_symm : ∀ a : A, (e.symm a).2 = p a := fun a ↦ by
    have ha : k (e.symm a).1 + s (e.symm a).2 = a := e.apply_symm_apply a
    have hp := congrArg p ha
    rw [map_add p, p_k, zero_add, p_s] at hp
    exact hp
  { k := k
    p := p
    q := q
    s := s
    p_s := p_s
    q_k := fun x ↦ by
      have hkx : e (x, 0) = k x := by simp [he]
      have hsymm : e.symm (k x) = (x, 0) := by
        apply e.injective
        rw [e.apply_symm_apply, hkx]
      change (e.symm (k x)).1 = x
      rw [hsymm]
    k_q_add_s_p := fun a ↦ by
      change k (e.symm a).1 + s (p a) = a
      rw [← hp_symm a]
      exact e.apply_symm_apply a
    p_k := p_k
    q_s := fun b ↦ by
      have hsb : e (0, b) = s b := by simp [he]
      have hsymm : e.symm (s b) = (0, b) := by
        apply e.injective
        rw [e.apply_symm_apply, hsb]
      change (e.symm (s b)).1 = 0
      rw [hsymm] }

/-- `schreierSemiBiproduct` has trivial correction system `x^b = x`. -/
@[simp]
theorem schreierSemiBiproduct_corr {X A B : Type u} [AddMonoid X] [AddMonoid A] [AddMonoid B]
    (k : X →+ A) (p : A →+ B) (s : ZeroHom B A)
    (p_s : ∀ b : B, p (s b) = b) (p_k : ∀ x : X, p (k x) = 0)
    (hbij : Function.Bijective (fun xb : X × B ↦ k xb.1 + s xb.2)) (x : X) (b : B) :
    (schreierSemiBiproduct k p s p_s p_k hbij).corr x b = x := by
  have hS : (schreierSemiBiproduct k p s p_s p_k hbij).IsSchreierExtension := hbij
  exact (SemiBiproduct.isSchreierExtension_iff_corr_eq _).mp hS x b

/-- `schreierSemiBiproduct` is a Schreier extension. -/
theorem schreierSemiBiproduct_isSchreierExtension {X A B : Type u}
    [AddMonoid X] [AddMonoid A] [AddMonoid B]
    (k : X →+ A) (p : A →+ B) (s : ZeroHom B A)
    (p_s : ∀ b : B, p (s b) = b) (p_k : ∀ x : X, p (k x) = 0)
    (hbij : Function.Bijective (fun xb : X × B ↦ k xb.1 + s xb.2)) :
    (schreierSemiBiproduct k p s p_s p_k hbij).IsSchreierExtension :=
  hbij

end SchreierConstructor

section Category

open CategoryTheory

/-- A morphism of semi-biproducts is a triple `(f₁, f₂, f₃)` of monoid homomorphisms commuting
with `k`, `p`, `s`, and `q`. -/
@[ext]
structure SemiBiproductHom {X A B X' A' B' : Type u}
    [AddMonoid X] [AddMonoid A] [AddMonoid B]
    [AddMonoid X'] [AddMonoid A'] [AddMonoid B']
    (S : SemiBiproduct X A B) (S' : SemiBiproduct X' A' B') where
  /-- Homomorphism on the first component `X →+ X'`. -/
  f₁ : X →+ X'
  /-- Homomorphism on the middle component `A →+ A'`. -/
  f₂ : A →+ A'
  /-- Homomorphism on the second component `B →+ B'`. -/
  f₃ : B →+ B'
  /-- Compatibility `f₂ ∘ k = k' ∘ f₁`. -/
  comm_k : ∀ x : X, f₂ (S.k x) = S'.k (f₁ x)
  /-- Compatibility `p' ∘ f₂ = f₃ ∘ p`. -/
  comm_p : ∀ a : A, S'.p (f₂ a) = f₃ (S.p a)
  /-- Compatibility `f₂ ∘ s = s' ∘ f₃`. -/
  comm_s : ∀ b : B, f₂ (S.s b) = S'.s (f₃ b)
  /-- Compatibility `q' ∘ f₂ = f₁ ∘ q`. -/
  comm_q : ∀ a : A, S'.q (f₂ a) = f₁ (S.q a)

namespace SemiBiproductHom

attribute [simp] comm_k comm_p comm_s comm_q

/-- The identity morphism on a semi-biproduct. -/
def id {X A B : Type u} [AddMonoid X] [AddMonoid A] [AddMonoid B]
    (S : SemiBiproduct X A B) : SemiBiproductHom S S where
  f₁ := AddMonoidHom.id X
  f₂ := AddMonoidHom.id A
  f₃ := AddMonoidHom.id B
  comm_k _ := rfl
  comm_p _ := rfl
  comm_s _ := rfl
  comm_q _ := rfl

/-- Composition of morphisms of semi-biproducts. -/
def comp {X A B X' A' B' X'' A'' B'' : Type u}
    [AddMonoid X] [AddMonoid A] [AddMonoid B]
    [AddMonoid X'] [AddMonoid A'] [AddMonoid B']
    [AddMonoid X''] [AddMonoid A''] [AddMonoid B'']
    {S : SemiBiproduct X A B} {S' : SemiBiproduct X' A' B'}
    {S'' : SemiBiproduct X'' A'' B''}
    (g : SemiBiproductHom S' S'') (f : SemiBiproductHom S S') :
    SemiBiproductHom S S'' where
  f₁ := g.f₁.comp f.f₁
  f₂ := g.f₂.comp f.f₂
  f₃ := g.f₃.comp f.f₃
  comm_k x := by simp [f.comm_k, g.comm_k]
  comm_p a := by simp [g.comm_p, f.comm_p]
  comm_s b := by simp [f.comm_s, g.comm_s]
  comm_q a := by simp [g.comm_q, f.comm_q]

/-- `f₁` component of `SemiBiproductHom.id`. -/
@[simp]
theorem id_f₁ {X A B : Type u} [AddMonoid X] [AddMonoid A] [AddMonoid B]
    (S : SemiBiproduct X A B) : (id S).f₁ = AddMonoidHom.id X := rfl

/-- `f₂` component of `SemiBiproductHom.id`. -/
@[simp]
theorem id_f₂ {X A B : Type u} [AddMonoid X] [AddMonoid A] [AddMonoid B]
    (S : SemiBiproduct X A B) : (id S).f₂ = AddMonoidHom.id A := rfl

/-- `f₃` component of `SemiBiproductHom.id`. -/
@[simp]
theorem id_f₃ {X A B : Type u} [AddMonoid X] [AddMonoid A] [AddMonoid B]
    (S : SemiBiproduct X A B) : (id S).f₃ = AddMonoidHom.id B := rfl

/-- `f₁` component of `SemiBiproductHom.comp`. -/
@[simp]
theorem comp_f₁ {X A B X' A' B' X'' A'' B'' : Type u}
    [AddMonoid X] [AddMonoid A] [AddMonoid B]
    [AddMonoid X'] [AddMonoid A'] [AddMonoid B']
    [AddMonoid X''] [AddMonoid A''] [AddMonoid B'']
    {S : SemiBiproduct X A B} {S' : SemiBiproduct X' A' B'}
    {S'' : SemiBiproduct X'' A'' B''}
    (g : SemiBiproductHom S' S'') (f : SemiBiproductHom S S') :
    (comp g f).f₁ = g.f₁.comp f.f₁ := rfl

/-- `f₂` component of `SemiBiproductHom.comp`. -/
@[simp]
theorem comp_f₂ {X A B X' A' B' X'' A'' B'' : Type u}
    [AddMonoid X] [AddMonoid A] [AddMonoid B]
    [AddMonoid X'] [AddMonoid A'] [AddMonoid B']
    [AddMonoid X''] [AddMonoid A''] [AddMonoid B'']
    {S : SemiBiproduct X A B} {S' : SemiBiproduct X' A' B'}
    {S'' : SemiBiproduct X'' A'' B''}
    (g : SemiBiproductHom S' S'') (f : SemiBiproductHom S S') :
    (comp g f).f₂ = g.f₂.comp f.f₂ := rfl

/-- `f₃` component of `SemiBiproductHom.comp`. -/
@[simp]
theorem comp_f₃ {X A B X' A' B' X'' A'' B'' : Type u}
    [AddMonoid X] [AddMonoid A] [AddMonoid B]
    [AddMonoid X'] [AddMonoid A'] [AddMonoid B']
    [AddMonoid X''] [AddMonoid A''] [AddMonoid B'']
    {S : SemiBiproduct X A B} {S' : SemiBiproduct X' A' B'}
    {S'' : SemiBiproduct X'' A'' B''}
    (g : SemiBiproductHom S' S'') (f : SemiBiproductHom S S') :
    (comp g f).f₃ = g.f₃.comp f.f₃ := rfl

end SemiBiproductHom

/-- Objects of the category of semi-biproducts of monoids. -/
structure SemiBiproductObj : Type (u + 1) where
  /-- The kernel-side additive monoid `X`. -/
  X : Type u
  /-- The middle additive monoid `A`. -/
  A : Type u
  /-- The cokernel-side additive monoid `B`. -/
  B : Type u
  [instX : AddMonoid X]
  [instA : AddMonoid A]
  [instB : AddMonoid B]
  /-- The semi-biproduct structure `(X, A, B, p, k, q, s)`. -/
  struct : SemiBiproduct X A B

attribute [instance] SemiBiproductObj.instX SemiBiproductObj.instA SemiBiproductObj.instB

/-- Category instance on `SemiBiproductObj`. -/
instance instCategorySemiBiproductObj : CategoryTheory.Category SemiBiproductObj.{u} where
  Hom S T := SemiBiproductHom S.struct T.struct
  id S := SemiBiproductHom.id S.struct
  comp f g := SemiBiproductHom.comp g f
  id_comp _ := by ext <;> rfl
  comp_id _ := by ext <;> rfl
  assoc _ _ _ := by ext <;> rfl

/-- `f₁` component of the identity morphism in `SemiBiproductObj`. -/
@[simp]
theorem semiBiproductObj_id_f₁ (S : SemiBiproductObj.{u}) :
    (𝟙 S : S ⟶ S).f₁ = AddMonoidHom.id S.X := rfl

/-- `f₂` component of the identity morphism in `SemiBiproductObj`. -/
@[simp]
theorem semiBiproductObj_id_f₂ (S : SemiBiproductObj.{u}) :
    (𝟙 S : S ⟶ S).f₂ = AddMonoidHom.id S.A := rfl

/-- `f₃` component of the identity morphism in `SemiBiproductObj`. -/
@[simp]
theorem semiBiproductObj_id_f₃ (S : SemiBiproductObj.{u}) :
    (𝟙 S : S ⟶ S).f₃ = AddMonoidHom.id S.B := rfl

/-- `f₁` component of morphism composition in `SemiBiproductObj`. -/
@[simp]
theorem semiBiproductObj_comp_f₁ {S T U : SemiBiproductObj.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).f₁ = g.f₁.comp f.f₁ := rfl

/-- `f₂` component of morphism composition in `SemiBiproductObj`. -/
@[simp]
theorem semiBiproductObj_comp_f₂ {S T U : SemiBiproductObj.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).f₂ = g.f₂.comp f.f₂ := rfl

/-- `f₃` component of morphism composition in `SemiBiproductObj`. -/
@[simp]
theorem semiBiproductObj_comp_f₃ {S T U : SemiBiproductObj.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).f₃ = g.f₃.comp f.f₃ := rfl

end Category

end Papers.arxiv_2109_06278
