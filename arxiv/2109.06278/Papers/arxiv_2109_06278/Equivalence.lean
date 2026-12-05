module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Martins-Ferreira, "Semi-biproducts
   of monoids", arXiv:2109.06278, https://arxiv.org/abs/2109.06278. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Equivalence
public import Papers.arxiv_2109_06278.PseudoAction

/-!
# Equivalence Between Semi-Biproducts and Pseudo-Actions

This module establishes the functors between the category of semi-biproducts of monoids
(`SemiBiproductObj`) and the category of pseudo-actions of monoids (`PseudoActionObj`), and
proves that they form an equivalence of categories (`semiBiproductEquivPseudoAction`), covering
Theorems ``, ``, and
`` of Nelson Martins-Ferreira's *Semi-biproducts of monoids*
(`arXiv:2109.06278`).

## Main declarations

- `Papers.arxiv_2109_06278.SemiBiproduct.toPseudoAction`: extracts a `PseudoAction` on
  `(X, Multiplicative B)` from a `SemiBiproduct X A B`.
- `Papers.arxiv_2109_06278.semiBiproductToPseudoAction`: functor
  `SemiBiproductObj ⥤ PseudoActionObj`.
- `Papers.arxiv_2109_06278.pseudoActionToSemiBiproduct`: functor
  `PseudoActionObj ⥤ SemiBiproductObj` via `SyntheticCarrier`.
- `Papers.arxiv_2109_06278.semiBiproductEquivPseudoAction`: categorical equivalence
  `SemiBiproductObj ≌ PseudoActionObj`.

## Source correspondence

- Theorem ``: `SemiBiproduct.toPseudoAction`,
  `SemiBiproductHom.toPseudoActionHom`, `semiBiproductToPseudoAction`.
- Theorem ``: `PseudoActionHom.toSemiBiproductHom`,
  `pseudoActionToSemiBiproduct`.
- Theorem ``: `SemiBiproduct.betaAddHom`,
  `SemiBiproduct.alphaAddHom`, `semiBiproductEquivPseudoAction`.

## Formalization Notes

None in this module (in the proof of Theorem ``, the source writes
`f₁(s)` as a minor typo for `f₁(x)`; the theorem statement and proof hold).
-/

@[expose] public section

namespace Papers.arxiv_2109_06278

open CategoryTheory

universe u

namespace SemiBiproduct

section Extract

variable {X A B : Type u} [AddMonoid X] [AddMonoid A] [AddMonoid B]

/-- Extract the pseudo-action `(ρ, φ, γ)` on `(X, Multiplicative B)` from a semi-biproduct
`S : SemiBiproduct X A B`. -/
def toPseudoAction (S : SemiBiproduct X A B) : PseudoAction X (Multiplicative B) where
  corr x b := S.corr x (Multiplicative.toAdd b)
  act b x := S.act (Multiplicative.toAdd b) x
  factor b b' := S.factor (Multiplicative.toAdd b) (Multiplicative.toAdd b')
  corr_one x := S.corr_zero x
  zero_corr b := S.zero_corr (Multiplicative.toAdd b)
  one_act x := S.zero_act x
  act_zero b := S.act_zero (Multiplicative.toAdd b)
  one_factor b := S.zero_factor (Multiplicative.toAdd b)
  factor_one b := S.factor_zero (Multiplicative.toAdd b)
  assoc_cond x x' x'' b b' b'' := by
    let b₀ := Multiplicative.toAdd b
    let b₁ := Multiplicative.toAdd b'
    let b₂ := Multiplicative.toAdd b''
    have h₁ :
        S.k x + (S.s b₀ + (S.k x' + ((S.s b₁ + S.k x'') + S.s b₂))) =
          S.k (x + S.act b₀ (S.corr (x' + S.act b₁ x'' + S.factor b₁ b₂) (b₁ + b₂)) +
              S.factor b₀ (b₁ + b₂)) +
            S.s (b₀ + b₁ + b₂) := by
      calc
        S.k x + (S.s b₀ + (S.k x' + ((S.s b₁ + S.k x'') + S.s b₂)))
          = S.k x + (S.s b₀ + (S.k x' + ((S.k (S.act b₁ x'') + S.s b₁) + S.s b₂))) := by
              rw [S.s_add_k_eq]
        _ = S.k x + (S.s b₀ + (S.k x' + (S.k (S.act b₁ x'') + (S.s b₁ + S.s b₂)))) := by
              simp only [add_assoc]
        _ = S.k x + (S.s b₀ + (S.k x' + (S.k (S.act b₁ x'') +
              (S.k (S.factor b₁ b₂) + S.s (b₁ + b₂))))) := by
              rw [S.s_add_s_eq]
        _ = S.k x + (S.s b₀ + (S.k (x' + S.act b₁ x'' + S.factor b₁ b₂) + S.s (b₁ + b₂))) := by
              simp only [map_add, add_assoc]
        _ = S.k x + (S.s b₀ + (S.k (S.corr (x' + S.act b₁ x'' + S.factor b₁ b₂) (b₁ + b₂)) +
              S.s (b₁ + b₂))) := by
              rw [S.k_add_s_eq]
        _ = S.k x + ((S.s b₀ + S.k (S.corr (x' + S.act b₁ x'' + S.factor b₁ b₂) (b₁ + b₂))) +
              S.s (b₁ + b₂)) := by
              simp only [add_assoc]
        _ = S.k x + ((S.k (S.act b₀ (S.corr (x' + S.act b₁ x'' + S.factor b₁ b₂) (b₁ + b₂))) +
              S.s b₀) + S.s (b₁ + b₂)) := by
              rw [S.s_add_k_eq]
        _ = S.k x + (S.k (S.act b₀ (S.corr (x' + S.act b₁ x'' + S.factor b₁ b₂) (b₁ + b₂))) +
              (S.s b₀ + S.s (b₁ + b₂))) := by
              simp only [add_assoc]
        _ = S.k x + (S.k (S.act b₀ (S.corr (x' + S.act b₁ x'' + S.factor b₁ b₂) (b₁ + b₂))) +
              (S.k (S.factor b₀ (b₁ + b₂)) + S.s (b₀ + (b₁ + b₂)))) := by
              rw [S.s_add_s_eq]
        _ = S.k (x + S.act b₀ (S.corr (x' + S.act b₁ x'' + S.factor b₁ b₂) (b₁ + b₂)) +
              S.factor b₀ (b₁ + b₂)) + S.s (b₀ + b₁ + b₂) := by
              simp only [map_add, add_assoc]
    have h₂ :
        ((S.k x + ((S.s b₀ + S.k x') + S.s b₁)) + S.k x'') + S.s b₂ =
          S.k (S.corr (x + S.act b₀ x' + S.factor b₀ b₁) (b₀ + b₁) +
              S.act (b₀ + b₁) x'' + S.factor (b₀ + b₁) b₂) +
            S.s (b₀ + b₁ + b₂) := by
      calc
        ((S.k x + ((S.s b₀ + S.k x') + S.s b₁)) + S.k x'') + S.s b₂
          = ((S.k x + ((S.k (S.act b₀ x') + S.s b₀) + S.s b₁)) + S.k x'') + S.s b₂ := by
              rw [S.s_add_k_eq]
        _ = ((S.k x + (S.k (S.act b₀ x') + (S.s b₀ + S.s b₁))) + S.k x'') + S.s b₂ := by
              simp only [add_assoc]
        _ = ((S.k x + (S.k (S.act b₀ x') + (S.k (S.factor b₀ b₁) + S.s (b₀ + b₁)))) +
              S.k x'') + S.s b₂ := by
              rw [S.s_add_s_eq]
        _ = (((S.k (x + S.act b₀ x' + S.factor b₀ b₁) + S.s (b₀ + b₁))) + S.k x'') + S.s b₂ := by
              simp only [map_add, add_assoc]
        _ = (((S.k (S.corr (x + S.act b₀ x' + S.factor b₀ b₁) (b₀ + b₁)) + S.s (b₀ + b₁))) +
              S.k x'') + S.s b₂ := by
              rw [S.k_add_s_eq]
        _ = (S.k (S.corr (x + S.act b₀ x' + S.factor b₀ b₁) (b₀ + b₁)) +
              (S.s (b₀ + b₁) + S.k x'')) + S.s b₂ := by
              simp only [add_assoc]
        _ = (S.k (S.corr (x + S.act b₀ x' + S.factor b₀ b₁) (b₀ + b₁)) +
              (S.k (S.act (b₀ + b₁) x'') + S.s (b₀ + b₁))) + S.s b₂ := by
              rw [S.s_add_k_eq]
        _ = S.k (S.corr (x + S.act b₀ x' + S.factor b₀ b₁) (b₀ + b₁) + S.act (b₀ + b₁) x'') +
              (S.s (b₀ + b₁) + S.s b₂) := by
              simp only [map_add, add_assoc]
        _ = S.k (S.corr (x + S.act b₀ x' + S.factor b₀ b₁) (b₀ + b₁) + S.act (b₀ + b₁) x'') +
              (S.k (S.factor (b₀ + b₁) b₂) + S.s (b₀ + b₁ + b₂)) := by
              rw [S.s_add_s_eq]
        _ = S.k (S.corr (x + S.act b₀ x' + S.factor b₀ b₁) (b₀ + b₁) +
              S.act (b₀ + b₁) x'' + S.factor (b₀ + b₁) b₂) + S.s (b₀ + b₁ + b₂) := by
              simp only [map_add, add_assoc]
    have hEq :
        S.k x + (S.s b₀ + (S.k x' + ((S.s b₁ + S.k x'') + S.s b₂))) =
          ((S.k x + ((S.s b₀ + S.k x') + S.s b₁)) + S.k x'') + S.s b₂ := by
      simp only [add_assoc]
    have hq := congrArg S.q (h₁.symm.trans (hEq.trans h₂))
    simpa [corr_def, b₀, b₁, b₂, toAdd_mul] using hq
  corr_act b x := by
    have hq := congrArg S.q (S.s_add_k_eq (Multiplicative.toAdd b) x)
    simpa [act_def, corr_def] using hq.symm
  corr_factor b b' := by
    have hq := congrArg S.q (S.s_add_s_eq (Multiplicative.toAdd b) (Multiplicative.toAdd b'))
    simpa [factor_def, corr_def, toAdd_mul] using hq.symm

/-- Correction map of `S.toPseudoAction`. -/
@[simp, grind =]
theorem toPseudoAction_corr (S : SemiBiproduct X A B) (x : X) (b : Multiplicative B) :
    S.toPseudoAction.corr x b = S.corr x (Multiplicative.toAdd b) := rfl

/-- Pre-action map of `S.toPseudoAction`. -/
@[simp, grind =]
theorem toPseudoAction_act (S : SemiBiproduct X A B) (b : Multiplicative B) (x : X) :
    S.toPseudoAction.act b x = S.act (Multiplicative.toAdd b) x := rfl

/-- Factor system of `S.toPseudoAction`. -/
@[simp, grind =]
theorem toPseudoAction_factor (S : SemiBiproduct X A B) (b b' : Multiplicative B) :
    S.toPseudoAction.factor b b' =
      S.factor (Multiplicative.toAdd b) (Multiplicative.toAdd b') := rfl

/-- The monoid homomorphism `β : A →+ SyntheticCarrier S.toPseudoAction`. -/
def betaAddHom (S : SemiBiproduct X A B) : A →+ SyntheticCarrier S.toPseudoAction where
  toFun a :=
    ⟨S.q a, Multiplicative.ofAdd (S.p a), by
      simpa using (S.q_corr_p a).symm⟩
  map_zero' := by ext <;> simp [toAdd_one]
  map_add' a a' := by
    ext
    · have h := congrArg S.q (S.add_eq a a')
      rw [map_add S.p] at h
      exact h
    · simp

/-- First coordinate of `S.betaAddHom a`. -/
@[simp, grind =]
theorem betaAddHom_apply_fst (S : SemiBiproduct X A B) (a : A) :
    (S.betaAddHom a).fst = S.q a := rfl

/-- Second coordinate of `S.betaAddHom a`. -/
@[simp, grind =]
theorem betaAddHom_apply_snd (S : SemiBiproduct X A B) (a : A) :
    (S.betaAddHom a).snd = Multiplicative.ofAdd (S.p a) := rfl

/-- The monoid homomorphism `α : SyntheticCarrier S.toPseudoAction →+ A`. -/
def alphaAddHom (S : SemiBiproduct X A B) : SyntheticCarrier S.toPseudoAction →+ A where
  toFun u := S.k u.fst + S.s (Multiplicative.toAdd u.snd)
  map_zero' := by simp [toAdd_one]
  map_add' u v := by
    have hu : S.corr u.fst (Multiplicative.toAdd u.snd) = u.fst := u.corr_eq
    have hv : S.corr v.fst (Multiplicative.toAdd v.snd) = v.fst := v.corr_eq
    calc
      S.k (S.corr (u.fst + S.act (Multiplicative.toAdd u.snd) v.fst +
            S.factor (Multiplicative.toAdd u.snd) (Multiplicative.toAdd v.snd))
            (Multiplicative.toAdd u.snd + Multiplicative.toAdd v.snd)) +
          S.s (Multiplicative.toAdd u.snd + Multiplicative.toAdd v.snd)
        = S.k (u.fst + S.act (Multiplicative.toAdd u.snd) v.fst +
            S.factor (Multiplicative.toAdd u.snd) (Multiplicative.toAdd v.snd)) +
          S.s (Multiplicative.toAdd u.snd + Multiplicative.toAdd v.snd) := by
            rw [← S.k_add_s_eq]
      _ = S.k u.fst + S.k (S.act (Multiplicative.toAdd u.snd) v.fst) +
            (S.k (S.factor (Multiplicative.toAdd u.snd) (Multiplicative.toAdd v.snd)) +
              S.s (Multiplicative.toAdd u.snd + Multiplicative.toAdd v.snd)) := by
            simp only [map_add, add_assoc]
      _ = S.k u.fst + S.k (S.act (Multiplicative.toAdd u.snd) v.fst) +
            (S.s (Multiplicative.toAdd u.snd) + S.s (Multiplicative.toAdd v.snd)) := by
            rw [S.s_add_s_eq]
      _ = S.k u.fst + (S.k (S.act (Multiplicative.toAdd u.snd) v.fst) +
            S.s (Multiplicative.toAdd u.snd)) + S.s (Multiplicative.toAdd v.snd) := by
            simp only [add_assoc]
      _ = S.k u.fst + (S.s (Multiplicative.toAdd u.snd) + S.k v.fst) +
            S.s (Multiplicative.toAdd v.snd) := by
            rw [S.s_add_k_eq]
      _ = (S.k u.fst + S.s (Multiplicative.toAdd u.snd)) +
            (S.k v.fst + S.s (Multiplicative.toAdd v.snd)) := by
            simp only [add_assoc]

/-- Evaluation formula for `S.alphaAddHom u`. -/
@[simp, grind =]
theorem alphaAddHom_apply (S : SemiBiproduct X A B)
    (u : SyntheticCarrier S.toPseudoAction) :
    S.alphaAddHom u = S.k u.fst + S.s (Multiplicative.toAdd u.snd) := rfl

/-- `α` is a left inverse to `β`. -/
@[grind =]
theorem alphaAddHom_betaAddHom (S : SemiBiproduct X A B) (a : A) :
    S.alphaAddHom (S.betaAddHom a) = a := by
  simp [alphaAddHom]

/-- `β` is a left inverse to `α` on `SyntheticCarrier S.toPseudoAction`. -/
@[grind =]
theorem betaAddHom_alphaAddHom (S : SemiBiproduct X A B)
    (u : SyntheticCarrier S.toPseudoAction) :
    S.betaAddHom (S.alphaAddHom u) = u := by
  ext
  · simpa [← S.corr_def] using u.corr_eq
  · simp

end Extract

end SemiBiproduct

section Functors

/-- Extract a pseudo-action morphism `(f₁, f₃)` from a semi-biproduct morphism `(f₁, f₂, f₃)`. -/
def SemiBiproductHom.toPseudoActionHom {X A B X' A' B' : Type u}
    [AddMonoid X] [AddMonoid A] [AddMonoid B]
    [AddMonoid X'] [AddMonoid A'] [AddMonoid B']
    {S : SemiBiproduct X A B} {S' : SemiBiproduct X' A' B'}
    (h : SemiBiproductHom S S') :
    PseudoActionHom S.toPseudoAction S'.toPseudoAction where
  f := h.f₁
  g :=
    { toFun := fun b ↦ Multiplicative.ofAdd (h.f₃ (Multiplicative.toAdd b))
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp }
  map_corr x b := by
    simp only [SemiBiproduct.toPseudoAction_corr, SemiBiproduct.corr_def]
    rw [← h.comm_q, map_add h.f₂, h.comm_k, h.comm_s]
    rfl
  map_act b x := by
    simp only [SemiBiproduct.toPseudoAction_act, SemiBiproduct.act_def]
    rw [← h.comm_q, map_add h.f₂, h.comm_s, h.comm_k]
    rfl
  map_factor b b' := by
    simp only [SemiBiproduct.toPseudoAction_factor, SemiBiproduct.factor_def]
    rw [← h.comm_q, map_add h.f₂, h.comm_s, h.comm_s]
    rfl

/-- First component of `h.toPseudoActionHom`. -/
@[simp]
theorem SemiBiproductHom.toPseudoActionHom_f {X A B X' A' B' : Type u}
    [AddMonoid X] [AddMonoid A] [AddMonoid B]
    [AddMonoid X'] [AddMonoid A'] [AddMonoid B']
    {S : SemiBiproduct X A B} {S' : SemiBiproduct X' A' B'}
    (h : SemiBiproductHom S S') :
    h.toPseudoActionHom.f = h.f₁ := rfl

/-- Second component of `h.toPseudoActionHom`. -/
@[simp]
theorem SemiBiproductHom.toPseudoActionHom_g {X A B X' A' B' : Type u}
    [AddMonoid X] [AddMonoid A] [AddMonoid B]
    [AddMonoid X'] [AddMonoid A'] [AddMonoid B']
    {S : SemiBiproduct X A B} {S' : SemiBiproduct X' A' B'}
    (h : SemiBiproductHom S S') (b : Multiplicative B) :
    h.toPseudoActionHom.g b = Multiplicative.ofAdd (h.f₃ (Multiplicative.toAdd b)) := rfl

/-- The functor from semi-biproducts to pseudo-actions. -/
def semiBiproductToPseudoAction : SemiBiproductObj.{u} ⥤ PseudoActionObj.{u} where
  obj S := ⟨S.X, Multiplicative S.B, S.struct.toPseudoAction⟩
  map h := h.toPseudoActionHom
  map_id S := by apply PseudoActionHom.ext <;> ext <;> rfl
  map_comp f g := by apply PseudoActionHom.ext <;> ext <;> rfl

/-- Action of `semiBiproductToPseudoAction` on morphisms. -/
@[simp]
theorem semiBiproductToPseudoAction_map {S T : SemiBiproductObj.{u}} (h : S ⟶ T) :
    semiBiproductToPseudoAction.map h = h.toPseudoActionHom := rfl

/-- Construct a semi-biproduct morphism from a pseudo-action morphism `(f, g)` via the synthetic
semi-biproduct. -/
def PseudoActionHom.toSemiBiproductHom {X B X' B' : Type u}
    [AddMonoid X] [Monoid B] [AddMonoid X'] [Monoid B']
    {P : PseudoAction X B} {P' : PseudoAction X' B'}
    (φ : PseudoActionHom P P') :
    SemiBiproductHom (SyntheticCarrier.semiBiproduct P) (SyntheticCarrier.semiBiproduct P') where
  f₁ := φ.f
  f₂ :=
    { toFun := fun u ↦ ⟨φ.f u.fst, φ.g u.snd, by rw [← φ.map_corr, u.corr_eq]⟩
      map_zero' := by ext <;> simp
      map_add' := fun u v ↦ by
        ext
        · simp [SyntheticCarrier.add_fst, φ.map_synthetic_fst]
        · simp }
  f₃ :=
    { toFun := fun b ↦ Additive.ofMul (φ.g (Additive.toMul b))
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  comm_k _ := by ext <;> simp
  comm_p _ := rfl
  comm_s _ := by ext <;> simp
  comm_q _ := rfl

/-- First component of `φ.toSemiBiproductHom`. -/
@[simp]
theorem PseudoActionHom.toSemiBiproductHom_f₁ {X B X' B' : Type u}
    [AddMonoid X] [Monoid B] [AddMonoid X'] [Monoid B']
    {P : PseudoAction X B} {P' : PseudoAction X' B'}
    (φ : PseudoActionHom P P') :
    φ.toSemiBiproductHom.f₁ = φ.f := rfl

/-- First coordinate of the middle component `φ.toSemiBiproductHom.f₂ u`. -/
@[simp]
theorem PseudoActionHom.toSemiBiproductHom_f₂_fst {X B X' B' : Type u}
    [AddMonoid X] [Monoid B] [AddMonoid X'] [Monoid B']
    {P : PseudoAction X B} {P' : PseudoAction X' B'}
    (φ : PseudoActionHom P P') (u : SyntheticCarrier P) :
    (φ.toSemiBiproductHom.f₂ u).fst = φ.f u.fst := rfl

/-- Second coordinate of the middle component `φ.toSemiBiproductHom.f₂ u`. -/
@[simp]
theorem PseudoActionHom.toSemiBiproductHom_f₂_snd {X B X' B' : Type u}
    [AddMonoid X] [Monoid B] [AddMonoid X'] [Monoid B']
    {P : PseudoAction X B} {P' : PseudoAction X' B'}
    (φ : PseudoActionHom P P') (u : SyntheticCarrier P) :
    (φ.toSemiBiproductHom.f₂ u).snd = φ.g u.snd := rfl

/-- Third component of `φ.toSemiBiproductHom`. -/
@[simp]
theorem PseudoActionHom.toSemiBiproductHom_f₃ {X B X' B' : Type u}
    [AddMonoid X] [Monoid B] [AddMonoid X'] [Monoid B']
    {P : PseudoAction X B} {P' : PseudoAction X' B'}
    (φ : PseudoActionHom P P') (b : Additive B) :
    φ.toSemiBiproductHom.f₃ b = Additive.ofMul (φ.g (Additive.toMul b)) := rfl

/-- The functor from pseudo-actions to semi-biproducts via the synthetic semi-biproduct. -/
def pseudoActionToSemiBiproduct : PseudoActionObj.{u} ⥤ SemiBiproductObj.{u} where
  obj P := ⟨P.X, SyntheticCarrier P.struct, Additive P.B, SyntheticCarrier.semiBiproduct P.struct⟩
  map φ := φ.toSemiBiproductHom
  map_id P := by
    apply SemiBiproductHom.ext <;> ext <;> rfl
  map_comp φ ψ := by
    apply SemiBiproductHom.ext <;> ext <;> rfl

/-- Action of `pseudoActionToSemiBiproduct` on morphisms. -/
@[simp]
theorem pseudoActionToSemiBiproduct_map {P Q : PseudoActionObj.{u}} (φ : P ⟶ Q) :
    pseudoActionToSemiBiproduct.map φ = φ.toSemiBiproductHom := rfl

/-- Unit component `S ⟶ pseudoActionToSemiBiproduct (semiBiproductToPseudoAction S)`. -/
def unitHom (S : SemiBiproductObj.{u}) :
    S ⟶ pseudoActionToSemiBiproduct.obj (semiBiproductToPseudoAction.obj S) :=
  show SemiBiproductHom S.struct (SyntheticCarrier.semiBiproduct S.struct.toPseudoAction) from
    { f₁ := AddMonoidHom.id S.X
      f₂ := S.struct.betaAddHom
      f₃ :=
        { toFun := fun b ↦ Additive.ofMul (Multiplicative.ofAdd b)
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      comm_k := fun _ ↦ by apply SyntheticCarrier.ext <;> simp
      comm_p := fun _ ↦ rfl
      comm_s := fun _ ↦ by apply SyntheticCarrier.ext <;> simp
      comm_q := fun _ ↦ rfl }

/-- Inverse unit component `pseudoActionToSemiBiproduct (semiBiproductToPseudoAction S) ⟶ S`. -/
def unitInv (S : SemiBiproductObj.{u}) :
    pseudoActionToSemiBiproduct.obj (semiBiproductToPseudoAction.obj S) ⟶ S :=
  show SemiBiproductHom (SyntheticCarrier.semiBiproduct S.struct.toPseudoAction) S.struct from
    { f₁ := AddMonoidHom.id S.X
      f₂ := S.struct.alphaAddHom
      f₃ :=
        { toFun := fun b ↦ Multiplicative.toAdd (Additive.toMul b)
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      comm_k := fun _ ↦ by simp
      comm_p := fun _ ↦ by simp
      comm_s := fun _ ↦ by simp
      comm_q := fun u ↦ by simpa [← SemiBiproduct.corr_def] using u.corr_eq }

/-- Counit component `semiBiproductToPseudoAction (pseudoActionToSemiBiproduct P) ⟶ P`. -/
def counitHom (P : PseudoActionObj.{u}) :
    semiBiproductToPseudoAction.obj (pseudoActionToSemiBiproduct.obj P) ⟶ P :=
  show PseudoActionHom
      (SyntheticCarrier.semiBiproduct P.struct).toPseudoAction P.struct from
    { f := AddMonoidHom.id P.X
      g :=
        { toFun := fun b ↦ Additive.toMul (Multiplicative.toAdd b)
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      map_corr := fun _ _ ↦ by simp [SemiBiproduct.corr_def]
      map_act := fun _ _ ↦ by simp [SemiBiproduct.act_def]
      map_factor := fun _ _ ↦ by simp [SemiBiproduct.factor_def] }

/-- Inverse counit component `P ⟶ semiBiproductToPseudoAction (pseudoActionToSemiBiproduct P)`. -/
def counitInv (P : PseudoActionObj.{u}) :
    P ⟶ semiBiproductToPseudoAction.obj (pseudoActionToSemiBiproduct.obj P) :=
  show PseudoActionHom
      P.struct (SyntheticCarrier.semiBiproduct P.struct).toPseudoAction from
    { f := AddMonoidHom.id P.X
      g :=
        { toFun := fun b ↦ Multiplicative.ofAdd (Additive.ofMul b)
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      map_corr := fun _ _ ↦ by simp [SemiBiproduct.corr_def]
      map_act := fun _ _ ↦ by simp [SemiBiproduct.act_def]
      map_factor := fun _ _ ↦ by simp [SemiBiproduct.factor_def] }

/-- Equivalence of categories between semi-biproducts of monoids and pseudo-actions of monoids. -/
noncomputable def semiBiproductEquivPseudoAction :
    SemiBiproductObj.{u} ≌ PseudoActionObj.{u} where
  functor := semiBiproductToPseudoAction
  inverse := pseudoActionToSemiBiproduct
  unitIso := NatIso.ofComponents
    (fun S ↦
      { hom := unitHom S
        inv := unitInv S
        hom_inv_id := by
          apply SemiBiproductHom.ext
          · ext x; rfl
          · ext a; exact S.struct.alphaAddHom_betaAddHom a
          · ext b; rfl
        inv_hom_id := by
          apply SemiBiproductHom.ext
          · ext x; rfl
          · ext u; exact S.struct.betaAddHom_alphaAddHom u
          · ext b; rfl })
    (fun {S T} f ↦ by
      apply SemiBiproductHom.ext
      · ext x; rfl
      · ext a
        apply SyntheticCarrier.ext
        · change T.struct.q (f.f₂ a) = f.f₁ (S.struct.q a)
          exact f.comm_q a
        · change Multiplicative.ofAdd (T.struct.p (f.f₂ a)) =
            Multiplicative.ofAdd (f.f₃ (S.struct.p a))
          exact congrArg Multiplicative.ofAdd (f.comm_p a)
      · ext b; rfl)
  counitIso := NatIso.ofComponents
    (fun P ↦
      { hom := counitHom P
        inv := counitInv P
        hom_inv_id := by
          apply PseudoActionHom.ext <;> ext <;> rfl
        inv_hom_id := by
          apply PseudoActionHom.ext <;> ext <;> rfl })
    (fun φ ↦ by
      apply PseudoActionHom.ext <;> ext <;> rfl)
  functor_unitIso_comp S := by
    apply PseudoActionHom.ext <;> ext <;> rfl

end Functors

end Papers.arxiv_2109_06278
