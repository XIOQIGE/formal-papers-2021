module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Yohann D'Anello, Simon
   Perdrix, "Quantum Algorithms and Oracles with the Scalable ZX-calculus", arXiv:2104.01043,
   https://arxiv.org/abs/2104.01043, DOI: https://doi.org/10.4204/EPTCS.343.10. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.Data.PNat.Basic

/-!
# Monochromatic Props, Symmetric Compact Structure, and Scalable Types

This module formalizes Section 1.1 (String diagrams) and the object-level scalable types of
Section 1.2 (Scalable notations) of T. Carette, Y. D'Anello, and S. Perdrix, *Quantum Algorithms
and Oracles with the Scalable ZX-calculus* (`arXiv:2104.01043`,
`main.tex` lines 133–193).

## Main definitions

- `Papers.arxiv_2104_01043.MonoProp`: a monochromatic prop (strict symmetric monoidal category
  whose monoid of objects is `(ℕ, +, 0)`), equipped with Mathlib `Category`, `MonoidalCategory`,
  and `SymmetricCategory` instances on `MonoObj D`.
- `Papers.arxiv_2104_01043.CompactMonoProp`: a monochromatic prop with a symmetric compact
  (self-dual rigid) structure (`cup`, `cap`, symmetry, snake equations, and monoidal
  multiplicativity), inducing Mathlib `ExactPairing` instances.
- `Papers.arxiv_2104_01043.ScalableObj`: objects of the `ℕ+`-colored prop `S D` (lists of
  positive wire thicknesses) with total wire count `ScalableObj.size`, boxing `ScalableObj.box`,
  and thickening `ScalableObj.thicken`.
- `Papers.arxiv_2104_01043.MonoProp.multiplex`: the wire-level `k`-fold multiplexing map
  `|S_k(f)|` in `D`.

## Implementation notes

- Small `ℕ+` arithmetic glue (`succPNat_add_one`, `succPNat_natPred`) supports structural recursion
  on wire multiplicities across `ScalableProp`, `NormalForm`, and `Iteration`.
-/

public section

namespace Papers.arxiv_2104_01043

open CategoryTheory

universe u

/-! ### Helper transport on indexed hom families -/

/-- Transport an element of a doubly-indexed hom family along equalities of endpoints. -/
@[expose] def homCast {ι : Type*} {Hom : ι → ι → Type u} {a a' b b' : ι}
    (ha : a = a') (hb : b = b') (f : Hom a b) : Hom a' b' :=
  ha ▸ hb ▸ f

@[simp] theorem homCast_rfl {ι : Type*} {Hom : ι → ι → Type u} {a b : ι} (f : Hom a b) :
    homCast (Hom := Hom) rfl rfl f = f := rfl

theorem homCast_trans {ι : Type*} {Hom : ι → ι → Type u} {a₁ a₂ a₃ b₁ b₂ b₃ : ι}
    (ha₁ : a₁ = a₂) (ha₂ : a₂ = a₃) (hb₁ : b₁ = b₂) (hb₂ : b₂ = b₃) (f : Hom a₁ b₁) :
    homCast ha₂ hb₂ (homCast ha₁ hb₁ f) = homCast (ha₁.trans ha₂) (hb₁.trans hb₂) f := by
  subst ha₁; subst ha₂; subst hb₁; subst hb₂; rfl

/-! ### Monochromatic props and symmetric compact structure (§1.1) -/

/-- A monochromatic prop (`main.tex:135-159`): a small strict symmetric monoidal category whose
monoid of objects is `(ℕ, +, 0)`. Composition is written in diagrammatic left-to-right order
`comp f g` for `f : a → b` and `g : b → c`. -/
structure MonoProp where
  /-- Morphisms from `a` wires to `b` wires. -/
  Hom : ℕ → ℕ → Type u
  /-- Identity morphism on `n` wires. -/
  id : ∀ n, Hom n n
  /-- Left-to-right sequential composition (`g ∘ f` in functional notation). -/
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  /-- Parallel tensor product of morphisms. -/
  tensor : ∀ {a₁ b₁ a₂ b₂}, Hom a₁ b₁ → Hom a₂ b₂ → Hom (a₁ + a₂) (b₁ + b₂)
  /-- Symmetry swap `σ_{a,b} : a + b → b + a`. -/
  swap : ∀ a b, Hom (a + b) (b + a)
  /-- Left identity law. -/
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  /-- Right identity law. -/
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  /-- Associativity of composition. -/
  comp_assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)
  /-- Tensor of identities is an identity. -/
  tensor_id : ∀ a b, tensor (id a) (id b) = id (a + b)
  /-- Functoriality of tensor (interchange law). -/
  tensor_comp : ∀ {a₁ b₁ c₁ a₂ b₂ c₂}
    (f₁ : Hom a₁ b₁) (g₁ : Hom b₁ c₁) (f₂ : Hom a₂ b₂) (g₂ : Hom b₂ c₂),
    comp (tensor f₁ f₂) (tensor g₁ g₂) = tensor (comp f₁ g₁) (comp f₂ g₂)
  /-- Strict associativity of tensor along `Nat.add_assoc`. -/
  tensor_assoc : ∀ {a₁ b₁ a₂ b₂ a₃ b₃}
    (f₁ : Hom a₁ b₁) (f₂ : Hom a₂ b₂) (f₃ : Hom a₃ b₃),
    homCast (Nat.add_assoc a₁ a₂ a₃) (Nat.add_assoc b₁ b₂ b₃)
      (tensor (tensor f₁ f₂) f₃) = tensor f₁ (tensor f₂ f₃)
  /-- Strict left unit law along `Nat.zero_add`. -/
  zero_tensor : ∀ {a b} (f : Hom a b),
    homCast (Nat.zero_add a) (Nat.zero_add b) (tensor (id 0) f) = f
  /-- Strict right unit law along `Nat.add_zero`. -/
  tensor_zero : ∀ {a b} (f : Hom a b),
    homCast (Nat.add_zero a) (Nat.add_zero b) (tensor f (id 0)) = f
  /-- Swap is an involution (`main.tex:149`, `i0 = i1`). -/
  swap_swap : ∀ a b, comp (swap a b) (swap b a) = id (a + b)
  /-- Naturality of swap (`main.tex:149`, `nat0 = nat1`). -/
  swap_natural : ∀ {a₁ b₁ a₂ b₂} (f : Hom a₁ b₁) (g : Hom a₂ b₂),
    comp (tensor f g) (swap b₁ b₂) = comp (swap a₁ a₂) (tensor g f)
  /-- Swap with zero wires on the left is an identity. -/
  swap_zero_left : ∀ a,
    homCast (Nat.zero_add a) (Nat.add_zero a) (swap 0 a) = id a
  /-- Hexagon law for swap on the left tensor factor. -/
  swap_add_left : ∀ a b c,
    comp (tensor (id a) (swap b c))
      (homCast (Nat.add_assoc a c b) (Nat.add_assoc c a b) (tensor (swap a c) (id b))) =
      homCast (Nat.add_assoc a b c) rfl (swap (a + b) c)

namespace MonoProp

/-- Transport a morphism in a monochromatic prop along equalities of domain and codomain. -/
abbrev castHom (D : MonoProp.{u}) {a a' b b' : ℕ}
    (ha : a = a') (hb : b = b') (f : D.Hom a b) : D.Hom a' b' :=
  homCast (Hom := D.Hom) ha hb f

@[simp] theorem castHom_rfl (D : MonoProp.{u}) {a b : ℕ} (f : D.Hom a b) :
    D.castHom rfl rfl f = f := rfl

theorem castHom_trans (D : MonoProp.{u}) {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (ha₁ : a₁ = a₂) (ha₂ : a₂ = a₃) (hb₁ : b₁ = b₂) (hb₂ : b₂ = b₃)
    (f : D.Hom a₁ b₁) :
    D.castHom ha₂ hb₂ (D.castHom ha₁ hb₁ f) = D.castHom (ha₁.trans ha₂) (hb₁.trans hb₂) f :=
  homCast_trans ha₁ ha₂ hb₁ hb₂ f

theorem castHom_comp (D : MonoProp.{u}) {a a' b c c' : ℕ}
    (ha : a = a') (hc : c = c') (f : D.Hom a b) (g : D.Hom b c) :
    D.castHom ha hc (D.comp f g) = D.comp (D.castHom ha rfl f) (D.castHom rfl hc g) := by
  subst ha; subst hc; rfl

theorem castHom_comp_left (D : MonoProp.{u}) {a a' b c : ℕ}
    (ha : a = a') (f : D.Hom a b) (g : D.Hom b c) :
    D.comp (D.castHom ha rfl f) g = D.castHom ha rfl (D.comp f g) := by
  subst ha; rfl

theorem castHom_comp_right (D : MonoProp.{u}) {a b c c' : ℕ}
    (hc : c = c') (f : D.Hom a b) (g : D.Hom b c) :
    D.comp f (D.castHom rfl hc g) = D.castHom rfl hc (D.comp f g) := by
  subst hc; rfl

theorem castHom_id_eq (D : MonoProp.{u}) {a b c d : ℕ}
    (hac : a = c) (had : a = d) (hbc : b = c) (hbd : b = d) :
    D.castHom hac had (D.id a) = D.castHom hbc hbd (D.id b) := by
  have hab : a = b := hac.trans hbc.symm
  subst hab; rfl

theorem comp_castHom_mid (D : MonoProp.{u}) {a b b' c : ℕ}
    (hb : b = b') (f : D.Hom a b) (g : D.Hom b' c) :
    D.comp (D.castHom rfl hb f) g = D.comp f (D.castHom hb.symm rfl g) := by
  subst hb; rfl

theorem castHom_comp_castHom (D : MonoProp.{u}) {a a' b b' c c' : ℕ}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (f : D.Hom a b) (g : D.Hom b c) :
    D.comp (D.castHom ha hb f) (D.castHom hb hc g) = D.castHom ha hc (D.comp f g) := by
  subst ha; subst hb; subst hc; rfl

theorem castHom_id (D : MonoProp.{u}) {a b : ℕ} (h : a = b) :
    D.castHom h h (D.id a) = D.id b := by
  subst h; rfl

theorem castHom_tensor (D : MonoProp.{u}) {a₁ a₁' b₁ b₁' a₂ a₂' b₂ b₂' : ℕ}
    (ha₁ : a₁ = a₁') (hb₁ : b₁ = b₁') (ha₂ : a₂ = a₂') (hb₂ : b₂ = b₂')
    (f : D.Hom a₁ b₁) (g : D.Hom a₂ b₂) :
    D.tensor (D.castHom ha₁ hb₁ f) (D.castHom ha₂ hb₂ g) =
      D.castHom (congrArg₂ (· + ·) ha₁ ha₂) (congrArg₂ (· + ·) hb₁ hb₂) (D.tensor f g) := by
  subst ha₁; subst hb₁; subst ha₂; subst hb₂; rfl

theorem castHom_tensor_left (D : MonoProp.{u}) {a₁ a₁' b₁ b₁' a₂ b₂ : ℕ}
    (ha₁ : a₁ = a₁') (hb₁ : b₁ = b₁') (f : D.Hom a₁ b₁) (g : D.Hom a₂ b₂) :
    D.tensor (D.castHom ha₁ hb₁ f) g =
      D.castHom (congrArg (· + a₂) ha₁) (congrArg (· + b₂) hb₁) (D.tensor f g) := by
  subst ha₁; subst hb₁; rfl

theorem castHom_tensor_right (D : MonoProp.{u}) {a₁ b₁ a₂ a₂' b₂ b₂' : ℕ}
    (ha₂ : a₂ = a₂') (hb₂ : b₂ = b₂') (f : D.Hom a₁ b₁) (g : D.Hom a₂ b₂) :
    D.tensor f (D.castHom ha₂ hb₂ g) =
      D.castHom (congrArg (a₁ + ·) ha₂) (congrArg (b₁ + ·) hb₂) (D.tensor f g) := by
  subst ha₂; subst hb₂; rfl

theorem castHom_comp_id_right (D : MonoProp.{u}) {a b b' : ℕ}
    (hb : b = b') (f : D.Hom a b) :
    D.comp f (D.castHom rfl hb (D.id b)) = D.castHom rfl hb f := by
  subst hb; exact D.comp_id f

theorem castHom_comp_id_left (D : MonoProp.{u}) {a a' b : ℕ}
    (ha : a = a') (f : D.Hom a b) :
    D.comp (D.castHom ha rfl (D.id a)) f = D.castHom ha rfl f := by
  subst ha; exact D.id_comp f

theorem swap_zero_right (D : MonoProp.{u}) (a : ℕ) :
    D.castHom (Nat.add_zero a) (Nat.zero_add a) (D.swap a 0) = D.id a := by
  have h1 := D.swap_swap 0 a
  have h2 : D.swap 0 a = D.castHom (Nat.zero_add a).symm (Nat.add_zero a).symm (D.id a) := by
    have := congrArg (D.castHom (Nat.zero_add a).symm (Nat.add_zero a).symm) (D.swap_zero_left a)
    simpa [D.castHom_trans] using this
  rw [h2] at h1
  have h3 : D.comp (D.castHom (Nat.zero_add a).symm (Nat.add_zero a).symm (D.id a)) (D.swap a 0) =
      D.castHom (Nat.zero_add a).symm rfl (D.castHom (Nat.add_zero a) rfl (D.swap a 0)) := by
    have hsplit : D.castHom (Nat.zero_add a).symm (Nat.add_zero a).symm (D.id a) =
        D.castHom rfl (Nat.add_zero a).symm (D.castHom (Nat.zero_add a).symm rfl (D.id a)) :=
      (D.castHom_trans _ _ _ _ _).symm
    rw [hsplit, D.comp_castHom_mid, D.castHom_comp_id_left]
  rw [h3, D.castHom_trans] at h1
  have h4 := congrArg (D.castHom (Nat.zero_add a) (Nat.zero_add a)) h1
  simpa [D.castHom_trans, D.castHom_id] using h4

/-- The hexagon law for `swap` on the right tensor factor. -/
theorem swap_add_right (D : MonoProp.{u}) (a b c : ℕ) :
    D.comp (D.tensor (D.swap a b) (D.id c))
      (D.castHom (Nat.add_assoc b a c).symm (Nat.add_assoc b c a).symm
        (D.tensor (D.id b) (D.swap a c))) =
      D.castHom (Nat.add_assoc a b c).symm rfl (D.swap a (b + c)) := by
  have hswap : D.castHom (Nat.add_assoc b c a) rfl (D.swap (b + c) a) =
      D.comp (D.tensor (D.id b) (D.swap c a))
        (D.castHom (Nat.add_assoc b a c) (Nat.add_assoc a b c) (D.tensor (D.swap b a) (D.id c))) :=
    (D.swap_add_left b c a).symm
  have hs' : D.castHom rfl (Nat.add_assoc a b c).symm (D.swap (b + c) a) =
      D.comp (D.castHom (Nat.add_assoc b c a).symm rfl (D.tensor (D.id b) (D.swap c a)))
        (D.castHom (Nat.add_assoc b a c) rfl (D.tensor (D.swap b a) (D.id c))) := by
    have h := congrArg (D.castHom (Nat.add_assoc b c a).symm (Nat.add_assoc a b c).symm) hswap
    rw [D.castHom_trans, D.castHom_comp, D.castHom_trans] at h
    exact h
  have hstep : D.comp (D.comp (D.tensor (D.swap a b) (D.id c))
        (D.castHom (Nat.add_assoc b a c).symm (Nat.add_assoc b c a).symm
          (D.tensor (D.id b) (D.swap a c))))
      (D.castHom rfl (Nat.add_assoc a b c).symm (D.swap (b + c) a)) = D.id ((a + b) + c) := by
    rw [hs', D.comp_assoc, ← D.comp_assoc (D.castHom _ _ _)]
    have hc1 : D.comp (D.castHom (Nat.add_assoc b a c).symm (Nat.add_assoc b c a).symm
          (D.tensor (D.id b) (D.swap a c)))
        (D.castHom (Nat.add_assoc b c a).symm rfl (D.tensor (D.id b) (D.swap c a))) =
        D.castHom (Nat.add_assoc b a c).symm rfl (D.id (b + (a + c))) := by
      have hsplit : D.castHom (Nat.add_assoc b a c).symm (Nat.add_assoc b c a).symm
          (D.tensor (D.id b) (D.swap a c)) =
          D.castHom rfl (Nat.add_assoc b c a).symm
            (D.castHom (Nat.add_assoc b a c).symm rfl (D.tensor (D.id b) (D.swap a c))) :=
        (D.castHom_trans _ _ _ _ _).symm
      rw [hsplit, D.comp_castHom_mid, D.castHom_trans, D.castHom_rfl,
        D.castHom_comp_left, D.tensor_comp, D.id_comp, D.swap_swap, D.tensor_id]
    rw [hc1, D.castHom_comp_id_left, D.castHom_trans, D.castHom_rfl,
      D.tensor_comp, D.swap_swap, D.id_comp, D.tensor_id]
  have hfin := congrArg (fun x ↦ D.comp x
    (D.castHom (Nat.add_assoc a b c).symm rfl (D.swap a (b + c)))) hstep
  rw [D.id_comp, D.comp_assoc] at hfin
  have hmid : D.comp (D.castHom rfl (Nat.add_assoc a b c).symm (D.swap (b + c) a))
      (D.castHom (Nat.add_assoc a b c).symm rfl (D.swap a (b + c))) =
      D.id ((b + c) + a) := by
    rw [D.comp_castHom_mid, D.castHom_trans, D.castHom_rfl, D.swap_swap]
  rw [hmid, D.comp_id] at hfin
  exact hfin

/-- Sequential `k`-fold composition of an endomorphism `f : n → n` in `D`. -/
def pow (D : MonoProp.{u}) {n : ℕ} (f : D.Hom n n) : ℕ → D.Hom n n
  | 0 => D.id n
  | k + 1 => D.comp f (D.pow f k)

@[simp] theorem pow_zero (D : MonoProp.{u}) {n : ℕ} (f : D.Hom n n) :
    D.pow f 0 = D.id n := by rfl

@[simp] theorem pow_one (D : MonoProp.{u}) {n : ℕ} (f : D.Hom n n) :
    D.pow f 1 = f := D.comp_id f

theorem pow_succ (D : MonoProp.{u}) {n : ℕ} (f : D.Hom n n) (k : ℕ) :
    D.pow f (k + 1) = D.comp f (D.pow f k) := by rfl

theorem pow_succ_right (D : MonoProp.{u}) {n : ℕ} (f : D.Hom n n) (k : ℕ) :
    D.pow f (k + 1) = D.comp (D.pow f k) f := by
  induction k with
  | zero => rw [pow_one, pow_zero, D.id_comp]
  | succ k ih =>
    conv_lhs => rw [pow_succ, ih]
    rw [← D.comp_assoc, ← pow_succ]

end MonoProp

/-- Wrapped object type for a monochromatic prop `D`, avoiding orphan category instances on `ℕ`. -/
@[ext]
structure MonoObj (D : MonoProp.{u}) where
  /-- Number of wires of the object. -/
  wires : ℕ

namespace MonoObj

/-- Mathlib `Category` instance on `MonoObj D`. -/
instance instCategory (D : MonoProp.{u}) : Category.{u} (MonoObj D) where
  Hom a b := D.Hom a.wires b.wires
  id a := D.id a.wires
  comp f g := D.comp f g
  id_comp f := D.id_comp f
  comp_id f := D.comp_id f
  assoc f g h := D.comp_assoc f g h

/-- `eqToHom` in `MonoObj D` is `MonoProp.castHom` of the identity. -/
theorem eqToHom_eq_castHom {D : MonoProp.{u}} {a b : MonoObj D} (h : a = b) :
    eqToHom h = D.castHom rfl (congrArg MonoObj.wires h) (D.id a.wires) := by
  subst h; rfl

/-- Strict monoidal structure on `MonoObj D` (`MonoidalCategoryStruct`). -/
instance instMonoidalCategoryStruct (D : MonoProp.{u}) :
    MonoidalCategoryStruct (MonoObj D) where
  tensorObj a b := ⟨a.wires + b.wires⟩
  whiskerLeft a _ _ f := D.tensor (D.id a.wires) f
  whiskerRight f b := D.tensor f (D.id b.wires)
  tensorHom f g := D.tensor f g
  tensorUnit := ⟨0⟩
  associator a b c := eqToIso (by ext; exact Nat.add_assoc a.wires b.wires c.wires)
  leftUnitor a := eqToIso (by ext; exact Nat.zero_add a.wires)
  rightUnitor a := eqToIso (by ext; exact Nat.add_zero a.wires)

/-- Mathlib `MonoidalCategory` instance on `MonoObj D`. -/
instance instMonoidalCategory (D : MonoProp.{u}) : MonoidalCategory (MonoObj D) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun a b ↦ D.tensor_id a.wires b.wires)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ D.tensor_comp f₁ g₁ f₂ g₂)
    (associator_naturality := fun {a₁ a₂ a₃ b₁ b₂ b₃} f₁ f₂ f₃ ↦ by
      change D.comp (D.tensor (D.tensor f₁ f₂) f₃)
          (eqToHom (show (⟨(b₁.wires + b₂.wires) + b₃.wires⟩ : MonoObj D) =
            ⟨b₁.wires + (b₂.wires + b₃.wires)⟩ by ext; exact Nat.add_assoc _ _ _)) =
        D.comp (eqToHom (show (⟨(a₁.wires + a₂.wires) + a₃.wires⟩ : MonoObj D) =
            ⟨a₁.wires + (a₂.wires + a₃.wires)⟩ by ext; exact Nat.add_assoc _ _ _))
          (D.tensor f₁ (D.tensor f₂ f₃))
      rw [eqToHom_eq_castHom, eqToHom_eq_castHom, D.castHom_comp_id_right,
        D.comp_castHom_mid, D.id_comp]
      have h := D.tensor_assoc f₁ f₂ f₃
      have h' := congrArg (D.castHom (Nat.add_assoc a₁.wires a₂.wires a₃.wires).symm rfl) h
      simpa [D.castHom_trans] using h')
    (leftUnitor_naturality := fun {a b} f ↦ by
      change D.comp (D.tensor (D.id 0) f)
          (eqToHom (show (⟨0 + b.wires⟩ : MonoObj D) = b by ext; exact Nat.zero_add _)) =
        D.comp (eqToHom (show (⟨0 + a.wires⟩ : MonoObj D) = a by ext; exact Nat.zero_add _)) f
      rw [eqToHom_eq_castHom, eqToHom_eq_castHom, D.castHom_comp_id_right,
        D.comp_castHom_mid, D.id_comp]
      have h := D.zero_tensor f
      have h' := congrArg (D.castHom (Nat.zero_add a.wires).symm rfl) h
      simpa [D.castHom_trans] using h')
    (rightUnitor_naturality := fun {a b} f ↦ by
      change D.comp (D.tensor f (D.id 0))
          (eqToHom (show (⟨b.wires + 0⟩ : MonoObj D) = b by ext; exact Nat.add_zero _)) =
        D.comp (eqToHom (show (⟨a.wires + 0⟩ : MonoObj D) = a by ext; exact Nat.add_zero _)) f
      rw [eqToHom_eq_castHom, eqToHom_eq_castHom, D.castHom_comp_id_right,
        D.comp_castHom_mid, D.id_comp]
      have h := D.tensor_zero f
      have h' := congrArg (D.castHom (Nat.add_zero a.wires).symm rfl) h
      simpa [D.castHom_trans] using h')
    (pentagon := fun a b c d ↦ by
      change D.comp (D.tensor (eqToHom (show (⟨(a.wires + b.wires) + c.wires⟩ : MonoObj D) =
            ⟨a.wires + (b.wires + c.wires)⟩ by ext; exact Nat.add_assoc _ _ _)) (D.id d.wires))
          (D.comp (eqToHom (show (⟨(a.wires + (b.wires + c.wires)) + d.wires⟩ : MonoObj D) =
            ⟨a.wires + ((b.wires + c.wires) + d.wires)⟩ by ext; exact Nat.add_assoc _ _ _))
            (D.tensor (D.id a.wires)
              (eqToHom (show (⟨(b.wires + c.wires) + d.wires⟩ : MonoObj D) =
                ⟨b.wires + (c.wires + d.wires)⟩ by ext; exact Nat.add_assoc _ _ _)))) =
        D.comp (eqToHom (show (⟨((a.wires + b.wires) + c.wires) + d.wires⟩ : MonoObj D) =
            ⟨(a.wires + b.wires) + (c.wires + d.wires)⟩ by ext; exact Nat.add_assoc _ _ _))
          (eqToHom (show (⟨(a.wires + b.wires) + (c.wires + d.wires)⟩ : MonoObj D) =
            ⟨a.wires + (b.wires + (c.wires + d.wires))⟩ by ext; exact Nat.add_assoc _ _ _))
      simp only [eqToHom_eq_castHom, D.castHom_tensor_left, D.castHom_tensor_right, D.tensor_id,
        D.castHom_comp_id_right, D.castHom_trans])
    (triangle := fun a b ↦ by
      change D.comp (eqToHom (show (⟨(a.wires + 0) + b.wires⟩ : MonoObj D) =
            ⟨a.wires + (0 + b.wires)⟩ by ext; exact Nat.add_assoc _ _ _))
          (D.tensor (D.id a.wires)
            (eqToHom (show (⟨0 + b.wires⟩ : MonoObj D) = b by ext; exact Nat.zero_add _))) =
        D.tensor (eqToHom (show (⟨a.wires + 0⟩ : MonoObj D) = a by ext; exact Nat.add_zero _))
          (D.id b.wires)
      simp only [eqToHom_eq_castHom, D.castHom_tensor_left, D.castHom_tensor_right, D.tensor_id,
        D.comp_castHom_mid, D.id_comp, D.castHom_trans]
      exact D.castHom_id_eq _ _ _ _)

/-- Mathlib `BraidedCategory` instance on `MonoObj D`. -/
instance instBraidedCategory (D : MonoProp.{u}) : BraidedCategory (MonoObj D) where
  braiding a b :=
    { hom := D.swap a.wires b.wires
      inv := D.swap b.wires a.wires
      hom_inv_id := D.swap_swap a.wires b.wires
      inv_hom_id := D.swap_swap b.wires a.wires }
  braiding_naturality_right := fun a {_ _} f ↦ by
    change D.comp (D.tensor (D.id a.wires) f) (D.swap a.wires _) =
      D.comp (D.swap a.wires _) (D.tensor f (D.id a.wires))
    exact D.swap_natural (D.id a.wires) f
  braiding_naturality_left := fun {_ _} f b ↦ by
    change D.comp (D.tensor f (D.id b.wires)) (D.swap _ b.wires) =
      D.comp (D.swap _ b.wires) (D.tensor (D.id b.wires) f)
    exact D.swap_natural f (D.id b.wires)
  hexagon_forward := fun a b c ↦ by
    change D.comp (eqToHom (show (⟨(a.wires + b.wires) + c.wires⟩ : MonoObj D) =
          ⟨a.wires + (b.wires + c.wires)⟩ by ext; exact Nat.add_assoc _ _ _))
        (D.comp (D.swap a.wires (b.wires + c.wires))
          (eqToHom (show (⟨(b.wires + c.wires) + a.wires⟩ : MonoObj D) =
            ⟨b.wires + (c.wires + a.wires)⟩ by ext; exact Nat.add_assoc _ _ _))) =
      D.comp (D.tensor (D.swap a.wires b.wires) (D.id c.wires))
        (D.comp (eqToHom (show (⟨(b.wires + a.wires) + c.wires⟩ : MonoObj D) =
            ⟨b.wires + (a.wires + c.wires)⟩ by ext; exact Nat.add_assoc _ _ _))
          (D.tensor (D.id b.wires) (D.swap a.wires c.wires)))
    have h := congrArg (D.castHom rfl (Nat.add_assoc b.wires c.wires a.wires))
      (D.swap_add_right a.wires b.wires c.wires)
    simp only [eqToHom_eq_castHom, D.castHom_comp_id_right, D.comp_castHom_mid, D.id_comp,
      D.castHom_comp, D.castHom_trans, D.castHom_rfl] at h ⊢
    exact h.symm
  hexagon_reverse := fun a b c ↦ by
    change D.comp (eqToHom (show (⟨a.wires + (b.wires + c.wires)⟩ : MonoObj D) =
          ⟨(a.wires + b.wires) + c.wires⟩ by ext; exact (Nat.add_assoc _ _ _).symm))
        (D.comp (D.swap (a.wires + b.wires) c.wires)
          (eqToHom (show (⟨c.wires + (a.wires + b.wires)⟩ : MonoObj D) =
            ⟨(c.wires + a.wires) + b.wires⟩ by ext; exact (Nat.add_assoc _ _ _).symm))) =
      D.comp (D.tensor (D.id a.wires) (D.swap b.wires c.wires))
        (D.comp (eqToHom (show (⟨a.wires + (c.wires + b.wires)⟩ : MonoObj D) =
            ⟨(a.wires + c.wires) + b.wires⟩ by ext; exact (Nat.add_assoc _ _ _).symm))
          (D.tensor (D.swap a.wires c.wires) (D.id b.wires)))
    have h := congrArg (D.castHom rfl (Nat.add_assoc c.wires a.wires b.wires).symm)
      (D.swap_add_left a.wires b.wires c.wires)
    simp only [eqToHom_eq_castHom, D.castHom_comp_id_right, D.comp_castHom_mid, D.id_comp,
      D.castHom_comp, D.castHom_trans, D.castHom_rfl] at h ⊢
    exact h.symm

/-- Mathlib `SymmetricCategory` instance on `MonoObj D`. -/
instance instSymmetricCategory (D : MonoProp.{u}) : SymmetricCategory (MonoObj D) where
  symmetry := fun a b ↦ D.swap_swap a.wires b.wires

end MonoObj

/-- A symmetric compact-closed monochromatic prop (`main.tex:152-155`): every object `n` has a
symmetric cup `η_n : 0 → n + n` and cap `ε_n : n + n → 0` satisfying the snake equations and
monoidal compatibility. -/
structure CompactMonoProp extends MonoProp.{u} where
  /-- Cup morphism `η_n : 0 → n + n`. -/
  cup : ∀ n, Hom 0 (n + n)
  /-- Cap morphism `ε_n : n + n → 0`. -/
  cap : ∀ n, Hom (n + n) 0
  /-- Cup on zero wires is the identity. -/
  cup_zero : cup 0 = id 0
  /-- Cap on zero wires is the identity. -/
  cap_zero : cap 0 = id 0
  /-- Symmetry of the cup (`main.tex:154`, `cs0 = cs1`). -/
  cup_swap : ∀ n, comp (cup n) (swap n n) = cup n
  /-- Symmetry of the cap (`main.tex:154`, `cs3 = cs2`). -/
  swap_cap : ∀ n, comp (swap n n) (cap n) = cap n
  /-- Left snake / yanking equation (`main.tex:154`, `s0 = s2`). -/
  snake_left : ∀ n,
    comp (homCast (Nat.add_zero n) (Nat.add_assoc n n n).symm (tensor (id n) (cup n)))
      (homCast rfl (Nat.zero_add n) (tensor (cap n) (id n))) = id n
  /-- Right snake / yanking equation (`main.tex:154`, `s2 = s1`). -/
  snake_right : ∀ n,
    comp (homCast (Nat.zero_add n) (Nat.add_assoc n n n) (tensor (cup n) (id n)))
      (homCast rfl (Nat.add_zero n) (tensor (id n) (cap n))) = id n
  /-- Monoidal multiplicativity of cups (`η_{n+m}` splits into `η_n`, `η_m`, and a middle swap). -/
  cup_add : ∀ n m,
    cup (n + m) =
      comp (homCast (Nat.zero_add 0)
          (show (n + n) + (m + m) = n + ((n + m) + m) by omega)
          (tensor (cup n) (cup m)))
        (homCast (show n + (n + m) + m = n + ((n + m) + m) by omega)
          (show n + (m + n) + m = (n + m) + (n + m) by omega)
          (tensor (tensor (id n) (swap n m)) (id m)))
  /-- Monoidal multiplicativity of caps (`ε_{n+m}` splits into a middle swap, `ε_n`, and `ε_m`). -/
  cap_add : ∀ n m,
    cap (n + m) =
      comp (homCast (show n + (m + n) + m = (n + m) + (n + m) by omega)
          (show n + (n + m) + m = (n + n) + (m + m) by omega)
          (tensor (tensor (id n) (swap m n)) (id m)))
        (homCast rfl (Nat.zero_add 0) (tensor (cap n) (cap m)))

/-- Every object in a `CompactMonoProp` is self-dual in Mathlib's `ExactPairing` sense. -/
@[instance_reducible]
def CompactMonoProp.exactPairing (D : CompactMonoProp.{u}) (n : MonoObj D.toMonoProp) :
    ExactPairing n n where
  coevaluation' := D.cup n.wires
  evaluation' := D.cap n.wires
  coevaluation_evaluation' := by
    change D.toMonoProp.comp
      (D.toMonoProp.tensor (D.toMonoProp.id n.wires) (D.cup n.wires))
      (D.toMonoProp.comp
        (eqToHom (show (⟨n.wires + (n.wires + n.wires)⟩ : MonoObj D.toMonoProp) =
          ⟨(n.wires + n.wires) + n.wires⟩ by ext; exact (Nat.add_assoc _ _ _).symm))
        (D.toMonoProp.tensor (D.cap n.wires) (D.toMonoProp.id n.wires))) =
      D.toMonoProp.comp
        (eqToHom (show (⟨n.wires + 0⟩ : MonoObj D.toMonoProp) = n by ext; exact Nat.add_zero _))
        (eqToHom (show n = ⟨0 + n.wires⟩ by ext; exact (Nat.zero_add _).symm))
    have hs := congrArg (D.toMonoProp.castHom (Nat.add_zero n.wires).symm
      (Nat.zero_add n.wires).symm) (D.snake_left n.wires)
    simp only [MonoObj.eqToHom_eq_castHom, D.toMonoProp.comp_castHom_mid,
      D.toMonoProp.id_comp, D.toMonoProp.castHom_comp,
      D.toMonoProp.castHom_trans] at hs ⊢
    exact hs
  evaluation_coevaluation' := by
    change D.toMonoProp.comp
      (D.toMonoProp.tensor (D.cup n.wires) (D.toMonoProp.id n.wires))
      (D.toMonoProp.comp
        (eqToHom (show (⟨(n.wires + n.wires) + n.wires⟩ : MonoObj D.toMonoProp) =
          ⟨n.wires + (n.wires + n.wires)⟩ by ext; exact Nat.add_assoc _ _ _))
        (D.toMonoProp.tensor (D.toMonoProp.id n.wires) (D.cap n.wires))) =
      D.toMonoProp.comp
        (eqToHom (show (⟨0 + n.wires⟩ : MonoObj D.toMonoProp) = n by ext; exact Nat.zero_add _))
        (eqToHom (show n = ⟨n.wires + 0⟩ by ext; exact (Nat.add_zero _).symm))
    have hs := congrArg (D.toMonoProp.castHom (Nat.zero_add n.wires).symm
      (Nat.add_zero n.wires).symm) (D.snake_right n.wires)
    simp only [MonoObj.eqToHom_eq_castHom, D.toMonoProp.comp_castHom_mid,
      D.toMonoProp.id_comp, D.toMonoProp.castHom_comp,
      D.toMonoProp.castHom_trans] at hs ⊢
    exact hs

/-! ### Scalable types and objects of `S D` (§1.2) -/

/-- An object of the `ℕ+`-colored prop `S D` (`main.tex:159`): a list of positive wire
thicknesses `[n₁] ⊗ ⋯ ⊗ [nᵣ]`, with empty list `[]` representing the tensor unit `[0]`. -/
@[ext]
structure ScalableObj where
  /-- The list of positive wire thicknesses. -/
  wires : List ℕ+
deriving DecidableEq

namespace ScalableObj

/-- The tensor unit `[0]`. -/
@[expose] def unit : ScalableObj := ⟨[]⟩

/-- A single wire of thickness `[k]` for `k : ℕ+`. -/
@[expose] def wire (k : ℕ+) : ScalableObj := ⟨[k]⟩

/-- Tensor product of objects (`a ⊗ b`). -/
@[expose] def tensor (a b : ScalableObj) : ScalableObj := ⟨a.wires ++ b.wires⟩

/-- Tensor power `[k]^n` (`main.tex:159`, with `[k]^0 = [0]`). -/
@[expose] def wirePow (k : ℕ+) (n : ℕ) : ScalableObj := ⟨List.replicate n k⟩

/-- Total wire count (size) `|a|` (`main.tex:159`: `|[n]| = n`, `|a ⊗ b| = |a| + |b|`). -/
@[expose] def size (a : ScalableObj) : ℕ :=
  (a.wires.map PNat.val).sum

/-- The boxed object `[|a|]` (equal to `[0]` when `|a| = 0` and `[n]` when `|a| = n > 0`). -/
@[expose] def box (a : ScalableObj) : ScalableObj :=
  match a.size with
  | 0 => unit
  | n + 1 => wire n.succPNat

/-- The thickened object `T_k(a)` multiplying every wire thickness by `k` (`main.tex:183`). -/
@[expose] def thicken (k : ℕ+) (a : ScalableObj) : ScalableObj :=
  ⟨a.wires.map (fun m ↦ k * m)⟩

@[simp] theorem size_unit : size unit = 0 := rfl

@[simp] theorem size_wire (k : ℕ+) : size (wire k) = k.val := by
  simp [size, wire]

@[simp] theorem size_tensor (a b : ScalableObj) :
    size (tensor a b) = size a + size b := by
  simp [size, tensor, List.map_append, List.sum_append]

@[simp] theorem size_wirePow (k : ℕ+) (n : ℕ) :
    size (wirePow k n) = n * k.val := by
  simp [size, wirePow]

theorem size_wirePow_one (n : ℕ) :
    size (wirePow 1 n) = n := by
  simp [size_wirePow]

@[simp] theorem size_box (a : ScalableObj) : size (box a) = size a := by
  unfold box
  split <;> simp_all [size, unit, wire]

@[simp] theorem size_thicken (k : ℕ+) (a : ScalableObj) :
    size (thicken k a) = k.val * size a := by
  cases a with
  | mk l =>
    induction l with
    | nil => simp [size, thicken]
    | cons m rest ih =>
      simp only [size, thicken, List.map_cons, List.sum_cons] at ih ⊢
      have hm : (k * m).val = k.val * m.val := rfl
      rw [hm, ih, Nat.mul_add]

theorem tensor_assoc (a b c : ScalableObj) :
    tensor (tensor a b) c = tensor a (tensor b c) :=
  ScalableObj.ext (List.append_assoc a.wires b.wires c.wires)

@[simp] theorem unit_tensor (a : ScalableObj) : tensor unit a = a :=
  ScalableObj.ext rfl

@[simp] theorem tensor_unit (a : ScalableObj) : tensor a unit = a :=
  ScalableObj.ext (List.append_nil a.wires)

private theorem list_replicate_add {α : Type*} (k : α) (n m : ℕ) :
    List.replicate (n + m) k = List.replicate n k ++ List.replicate m k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]; rfl

theorem wirePow_add (k : ℕ+) (n m : ℕ) :
    wirePow k (n + m) = tensor (wirePow k n) (wirePow k m) :=
  ScalableObj.ext (list_replicate_add k n m)

@[simp] theorem wirePow_zero (k : ℕ+) : wirePow k 0 = unit := rfl

@[simp] theorem wirePow_one (k : ℕ+) : wirePow k 1 = wire k := rfl

@[simp] theorem thicken_unit (k : ℕ+) : thicken k unit = unit := rfl

@[simp] theorem thicken_wire (k m : ℕ+) : thicken k (wire m) = wire (k * m) := rfl

theorem thicken_tensor (k : ℕ+) (a b : ScalableObj) :
    thicken k (tensor a b) = tensor (thicken k a) (thicken k b) := by
  ext; simp [thicken, tensor]

@[simp] theorem thicken_one (a : ScalableObj) : thicken 1 a = a := by
  ext; simp [thicken]

theorem thicken_mul (l k : ℕ+) (a : ScalableObj) :
    thicken l (thicken k a) = thicken (l * k) a := by
  ext; simp [thicken, mul_assoc]

theorem thicken_wirePow (l k : ℕ+) (n : ℕ) :
    thicken l (wirePow k n) = wirePow (l * k) n := by
  ext; simp [thicken, wirePow]

theorem box_eq_unit_iff (a : ScalableObj) : box a = unit ↔ size a = 0 := by
  constructor
  · intro h
    have := congrArg size h
    simpa using this
  · intro h
    simp [box, h]

theorem unit_wires : unit.wires = [] := rfl

theorem wire_wires (k : ℕ+) : (wire k).wires = [k] := rfl

theorem tensor_wires (a b : ScalableObj) : (tensor a b).wires = a.wires ++ b.wires := rfl

theorem wirePow_wires (k : ℕ+) (n : ℕ) : (wirePow k n).wires = List.replicate n k := rfl

theorem thicken_wires (k : ℕ+) (a : ScalableObj) :
    (thicken k a).wires = a.wires.map (fun m ↦ k * m) := rfl

theorem box_eq_wire_of_size_succ {a : ScalableObj} {r : ℕ} (h : a.size = r + 1) :
    a.box = wire r.succPNat := by
  simp [box, h]

theorem wire_tensor_wirePow (k : ℕ+) (n : ℕ) :
    (wire k).tensor (wirePow k n) = wirePow k (n + 1) :=
  ScalableObj.ext (by simp [wire, tensor, wirePow, List.replicate_succ])

end ScalableObj

theorem succPNat_add_one (n : ℕ) : (n + 1).succPNat = 1 + n.succPNat := by
  apply Subtype.ext; change n + 2 = 1 + (n + 1); omega

theorem succPNat_natPred (k : ℕ+) : k.natPred.succPNat = k :=
  PNat.succPNat_natPred k

/-! ### Multiplexing in a monochromatic prop -/

namespace MonoProp

/-- Uninterleave permutation in `D` for a list of wire sizes `a` and multiplicity `1 + k`. -/
def uninterleaveD (D : MonoProp.{u}) (k : ℕ+) :
    ∀ (a : ScalableObj), D.Hom (a.thicken (1 + k)).size (a.size + (a.thicken k).size)
  | ⟨[]⟩ => D.id 0
  | ⟨m :: rest⟩ =>
    have h1 : (ScalableObj.thicken (1 + k) ⟨m :: rest⟩).size =
        (m.val + k.val * m.val) + (ScalableObj.thicken (1 + k) ⟨rest⟩).size := by
      rw [ScalableObj.size_thicken, ScalableObj.size_thicken]
      change (1 + k.val) * (m.val + ScalableObj.size ⟨rest⟩) =
        (m.val + k.val * m.val) + (1 + k.val) * ScalableObj.size ⟨rest⟩
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    have h2 : (m.val + k.val * m.val) +
        (ScalableObj.size ⟨rest⟩ + (ScalableObj.thicken k ⟨rest⟩).size) =
        (m.val + (k.val * m.val + ScalableObj.size ⟨rest⟩)) +
          (ScalableObj.thicken k ⟨rest⟩).size := by omega
    have h3 : (m.val + (ScalableObj.size ⟨rest⟩ + k.val * m.val)) +
        (ScalableObj.thicken k ⟨rest⟩).size =
        ScalableObj.size ⟨m :: rest⟩ + (ScalableObj.thicken k ⟨m :: rest⟩).size := by
      rw [ScalableObj.size_thicken, ScalableObj.size_thicken]
      change (m.val + (ScalableObj.size ⟨rest⟩ + k.val * m.val)) +
          k.val * ScalableObj.size ⟨rest⟩ =
        (m.val + ScalableObj.size ⟨rest⟩) + k.val * (m.val + ScalableObj.size ⟨rest⟩)
      rw [Nat.mul_add]; omega
    let step1 := D.castHom h1.symm h2
      (D.tensor (D.id (m.val + k.val * m.val)) (D.uninterleaveD k ⟨rest⟩))
    let step2 := D.castHom rfl h3
      (D.tensor (D.tensor (D.id m.val) (D.swap (k.val * m.val) (ScalableObj.size ⟨rest⟩)))
        (D.id (ScalableObj.thicken k ⟨rest⟩).size))
    D.comp step1 step2

/-- Interleave permutation in `D`, inverse to `uninterleaveD`. -/
def interleaveD (D : MonoProp.{u}) (k : ℕ+) :
    ∀ (a : ScalableObj), D.Hom (a.size + (a.thicken k).size) (a.thicken (1 + k)).size
  | ⟨[]⟩ => D.id 0
  | ⟨m :: rest⟩ =>
    have h1 : (m.val + (ScalableObj.size ⟨rest⟩ + k.val * m.val)) +
        (ScalableObj.thicken k ⟨rest⟩).size =
        ScalableObj.size ⟨m :: rest⟩ + (ScalableObj.thicken k ⟨m :: rest⟩).size := by
      rw [ScalableObj.size_thicken, ScalableObj.size_thicken]
      change (m.val + (ScalableObj.size ⟨rest⟩ + k.val * m.val)) +
          k.val * ScalableObj.size ⟨rest⟩ =
        (m.val + ScalableObj.size ⟨rest⟩) + k.val * (m.val + ScalableObj.size ⟨rest⟩)
      rw [Nat.mul_add]; omega
    have h2 : (m.val + k.val * m.val) +
        (ScalableObj.size ⟨rest⟩ + (ScalableObj.thicken k ⟨rest⟩).size) =
        (m.val + (k.val * m.val + ScalableObj.size ⟨rest⟩)) +
          (ScalableObj.thicken k ⟨rest⟩).size := by omega
    have h3 : (ScalableObj.thicken (1 + k) ⟨m :: rest⟩).size =
        (m.val + k.val * m.val) + (ScalableObj.thicken (1 + k) ⟨rest⟩).size := by
      rw [ScalableObj.size_thicken, ScalableObj.size_thicken]
      change (1 + k.val) * (m.val + ScalableObj.size ⟨rest⟩) =
        (m.val + k.val * m.val) + (1 + k.val) * ScalableObj.size ⟨rest⟩
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    let step1 := D.castHom h1 rfl
      (D.tensor (D.tensor (D.id m.val) (D.swap (ScalableObj.size ⟨rest⟩) (k.val * m.val)))
        (D.id (ScalableObj.thicken k ⟨rest⟩).size))
    let step2 := D.castHom h2 h3.symm
      (D.tensor (D.id (m.val + k.val * m.val)) (D.interleaveD k ⟨rest⟩))
    D.comp step1 step2

/-- Inductive `(r + 1)`-fold thickening in `D`, indexed structurally by `r : ℕ`. -/
def thickenDNat (D : MonoProp.{u}) :
    ∀ (r : ℕ) (a b : ScalableObj), D.Hom a.size b.size →
      D.Hom (a.thicken r.succPNat).size (b.thicken r.succPNat).size
  | 0, a, b, f =>
    D.castHom (by simp [ScalableObj.size_thicken]) (by simp [ScalableObj.size_thicken]) f
  | r + 1, a, b, f =>
    D.castHom (congrArg (fun k ↦ (a.thicken k).size) (succPNat_add_one r).symm)
      (congrArg (fun k ↦ (b.thicken k).size) (succPNat_add_one r).symm)
      (D.comp (D.uninterleaveD r.succPNat a)
        (D.comp (D.tensor f (D.thickenDNat r a b f)) (D.interleaveD r.succPNat b)))

/-- `k`-fold thickening in `D` corresponding to `|T_k(f)|` (`main.tex:189-201`). -/
def thickenD (D : MonoProp.{u}) (k : ℕ+) (a b : ScalableObj) (f : D.Hom a.size b.size) :
    D.Hom (a.thicken k).size (b.thicken k).size :=
  D.castHom (congrArg (fun r ↦ (a.thicken r).size) (succPNat_natPred k))
    (congrArg (fun r ↦ (b.thicken r).size) (succPNat_natPred k))
    (D.thickenDNat k.natPred a b f)

theorem uninterleaveD_comp_interleaveD (D : MonoProp.{u}) (k : ℕ+) (a : ScalableObj) :
    D.comp (D.uninterleaveD k a) (D.interleaveD k a) = D.id (a.thicken (1 + k)).size := by
  cases a with
  | mk l =>
    induction l with
    | nil =>
      simp only [uninterleaveD, interleaveD, ScalableObj.thicken, ScalableObj.size]
      exact D.id_comp _
    | cons m rest ih =>
      simp only [uninterleaveD, interleaveD]
      rw [D.comp_assoc, ← D.comp_assoc (D.castHom rfl _ _),
        D.castHom_comp_castHom, D.castHom_rfl,
        D.tensor_comp, D.tensor_comp, D.id_comp, D.swap_swap, D.id_comp,
        D.tensor_id, D.tensor_id, D.id_comp,
        D.castHom_comp_castHom, D.tensor_comp, D.id_comp, ih, D.tensor_id, D.castHom_id]

theorem interleaveD_comp_uninterleaveD (D : MonoProp.{u}) (k : ℕ+) (a : ScalableObj) :
    D.comp (D.interleaveD k a) (D.uninterleaveD k a) =
      D.id (a.size + (a.thicken k).size) := by
  cases a with
  | mk l =>
    induction l with
    | nil =>
      simp only [uninterleaveD, interleaveD, ScalableObj.thicken, ScalableObj.size]
      exact D.id_comp _
    | cons m rest ih =>
      simp only [uninterleaveD, interleaveD]
      rw [D.comp_assoc, ← D.comp_assoc (D.castHom _ _ (D.tensor (D.id _) _)),
        D.castHom_comp_castHom, D.tensor_comp, D.id_comp, ih, D.tensor_id, D.castHom_id,
        D.id_comp, D.castHom_comp_castHom, D.tensor_comp, D.tensor_comp,
        D.id_comp, D.swap_swap, D.id_comp, D.tensor_id, D.tensor_id, D.castHom_id]

/-- Wire-level multiplexing `|S_k(f)| : n * k → m * k` in `D`. -/
def multiplex (D : MonoProp.{u}) (k : ℕ+) {n m : ℕ} (f : D.Hom n m) :
    D.Hom (n * k.val) (m * k.val) :=
  D.castHom (by simp [ScalableObj.size_thicken, Nat.mul_comm])
    (by simp [ScalableObj.size_thicken, Nat.mul_comm])
    (D.thickenD k (ScalableObj.wirePow 1 n) (ScalableObj.wirePow 1 m)
      (D.castHom (ScalableObj.size_wirePow_one n).symm (ScalableObj.size_wirePow_one m).symm f))

@[simp] theorem uninterleaveD_nil (D : MonoProp.{u}) (k : ℕ+) :
    D.uninterleaveD k ⟨[]⟩ = D.id 0 := by
  unfold uninterleaveD; rfl

theorem uninterleaveD_cons (D : MonoProp.{u}) (k m : ℕ+) (rest : List ℕ+) :
    D.uninterleaveD k ⟨m :: rest⟩ =
      D.comp
        (D.castHom
          (by
            rw [ScalableObj.size_thicken, ScalableObj.size_thicken]
            change (m.val + k.val * m.val) + (1 + k.val) * ScalableObj.size ⟨rest⟩ =
              (1 + k.val) * (m.val + ScalableObj.size ⟨rest⟩)
            simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul])
          (by omega)
          (D.tensor (D.id (m.val + k.val * m.val)) (D.uninterleaveD k ⟨rest⟩)))
        (D.castHom rfl
          (by
            rw [ScalableObj.size_thicken, ScalableObj.size_thicken]
            change (m.val + (ScalableObj.size ⟨rest⟩ + k.val * m.val)) +
                k.val * ScalableObj.size ⟨rest⟩ =
              (m.val + ScalableObj.size ⟨rest⟩) + k.val * (m.val + ScalableObj.size ⟨rest⟩)
            rw [Nat.mul_add]; omega)
          (D.tensor (D.tensor (D.id m.val) (D.swap (k.val * m.val) (ScalableObj.size ⟨rest⟩)))
            (D.id (ScalableObj.thicken k ⟨rest⟩).size))) := by
  simp [uninterleaveD]

@[simp] theorem interleaveD_nil (D : MonoProp.{u}) (k : ℕ+) :
    D.interleaveD k ⟨[]⟩ = D.id 0 := by
  unfold interleaveD; rfl

theorem interleaveD_cons (D : MonoProp.{u}) (k m : ℕ+) (rest : List ℕ+) :
    D.interleaveD k ⟨m :: rest⟩ =
      D.comp
        (D.castHom
          (by
            rw [ScalableObj.size_thicken, ScalableObj.size_thicken]
            change (m.val + (ScalableObj.size ⟨rest⟩ + k.val * m.val)) +
                k.val * ScalableObj.size ⟨rest⟩ =
              (m.val + ScalableObj.size ⟨rest⟩) + k.val * (m.val + ScalableObj.size ⟨rest⟩)
            rw [Nat.mul_add]; omega)
          rfl
          (D.tensor (D.tensor (D.id m.val) (D.swap (ScalableObj.size ⟨rest⟩) (k.val * m.val)))
            (D.id (ScalableObj.thicken k ⟨rest⟩).size)))
        (D.castHom (by omega)
          (by
            rw [ScalableObj.size_thicken, ScalableObj.size_thicken]
            change (m.val + k.val * m.val) + (1 + k.val) * ScalableObj.size ⟨rest⟩ =
              (1 + k.val) * (m.val + ScalableObj.size ⟨rest⟩)
            simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul])
          (D.tensor (D.id (m.val + k.val * m.val)) (D.interleaveD k ⟨rest⟩))) := by
  simp [interleaveD]

theorem thickenDNat_zero (D : MonoProp.{u}) (a b : ScalableObj) (f : D.Hom a.size b.size) :
    D.thickenDNat 0 a b f =
      D.castHom (by simp [ScalableObj.size_thicken]) (by simp [ScalableObj.size_thicken]) f := by
  rfl

theorem thickenDNat_succ (D : MonoProp.{u}) (r : ℕ) (a b : ScalableObj)
    (f : D.Hom a.size b.size) :
    D.thickenDNat (r + 1) a b f =
      D.castHom (congrArg (fun k ↦ (a.thicken k).size) (succPNat_add_one r).symm)
        (congrArg (fun k ↦ (b.thicken k).size) (succPNat_add_one r).symm)
        (D.comp (D.uninterleaveD r.succPNat a)
          (D.comp (D.tensor f (D.thickenDNat r a b f)) (D.interleaveD r.succPNat b))) := by
  rfl

theorem thickenD_eq_thickenDNat (D : MonoProp.{u}) (k : ℕ+) (a b : ScalableObj)
    (f : D.Hom a.size b.size) :
    D.thickenD k a b f =
      D.castHom (congrArg (fun r ↦ (a.thicken r).size) (succPNat_natPred k))
        (congrArg (fun r ↦ (b.thicken r).size) (succPNat_natPred k))
        (D.thickenDNat k.natPred a b f) := by
  rfl

theorem multiplex_eq_thickenD (D : MonoProp.{u}) (k : ℕ+) {n m : ℕ} (f : D.Hom n m) :
    D.multiplex k f =
      D.castHom (by simp [ScalableObj.size_thicken, Nat.mul_comm])
        (by simp [ScalableObj.size_thicken, Nat.mul_comm])
        (D.thickenD k (ScalableObj.wirePow 1 n) (ScalableObj.wirePow 1 m)
          (D.castHom (ScalableObj.size_wirePow_one n).symm
            (ScalableObj.size_wirePow_one m).symm f)) := by
  rfl

theorem multiplex_one (D : MonoProp.{u}) {n m : ℕ} (f : D.Hom n m) :
    D.multiplex 1 f =
      D.castHom (show n = n * (1 : ℕ+).val from (Nat.mul_one n).symm)
        (show m = m * (1 : ℕ+).val from (Nat.mul_one m).symm) f := by
  unfold multiplex thickenD
  have h1 : D.thickenDNat (1 : ℕ+).natPred (ScalableObj.wirePow 1 n) (ScalableObj.wirePow 1 m)
      (D.castHom (ScalableObj.size_wirePow_one n).symm (ScalableObj.size_wirePow_one m).symm f) =
      D.castHom (by simp) (by simp) f := by
    change D.thickenDNat 0 _ _ _ = _
    simp only [thickenDNat, D.castHom_trans]; rfl
  rw [h1, D.castHom_trans, D.castHom_trans]

end MonoProp

end Papers.arxiv_2104_01043
