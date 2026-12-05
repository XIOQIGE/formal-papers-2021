module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Li, Ying Hou, Liangyun Chen, "Product
   and complex structures on 3-Bihom-Lie algebras", arXiv:2101.01113 (v1),
   https://arxiv.org/abs/2101.01113. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Foundations of $3$-Bihom-Lie Algebras and Nijenhuis Operators

This module formalizes Section 2 of Juan Li, Ying Hou, and Liangyun Chen,
*Product and complex structures on 3-Bihom-Lie algebras* (`arXiv:2101.01113v1`), over an arbitrary
commutative ring `R`:

1. **$3$-Bihom-Lie algebras and regularity**: `IsBihom3LieBracket`, `Bihom3LieAlgebra`,
   `Bihom3LieAlgebra.IsRegular`, `Bihom3LieAlgebra.IsAbelian`, and cyclic skew-symmetry
   `Bihom3LieAlgebra.bihom_skew_cyclic`.
2. **Bihom subalgebras, Bihom ideals, morphisms, and equivalences**:
   `Bihom3LieAlgebra.IsSubalgebra`, `BihomSubalgebra` (with `SetLike`, lattice bounds, and induced
   $3$-Bihom-Lie algebra structure `BihomSubalgebra.toBihom3LieAlgebra`),
   `Bihom3LieAlgebra.IsIdeal`, `BihomIdeal`, `Bihom3LieHom`, and `Bihom3LieEquiv`.
3. **Nijenhuis operators on $3$-Bihom-Lie algebras**: `Bihom3LieAlgebra.IsNijenhuisOp` and its
   equivalent power characterization `Bihom3LieAlgebra.isNijenhuisOp_iff_pow`.
4. **Basis verification criteria**: multilinear reduction of $3$-Bihom-Lie axioms to basis
   elements (`IsBihom3LieBracket.of_basis`).

## Main declarations

- `IsBihom3LieBracket`, `Bihom3LieAlgebra`: $3$-Bihom-Lie algebra
  $(L, [\cdot, \cdot, \cdot], \alpha, \beta)$.
- `Bihom3LieAlgebra.IsRegular`, `Bihom3LieAlgebra.IsAbelian`: regular and abelian $3$-Bihom-Lie
  algebras.
- `Bihom3LieAlgebra.IsSubalgebra`, `BihomSubalgebra`, `Bihom3LieAlgebra.IsIdeal`, `BihomIdeal`:
  Bihom subalgebras and Bihom ideals.
- `Bihom3LieHom`, `Bihom3LieEquiv`: homomorphisms and isomorphisms of $3$-Bihom-Lie algebras.
- `Bihom3LieAlgebra.IsNijenhuisOp`: Nijenhuis operators on $3$-Bihom-Lie algebras.

## Source correspondence

From `main.tex` (Section 2, `arXiv:2101.01113v1`):
- Definition 2.1 (`defn` at line 86): `IsBihom3LieBracket`, `Bihom3LieAlgebra`,
  `Bihom3LieAlgebra.IsRegular`.
- Definition 2.2 (`defn` at line 106): `Bihom3LieAlgebra.IsSubalgebra`, `BihomSubalgebra`,
  `Bihom3LieAlgebra.IsIdeal`, `BihomIdeal`.
- Definition 2.3 (`defn` at line 111): `Bihom3LieAlgebra.IsNijenhuisOp`.

## Formalization notes

None in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2101_01113

universe u v w

/-! ### 1. $3$-Bihom-Lie Algebras -/

section Core

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- Predicate characterizing when a trilinear map `bracket : V →ₗ[R] V →ₗ[R] V →ₗ[R] V` and two
commuting linear endomorphisms `alpha, beta : Module.End R V` form a $3$-Bihom-Lie algebra on
`V`. -/
class IsBihom3LieBracket (bracket : V →ₗ[R] V →ₗ[R] V →ₗ[R] V)
    (alpha beta : Module.End R V) : Prop where
  /-- Commutativity of the two twisting maps: `α ∘ β = β ∘ α`. -/
  alpha_beta_comm : alpha.comp beta = beta.comp alpha
  /-- Multiplicativity of `α` with respect to the ternary bracket. -/
  alpha_bracket : ∀ x y z : V, alpha (bracket x y z) = bracket (alpha x) (alpha y) (alpha z)
  /-- Multiplicativity of `β` with respect to the ternary bracket. -/
  beta_bracket : ∀ x y z : V, beta (bracket x y z) = bracket (beta x) (beta y) (beta z)
  /-- Left Bihom-skewsymmetry: `[β(x), β(y), α(z)] = -[β(y), β(x), α(z)]`. -/
  bihom_skew_left : ∀ x y z : V,
    bracket (beta x) (beta y) (alpha z) = -bracket (beta y) (beta x) (alpha z)
  /-- Right Bihom-skewsymmetry: `[β(x), β(y), α(z)] = -[β(x), β(z), α(y)]`. -/
  bihom_skew_right : ∀ x y z : V,
    bracket (beta x) (beta y) (alpha z) = -bracket (beta x) (beta z) (alpha y)
  /-- The $3$-BiHom-Jacobi identity. -/
  bihom_jacobi : ∀ u v x y z : V,
    bracket (beta (beta u)) (beta (beta v)) (bracket (beta x) (beta y) (alpha z)) =
      bracket (beta (beta y)) (beta (beta z)) (bracket (beta u) (beta v) (alpha x)) -
      bracket (beta (beta x)) (beta (beta z)) (bracket (beta u) (beta v) (alpha y)) +
      bracket (beta (beta x)) (beta (beta y)) (bracket (beta u) (beta v) (alpha z))

private theorem basis_induction {ι : Type*} (b : Module.Basis ι R V) (P : V → Prop)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) x, P x → P (r • x)) (hb : ∀ i : ι, P (b i)) (x : V) : P x := by
  rw [← b.linearCombination_repr x]
  induction b.repr x using Finsupp.induction with
  | zero => simpa using h0
  | single_add i a f _ _ ih =>
    simpa [Finsupp.linearCombination_single] using hadd _ _ (hsmul a (b i) (hb i)) ih

/-- Two trilinear maps `V →ₗ[R] V →ₗ[R] V →ₗ[R] V` agreeing on all triples of basis vectors are
equal everywhere. -/
theorem trilinear_ext_of_basis {ι : Type*} (b : Module.Basis ι R V)
    (f g : V →ₗ[R] V →ₗ[R] V →ₗ[R] V)
    (h : ∀ i j k : ι, f (b i) (b j) (b k) = g (b i) (b j) (b k)) :
    ∀ x y z : V, f x y z = g x y z := by
  have h1 : ∀ i j : ι, f (b i) (b j) = g (b i) (b j) :=
    fun i j ↦ b.ext fun k ↦ h i j k
  have h2 : ∀ i : ι, f (b i) = g (b i) :=
    fun i ↦ b.ext fun j ↦ h1 i j
  have h3 : f = g := b.ext h2
  intro x y z
  rw [h3]

/-- Basis criterion for `IsBihom3LieBracket`: since all defining identities are multilinear in
their arguments, it suffices to verify them on elements of a basis `b`. -/
theorem IsBihom3LieBracket.of_basis {ι : Type*} (b : Module.Basis ι R V)
    (bracket : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (alpha beta : Module.End R V)
    (hcomm : ∀ i : ι, alpha (beta (b i)) = beta (alpha (b i)))
    (hα : ∀ i j k : ι,
      alpha (bracket (b i) (b j) (b k)) = bracket (alpha (b i)) (alpha (b j)) (alpha (b k)))
    (hβ : ∀ i j k : ι,
      beta (bracket (b i) (b j) (b k)) = bracket (beta (b i)) (beta (b j)) (beta (b k)))
    (hskewL : ∀ i j k : ι,
      bracket (beta (b i)) (beta (b j)) (alpha (b k)) =
        -bracket (beta (b j)) (beta (b i)) (alpha (b k)))
    (hskewR : ∀ i j k : ι,
      bracket (beta (b i)) (beta (b j)) (alpha (b k)) =
        -bracket (beta (b i)) (beta (b k)) (alpha (b j)))
    (hjac : ∀ i₁ i₂ i₃ i₄ i₅ : ι,
      bracket (beta (beta (b i₁))) (beta (beta (b i₂)))
          (bracket (beta (b i₃)) (beta (b i₄)) (alpha (b i₅))) =
        bracket (beta (beta (b i₄))) (beta (beta (b i₅)))
          (bracket (beta (b i₁)) (beta (b i₂)) (alpha (b i₃))) -
        bracket (beta (beta (b i₃))) (beta (beta (b i₅)))
          (bracket (beta (b i₁)) (beta (b i₂)) (alpha (b i₄))) +
        bracket (beta (beta (b i₃))) (beta (beta (b i₄)))
          (bracket (beta (b i₁)) (beta (b i₂)) (alpha (b i₅)))) :
    IsBihom3LieBracket bracket alpha beta where
  alpha_beta_comm := b.ext hcomm
  alpha_bracket x y z := by
    induction x using basis_induction b with
    | h0 => simp
    | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
    | hsmul r x hx => simp [hx]
    | hb i =>
      induction y using basis_induction b with
      | h0 => simp
      | hadd y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
      | hsmul r y hy => simp [hy]
      | hb j =>
        induction z using basis_induction b with
        | h0 => simp
        | hadd z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
        | hsmul r z hz => simp [hz]
        | hb k => exact hα i j k
  beta_bracket x y z := by
    induction x using basis_induction b with
    | h0 => simp
    | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
    | hsmul r x hx => simp [hx]
    | hb i =>
      induction y using basis_induction b with
      | h0 => simp
      | hadd y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
      | hsmul r y hy => simp [hy]
      | hb j =>
        induction z using basis_induction b with
        | h0 => simp
        | hadd z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
        | hsmul r z hz => simp [hz]
        | hb k => exact hβ i j k
  bihom_skew_left x y z := by
    induction x using basis_induction b with
    | h0 => simp
    | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]; abel
    | hsmul r x hx => simp [hx]
    | hb i =>
      induction y using basis_induction b with
      | h0 => simp
      | hadd y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]; abel
      | hsmul r y hy => simp [hy]
      | hb j =>
        induction z using basis_induction b with
        | h0 => simp
        | hadd z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]; abel
        | hsmul r z hz => simp [hz]
        | hb k => exact hskewL i j k
  bihom_skew_right x y z := by
    induction x using basis_induction b with
    | h0 => simp
    | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]; abel
    | hsmul r x hx => simp [hx]
    | hb i =>
      induction y using basis_induction b with
      | h0 => simp
      | hadd y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]; abel
      | hsmul r y hy => simp [hy]
      | hb j =>
        induction z using basis_induction b with
        | h0 => simp
        | hadd z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]; abel
        | hsmul r z hz => simp [hz]
        | hb k => exact hskewR i j k
  bihom_jacobi u v x y z := by
    induction u using basis_induction b with
    | h0 => simp
    | hadd u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂]; abel
    | hsmul r u hu => simp [hu, smul_sub, smul_add]
    | hb i₁ =>
      induction v using basis_induction b with
      | h0 => simp
      | hadd v₁ v₂ hv₁ hv₂ => simp [hv₁, hv₂]; abel
      | hsmul r v hv => simp [hv, smul_sub, smul_add]
      | hb i₂ =>
        induction x using basis_induction b with
        | h0 => simp
        | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]; abel
        | hsmul r x hx => simp [hx, smul_sub, smul_add]
        | hb i₃ =>
          induction y using basis_induction b with
          | h0 => simp
          | hadd y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]; abel
          | hsmul r y hy => simp [hy, smul_sub, smul_add]
          | hb i₄ =>
            induction z using basis_induction b with
            | h0 => simp
            | hadd z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]; abel
            | hsmul r z hz => simp [hz, smul_sub, smul_add]
            | hb i₅ => exact hjac i₁ i₂ i₃ i₄ i₅

variable (R V) in
/-- A $3$-Bihom-Lie algebra `(V, [·, ·, ·], α, β)` over a commutative ring `R`, bundled as an
`R`-trilinear bracket and two commuting `R`-linear endomorphisms satisfying the $3$-Bihom-Lie
axioms. -/
def Bihom3LieAlgebra : Type _ :=
  { triple : (V →ₗ[R] V →ₗ[R] V →ₗ[R] V) × Module.End R V × Module.End R V //
    IsBihom3LieBracket triple.1 triple.2.1 triple.2.2 }

namespace Bihom3LieAlgebra

/-- Construct a `Bihom3LieAlgebra R V` from its trilinear bracket, two endomorphisms, and
`IsBihom3LieBracket` proof. -/
def mk' (bracket : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (alpha beta : Module.End R V)
    (h : IsBihom3LieBracket bracket alpha beta) : Bihom3LieAlgebra R V :=
  ⟨(bracket, alpha, beta), h⟩

/-- The trilinear bracket `[·, ·, ·]` of a $3$-Bihom-Lie algebra. -/
def bracket (L : Bihom3LieAlgebra R V) : V →ₗ[R] V →ₗ[R] V →ₗ[R] V := L.1.1

/-- The first twisting linear endomorphism `α` of a $3$-Bihom-Lie algebra. -/
def alpha (L : Bihom3LieAlgebra R V) : Module.End R V := L.1.2.1

/-- The second twisting linear endomorphism `β` of a $3$-Bihom-Lie algebra. -/
def beta (L : Bihom3LieAlgebra R V) : Module.End R V := L.1.2.2

/-- Definitional unfolding of `Bihom3LieAlgebra.bracket`. -/
theorem bracket_def (L : Bihom3LieAlgebra R V) : L.bracket = L.1.1 := rfl

/-- Definitional unfolding of `Bihom3LieAlgebra.alpha`. -/
theorem alpha_def (L : Bihom3LieAlgebra R V) : L.alpha = L.1.2.1 := rfl

/-- Definitional unfolding of `Bihom3LieAlgebra.beta`. -/
theorem beta_def (L : Bihom3LieAlgebra R V) : L.beta = L.1.2.2 := rfl

@[simp, grind =]
theorem bracket_mk' (bracket : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (alpha beta : Module.End R V)
    (h : IsBihom3LieBracket bracket alpha beta) :
    (mk' bracket alpha beta h).bracket = bracket := rfl

@[simp, grind =]
theorem alpha_mk' (bracket : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (alpha beta : Module.End R V)
    (h : IsBihom3LieBracket bracket alpha beta) :
    (mk' bracket alpha beta h).alpha = alpha := rfl

@[simp, grind =]
theorem beta_mk' (bracket : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (alpha beta : Module.End R V)
    (h : IsBihom3LieBracket bracket alpha beta) :
    (mk' bracket alpha beta h).beta = beta := rfl

/-- Extensionality for `Bihom3LieAlgebra`: two $3$-Bihom-Lie algebra structures on `V` are equal
when their brackets and twisting maps agree. -/
@[ext]
theorem ext {L₁ L₂ : Bihom3LieAlgebra R V} (hbr : L₁.bracket = L₂.bracket)
    (hα : L₁.alpha = L₂.alpha) (hβ : L₁.beta = L₂.beta) : L₁ = L₂ := by
  rcases L₁ with ⟨⟨b₁, a₁, c₁⟩, h₁⟩
  rcases L₂ with ⟨⟨b₂, a₂, c₂⟩, h₂⟩
  change b₁ = b₂ at hbr
  change a₁ = a₂ at hα
  change c₁ = c₂ at hβ
  subst hbr; subst hα; subst hβ
  rfl

/-- Typeclass witness recovered from a bundled `Bihom3LieAlgebra`. -/
instance instIsBihom3LieBracket (L : Bihom3LieAlgebra R V) :
    IsBihom3LieBracket L.bracket L.alpha L.beta := L.2

/-- The trivial (abelian, identity-twisted) $3$-Bihom-Lie algebra structure on any `R`-module. -/
def abelianId : Bihom3LieAlgebra R V :=
  mk' 0 LinearMap.id LinearMap.id
    { alpha_beta_comm := rfl
      alpha_bracket := fun _ _ _ ↦ by simp
      beta_bracket := fun _ _ _ ↦ by simp
      bihom_skew_left := fun _ _ _ ↦ by simp
      bihom_skew_right := fun _ _ _ ↦ by simp
      bihom_jacobi := fun _ _ _ _ _ ↦ by simp }

instance : Inhabited (Bihom3LieAlgebra R V) := ⟨abelianId⟩

/-- Commutativity `α ∘ β = β ∘ α`. -/
theorem alpha_beta_comm (L : Bihom3LieAlgebra R V) : L.alpha.comp L.beta = L.beta.comp L.alpha :=
  L.2.alpha_beta_comm

/-- Pointwise commutativity `α (β x) = β (α x)`. -/
theorem alpha_beta_apply (L : Bihom3LieAlgebra R V) (x : V) :
    L.alpha (L.beta x) = L.beta (L.alpha x) :=
  LinearMap.congr_fun L.alpha_beta_comm x

/-- Multiplicativity of `α` on the ternary bracket. -/
@[simp, grind =]
theorem map_alpha_bracket (L : Bihom3LieAlgebra R V) (x y z : V) :
    L.alpha (L.bracket x y z) = L.bracket (L.alpha x) (L.alpha y) (L.alpha z) :=
  L.2.alpha_bracket x y z

/-- Multiplicativity of `β` on the ternary bracket. -/
@[simp, grind =]
theorem map_beta_bracket (L : Bihom3LieAlgebra R V) (x y z : V) :
    L.beta (L.bracket x y z) = L.bracket (L.beta x) (L.beta y) (L.beta z) :=
  L.2.beta_bracket x y z

/-- Left Bihom-skewsymmetry `[β(x), β(y), α(z)] = -[β(y), β(x), α(z)]`. -/
theorem bihom_skew_left (L : Bihom3LieAlgebra R V) (x y z : V) :
    L.bracket (L.beta x) (L.beta y) (L.alpha z) =
      -L.bracket (L.beta y) (L.beta x) (L.alpha z) :=
  L.2.bihom_skew_left x y z

/-- Right Bihom-skewsymmetry `[β(x), β(y), α(z)] = -[β(x), β(z), α(y)]`. -/
theorem bihom_skew_right (L : Bihom3LieAlgebra R V) (x y z : V) :
    L.bracket (L.beta x) (L.beta y) (L.alpha z) =
      -L.bracket (L.beta x) (L.beta z) (L.alpha y) :=
  L.2.bihom_skew_right x y z

/-- Cyclic Bihom-skewsymmetry `[β(x), β(y), α(z)] = [β(z), β(x), α(y)]`. -/
theorem bihom_skew_cyclic (L : Bihom3LieAlgebra R V) (x y z : V) :
    L.bracket (L.beta x) (L.beta y) (L.alpha z) =
      L.bracket (L.beta z) (L.beta x) (L.alpha y) := by
  rw [L.bihom_skew_right x y z, L.bihom_skew_left x z y, neg_neg]

/-- The $3$-BiHom-Jacobi identity. -/
theorem bihom_jacobi (L : Bihom3LieAlgebra R V) (u v x y z : V) :
    L.bracket (L.beta (L.beta u)) (L.beta (L.beta v))
        (L.bracket (L.beta x) (L.beta y) (L.alpha z)) =
      L.bracket (L.beta (L.beta y)) (L.beta (L.beta z))
          (L.bracket (L.beta u) (L.beta v) (L.alpha x)) -
        L.bracket (L.beta (L.beta x)) (L.beta (L.beta z))
          (L.bracket (L.beta u) (L.beta v) (L.alpha y)) +
        L.bracket (L.beta (L.beta x)) (L.beta (L.beta y))
          (L.bracket (L.beta u) (L.beta v) (L.alpha z)) :=
  L.2.bihom_jacobi u v x y z

/-- A $3$-Bihom-Lie algebra is *regular* when both `α` and `β` are algebra automorphisms
(equivalently, bijective linear endomorphisms). -/
def IsRegular (L : Bihom3LieAlgebra R V) : Prop :=
  Function.Bijective L.alpha ∧ Function.Bijective L.beta

/-- Definitional unfolding of `Bihom3LieAlgebra.IsRegular`. -/
theorem isRegular_def (L : Bihom3LieAlgebra R V) :
    L.IsRegular = (Function.Bijective L.alpha ∧ Function.Bijective L.beta) := rfl

/-- Characterization of `Bihom3LieAlgebra.IsRegular`. -/
@[simp, grind =]
theorem isRegular_iff (L : Bihom3LieAlgebra R V) :
    L.IsRegular ↔ Function.Bijective L.alpha ∧ Function.Bijective L.beta := Iff.rfl

/-- A $3$-Bihom-Lie algebra is *abelian* if its ternary bracket vanishes identically. -/
def IsAbelian (L : Bihom3LieAlgebra R V) : Prop :=
  ∀ x y z : V, L.bracket x y z = 0

/-- Definitional unfolding of `Bihom3LieAlgebra.IsAbelian`. -/
theorem isAbelian_def (L : Bihom3LieAlgebra R V) :
    L.IsAbelian = ∀ x y z : V, L.bracket x y z = 0 := rfl

/-- Characterization of `Bihom3LieAlgebra.IsAbelian`. -/
@[simp, grind =]
theorem isAbelian_iff (L : Bihom3LieAlgebra R V) :
    L.IsAbelian ↔ ∀ x y z : V, L.bracket x y z = 0 := Iff.rfl

/-! ### 2. Bihom Subalgebras, Bihom Ideals, Morphisms, and Equivalences -/

/-- A submodule `S ≤ V` is a *Bihom subalgebra* of `L` if `α(S) ⊆ S`, `β(S) ⊆ S`, and
`[x, y, z] ∈ S` for all `x, y, z ∈ S`. -/
def IsSubalgebra (L : Bihom3LieAlgebra R V) (S : Submodule R V) : Prop :=
  (∀ x ∈ S, L.alpha x ∈ S) ∧
  (∀ x ∈ S, L.beta x ∈ S) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, L.bracket x y z ∈ S)

/-- Definitional unfolding of `Bihom3LieAlgebra.IsSubalgebra`. -/
theorem isSubalgebra_def (L : Bihom3LieAlgebra R V) (S : Submodule R V) :
    L.IsSubalgebra S =
      ((∀ x ∈ S, L.alpha x ∈ S) ∧
        (∀ x ∈ S, L.beta x ∈ S) ∧
        (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, L.bracket x y z ∈ S)) := rfl

/-- Characterization of `Bihom3LieAlgebra.IsSubalgebra`. -/
@[simp, grind =]
theorem isSubalgebra_iff (L : Bihom3LieAlgebra R V) (S : Submodule R V) :
    L.IsSubalgebra S ↔
      (∀ x ∈ S, L.alpha x ∈ S) ∧
      (∀ x ∈ S, L.beta x ∈ S) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, L.bracket x y z ∈ S) := Iff.rfl

/-- A submodule `I ≤ V` is a *Bihom ideal* of `L` if `α(I) ⊆ I`, `β(I) ⊆ I`, and
`[x, y, z] ∈ I` for all `x ∈ I` and `y, z ∈ V`. -/
def IsIdeal (L : Bihom3LieAlgebra R V) (I : Submodule R V) : Prop :=
  (∀ x ∈ I, L.alpha x ∈ I) ∧
  (∀ x ∈ I, L.beta x ∈ I) ∧
  (∀ x ∈ I, ∀ y : V, ∀ z : V, L.bracket x y z ∈ I)

/-- Definitional unfolding of `Bihom3LieAlgebra.IsIdeal`. -/
theorem isIdeal_def (L : Bihom3LieAlgebra R V) (I : Submodule R V) :
    L.IsIdeal I =
      ((∀ x ∈ I, L.alpha x ∈ I) ∧
        (∀ x ∈ I, L.beta x ∈ I) ∧
        (∀ x ∈ I, ∀ y : V, ∀ z : V, L.bracket x y z ∈ I)) := rfl

/-- Characterization of `Bihom3LieAlgebra.IsIdeal`. -/
@[simp, grind =]
theorem isIdeal_iff (L : Bihom3LieAlgebra R V) (I : Submodule R V) :
    L.IsIdeal I ↔
      (∀ x ∈ I, L.alpha x ∈ I) ∧
      (∀ x ∈ I, L.beta x ∈ I) ∧
      (∀ x ∈ I, ∀ y : V, ∀ z : V, L.bracket x y z ∈ I) := Iff.rfl

/-- Every Bihom ideal is a Bihom subalgebra. -/
theorem IsIdeal.isSubalgebra {L : Bihom3LieAlgebra R V} {I : Submodule R V}
    (hI : L.IsIdeal I) : L.IsSubalgebra I :=
  ⟨hI.1, hI.2.1, fun x hx y _ z _ ↦ hI.2.2 x hx y z⟩

end Bihom3LieAlgebra

end Core

/-- A bundled Bihom subalgebra of a $3$-Bihom-Lie algebra `L`. -/
def BihomSubalgebra {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]
    (L : Bihom3LieAlgebra R V) : Type _ :=
  { S : Submodule R V // L.IsSubalgebra S }

namespace BihomSubalgebra

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]
  {L : Bihom3LieAlgebra R V}

/-- Underlying `R`-submodule of a `BihomSubalgebra`. -/
def toSubmodule (S : BihomSubalgebra L) : Submodule R V := S.1

/-- Definitional unfolding of `BihomSubalgebra.toSubmodule`. -/
theorem toSubmodule_def (S : BihomSubalgebra L) : S.toSubmodule = S.1 := rfl

instance : SetLike (BihomSubalgebra L) V where
  coe S := S.1
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

@[simp, grind =]
theorem mem_toSubmodule (S : BihomSubalgebra L) {x : V} : x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

@[ext]
theorem ext {S₁ S₂ : BihomSubalgebra L} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

theorem toSubmodule_injective : Function.Injective (toSubmodule (L := L)) :=
  fun _ _ h ↦ Subtype.ext h

@[simp]
theorem toSubmodule_inj {S₁ S₂ : BihomSubalgebra L} :
    S₁.toSubmodule = S₂.toSubmodule ↔ S₁ = S₂ :=
  toSubmodule_injective.eq_iff

theorem alpha_mem (S : BihomSubalgebra L) {x : V} (hx : x ∈ S) : L.alpha x ∈ S :=
  S.2.1 x hx

theorem beta_mem (S : BihomSubalgebra L) {x : V} (hx : x ∈ S) : L.beta x ∈ S :=
  S.2.2.1 x hx

theorem bracket_mem (S : BihomSubalgebra L) {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    L.bracket x y z ∈ S :=
  S.2.2.2 x hx y hy z hz

instance : Bot (BihomSubalgebra L) :=
  ⟨⟨⊥, ⟨fun _ hx ↦ by rw [Submodule.mem_bot] at hx ⊢; simp [hx],
    fun _ hx ↦ by rw [Submodule.mem_bot] at hx ⊢; simp [hx],
    fun _ hx _ _ _ _ ↦ by rw [Submodule.mem_bot] at hx ⊢; simp [hx]⟩⟩⟩

instance : Top (BihomSubalgebra L) :=
  ⟨⟨⊤, ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial⟩⟩⟩

instance : Inhabited (BihomSubalgebra L) := ⟨⊤⟩

@[simp]
theorem bot_toSubmodule : (⊥ : BihomSubalgebra L).toSubmodule = ⊥ := rfl

@[simp]
theorem top_toSubmodule : (⊤ : BihomSubalgebra L).toSubmodule = ⊤ := rfl

instance instAddCommGroup (S : BihomSubalgebra L) : AddCommGroup S := S.1.addCommGroup

instance instModule (S : BihomSubalgebra L) : Module R S := S.1.module

/-- A Bihom subalgebra `S` is *abelian* if `[x, y, z] = 0` for all `x, y, z ∈ S`. -/
def IsAbelian (S : BihomSubalgebra L) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, L.bracket x y z = 0

/-- Definitional unfolding of `BihomSubalgebra.IsAbelian`. -/
theorem isAbelian_def (S : BihomSubalgebra L) :
    S.IsAbelian = ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, L.bracket x y z = 0 := rfl

/-- Characterization of `BihomSubalgebra.IsAbelian`. -/
@[simp, grind =]
theorem isAbelian_iff (S : BihomSubalgebra L) :
    S.IsAbelian ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, L.bracket x y z = 0 := Iff.rfl

/-- Restricted ternary bracket on a `BihomSubalgebra`. -/
def restrictBracket (S : BihomSubalgebra L) : S →ₗ[R] S →ₗ[R] S →ₗ[R] S where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦ ⟨L.bracket x.1 y.1 z.1, S.bracket_mem x.2 y.2 z.2⟩
          map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add (L.bracket x.1 y.1) z₁.1 z₂.1)
          map_smul' := fun r z ↦ Subtype.ext (map_smul (L.bracket x.1 y.1) r z.1) }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦
        Subtype.ext (LinearMap.congr_fun (map_add (L.bracket x.1) y₁.1 y₂.1) z.1)
      map_smul' := fun r y ↦ LinearMap.ext fun z ↦
        Subtype.ext (LinearMap.congr_fun (map_smul (L.bracket x.1) r y.1) z.1) }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦
    Subtype.ext (LinearMap.congr_fun (LinearMap.congr_fun (map_add L.bracket x₁.1 x₂.1) y.1) z.1)
  map_smul' r x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦
    Subtype.ext (LinearMap.congr_fun (LinearMap.congr_fun (map_smul L.bracket r x.1) y.1) z.1)

@[simp, grind =]
theorem coe_restrictBracket (S : BihomSubalgebra L) (x y z : S) :
    (S.restrictBracket x y z : V) = L.bracket x.1 y.1 z.1 := rfl

/-- The induced $3$-Bihom-Lie algebra structure on a `BihomSubalgebra`. -/
def toBihom3LieAlgebra (S : BihomSubalgebra L) : Bihom3LieAlgebra R S :=
  Bihom3LieAlgebra.mk' S.restrictBracket (L.alpha.restrict S.2.1) (L.beta.restrict S.2.2.1)
    { alpha_beta_comm := LinearMap.ext fun x ↦ Subtype.ext (L.alpha_beta_apply x.1)
      alpha_bracket := fun x y z ↦ Subtype.ext (L.map_alpha_bracket x.1 y.1 z.1)
      beta_bracket := fun x y z ↦ Subtype.ext (L.map_beta_bracket x.1 y.1 z.1)
      bihom_skew_left := fun x y z ↦ Subtype.ext (L.bihom_skew_left x.1 y.1 z.1)
      bihom_skew_right := fun x y z ↦ Subtype.ext (L.bihom_skew_right x.1 y.1 z.1)
      bihom_jacobi := fun u v x y z ↦ Subtype.ext (L.bihom_jacobi u.1 v.1 x.1 y.1 z.1) }

@[simp, grind =]
theorem toBihom3LieAlgebra_bracket (S : BihomSubalgebra L) :
    S.toBihom3LieAlgebra.bracket = S.restrictBracket := rfl

@[simp, grind =]
theorem toBihom3LieAlgebra_alpha (S : BihomSubalgebra L) :
    S.toBihom3LieAlgebra.alpha = L.alpha.restrict S.2.1 := rfl

@[simp, grind =]
theorem toBihom3LieAlgebra_beta (S : BihomSubalgebra L) :
    S.toBihom3LieAlgebra.beta = L.beta.restrict S.2.2.1 := rfl

end BihomSubalgebra

/-- A bundled Bihom ideal of a $3$-Bihom-Lie algebra `L`. -/
def BihomIdeal {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]
    (L : Bihom3LieAlgebra R V) : Type _ :=
  { I : Submodule R V // L.IsIdeal I }

namespace BihomIdeal

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]
  {L : Bihom3LieAlgebra R V}

/-- Underlying `R`-submodule of a `BihomIdeal`. -/
def toSubmodule (I : BihomIdeal L) : Submodule R V := I.1

/-- View a `BihomIdeal` as a `BihomSubalgebra`. -/
def toBihomSubalgebra (I : BihomIdeal L) : BihomSubalgebra L :=
  ⟨I.1, I.2.isSubalgebra⟩

instance : SetLike (BihomIdeal L) V where
  coe I := I.1
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

@[ext]
theorem ext {I₁ I₂ : BihomIdeal L} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

theorem alpha_mem (I : BihomIdeal L) {x : V} (hx : x ∈ I) : L.alpha x ∈ I :=
  I.2.1 x hx

theorem beta_mem (I : BihomIdeal L) {x : V} (hx : x ∈ I) : L.beta x ∈ I :=
  I.2.2.1 x hx

theorem bracket_mem (I : BihomIdeal L) {x : V} (hx : x ∈ I) (y z : V) :
    L.bracket x y z ∈ I :=
  I.2.2.2 x hx y z

end BihomIdeal

section HomAndNijenhuis

variable {R : Type u} {V : Type v} {W : Type w}
  [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Predicate characterizing when an `R`-linear map `f : V →ₗ[R] W` is a morphism of
$3$-Bihom-Lie algebras from `L₁` to `L₂`. -/
def Bihom3LieAlgebra.IsHom (L₁ : Bihom3LieAlgebra R V) (L₂ : Bihom3LieAlgebra R W)
    (f : V →ₗ[R] W) : Prop :=
  (∀ x : V, f (L₁.alpha x) = L₂.alpha (f x)) ∧
  (∀ x : V, f (L₁.beta x) = L₂.beta (f x)) ∧
  (∀ x y z : V, f (L₁.bracket x y z) = L₂.bracket (f x) (f y) (f z))

/-- Definitional unfolding of `Bihom3LieAlgebra.IsHom`. -/
theorem Bihom3LieAlgebra.isHom_def (L₁ : Bihom3LieAlgebra R V) (L₂ : Bihom3LieAlgebra R W)
    (f : V →ₗ[R] W) :
    L₁.IsHom L₂ f =
      ((∀ x : V, f (L₁.alpha x) = L₂.alpha (f x)) ∧
        (∀ x : V, f (L₁.beta x) = L₂.beta (f x)) ∧
        (∀ x y z : V, f (L₁.bracket x y z) = L₂.bracket (f x) (f y) (f z))) := rfl

/-- Characterization of `Bihom3LieAlgebra.IsHom`. -/
@[simp, grind =]
theorem Bihom3LieAlgebra.isHom_iff (L₁ : Bihom3LieAlgebra R V) (L₂ : Bihom3LieAlgebra R W)
    (f : V →ₗ[R] W) :
    L₁.IsHom L₂ f ↔
      (∀ x : V, f (L₁.alpha x) = L₂.alpha (f x)) ∧
      (∀ x : V, f (L₁.beta x) = L₂.beta (f x)) ∧
      (∀ x y z : V, f (L₁.bracket x y z) = L₂.bracket (f x) (f y) (f z)) := Iff.rfl

/-- A homomorphism of $3$-Bihom-Lie algebras `L₁ → L₂`. -/
def Bihom3LieHom (L₁ : Bihom3LieAlgebra R V) (L₂ : Bihom3LieAlgebra R W) : Type _ :=
  { f : V →ₗ[R] W // L₁.IsHom L₂ f }

namespace Bihom3LieHom

variable {L₁ : Bihom3LieAlgebra R V} {L₂ : Bihom3LieAlgebra R W}

/-- Underlying `R`-linear map of a $3$-Bihom-Lie algebra homomorphism. -/
def toLinearMap (f : Bihom3LieHom L₁ L₂) : V →ₗ[R] W := f.1

instance : FunLike (Bihom3LieHom L₁ L₂) V W where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

@[simp, grind =]
theorem coe_toLinearMap (f : Bihom3LieHom L₁ L₂) (x : V) : f.toLinearMap x = f x := rfl

@[ext]
theorem ext {f g : Bihom3LieHom L₁ L₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem map_alpha (f : Bihom3LieHom L₁ L₂) (x : V) : f (L₁.alpha x) = L₂.alpha (f x) :=
  f.2.1 x

@[simp, grind =]
theorem map_beta (f : Bihom3LieHom L₁ L₂) (x : V) : f (L₁.beta x) = L₂.beta (f x) :=
  f.2.2.1 x

@[simp, grind =]
theorem map_bracket (f : Bihom3LieHom L₁ L₂) (x y z : V) :
    f (L₁.bracket x y z) = L₂.bracket (f x) (f y) (f z) :=
  f.2.2.2 x y z

end Bihom3LieHom

/-- An isomorphism (equivalence) of $3$-Bihom-Lie algebras `L₁ ≃ L₂`. -/
def Bihom3LieEquiv (L₁ : Bihom3LieAlgebra R V) (L₂ : Bihom3LieAlgebra R W) : Type _ :=
  { e : V ≃ₗ[R] W // L₁.IsHom L₂ e.toLinearMap }

namespace Bihom3LieEquiv

variable {L₁ : Bihom3LieAlgebra R V} {L₂ : Bihom3LieAlgebra R W}

/-- Underlying `R`-linear equivalence of a $3$-Bihom-Lie algebra isomorphism. -/
def toLinearEquiv (e : Bihom3LieEquiv L₁ L₂) : V ≃ₗ[R] W := e.1

instance : EquivLike (Bihom3LieEquiv L₁ L₂) V W where
  coe e := e.1
  inv e := e.1.symm
  left_inv e := e.1.left_inv
  right_inv e := e.1.right_inv
  coe_injective' _ _ h _ := Subtype.ext (LinearEquiv.ext (congrFun h))

@[simp, grind =]
theorem coe_toLinearEquiv (e : Bihom3LieEquiv L₁ L₂) (x : V) : e.toLinearEquiv x = e x := rfl

@[ext]
theorem ext {e₁ e₂ : Bihom3LieEquiv L₁ L₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem map_alpha (e : Bihom3LieEquiv L₁ L₂) (x : V) : e (L₁.alpha x) = L₂.alpha (e x) :=
  e.2.1 x

@[simp, grind =]
theorem map_beta (e : Bihom3LieEquiv L₁ L₂) (x : V) : e (L₁.beta x) = L₂.beta (e x) :=
  e.2.2.1 x

@[simp, grind =]
theorem map_bracket (e : Bihom3LieEquiv L₁ L₂) (x y z : V) :
    e (L₁.bracket x y z) = L₂.bracket (e x) (e y) (e z) :=
  e.2.2.2 x y z

/-- Inverse of a $3$-Bihom-Lie algebra isomorphism. -/
def symm (e : Bihom3LieEquiv L₁ L₂) : Bihom3LieEquiv L₂ L₁ :=
  ⟨e.1.symm,
    ⟨fun y ↦ e.1.injective (by
      calc
        e.1 (e.1.symm (L₂.alpha y)) = L₂.alpha y := e.1.apply_symm_apply _
        _ = L₂.alpha (e.1 (e.1.symm y)) := by rw [e.1.apply_symm_apply]
        _ = e.1 (L₁.alpha (e.1.symm y)) := (e.map_alpha (e.1.symm y)).symm),
     fun y ↦ e.1.injective (by
      calc
        e.1 (e.1.symm (L₂.beta y)) = L₂.beta y := e.1.apply_symm_apply _
        _ = L₂.beta (e.1 (e.1.symm y)) := by rw [e.1.apply_symm_apply]
        _ = e.1 (L₁.beta (e.1.symm y)) := (e.map_beta (e.1.symm y)).symm),
     fun x y z ↦ e.1.injective (by
      calc
        e.1 (e.1.symm (L₂.bracket x y z)) = L₂.bracket x y z := e.1.apply_symm_apply _
        _ = L₂.bracket (e.1 (e.1.symm x)) (e.1 (e.1.symm y)) (e.1 (e.1.symm z)) := by
          rw [e.1.apply_symm_apply, e.1.apply_symm_apply, e.1.apply_symm_apply]
        _ = e.1 (L₁.bracket (e.1.symm x) (e.1.symm y) (e.1.symm z)) :=
          (e.map_bracket (e.1.symm x) (e.1.symm y) (e.1.symm z)).symm)⟩⟩

@[simp, grind =]
theorem symm_apply_apply (e : Bihom3LieEquiv L₁ L₂) (x : V) : e.symm (e x) = x :=
  e.1.symm_apply_apply x

@[simp, grind =]
theorem apply_symm_apply (e : Bihom3LieEquiv L₁ L₂) (y : W) : e (e.symm y) = y :=
  e.1.apply_symm_apply y

end Bihom3LieEquiv

/-! ### 3. Nijenhuis Operators on $3$-Bihom-Lie Algebras -/

/-- A linear map `N : Module.End R V` is a *Nijenhuis operator* on a $3$-Bihom-Lie algebra `L` if
it commutes with `α` and `β` and satisfies the ternary Nijenhuis identity. -/
def Bihom3LieAlgebra.IsNijenhuisOp (L : Bihom3LieAlgebra R V) (N : Module.End R V) : Prop :=
  L.alpha.comp N = N.comp L.alpha ∧
  L.beta.comp N = N.comp L.beta ∧
  ∀ x y z : V,
    L.bracket (N x) (N y) (N z) =
      N (L.bracket (N x) (N y) z) + N (L.bracket (N x) y (N z)) +
      N (L.bracket x (N y) (N z)) - N (N (L.bracket (N x) y z)) -
      N (N (L.bracket x (N y) z)) - N (N (L.bracket x y (N z))) +
      N (N (N (L.bracket x y z)))

/-- Definitional unfolding of `Bihom3LieAlgebra.IsNijenhuisOp`. -/
theorem Bihom3LieAlgebra.isNijenhuisOp_def (L : Bihom3LieAlgebra R V) (N : Module.End R V) :
    L.IsNijenhuisOp N =
      (L.alpha.comp N = N.comp L.alpha ∧
        L.beta.comp N = N.comp L.beta ∧
        ∀ x y z : V,
          L.bracket (N x) (N y) (N z) =
            N (L.bracket (N x) (N y) z) + N (L.bracket (N x) y (N z)) +
            N (L.bracket x (N y) (N z)) - N (N (L.bracket (N x) y z)) -
            N (N (L.bracket x (N y) z)) - N (N (L.bracket x y (N z))) +
            N (N (N (L.bracket x y z)))) := rfl

/-- Characterization of `Bihom3LieAlgebra.IsNijenhuisOp` using operator powers `N ^ 2` and
`N ^ 3`. -/
theorem Bihom3LieAlgebra.isNijenhuisOp_iff_pow (L : Bihom3LieAlgebra R V) (N : Module.End R V) :
    L.IsNijenhuisOp N ↔
      L.alpha.comp N = N.comp L.alpha ∧
      L.beta.comp N = N.comp L.beta ∧
      ∀ x y z : V,
        L.bracket (N x) (N y) (N z) =
          N (L.bracket (N x) (N y) z) + N (L.bracket (N x) y (N z)) +
          N (L.bracket x (N y) (N z)) - (N ^ 2) (L.bracket (N x) y z) -
          (N ^ 2) (L.bracket x (N y) z) - (N ^ 2) (L.bracket x y (N z)) +
          (N ^ 3) (L.bracket x y z) := by
  have h2 : ∀ w : V, (N ^ 2) w = N (N w) := fun w ↦ by
    simp [pow_two, mul_apply_eq_comp]
  have h3 : ∀ w : V, (N ^ 3) w = N (N (N w)) := fun w ↦ by
    simp [pow_three, mul_apply_eq_comp]
  simp only [Bihom3LieAlgebra.IsNijenhuisOp, h2, h3]

end HomAndNijenhuis

end Papers.arxiv_2101_01113
