module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Hou, Yunhe Sheng, "Twisted
   Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras", arXiv:2107.13950,
   https://arxiv.org/abs/2107.13950, DOI: https://doi.org/10.1142/S0219887821502236. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13950.NS3LieAlgebra
public import Mathlib.Algebra.Field.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Reynolds Operators on 3-Lie Algebras (§4.2 Theory)

This module formalizes the theoretical results of Section 4.2 (`main.tex` L1214–1324) of
Shuai Hou and Yunhe Sheng, *Twisted Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras*
(`arXiv:2107.13950`), under standard Lean axioms:

1. **Reynolds operators, Reynolds 3-Lie algebras, and morphisms** (`IsReynoldsOp`,
   `ReynoldsThreeLieAlgebra`, `ReynoldsHom`, `ReynoldsEquiv`, Definitions L1218–1228).
2. **Reynolds operators as `(-[·, ·, ·])`-twisted Rota-Baxter operators**
   (`isCocycle2_neg_bracketAlt`, `isReynoldsOp_iff_isTwistedRotaBaxterOp_neg_bracketAlt`,
   Proposition ``, L1272–1278).
3. **Deformed 3-Lie algebra `(g, [·, ·, ·]_R)`** (`reynoldsBracket`, `ReynoldsDeformed`,
   `isReynoldsOp_reynoldsDeformed`, `reynoldsDeformedAlgebraBundle`,
   `ReynoldsDeformed.toReynoldsHom`, Theorem ``, L1230–1268).
4. **Induced NS-3-Lie algebra on a Reynolds 3-Lie algebra** (`ReynoldsNSThreeLie`,
   `subAdjacentEquivReynoldsDeformed`, Corollary ``, L1282–1288).
5. **Correspondence between invertible Reynolds operators and derivations**
   (`derivationOfEquivReynolds`, `isDerivation_inv_sub_half`, `derivationOfBijectiveReynolds`,
   `isReynoldsOp_inv_derivation_add_invOf_two`, `isReynoldsOp_inv_derivation_add_half`,
   Propositions L1290–1323), together with a concrete non-scalar invertible witness on
   `ThreeLie.CanonicalThreeDim ℚ`.

## Main declarations

- `Papers.arxiv_2107_13950.IsReynoldsOp`,
  `Papers.arxiv_2107_13950.ReynoldsThreeLieAlgebra`,
  `Papers.arxiv_2107_13950.ReynoldsHom`,
  `Papers.arxiv_2107_13950.ReynoldsEquiv`
- `Papers.arxiv_2107_13950.isCocycle2_neg_bracketAlt`,
  `Papers.arxiv_2107_13950.isReynoldsOp_iff_isTwistedRotaBaxterOp_neg_bracketAlt`
- `Papers.arxiv_2107_13950.reynoldsBracket`,
  `Papers.arxiv_2107_13950.ReynoldsDeformed`,
  `Papers.arxiv_2107_13950.isReynoldsOp_reynoldsDeformed`,
  `Papers.arxiv_2107_13950.ReynoldsDeformed.toReynoldsHom`
- `Papers.arxiv_2107_13950.ReynoldsNSThreeLie`,
  `Papers.arxiv_2107_13950.subAdjacentEquivReynoldsDeformed`
- `Papers.arxiv_2107_13950.derivationOfEquivReynolds`,
  `Papers.arxiv_2107_13950.derivationOfBijectiveReynolds`,
  `Papers.arxiv_2107_13950.isReynoldsOp_inv_derivation_add_invOf_two`,
  `Papers.arxiv_2107_13950.isReynoldsOp_inv_derivation_add_half`
- `Papers.arxiv_2107_13950.canonicalWitnessOp`,
  `Papers.arxiv_2107_13950.isReynoldsOp_canonicalWitnessOp`

## Source correspondence

- `main.tex` (§4.2 L1214–1324):
  - Definition L1218 (``) — `IsReynoldsOp`, `ReynoldsThreeLieAlgebra`
  - Definition L1226 — `ReynoldsHom`, `ReynoldsEquiv`
  - Theorem L1230 (``, items (a)–(d)) — `reynoldsBracket`,
    `IsReynoldsOp.bracket_eq_map_reynoldsBracket`, `reynoldsBracket_fundamental_identity`,
    `ReynoldsDeformed`, `isReynoldsOp_reynoldsDeformed`, `reynoldsDeformedAlgebraBundle`,
    `ReynoldsDeformed.toReynoldsHom`
  - Proposition L1272 (``) — `isCocycle2_neg_bracketAlt`,
    `isReynoldsOp_iff_isTwistedRotaBaxterOp_neg_bracketAlt`
  - Corollary L1282 (``) — `ReynoldsNSThreeLie`,
    `subAdjacentEquivReynoldsDeformed`
  - Proposition L1290 — `derivationOfEquivReynolds`, `isDerivation_inv_sub_half`,
    `derivationOfBijectiveReynolds`
  - Proposition L1306 — `isReynoldsOp_inv_derivation_add_invOf_two`,
    `isReynoldsOp_inv_derivation_add_half`
-/

public section

universe u v w w₁

namespace Papers.arxiv_2107_13950

open scoped ThreeLie

private lemma bracketAlt_cons3 {R : Type u} {L : Type v}
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] (x y z : L) :
    ThreeLie.Algebra.bracketAlt R L ![x, y, z] = ⦃x, y, z⦄ := by
  rw [ThreeLie.Algebra.bracketAlt_apply]; rfl

/-! ### Definitions L1218–1228: Reynolds Operators, Algebras, and Morphisms -/

/-- A linear map `P : L →ₗ[R] L` on a 3-Lie `R`-algebra `L` is a Reynolds operator if
`⦃P x, P y, P z⦄ = P (⦃P x, P y, z⦄ + ⦃x, P y, P z⦄ + ⦃P x, y, P z⦄ - ⦃P x, P y, P z⦄)`
for all `x, y, z : L` (`main.tex`, Definition L1218–1224, ``). -/
def IsReynoldsOp (R : Type u) (L : Type v) [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
    (P : L →ₗ[R] L) : Prop :=
  ∀ x y z : L,
    ⦃P x, P y, P z⦄ = P (⦃P x, P y, z⦄ + ⦃x, P y, P z⦄ + ⦃P x, y, P z⦄ - ⦃P x, P y, P z⦄)

section ReynoldsOpAPI

variable {R : Type u} {L : Type v} [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]

/-- Definitional unfolding of `IsReynoldsOp`. -/
theorem isReynoldsOp_def (P : L →ₗ[R] L) :
    IsReynoldsOp R L P =
      ∀ x y z : L,
        ⦃P x, P y, P z⦄ =
          P (⦃P x, P y, z⦄ + ⦃x, P y, P z⦄ + ⦃P x, y, P z⦄ - ⦃P x, P y, P z⦄) := by
  rfl

/-- Pointwise characterization of `IsReynoldsOp`. -/
@[simp, grind =] theorem isReynoldsOp_iff (P : L →ₗ[R] L) :
    IsReynoldsOp R L P ↔
      ∀ x y z : L,
        ⦃P x, P y, P z⦄ =
          P (⦃P x, P y, z⦄ + ⦃x, P y, P z⦄ + ⦃P x, y, P z⦄ - ⦃P x, P y, P z⦄) := by
  rfl

/-- Applying the Reynolds operator identity to `(x, y, z)`. -/
theorem IsReynoldsOp.map_bracket {P : L →ₗ[R] L} (hP : IsReynoldsOp R L P) (x y z : L) :
    ⦃P x, P y, P z⦄ = P (⦃P x, P y, z⦄ + ⦃x, P y, P z⦄ + ⦃P x, y, P z⦄ - ⦃P x, P y, P z⦄) :=
  hP x y z

variable (R L) in
/-- The zero linear map `0 : L →ₗ[R] L` is a Reynolds operator on any 3-Lie algebra. -/
theorem isReynoldsOp_zero : IsReynoldsOp R L 0 := by
  intro x y z
  simp

end ReynoldsOpAPI

/-- A Reynolds 3-Lie `R`-algebra `(L, [·, ·, ·], P)` (`main.tex` L1222–1224). -/
structure ReynoldsThreeLieAlgebra (R : Type u) (L : Type v) [CommRing R]
    [ThreeLie.Ring L] [ThreeLie.Algebra R L] where
  /-- Underlying Reynolds linear operator `P : L →ₗ[R] L`. -/
  op : L →ₗ[R] L
  /-- Proof that `op` satisfies the Reynolds operator identity. -/
  isReynolds : IsReynoldsOp R L op

instance ReynoldsThreeLieAlgebra.instInhabited (R : Type u) (L : Type v) [CommRing R]
    [ThreeLie.Ring L] [ThreeLie.Algebra R L] :
    Inhabited (ReynoldsThreeLieAlgebra R L) :=
  ⟨⟨0, isReynoldsOp_zero R L⟩⟩

/-- Homomorphism of Reynolds 3-Lie algebras `(L₁, P₁) → (L₂, P₂)`: a 3-Lie algebra
homomorphism `φ : L₁ → L₂` satisfying `φ ∘ P₁ = P₂ ∘ φ` (`main.tex`, Definition L1226–1228). -/
structure ReynoldsHom (R : Type u) {L₁ : Type v} {L₂ : Type w} [CommRing R]
    [ThreeLie.Ring L₁] [ThreeLie.Algebra R L₁] [ThreeLie.Ring L₂] [ThreeLie.Algebra R L₂]
    (P₁ : L₁ →ₗ[R] L₁) (P₂ : L₂ →ₗ[R] L₂) extends ThreeLie.Hom R L₁ L₂ where
  /-- Operator intertwining condition `φ ∘ P₁ = P₂ ∘ φ`. -/
  comm_op' : toLinearMap.comp P₁ = P₂.comp toLinearMap

namespace ReynoldsHom

section Basic

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [ThreeLie.Ring L₁] [ThreeLie.Algebra R L₁]
variable [ThreeLie.Ring L₂] [ThreeLie.Algebra R L₂]
variable [ThreeLie.Ring L₃] [ThreeLie.Algebra R L₃]
variable {P₁ : L₁ →ₗ[R] L₁} {P₂ : L₂ →ₗ[R] L₂} {P₃ : L₃ →ₗ[R] L₃}

attribute [coe] ReynoldsHom.toHom

/-- Coercion from a Reynolds 3-Lie homomorphism to a 3-Lie homomorphism. -/
instance instCoeToThreeLieHom : CoeOut (ReynoldsHom R P₁ P₂) (ThreeLie.Hom R L₁ L₂) :=
  ⟨ReynoldsHom.toHom⟩

/-- `FunLike` instance on `ReynoldsHom`. -/
instance instFunLike : FunLike (ReynoldsHom R P₁ P₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr
    exact ThreeLie.Hom.ext (congrFun h)

/-- `LinearMapClass` instance on `ReynoldsHom`. -/
instance instLinearMapClass : LinearMapClass (ReynoldsHom R P₁ P₂) R L₁ L₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

/-- Underlying function `f.toFun` agrees with coercion `⇑f`. -/
theorem toFun_eq_coe (f : ReynoldsHom R P₁ P₂) : f.toFun = ⇑f := by rfl

/-- Coercing `f.toHom` agrees with `⇑f`. -/
@[simp, norm_cast] theorem coe_toHom (f : ReynoldsHom R P₁ P₂) :
    ⇑(f : ThreeLie.Hom R L₁ L₂) = f := by
  rfl

/-- Evaluation of `f.toHom`. -/
theorem toHom_apply (f : ReynoldsHom R P₁ P₂) (x : L₁) : f.toHom x = f x := by rfl

/-- Evaluation of a constructed `ReynoldsHom`. -/
@[simp] theorem mk_apply (φ : ThreeLie.Hom R L₁ L₂) (h) (x : L₁) :
    (⟨φ, h⟩ : ReynoldsHom R P₁ P₂) x = φ x := by rfl

/-- A Reynolds 3-Lie homomorphism preserves the ternary bracket. -/
@[simp, grind =] theorem map_bracket (f : ReynoldsHom R P₁ P₂) (x y z : L₁) :
    f ⦃x, y, z⦄ = ⦃f x, f y, f z⦄ :=
  f.map_bracket' x y z

/-- Pointwise operator intertwining `f (P₁ x) = P₂ (f x)`. -/
@[simp, grind =] theorem comm_op (f : ReynoldsHom R P₁ P₂) (x : L₁) : f (P₁ x) = P₂ (f x) :=
  LinearMap.congr_fun f.comm_op' x

/-- Two Reynolds 3-Lie homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : ReynoldsHom R P₁ P₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Identity homomorphism of a Reynolds 3-Lie algebra. -/
def id : ReynoldsHom R P₁ P₁ where
  toHom := ThreeLie.Hom.id
  comm_op' := by
    ext x
    change (ThreeLie.Hom.id : ThreeLie.Hom R L₁ L₁) (P₁ x) =
      P₁ ((ThreeLie.Hom.id : ThreeLie.Hom R L₁ L₁) x)
    simp [ThreeLie.Hom.id_apply]

/-- `ReynoldsHom.id` coerces to `_root_.id`. -/
@[simp, norm_cast] theorem coe_id : ⇑(id : ReynoldsHom R P₁ P₁) = _root_.id := by
  funext x
  change (ThreeLie.Hom.id : ThreeLie.Hom R L₁ L₁) x = x
  exact ThreeLie.Hom.id_apply x

/-- Applying `ReynoldsHom.id` returns its argument. -/
theorem id_apply (x : L₁) : (id : ReynoldsHom R P₁ P₁) x = x := by
  rw [coe_id]; rfl

instance instInhabited : Inhabited (ReynoldsHom R P₁ P₂) :=
  ⟨{ toHom := 0
     comm_op' := by
       ext x
       change (0 : ThreeLie.Hom R L₁ L₂) (P₁ x) = P₂ ((0 : ThreeLie.Hom R L₁ L₂) x)
       simp }⟩

/-- Composition of Reynolds 3-Lie algebra homomorphisms. -/
def comp (g : ReynoldsHom R P₂ P₃) (f : ReynoldsHom R P₁ P₂) : ReynoldsHom R P₁ P₃ where
  toHom := g.toHom.comp f.toHom
  comm_op' := by
    ext x
    change (g.toHom.comp f.toHom) (P₁ x) = P₃ ((g.toHom.comp f.toHom) x)
    rw [ThreeLie.Hom.comp_apply, ThreeLie.Hom.comp_apply, toHom_apply, toHom_apply,
      toHom_apply, toHom_apply, f.comm_op, g.comm_op]

/-- Applying `g.comp f` evaluates `g (f x)`. -/
theorem comp_apply (g : ReynoldsHom R P₂ P₃) (f : ReynoldsHom R P₁ P₂) (x : L₁) :
    g.comp f x = g (f x) := by
  change (g.toHom.comp f.toHom) x = g.toHom (f.toHom x)
  exact ThreeLie.Hom.comp_apply g.toHom f.toHom x

/-- Composition coerces to function composition. -/
@[simp, norm_cast] theorem coe_comp (g : ReynoldsHom R P₂ P₃) (f : ReynoldsHom R P₁ P₂) :
    ⇑(g.comp f) = g ∘ f := by
  funext x
  exact comp_apply g f x

/-- Right identity for composition. -/
@[simp] theorem comp_id (f : ReynoldsHom R P₁ P₂) : f.comp id = f := by
  ext x
  simp [comp_apply, id_apply]

/-- Left identity for composition. -/
@[simp] theorem id_comp (f : ReynoldsHom R P₁ P₂) : id.comp f = f := by
  ext x
  simp [comp_apply, id_apply]

end Basic

end ReynoldsHom

/-- Isomorphism of Reynolds 3-Lie algebras `(L₁, P₁) ≃ (L₂, P₂)`: a 3-Lie algebra equivalence
`e : L₁ ≃ L₂` satisfying `e ∘ P₁ = P₂ ∘ e` (`main.tex`, Definition L1226–1228). -/
structure ReynoldsEquiv (R : Type u) {L₁ : Type v} {L₂ : Type w} [CommRing R]
    [ThreeLie.Ring L₁] [ThreeLie.Algebra R L₁] [ThreeLie.Ring L₂] [ThreeLie.Algebra R L₂]
    (P₁ : L₁ →ₗ[R] L₁) (P₂ : L₂ →ₗ[R] L₂) extends
    toThreeLieEquiv : ThreeLie.Equiv R L₁ L₂ where
  /-- Operator intertwining condition `e ∘ P₁ = P₂ ∘ e`. -/
  comm_op' : toLinearEquiv.toLinearMap.comp P₁ = P₂.comp toLinearEquiv.toLinearMap

namespace ReynoldsEquiv

section Basic

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [ThreeLie.Ring L₁] [ThreeLie.Algebra R L₁]
variable [ThreeLie.Ring L₂] [ThreeLie.Algebra R L₂]
variable [ThreeLie.Ring L₃] [ThreeLie.Algebra R L₃]
variable {P₁ : L₁ →ₗ[R] L₁} {P₂ : L₂ →ₗ[R] L₂} {P₃ : L₃ →ₗ[R] L₃}

/-- Underlying `ReynoldsHom` of a `ReynoldsEquiv`. -/
def toHom (e : ReynoldsEquiv R P₁ P₂) : ReynoldsHom R P₁ P₂ where
  toHom := e.toThreeLieEquiv.toHom
  comm_op' := by
    ext x
    change e.toThreeLieEquiv.toHom (P₁ x) = P₂ (e.toThreeLieEquiv.toHom x)
    rw [ThreeLie.Equiv.toHom_apply, ThreeLie.Equiv.toHom_apply]
    exact LinearMap.congr_fun e.comm_op' x

attribute [coe] ReynoldsEquiv.toThreeLieEquiv

/-- Coercion from a Reynolds equivalence to a 3-Lie equivalence. -/
instance instCoeToThreeLieEquiv : CoeOut (ReynoldsEquiv R P₁ P₂) (ThreeLie.Equiv R L₁ L₂) :=
  ⟨ReynoldsEquiv.toThreeLieEquiv⟩

/-- `EquivLike` instance on `ReynoldsEquiv`. -/
instance instEquivLike : EquivLike (ReynoldsEquiv R P₁ P₂) L₁ L₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr
    exact ThreeLie.Equiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `ReynoldsEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (ReynoldsEquiv R P₁ P₂) R L₁ L₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

/-- Coercing `e.toThreeLieEquiv` agrees with `⇑e`. -/
@[simp, norm_cast] theorem coe_toThreeLieEquiv (e : ReynoldsEquiv R P₁ P₂) :
    ⇑(e : ThreeLie.Equiv R L₁ L₂) = e := by
  rfl

/-- Evaluation of `e.toHom`. -/
theorem toHom_apply (e : ReynoldsEquiv R P₁ P₂) (x : L₁) : e.toHom x = e x := by
  change e.toThreeLieEquiv.toHom x = e.toThreeLieEquiv x
  exact ThreeLie.Equiv.toHom_apply e.toThreeLieEquiv x

/-- Coercing `e.toHom` agrees with `⇑e`. -/
@[simp] theorem coe_toHom (e : ReynoldsEquiv R P₁ P₂) : ⇑e.toHom = e := by
  funext x
  exact toHom_apply e x

/-- Evaluation of a constructed `ReynoldsEquiv`. -/
@[simp] theorem mk_apply (e : ThreeLie.Equiv R L₁ L₂) (h) (x : L₁) :
    (⟨e, h⟩ : ReynoldsEquiv R P₁ P₂) x = e x := by rfl

/-- A Reynolds 3-Lie isomorphism preserves the ternary bracket. -/
@[simp, grind =] theorem map_bracket (e : ReynoldsEquiv R P₁ P₂) (x y z : L₁) :
    e ⦃x, y, z⦄ = ⦃e x, e y, e z⦄ :=
  e.map_bracket' x y z

/-- Pointwise operator intertwining `e (P₁ x) = P₂ (e x)`. -/
@[simp, grind =] theorem comm_op (e : ReynoldsEquiv R P₁ P₂) (x : L₁) : e (P₁ x) = P₂ (e x) :=
  LinearMap.congr_fun e.comm_op' x

/-- Two Reynolds 3-Lie isomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : ReynoldsEquiv R P₁ P₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Identity isomorphism of a Reynolds 3-Lie algebra. -/
def refl : ReynoldsEquiv R P₁ P₁ where
  toThreeLieEquiv := ThreeLie.Equiv.refl
  comm_op' := by
    ext x
    change (ThreeLie.Equiv.refl : ThreeLie.Equiv R L₁ L₁) (P₁ x) =
      P₁ ((ThreeLie.Equiv.refl : ThreeLie.Equiv R L₁ L₁) x)
    simp

/-- Applying `ReynoldsEquiv.refl` returns its argument. -/
@[simp, grind =] theorem refl_apply (x : L₁) : (refl : ReynoldsEquiv R P₁ P₁) x = x := by
  change (ThreeLie.Equiv.refl : ThreeLie.Equiv R L₁ L₁) x = x
  simp

instance instInhabited : Inhabited (ReynoldsEquiv R P₁ P₁) := ⟨refl⟩

/-- Inverse of a Reynolds 3-Lie isomorphism. -/
@[symm] def symm (e : ReynoldsEquiv R P₁ P₂) : ReynoldsEquiv R P₂ P₁ where
  toThreeLieEquiv := e.toThreeLieEquiv.symm
  comm_op' := by
    ext y
    apply e.toThreeLieEquiv.injective
    have h1 : e.toThreeLieEquiv (e.toThreeLieEquiv.symm (P₂ y)) = P₂ y :=
      e.toThreeLieEquiv.apply_symm_apply (P₂ y)
    have h2 : e.toThreeLieEquiv (P₁ (e.toThreeLieEquiv.symm y)) =
        P₂ (e.toThreeLieEquiv (e.toThreeLieEquiv.symm y)) :=
      e.comm_op (e.toThreeLieEquiv.symm y)
    have h3 : e.toThreeLieEquiv (e.toThreeLieEquiv.symm y) = y :=
      e.toThreeLieEquiv.apply_symm_apply y
    change e.toThreeLieEquiv (e.toThreeLieEquiv.symm (P₂ y)) =
      e.toThreeLieEquiv (P₁ (e.toThreeLieEquiv.symm y))
    rw [h1, h2, h3]

/-- Left-inverse cancellation for `ReynoldsEquiv`. -/
@[simp, grind =] theorem symm_apply_apply (e : ReynoldsEquiv R P₁ P₂) (x : L₁) :
    e.symm (e x) = x :=
  e.toThreeLieEquiv.symm_apply_apply x

/-- Right-inverse cancellation for `ReynoldsEquiv`. -/
@[simp, grind =] theorem apply_symm_apply (e : ReynoldsEquiv R P₁ P₂) (y : L₂) :
    e (e.symm y) = y :=
  e.toThreeLieEquiv.apply_symm_apply y

/-- Double inverse returns the original `ReynoldsEquiv`. -/
@[simp] theorem symm_symm (e : ReynoldsEquiv R P₁ P₂) : e.symm.symm = e := by
  ext x
  change e.toThreeLieEquiv.symm.symm x = e x
  simp

/-- Composition of Reynolds 3-Lie isomorphisms. -/
@[trans] def trans (e₁ : ReynoldsEquiv R P₁ P₂) (e₂ : ReynoldsEquiv R P₂ P₃) :
    ReynoldsEquiv R P₁ P₃ where
  toThreeLieEquiv := e₁.toThreeLieEquiv.trans e₂.toThreeLieEquiv
  comm_op' := by
    ext x
    change (e₁.toThreeLieEquiv.trans e₂.toThreeLieEquiv) (P₁ x) =
      P₃ ((e₁.toThreeLieEquiv.trans e₂.toThreeLieEquiv) x)
    simp only [ThreeLie.Equiv.trans_apply]
    exact (congrArg e₂ (e₁.comm_op x)).trans (e₂.comm_op (e₁ x))

/-- Evaluation of `e₁.trans e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : ReynoldsEquiv R P₁ P₂) (e₂ : ReynoldsEquiv R P₂ P₃)
    (x : L₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by
  change (e₁.toThreeLieEquiv.trans e₂.toThreeLieEquiv) x =
    e₂.toThreeLieEquiv (e₁.toThreeLieEquiv x)
  exact ThreeLie.Equiv.trans_apply e₁.toThreeLieEquiv e₂.toThreeLieEquiv x

/-- Promote a bijective Reynolds 3-Lie homomorphism to a `ReynoldsEquiv`. -/
noncomputable def ofBijective (f : ReynoldsHom R P₁ P₂) (hf : Function.Bijective f) :
    ReynoldsEquiv R P₁ P₂ where
  toThreeLieEquiv := ThreeLie.Equiv.ofBijective f.toHom hf
  comm_op' := by
    ext x
    change (ThreeLie.Equiv.ofBijective f.toHom hf) (P₁ x) =
      P₂ ((ThreeLie.Equiv.ofBijective f.toHom hf) x)
    simp only [ThreeLie.Equiv.ofBijective_apply, ReynoldsHom.toHom_apply, f.comm_op]

/-- Evaluation of `ReynoldsEquiv.ofBijective`. -/
@[simp] theorem ofBijective_apply (f : ReynoldsHom R P₁ P₂) (hf : Function.Bijective f) (x : L₁) :
    ofBijective f hf x = f x := by
  change ThreeLie.Equiv.ofBijective f.toHom hf x = f.toHom x
  exact ThreeLie.Equiv.ofBijective_apply f.toHom hf x

end Basic

end ReynoldsEquiv

/-! ### Proposition `` (L1272–1278): Twisted Rota-Baxter Bridge -/

section TwistedReynolds

variable {R : Type u} {L : Type v} [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]

variable (R L) in
/-- The negated ternary bracket `-ThreeLie.Algebra.bracketAlt R L` is an alternating 2-cocycle
with coefficients in the adjoint representation `ThreeLie.Rep.adjoint R L` (`main.tex` L1277). -/
theorem isCocycle2_neg_bracketAlt :
    ThreeLie.IsCocycle2 R L L (ThreeLie.Rep.adjoint R L) (-ThreeLie.Algebra.bracketAlt R L) :=
  (ThreeLie.isCocycle2_bracketAlt R L).neg

/-- Proposition `` (`main.tex` L1272–1278): `P : L →ₗ[R] L` is a Reynolds
operator on `L` if and only if `P` is a `(-[·, ·, ·])`-twisted Rota-Baxter operator on `L` with
respect to the adjoint representation `(L; ad)`. -/
theorem isReynoldsOp_iff_isTwistedRotaBaxterOp_neg_bracketAlt (P : L →ₗ[R] L) :
    IsReynoldsOp R L P ↔
      IsTwistedRotaBaxterOp R L L (ThreeLie.Rep.adjoint R L) (-ThreeLie.Algebra.bracketAlt R L)
        P := by
  rw [isReynoldsOp_iff, isTwistedRotaBaxterOp_iff]
  refine forall₃_congr fun x y z ↦ ?_
  simp only [ThreeLie.Rep.adjoint_act_apply, neg_apply, bracketAlt_cons3]
  rw [← ThreeLie.Ring.bracket_cycle x (P y) (P z),
    ThreeLie.Ring.bracket_cycle (P z) (P x) y, sub_eq_add_neg]

/-- Forward direction of Proposition ``: every Reynolds operator is a
`(-[·, ·, ·])`-twisted Rota-Baxter operator with respect to `ThreeLie.Rep.adjoint R L`. -/
theorem IsReynoldsOp.isTwistedRotaBaxterOp {P : L →ₗ[R] L} (hP : IsReynoldsOp R L P) :
    IsTwistedRotaBaxterOp R L L (ThreeLie.Rep.adjoint R L) (-ThreeLie.Algebra.bracketAlt R L) P :=
  (isReynoldsOp_iff_isTwistedRotaBaxterOp_neg_bracketAlt P).mp hP

end TwistedReynolds

/-! ### Theorem `` (L1230–1268): Deformed 3-Lie Algebra -/

section ReynoldsBracketSection

variable {R : Type u} {L : Type v} [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]

variable (R L) in
/-- Ternary bracket
`[x, y, z]_P = ⦃P x, P y, z⦄ + ⦃x, P y, P z⦄ + ⦃P x, y, P z⦄ - ⦃P x, P y, P z⦄`
induced on `L` by a linear map `P : L →ₗ[R] L` (`main.tex` L1233, ``). -/
def reynoldsBracket (P : L →ₗ[R] L) (x y z : L) : L :=
  ⦃P x, P y, z⦄ + ⦃x, P y, P z⦄ + ⦃P x, y, P z⦄ - ⦃P x, P y, P z⦄

/-- Definitional formula for `reynoldsBracket`. -/
theorem reynoldsBracket_def (P : L →ₗ[R] L) (x y z : L) :
    reynoldsBracket R L P x y z =
      ⦃P x, P y, z⦄ + ⦃x, P y, P z⦄ + ⦃P x, y, P z⦄ - ⦃P x, P y, P z⦄ := by
  rfl

/-- Identification of `reynoldsBracket` with `inducedBracket` for the adjoint representation and
2-cocycle `-ThreeLie.Algebra.bracketAlt R L`. -/
theorem reynoldsBracket_eq_inducedBracket (P : L →ₗ[R] L) (x y z : L) :
    reynoldsBracket R L P x y z =
      inducedBracket R L L (ThreeLie.Rep.adjoint R L) (-ThreeLie.Algebra.bracketAlt R L)
        P x y z := by
  rw [reynoldsBracket_def, inducedBracket_def]
  simp only [ThreeLie.Rep.adjoint_act_apply, neg_apply, bracketAlt_cons3]
  rw [← ThreeLie.Ring.bracket_cycle x (P y) (P z),
    ThreeLie.Ring.bracket_cycle (P z) (P x) y, sub_eq_add_neg]

theorem add_reynoldsBracket (P : L →ₗ[R] L) (x₁ x₂ y z : L) :
    reynoldsBracket R L P (x₁ + x₂) y z =
      reynoldsBracket R L P x₁ y z + reynoldsBracket R L P x₂ y z := by
  simp only [reynoldsBracket_def, map_add, ThreeLie.Ring.add_bracket]; abel

theorem reynoldsBracket_add_mid (P : L →ₗ[R] L) (x y₁ y₂ z : L) :
    reynoldsBracket R L P x (y₁ + y₂) z =
      reynoldsBracket R L P x y₁ z + reynoldsBracket R L P x y₂ z := by
  simp only [reynoldsBracket_def, map_add, ThreeLie.Ring.bracket_add_mid]; abel

theorem reynoldsBracket_add_right (P : L →ₗ[R] L) (x y z₁ z₂ : L) :
    reynoldsBracket R L P x y (z₁ + z₂) =
      reynoldsBracket R L P x y z₁ + reynoldsBracket R L P x y z₂ := by
  simp only [reynoldsBracket_def, map_add, ThreeLie.Ring.bracket_add_right]; abel

@[simp, grind =] theorem reynoldsBracket_self_left (P : L →ₗ[R] L) (x z : L) :
    reynoldsBracket R L P x x z = 0 := by
  simp only [reynoldsBracket_def, ThreeLie.Ring.bracket_self_left, zero_add]
  rw [ThreeLie.Ring.bracket_swap_left x (P x) (P z)]
  abel

@[simp, grind =] theorem reynoldsBracket_self_right (P : L →ₗ[R] L) (x y : L) :
    reynoldsBracket R L P x y y = 0 := by
  simp only [reynoldsBracket_def, ThreeLie.Ring.bracket_self_right, add_zero]
  rw [ThreeLie.Ring.bracket_swap_right (P x) (P y) y]
  abel

@[simp, grind =] theorem smul_reynoldsBracket (P : L →ₗ[R] L) (r : R) (x y z : L) :
    reynoldsBracket R L P (r • x) y z = r • reynoldsBracket R L P x y z := by
  simp only [reynoldsBracket_def, map_smul, ThreeLie.Algebra.smul_bracket_apply,
    smul_add, smul_sub]

/-- Theorem `` item (a) (`main.tex` L1237):
`⦃P x, P y, P z⦄ = P (reynoldsBracket R L P x y z)`. -/
theorem IsReynoldsOp.bracket_eq_map_reynoldsBracket {P : L →ₗ[R] L} (hP : IsReynoldsOp R L P)
    (x y z : L) :
    ⦃P x, P y, P z⦄ = P (reynoldsBracket R L P x y z) :=
  hP x y z

/-- Equivalence form of Theorem `` item (a). -/
theorem isReynoldsOp_iff_reynoldsBracket (P : L →ₗ[R] L) :
    IsReynoldsOp R L P ↔ ∀ x y z : L, ⦃P x, P y, P z⦄ = P (reynoldsBracket R L P x y z) :=
  Iff.rfl

/-- Theorem `` item (b), identity form (`main.tex` L1238,
L1246–1259): `reynoldsBracket R L P` satisfies Filippov's fundamental identity. -/
theorem reynoldsBracket_fundamental_identity {P : L →ₗ[R] L} (hP : IsReynoldsOp R L P)
    (x₁ x₂ x₃ x₄ x₅ : L) :
    reynoldsBracket R L P x₁ x₂ (reynoldsBracket R L P x₃ x₄ x₅) =
      reynoldsBracket R L P (reynoldsBracket R L P x₁ x₂ x₃) x₄ x₅ +
        reynoldsBracket R L P x₃ (reynoldsBracket R L P x₁ x₂ x₄) x₅ +
        reynoldsBracket R L P x₃ x₄ (reynoldsBracket R L P x₁ x₂ x₅) := by
  let _ : Fact
      (ThreeLie.IsCocycle2 R L L (ThreeLie.Rep.adjoint R L)
        (-ThreeLie.Algebra.bracketAlt R L)) :=
    ⟨isCocycle2_neg_bracketAlt R L⟩
  let _ : Fact
      (IsTwistedRotaBaxterOp R L L (ThreeLie.Rep.adjoint R L)
        (-ThreeLie.Algebra.bracketAlt R L) P) :=
    ⟨hP.isTwistedRotaBaxterOp⟩
  have h := congrArg InducedThreeLie.val
    (ThreeLie.Ring.fundamental_identity
      (⟨x₁⟩ : InducedThreeLie R L L (ThreeLie.Rep.adjoint R L)
        (-ThreeLie.Algebra.bracketAlt R L) P)
      ⟨x₂⟩ ⟨x₃⟩ ⟨x₄⟩ ⟨x₅⟩)
  simpa only [InducedThreeLie.add_val, InducedThreeLie.bracket_val_eq_inducedBracket,
    ← reynoldsBracket_eq_inducedBracket] using h

end ReynoldsBracketSection

/-- Single-field wrapper equipping `L` with the deformed 3-Lie algebra `(L, [·, ·, ·]_P)`
induced by a Reynolds operator `P : L →ₗ[R] L`
(`main.tex`, Theorem ``, L1230–1242). -/
structure ReynoldsDeformed (R : Type u) (L : Type v) [CommRing R]
    [ThreeLie.Ring L] [ThreeLie.Algebra R L] (P : L →ₗ[R] L) where
  /-- Underlying element of `L`. -/
  val : L

namespace ReynoldsDeformed

section ModuleStructure

variable {R : Type u} {L : Type v} [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
variable {P : L →ₗ[R] L}

/-- Two elements of `ReynoldsDeformed R L P` are equal if their underlying values coincide. -/
@[ext] theorem ext {x y : ReynoldsDeformed R L P} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

theorem val_injective : Function.Injective (val : ReynoldsDeformed R L P → L) :=
  fun _ _ h ↦ ext h

instance instZero : Zero (ReynoldsDeformed R L P) := ⟨⟨0⟩⟩
instance instAdd : Add (ReynoldsDeformed R L P) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (ReynoldsDeformed R L P) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (ReynoldsDeformed R L P) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulNat : SMul ℕ (ReynoldsDeformed R L P) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instSMulInt : SMul ℤ (ReynoldsDeformed R L P) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance instSMul : SMul R (ReynoldsDeformed R L P) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance instInhabited : Inhabited (ReynoldsDeformed R L P) := ⟨0⟩

@[simp] theorem zero_val : (0 : ReynoldsDeformed R L P).val = 0 := by rfl
@[simp] theorem add_val (x y : ReynoldsDeformed R L P) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : ReynoldsDeformed R L P) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : ReynoldsDeformed R L P) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem smul_val (r : R) (x : ReynoldsDeformed R L P) : (r • x).val = r • x.val := by rfl

/-- Additive commutative group structure on `ReynoldsDeformed R L P`. -/
instance instAddCommGroup : AddCommGroup (ReynoldsDeformed R L P) :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `ReynoldsDeformed R L P`. -/
instance instModule : Module R (ReynoldsDeformed R L P) :=
  val_injective.module R
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Canonical `R`-linear identification of `ReynoldsDeformed R L P` with `L`. -/
def toModule : ReynoldsDeformed R L P ≃ₗ[R] L where
  toFun := val
  invFun := mk
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =] theorem toModule_apply (x : ReynoldsDeformed R L P) :
    toModule x = x.val := by
  rfl

@[simp, grind =] theorem toModule_symm_val (a : L) :
    (toModule.symm a : ReynoldsDeformed R L P).val = a := by rfl

end ModuleStructure

section ThreeLieStructure

variable {R : Type u} {L : Type v} [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
variable {P : L →ₗ[R] L}

/-- Explicit term-mode `ThreeLie.Ring` constructor on `ReynoldsDeformed R L P` from
`hP : IsReynoldsOp R L P` (`main.tex`, Theorem `` item (b)). -/
@[expose, instance_reducible]
def reynoldsDeformedRing (hP : IsReynoldsOp R L P) : ThreeLie.Ring (ReynoldsDeformed R L P) where
  toAddCommGroup := inferInstance
  bracket x y z := ⟨reynoldsBracket R L P x.val y.val z.val⟩
  add_bracket x₁ x₂ y z := ext <| add_reynoldsBracket P x₁.val x₂.val y.val z.val
  bracket_add_mid x y₁ y₂ z := ext <| reynoldsBracket_add_mid P x.val y₁.val y₂.val z.val
  bracket_add_right x y z₁ z₂ := ext <| reynoldsBracket_add_right P x.val y.val z₁.val z₂.val
  bracket_self_left x z := ext <| reynoldsBracket_self_left P x.val z.val
  bracket_self_right x y := ext <| reynoldsBracket_self_right P x.val y.val
  fundamental_identity x₁ x₂ x₃ x₄ x₅ :=
    ext <| reynoldsBracket_fundamental_identity hP x₁.val x₂.val x₃.val x₄.val x₅.val

/-- Explicit term-mode `ThreeLie.Algebra R` constructor on `ReynoldsDeformed R L P` from
`hP : IsReynoldsOp R L P`. -/
@[expose, instance_reducible]
def reynoldsDeformedAlgebra (hP : IsReynoldsOp R L P) :
    @ThreeLie.Algebra R (ReynoldsDeformed R L P) _ (reynoldsDeformedRing hP) :=
  let _ : ThreeLie.Ring (ReynoldsDeformed R L P) := reynoldsDeformedRing hP
  { toModule := inferInstance
    smul_bracket := fun r x y z ↦ ext <| smul_reynoldsBracket P r x.val y.val z.val }

/-- `ThreeLie.Ring` instance on `ReynoldsDeformed R L P` under `[Fact (IsReynoldsOp R L P)]`. -/
instance instThreeLieRing [hP : Fact (IsReynoldsOp R L P)] :
    ThreeLie.Ring (ReynoldsDeformed R L P) :=
  reynoldsDeformedRing hP.out

/-- `ThreeLie.Algebra R` instance on `ReynoldsDeformed R L P` under `[Fact (IsReynoldsOp R L P)]`.
-/
instance instThreeLieAlgebra [hP : Fact (IsReynoldsOp R L P)] :
    ThreeLie.Algebra R (ReynoldsDeformed R L P) :=
  reynoldsDeformedAlgebra hP.out

@[simp, grind =] theorem bracket_val [Fact (IsReynoldsOp R L P)]
    (x y z : ReynoldsDeformed R L P) :
    ⦃x, y, z⦄.val =
      ⦃P x.val, P y.val, z.val⦄ + ⦃x.val, P y.val, P z.val⦄ + ⦃P x.val, y.val, P z.val⦄ -
        ⦃P x.val, P y.val, P z.val⦄ := by
  rfl

theorem bracket_val_eq_reynoldsBracket [Fact (IsReynoldsOp R L P)]
    (x y z : ReynoldsDeformed R L P) :
    ⦃x, y, z⦄.val = reynoldsBracket R L P x.val y.val z.val := by
  rfl

/-- Canonical 3-Lie algebra isomorphism identifying `ReynoldsDeformed R L P` with
`InducedThreeLie R L L (ThreeLie.Rep.adjoint R L) (-ThreeLie.Algebra.bracketAlt R L) P`. -/
def equivInducedThreeLie [hP : Fact (IsReynoldsOp R L P)] :
    let _ : Fact
        (ThreeLie.IsCocycle2 R L L (ThreeLie.Rep.adjoint R L)
          (-ThreeLie.Algebra.bracketAlt R L)) :=
      ⟨isCocycle2_neg_bracketAlt R L⟩
    let _ : Fact
        (IsTwistedRotaBaxterOp R L L (ThreeLie.Rep.adjoint R L) (-ThreeLie.Algebra.bracketAlt R L)
          P) :=
      ⟨hP.out.isTwistedRotaBaxterOp⟩
    ThreeLie.Equiv R (ReynoldsDeformed R L P)
      (InducedThreeLie R L L (ThreeLie.Rep.adjoint R L) (-ThreeLie.Algebra.bracketAlt R L) P) :=
  let _ : Fact
      (ThreeLie.IsCocycle2 R L L (ThreeLie.Rep.adjoint R L) (-ThreeLie.Algebra.bracketAlt R L)) :=
    ⟨isCocycle2_neg_bracketAlt R L⟩
  let _ : Fact
      (IsTwistedRotaBaxterOp R L L (ThreeLie.Rep.adjoint R L) (-ThreeLie.Algebra.bracketAlt R L)
        P) :=
    ⟨hP.out.isTwistedRotaBaxterOp⟩
  { toLinearEquiv :=
      { toFun := fun x ↦ ⟨x.val⟩
        invFun := fun y ↦ ⟨y.val⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    map_bracket' := fun x y z ↦ InducedThreeLie.ext <| by
      change reynoldsBracket R L P x.val y.val z.val =
        inducedBracket R L L (ThreeLie.Rep.adjoint R L) (-ThreeLie.Algebra.bracketAlt R L)
          P x.val y.val z.val
      exact reynoldsBracket_eq_inducedBracket P x.val y.val z.val }

@[simp, grind =] theorem equivInducedThreeLie_val [Fact (IsReynoldsOp R L P)]
    (x : ReynoldsDeformed R L P) :
    (equivInducedThreeLie x).val = x.val := by
  rfl

/-- Linear endomorphism `P` lifted to `ReynoldsDeformed R L P` (`main.tex` L1239–1240). -/
def inducedOp : ReynoldsDeformed R L P →ₗ[R] ReynoldsDeformed R L P where
  toFun x := ⟨P x.val⟩
  map_add' x y := ext <| map_add P x.val y.val
  map_smul' r x := ext <| map_smul P r x.val

@[simp, grind =] theorem inducedOp_val (x : ReynoldsDeformed R L P) :
    (inducedOp x).val = P x.val := by
  rfl

/-- Theorem `` item (d) (`main.tex` L1240, L1266–1268):
`P` is a Reynolds 3-Lie algebra homomorphism from `(L, [·, ·, ·]_P, P)` to `(L, [·, ·, ·], P)`. -/
def toReynoldsHom [hP : Fact (IsReynoldsOp R L P)] :
    ReynoldsHom R (inducedOp (R := R) (L := L) (P := P)) P where
  toLinearMap := P.comp toModule.toLinearMap
  map_bracket' x y z := (hP.out.bracket_eq_map_reynoldsBracket x.val y.val z.val).symm
  comm_op' := rfl

@[simp, grind =] theorem toReynoldsHom_apply [Fact (IsReynoldsOp R L P)]
    (x : ReynoldsDeformed R L P) :
    toReynoldsHom x = P x.val := by
  rfl

end ThreeLieStructure

end ReynoldsDeformed

section ReynoldsDeformedResults

variable {R : Type u} {L : Type v} [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
variable {P : L →ₗ[R] L}

/-- Explicit top-level alias for `ReynoldsDeformed.reynoldsDeformedRing`. -/
@[expose, instance_reducible]
def reynoldsDeformedRing (hP : IsReynoldsOp R L P) : ThreeLie.Ring (ReynoldsDeformed R L P) :=
  ReynoldsDeformed.reynoldsDeformedRing hP

/-- Explicit top-level alias for `ReynoldsDeformed.reynoldsDeformedAlgebra`. -/
@[expose, instance_reducible]
def reynoldsDeformedAlgebra (hP : IsReynoldsOp R L P) :
    @ThreeLie.Algebra R (ReynoldsDeformed R L P) _ (reynoldsDeformedRing hP) :=
  ReynoldsDeformed.reynoldsDeformedAlgebra hP

/-- Theorem `` item (c) (`main.tex` L1239, L1260–1265):
`P` is a Reynolds operator on the deformed 3-Lie algebra `ReynoldsDeformed R L P`. -/
theorem isReynoldsOp_reynoldsDeformed [hP : Fact (IsReynoldsOp R L P)] :
    IsReynoldsOp R (ReynoldsDeformed R L P) ReynoldsDeformed.inducedOp := by
  intro x y z
  apply ReynoldsDeformed.ext
  rw [ReynoldsDeformed.bracket_val_eq_reynoldsBracket, ReynoldsDeformed.inducedOp_val,
    ReynoldsDeformed.inducedOp_val, ReynoldsDeformed.inducedOp_val,
    reynoldsBracket_def,
    hP.out.bracket_eq_map_reynoldsBracket (P x.val) (P y.val) z.val,
    hP.out.bracket_eq_map_reynoldsBracket x.val (P y.val) (P z.val),
    hP.out.bracket_eq_map_reynoldsBracket (P x.val) y.val (P z.val),
    hP.out.bracket_eq_map_reynoldsBracket (P x.val) (P y.val) (P z.val),
    ← map_add, ← map_add, ← map_sub]
  rfl

/-- Bundled Reynolds 3-Lie algebra `(ReynoldsDeformed R L P, inducedOp)` (`main.tex` L1239). -/
def reynoldsDeformedAlgebraBundle [Fact (IsReynoldsOp R L P)] :
    ReynoldsThreeLieAlgebra R (ReynoldsDeformed R L P) where
  op := ReynoldsDeformed.inducedOp
  isReynolds := isReynoldsOp_reynoldsDeformed

end ReynoldsDeformedResults

/-! ### Corollary `` (L1282–1288): Induced NS-3-Lie Algebra -/

/-- Single-field wrapper equipping `L` with the NS-3-Lie algebra structure
`{x, y, z} = ⦃P x, P y, z⦄` and `[x, y, z] = -⦃P x, P y, P z⦄` induced by a Reynolds operator
`P : L →ₗ[R] L` (`main.tex`, Corollary ``, L1282–1288). -/
structure ReynoldsNSThreeLie (R : Type u) (L : Type v) [CommRing R]
    [ThreeLie.Ring L] [ThreeLie.Algebra R L] (P : L →ₗ[R] L) where
  /-- Underlying element of `L`. -/
  val : L

namespace ReynoldsNSThreeLie

section ModuleStructure

variable {R : Type u} {L : Type v} [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
variable {P : L →ₗ[R] L}

/-- Two elements of `ReynoldsNSThreeLie R L P` are equal if their underlying values coincide. -/
@[ext] theorem ext {x y : ReynoldsNSThreeLie R L P} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

theorem val_injective : Function.Injective (val : ReynoldsNSThreeLie R L P → L) :=
  fun _ _ h ↦ ext h

instance instZero : Zero (ReynoldsNSThreeLie R L P) := ⟨⟨0⟩⟩
instance instAdd : Add (ReynoldsNSThreeLie R L P) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (ReynoldsNSThreeLie R L P) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (ReynoldsNSThreeLie R L P) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulNat : SMul ℕ (ReynoldsNSThreeLie R L P) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instSMulInt : SMul ℤ (ReynoldsNSThreeLie R L P) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance instSMul : SMul R (ReynoldsNSThreeLie R L P) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance instInhabited : Inhabited (ReynoldsNSThreeLie R L P) := ⟨0⟩

@[simp] theorem zero_val : (0 : ReynoldsNSThreeLie R L P).val = 0 := by rfl
@[simp] theorem add_val (x y : ReynoldsNSThreeLie R L P) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : ReynoldsNSThreeLie R L P) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : ReynoldsNSThreeLie R L P) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem smul_val (r : R) (x : ReynoldsNSThreeLie R L P) : (r • x).val = r • x.val := by
  rfl

/-- Additive commutative group structure on `ReynoldsNSThreeLie R L P`. -/
instance instAddCommGroup : AddCommGroup (ReynoldsNSThreeLie R L P) :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `ReynoldsNSThreeLie R L P`. -/
instance instModule : Module R (ReynoldsNSThreeLie R L P) :=
  val_injective.module R
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Canonical `R`-linear identification of `ReynoldsNSThreeLie R L P` with `L`. -/
def toModule : ReynoldsNSThreeLie R L P ≃ₗ[R] L where
  toFun := val
  invFun := mk
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =] theorem toModule_apply (x : ReynoldsNSThreeLie R L P) : toModule x = x.val := by
  rfl

@[simp, grind =] theorem toModule_symm_val (a : L) :
    (toModule.symm a : ReynoldsNSThreeLie R L P).val = a := by
  rfl

end ModuleStructure

section NSThreeLieStructure

variable {R : Type u} {L : Type v} [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
variable {P : L →ₗ[R] L}

/-- Explicit term-mode `NSThreeLieRing` constructor on `ReynoldsNSThreeLie R L P` transported from
`InducedNSThreeLie` (`main.tex`, Corollary ``, L1282–1288). -/
@[expose, instance_reducible]
def reynoldsNSThreeLieRing (hP : IsReynoldsOp R L P) :
    NSThreeLieRing (ReynoldsNSThreeLie R L P) where
  toAddCommGroup := inferInstance
  nsCurl x y z := ⟨⦃P x.val, P y.val, z.val⦄⟩
  nsBracket x y z := ⟨-⦃P x.val, P y.val, P z.val⦄⟩
  add_nsCurl x₁ x₂ y z := ext <| by
    simp only [add_val, map_add, ThreeLie.Ring.add_bracket]
  nsCurl_add_mid x y₁ y₂ z := ext <| by
    simp only [add_val, map_add, ThreeLie.Ring.bracket_add_mid]
  nsCurl_add_right x y z₁ z₂ := ext <| by
    simp only [add_val, ThreeLie.Ring.bracket_add_right]
  add_nsBracket x₁ x₂ y z := ext <| by
    simp only [add_val, map_add, ThreeLie.Ring.add_bracket, neg_add]
  nsBracket_add_mid x y₁ y₂ z := ext <| by
    simp only [add_val, map_add, ThreeLie.Ring.bracket_add_mid, neg_add]
  nsBracket_add_right x y z₁ z₂ := ext <| by
    simp only [add_val, map_add, ThreeLie.Ring.bracket_add_right, neg_add]
  nsCurl_self_left x z := ext <| ThreeLie.Ring.bracket_self_left (P x.val) z.val
  nsBracket_self_left x z := ext <| by
    simp only [ThreeLie.Ring.bracket_self_left, neg_zero, zero_val]
  nsBracket_self_right x y := ext <| by
    simp only [ThreeLie.Ring.bracket_self_right, neg_zero, zero_val]
  ns_lie_two u₁ u₂ u₃ u₄ u₅ := ext <| by
    let _ : Fact
        (ThreeLie.IsCocycle2 R L L (ThreeLie.Rep.adjoint R L)
          (-ThreeLie.Algebra.bracketAlt R L)) := ⟨isCocycle2_neg_bracketAlt R L⟩
    let _ : Fact
        (IsTwistedRotaBaxterOp R L L (ThreeLie.Rep.adjoint R L)
          (-ThreeLie.Algebra.bracketAlt R L) P) := ⟨hP.isTwistedRotaBaxterOp⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.ns_lie_two
        (⟨u₁.val⟩ : InducedNSThreeLie R L L (ThreeLie.Rep.adjoint R L)
          (-ThreeLie.Algebra.bracketAlt R L) P)
        ⟨u₂.val⟩ ⟨u₃.val⟩ ⟨u₄.val⟩ ⟨u₅.val⟩)
    simp only [InducedNSThreeLie.add_val, InducedNSThreeLie.nsCurl_val,
      InducedNSThreeLie.nsBracket_val, ThreeLie.Rep.adjoint_act_apply,
      neg_apply, bracketAlt_cons3] at h
    exact h
  ns_lie_three u₁ u₂ u₃ u₄ u₅ := ext <| by
    let _ : Fact
        (ThreeLie.IsCocycle2 R L L (ThreeLie.Rep.adjoint R L)
          (-ThreeLie.Algebra.bracketAlt R L)) := ⟨isCocycle2_neg_bracketAlt R L⟩
    let _ : Fact
        (IsTwistedRotaBaxterOp R L L (ThreeLie.Rep.adjoint R L)
          (-ThreeLie.Algebra.bracketAlt R L) P) := ⟨hP.isTwistedRotaBaxterOp⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.ns_lie_three
        (⟨u₁.val⟩ : InducedNSThreeLie R L L (ThreeLie.Rep.adjoint R L)
          (-ThreeLie.Algebra.bracketAlt R L) P)
        ⟨u₂.val⟩ ⟨u₃.val⟩ ⟨u₄.val⟩ ⟨u₅.val⟩)
    simp only [InducedNSThreeLie.add_val, InducedNSThreeLie.nsCurl_val,
      InducedNSThreeLie.nsBracket_val, ThreeLie.Rep.adjoint_act_apply,
      neg_apply, bracketAlt_cons3] at h
    exact h
  ns_lie_four u₁ u₂ u₃ u₄ u₅ := ext <| by
    let _ : Fact
        (ThreeLie.IsCocycle2 R L L (ThreeLie.Rep.adjoint R L)
          (-ThreeLie.Algebra.bracketAlt R L)) := ⟨isCocycle2_neg_bracketAlt R L⟩
    let _ : Fact
        (IsTwistedRotaBaxterOp R L L (ThreeLie.Rep.adjoint R L)
          (-ThreeLie.Algebra.bracketAlt R L) P) := ⟨hP.isTwistedRotaBaxterOp⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.ns_lie_four
        (⟨u₁.val⟩ : InducedNSThreeLie R L L (ThreeLie.Rep.adjoint R L)
          (-ThreeLie.Algebra.bracketAlt R L) P)
        ⟨u₂.val⟩ ⟨u₃.val⟩ ⟨u₄.val⟩ ⟨u₅.val⟩)
    simp only [InducedNSThreeLie.add_val, InducedNSThreeLie.sub_val,
      InducedNSThreeLie.nsCurl_val, InducedNSThreeLie.nsBracket_val,
      ThreeLie.Rep.adjoint_act_apply, neg_apply, bracketAlt_cons3] at h
    exact h

/-- Explicit term-mode `NSThreeLieAlgebra R` constructor on `ReynoldsNSThreeLie R L P`
(`main.tex`, Corollary ``, L1282–1288). -/
@[expose, instance_reducible]
def reynoldsNSThreeLieAlgebra (hP : IsReynoldsOp R L P) :
    @NSThreeLieAlgebra R (ReynoldsNSThreeLie R L P) _ (reynoldsNSThreeLieRing hP) :=
  let _ : NSThreeLieRing (ReynoldsNSThreeLie R L P) := reynoldsNSThreeLieRing hP
  { toModule := inferInstance
    smul_nsCurl := fun r x y z ↦ ext <| by
      change ⦃P (r • x.val), P y.val, z.val⦄ = r • ⦃P x.val, P y.val, z.val⦄
      simp [map_smul]
    nsCurl_smul_right := fun r x y z ↦ ext <| by
      change ⦃P x.val, P y.val, r • z.val⦄ = r • ⦃P x.val, P y.val, z.val⦄
      simp
    smul_nsBracket := fun r x y z ↦ ext <| by
      change -⦃P (r • x.val), P y.val, P z.val⦄ = r • (-⦃P x.val, P y.val, P z.val⦄)
      simp [map_smul] }

/-- `NSThreeLieRing` instance on `ReynoldsNSThreeLie R L P` under `[Fact (IsReynoldsOp R L P)]`.
-/
instance instNSThreeLieRing [hP : Fact (IsReynoldsOp R L P)] :
    NSThreeLieRing (ReynoldsNSThreeLie R L P) :=
  reynoldsNSThreeLieRing hP.out

/-- `NSThreeLieAlgebra R` instance on `ReynoldsNSThreeLie R L P` under
`[Fact (IsReynoldsOp R L P)]`. -/
instance instNSThreeLieAlgebra [hP : Fact (IsReynoldsOp R L P)] :
    NSThreeLieAlgebra R (ReynoldsNSThreeLie R L P) :=
  reynoldsNSThreeLieAlgebra hP.out

@[simp, grind =] theorem nsCurl_val [Fact (IsReynoldsOp R L P)]
    (x y z : ReynoldsNSThreeLie R L P) :
    (NSThreeLieRing.nsCurl x y z).val = ⦃P x.val, P y.val, z.val⦄ := by
  rfl

@[simp, grind =] theorem nsBracket_val [Fact (IsReynoldsOp R L P)]
    (x y z : ReynoldsNSThreeLie R L P) :
    (NSThreeLieRing.nsBracket x y z).val = -⦃P x.val, P y.val, P z.val⦄ := by
  rfl

@[simp, grind =] theorem courantBracket_val [Fact (IsReynoldsOp R L P)]
    (x y z : ReynoldsNSThreeLie R L P) :
    (NSThreeLieRing.courantBracket x y z).val = reynoldsBracket R L P x.val y.val z.val := by
  rw [NSThreeLieRing.courantBracket_def, add_val, add_val, add_val,
    nsCurl_val, nsCurl_val, nsCurl_val, nsBracket_val, reynoldsBracket_def,
    ← ThreeLie.Ring.bracket_cycle x.val (P y.val) (P z.val),
    ThreeLie.Ring.bracket_cycle (P z.val) (P x.val) y.val, sub_eq_add_neg]

end NSThreeLieStructure

end ReynoldsNSThreeLie

section ReynoldsNSAliases

variable {R : Type u} {L : Type v} [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
variable {P : L →ₗ[R] L}

/-- Explicit top-level alias for `ReynoldsNSThreeLie.reynoldsNSThreeLieRing`. -/
@[expose, instance_reducible]
def reynoldsNSThreeLieRing (hP : IsReynoldsOp R L P) :
    NSThreeLieRing (ReynoldsNSThreeLie R L P) :=
  ReynoldsNSThreeLie.reynoldsNSThreeLieRing hP

/-- Explicit top-level alias for `ReynoldsNSThreeLie.reynoldsNSThreeLieAlgebra`. -/
@[expose, instance_reducible]
def reynoldsNSThreeLieAlgebra (hP : IsReynoldsOp R L P) :
    @NSThreeLieAlgebra R (ReynoldsNSThreeLie R L P) _ (reynoldsNSThreeLieRing hP) :=
  ReynoldsNSThreeLie.reynoldsNSThreeLieAlgebra hP

/-- The sub-adjacent 3-Lie algebra of `ReynoldsNSThreeLie R L P` coincides with
`ReynoldsDeformed R L P`. -/
def subAdjacentEquivReynoldsDeformed [Fact (IsReynoldsOp R L P)] :
    ThreeLie.Equiv R (SubAdjacentThreeLie (ReynoldsNSThreeLie R L P))
      (ReynoldsDeformed R L P) where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨x.val.val⟩
      invFun := fun y ↦ ⟨⟨y.val⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_bracket' x y z := ReynoldsDeformed.ext <| by
    change (NSThreeLieRing.courantBracket x.val y.val z.val).val =
      (⦃(⟨x.val.val⟩ : ReynoldsDeformed R L P), ⟨y.val.val⟩, ⟨z.val.val⟩⦄).val
    rw [ReynoldsNSThreeLie.courantBracket_val, ReynoldsDeformed.bracket_val_eq_reynoldsBracket]

@[simp, grind =] theorem subAdjacentEquivReynoldsDeformed_val [Fact (IsReynoldsOp R L P)]
    (x : SubAdjacentThreeLie (ReynoldsNSThreeLie R L P)) :
    (subAdjacentEquivReynoldsDeformed x).val = x.val.val := by
  rfl

end ReynoldsNSAliases

/-! ### Propositions L1290–1323: Reynolds Operators and Derivations -/

section ReynoldsDerivations

private lemma half_smul_add_half_smul {R : Type u} {M : Type v}
    [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M] (w : M) :
    (⅟(2 : R)) • w + (⅟(2 : R)) • w = w := by
  calc
    (⅟(2 : R)) • w + (⅟(2 : R)) • w = (⅟(2 : R) + ⅟(2 : R)) • w := (add_smul _ _ _).symm
    _ = ((2 : R) * ⅟(2 : R)) • w := by rw [two_mul]
    _ = (1 : R) • w := by rw [mul_invOf_self]
    _ = w := one_smul R w

private lemma deriv_half_balance {R : Type u} {M : Type v}
    [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M] (a b c w : M) :
    (a + b + c - w) - (⅟(2 : R)) • w =
      (a - (⅟(2 : R)) • w) + (b - (⅟(2 : R)) • w) + (c - (⅟(2 : R)) • w) := by
  have hw := half_smul_add_half_smul (R := R) w
  calc
    (a + b + c - w) - (⅟(2 : R)) • w
        = (a + b + c - ((⅟(2 : R)) • w + (⅟(2 : R)) • w)) - (⅟(2 : R)) • w := by rw [hw]
    _ = (a - (⅟(2 : R)) • w) + (b - (⅟(2 : R)) • w) + (c - (⅟(2 : R)) • w) := by abel

private lemma reynolds_half_balance {R : Type u} {M : Type v}
    [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M] (a b c w : M) :
    (a + b + c) + (⅟(2 : R)) • w =
      (a + (⅟(2 : R)) • w) + (b + (⅟(2 : R)) • w) + (c + (⅟(2 : R)) • w) - w := by
  have hw := half_smul_add_half_smul (R := R) w
  calc
    (a + b + c) + (⅟(2 : R)) • w
        = (a + (⅟(2 : R)) • w) + (b + (⅟(2 : R)) • w) + (c + (⅟(2 : R)) • w) -
            ((⅟(2 : R)) • w + (⅟(2 : R)) • w) := by abel
    _ = (a + (⅟(2 : R)) • w) + (b + (⅟(2 : R)) • w) + (c + (⅟(2 : R)) • w) - w := by rw [hw]

/-- General ring version of Proposition L1290–1304 (`main.tex`): if `P : L ≃ₗ[R] L` is an
invertible Reynolds operator over a ring `R` in which `2` is invertible, then
`P⁻¹ - ⅟2 • Id` satisfies the 3-Lie derivation rule. -/
theorem isDerivation_symm_sub_invOf_two {R : Type u} {L : Type v}
    [CommRing R] [Invertible (2 : R)] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
    (P : L ≃ₗ[R] L) (hP : IsReynoldsOp R L P.toLinearMap) (x y z : L) :
    (P.symm.toLinearMap - (⅟(2 : R)) • LinearMap.id (R := R) (M := L)) ⦃x, y, z⦄ =
      ⦃(P.symm.toLinearMap - (⅟(2 : R)) • LinearMap.id (R := R) (M := L)) x, y, z⦄ +
        ⦃x, (P.symm.toLinearMap - (⅟(2 : R)) • LinearMap.id (R := R) (M := L)) y, z⦄ +
        ⦃x, y, (P.symm.toLinearMap - (⅟(2 : R)) • LinearMap.id (R := R) (M := L)) z⦄ := by
  have hR := hP (P.symm x) (P.symm y) (P.symm z)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hR
  have hinv : P.symm ⦃x, y, z⦄ =
      ⦃P.symm x, y, z⦄ + ⦃x, P.symm y, z⦄ + ⦃x, y, P.symm z⦄ - ⦃x, y, z⦄ := by
    have hp := congrArg P.symm hR
    rw [P.symm_apply_apply] at hp
    rw [hp]
    abel
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
    hinv, ThreeLie.Ring.sub_bracket, ThreeLie.Ring.bracket_sub_mid,
    ThreeLie.Ring.bracket_sub_right, ThreeLie.Algebra.smul_bracket_apply,
    ThreeLie.Algebra.bracket_smul_mid, ThreeLie.Algebra.bracket_smul_right]
  exact deriv_half_balance (R := R)
    ⦃P.symm x, y, z⦄ ⦃x, P.symm y, z⦄ ⦃x, y, P.symm z⦄ ⦃x, y, z⦄

/-- Bundled 3-Lie derivation `P⁻¹ - ⅟2 • Id` associated to an invertible Reynolds operator
`P : L ≃ₗ[R] L` over a ring `R` with `[Invertible (2 : R)]` (`main.tex`, Proposition L1290–1304).
-/
def derivationOfEquivReynolds {R : Type u} {L : Type v}
    [CommRing R] [Invertible (2 : R)] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
    (P : L ≃ₗ[R] L) (hP : IsReynoldsOp R L P.toLinearMap) :
    ThreeLie.Derivation R L where
  toLinearMap := P.symm.toLinearMap - (⅟(2 : R)) • LinearMap.id (R := R) (M := L)
  map_bracket_deriv' := isDerivation_symm_sub_invOf_two P hP

@[simp, grind =] theorem derivationOfEquivReynolds_apply {R : Type u} {L : Type v}
    [CommRing R] [Invertible (2 : R)] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
    (P : L ≃ₗ[R] L) (hP : IsReynoldsOp R L P.toLinearMap) (x : L) :
    derivationOfEquivReynolds P hP x = P.symm x - (⅟(2 : R)) • x := by
  rfl

/-- Field version of Proposition L1290–1304 (`main.tex`): if `P : L →ₗ[K] L` is a bijective
Reynolds operator over a field `K` with `2 ≠ 0`, then `P⁻¹ - (1 / 2) • Id` satisfies the
3-Lie derivation rule. -/
theorem isDerivation_inv_sub_half {K : Type u} {L : Type v}
    [Field K] [NeZero (2 : K)] [ThreeLie.Ring L] [ThreeLie.Algebra K L]
    (P : L →ₗ[K] L) (hP : IsReynoldsOp K L P) (hbij : Function.Bijective P) (x y z : L) :
    ((LinearEquiv.ofBijective P hbij).symm.toLinearMap -
        (1 / 2 : K) • LinearMap.id (R := K) (M := L)) ⦃x, y, z⦄ =
      ⦃((LinearEquiv.ofBijective P hbij).symm.toLinearMap -
          (1 / 2 : K) • LinearMap.id (R := K) (M := L)) x, y, z⦄ +
        ⦃x, ((LinearEquiv.ofBijective P hbij).symm.toLinearMap -
          (1 / 2 : K) • LinearMap.id (R := K) (M := L)) y, z⦄ +
        ⦃x, y, ((LinearEquiv.ofBijective P hbij).symm.toLinearMap -
          (1 / 2 : K) • LinearMap.id (R := K) (M := L)) z⦄ := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  have hhalf : (1 / 2 : K) = ⅟(2 : K) := by rw [invOf_eq_inv, one_div]
  rw [hhalf]
  exact isDerivation_symm_sub_invOf_two (LinearEquiv.ofBijective P hbij) hP x y z

/-- Bundled 3-Lie derivation `P⁻¹ - (1 / 2) • Id` associated to a bijective Reynolds operator `P`
over a field `K` with `2 ≠ 0` (`main.tex`, Proposition L1290–1304). -/
noncomputable def derivationOfBijectiveReynolds {K : Type u} {L : Type v}
    [Field K] [NeZero (2 : K)] [ThreeLie.Ring L] [ThreeLie.Algebra K L]
    (P : L →ₗ[K] L) (hP : IsReynoldsOp K L P) (hbij : Function.Bijective P) :
    ThreeLie.Derivation K L where
  toLinearMap :=
    (LinearEquiv.ofBijective P hbij).symm.toLinearMap -
      (1 / 2 : K) • LinearMap.id (R := K) (M := L)
  map_bracket_deriv' := isDerivation_inv_sub_half P hP hbij

@[simp, grind =] theorem derivationOfBijectiveReynolds_apply {K : Type u} {L : Type v}
    [Field K] [NeZero (2 : K)] [ThreeLie.Ring L] [ThreeLie.Algebra K L]
    (P : L →ₗ[K] L) (hP : IsReynoldsOp K L P) (hbij : Function.Bijective P) (x : L) :
    derivationOfBijectiveReynolds P hP hbij x =
      (LinearEquiv.ofBijective P hbij).symm x - (1 / 2 : K) • x := by
  rfl

/-- General ring version of Proposition L1306–1323 (`main.tex`): if `D` is a derivation on `L`
over a ring `R` with `[Invertible (2 : R)]` and `e : L ≃ₗ[R] L` satisfies
`e.toLinearMap = D.toLinearMap + ⅟2 • Id`, then `e⁻¹` is a Reynolds operator on `L`. -/
theorem isReynoldsOp_inv_derivation_add_invOf_two {R : Type u} {L : Type v}
    [CommRing R] [Invertible (2 : R)] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
    (D : ThreeLie.Derivation R L) (e : L ≃ₗ[R] L)
    (he : e.toLinearMap = D.toLinearMap + (⅟(2 : R)) • LinearMap.id (R := R) (M := L)) :
    IsReynoldsOp R L e.symm.toLinearMap := by
  have he_eq : ∀ u v w : L,
      e ⦃u, v, w⦄ = ⦃e u, v, w⦄ + ⦃u, e v, w⦄ + ⦃u, v, e w⦄ - ⦃u, v, w⦄ := by
    intro u v w
    have happly : ∀ a : L, e a = D a + (⅟(2 : R)) • a := fun a ↦ by
      have ha := LinearMap.congr_fun he a
      simpa only [LinearEquiv.coe_coe, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, ThreeLie.Derivation.coe_toLinearMap] using ha
    simp only [happly, D.map_bracket_deriv, ThreeLie.Ring.add_bracket,
      ThreeLie.Ring.bracket_add_mid, ThreeLie.Ring.bracket_add_right,
      ThreeLie.Algebra.smul_bracket_apply, ThreeLie.Algebra.bracket_smul_mid,
      ThreeLie.Algebra.bracket_smul_right]
    exact reynolds_half_balance (R := R) ⦃D u, v, w⦄ ⦃u, D v, w⦄ ⦃u, v, D w⦄ ⦃u, v, w⦄
  intro x y z
  have h := he_eq (e.symm x) (e.symm y) (e.symm z)
  simp only [e.apply_symm_apply] at h
  have hperm :
      ⦃e.symm x, e.symm y, z⦄ + ⦃x, e.symm y, e.symm z⦄ + ⦃e.symm x, y, e.symm z⦄ -
          ⦃e.symm x, e.symm y, e.symm z⦄ =
        ⦃x, e.symm y, e.symm z⦄ + ⦃e.symm x, y, e.symm z⦄ + ⦃e.symm x, e.symm y, z⦄ -
          ⦃e.symm x, e.symm y, e.symm z⦄ := by
    abel
  rw [LinearEquiv.coe_coe, hperm, ← h, e.symm_apply_apply]

/-- Field version of Proposition L1306–1323 (`main.tex`): if `D` is a derivation on `L` over a
field `K` with `2 ≠ 0` and `D + (1 / 2) • Id` is bijective, then `(D + (1 / 2) • Id)⁻¹` is a
Reynolds operator on `L`. -/
theorem isReynoldsOp_inv_derivation_add_half {K : Type u} {L : Type v}
    [Field K] [NeZero (2 : K)] [ThreeLie.Ring L] [ThreeLie.Algebra K L]
    (D : ThreeLie.Derivation K L)
    (h : Function.Bijective (D.toLinearMap + (1 / 2 : K) • LinearMap.id (R := K) (M := L))) :
    IsReynoldsOp K L
      (LinearEquiv.ofBijective (D.toLinearMap + (1 / 2 : K) • LinearMap.id (R := K) (M := L))
        h).symm.toLinearMap := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  have hhalf : (1 / 2 : K) = ⅟(2 : K) := by rw [invOf_eq_inv, one_div]
  refine isReynoldsOp_inv_derivation_add_invOf_two D
    (LinearEquiv.ofBijective (D.toLinearMap + (1 / 2 : K) • LinearMap.id (R := K) (M := L)) h) ?_
  rw [← hhalf]
  rfl

end ReynoldsDerivations

/-! ### Non-Vacuous Concrete Witness on `ThreeLie.CanonicalThreeDim ℚ` -/

section ConcreteWitness

/-- Inner derivation `D = ad(e₁, e₂)` on `ThreeLie.CanonicalThreeDim ℚ`, satisfying `D e₀ = e₀`
and `D e₁ = D e₂ = 0`. -/
def canonicalWitnessDeriv : ThreeLie.Derivation ℚ (ThreeLie.CanonicalThreeDim ℚ) :=
  ThreeLie.Derivation.ad ℚ (ThreeLie.CanonicalThreeDim ℚ)
    (ThreeLie.CanonicalThreeDim.basisVec ℚ 1) (ThreeLie.CanonicalThreeDim.basisVec ℚ 2)

@[simp] theorem canonicalWitnessDeriv_toFun (x : ThreeLie.CanonicalThreeDim ℚ) :
    (canonicalWitnessDeriv x).toFun = ![x.toFun 0, 0, 0] := by
  ext i
  fin_cases i <;> simp [canonicalWitnessDeriv, ThreeLie.Derivation.ad_apply]

/-- Explicit linear equivalence `D + (1 / 2) • Id` on `ThreeLie.CanonicalThreeDim ℚ`, mapping
`(x₀, x₁, x₂)` to `((3 / 2) x₀, (1 / 2) x₁, (1 / 2) x₂)` with inverse
`((2 / 3) x₀, 2 x₁, 2 x₂)`. -/
def canonicalWitnessEquiv :
    ThreeLie.CanonicalThreeDim ℚ ≃ₗ[ℚ] ThreeLie.CanonicalThreeDim ℚ where
  toFun x := ⟨![(3 / 2 : ℚ) * x.toFun 0, (1 / 2 : ℚ) * x.toFun 1, (1 / 2 : ℚ) * x.toFun 2]⟩
  invFun x := ⟨![(2 / 3 : ℚ) * x.toFun 0, (2 : ℚ) * x.toFun 1, (2 : ℚ) * x.toFun 2]⟩
  left_inv x := by
    ext i
    fin_cases i <;> simp; ring
  right_inv x := by
    ext i
    fin_cases i <;> simp; ring
  map_add' x y := by
    ext i
    fin_cases i <;> (simp; ring)
  map_smul' r x := by
    ext i
    fin_cases i <;> (simp; ring)

theorem canonicalWitnessEquiv_toLinearMap_eq :
    canonicalWitnessEquiv.toLinearMap =
      canonicalWitnessDeriv.toLinearMap +
        (1 / 2 : ℚ) • LinearMap.id (R := ℚ) (M := ThreeLie.CanonicalThreeDim ℚ) := by
  ext x i
  fin_cases i <;> simp [canonicalWitnessEquiv]; ring

theorem canonicalWitness_bijective :
    Function.Bijective
      (canonicalWitnessDeriv.toLinearMap +
        (1 / 2 : ℚ) • LinearMap.id (R := ℚ) (M := ThreeLie.CanonicalThreeDim ℚ)) := by
  rw [← canonicalWitnessEquiv_toLinearMap_eq]
  exact canonicalWitnessEquiv.bijective

/-- Explicit invertible non-scalar Reynolds operator `(D + (1 / 2) • Id)⁻¹` on
`ThreeLie.CanonicalThreeDim ℚ`, sending `(x₀, x₁, x₂) ↦ ((2 / 3) x₀, 2 x₁, 2 x₂)`. -/
def canonicalWitnessOp :
    ThreeLie.CanonicalThreeDim ℚ →ₗ[ℚ] ThreeLie.CanonicalThreeDim ℚ :=
  canonicalWitnessEquiv.symm.toLinearMap

@[simp] theorem canonicalWitnessOp_toFun (x : ThreeLie.CanonicalThreeDim ℚ) :
    (canonicalWitnessOp x).toFun =
      ![(2 / 3 : ℚ) * x.toFun 0, (2 : ℚ) * x.toFun 1, (2 : ℚ) * x.toFun 2] := by
  rfl

/-- `canonicalWitnessOp` is a Reynolds operator on `ThreeLie.CanonicalThreeDim ℚ` by
Proposition L1306–1323 (`isReynoldsOp_inv_derivation_add_invOf_two`). -/
theorem isReynoldsOp_canonicalWitnessOp :
    IsReynoldsOp ℚ (ThreeLie.CanonicalThreeDim ℚ) canonicalWitnessOp := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by simp)
  have he : canonicalWitnessEquiv.toLinearMap =
      canonicalWitnessDeriv.toLinearMap +
        (⅟(2 : ℚ)) • LinearMap.id (R := ℚ) (M := ThreeLie.CanonicalThreeDim ℚ) := by
    rw [canonicalWitnessEquiv_toLinearMap_eq, invOf_eq_inv, one_div]
  exact isReynoldsOp_inv_derivation_add_invOf_two canonicalWitnessDeriv canonicalWitnessEquiv he

/-- `canonicalWitnessOp` is not a scalar multiple of the identity operator. -/
theorem canonicalWitnessOp_non_scalar :
    ∀ c : ℚ,
      canonicalWitnessOp ≠ c • LinearMap.id (R := ℚ) (M := ThreeLie.CanonicalThreeDim ℚ) := by
  intro c hc
  have h0 := congrArg (fun u : ThreeLie.CanonicalThreeDim ℚ ↦ u.toFun 0)
    (LinearMap.congr_fun hc (ThreeLie.CanonicalThreeDim.basisVec ℚ 0))
  have h1 := congrArg (fun u : ThreeLie.CanonicalThreeDim ℚ ↦ u.toFun 1)
    (LinearMap.congr_fun hc (ThreeLie.CanonicalThreeDim.basisVec ℚ 1))
  simp only [canonicalWitnessOp_toFun, ThreeLie.CanonicalThreeDim.basisVec_toFun,
    LinearMap.smul_apply, LinearMap.id_apply, ThreeLie.CanonicalThreeDim.smul_toFun,
    Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
  have hmul : (2 / 3 : ℚ) * 3 = 2 * 3 := congrArg (· * 3) (h0.trans h1.symm)
  rw [div_mul_cancel₀ _ (by simp)] at hmul
  have h4 : (4 : ℚ) = 0 := by
    calc
      (4 : ℚ) = 2 * 3 - 2 := by ring
      _ = 2 - 2 := by rw [← hmul]
      _ = 0 := sub_self 2
  exact (by simp : (4 : ℚ) ≠ 0) h4

/-- On the standard basis of `ThreeLie.CanonicalThreeDim ℚ`, the deformed bracket induced by
`canonicalWitnessOp` evaluates to `[e₀, e₁, e₂]_P = 4 • e₀`. -/
theorem canonicalWitness_deformed_bracket_basisVec :
    reynoldsBracket ℚ (ThreeLie.CanonicalThreeDim ℚ) canonicalWitnessOp
      (ThreeLie.CanonicalThreeDim.basisVec ℚ 0)
      (ThreeLie.CanonicalThreeDim.basisVec ℚ 1)
      (ThreeLie.CanonicalThreeDim.basisVec ℚ 2) =
      (4 : ℚ) • ThreeLie.CanonicalThreeDim.basisVec ℚ 0 := by
  rw [reynoldsBracket_def]
  ext i
  fin_cases i <;> simp [ThreeLie.CanonicalThreeDim.basisVec_toFun]; ring

/-- The deformed 3-Lie algebra induced by `canonicalWitnessOp` is non-abelian. -/
theorem canonicalWitness_nonabelian :
    reynoldsBracket ℚ (ThreeLie.CanonicalThreeDim ℚ) canonicalWitnessOp
      (ThreeLie.CanonicalThreeDim.basisVec ℚ 0)
      (ThreeLie.CanonicalThreeDim.basisVec ℚ 1)
      (ThreeLie.CanonicalThreeDim.basisVec ℚ 2) ≠ 0 := by
  rw [canonicalWitness_deformed_bracket_basisVec]
  intro h
  have h0 := congrArg (fun u : ThreeLie.CanonicalThreeDim ℚ ↦ u.toFun 0) h
  simp at h0

/-- Jointly instantiated Reynolds 3-Lie algebra witness on `ThreeLie.CanonicalThreeDim ℚ`. -/
def canonicalWitnessReynoldsAlgebra :
    ReynoldsThreeLieAlgebra ℚ (ThreeLie.CanonicalThreeDim ℚ) where
  op := canonicalWitnessOp
  isReynolds := isReynoldsOp_canonicalWitnessOp

end ConcreteWitness

end Papers.arxiv_2107_13950
