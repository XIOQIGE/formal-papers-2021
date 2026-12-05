module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mafoya Landry Dassoundo, Sergei Silvestrov,
   "Nearly associative and nearly Hom-associative algebras and bialgebras", arXiv:2101.12377,
   https://arxiv.org/abs/2101.12377. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Papers.arxiv_2101_12377.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bimodules and Dual Actions of Nearly Associative Algebras

Formalization under standard Lean axioms of the first half of Section 4 (`\label{section3}`,
lines 1331–1518) of Mafoya Landry Dassoundo and Sergei Silvestrov, *Nearly associative and nearly
Hom-associative algebras and bialgebras* (`arXiv:2101.12377v1`).

## Main declarations

- `IsNearlyBimodule`, `NearlyBimodule`, `NearlyBimoduleEquiv`, `isNearlyBimodule_congr`,
  `isNearlyBimodule_regular`, `NearlyBimodule.regular`
- `NearlySemidirect`, `isNearlyAssociative_nearlySemidirect_iff`,
  `IsNearlyBimodule.isNearlyAssociative_nearlySemidirect`, `nearlySemidirect_lie_bracket`
- `IsLieAlgebraRep`, `IsNearlyBimodule.isLieAlgebraRep_sub`, `IsNearlyBimodule.subLieHom`
- `dualAct`, `isNearlyBimodule_dual_left_right_iff`, `isNearlyBimodule_dual_right_left_iff`,
  `isNearlyBimodule_coadjoint_iff`, `isNearlyBimodule_coadjoint_of_mul_comm`
- `BilinAlg`, `HeisenbergThreeAlg`, `exists_dual_bimodule_counterexample`,
  `ExteriorAugThreeAlg`, `exists_coadjoint_commuting_mulOp_counterexample`

## Source correspondence

- Section 4 (`\label{section3}`, lines 1331–1518 of `main.tex` in `arXiv:2101.12377v1`):
  - Bimodules, equivalences, and regular bimodule (`\label{eq_bimodule_1_1}`–
    `\label{eq_bimodule_1_3}`, lines 1335–1357): `IsNearlyBimodule`, `NearlyBimodule`,
    `NearlyBimoduleEquiv`, `isNearlyBimodule_congr`, `isNearlyBimodule_regular`,
    `NearlyBimodule.regular`.
  - Split null extension and commutator Lie bracket (`\label{eq_struc_bimodule_1}`,
    `\label{eq_struc_lie1}`, lines 1358–1403): `NearlySemidirect`,
    `isNearlyAssociative_nearlySemidirect_iff`, `nearlySemidirect_lie_bracket`.
  - Difference Lie representation `l - r` (`\label{proposition_representation_Lie}`,
    lines 1404–1439): `IsLieAlgebraRep`, `IsNearlyBimodule.isLieAlgebraRep_sub`,
    `IsNearlyBimodule.subLieHom`.
  - Dual actions and coadjoint bimodule (`\label{Prop_Dual_bimodule}`, `\label{rmk_useful}`,
    lines 1440–1518): `dualAct`, `isNearlyBimodule_dual_left_right_iff`,
    `isNearlyBimodule_dual_right_left_iff`, `isNearlyBimodule_coadjoint_iff`,
    `isNearlyBimodule_coadjoint_of_mul_comm`.

## Formalization notes

- Proposition 4.6 (`\label{Prop_Dual_bimodule}`, lines 1457–1512 of `arXiv:2101.12377v1`):
  (ii) $l(x)r(y) = r(y)l(x)$ and (iii) `IsNearlyBimodule (dualAct l) (dualAct r)` are equivalent
  (`isNearlyBimodule_dual_left_right_iff`), while (i) `IsNearlyBimodule (dualAct r) (dualAct l)` is
  equivalent to $l(y)r(x) = r(y \cdot x)$ and $r(y)l(x) = l(x \cdot y)$
  (`isNearlyBimodule_dual_right_left_iff`, refuted by `exists_dual_bimodule_counterexample`). In
  Remark 4.7 (`\label{rmk_useful}`, lines 1513–1518), $(R_\cdot^*, L_\cdot^*, A^*)$ is a bimodule
  iff $(x \cdot y) \cdot z = (x \cdot z) \cdot y$ (`isNearlyBimodule_coadjoint_iff`, refuted under
  commuting $L, R$ by `exists_coadjoint_commuting_mulOp_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2101_12377

/-! ### 1. Bimodules of nearly associative algebras and bimodule equivalences -/

section BimoduleDefs
variable {R A V W : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Two `R`-linear maps `l, r : A →ₗ[R] Module.End R V` form a bimodule of `A` if
`(l x).comp (l y) = (r y).comp (r x)`, `(l x).comp (r y) = l (y * x)`, and
`(r x).comp (l y) = r (x * y)` for all `x, y : A`. -/
def IsNearlyBimodule (l r : A →ₗ[R] Module.End R V) : Prop :=
  (∀ x y : A, (l x).comp (l y) = (r y).comp (r x)) ∧
    (∀ x y : A, (l x).comp (r y) = l (y * x)) ∧ (∀ x y : A, (r x).comp (l y) = r (x * y))

/-- Definitional unfolding of `IsNearlyBimodule`. -/
theorem isNearlyBimodule_def (l r : A →ₗ[R] Module.End R V) :
    IsNearlyBimodule l r = ((∀ x y : A, (l x).comp (l y) = (r y).comp (r x)) ∧
      (∀ x y : A, (l x).comp (r y) = l (y * x)) ∧ (∀ x y : A, (r x).comp (l y) = r (x * y))) := rfl

@[simp, grind =] theorem isNearlyBimodule_iff (l r : A →ₗ[R] Module.End R V) :
    IsNearlyBimodule l r ↔ (∀ x y : A, (l x).comp (l y) = (r y).comp (r x)) ∧
      (∀ x y : A, (l x).comp (r y) = l (y * x)) ∧
      (∀ x y : A, (r x).comp (l y) = r (x * y)) := Iff.rfl

/-- First operator identity `(l x).comp (l y) = (r y).comp (r x)` of a bimodule. -/
theorem IsNearlyBimodule.l_comp_l {l r : A →ₗ[R] Module.End R V} (h : IsNearlyBimodule l r)
    (x y : A) : (l x).comp (l y) = (r y).comp (r x) := h.1 x y
/-- Second operator identity `(l x).comp (r y) = l (y * x)` of a bimodule. -/
theorem IsNearlyBimodule.l_comp_r {l r : A →ₗ[R] Module.End R V} (h : IsNearlyBimodule l r)
    (x y : A) : (l x).comp (r y) = l (y * x) := h.2.1 x y
/-- Third operator identity `(r x).comp (l y) = r (x * y)` of a bimodule. -/
theorem IsNearlyBimodule.r_comp_l {l r : A →ₗ[R] Module.End R V} (h : IsNearlyBimodule l r)
    (x y : A) : (r x).comp (l y) = r (x * y) := h.2.2 x y
/-- Pointwise identity `l x (l y v) = r y (r x v)` in a bimodule. -/
theorem IsNearlyBimodule.l_apply_l_apply {l r : A →ₗ[R] Module.End R V}
    (h : IsNearlyBimodule l r) (x y : A) (v : V) : l x (l y v) = r y (r x v) :=
  DFunLike.congr_fun (h.l_comp_l x y) v
/-- Pointwise identity `l x (r y v) = l (y * x) v` in a bimodule. -/
theorem IsNearlyBimodule.l_apply_r_apply {l r : A →ₗ[R] Module.End R V}
    (h : IsNearlyBimodule l r) (x y : A) (v : V) : l x (r y v) = l (y * x) v :=
  DFunLike.congr_fun (h.l_comp_r x y) v
/-- Pointwise identity `r x (l y v) = r (x * y) v` in a bimodule. -/
theorem IsNearlyBimodule.r_apply_l_apply {l r : A →ₗ[R] Module.End R V}
    (h : IsNearlyBimodule l r) (x y : A) (v : V) : r x (l y v) = r (x * y) v :=
  DFunLike.congr_fun (h.r_comp_l x y) v

/-- Pointwise characterization of `IsNearlyBimodule`. -/
theorem isNearlyBimodule_iff_apply (l r : A →ₗ[R] Module.End R V) :
    IsNearlyBimodule l r ↔ (∀ (x y : A) (v : V), l x (l y v) = r y (r x v)) ∧
      (∀ (x y : A) (v : V), l x (r y v) = l (y * x) v) ∧
      (∀ (x y : A) (v : V), r x (l y v) = r (x * y) v) := by
  simp only [isNearlyBimodule_iff, LinearMap.ext_iff, LinearMap.comp_apply]

/-- Transport of `IsNearlyBimodule` along an intertwining `R`-linear equivalence `e : V ≃ₗ[R] W`. -/
theorem isNearlyBimodule_congr {l₁ r₁ : A →ₗ[R] Module.End R V} {l₂ r₂ : A →ₗ[R] Module.End R W}
    (e : V ≃ₗ[R] W) (hl : ∀ (x : A) (v : V), e (l₁ x v) = l₂ x (e v))
    (hr : ∀ (x : A) (v : V), e (r₁ x v) = r₂ x (e v)) :
    IsNearlyBimodule l₁ r₁ ↔ IsNearlyBimodule l₂ r₂ := by
  have hl' (x : A) (w : W) : e.symm (l₂ x w) = l₁ x (e.symm w) := e.injective (by simp [hl])
  have hr' (x : A) (w : W) : e.symm (r₂ x w) = r₁ x (e.symm w) := e.injective (by simp [hr])
  simp only [isNearlyBimodule_iff_apply]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun x y w ↦ e.symm.injective (by simp [hl', hr', h1 x y (e.symm w)]),
      fun x y w ↦ e.symm.injective (by simp [hl', hr', h2 x y (e.symm w)]),
      fun x y w ↦ e.symm.injective (by simp [hl', hr', h3 x y (e.symm w)])⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun x y v ↦ e.injective (by simp [hl, hr, h1 x y (e v)]),
      fun x y v ↦ e.injective (by simp [hl, hr, h2 x y (e v)]),
      fun x y v ↦ e.injective (by simp [hl, hr, h3 x y (e v)])⟩⟩

end BimoduleDefs

/-- Bundled bimodule `(l, r, V)` of a nearly associative `R`-algebra `A` on an `R`-module `V`. -/
@[ext]
structure NearlyBimodule (R A V : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [AddCommMonoid V] [Module R V] where
  /-- Left action operator map `l : A →ₗ[R] Module.End R V`. -/
  l : A →ₗ[R] Module.End R V
  /-- Right action operator map `r : A →ₗ[R] Module.End R V`. -/
  r : A →ₗ[R] Module.End R V
  /-- Proof that `(l, r)` satisfies the three bimodule operator identities. -/
  isNearlyBimodule : IsNearlyBimodule l r

section BimoduleEquivDefs
variable {R A V W U : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid U] [Module R U]

/-- Intertwining `R`-linear equivalence `e : V ≃ₗ[R] W` between bundled bimodules `B₁` and `B₂`. -/
@[ext]
structure NearlyBimoduleEquiv (B₁ : NearlyBimodule R A V) (B₂ : NearlyBimodule R A W) where
  /-- Underlying `R`-linear equivalence `V ≃ₗ[R] W`. -/
  toLinearEquiv : V ≃ₗ[R] W
  /-- Intertwining property `e (l₁(x) v) = l₂(x) (e v)` for the left action. -/
  map_l : ∀ (x : A) (v : V), toLinearEquiv (B₁.l x v) = B₂.l x (toLinearEquiv v)
  /-- Intertwining property `e (r₁(x) v) = r₂(x) (e v)` for the right action. -/
  map_r : ∀ (x : A) (v : V), toLinearEquiv (B₁.r x v) = B₂.r x (toLinearEquiv v)

namespace NearlyBimoduleEquiv
/-- Identity equivalence on a bundled bimodule `B`. -/
def refl (B : NearlyBimodule R A V) : NearlyBimoduleEquiv B B :=
  ⟨LinearEquiv.refl R V, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem refl_toLinearEquiv (B : NearlyBimodule R A V) :
    (refl B).toLinearEquiv = LinearEquiv.refl R V := rfl

/-- Inverse of an equivalence of bundled bimodules. -/
def symm {B₁ : NearlyBimodule R A V} {B₂ : NearlyBimodule R A W}
    (e : NearlyBimoduleEquiv B₁ B₂) : NearlyBimoduleEquiv B₂ B₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_l _ _ := (e.toLinearEquiv.injective (by simp [e.map_l]))
  map_r _ _ := (e.toLinearEquiv.injective (by simp [e.map_r]))
@[simp, grind =] theorem symm_toLinearEquiv {B₁ : NearlyBimodule R A V} {B₂ : NearlyBimodule R A W}
    (e : NearlyBimoduleEquiv B₁ B₂) : e.symm.toLinearEquiv = e.toLinearEquiv.symm := rfl

/-- Composition of equivalences of bundled bimodules. -/
def trans {B₁ : NearlyBimodule R A V} {B₂ : NearlyBimodule R A W} {B₃ : NearlyBimodule R A U}
    (e₁ : NearlyBimoduleEquiv B₁ B₂) (e₂ : NearlyBimoduleEquiv B₂ B₃) :
    NearlyBimoduleEquiv B₁ B₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_l _ _ := (by simp [e₁.map_l, e₂.map_l]); map_r _ _ := (by simp [e₁.map_r, e₂.map_r])
@[simp, grind =] theorem trans_toLinearEquiv {B₁ : NearlyBimodule R A V}
    {B₂ : NearlyBimodule R A W} {B₃ : NearlyBimodule R A U} (e₁ : NearlyBimoduleEquiv B₁ B₂)
    (e₂ : NearlyBimoduleEquiv B₂ B₃) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := rfl
end NearlyBimoduleEquiv
end BimoduleEquivDefs

section RegularBimodule
variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- `(leftMulOp R A, rightMulOp R A)` is a bimodule of `A` iff `A` is nearly associative. -/
theorem isNearlyBimodule_regular_iff :
    IsNearlyBimodule (leftMulOp R A) (rightMulOp R A) ↔ IsNearlyAssociative A :=
  ⟨fun h ↦ (isNearlyAssociative_iff_leftMulOp_comp_leftMulOp R A).mpr h.l_comp_l,
    fun _ ↦ ⟨IsNearlyAssociative.leftMulOp_comp_leftMulOp,
      IsNearlyAssociative.leftMulOp_comp_rightMulOp,
      IsNearlyAssociative.rightMulOp_comp_leftMulOp⟩⟩
/-- For any nearly associative `R`-algebra `A`, `(L, R, A)` is a bimodule of `A`. -/
theorem isNearlyBimodule_regular [IsNearlyAssociative A] :
    IsNearlyBimodule (leftMulOp R A) (rightMulOp R A) := (isNearlyBimodule_regular_iff R A).mpr ‹_›
/-- Bundled regular bimodule `(L, R, A)` of a nearly associative `R`-algebra `A`. -/
def NearlyBimodule.regular [IsNearlyAssociative A] : NearlyBimodule R A A :=
  ⟨leftMulOp R A, rightMulOp R A, isNearlyBimodule_regular R A⟩
@[simp, grind =] theorem NearlyBimodule.regular_l [IsNearlyAssociative A] :
    (NearlyBimodule.regular R A).l = leftMulOp R A := rfl
@[simp, grind =] theorem NearlyBimodule.regular_r [IsNearlyAssociative A] :
    (NearlyBimodule.regular R A).r = rightMulOp R A := rfl
end RegularBimodule

/-! ### 2. Semidirect product (split null extension) `A ⊕ V` and induced Lie algebra -/

/-- Carrier of the split null extension `A ⊕ V` with product
`(x, u) * (y, v) = (x * y, l x v + r y u)`. -/
@[ext]
structure NearlySemidirect {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid V] [Module R V] (l r : A →ₗ[R] Module.End R V) where
  /-- Algebra component in `A`. -/
  fst : A
  /-- Module component in `V`. -/
  snd : V

namespace NearlySemidirect
section Ring
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V] {l r : A →ₗ[R] Module.End R V}

/-- Zero element `(0, 0)` of `NearlySemidirect l r`. -/
instance instZero : Zero (NearlySemidirect l r) := ⟨⟨0, 0⟩⟩
/-- Componentwise addition on `NearlySemidirect l r`. -/
instance instAdd : Add (NearlySemidirect l r) := ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩
/-- Componentwise negation on `NearlySemidirect l r`. -/
instance instNeg : Neg (NearlySemidirect l r) := ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩
/-- Componentwise subtraction on `NearlySemidirect l r`. -/
instance instSub : Sub (NearlySemidirect l r) := ⟨fun p q ↦ ⟨p.fst - q.fst, p.snd - q.snd⟩⟩
/-- Componentwise scalar action on `NearlySemidirect l r`. -/
instance instSMul {M : Type*} [SMul M A] [SMul M V] : SMul M (NearlySemidirect l r) :=
  ⟨fun c p ↦ ⟨c • p.fst, c • p.snd⟩⟩
/-- Split null extension multiplication `(x, u) * (y, v) = (x * y, l x v + r y u)`. -/
instance instMul : Mul (NearlySemidirect l r) :=
  ⟨fun p q ↦ ⟨p.fst * q.fst, l p.fst q.snd + r q.fst p.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : NearlySemidirect l r).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : NearlySemidirect l r).snd = 0 := rfl
@[simp, grind =] theorem add_fst (p q : NearlySemidirect l r) : (p + q).fst = p.fst + q.fst := rfl
@[simp, grind =] theorem add_snd (p q : NearlySemidirect l r) : (p + q).snd = p.snd + q.snd := rfl
@[simp, grind =] theorem neg_fst (p : NearlySemidirect l r) : (-p).fst = -p.fst := rfl
@[simp, grind =] theorem neg_snd (p : NearlySemidirect l r) : (-p).snd = -p.snd := rfl
@[simp, grind =] theorem sub_fst (p q : NearlySemidirect l r) : (p - q).fst = p.fst - q.fst := rfl
@[simp, grind =] theorem sub_snd (p q : NearlySemidirect l r) : (p - q).snd = p.snd - q.snd := rfl
@[simp, grind =] theorem smul_fst {M : Type*} [SMul M A] [SMul M V] (c : M)
    (p : NearlySemidirect l r) : (c • p).fst = c • p.fst := rfl
@[simp, grind =] theorem smul_snd {M : Type*} [SMul M A] [SMul M V] (c : M)
    (p : NearlySemidirect l r) : (c • p).snd = c • p.snd := rfl
@[simp, grind =] theorem mul_fst (p q : NearlySemidirect l r) : (p * q).fst = p.fst * q.fst := rfl
@[simp, grind =] theorem mul_snd (p q : NearlySemidirect l r) :
    (p * q).snd = l p.fst q.snd + r q.fst p.snd := rfl

/-- Non-unital non-associative ring structure on `NearlySemidirect l r`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (NearlySemidirect l r) where
  add_assoc _ _ _ := (by ext <;> exact add_assoc _ _ _)
  zero_add _ := (by ext <;> exact zero_add _); add_zero _ := (by ext <;> exact add_zero _)
  nsmul n p := ⟨n • p.fst, n • p.snd⟩; nsmul_zero _ := (by ext <;> exact zero_nsmul _)
  nsmul_succ _ _ := (by ext <;> exact succ_nsmul _ _)
  zsmul z p := ⟨z • p.fst, z • p.snd⟩; zsmul_zero' _ := (by ext <;> exact zero_zsmul _)
  zsmul_succ' _ _ := (by ext <;> exact SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := (by ext <;> exact SubNegMonoid.zsmul_neg' _ _)
  add_comm _ _ := (by ext <;> exact add_comm _ _)
  neg_add_cancel _ := (by ext <;> exact neg_add_cancel _)
  sub_eq_add_neg _ _ := (by ext <;> exact sub_eq_add_neg _ _)
  left_distrib p q s := (by
    ext; · exact left_distrib p.fst q.fst s.fst
    · simp only [mul_snd, add_fst, add_snd, map_add, LinearMap.add_apply]; abel)
  right_distrib p q s := (by
    ext; · exact right_distrib p.fst q.fst s.fst
    · simp only [mul_snd, add_fst, add_snd, map_add, LinearMap.add_apply]; abel)
  zero_mul _ := (by ext <;> simp); mul_zero _ := (by ext <;> simp)

/-- Componentwise `R`-module structure on `NearlySemidirect l r`. -/
instance instModule : Module R (NearlySemidirect l r) where
  one_smul _ := (by ext <;> exact one_smul _ _); mul_smul _ _ _ := (by ext <;> exact mul_smul _ _ _)
  smul_zero _ := (by ext <;> exact smul_zero _); smul_add _ _ _ := (by ext <;> exact smul_add _ _ _)
  add_smul _ _ _ := (by ext <;> exact add_smul _ _ _)
  zero_smul _ := (by ext <;> exact zero_smul _ _)

/-- Left scalar-multiplication compatibility on `NearlySemidirect l r`. -/
instance instIsScalarTower [IsScalarTower R A A] :
    IsScalarTower R (NearlySemidirect l r) (NearlySemidirect l r) where
  smul_assoc c p q := (by
    ext
    · exact smul_mul_assoc c p.fst q.fst
    · simp [smul_add])

/-- Right scalar-multiplication compatibility on `NearlySemidirect l r`. -/
instance instSMulCommClass [SMulCommClass R A A] :
    SMulCommClass R (NearlySemidirect l r) (NearlySemidirect l r) where
  smul_comm c p q := (by
    ext
    · exact (mul_smul_comm c p.fst q.fst).symm
    · simp [smul_add])
end Ring
end NearlySemidirect

section SemidirectTheorems
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V] {l r : A →ₗ[R] Module.End R V}

/-- `NearlySemidirect l r` is nearly associative iff `A` is nearly associative and `(l, r)` is a
bimodule of `A`. -/
theorem isNearlyAssociative_nearlySemidirect_iff_full :
    IsNearlyAssociative (NearlySemidirect l r) ↔ IsNearlyAssociative A ∧ IsNearlyBimodule l r := by
  refine ⟨fun h ↦ ⟨⟨fun x y z ↦ congrArg NearlySemidirect.fst
      (h.nearly_assoc ⟨x, 0⟩ ⟨y, 0⟩ ⟨z, 0⟩)⟩,
      (isNearlyBimodule_iff_apply l r).mpr ⟨fun x y w ↦ ?_, fun x y v ↦ ?_, fun x y u ↦ ?_⟩⟩,
    fun ⟨hA, hB⟩ ↦ ⟨fun p q s ↦ ?_⟩⟩
  · simpa using congrArg NearlySemidirect.snd (h.nearly_assoc ⟨x, 0⟩ ⟨y, 0⟩ ⟨0, w⟩)
  · simpa using congrArg NearlySemidirect.snd (h.nearly_assoc ⟨x, 0⟩ ⟨0, v⟩ ⟨y, 0⟩)
  · simpa using (congrArg NearlySemidirect.snd (h.nearly_assoc ⟨0, u⟩ ⟨x, 0⟩ ⟨y, 0⟩)).symm
  · ext
    · exact hA.nearly_assoc p.fst q.fst s.fst
    · simp only [NearlySemidirect.mul_fst, NearlySemidirect.mul_snd, map_add,
        hB.l_apply_l_apply, hB.l_apply_r_apply, hB.r_apply_l_apply]; abel

/-- For nearly associative `A`, `NearlySemidirect l r` is nearly associative iff `(l, r)` is a
bimodule of `A`. -/
theorem isNearlyAssociative_nearlySemidirect_iff [IsNearlyAssociative A] :
    IsNearlyAssociative (NearlySemidirect l r) ↔ IsNearlyBimodule l r :=
  isNearlyAssociative_nearlySemidirect_iff_full.trans (and_iff_right ‹_›)

/-- If `(l, r, V)` is a bimodule of nearly associative `A`, `NearlySemidirect l r` is nearly
associative. -/
theorem IsNearlyBimodule.isNearlyAssociative_nearlySemidirect [IsNearlyAssociative A]
    (h : IsNearlyBimodule l r) : IsNearlyAssociative (NearlySemidirect l r) :=
  isNearlyAssociative_nearlySemidirect_iff.mpr h

/-- For any bundled bimodule `B` of a nearly associative `R`-algebra `A`, the split null extension
`NearlySemidirect B.l B.r` is nearly associative. -/
instance NearlyBimodule.instIsNearlyAssociativeSemidirect [IsNearlyAssociative A]
    (B : NearlyBimodule R A V) : IsNearlyAssociative (NearlySemidirect B.l B.r) :=
  B.isNearlyBimodule.isNearlyAssociative_nearlySemidirect

/-- Commutator Lie bracket formula on `UnderlyingLie (NearlySemidirect l r)`. -/
theorem nearlySemidirect_lie_bracket (l r : A →ₗ[R] Module.End R V) (x y : A) (u v : V) :
    (⁅UnderlyingLie.ofAlg (NearlySemidirect.mk (l := l) (r := r) x u),
      UnderlyingLie.ofAlg (NearlySemidirect.mk (l := l) (r := r) y v)⁆).val =
      NearlySemidirect.mk (l := l) (r := r) (x * y - y * x)
        ((l x - r x) v - (l y - r y) u) := by
  ext; · rfl
  · simp only [UnderlyingLie.bracket_val, NearlySemidirect.sub_snd, NearlySemidirect.mul_snd,
      LinearMap.sub_apply]; abel

/-- Induced `LieAlgebra R` structure on `UnderlyingLie (NearlySemidirect l r)` for a bimodule. -/
@[instance_reducible]
def IsNearlyBimodule.nearlySemidirectLieAlgebra [IsScalarTower R A A] [SMulCommClass R A A]
    [IsNearlyAssociative A] (h : IsNearlyBimodule l r) :
    let _ : IsNearlyAssociative (NearlySemidirect l r) := h.isNearlyAssociative_nearlySemidirect
    LieAlgebra R (UnderlyingLie (NearlySemidirect l r)) :=
  let _ : IsNearlyAssociative (NearlySemidirect l r) := h.isNearlyAssociative_nearlySemidirect
  inferInstance
end SemidirectTheorems

/-! ### 3. Lie algebra representations and the representation `l - r` of `𝒢(A)` -/

section LieRep
variable {R G V : Type*} [CommRing R] [LieRing G] [LieAlgebra R G] [AddCommGroup V] [Module R V]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- `ρ : G →ₗ[R] Module.End R V` is a Lie algebra representation if
`ρ ⁅x, y⁆ = (ρ x).comp (ρ y) - (ρ y).comp (ρ x)` for all `x, y : G`. -/
def IsLieAlgebraRep (ρ : G →ₗ[R] Module.End R V) : Prop :=
  ∀ x y : G, ρ ⁅x, y⁆ = (ρ x).comp (ρ y) - (ρ y).comp (ρ x)
/-- Definitional unfolding of `IsLieAlgebraRep`. -/
theorem isLieAlgebraRep_def (ρ : G →ₗ[R] Module.End R V) :
    IsLieAlgebraRep ρ = ∀ x y : G, ρ ⁅x, y⁆ = (ρ x).comp (ρ y) - (ρ y).comp (ρ x) := rfl
@[simp, grind =] theorem isLieAlgebraRep_iff (ρ : G →ₗ[R] Module.End R V) :
    IsLieAlgebraRep ρ ↔ ∀ x y : G, ρ ⁅x, y⁆ = (ρ x).comp (ρ y) - (ρ y).comp (ρ x) := Iff.rfl
/-- Pointwise characterization of `IsLieAlgebraRep`. -/
theorem isLieAlgebraRep_iff_apply (ρ : G →ₗ[R] Module.End R V) :
    IsLieAlgebraRep ρ ↔ ∀ (x y : G) (v : V), ρ ⁅x, y⁆ v = ρ x (ρ y v) - ρ y (ρ x v) := by
  simp only [isLieAlgebraRep_iff, LinearMap.ext_iff, LinearMap.sub_apply, LinearMap.comp_apply]
/-- Equivalence between `IsLieAlgebraRep ρ` and commutator bracket preservation on `End R V`. -/
theorem isLieAlgebraRep_iff_map_lie (ρ : G →ₗ[R] Module.End R V) :
    IsLieAlgebraRep ρ ↔ ∀ x y : G, ρ ⁅x, y⁆ = ⁅ρ x, ρ y⁆ := Iff.rfl
/-- Bundle a Lie algebra representation `ρ` as a `LieHom` `G →ₗ⁅R⁆ Module.End R V`. -/
def IsLieAlgebraRep.toLieHom {ρ : G →ₗ[R] Module.End R V} (h : IsLieAlgebraRep ρ) :
    G →ₗ⁅R⁆ Module.End R V := { ρ with map_lie' := fun {x y} ↦ h x y }
@[simp, grind =] theorem IsLieAlgebraRep.toLieHom_apply {ρ : G →ₗ[R] Module.End R V}
    (h : IsLieAlgebraRep ρ) (x : G) : h.toLieHom x = ρ x := rfl
/-- The underlying linear map of any `φ : G →ₗ⁅R⁆ Module.End R V` satisfies `IsLieAlgebraRep`. -/
theorem LieHom.isLieAlgebraRep (φ : G →ₗ⁅R⁆ Module.End R V) : IsLieAlgebraRep φ.toLinearMap :=
  fun x y ↦ φ.map_lie x y
end LieRep

section BimoduleLieRep
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Linear map `UnderlyingLie A →ₗ[R] Module.End R V` sending `x` to `l x - r x`. -/
def nearlyBimoduleSubLinearMap (l r : A →ₗ[R] Module.End R V) :
    UnderlyingLie A →ₗ[R] Module.End R V :=
  (l - r).comp (UnderlyingLie.toLinearEquiv R A).symm.toLinearMap
@[simp, grind =] theorem nearlyBimoduleSubLinearMap_apply (l r : A →ₗ[R] Module.End R V)
    (x : UnderlyingLie A) : nearlyBimoduleSubLinearMap l r x = l x.val - r x.val := rfl

/-- For any bimodule `(l, r, V)` of a nearly associative `R`-algebra `A` (of arbitrary dimension),
`x ↦ l x - r x` is a Lie algebra representation of `UnderlyingLie A` on `V`. -/
theorem IsNearlyBimodule.isLieAlgebraRep_sub [IsScalarTower R A A] [SMulCommClass R A A]
    [IsNearlyAssociative A] {l r : A →ₗ[R] Module.End R V} (h : IsNearlyBimodule l r) :
    IsLieAlgebraRep (nearlyBimoduleSubLinearMap l r) := by
  intro x y; ext v
  simp only [nearlyBimoduleSubLinearMap_apply, UnderlyingLie.bracket_val, map_sub,
    LinearMap.sub_apply, LinearMap.comp_apply,
    h.l_apply_l_apply x.val y.val v, h.l_apply_l_apply y.val x.val v,
    h.l_apply_r_apply x.val y.val v, h.l_apply_r_apply y.val x.val v,
    h.r_apply_l_apply x.val y.val v, h.r_apply_l_apply y.val x.val v]; abel

/-- Bundled `LieHom` `UnderlyingLie A →ₗ⁅R⁆ Module.End R V` sending `x` to `l x - r x`. -/
def IsNearlyBimodule.subLieHom [IsScalarTower R A A] [SMulCommClass R A A] [IsNearlyAssociative A]
    {l r : A →ₗ[R] Module.End R V} (h : IsNearlyBimodule l r) :
    UnderlyingLie A →ₗ⁅R⁆ Module.End R V := h.isLieAlgebraRep_sub.toLieHom
@[simp, grind =] theorem IsNearlyBimodule.subLieHom_apply [IsScalarTower R A A]
    [SMulCommClass R A A] [IsNearlyAssociative A] {l r : A →ₗ[R] Module.End R V}
    (h : IsNearlyBimodule l r) (x : UnderlyingLie A) : h.subLieHom x = l x.val - r x.val := rfl
end BimoduleLieRep

/-! ### 4. Dual linear maps, dual bimodule characterizations, and counterexamples -/

section DualAct
variable {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid V] [Module R V]

/-- Dual linear action `ρ* : A →ₗ[R] Module.End R (Module.Dual R V)` given by
`(dualAct ρ x u*) v = u* (ρ x v)`. -/
def dualAct (ρ : A →ₗ[R] Module.End R V) : A →ₗ[R] Module.End R (Module.Dual R V) :=
  (Module.Dual.transpose (R := R) (M := V) (M' := V)).comp ρ

/-- Definitional unfolding of `dualAct`. -/
theorem dualAct_def (ρ : A →ₗ[R] Module.End R V) :
    dualAct ρ = (Module.Dual.transpose (R := R) (M := V) (M' := V)).comp ρ := rfl

@[simp, grind =] theorem dualAct_apply_eq_dualMap (ρ : A →ₗ[R] Module.End R V) (x : A) :
    dualAct ρ x = (ρ x).dualMap := rfl
@[simp, grind =] theorem dualAct_apply (ρ : A →ₗ[R] Module.End R V) (x : A)
    (uStar : Module.Dual R V) (v : V) : dualAct ρ x uStar v = uStar (ρ x v) := rfl

/-- Composition of dual action operators reverses order. -/
theorem dualAct_comp_dualAct (ρ₁ ρ₂ : A →ₗ[R] Module.End R V) (x y : A) :
    (dualAct ρ₁ x).comp (dualAct ρ₂ y) = ((ρ₂ y).comp (ρ₁ x)).dualMap := rfl

end DualAct

section DualBimodule
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommGroup V] [Module R V]

private theorem dualMap_inj_of_projective [Module.Projective R V] {f g : Module.End R V}
    (h : f.dualMap = g.dualMap) : f = g := by
  ext v; rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff R]; intro φ
  simpa [sub_eq_zero] using DFunLike.congr_fun (DFunLike.congr_fun h φ) v

/-- If `(l, r, V)` is a bimodule of `A` and `l(x)` commutes with `r(y)` for all `x, y`, then
`(dualAct l, dualAct r)` is a bimodule of `A`. -/
theorem IsNearlyBimodule.dual_left_right {l r : A →ₗ[R] Module.End R V}
    (h : IsNearlyBimodule l r) (hcomm : ∀ x y : A, (l x).comp (r y) = (r y).comp (l x)) :
    IsNearlyBimodule (dualAct l) (dualAct r) := by
  rw [isNearlyBimodule_iff_apply]
  refine ⟨fun x y uStar ↦ ?_, fun x y uStar ↦ ?_, fun x y uStar ↦ ?_⟩
  · ext v; simpa [dualAct_apply] using congrArg uStar (h.l_apply_l_apply y x v)
  · ext v; have hc := DFunLike.congr_fun (hcomm x y) v; simp only [LinearMap.comp_apply] at hc
    simp only [dualAct_apply, ← hc, h.l_apply_r_apply x y v]
  · ext v; have hc := DFunLike.congr_fun (hcomm y x) v; simp only [LinearMap.comp_apply] at hc
    simp only [dualAct_apply, hc, h.r_apply_l_apply x y v]

/-- Sharp dual-bimodule criterion on a projective `R`-module `V`: for any bimodule `(l, r, V)`,
`IsNearlyBimodule (dualAct l) (dualAct r)` holds iff `(l x).comp (r y) = (r y).comp (l x)`. -/
theorem isNearlyBimodule_dual_left_right_iff [Module.Projective R V]
    {l r : A →ₗ[R] Module.End R V} (h : IsNearlyBimodule l r) :
    IsNearlyBimodule (dualAct l) (dualAct r) ↔
      ∀ x y : A, (l x).comp (r y) = (r y).comp (l x) := by
  refine ⟨fun hd x y ↦ dualMap_inj_of_projective (R := R) ?_, h.dual_left_right⟩
  have h2 := hd.l_comp_r x y
  rw [dualAct_comp_dualAct, dualAct_apply_eq_dualMap, ← h.l_comp_r x y] at h2; exact h2.symm

/-- If `(l, r, V)` is a bimodule of `A` with `(l y).comp (r x) = r (y * x)` and
`(r y).comp (l x) = l (x * y)`, then `(dualAct r, dualAct l)` is a bimodule of `A`. -/
theorem IsNearlyBimodule.dual_right_left {l r : A →ₗ[R] Module.End R V} (h : IsNearlyBimodule l r)
    (hlr : ∀ x y : A, (l y).comp (r x) = r (y * x) ∧ (r y).comp (l x) = l (x * y)) :
    IsNearlyBimodule (dualAct r) (dualAct l) :=
  (isNearlyBimodule_iff _ _).mpr
    ⟨fun x y ↦ by rw [dualAct_comp_dualAct, dualAct_comp_dualAct, ← h.l_comp_l x y],
      fun x y ↦ by rw [dualAct_comp_dualAct, dualAct_apply_eq_dualMap, (hlr x y).1],
      fun x y ↦ by rw [dualAct_comp_dualAct, dualAct_apply_eq_dualMap, (hlr x y).2]⟩

/-- Sharp characterization of when `(dualAct r, dualAct l)` is a bimodule on projective `V`. -/
theorem isNearlyBimodule_dual_right_left_iff [Module.Projective R V]
    {l r : A →ₗ[R] Module.End R V} (h : IsNearlyBimodule l r) :
    IsNearlyBimodule (dualAct r) (dualAct l) ↔
      ∀ x y : A, (l y).comp (r x) = r (y * x) ∧ (r y).comp (l x) = l (x * y) :=
  ⟨fun hd x y ↦ ⟨dualMap_inj_of_projective (R := R) (hd.l_comp_r x y),
    dualMap_inj_of_projective (R := R) (hd.r_comp_l x y)⟩, h.dual_right_left⟩
end DualBimodule

section CoadjointBimodule
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [IsNearlyAssociative A]

/-- `(L*, R*)` is a bimodule of a projective nearly associative `R`-algebra `A` iff `L` and `R`
commute. -/
theorem isNearlyBimodule_dual_regular_iff [Module.Projective R A] :
    IsNearlyBimodule (dualAct (leftMulOp R A)) (dualAct (rightMulOp R A)) ↔
      ∀ x y : A, (leftMulOp R A x).comp (rightMulOp R A y) =
        (rightMulOp R A y).comp (leftMulOp R A x) :=
  isNearlyBimodule_dual_left_right_iff (isNearlyBimodule_regular R A)

/-- If `(x * y) * z = (x * z) * y` holds identically in `A`, `(R*, L*, A*)` is a bimodule of `A`. -/
theorem isNearlyBimodule_coadjoint_of_right_comm
    (hrc : ∀ x y z : A, (x * y) * z = (x * z) * y) :
    IsNearlyBimodule (dualAct (rightMulOp R A)) (dualAct (leftMulOp R A)) := by
  refine (isNearlyBimodule_regular R A).dual_right_left fun x y ↦ ⟨?_, ?_⟩
  · ext z; simp only [LinearMap.comp_apply, leftMulOp_apply, rightMulOp_apply,
      IsNearlyAssociative.mul_mul y z x, IsNearlyAssociative.mul_mul z y x, hrc x y z]
  · ext z; simp only [LinearMap.comp_apply, leftMulOp_apply, rightMulOp_apply, hrc x z y]

/-- On projective nearly associative `A`, `(R*, L*, A*)` is a bimodule iff
`(x * y) * z = (x * z) * y` for all `x, y, z : A`. -/
theorem isNearlyBimodule_coadjoint_iff [Module.Projective R A] :
    IsNearlyBimodule (dualAct (rightMulOp R A)) (dualAct (leftMulOp R A)) ↔
      ∀ x y z : A, (x * y) * z = (x * z) * y := by
  refine ⟨fun hd x y z ↦ ?_, isNearlyBimodule_coadjoint_of_right_comm⟩
  have h := ((isNearlyBimodule_dual_right_left_iff (isNearlyBimodule_regular R A)).mp hd x z).2
  simpa [LinearMap.comp_apply] using DFunLike.congr_fun h y

/-- For every commutative nearly associative `R`-algebra `A`, `(R*, L*, A*)` is a bimodule. -/
theorem isNearlyBimodule_coadjoint_of_mul_comm (hcomm : ∀ x y : A, x * y = y * x) :
    IsNearlyBimodule (dualAct (rightMulOp R A)) (dualAct (leftMulOp R A)) :=
  isNearlyBimodule_coadjoint_of_right_comm fun x y z ↦ by
    have hassoc := IsNearlyAssociative.mul_assoc_of_mul_comm hcomm
    rw [hassoc x y z, hcomm y z, ← hassoc x z y]

/-- Bundled coadjoint bimodule `(R*, L*, A*)` when `(x * y) * z = (x * z) * y`. -/
def NearlyBimodule.coadjoint (hrc : ∀ x y z : A, (x * y) * z = (x * z) * y) :
    NearlyBimodule R A (Module.Dual R A) :=
  ⟨dualAct (rightMulOp R A), dualAct (leftMulOp R A), isNearlyBimodule_coadjoint_of_right_comm hrc⟩

end CoadjointBimodule

/-! #### Bilinear algebra carrier and counterexamples for dual bimodule equivalences -/

/-- Non-unital `R`-algebra carrier on an `R`-module `V` induced by an `R`-bilinear multiplication
`μ : V →ₗ[R] V →ₗ[R] V`, avoiding `AddCommGroup` and `Module R` diamonds on `V`. -/
@[ext]
structure BilinAlg {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (μ : V →ₗ[R] V →ₗ[R] V) where
  /-- Underlying vector in `V`. -/
  val : V

namespace BilinAlg
section Ring
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {μ : V →ₗ[R] V →ₗ[R] V}

/-- Zero element of `BilinAlg μ`. -/
instance instZero : Zero (BilinAlg μ) := ⟨⟨0⟩⟩
/-- Addition on `BilinAlg μ` inherited from `V`. -/
instance instAdd : Add (BilinAlg μ) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
/-- Negation on `BilinAlg μ` inherited from `V`. -/
instance instNeg : Neg (BilinAlg μ) := ⟨fun a ↦ ⟨-a.val⟩⟩
/-- Subtraction on `BilinAlg μ` inherited from `V`. -/
instance instSub : Sub (BilinAlg μ) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
/-- Scalar action on `BilinAlg μ` inherited from `V`. -/
instance instSMul {M : Type*} [SMul M V] : SMul M (BilinAlg μ) := ⟨fun c a ↦ ⟨c • a.val⟩⟩
/-- Multiplication on `BilinAlg μ` given by the bilinear map `μ`. -/
instance instMul : Mul (BilinAlg μ) := ⟨fun a b ↦ ⟨μ a.val b.val⟩⟩
@[simp, grind =] theorem zero_val : (0 : BilinAlg μ).val = 0 := rfl
@[simp, grind =] theorem add_val (a b : BilinAlg μ) : (a + b).val = a.val + b.val := rfl
@[simp, grind =] theorem neg_val (a : BilinAlg μ) : (-a).val = -a.val := rfl
@[simp, grind =] theorem sub_val (a b : BilinAlg μ) : (a - b).val = a.val - b.val := rfl
@[simp, grind =] theorem smul_val {M : Type*} [SMul M V] (c : M) (a : BilinAlg μ) :
    (c • a).val = c • a.val := rfl
@[simp, grind =] theorem mul_val (a b : BilinAlg μ) : (a * b).val = μ a.val b.val := rfl

/-- Non-unital non-associative ring structure on `BilinAlg μ`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (BilinAlg μ) where
  add_assoc _ _ _ := (by apply BilinAlg.ext; exact add_assoc _ _ _)
  zero_add _ := (by apply BilinAlg.ext; exact zero_add _)
  add_zero _ := (by apply BilinAlg.ext; exact add_zero _)
  nsmul n a := ⟨n • a.val⟩; nsmul_zero _ := (by apply BilinAlg.ext; exact zero_nsmul _)
  nsmul_succ _ _ := (by apply BilinAlg.ext; exact succ_nsmul _ _)
  zsmul z a := ⟨z • a.val⟩; zsmul_zero' _ := (by apply BilinAlg.ext; exact zero_zsmul _)
  zsmul_succ' _ _ := (by apply BilinAlg.ext; exact SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := (by apply BilinAlg.ext; exact SubNegMonoid.zsmul_neg' _ _)
  add_comm _ _ := (by apply BilinAlg.ext; exact add_comm _ _)
  neg_add_cancel _ := (by apply BilinAlg.ext; exact neg_add_cancel _)
  sub_eq_add_neg _ _ := (by apply BilinAlg.ext; exact sub_eq_add_neg _ _)
  left_distrib _ _ _ := (by apply BilinAlg.ext; simp)
  right_distrib _ _ _ := (by apply BilinAlg.ext; simp)
  zero_mul _ := (by apply BilinAlg.ext; simp); mul_zero _ := (by apply BilinAlg.ext; simp)

/-- `R`-module structure on `BilinAlg μ` inherited from `V`. -/
instance instModule : Module R (BilinAlg μ) where
  one_smul _ := (by apply BilinAlg.ext; exact one_smul R _)
  mul_smul _ _ _ := (by apply BilinAlg.ext; exact mul_smul _ _ _)
  smul_zero _ := (by apply BilinAlg.ext; exact smul_zero _)
  smul_add _ _ _ := (by apply BilinAlg.ext; exact smul_add _ _ _)
  add_smul _ _ _ := (by apply BilinAlg.ext; exact add_smul _ _ _)
  zero_smul _ := (by apply BilinAlg.ext; exact zero_smul R _)

/-- Left scalar-multiplication compatibility on `BilinAlg μ`. -/
instance instIsScalarTower : IsScalarTower R (BilinAlg μ) (BilinAlg μ) where
  smul_assoc _ _ _ := (by apply BilinAlg.ext; simp)
/-- Right scalar-multiplication compatibility on `BilinAlg μ`. -/
instance instSMulCommClass : SMulCommClass R (BilinAlg μ) (BilinAlg μ) where
  smul_comm _ _ _ := (by apply BilinAlg.ext; simp)

/-- Canonical `R`-linear equivalence between `BilinAlg μ` and `V`. -/
def toLinearEquiv (μ : V →ₗ[R] V →ₗ[R] V) : BilinAlg μ ≃ₗ[R] V :=
  { toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem toLinearEquiv_apply (a : BilinAlg μ) : toLinearEquiv μ a = a.val := rfl
@[simp, grind =] theorem toLinearEquiv_symm_apply (v : V) : (toLinearEquiv μ).symm v = ⟨v⟩ := rfl
/-- Reflexivity of `BilinAlg μ` over `R` when the underlying module `V` is reflexive. -/
instance instIsReflexive [Module.IsReflexive R V] : Module.IsReflexive R (BilinAlg μ) :=
  Module.equiv (toLinearEquiv μ).symm

/-- `BilinAlg μ` is nearly associative iff `μ` satisfies `IsNearlyAssociativeBilin`. -/
theorem isNearlyAssociative_iff_bilin :
    IsNearlyAssociative (BilinAlg μ) ↔ IsNearlyAssociativeBilin μ := by
  simp only [isNearlyAssociative_iff, isNearlyAssociativeBilin_iff, BilinAlg.ext_iff, mul_val]
  exact ⟨fun h a b c ↦ h ⟨a⟩ ⟨b⟩ ⟨c⟩, fun h a b c ↦ h a.val b.val c.val⟩
end Ring
end BilinAlg

/-- Bilinear multiplication `e₀ * e₁ = e₂` (`A³ = 0`) on `Fin 3 → R`. -/
def heisenbergBilin (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R (fun u v ↦ ![0, 0, u 0 * v 1])
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); ring)
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); ring)
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); ring)
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); ring)

/-- Three-dimensional Heisenberg-type algebra over `R` with `e₀ * e₁ = e₂` (`A³ = 0`). -/
abbrev HeisenbergThreeAlg (R : Type*) [CommRing R] := BilinAlg (heisenbergBilin R)

namespace HeisenbergThreeAlg
section CommRing
variable (R : Type*) [CommRing R]

/-- `HeisenbergThreeAlg R` is nearly associative over any commutative ring `R`. -/
instance instIsNearlyAssociative : IsNearlyAssociative (HeisenbergThreeAlg R) where
  nearly_assoc _ _ _ := (by apply BilinAlg.ext; ext i; fin_cases i <;> simp [heisenbergBilin])

/-- Left action `l : HeisenbergThreeAlg R →ₗ[R] Module.End R (Fin 4 → R)`. -/
def leftActFour : HeisenbergThreeAlg R →ₗ[R] Module.End R (Fin 4 → R) where
  toFun x :=
    { toFun := fun v ↦ ![x.val 1 * v 1 + x.val 2 * v 3, 0, x.val 1 * v 3, 0]
      map_add' := fun _ _ ↦ (by ext i; (fin_cases i <;> simp); all_goals ring)
      map_smul' := fun _ _ ↦ (by ext i; (fin_cases i <;> simp); all_goals ring) }
  map_add' _ _ := (by ext v i; (fin_cases i <;> simp); all_goals ring)
  map_smul' _ _ := (by ext v i; (fin_cases i <;> simp); all_goals ring)

/-- Right action `r : HeisenbergThreeAlg R →ₗ[R] Module.End R (Fin 4 → R)`. -/
def rightActFour : HeisenbergThreeAlg R →ₗ[R] Module.End R (Fin 4 → R) where
  toFun x :=
    { toFun := fun v ↦ ![x.val 0 * v 2 + x.val 2 * v 3, x.val 0 * v 3, 0, 0]
      map_add' := fun _ _ ↦ (by ext i; (fin_cases i <;> simp); all_goals ring)
      map_smul' := fun _ _ ↦ (by ext i; (fin_cases i <;> simp); all_goals ring) }
  map_add' _ _ := (by ext v i; (fin_cases i <;> simp); all_goals ring)
  map_smul' _ _ := (by ext v i; (fin_cases i <;> simp); all_goals ring)

@[simp, grind =] theorem leftActFour_apply (x : HeisenbergThreeAlg R) (v : Fin 4 → R) :
    leftActFour R x v = ![x.val 1 * v 1 + x.val 2 * v 3, 0, x.val 1 * v 3, 0] := rfl
@[simp, grind =] theorem rightActFour_apply (x : HeisenbergThreeAlg R) (v : Fin 4 → R) :
    rightActFour R x v = ![x.val 0 * v 2 + x.val 2 * v 3, x.val 0 * v 3, 0, 0] := rfl

/-- `(leftActFour R, rightActFour R)` is a bimodule of `HeisenbergThreeAlg R` on `Fin 4 → R`. -/
theorem isNearlyBimodule_actFour : IsNearlyBimodule (leftActFour R) (rightActFour R) := by
  rw [isNearlyBimodule_iff_apply]
  refine ⟨fun x y v ↦ ?_, fun x y v ↦ ?_, fun x y v ↦ ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; (fin_cases i <;> simp [heisenbergBilin]); ring
  · ext i; (fin_cases i <;> simp [heisenbergBilin]); ring

/-- Every `leftActFour R x` commutes with every `rightActFour R y` on `Fin 4 → R`. -/
theorem leftActFour_comp_rightActFour_comm (x y : HeisenbergThreeAlg R) :
    (leftActFour R x).comp (rightActFour R y) = (rightActFour R y).comp (leftActFour R x) := by
  ext v i; (fin_cases i <;> simp); ring
end CommRing
end HeisenbergThreeAlg

private theorem HeisenbergThreeAlg.not_dual_rl {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsNearlyBimodule (dualAct (HeisenbergThreeAlg.rightActFour R))
      (dualAct (HeisenbergThreeAlg.leftActFour R)) := fun hd ↦ by
  have hbad := DFunLike.congr_fun (DFunLike.congr_fun
    (hd.l_comp_r ⟨(![1, 0, 0] : Fin 3 → R)⟩ ⟨(![0, 1, 0] : Fin 3 → R)⟩)
    (LinearMap.proj 0)) (![0, 0, 0, 1] : Fin 4 → R)
  rw [LinearMap.comp_apply, dualAct_apply, dualAct_apply, dualAct_apply, LinearMap.proj_apply,
    LinearMap.proj_apply, HeisenbergThreeAlg.rightActFour_apply,
    HeisenbergThreeAlg.leftActFour_apply, HeisenbergThreeAlg.rightActFour_apply,
    BilinAlg.mul_val] at hbad
  simp [heisenbergBilin, Fin.isValue] at hbad

/-- Over any field `K`, `HeisenbergThreeAlg K` (dimension `3`) acting on
`Fin 4 → K` (dimension `4`) satisfies `l(x) ∘ r(y) = r(y) ∘ l(x)` and
`IsNearlyBimodule (dualAct l) (dualAct r)`, yet `IsNearlyBimodule (dualAct r) (dualAct l)` fails. -/
theorem exists_dual_bimodule_counterexample (K : Type*) [Field K] :
    Module.finrank K (HeisenbergThreeAlg K) = 3 ∧
      Module.finrank K (Fin 4 → K) = 4 ∧
      IsNearlyBimodule (HeisenbergThreeAlg.leftActFour K) (HeisenbergThreeAlg.rightActFour K) ∧
      (∀ x y : HeisenbergThreeAlg K,
        (HeisenbergThreeAlg.leftActFour K x).comp (HeisenbergThreeAlg.rightActFour K y) =
          (HeisenbergThreeAlg.rightActFour K y).comp (HeisenbergThreeAlg.leftActFour K x)) ∧
      IsNearlyBimodule (dualAct (HeisenbergThreeAlg.leftActFour K))
        (dualAct (HeisenbergThreeAlg.rightActFour K)) ∧
      ¬ IsNearlyBimodule (dualAct (HeisenbergThreeAlg.rightActFour K))
        (dualAct (HeisenbergThreeAlg.leftActFour K)) := by
  have hfinA : Module.finrank K (HeisenbergThreeAlg K) = 3 := by
    rw [LinearEquiv.finrank_eq (BilinAlg.toLinearEquiv (heisenbergBilin K)),
      Module.finrank_pi, Fintype.card_fin]
  have hfinV : Module.finrank K (Fin 4 → K) = 4 := by rw [Module.finrank_pi, Fintype.card_fin]
  have hB := HeisenbergThreeAlg.isNearlyBimodule_actFour K
  have hC := HeisenbergThreeAlg.leftActFour_comp_rightActFour_comm K
  exact ⟨hfinA, hfinV, hB, hC, hB.dual_left_right hC, HeisenbergThreeAlg.not_dual_rl⟩

/-- Exterior wedge bilinear multiplication on `Fin 7 → R` for the augmentation ideal `Λ⁺(R³)`. -/
def exteriorAugBilin (R : Type*) [CommRing R] :
    (Fin 7 → R) →ₗ[R] (Fin 7 → R) →ₗ[R] (Fin 7 → R) :=
  LinearMap.mk₂ R
    (fun u v ↦ ![0, 0, 0,
      u 0 * v 1 - u 1 * v 0, u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2,
      u 0 * v 4 + u 1 * v 5 + u 2 * v 3 + u 3 * v 2 + u 4 * v 0 + u 5 * v 1])
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); all_goals ring)
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); all_goals ring)
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); all_goals ring)
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); all_goals ring)

/-- Seven-dimensional augmentation ideal `Λ⁺(R³)` of the exterior algebra on three generators. -/
abbrev ExteriorAugThreeAlg (R : Type*) [CommRing R] := BilinAlg (exteriorAugBilin R)

/-- `ExteriorAugThreeAlg R` is nearly associative over any commutative ring `R`. -/
instance ExteriorAugThreeAlg.instIsNearlyAssociative {R : Type*} [CommRing R] :
    IsNearlyAssociative (ExteriorAugThreeAlg R) where
  nearly_assoc _ _ _ := (by
    apply BilinAlg.ext; ext i; (fin_cases i <;> simp [exteriorAugBilin]); ring)

private theorem ExteriorAugThreeAlg.mul_assoc {R : Type*} [CommRing R]
    (x y z : ExteriorAugThreeAlg R) : (x * y) * z = x * (y * z) := by
  apply BilinAlg.ext; ext i; (fin_cases i <;> simp [exteriorAugBilin]); ring

private theorem ExteriorAugThreeAlg.wedge_e₁₂₃ {R : Type*} [CommRing R] :
    (((⟨![1, 0, 0, 0, 0, 0, 0]⟩ : ExteriorAugThreeAlg R) * ⟨![0, 1, 0, 0, 0, 0, 0]⟩) *
        ⟨![0, 0, 1, 0, 0, 0, 0]⟩).val 6 = 1 ∧
      (((⟨![1, 0, 0, 0, 0, 0, 0]⟩ : ExteriorAugThreeAlg R) * ⟨![0, 0, 1, 0, 0, 0, 0]⟩) *
        ⟨![0, 1, 0, 0, 0, 0, 0]⟩).val 6 = -1 := by
  constructor <;> · dsimp only [HMul.hMul, Mul.mul]; simp [exteriorAugBilin, Fin.isValue]

/-- Over any characteristic-zero field `K`, the `7`-dimensional nearly associative algebra
`ExteriorAugThreeAlg K` has commuting `L` and `R` and satisfies `IsNearlyBimodule (dualAct L)
(dualAct R)`, yet `(R*, L*, A*)` is not a bimodule of `ExteriorAugThreeAlg K`. -/
theorem exists_coadjoint_commuting_mulOp_counterexample (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (ExteriorAugThreeAlg K) = 7 ∧
      (∀ x y : ExteriorAugThreeAlg K,
        (leftMulOp K (ExteriorAugThreeAlg K) x).comp (rightMulOp K (ExteriorAugThreeAlg K) y) =
          (rightMulOp K (ExteriorAugThreeAlg K) y).comp (leftMulOp K (ExteriorAugThreeAlg K) x)) ∧
      IsNearlyBimodule (dualAct (leftMulOp K (ExteriorAugThreeAlg K)))
        (dualAct (rightMulOp K (ExteriorAugThreeAlg K))) ∧
      ¬ IsNearlyBimodule (dualAct (rightMulOp K (ExteriorAugThreeAlg K)))
        (dualAct (leftMulOp K (ExteriorAugThreeAlg K))) := by
  have hfin : Module.finrank K (ExteriorAugThreeAlg K) = 7 := by
    rw [LinearEquiv.finrank_eq (BilinAlg.toLinearEquiv (exteriorAugBilin K)),
      Module.finrank_pi, Fintype.card_fin]
  have hcomm : ∀ x y : ExteriorAugThreeAlg K,
      (leftMulOp K (ExteriorAugThreeAlg K) x).comp (rightMulOp K (ExteriorAugThreeAlg K) y) =
        (rightMulOp K (ExteriorAugThreeAlg K) y).comp (leftMulOp K (ExteriorAugThreeAlg K) x) := by
    intro x y; apply LinearMap.ext; intro z; exact (ExteriorAugThreeAlg.mul_assoc x z y).symm
  refine ⟨hfin, hcomm, (isNearlyBimodule_regular K (ExteriorAugThreeAlg K)).dual_left_right hcomm,
    fun hd ↦ ?_⟩
  have hrc := isNearlyBimodule_coadjoint_iff.mp hd
  have h6 : (1 : K) = -1 := by
    have heq := congrArg (fun w ↦ w.val 6)
      (hrc ⟨![1, 0, 0, 0, 0, 0, 0]⟩ ⟨![0, 1, 0, 0, 0, 0, 0]⟩ ⟨![0, 0, 1, 0, 0, 0, 0]⟩)
    have ⟨hl, hr⟩ := ExteriorAugThreeAlg.wedge_e₁₂₃ (R := K)
    exact hl.symm.trans (heq.trans hr)
  have htwo : (2 : K) = 0 := by linear_combination h6
  exact two_ne_zero htwo

end Papers.arxiv_2101_12377
