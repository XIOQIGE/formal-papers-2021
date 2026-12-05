module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2101_03333.HomModule

import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor Product of Hom-Modules

Formalization of Section 7.3 of Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, and Esmael
Peyghan, *Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 2755–2788).

## Main declarations

- `HomRBilinear`, `HomTensorProduct`, `HomTensorProduct.tmap` (`⊗ₜₕ`), `HomTensorProduct.lift`,
  `HomTensorProduct.hom_ext`, `HomTensorProduct.existsUnique_lift`,
  `HomTensorProduct.unique_equiv`, `defL2766_nonRegularCodomain_counterexample`,
  `homTensorProduct_nonRegularRing_nonvacuous`: Hom-`R`-bilinear maps, tensor product `A ⊗_R B`
  with saturated balancing relations (requiring no regularity on `R`), counterexample showing
  regularity of the codomain `C` is required for the universal property, and repaired universal
  property.
- `HomTensorProduct.propL2775_counterexample`, `HomTensorProduct.instLeftHomModule`,
  `HomTensorProduct.smul_tmap`: counterexample to `r • (a ⊗ b) = (r • a) ⊗ b`
  (Proposition 7.12) and the repaired left `R`-Hom-module action
  `r • (a ⊗ₜₕ b) = (r • a) ⊗ₜₕ β_B(b)` (requiring no regularity on `R` or `S`).

## Source correspondence

- Section 7.3 (Definition 7.11–Proposition 7.12): `HomRBilinear`, `HomTensorProduct`,
  `HomTensorProduct.tmap`, `HomTensorProduct.lift`, `HomTensorProduct.unique_equiv`,
  `defL2766_nonRegularCodomain_counterexample`, `HomTensorProduct.propL2775_counterexample`,
  `HomTensorProduct.instLeftHomModule`.

## Formalization Notes

- Definition 7.11: states the universal property of the regular abelian
  Hom-group `A ⊗_R B` over arbitrary (not necessarily regular) abelian Hom-group codomains `C`
  for any Hom-ring `R`. Over the non-regular `α`-Hom-ring `ℤ[X]` with `α(p(X)) = p(X²)`, a
  regular bimodule on `ℚ →₀ ℤ` with `β(e_q) = e_{2q}` and `X • e_q = e_{2(q+1)}` has a
  Hom-`R`-bilinear map into a non-regular abelian Hom-group `C` separating `e_1 ⊗ e_0` from
  `e_0 ⊗ e_1` that cannot factor through any regular abelian Hom-group `T`
  (`defL2766_nonRegularCodomain_counterexample`). Saturating `relSubgroup` avoids regularity on
  `R`, and requiring `[IsRegularAddHomGroup C]` gives `HomTensorProduct.lift` and
  `HomTensorProduct.unique_equiv`.
- Proposition 7.12: claims `A ⊗_S B` is a left `R`-module with
  `r (a ⊗ b) = (r a) ⊗ b`. Over `R = S = A = ℤ_{id}` and `B = ℤ_{-id}`, `(1 : R) ⊗ₜₕ 1 ≠ 0`
  and `(1 • 1) ⊗ₜₕ 1 ≠ twist (1 ⊗ₜₕ 1)` (`HomTensorProduct.propL2775_counterexample`). Sharp
  repair: `r • (a ⊗ₜₕ b) = (r • a) ⊗ₜₕ β_B(b)` (`HomTensorProduct.instLeftHomModule`,
  `HomTensorProduct.smul_tmap`).
-/

public section

namespace Papers.arxiv_2101_03333

open Function
open scoped TensorProduct

universe u v w

/-! ### Section 7.3: Tensor Product of Modules -/

section HomTensorProductSection

/-- A Hom-`R`-bilinear map `f : A → B → C` from a right `R`-module `A` and a left `R`-module
`B` into an abelian Hom-group `C` (`main.tex:2756`). -/
@[ext]
structure HomRBilinear (R : Type u) (A : Type v) (B : Type w) (C : Type*)
    [UnitaryHomRingType1 R]
    [AddHomGroup A] [IsAddCommHomGroup A] [RightHomModule R A]
    [AddHomGroup B] [IsAddCommHomGroup B] [LeftHomModule R B]
    [AddHomGroup C] [IsAddCommHomGroup C] where
  /-- Underlying curried map `A → B → C`. -/
  toFun : A → B → C
  /-- Left Hom-additivity: `f (a₁ + a₂) (β_B b) = f a₁ b + f a₂ b`. -/
  map_add_left' : ∀ (a₁ a₂ : A) (b : B),
    toFun (a₁ + a₂) (AddHomGroup.twist b) = toFun a₁ b + toFun a₂ b
  /-- Right Hom-additivity: `f (β_A a) (b₁ + b₂) = f a b₁ + f a b₂`. -/
  map_add_right' : ∀ (a : A) (b₁ b₂ : B),
    toFun (AddHomGroup.twist a) (b₁ + b₂) = toFun a b₁ + toFun a b₂
  /-- Twist compatibility: `f (β_A a) (β_B b) = β_C (f a b)`. -/
  map_twist' : ∀ (a : A) (b : B),
    toFun (AddHomGroup.twist a) (AddHomGroup.twist b) = AddHomGroup.twist (toFun a b)
  /-- `R`-balancing: `f (a ◂ r) (β_B b) = f (β_A a) (r • b)`. -/
  map_smul_right' : ∀ (a : A) (r : R) (b : B),
    toFun (a ◂ r) (AddHomGroup.twist b) = toFun (AddHomGroup.twist a) (r • b)

namespace HomRBilinear

variable {R : Type u} {A : Type v} {B : Type w} {C D : Type*}
  [UnitaryHomRingType1 R]
  [AddHomGroup A] [IsAddCommHomGroup A] [RightHomModule R A]
  [AddHomGroup B] [IsAddCommHomGroup B] [LeftHomModule R B]
  [AddHomGroup C] [IsAddCommHomGroup C]
  [AddHomGroup D] [IsAddCommHomGroup D]

instance : FunLike (HomRBilinear R A B C) A (B → C) where
  coe := HomRBilinear.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk (f : A → B → C)
    (hl : ∀ a₁ a₂ b, f (a₁ + a₂) (AddHomGroup.twist b) = f a₁ b + f a₂ b)
    (hr : ∀ a b₁ b₂, f (AddHomGroup.twist a) (b₁ + b₂) = f a b₁ + f a b₂)
    (ht : ∀ a b, f (AddHomGroup.twist a) (AddHomGroup.twist b) = AddHomGroup.twist (f a b))
    (hs : ∀ a r b, f (a ◂ r) (AddHomGroup.twist b) = f (AddHomGroup.twist a) (r • b)) :
    ((⟨f, hl, hr, ht, hs⟩ : HomRBilinear R A B C) : A → B → C) = f := rfl

@[simp]
theorem map_add_left (f : HomRBilinear R A B C) (a₁ a₂ : A) (b : B) :
    f (a₁ + a₂) (AddHomGroup.twist b) = f a₁ b + f a₂ b :=
  f.map_add_left' a₁ a₂ b

@[simp]
theorem map_add_right (f : HomRBilinear R A B C) (a : A) (b₁ b₂ : B) :
    f (AddHomGroup.twist a) (b₁ + b₂) = f a b₁ + f a b₂ :=
  f.map_add_right' a b₁ b₂

@[simp]
theorem map_twist (f : HomRBilinear R A B C) (a : A) (b : B) :
    f (AddHomGroup.twist a) (AddHomGroup.twist b) = AddHomGroup.twist (f a b) :=
  f.map_twist' a b

@[simp]
theorem map_smul_right (f : HomRBilinear R A B C) (a : A) (r : R) (b : B) :
    f (a ◂ r) (AddHomGroup.twist b) = f (AddHomGroup.twist a) (r • b) :=
  f.map_smul_right' a r b

/-- Post-composition of a Hom-`R`-bilinear map with an additive Hom-group homomorphism. -/
@[expose] def compAddHom (g : C →ₐₕ D) (f : HomRBilinear R A B C) : HomRBilinear R A B D where
  toFun a b := g (f a b)
  map_add_left' a₁ a₂ b := by rw [f.map_add_left, g.map_add]
  map_add_right' a b₁ b₂ := by rw [f.map_add_right, g.map_add]
  map_twist' a b := by rw [f.map_twist, g.map_twist]
  map_smul_right' a r b := by rw [f.map_smul_right]

@[simp]
theorem compAddHom_apply (g : C →ₐₕ D) (f : HomRBilinear R A B C) (a : A) (b : B) :
    compAddHom g f a b = g (f a b) := rfl

end HomRBilinear

namespace HomTensorProduct

section Construction

variable (R : Type u) (A : Type v) (B : Type w)
  [UnitaryHomRingType1 R]
  [AddHomGroup A] [IsAddCommHomGroup A] [IsRegularAddHomGroup A] [RightHomModule R A]
  [AddHomGroup B] [IsAddCommHomGroup B] [IsRegularAddHomGroup B] [LeftHomModule R B]

/-- Generating balancing relations `⟨a ◂ r⟩ ⊗ₜ ⟨β_B b⟩ - ⟨β_A a⟩ ⊗ₜ ⟨r • b⟩` in
`RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B`. -/
def relGens : Set (RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) :=
  { x | ∃ (r : R) (a : A) (b : B),
    x = (⟨a ◂ r⟩ : RegularCompatAddGroup A) ⊗ₜ[ℤ]
          (⟨AddHomGroup.twist b⟩ : RegularCompatAddGroup B) -
        (⟨AddHomGroup.twist a⟩ : RegularCompatAddGroup A) ⊗ₜ[ℤ]
          (⟨r • b⟩ : RegularCompatAddGroup B) }

/-- Tensor-product twist automorphism `β_A ⊗ β_B` on the compatible tensor product. -/
noncomputable def twistTensor :
    (RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) ≃ₗ[ℤ]
      (RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) :=
  TensorProduct.congr
    (RegularCompatAddGroup.twistAddEquiv A).toIntLinearEquiv
    (RegularCompatAddGroup.twistAddEquiv B).toIntLinearEquiv

theorem twistTensor_tmul (a : RegularCompatAddGroup A) (b : RegularCompatAddGroup B) :
    twistTensor A B (a ⊗ₜ[ℤ] b) =
      RegularCompatAddGroup.twistAddEquiv A a ⊗ₜ[ℤ] RegularCompatAddGroup.twistAddEquiv B b :=
  TensorProduct.congr_tmul _ _ a b

theorem twistTensor_symm_tmul (a : RegularCompatAddGroup A) (b : RegularCompatAddGroup B) :
    (twistTensor A B).symm (a ⊗ₜ[ℤ] b) =
      (RegularCompatAddGroup.twistAddEquiv A).symm a ⊗ₜ[ℤ]
        (RegularCompatAddGroup.twistAddEquiv B).symm b :=
  TensorProduct.congr_symm_tmul _ _ a b

/-- Saturated balancing subgroup of `RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B`,
closed under preimages along `twistTensor A B`. -/
noncomputable def relSubgroup :
    AddSubgroup (RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) :=
  AddSubgroup.closure
    { x | ∃ k : ℕ, (twistTensor A B)^[k] x ∈ relGens R A B }

theorem relSubgroup_le_comap_twist [IsAlphaHomRingType1 R] :
    relSubgroup R A B ≤
      (relSubgroup R A B).comap (twistTensor A B).toLinearMap.toAddMonoidHom := by
  rw [relSubgroup, AddSubgroup.closure_le]
  rintro x ⟨k, r, a, b, hkx⟩
  refine AddSubgroup.subset_closure ⟨k, AddHomGroup.twist r, AddHomGroup.twist a,
    AddHomGroup.twist b, ?_⟩
  change (twistTensor A B)^[k] (twistTensor A B x) = _
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hkx, map_sub,
    twistTensor_tmul, twistTensor_tmul]
  have h1 : RegularCompatAddGroup.twistAddEquiv A ⟨a ◂ r⟩ =
      ⟨AddHomGroup.twist a ◂ AddHomGroup.twist r⟩ := by
    ext; exact RightHomModule.rsmul_twist a r
  have h2 : RegularCompatAddGroup.twistAddEquiv B ⟨r • b⟩ =
      ⟨AddHomGroup.twist r • AddHomGroup.twist b⟩ := by
    ext; exact LeftHomModule.twist_smul r b
  rw [h1, h2]
  rfl

/-- Induced twist endomorphism on the quotient `(A' ⊗ B') ⧸ relSubgroup R A B`. -/
noncomputable def twistQuotHom [IsAlphaHomRingType1 R] :
    ((RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) ⧸ relSubgroup R A B) →+
      ((RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) ⧸ relSubgroup R A B) :=
  QuotientAddGroup.map (relSubgroup R A B) (relSubgroup R A B)
    (twistTensor A B).toLinearMap.toAddMonoidHom (relSubgroup_le_comap_twist R A B)

theorem relSubgroup_le_comap_twist_symm :
    relSubgroup R A B ≤
      (relSubgroup R A B).comap (twistTensor A B).symm.toLinearMap.toAddMonoidHom := by
  rw [relSubgroup, AddSubgroup.closure_le]
  rintro x ⟨k, hk⟩
  refine AddSubgroup.subset_closure ⟨k + 1, ?_⟩
  change (twistTensor A B)^[k + 1] ((twistTensor A B).symm x) ∈ relGens R A B
  rw [Function.iterate_succ_apply, (twistTensor A B).apply_symm_apply]
  exact hk

/-- Induced twist automorphism on `(A' ⊗ B') ⧸ relSubgroup R A B` (without regularity on `R`).
-/
noncomputable def twistQuotEquiv [IsAlphaHomRingType1 R] :
    ((RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) ⧸ relSubgroup R A B) ≃+
      ((RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) ⧸ relSubgroup R A B) where
  toFun := twistQuotHom R A B
  invFun := QuotientAddGroup.map (relSubgroup R A B) (relSubgroup R A B)
    (twistTensor A B).symm.toLinearMap.toAddMonoidHom (relSubgroup_le_comap_twist_symm R A B)
  map_add' := map_add (twistQuotHom R A B)
  left_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      change QuotientAddGroup.map _ _ _ _ (twistQuotHom R A B (QuotientAddGroup.mk x)) = _
      rw [twistQuotHom, QuotientAddGroup.map_mk, QuotientAddGroup.map_mk]
      exact congrArg QuotientAddGroup.mk ((twistTensor A B).symm_apply_apply x)
  right_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      change twistQuotHom R A B (QuotientAddGroup.map _ _ _ _ (QuotientAddGroup.mk x)) = _
      rw [QuotientAddGroup.map_mk, twistQuotHom, QuotientAddGroup.map_mk]
      exact congrArg QuotientAddGroup.mk ((twistTensor A B).apply_symm_apply x)

end Construction

end HomTensorProduct

/-- The tensor product `A ⊗_R B` of a regular right `R`-module `A` and a regular left
`R`-module `B`, constructed as the quotient of `RegularCompatAddGroup A ⊗[ℤ]
RegularCompatAddGroup B` by the saturated balancing subgroup `HomTensorProduct.relSubgroup R A B`
and twisted by `α_A ⊗ α_B` (`main.tex:2766`). -/
@[ext]
structure HomTensorProduct (R : Type u) (A : Type v) (B : Type w)
    [UnitaryHomRingType1 R]
    [AddHomGroup A] [IsAddCommHomGroup A] [IsRegularAddHomGroup A] [RightHomModule R A]
    [AddHomGroup B] [IsAddCommHomGroup B] [IsRegularAddHomGroup B] [LeftHomModule R B] :
    Type (max v w) where
  /-- Underlying element of the compatible quotient group. -/
  val : (RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) ⧸
    HomTensorProduct.relSubgroup R A B

namespace HomTensorProduct

section GroupStructure

variable {R : Type u} {A : Type v} {B : Type w}
  [UnitaryHomRingType1 R] [IsAlphaHomRingType1 R]
  [AddHomGroup A] [IsAddCommHomGroup A] [IsRegularAddHomGroup A] [RightHomModule R A]
  [AddHomGroup B] [IsAddCommHomGroup B] [IsRegularAddHomGroup B] [LeftHomModule R B]

noncomputable instance : Add (HomTensorProduct R A B) :=
  ⟨fun x y => ⟨twistQuotHom R A B (x.val + y.val)⟩⟩

noncomputable instance : Zero (HomTensorProduct R A B) := ⟨⟨0⟩⟩
noncomputable instance : Neg (HomTensorProduct R A B) := ⟨fun x => ⟨-x.val⟩⟩

theorem val_add (x y : HomTensorProduct R A B) :
    (x + y).val = twistQuotHom R A B (x.val + y.val) := rfl

omit [IsAlphaHomRingType1 R] in
theorem val_zero : (0 : HomTensorProduct R A B).val = 0 := rfl

omit [IsAlphaHomRingType1 R] in
theorem val_neg (x : HomTensorProduct R A B) : (-x).val = -x.val := rfl

noncomputable instance : AddHomGroup (HomTensorProduct R A B) where
  twist x := ⟨twistQuotHom R A B x.val⟩
  add_hom_assoc a b c := by ext; simp only [val_add, map_add, add_assoc]
  map_add a b := by ext; simp only [val_add, map_add]
  add_zero a := by ext; simp only [val_add, val_zero, add_zero]
  zero_add a := by ext; simp only [val_add, val_zero, zero_add]
  map_zero := by ext; exact map_zero (twistQuotHom R A B)
  add_neg_rev a b := by
    ext
    rw [val_neg, val_add, val_add, val_neg, val_neg, ← map_neg (twistQuotHom R A B), neg_add_rev]
  exists_neg_index a := ⟨0, by ext; simp [val_add, val_neg, val_zero],
    by ext; simp [val_add, val_neg, val_zero]⟩

theorem val_twist (x : HomTensorProduct R A B) :
    (AddHomGroup.twist x).val = twistQuotHom R A B x.val := rfl

noncomputable instance : IsAddCommHomGroup (HomTensorProduct R A B) where
  add_comm a b := by ext; simp [val_add, add_comm]

noncomputable instance : IsRegularAddHomGroup (HomTensorProduct R A B) where
  bijective_twist := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · ext
      exact (twistQuotEquiv R A B).injective (congrArg HomTensorProduct.val h)
    · obtain ⟨q, hq⟩ := (twistQuotEquiv R A B).surjective y.val
      exact ⟨⟨q⟩, by ext; exact hq⟩

theorem twistQuotHom_mk (x : RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) :
    twistQuotHom R A B (QuotientAddGroup.mk x) = QuotientAddGroup.mk (twistTensor A B x) :=
  QuotientAddGroup.map_mk _ _ _ _ x

/-- The canonical Hom-`R`-bilinear map `a ⊗ₜₕ b` into `HomTensorProduct R A B`. -/
noncomputable def tmap : HomRBilinear R A B (HomTensorProduct R A B) where
  toFun a b := ⟨QuotientAddGroup.mk ((⟨a⟩ : RegularCompatAddGroup A) ⊗ₜ[ℤ] ⟨b⟩)⟩
  map_add_left' a₁ a₂ b := by
    ext
    rw [val_add]
    change QuotientAddGroup.mk ((⟨a₁ + a₂⟩ : RegularCompatAddGroup A) ⊗ₜ[ℤ]
        ⟨AddHomGroup.twist b⟩) =
      twistQuotHom R A B (QuotientAddGroup.mk (⟨a₁⟩ ⊗ₜ[ℤ] ⟨b⟩) +
        QuotientAddGroup.mk (⟨a₂⟩ ⊗ₜ[ℤ] ⟨b⟩))
    rw [← QuotientAddGroup.mk_add, twistQuotHom_mk, ← TensorProduct.add_tmul,
      twistTensor_tmul]
    congr 2
    ext; exact RegularCompatAddGroup.hom_add_eq ⟨a₁⟩ ⟨a₂⟩
  map_add_right' a b₁ b₂ := by
    ext
    rw [val_add]
    change QuotientAddGroup.mk ((⟨AddHomGroup.twist a⟩ : RegularCompatAddGroup A) ⊗ₜ[ℤ]
        ⟨b₁ + b₂⟩) =
      twistQuotHom R A B (QuotientAddGroup.mk (⟨a⟩ ⊗ₜ[ℤ] ⟨b₁⟩) +
        QuotientAddGroup.mk (⟨a⟩ ⊗ₜ[ℤ] ⟨b₂⟩))
    rw [← QuotientAddGroup.mk_add, twistQuotHom_mk, ← TensorProduct.tmul_add,
      twistTensor_tmul]
    congr 2
    ext; exact RegularCompatAddGroup.hom_add_eq ⟨b₁⟩ ⟨b₂⟩
  map_twist' a b := by
    ext
    rw [val_twist]
    change QuotientAddGroup.mk ((⟨AddHomGroup.twist a⟩ : RegularCompatAddGroup A) ⊗ₜ[ℤ]
        ⟨AddHomGroup.twist b⟩) =
      twistQuotHom R A B (QuotientAddGroup.mk (⟨a⟩ ⊗ₜ[ℤ] ⟨b⟩))
    rw [twistQuotHom_mk, twistTensor_tmul]
    rfl
  map_smul_right' a r b := by
    ext
    change QuotientAddGroup.mk
        ((⟨a ◂ r⟩ : RegularCompatAddGroup A) ⊗ₜ[ℤ] ⟨AddHomGroup.twist b⟩) =
      QuotientAddGroup.mk ((⟨AddHomGroup.twist a⟩ : RegularCompatAddGroup A) ⊗ₜ[ℤ]
        (⟨r • b⟩ : RegularCompatAddGroup B))
    rw [QuotientAddGroup.eq_iff_sub_mem]
    exact AddSubgroup.subset_closure ⟨0, r, a, b, rfl⟩

@[inherit_doc] scoped infixl:70 " ⊗ₜₕ " => HomTensorProduct.tmap

end GroupStructure

section UniversalProperty

variable {R : Type u} {A : Type v} {B : Type w} {C : Type*}
  [UnitaryHomRingType1 R] [IsAlphaHomRingType1 R]
  [AddHomGroup A] [IsAddCommHomGroup A] [IsRegularAddHomGroup A] [RightHomModule R A]
  [AddHomGroup B] [IsAddCommHomGroup B] [IsRegularAddHomGroup B] [LeftHomModule R B]
  [AddHomGroup C] [IsAddCommHomGroup C]

omit [IsAlphaHomRingType1 R] [IsRegularAddHomGroup B] in
private theorem homRBilinear_zero_right [IsRegularAddHomGroup C]
    (f : HomRBilinear R A B C) (a : A) : f a 0 = 0 := by
  let a₀ := (AddHomGroup.twistEquiv A).symm a
  have ha : AddHomGroup.twist a₀ = a := AddHomGroup.twist_twistEquiv_symm a
  have h1 : AddHomGroup.twist (f a₀ 0) = f a₀ 0 + f a₀ 0 := by
    rw [← f.map_twist]
    conv_lhs => rw [← AddHomGroup.add_zero_eq (0 : B)]
    exact f.map_add_right a₀ 0 0
  have h0 : f a₀ 0 = 0 := AddHomGroup.add_right_cancel (by rw [AddHomGroup.zero_add_eq, h1])
  have h2 := f.map_twist a₀ 0
  rw [ha, AddHomGroup.map_zero_twist, h0, AddHomGroup.map_zero_twist] at h2
  exact h2

omit [IsAlphaHomRingType1 R] [IsRegularAddHomGroup A] in
private theorem homRBilinear_zero_left [IsRegularAddHomGroup C]
    (f : HomRBilinear R A B C) (b : B) : f 0 b = 0 := by
  let b₀ := (AddHomGroup.twistEquiv B).symm b
  have hb : AddHomGroup.twist b₀ = b := AddHomGroup.twist_twistEquiv_symm b
  have h1 : AddHomGroup.twist (f 0 b₀) = f 0 b₀ + f 0 b₀ := by
    rw [← f.map_twist]
    conv_lhs => rw [← AddHomGroup.add_zero_eq (0 : A)]
    exact f.map_add_left 0 0 b₀
  have h0 : f 0 b₀ = 0 := AddHomGroup.add_right_cancel (by rw [AddHomGroup.zero_add_eq, h1])
  have h2 := f.map_twist 0 b₀
  rw [hb, AddHomGroup.map_zero_twist, h0, AddHomGroup.map_zero_twist] at h2
  exact h2

omit [IsAlphaHomRingType1 R] in
private theorem homRBilinear_neg_left [IsRegularAddHomGroup C]
    (f : HomRBilinear R A B C) (a : A) (b : B) : f (-a) b = -(f a b) := by
  apply AddHomGroup.eq_neg_of_add_eq_zero
  let a₀ := (AddHomGroup.twistEquiv A).symm a
  let b₀ := (AddHomGroup.twistEquiv B).symm b
  have ha : AddHomGroup.twist a₀ = a := AddHomGroup.twist_twistEquiv_symm a
  have hb : AddHomGroup.twist b₀ = b := AddHomGroup.twist_twistEquiv_symm b
  have h0 : f a₀ b₀ + f (-a₀) b₀ = 0 := by
    rw [← f.map_add_left, AddHomGroup.add_neg_self, homRBilinear_zero_left]
  have h1 := congrArg AddHomGroup.twist h0
  rw [AddHomGroup.map_add_twist, ← f.map_twist, ← f.map_twist, AddHomGroup.twist_neg, ha, hb,
    AddHomGroup.map_zero_twist] at h1
  exact h1

omit [IsAlphaHomRingType1 R] in
private theorem homRBilinear_neg_right [IsRegularAddHomGroup C]
    (f : HomRBilinear R A B C) (a : A) (b : B) : f a (-b) = -(f a b) := by
  apply AddHomGroup.eq_neg_of_add_eq_zero
  let a₀ := (AddHomGroup.twistEquiv A).symm a
  let b₀ := (AddHomGroup.twistEquiv B).symm b
  have ha : AddHomGroup.twist a₀ = a := AddHomGroup.twist_twistEquiv_symm a
  have hb : AddHomGroup.twist b₀ = b := AddHomGroup.twist_twistEquiv_symm b
  have h0 : f a₀ b₀ + f a₀ (-b₀) = 0 := by
    rw [← f.map_add_right, AddHomGroup.add_neg_self, homRBilinear_zero_right]
  have h1 := congrArg AddHomGroup.twist h0
  rw [AddHomGroup.map_add_twist, ← f.map_twist, ← f.map_twist, AddHomGroup.twist_neg, ha, hb,
    AddHomGroup.map_zero_twist] at h1
  exact h1

omit [IsAlphaHomRingType1 R] in
private theorem compat_zsmul_eq [IsRegularAddHomGroup C] (f : HomRBilinear R A B C) :
    ∀ (r : ℤ) (m : RegularCompatAddGroup A) (n : RegularCompatAddGroup B),
      (⟨f (r • m).val n.val⟩ : RegularCompatAddGroup C) =
        ⟨f m.val (r • n).val⟩ := by
  let gA : RegularCompatAddGroup A →+ RegularCompatAddGroup B →+ RegularCompatAddGroup C :=
    { toFun := fun m =>
        { toFun := fun n => ⟨f m.val n.val⟩
          map_zero' := by ext; exact homRBilinear_zero_right f m.val
          map_add' := fun n₁ n₂ => by
            ext
            apply AddHomGroup.twist_injective
            rw [← RegularCompatAddGroup.hom_add_eq]
            change AddHomGroup.twist (f m.val (n₁ + n₂).val) = f m.val n₁.val + f m.val n₂.val
            rw [← f.map_twist, RegularCompatAddGroup.val_add_def,
              AddHomGroup.twist_twistEquiv_symm, f.map_add_right] }
      map_zero' := by ext n; exact homRBilinear_zero_left f n.val
      map_add' := fun m₁ m₂ => by
        ext n
        apply AddHomGroup.twist_injective
        change AddHomGroup.twist (f (m₁ + m₂).val n.val) =
          AddHomGroup.twist ((⟨f m₁.val n.val⟩ : RegularCompatAddGroup C) +
            ⟨f m₂.val n.val⟩).val
        rw [← RegularCompatAddGroup.hom_add_eq, ← f.map_twist,
          RegularCompatAddGroup.val_add_def, AddHomGroup.twist_twistEquiv_symm, f.map_add_left] }
  intro r m n
  have h1 : gA (r • m) n = r • gA m n := by rw [AddMonoidHom.map_zsmul]; rfl
  have h2 : gA m (r • n) = r • gA m n := AddMonoidHom.map_zsmul (gA m) r n
  exact h1.trans h2.symm

/-- Descent of a Hom-`R`-bilinear map into `RegularCompatAddGroup C` on the compatible tensor
product. -/
noncomputable def compatLiftTensor [IsRegularAddHomGroup C]
    (f : HomRBilinear R A B C) :
    (RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) →+ RegularCompatAddGroup C :=
  TensorProduct.liftAddHom
    { toFun := fun a =>
        { toFun := fun b => ⟨f a.val b.val⟩
          map_zero' := by ext; exact homRBilinear_zero_right f a.val
          map_add' := fun b₁ b₂ => by
            ext
            apply AddHomGroup.twist_injective
            rw [← RegularCompatAddGroup.hom_add_eq]
            change AddHomGroup.twist (f a.val (b₁ + b₂).val) = f a.val b₁.val + f a.val b₂.val
            rw [← f.map_twist, RegularCompatAddGroup.val_add_def,
              AddHomGroup.twist_twistEquiv_symm, f.map_add_right] }
      map_zero' := by ext b; exact homRBilinear_zero_left f b.val
      map_add' := fun a₁ a₂ => by
        ext b
        apply AddHomGroup.twist_injective
        change AddHomGroup.twist (f (a₁ + a₂).val b.val) =
          AddHomGroup.twist ((⟨f a₁.val b.val⟩ : RegularCompatAddGroup C) +
            ⟨f a₂.val b.val⟩).val
        rw [← RegularCompatAddGroup.hom_add_eq, ← f.map_twist,
          RegularCompatAddGroup.val_add_def, AddHomGroup.twist_twistEquiv_symm, f.map_add_left] }
    (compat_zsmul_eq f)

omit [IsAlphaHomRingType1 R] in
private lemma compatLiftTensor_twistTensor [IsRegularAddHomGroup C]
    (f : HomRBilinear R A B C)
    (z : RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) :
    compatLiftTensor f (twistTensor A B z) =
      RegularCompatAddGroup.twistAddEquiv C (compatLiftTensor f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [twistTensor_tmul, compatLiftTensor, TensorProduct.liftAddHom_tmul,
      TensorProduct.liftAddHom_tmul]
    ext; exact f.map_twist a.val b.val
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

omit [IsAlphaHomRingType1 R] in
private lemma compatLiftTensor_iterate_twistTensor [IsRegularAddHomGroup C]
    (f : HomRBilinear R A B C) (k : ℕ)
    (z : RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) :
    compatLiftTensor f ((twistTensor A B)^[k] z) =
      (RegularCompatAddGroup.twistAddEquiv C)^[k] (compatLiftTensor f z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      compatLiftTensor_twistTensor]

omit [IsAlphaHomRingType1 R] in
theorem relSubgroup_le_ker_compatLift [IsRegularAddHomGroup C]
    (f : HomRBilinear R A B C) :
    relSubgroup R A B ≤ (compatLiftTensor f).ker := by
  rw [relSubgroup, AddSubgroup.closure_le]
  rintro x ⟨k, r, a, b, hkx⟩
  change compatLiftTensor f x = 0
  have hgen : compatLiftTensor f ((twistTensor A B)^[k] x) = 0 := by
    rw [hkx, map_sub, compatLiftTensor, TensorProduct.liftAddHom_tmul,
      TensorProduct.liftAddHom_tmul]
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_eq_zero]
    ext; exact f.map_smul_right a r b
  rw [compatLiftTensor_iterate_twistTensor] at hgen
  have hiter_inj : ∀ (m : ℕ) (y : RegularCompatAddGroup C),
      (RegularCompatAddGroup.twistAddEquiv C)^[m] y = 0 → y = 0 := by
    intro m
    induction m with
    | zero => intro y hy; exact hy
    | succ m ih =>
      intro y hy
      rw [Function.iterate_succ_apply'] at hy
      exact ih y ((RegularCompatAddGroup.twistAddEquiv C).injective (by simpa using hy))
  exact hiter_inj k (compatLiftTensor f x) hgen

theorem compatLiftTensor_twist [IsRegularAddHomGroup C] (f : HomRBilinear R A B C)
    (q : (RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) ⧸ relSubgroup R A B) :
    QuotientAddGroup.lift (relSubgroup R A B) (compatLiftTensor f)
        (relSubgroup_le_ker_compatLift f) (twistQuotHom R A B q) =
      RegularCompatAddGroup.twistAddEquiv C
        (QuotientAddGroup.lift (relSubgroup R A B) (compatLiftTensor f)
          (relSubgroup_le_ker_compatLift f) q) := by
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    rw [twistQuotHom_mk, QuotientAddGroup.lift_mk, QuotientAddGroup.lift_mk]
    exact compatLiftTensor_twistTensor f z

/-- Universal property of `HomTensorProduct R A B`: any Hom-`R`-bilinear map `f : A × B → C`
into a regular abelian Hom-group `C` induces a canonical Hom-group homomorphism
`A ⊗_R B →ₐₕ C` (repaired with `[IsRegularAddHomGroup C]`;
`defL2766_nonRegularCodomain_counterexample` shows regularity of `C` cannot be dropped). -/
noncomputable def lift [IsRegularAddHomGroup C] (f : HomRBilinear R A B C) :
    HomTensorProduct R A B →ₐₕ C where
  toFun x := (QuotientAddGroup.lift (relSubgroup R A B) (compatLiftTensor f)
    (relSubgroup_le_ker_compatLift f) x.val).val
  map_add' x y := by
    rw [val_add, compatLiftTensor_twist, map_add]
    exact (RegularCompatAddGroup.hom_add_eq _ _).symm
  map_twist' x := by
    rw [val_twist, compatLiftTensor_twist, RegularCompatAddGroup.val_twistAddEquiv]

@[simp]
theorem lift_tmap [IsRegularAddHomGroup C] (f : HomRBilinear R A B C) (a : A) (b : B) :
    lift f (a ⊗ₜₕ b) = f a b := by
  change (QuotientAddGroup.lift (relSubgroup R A B) (compatLiftTensor f)
    (relSubgroup_le_ker_compatLift f)
    (QuotientAddGroup.mk ((⟨a⟩ : RegularCompatAddGroup A) ⊗ₜ[ℤ] ⟨b⟩))).val = f a b
  rw [QuotientAddGroup.lift_mk, compatLiftTensor, TensorProduct.liftAddHom_tmul]
  rfl

omit [IsAddCommHomGroup C] in
/-- Uniqueness of Hom-group homomorphisms out of `HomTensorProduct R A B` determined on
`a ⊗ₜₕ b` (even for non-regular `C`). -/
theorem hom_ext {g h : HomTensorProduct R A B →ₐₕ C} (H : ∀ a b, g (a ⊗ₜₕ b) = h (a ⊗ₜₕ b)) :
    g = h := by
  ext x
  cases x with
  | mk q =>
    induction q using QuotientAddGroup.induction_on with
    | H z =>
      let invT := (twistTensor A B).symm
      suffices hiter : ∀ (z : RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) (k : ℕ),
          g ⟨QuotientAddGroup.mk (invT^[k] z)⟩ = h ⟨QuotientAddGroup.mk (invT^[k] z)⟩ from
        hiter z 0
      intro z₀
      induction z₀ using TensorProduct.inductionOn with
      | tmul a b =>
        intro k
        have htm : invT^[k] (a ⊗ₜ[ℤ] b) =
            (⟨(AddHomGroup.twistEquiv A).symm^[k] a.val⟩ : RegularCompatAddGroup A) ⊗ₜ[ℤ]
              ⟨(AddHomGroup.twistEquiv B).symm^[k] b.val⟩ := by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih, show invT = (twistTensor A B).symm from rfl,
              twistTensor_symm_tmul]
            congr 1 <;> ext <;> simp [Function.iterate_succ_apply']
        rw [htm]
        exact H _ _
      | add u v ihu ihv =>
        intro k
        have hadd : invT^[k] (u + v) = twistTensor A B (invT^[k + 1] u + invT^[k + 1] v) := by
          have hiter_add : ∀ w₁ w₂, invT^[k] (w₁ + w₂) = invT^[k] w₁ + invT^[k] w₂ := by
            induction k with
            | zero => intros; rfl
            | succ k ih => intro w₁ w₂; simp only [Function.iterate_succ_apply', ih, map_add]
          rw [hiter_add, map_add, Function.iterate_succ_apply', Function.iterate_succ_apply',
            (twistTensor A B).apply_symm_apply, (twistTensor A B).apply_symm_apply]
        have hq : (⟨QuotientAddGroup.mk
            (twistTensor A B (invT^[k + 1] u + invT^[k + 1] v))⟩ : HomTensorProduct R A B) =
            ⟨QuotientAddGroup.mk (invT^[k + 1] u)⟩ + ⟨QuotientAddGroup.mk (invT^[k + 1] v)⟩ := by
          ext; rw [val_add, ← QuotientAddGroup.mk_add, twistQuotHom_mk]
        rw [hadd, hq, g.map_add, h.map_add, ihu (k + 1), ihv (k + 1)]

/-- Existence and uniqueness of the lifted Hom-group homomorphism `A ⊗_R B →ₐₕ C`. -/
theorem existsUnique_lift [IsRegularAddHomGroup C] (f : HomRBilinear R A B C) :
    ∃! g : HomTensorProduct R A B →ₐₕ C, ∀ a b, g (a ⊗ₜₕ b) = f a b :=
  ⟨lift f, lift_tmap f, fun g hg => hom_ext fun a b => by rw [hg, lift_tmap]⟩

/-- Equivalence `(HomRBilinear R A B C) ≃ (HomTensorProduct R A B →ₐₕ C)`. -/
noncomputable def liftEquiv [IsRegularAddHomGroup C] :
    HomRBilinear R A B C ≃ (HomTensorProduct R A B →ₐₕ C) where
  toFun := lift
  invFun g := tmap.compAddHom g
  left_inv f := by ext a b; exact lift_tmap f a b
  right_inv g := hom_ext fun a b => lift_tmap (tmap.compAddHom g) a b

/-- Uniqueness of the Hom-tensor product up to unique `AddHomGroupEquiv`. -/
theorem unique_equiv_of_univ {T : Type*}
    [AddHomGroup T] [IsAddCommHomGroup T] [IsRegularAddHomGroup T]
    (τ : HomRBilinear R A B T)
    (h_to : ∃ g : T →ₐₕ HomTensorProduct R A B, ∀ a b, g (τ a b) = a ⊗ₜₕ b)
    (h_id : ∀ g : T →ₐₕ T, (∀ a b, g (τ a b) = τ a b) → g = AddHomGroupHom.id T) :
    ∃! e : HomTensorProduct R A B ≃ₐₕ T, ∀ a b, e (a ⊗ₜₕ b) = τ a b := by
  obtain ⟨g, hg⟩ := h_to
  let f : HomTensorProduct R A B →ₐₕ T := lift τ
  have hgf : g.comp f = AddHomGroupHom.id (HomTensorProduct R A B) :=
    hom_ext fun a b => by simp [f, hg]
  have hfg : f.comp g = AddHomGroupHom.id T := h_id (f.comp g) fun a b => by simp [f, hg]
  let e : HomTensorProduct R A B ≃ₐₕ T :=
    ⟨f, g, fun x => DFunLike.congr_fun hgf x, fun y => DFunLike.congr_fun hfg y,
      f.map_add, f.map_twist⟩
  refine ⟨e, fun a b => lift_tmap τ a b, fun e' he' => ?_⟩
  apply AddHomGroupEquiv.ext
  exact fun x => DFunLike.congr_fun
    (hom_ext fun a b => by
      change e'.toAddHomGroupHom (a ⊗ₜₕ b) = e.toAddHomGroupHom (a ⊗ₜₕ b)
      exact (he' a b).trans (lift_tmap τ a b).symm) x

/-- Uniqueness up to unique `AddHomGroupEquiv` for any regular realization `(T, τ)` satisfying
the universal property over regular codomains `C` (without requiring regularity of `R`). -/
theorem unique_equiv {T : Type (max v w)}
    [AddHomGroup T] [IsAddCommHomGroup T] [IsRegularAddHomGroup T]
    (τ : HomRBilinear R A B T)
    (hτ : ∀ (C : Type (max v w)) [AddHomGroup C] [IsAddCommHomGroup C] [IsRegularAddHomGroup C]
      (f : HomRBilinear R A B C), ∃! g : T →ₐₕ C, ∀ a b, g (τ a b) = f a b) :
    ∃! e : HomTensorProduct R A B ≃ₐₕ T, ∀ a b, e (a ⊗ₜₕ b) = τ a b := by
  obtain ⟨g, hg, _⟩ := hτ (HomTensorProduct R A B) tmap
  refine unique_equiv_of_univ τ ⟨g, hg⟩ fun φ hφ => ?_
  obtain ⟨_, _, hu⟩ := hτ T τ
  exact (hu φ hφ).trans (hu (AddHomGroupHom.id T) (fun _ _ => rfl)).symm

end UniversalProperty

section LeftActionAndCounterexample

section LeftAction

variable {R : Type u} {A : Type v} {B : Type w}
  [UnitaryHomRingType1 R] [IsAlphaHomRingType1 R]
  [AddHomGroup A] [IsAddCommHomGroup A] [IsRegularAddHomGroup A]
  [AddHomGroup B] [IsAddCommHomGroup B] [IsRegularAddHomGroup B]
  [LeftHomModule R A]

private noncomputable def compatLeftSmul (r : R) :
    RegularCompatAddGroup A →+ RegularCompatAddGroup A where
  toFun a := ⟨(AddHomGroup.twistEquiv A).symm (r • a.val)⟩
  map_zero' := by ext; simp [RegularCompatAddGroup.val_zero, LeftHomModule.smul_zero]
  map_add' a₁ a₂ := by
    ext
    apply AddHomGroup.iterate_twist_injective 2
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      AddHomGroup.twist_twistEquiv_symm, RegularCompatAddGroup.val_add_def,
      LeftHomModule.twist_smul, LeftHomModule.left_smul_add, AddHomGroup.map_add_twist]

/-- Scalar action of `r : R` on `RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B`. -/
noncomputable def compatSmulTensor (r : R) :
    (RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) →+
      (RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) :=
  ((compatLeftSmul r).toIntLinearMap.rTensor (RegularCompatAddGroup B)).toAddMonoidHom

theorem compatSmulTensor_tmul (r : R)
    (a : RegularCompatAddGroup A) (b : RegularCompatAddGroup B) :
    compatSmulTensor r (a ⊗ₜ[ℤ] b) =
      (⟨(AddHomGroup.twistEquiv A).symm (r • a.val)⟩ : RegularCompatAddGroup A) ⊗ₜ[ℤ] b := by
  simp [compatSmulTensor, compatLeftSmul]

private lemma twistTensor_compatSmulTensor (r : R)
    (z : RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) :
    twistTensor A B (compatSmulTensor r z) =
      compatSmulTensor (AddHomGroup.twist r) (twistTensor A B z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [compatSmulTensor_tmul, twistTensor_tmul, twistTensor_tmul, compatSmulTensor_tmul]
    congr 1
    ext
    simp [← LeftHomModule.twist_smul]
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

private lemma iterate_twistTensor_compatSmulTensor (r : R) (k : ℕ)
    (z : RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) :
    (twistTensor A B)^[k] (compatSmulTensor r z) =
      compatSmulTensor ((AddHomGroup.twist)^[k] r) ((twistTensor A B)^[k] z) := by
  induction k generalizing r z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, twistTensor_compatSmulTensor, ih]
    rfl

section QuotSmul

variable (S : Type*) [UnitaryHomRingType1 S] [IsAlphaHomRingType1 S]
  [RightHomModule S A] [HomBimodule R S A] [LeftHomModule S B]

theorem relSubgroup_le_comap_compatSmul (r : R) :
    relSubgroup S A B ≤ (relSubgroup S A B).comap (compatSmulTensor r) := by
  rw [relSubgroup, AddSubgroup.closure_le]
  rintro x ⟨k, s, a, b, hkx⟩
  let r' : R := (AddHomGroup.twist)^[k] r
  refine AddSubgroup.subset_closure ⟨k + 2, AddHomGroup.twist^[2] s, r' • AddHomGroup.twist a,
    AddHomGroup.twist^[2] b, ?_⟩
  change (twistTensor A B)^[k + 2] (compatSmulTensor r x) = _
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
    iterate_twistTensor_compatSmulTensor, hkx, map_sub, compatSmulTensor_tmul,
    compatSmulTensor_tmul, map_sub, twistTensor_tmul, twistTensor_tmul, map_sub,
    twistTensor_tmul, twistTensor_tmul]
  have ha1 : RegularCompatAddGroup.twistAddEquiv A
      (RegularCompatAddGroup.twistAddEquiv A
        ⟨(AddHomGroup.twistEquiv A).symm (r' • (a ◂ s))⟩) =
      ⟨(r' • AddHomGroup.twist a) ◂ AddHomGroup.twist^[2] s⟩ := by
    ext
    change AddHomGroup.twist (AddHomGroup.twist ((AddHomGroup.twistEquiv A).symm
        (r' • (a ◂ s)))) = _
    rw [AddHomGroup.twist_twistEquiv_symm, LeftHomModule.twist_smul, RightHomModule.rsmul_twist]
    exact (HomBimodule.smul_rsmul_twist r' (AddHomGroup.twist a) (AddHomGroup.twist s)).symm
  have ha2 : RegularCompatAddGroup.twistAddEquiv A
      (RegularCompatAddGroup.twistAddEquiv A
        ⟨(AddHomGroup.twistEquiv A).symm (r' • AddHomGroup.twist a)⟩) =
      ⟨AddHomGroup.twist (r' • AddHomGroup.twist a)⟩ := by
    ext
    change AddHomGroup.twist (AddHomGroup.twist ((AddHomGroup.twistEquiv A).symm
        (r' • AddHomGroup.twist a))) = _
    rw [AddHomGroup.twist_twistEquiv_symm]
  have hb1 : RegularCompatAddGroup.twistAddEquiv B
      (RegularCompatAddGroup.twistAddEquiv B ⟨AddHomGroup.twist b⟩) =
      ⟨AddHomGroup.twist (AddHomGroup.twist^[2] b)⟩ := rfl
  have hb2 : RegularCompatAddGroup.twistAddEquiv B
      (RegularCompatAddGroup.twistAddEquiv B ⟨s • b⟩) =
      ⟨AddHomGroup.twist^[2] s • AddHomGroup.twist^[2] b⟩ := by
    ext
    exact LeftHomModule.iterate_twist_smul 2 s b
  rw [ha1, hb1, ha2, hb2]

/-- Induced scalar action of `r : R` on the quotient tensor product. -/
noncomputable def compatSmulQuot (r : R) :
    ((RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) ⧸ relSubgroup S A B) →+
      ((RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) ⧸ relSubgroup S A B) :=
  QuotientAddGroup.map (relSubgroup S A B) (relSubgroup S A B)
    (compatSmulTensor r) (relSubgroup_le_comap_compatSmul S r)

theorem compatSmulQuot_mk (r : R)
    (x : RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) :
    compatSmulQuot S r (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (compatSmulTensor r x) :=
  QuotientAddGroup.map_mk _ _ _ _ x

theorem compatSmulQuot_twist (r : R)
    (q : (RegularCompatAddGroup A ⊗[ℤ] RegularCompatAddGroup B) ⧸ relSubgroup S A B) :
    twistQuotHom S A B (compatSmulQuot S r q) =
      compatSmulQuot S (AddHomGroup.twist r) (twistQuotHom S A B q) := by
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    rw [compatSmulQuot_mk, twistQuotHom_mk, twistQuotHom_mk, compatSmulQuot_mk,
      twistTensor_compatSmulTensor]

end QuotSmul

variable {S : Type*} [UnitaryHomRingType1 S] [IsAlphaHomRingType1 S]
  [RightHomModule S A] [HomBimodule R S A] [LeftHomModule S B]

/-- Left scalar multiplication `r • x` on `HomTensorProduct S A B` (`main.tex:2775`, repaired
with `r • (a ⊗ₜₕ b) = (r • a) ⊗ₜₕ β_B b`). -/
@[instance_reducible]
noncomputable instance instSMul : SMul R (HomTensorProduct S A B) where
  smul r x := ⟨twistQuotHom S A B (compatSmulQuot S r x.val)⟩

private theorem val_smul_def (r : R) (x : HomTensorProduct S A B) :
    (r • x).val = twistQuotHom S A B (compatSmulQuot S r x.val) := rfl

@[simp]
theorem smul_tmap (r : R) (a : A) (b : B) :
    r • (a ⊗ₜₕ b : HomTensorProduct S A B) = (r • a) ⊗ₜₕ AddHomGroup.twist b := by
  ext
  rw [val_smul_def]
  change twistQuotHom S A B
      (compatSmulQuot S r (QuotientAddGroup.mk ((⟨a⟩ : RegularCompatAddGroup A) ⊗ₜ[ℤ] ⟨b⟩))) =
    QuotientAddGroup.mk ((⟨r • a⟩ : RegularCompatAddGroup A) ⊗ₜ[ℤ] ⟨AddHomGroup.twist b⟩)
  rw [compatSmulQuot_mk, compatSmulTensor_tmul, twistQuotHom_mk, twistTensor_tmul]
  congr 1; congr 1
  ext; simp

/-- Left Hom-distributivity of `R` over addition on `HomTensorProduct S A B`. -/
theorem left_smul_add_eq (r : R) (x y : HomTensorProduct S A B) :
    AddHomGroup.twist r • (x + y) = r • x + r • y := by
  ext
  rw [val_smul_def, val_add, val_add, val_smul_def, val_smul_def]
  rw [← compatSmulQuot_twist S r (x.val + y.val), map_add, map_add]

/-- Right Hom-distributivity of addition in `R` over the action on `HomTensorProduct S A B`. -/
theorem add_smul_twist_eq (r₁ r₂ : R) (x : HomTensorProduct S A B) :
    (r₁ + r₂) • AddHomGroup.twist x = r₁ • x + r₂ • x := by
  ext
  rcases x with ⟨q⟩
  rw [val_smul_def, val_twist, val_add, val_smul_def, val_smul_def]
  apply congrArg (twistQuotHom S A B)
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    rw [twistQuotHom_mk, compatSmulQuot_mk, compatSmulQuot_mk, compatSmulQuot_mk,
      ← map_add (twistQuotHom S A B), ← QuotientAddGroup.mk_add, twistQuotHom_mk]
    apply congrArg QuotientAddGroup.mk
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [twistTensor_tmul, compatSmulTensor_tmul, compatSmulTensor_tmul,
        compatSmulTensor_tmul, map_add (twistTensor A B), twistTensor_tmul, twistTensor_tmul,
        ← TensorProduct.add_tmul]
      refine congrArg (· ⊗ₜ[ℤ] RegularCompatAddGroup.twistAddEquiv B b) ?_
      ext
      apply AddHomGroup.twist_injective
      rw [AddHomGroup.twist_twistEquiv_symm, ← RegularCompatAddGroup.hom_add_eq,
        RegularCompatAddGroup.val_twistAddEquiv, RegularCompatAddGroup.val_twistAddEquiv,
        LeftHomModule.add_smul_twist]
      simp
    | add u v ihu ihv =>
      simp only [map_add]
      rw [ihu, ihv]
      simp only [map_add]
      abel

/-- Hom-associativity of the left `R`-action on `HomTensorProduct S A B`. -/
theorem mul_smul_twist_eq (r₁ r₂ : R) (x : HomTensorProduct S A B) :
    (r₁ * r₂) • AddHomGroup.twist x = AddHomGroup.twist r₁ • (r₂ • x) := by
  ext
  rcases x with ⟨q⟩
  rw [val_smul_def, val_twist, val_smul_def, val_smul_def]
  apply congrArg (twistQuotHom S A B)
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    rw [twistQuotHom_mk, compatSmulQuot_mk, compatSmulQuot_mk, twistQuotHom_mk,
      compatSmulQuot_mk]
    apply congrArg QuotientAddGroup.mk
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [twistTensor_tmul, compatSmulTensor_tmul, compatSmulTensor_tmul, twistTensor_tmul,
        compatSmulTensor_tmul]
      refine congrArg (· ⊗ₜ[ℤ] RegularCompatAddGroup.twistAddEquiv B b) ?_
      ext
      simp [LeftHomModule.mul_smul_twist]
    | add u v ihu ihv => simp only [map_add, ihu, ihv]

/-- Left Hom-unitarity of `1 : R` acting on `HomTensorProduct S A B`. -/
theorem one_smul_hom_eq (x : HomTensorProduct S A B) :
    (1 : R) • x = AddHomGroup.twist x := by
  ext
  rcases x with ⟨q⟩
  rw [val_smul_def, val_twist]
  apply congrArg (twistQuotHom S A B)
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    rw [compatSmulQuot_mk]
    apply congrArg QuotientAddGroup.mk
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [compatSmulTensor_tmul]
      congr 1
      ext
      simp
    | add u v ihu ihv => simp only [map_add, ihu, ihv]

/-- Formalization of Proposition L2775 (`main.tex:2775`), repaired with
`r • (a ⊗ₜₕ b) = (r • a) ⊗ₜₕ β_B b` and holding for any unitary `α`-Hom-rings `R`, `S` without
regularity on `R` or `S`. -/
noncomputable instance instLeftHomModule : LeftHomModule R (HomTensorProduct S A B) where
  smul := (· • ·)
  left_smul_add := left_smul_add_eq
  add_smul_twist := add_smul_twist_eq
  mul_smul_twist := mul_smul_twist_eq
  one_smul_hom := one_smul_hom_eq

end LeftAction

/-- Counterexample to Proposition L2775 (`main.tex:2775–2787`): over `R = S = A = ℤ_{id}` and
`B = ℤ_{-id}` (`n • b = ⟨-(n.val * b.val)⟩`), `(1 : A) ⊗ₜₕ ⟨1⟩ ≠ 0` and
`((1 : R) • 1) ⊗ₜₕ ⟨1⟩ ≠ twist (1 ⊗ₜₕ ⟨1⟩)`, refuting `r • (a ⊗ₜₕ b) = (r • a) ⊗ₜₕ b`. -/
theorem propL2775_counterexample :
    let R := TwistHomRingType1 (RingHom.id ℤ) (RingHom.id ℤ)
    let B := AddTwistHomGroup (-AddMonoidHom.id ℤ)
    have hreg : IsRegularAddHomGroup B := AddTwistHomGroup.isRegular_iff.mpr
      ⟨fun _ _ h => neg_injective (by simpa using h), fun b => ⟨-b, by simp⟩⟩
    have hβ : Fact (∀ (a m : ℤ),
        (-AddMonoidHom.id ℤ) (a • m) = (RingHom.id ℤ) a • (-AddMonoidHom.id ℤ) m) :=
      ⟨fun a m => by simp⟩
    (HomTensorProduct.tmap (R := R) (1 : R) (⟨1⟩ : B) ≠ 0) ∧
      (HomTensorProduct.tmap (R := R) ((1 : R) • (1 : R)) (⟨1⟩ : B) ≠
        AddHomGroup.twist (HomTensorProduct.tmap (R := R) (1 : R) (⟨1⟩ : B))) ∧
      ¬ ∃ (instL : LeftHomModule R (HomTensorProduct R R B)),
        ∀ (r a : R) (b : B),
          @HSMul.hSMul R (HomTensorProduct R R B) (HomTensorProduct R R B)
            (@instHSMul _ _ instL.toSMul) r (a ⊗ₜₕ b) = (r • a) ⊗ₜₕ b := by
  intro R B hreg hβ
  let f : HomRBilinear R R B B :=
    { toFun := fun a b => ⟨a.val * b.val⟩
      map_add_left' := fun a₁ a₂ b => by
        ext; change (a₁.val + a₂.val) * (-b.val) = -(a₁.val * b.val + a₂.val * b.val); ring
      map_add_right' := fun a b₁ b₂ => by
        ext; change a.val * (-(b₁.val + b₂.val)) = -(a.val * b₁.val + a.val * b₂.val); ring
      map_twist' := fun a b => by ext; change a.val * (-b.val) = -(a.val * b.val); ring
      map_smul_right' := fun a r b => by
        ext
        dsimp only
        rw [RightHomModule.self_rsmul]
        have hrb : (r • b).val = -(r.val * b.val) := by
          rw [val_smul_twistHomRingType1 (α := RingHom.id ℤ) (β := -AddMonoidHom.id ℤ) r b]
          simp
        have htb : (AddHomGroup.twist b).val = -b.val :=
          AddTwistHomGroup.val_twist b
        have hta : (AddHomGroup.twist a).val = a.val := rfl
        have har : (a * r).val = a.val * r.val := rfl
        change (a * r).val * (AddHomGroup.twist b).val = (AddHomGroup.twist a).val * (r • b).val
        rw [har, htb, hta, hrb]
        ring }
  let F : HomTensorProduct R R B →ₐₕ B := HomTensorProduct.lift f
  have hne0 : HomTensorProduct.tmap (R := R) (1 : R) (⟨1⟩ : B) ≠ 0 := by
    intro h
    have hv := congrArg (fun x => (F x).val) h
    have hz : F 0 = 0 := F.map_zero
    have hl : F (HomTensorProduct.tmap (R := R) (1 : R) (⟨1⟩ : B)) = f 1 ⟨1⟩ :=
      HomTensorProduct.lift_tmap f 1 ⟨1⟩
    rw [hl, hz] at hv
    change (1 : ℤ) * 1 = 0 at hv; omega
  have hne_tw : HomTensorProduct.tmap (R := R) ((1 : R) • (1 : R)) (⟨1⟩ : B) ≠
      AddHomGroup.twist (HomTensorProduct.tmap (R := R) (1 : R) (⟨1⟩ : B)) := by
    intro h
    have hv := congrArg (fun x => (F x).val) h
    rw [F.map_twist, HomTensorProduct.lift_tmap, HomTensorProduct.lift_tmap] at hv
    change (1 : ℤ) * 1 * 1 = -((1 : ℤ) * 1) at hv; omega
  refine ⟨hne0, hne_tw, ?_⟩
  rintro ⟨instL, hact⟩
  exact hne_tw ((hact 1 1 ⟨1⟩).symm.trans (instL.one_smul_hom _))

end LeftActionAndCounterexample

end HomTensorProduct

section CounterexampleL2766

private noncomputable def sqPolyEnd : Polynomial ℤ →+* Polynomial ℤ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)

private lemma sqPolyEnd_coeff_one (p : Polynomial ℤ) : (sqPolyEnd p).coeff 1 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, sqPolyEnd, map_mul, map_pow,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, ← pow_mul,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · omega
    · rfl

private noncomputable abbrev NonRegPolyHomRing : Type :=
  TwistHomRingType1 sqPolyEnd sqPolyEnd

private lemma nonRegPolyHomRing_not_regular :
    ¬ IsRegularHomRingType1 NonRegPolyHomRing := by
  intro hreg
  obtain ⟨r, hr⟩ := hreg.bijective_twist.2 ⟨Polynomial.X⟩
  have h1 := congrArg (fun x : NonRegPolyHomRing => x.val.coeff 1) hr
  change (sqPolyEnd r.val).coeff 1 = (Polynomial.X : Polynomial ℤ).coeff 1 at h1
  rw [sqPolyEnd_coeff_one, Polynomial.coeff_X_one] at h1
  omega

private def mulTwoRatEquiv : ℚ ≃ ℚ where
  toFun q := 2 * q
  invFun q := q / 2
  left_inv q := by linarith
  right_inv q := by linarith

private noncomputable def doubleRatHom : (ℚ →₀ ℤ) ≃+ (ℚ →₀ ℤ) :=
  Finsupp.domCongr mulTwoRatEquiv

private lemma doubleRatHom_single (q : ℚ) (c : ℤ) :
    doubleRatHom (Finsupp.single q c) = Finsupp.single (2 * q) c := by
  simp only [doubleRatHom, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
  rfl

private noncomputable def shiftOneRatHom : Module.End ℤ (ℚ →₀ ℤ) :=
  (Finsupp.domCongr (Equiv.addRight (1 : ℚ))).toAddMonoidHom.toIntLinearMap

private lemma shiftOneRatHom_single (q : ℚ) (c : ℤ) :
    shiftOneRatHom (Finsupp.single q c) = Finsupp.single (q + 1) c := by
  change (Finsupp.domCongr (Equiv.addRight (1 : ℚ))) (Finsupp.single q c) = _
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
  rfl

private noncomputable def polyRatAct : Polynomial ℤ →ₐ[ℤ] Module.End ℤ (ℚ →₀ ℤ) :=
  Polynomial.aeval shiftOneRatHom

private lemma doubleRatHom_shiftOneRatHom (m : ℚ →₀ ℤ) :
    doubleRatHom (shiftOneRatHom m) = shiftOneRatHom (shiftOneRatHom (doubleRatHom m)) := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add q c f _ _ ih =>
    simp only [map_add, ih, doubleRatHom_single, shiftOneRatHom_single]
    congr 2
    ring

private lemma doubleRatHom_polyRatAct (p : Polynomial ℤ) (m : ℚ →₀ ℤ) :
    doubleRatHom (polyRatAct p m) = polyRatAct (sqPolyEnd p) (doubleRatHom m) := by
  induction p using Polynomial.induction_on' generalizing m with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp m, hq m]
  | monomial n a =>
    have hpow : ∀ (k : ℕ) (x : ℚ →₀ ℤ),
        doubleRatHom ((shiftOneRatHom ^ k) x) = (shiftOneRatHom ^ (2 * k)) (doubleRatHom x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [pow_succ', mul_apply_eq_comp, doubleRatHom_shiftOneRatHom, ih,
          show 2 * (k + 1) = 1 + (1 + 2 * k) by omega, pow_add, pow_add, pow_one,
          mul_apply_eq_comp, mul_apply_eq_comp]
    have hsq : sqPolyEnd (Polynomial.C a * Polynomial.X ^ n) =
        Polynomial.C a * Polynomial.X ^ (2 * n) := by
      rw [sqPolyEnd, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X, ← pow_mul]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, hsq]
    simp only [polyRatAct, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      mul_apply_eq_comp, Module.algebraMap_end_apply, map_zsmul, hpow n m]

private noncomputable abbrev RatDoubleHomGroup : Type :=
  AddTwistHomGroup doubleRatHom.toAddMonoidHom

private noncomputable local instance instRatDoubleRegular :
    IsRegularAddHomGroup RatDoubleHomGroup :=
  AddTwistHomGroup.isRegular_iff.mpr doubleRatHom.bijective

private noncomputable local instance instRatDoubleLeftModule :
    LeftHomModule NonRegPolyHomRing RatDoubleHomGroup where
  smul r m := ⟨doubleRatHom (polyRatAct r.val m.val)⟩
  left_smul_add r m₁ m₂ := by
    apply AddTwistHomGroup.ext
    change doubleRatHom (polyRatAct (sqPolyEnd r.val) (doubleRatHom (m₁.val + m₂.val))) =
      doubleRatHom (doubleRatHom (polyRatAct r.val m₁.val) +
        doubleRatHom (polyRatAct r.val m₂.val))
    rw [← doubleRatHom_polyRatAct, map_add, map_add, map_add]
  add_smul_twist r₁ r₂ m := by
    apply AddTwistHomGroup.ext
    change doubleRatHom (polyRatAct (sqPolyEnd (r₁.val + r₂.val)) (doubleRatHom m.val)) =
      doubleRatHom (doubleRatHom (polyRatAct r₁.val m.val) +
        doubleRatHom (polyRatAct r₂.val m.val))
    rw [← doubleRatHom_polyRatAct, map_add, LinearMap.add_apply, map_add, map_add]
  mul_smul_twist r₁ r₂ m := by
    apply AddTwistHomGroup.ext
    change doubleRatHom (polyRatAct (sqPolyEnd (r₁.val * r₂.val)) (doubleRatHom m.val)) =
      doubleRatHom (polyRatAct (sqPolyEnd r₁.val) (doubleRatHom (polyRatAct r₂.val m.val)))
    rw [← doubleRatHom_polyRatAct, map_mul, mul_apply_eq_comp, doubleRatHom_polyRatAct]
  one_smul_hom m := by
    apply AddTwistHomGroup.ext
    change doubleRatHom (polyRatAct 1 m.val) = doubleRatHom m.val
    rw [map_one]
    rfl

private noncomputable local instance instRatDoubleRightModule :
    RightHomModule NonRegPolyHomRing RatDoubleHomGroup where
  rsmul m r := r • m
  rsmul_add m₁ m₂ r := LeftHomModule.left_smul_add r m₁ m₂
  rsmul_add_ring m r₁ r₂ := LeftHomModule.add_smul_twist r₁ r₂ m
  rsmul_mul m r₁ r₂ := by
    change (r₁ * r₂) • AddHomGroup.twist m = AddHomGroup.twist r₂ • (r₁ • m)
    rw [IsCommHomRing.mul_comm r₁ r₂, LeftHomModule.mul_smul_twist]
  rsmul_one m := LeftHomModule.one_smul_hom m

private noncomputable def unsatRelSubgroup :
    AddSubgroup (RegularCompatAddGroup RatDoubleHomGroup ⊗[ℤ]
      RegularCompatAddGroup RatDoubleHomGroup) :=
  AddSubgroup.closure
    (HomTensorProduct.relGens NonRegPolyHomRing RatDoubleHomGroup RatDoubleHomGroup)

private lemma unsatRelSubgroup_le_comap_twist :
    unsatRelSubgroup ≤
      unsatRelSubgroup.comap
        (HomTensorProduct.twistTensor RatDoubleHomGroup
          RatDoubleHomGroup).toLinearMap.toAddMonoidHom := by
  rw [unsatRelSubgroup, AddSubgroup.closure_le]
  rintro _ ⟨r, a, b, rfl⟩
  change HomTensorProduct.twistTensor RatDoubleHomGroup RatDoubleHomGroup (_ - _) ∈
    AddSubgroup.closure _
  rw [map_sub, HomTensorProduct.twistTensor_tmul, HomTensorProduct.twistTensor_tmul]
  have h1 : RegularCompatAddGroup.twistAddEquiv RatDoubleHomGroup ⟨a ◂ r⟩ =
      ⟨AddHomGroup.twist a ◂ AddHomGroup.twist r⟩ := by
    apply RegularCompatAddGroup.ext; exact RightHomModule.rsmul_twist a r
  have h2 : RegularCompatAddGroup.twistAddEquiv RatDoubleHomGroup ⟨r • b⟩ =
      ⟨AddHomGroup.twist r • AddHomGroup.twist b⟩ := by
    apply RegularCompatAddGroup.ext; exact LeftHomModule.twist_smul r b
  rw [h1, h2]
  exact AddSubgroup.subset_closure
    ⟨AddHomGroup.twist r, AddHomGroup.twist a, AddHomGroup.twist b, rfl⟩

private noncomputable def unsatTwistQuotHom :
    ((RegularCompatAddGroup RatDoubleHomGroup ⊗[ℤ] RegularCompatAddGroup RatDoubleHomGroup) ⧸
        unsatRelSubgroup) →+
      ((RegularCompatAddGroup RatDoubleHomGroup ⊗[ℤ] RegularCompatAddGroup RatDoubleHomGroup) ⧸
        unsatRelSubgroup) :=
  QuotientAddGroup.map unsatRelSubgroup unsatRelSubgroup
    (HomTensorProduct.twistTensor RatDoubleHomGroup RatDoubleHomGroup).toLinearMap.toAddMonoidHom
    unsatRelSubgroup_le_comap_twist

private noncomputable abbrev UnsatHomTensor : Type :=
  AddTwistHomGroup unsatTwistQuotHom

private noncomputable def unsatTmap :
    HomRBilinear NonRegPolyHomRing RatDoubleHomGroup RatDoubleHomGroup UnsatHomTensor where
  toFun a b := ⟨QuotientAddGroup.mk ((⟨a⟩ : RegularCompatAddGroup RatDoubleHomGroup) ⊗ₜ[ℤ] ⟨b⟩)⟩
  map_add_left' a₁ a₂ b := by
    ext
    change QuotientAddGroup.mk ((⟨a₁ + a₂⟩ : RegularCompatAddGroup RatDoubleHomGroup) ⊗ₜ[ℤ]
        ⟨AddHomGroup.twist b⟩) =
      unsatTwistQuotHom (QuotientAddGroup.mk (⟨a₁⟩ ⊗ₜ[ℤ] ⟨b⟩) +
        QuotientAddGroup.mk (⟨a₂⟩ ⊗ₜ[ℤ] ⟨b⟩))
    rw [← QuotientAddGroup.mk_add, unsatTwistQuotHom, QuotientAddGroup.map_mk,
      ← TensorProduct.add_tmul]
    simp only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      HomTensorProduct.twistTensor_tmul]
    congr 2
    apply RegularCompatAddGroup.ext; exact RegularCompatAddGroup.hom_add_eq ⟨a₁⟩ ⟨a₂⟩
  map_add_right' a b₁ b₂ := by
    ext
    change QuotientAddGroup.mk ((⟨AddHomGroup.twist a⟩ : RegularCompatAddGroup RatDoubleHomGroup)
        ⊗ₜ[ℤ] ⟨b₁ + b₂⟩) =
      unsatTwistQuotHom (QuotientAddGroup.mk (⟨a⟩ ⊗ₜ[ℤ] ⟨b₁⟩) +
        QuotientAddGroup.mk (⟨a⟩ ⊗ₜ[ℤ] ⟨b₂⟩))
    rw [← QuotientAddGroup.mk_add, unsatTwistQuotHom, QuotientAddGroup.map_mk,
      ← TensorProduct.tmul_add]
    simp only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      HomTensorProduct.twistTensor_tmul]
    congr 2
    apply RegularCompatAddGroup.ext; exact RegularCompatAddGroup.hom_add_eq ⟨b₁⟩ ⟨b₂⟩
  map_twist' a b := by
    ext
    change QuotientAddGroup.mk ((⟨AddHomGroup.twist a⟩ : RegularCompatAddGroup RatDoubleHomGroup)
        ⊗ₜ[ℤ] ⟨AddHomGroup.twist b⟩) =
      unsatTwistQuotHom (QuotientAddGroup.mk (⟨a⟩ ⊗ₜ[ℤ] ⟨b⟩))
    rw [unsatTwistQuotHom, QuotientAddGroup.map_mk]
    simp only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      HomTensorProduct.twistTensor_tmul]
    rfl
  map_smul_right' a r b := by
    ext
    change QuotientAddGroup.mk
        ((⟨a ◂ r⟩ : RegularCompatAddGroup RatDoubleHomGroup) ⊗ₜ[ℤ]
          (⟨AddHomGroup.twist b⟩ : RegularCompatAddGroup RatDoubleHomGroup)) =
      QuotientAddGroup.mk
        ((⟨AddHomGroup.twist a⟩ : RegularCompatAddGroup RatDoubleHomGroup) ⊗ₜ[ℤ]
          (⟨r • b⟩ : RegularCompatAddGroup RatDoubleHomGroup))
    rw [QuotientAddGroup.eq_iff_sub_mem]
    exact AddSubgroup.subset_closure ⟨r, a, b, rfl⟩

private def isEvenDec (q : ℚ) : Bool :=
  decide (q.den = 1 ∧ q.num % 2 = 0)

private def isOddDec (q : ℚ) : Bool :=
  decide (q.den = 1 ∧ q.num % 2 ≠ 0)

private lemma isEvenDec_eq_true_iff (q : ℚ) :
    isEvenDec q = true ↔ ∃ k : ℤ, q = ((2 * k : ℤ) : ℚ) := by
  rw [isEvenDec, decide_eq_true_eq]
  refine ⟨fun ⟨hd, hn⟩ => ⟨q.num / 2, ?_⟩, fun ⟨k, hk⟩ => ?_⟩
  · have hq := Rat.num_div_den q
    rw [hd] at hq
    simp only [Nat.cast_one, div_one] at hq
    rw [← hq]
    exact_mod_cast (show q.num = 2 * (q.num / 2) by omega)
  · subst hk
    simp only [Rat.den_intCast, Rat.num_intCast, true_and]
    omega

private lemma isOddDec_eq_true_iff (q : ℚ) :
    isOddDec q = true ↔ ∃ k : ℤ, q = ((2 * k + 1 : ℤ) : ℚ) := by
  rw [isOddDec, decide_eq_true_eq]
  refine ⟨fun ⟨hd, hn⟩ => ⟨q.num / 2, ?_⟩, fun ⟨k, hk⟩ => ?_⟩
  · have hq := Rat.num_div_den q
    rw [hd] at hq
    simp only [Nat.cast_one, div_one] at hq
    rw [← hq]
    exact_mod_cast (show q.num = 2 * (q.num / 2) + 1 by omega)
  · subst hk
    simp only [Rat.den_intCast, Rat.num_intCast, true_and]
    omega

private lemma isEvenDec_double_add_one (q : ℚ) :
    isEvenDec (2 * (q + 1)) = isEvenDec (2 * q) := by
  rw [Bool.eq_iff_iff, isEvenDec_eq_true_iff, isEvenDec_eq_true_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; push_cast at hk ⊢; linarith
  · rintro ⟨k, hk⟩; refine ⟨k + 1, ?_⟩; push_cast at hk ⊢; linarith

private lemma isOddDec_double_add_one (q : ℚ) :
    isOddDec (2 * (q + 1)) = isOddDec (2 * q) := by
  rw [Bool.eq_iff_iff, isOddDec_eq_true_iff, isOddDec_eq_true_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; push_cast at hk ⊢; linarith
  · rintro ⟨k, hk⟩; refine ⟨k + 1, ?_⟩; push_cast at hk ⊢; linarith

private noncomputable def ratCoeffHom (cond : ℚ → Bool) : (ℚ →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun q => if cond q then AddMonoidHom.id ℤ else 0

private lemma ratCoeffHom_single (cond : ℚ → Bool) (q : ℚ) (c : ℤ) :
    ratCoeffHom cond (Finsupp.single q c) = if cond q then c else 0 := by
  simp only [ratCoeffHom, Finsupp.liftAddHom_apply, Finsupp.sum_single_index, map_zero]
  split_ifs <;> rfl

private lemma ratCoeffHom_double_polyRatAct (cond : ℚ → Bool)
    (hcond : ∀ q, cond (2 * (q + 1)) = cond (2 * q)) (p : Polynomial ℤ) (m : ℚ →₀ ℤ) :
    ratCoeffHom cond (doubleRatHom (polyRatAct p m)) =
      p.eval 1 * ratCoeffHom cond (doubleRatHom m) := by
  have hshift : ∀ x : ℚ →₀ ℤ,
      ratCoeffHom cond (doubleRatHom (shiftOneRatHom x)) = ratCoeffHom cond (doubleRatHom x) := by
    intro x
    induction x using Finsupp.induction with
    | zero => simp
    | single_add q c f _ _ ih =>
      simp only [map_add, ih, shiftOneRatHom_single, doubleRatHom_single, ratCoeffHom_single,
        hcond q]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_mul]
  | monomial n a =>
    have hpow : ∀ (k : ℕ) (x : ℚ →₀ ℤ),
        ratCoeffHom cond (doubleRatHom ((shiftOneRatHom ^ k) x)) =
          ratCoeffHom cond (doubleRatHom x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih => intro x; rw [pow_succ', mul_apply_eq_comp, hshift, ih]
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [polyRatAct, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      mul_apply_eq_comp, Module.algebraMap_end_apply, map_zsmul, zsmul_eq_mul, Int.cast_id,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one, hpow n m]

private noncomputable abbrev chiOdd : (ℚ →₀ ℤ) →+ ℤ := ratCoeffHom isOddDec
private noncomputable abbrev chiEven : (ℚ →₀ ℤ) →+ ℤ := ratCoeffHom isEvenDec

private lemma ratDouble_rsmul (a : RatDoubleHomGroup) (r : NonRegPolyHomRing) :
    a ◂ r = r • a := rfl

private lemma compatRatDouble_add_val
    (x y : RegularCompatAddGroup RatDoubleHomGroup) :
    (x + y).val.val = x.val.val + y.val.val :=
  (doubleRatHom.injective (congrArg AddTwistHomGroup.val
    (RegularCompatAddGroup.hom_add_eq x y))).symm

private noncomputable def oddEvenCompatHom :
    RegularCompatAddGroup RatDoubleHomGroup →+ RegularCompatAddGroup RatDoubleHomGroup →+ ℤ where
  toFun a :=
    { toFun := fun b => chiOdd a.val.val * chiEven b.val.val
      map_zero' := by change chiOdd a.val.val * chiEven (0 : ℚ →₀ ℤ) = 0; simp
      map_add' := fun b₁ b₂ => by rw [compatRatDouble_add_val, map_add, mul_add] }
  map_zero' := by ext b; change chiOdd (0 : ℚ →₀ ℤ) * chiEven b.val.val = 0; simp
  map_add' a₁ a₂ := by
    ext b
    change chiOdd (a₁ + a₂).val.val * chiEven b.val.val =
      chiOdd a₁.val.val * chiEven b.val.val + chiOdd a₂.val.val * chiEven b.val.val
    rw [compatRatDouble_add_val, map_add, add_mul]

private noncomputable def oddEvenTensorHom :
    (RegularCompatAddGroup RatDoubleHomGroup ⊗[ℤ] RegularCompatAddGroup RatDoubleHomGroup) →+ ℤ :=
  TensorProduct.liftAddHom oddEvenCompatHom fun r a b => by
    have h1 : oddEvenCompatHom (r • a) b = r • oddEvenCompatHom a b := by
      rw [AddMonoidHom.map_zsmul]; rfl
    have h2 : oddEvenCompatHom a (r • b) = r • oddEvenCompatHom a b :=
      AddMonoidHom.map_zsmul (oddEvenCompatHom a) r b
    exact h1.trans h2.symm

private lemma unsatRelSubgroup_le_ker_oddEven :
    unsatRelSubgroup ≤ oddEvenTensorHom.ker := by
  rw [unsatRelSubgroup, AddSubgroup.closure_le]
  rintro _ ⟨r, a, b, rfl⟩
  change oddEvenTensorHom (_ - _) = 0
  rw [map_sub, oddEvenTensorHom, TensorProduct.liftAddHom_tmul, TensorProduct.liftAddHom_tmul]
  change chiOdd (a ◂ r).val * chiEven (AddHomGroup.twist b).val -
      chiOdd (AddHomGroup.twist a).val * chiEven (r • b).val = 0
  rw [ratDouble_rsmul]
  have ha1 : (r • a).val = doubleRatHom (polyRatAct r.val a.val) := rfl
  have hb1 : (AddHomGroup.twist b).val = doubleRatHom b.val := rfl
  have ha2 : (AddHomGroup.twist a).val = doubleRatHom a.val := rfl
  have hb2 : (r • b).val = doubleRatHom (polyRatAct r.val b.val) := rfl
  rw [ha1, hb1, ha2, hb2,
    ratCoeffHom_double_polyRatAct isOddDec isOddDec_double_add_one,
    ratCoeffHom_double_polyRatAct isEvenDec isEvenDec_double_add_one]
  ring

/-- Counterexample to the literal universal property in `main.tex:2766–2774`: over the
non-regular unitary `α`-Hom-ring `ℤ[X]` (`α(p(X)) = p(X²)`) and regular bimodule on `ℚ →₀ ℤ`
(`β(e_q) = e_{2q}` and `X • e_q = e_{2(q+1)}`), no regular abelian Hom-group `T` with
`τ : HomRBilinear R A A T` can factor every Hom-`R`-bilinear map into an arbitrary (non-regular)
abelian Hom-group `C`. -/
theorem defL2766_nonRegularCodomain_counterexample :
    ∃ (R : Type) (_ : UnitaryHomRingType1 R) (_ : IsAlphaHomRingType1 R)
        (A : Type) (_ : AddHomGroup A) (_ : IsAddCommHomGroup A) (_ : IsRegularAddHomGroup A)
        (_ : RightHomModule R A) (_ : LeftHomModule R A),
      (1 : R) ≠ 0 ∧ (∃ r : R, ∃ a : A, a ◂ r ≠ 0 ∧ r • a ≠ 0) ∧
        ¬ IsRegularHomRingType1 R ∧
        ∀ (T : Type u) [AddHomGroup T] [IsAddCommHomGroup T] [IsRegularAddHomGroup T]
          (τ : HomRBilinear R A A T),
          ¬ ∀ (C : Type) [AddHomGroup C] [IsAddCommHomGroup C] (f : HomRBilinear R A A C),
            ∃! g : T →ₐₕ C, ∀ a b, g (τ a b) = f a b := by
  let e0 : RatDoubleHomGroup := ⟨Finsupp.single 0 1⟩
  let e1 : RatDoubleHomGroup := ⟨Finsupp.single 1 1⟩
  let rX : NonRegPolyHomRing := ⟨Polynomial.X⟩
  have hrXe0 : rX • e0 = AddHomGroup.twist e1 := by
    apply AddTwistHomGroup.ext
    change doubleRatHom (polyRatAct Polynomial.X (Finsupp.single 0 1)) =
      doubleRatHom (Finsupp.single 1 1)
    congr 1
    simp [polyRatAct, shiftOneRatHom_single]
  have he01 : e0 ◂ rX = AddHomGroup.twist e1 := (ratDouble_rsmul e0 rX).trans hrXe0
  have h1ne0 : (1 : NonRegPolyHomRing) ≠ 0 := by
    intro h
    have hv := congrArg TwistHomRingType1.val h
    change (1 : Polynomial ℤ) = 0 at hv
    exact one_ne_zero hv
  have hact_ne0 : e0 ◂ rX ≠ 0 ∧ rX • e0 ≠ 0 := by
    have hne : AddHomGroup.twist e1 ≠ (0 : RatDoubleHomGroup) := by
      intro h
      have hv := congrArg (fun x : RatDoubleHomGroup => x.val 2) h
      change doubleRatHom (Finsupp.single 1 1) 2 = 0 at hv
      rw [doubleRatHom_single, mul_one, Finsupp.single_eq_same] at hv
      omega
    rw [he01, hrXe0]
    exact ⟨hne, hne⟩
  refine ⟨NonRegPolyHomRing, inferInstance, inferInstance, RatDoubleHomGroup, inferInstance,
    inferInstance, inferInstance, instRatDoubleRightModule, instRatDoubleLeftModule, h1ne0,
    ⟨rX, e0, hact_ne0⟩, nonRegPolyHomRing_not_regular, ?_⟩
  intro T _ _ hregT τ h_univ
  have h_tau_tw : AddHomGroup.twist (τ e1 e0) = AddHomGroup.twist (τ e0 e1) := by
    calc
      AddHomGroup.twist (τ e1 e0)
          = τ (AddHomGroup.twist e1) (AddHomGroup.twist e0) := (τ.map_twist e1 e0).symm
      _ = τ (e0 ◂ rX) (AddHomGroup.twist e0) := by rw [he01]
      _ = τ (AddHomGroup.twist e0) (rX • e0) := τ.map_smul_right e0 rX e0
      _ = τ (AddHomGroup.twist e0) (AddHomGroup.twist e1) := by rw [hrXe0]
      _ = AddHomGroup.twist (τ e0 e1) := τ.map_twist e0 e1
  have h_tau_eq : τ e1 e0 = τ e0 e1 := @AddHomGroup.twist_injective T _ hregT _ _ h_tau_tw
  obtain ⟨g, hg, _⟩ := h_univ UnsatHomTensor unsatTmap
  have h_unsat_eq : unsatTmap e1 e0 = unsatTmap e0 e1 := by
    rw [← hg e1 e0, h_tau_eq, hg e0 e1]
  have hval := congrArg
    (QuotientAddGroup.lift unsatRelSubgroup oddEvenTensorHom unsatRelSubgroup_le_ker_oddEven ∘
      AddTwistHomGroup.val) h_unsat_eq
  change oddEvenTensorHom (⟨e1⟩ ⊗ₜ[ℤ] ⟨e0⟩) = oddEvenTensorHom (⟨e0⟩ ⊗ₜ[ℤ] ⟨e1⟩) at hval
  simp only [oddEvenTensorHom, TensorProduct.liftAddHom_tmul] at hval
  change chiOdd (Finsupp.single 1 1) * chiEven (Finsupp.single 0 1) =
    chiOdd (Finsupp.single 0 1) * chiEven (Finsupp.single 1 1) at hval
  simp only [chiOdd, chiEven, ratCoeffHom_single] at hval
  have he1 : isEvenDec 1 = false := by decide
  have he0 : isEvenDec 0 = true := by decide
  have ho1 : isOddDec 1 = true := by decide
  have ho0 : isOddDec 0 = false := by decide
  rw [ho1, he0, ho0, he1] at hval
  simp at hval

/-- Non-vacuity witness for saturated `HomTensorProduct`: even over a non-regular unitary
`α`-Hom-ring `R` (`¬ IsRegularHomRingType1 R`), `HomTensorProduct R A A` is a regular abelian
Hom-group containing a nonzero pure tensor `a ⊗ₜₕ b ≠ 0`. -/
theorem homTensorProduct_nonRegularRing_nonvacuous :
    ∃ (R : Type) (_ : UnitaryHomRingType1 R) (_ : IsAlphaHomRingType1 R)
        (A : Type) (_ : AddHomGroup A) (_ : IsAddCommHomGroup A) (_ : IsRegularAddHomGroup A)
        (_ : RightHomModule R A) (_ : LeftHomModule R A),
      ¬ IsRegularHomRingType1 R ∧
        IsRegularAddHomGroup (HomTensorProduct R A A) ∧
        ∃ (a b : A), (HomTensorProduct.tmap a b : HomTensorProduct R A A) ≠ 0 := by
  let sumCoeffs : (ℚ →₀ ℤ) →+ ℤ := ratCoeffHom fun _ => true
  have hsum_double : ∀ x : ℚ →₀ ℤ, sumCoeffs (doubleRatHom x) = sumCoeffs x := fun x => by
    induction x using Finsupp.induction with
    | zero => simp
    | single_add q c f _ _ ih =>
      simp only [map_add, ih, doubleRatHom_single, sumCoeffs, ratCoeffHom_single, ite_true]
  let C := AddTwistHomGroup (AddMonoidHom.id ℤ)
  let _ : IsRegularAddHomGroup C := AddTwistHomGroup.isRegular_iff.mpr Function.bijective_id
  let fsum : HomRBilinear NonRegPolyHomRing RatDoubleHomGroup RatDoubleHomGroup C :=
    { toFun := fun a b => ⟨sumCoeffs a.val * sumCoeffs b.val⟩
      map_add_left' := fun a₁ a₂ b => by
        ext
        change sumCoeffs (doubleRatHom (a₁.val + a₂.val)) * sumCoeffs (doubleRatHom b.val) =
          sumCoeffs a₁.val * sumCoeffs b.val + sumCoeffs a₂.val * sumCoeffs b.val
        rw [hsum_double, hsum_double, map_add, add_mul]
      map_add_right' := fun a b₁ b₂ => by
        ext
        change sumCoeffs (doubleRatHom a.val) * sumCoeffs (doubleRatHom (b₁.val + b₂.val)) =
          sumCoeffs a.val * sumCoeffs b₁.val + sumCoeffs a.val * sumCoeffs b₂.val
        rw [hsum_double, hsum_double, map_add, mul_add]
      map_twist' := fun a b => by
        ext
        change sumCoeffs (doubleRatHom a.val) * sumCoeffs (doubleRatHom b.val) =
          sumCoeffs a.val * sumCoeffs b.val
        rw [hsum_double, hsum_double]
      map_smul_right' := fun a r b => by
        ext
        rw [ratDouble_rsmul]
        change sumCoeffs (doubleRatHom (polyRatAct r.val a.val)) *
            sumCoeffs (doubleRatHom b.val) =
          sumCoeffs (doubleRatHom a.val) * sumCoeffs (doubleRatHom (polyRatAct r.val b.val))
        simp only [sumCoeffs, ratCoeffHom_double_polyRatAct (fun _ => true) (fun _ => rfl)]
        rw [show ratCoeffHom (fun _ => true) (doubleRatHom b.val) = sumCoeffs (doubleRatHom b.val)
          from rfl,
          show ratCoeffHom (fun _ => true) (doubleRatHom a.val) = sumCoeffs (doubleRatHom a.val)
          from rfl]
        ring }
  let e0 : RatDoubleHomGroup := ⟨Finsupp.single 0 1⟩
  refine ⟨NonRegPolyHomRing, inferInstance, inferInstance, RatDoubleHomGroup, inferInstance,
    inferInstance, inferInstance, instRatDoubleRightModule, instRatDoubleLeftModule,
    nonRegPolyHomRing_not_regular, inferInstance, e0, e0, fun heq => ?_⟩
  have hv := congrArg (fun x => (HomTensorProduct.lift fsum x).val) heq
  rw [HomTensorProduct.lift_tmap, (HomTensorProduct.lift fsum).map_zero] at hv
  change sumCoeffs (Finsupp.single 0 1) * sumCoeffs (Finsupp.single 0 1) = 0 at hv
  simp only [sumCoeffs, ratCoeffHom_single, ite_true] at hv
  omega

end CounterexampleL2766

end HomTensorProductSection

end Papers.arxiv_2101_03333

end
