module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2101_03333.HomModule

/-!
# Hom-Module Homomorphisms and Left Hom-Submodules

Formalization of the module homomorphism and submodule definitions in Section 8 of Imed Basdouri,
Sami Chouaibi, Abdenacer Makhlouf, and Esmael Peyghan, *Free Hom-groups, Hom-rings and
Semisimple modules* (`arXiv:2101.03333v1`, `main.tex`,
lines 2789–2797).

## Main declarations

- `HomModuleHom`, `HomModuleEquiv`: `A`-Hom-module homomorphisms (`→ₗₕ[A]`) and isomorphisms
  (`≃ₗₕ[A]`), with `homModuleHom_source_typo_counterexample` witnessing the line 2791 typos.
- `LeftHomSubmodule`, `LeftHomSubmodule.instLeftHomModule`, `LeftHomSubmodule.subtype`,
  `LeftHomSubmodule.instCompleteLattice`, `LeftHomSubmodule.map`, `LeftHomSubmodule.comap`,
  `HomModuleHom.ker`: left `A`-submodules, lattice structure, and
  `nonRegular_zero_not_submodule`.

## Source correspondence

- Lines 2790–2797: `HomModuleHom`, `LeftHomSubmodule`, `leftHomSubmodule_iff`.

## Formalization notes

- Definition (`main.tex:2791`): prints `f(n) = α_A(a) f(n)` for `n ∈ M`, missing `a` on the
  left-hand side and miswriting `α_A(a)` for `a` (`homModuleHom_source_typo_counterexample`).
- Remark (`main.tex:2797`): `{0}` fails to be closed under negation when `-(0 : M) ≠ 0`
  (`nonRegular_zero_not_submodule`); it is a submodule whenever `-(0 : M) = 0` and
  `∀ a, a • (0 : M) = 0` (`LeftHomSubmodule.botOfZeroClosed`).
-/

public section

namespace Papers.arxiv_2101_03333

open Function

universe u v w

/-! ### Hom-Module Homomorphisms and Isomorphisms -/

section HomModuleHomSection

/-- A homomorphism `f : N → M` of left `A`-Hom-modules: an additive Hom-group homomorphism
satisfying `f (a • n) = a • f n` (`main.tex:2790`). -/
@[ext]
structure HomModuleHom (A : Type u) (N : Type v) (M : Type w)
    [UnitaryHomRingType1 A]
    [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    extends N →ₐₕ M where
  /-- Compatibility with scalar multiplication: `f (a • n) = a • f n`. -/
  map_smul' : ∀ (a : A) (n : N), toFun (a • n) = a • toFun n

/-- An isomorphism `N ≃ M` of left `A`-Hom-modules. -/
@[ext]
structure HomModuleEquiv (A : Type u) (N : Type v) (M : Type w)
    [UnitaryHomRingType1 A]
    [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    extends N ≃ₐₕ M where
  /-- Compatibility with scalar multiplication: `f (a • n) = a • f n`. -/
  map_smul' : ∀ (a : A) (n : N), toFun (a • n) = a • toFun n

@[inherit_doc] scoped notation:25 N " →ₗₕ[" A "] " M => HomModuleHom A N M
@[inherit_doc] scoped notation:25 N " ≃ₗₕ[" A "] " M => HomModuleEquiv A N M

namespace HomModuleHom

section FunLikeInst

variable {A : Type u} {N : Type v} {M : Type w}
  [UnitaryHomRingType1 A]
  [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
  [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]

instance : FunLike (N →ₗₕ[A] M) N M where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f₁ _ => cases g with | mk g₁ _ =>
    cases f₁; cases g₁; cases h; rfl

end FunLikeInst

section Ops

/-- Identity `A`-Hom-module homomorphism. -/
@[expose] def id (A : Type u) (M : Type v) [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M] : M →ₗₕ[A] M where
  toAddHomGroupHom := AddHomGroupHom.id M
  map_smul' _ _ := rfl

@[simp]
theorem id_apply {A : Type u} {M : Type v} [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M] (x : M) : id A M x = x := rfl

end Ops

section Basic

variable {A : Type u} {N : Type v} {M : Type w} {K : Type*}
  [UnitaryHomRingType1 A]
  [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
  [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
  [AddHomGroup K] [IsAddCommHomGroup K] [LeftHomModule A K]

@[simp]
theorem coe_toAddHomGroupHom (f : N →ₗₕ[A] M) :
    (f.toAddHomGroupHom : N → M) = f := rfl

@[simp]
theorem map_add (f : N →ₗₕ[A] M) (x y : N) : f (x + y) = f x + f y :=
  f.map_add' x y

@[simp]
theorem map_twist (f : N →ₗₕ[A] M) (x : N) :
    f (AddHomGroup.twist x) = AddHomGroup.twist (f x) :=
  f.map_twist' x

@[simp]
theorem map_zero (f : N →ₗₕ[A] M) : f 0 = 0 :=
  f.toAddHomGroupHom.map_zero

@[simp]
theorem map_neg [IsRegularAddHomGroup M] (f : N →ₗₕ[A] M) (x : N) :
    f (-x) = -(f x) :=
  f.toAddHomGroupHom.map_neg x

@[simp]
theorem map_smul (f : N →ₗₕ[A] M) (a : A) (x : N) : f (a • x) = a • f x :=
  f.map_smul' a x

/-- Composition of `A`-Hom-module homomorphisms. -/
@[expose] def comp (g : M →ₗₕ[A] K) (f : N →ₗₕ[A] M) : N →ₗₕ[A] K where
  toFun x := g (f x)
  map_add' x y := by rw [f.map_add, g.map_add]
  map_twist' x := by rw [f.map_twist, g.map_twist]
  map_smul' a x := by rw [f.map_smul, g.map_smul]

@[simp]
theorem comp_apply (g : M →ₗₕ[A] K) (f : N →ₗₕ[A] M) (x : N) :
    comp g f x = g (f x) := rfl

end Basic

end HomModuleHom

namespace HomModuleEquiv

section EquivLikeInst

variable {A : Type u} {N : Type v} {M : Type w}
  [UnitaryHomRingType1 A]
  [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
  [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]

instance : EquivLike (N ≃ₗₕ[A] M) N M where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁ with | mk f₁ _ => cases e₂ with | mk f₂ _ =>
    cases f₁; cases f₂; cases h₁; cases h₂; rfl

end EquivLikeInst

/-- Reflexivity isomorphism `M ≃ₗₕ[A] M`. -/
@[expose] def refl (A : Type u) (M : Type v) [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M] : M ≃ₗₕ[A] M where
  toAddHomGroupEquiv := AddHomGroupEquiv.refl M
  map_smul' _ _ := rfl

@[simp] theorem refl_apply {A : Type u} {M : Type v} [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M] (x : M) : refl A M x = x := rfl

section Basic

variable {A : Type u} {N : Type v} {M : Type w} {K : Type*}
  [UnitaryHomRingType1 A]
  [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
  [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
  [AddHomGroup K] [IsAddCommHomGroup K] [LeftHomModule A K]

@[simp] theorem map_add (e : N ≃ₗₕ[A] M) (x y : N) : e (x + y) = e x + e y := e.map_add' x y
@[simp] theorem map_twist (e : N ≃ₗₕ[A] M) (x : N) :
    e (AddHomGroup.twist x) = AddHomGroup.twist (e x) := e.map_twist' x
@[simp] theorem map_zero (e : N ≃ₗₕ[A] M) : e 0 = 0 := e.toAddHomGroupEquiv.map_zero
@[simp] theorem map_neg [IsRegularAddHomGroup M] (e : N ≃ₗₕ[A] M) (x : N) :
    e (-x) = -(e x) := e.toAddHomGroupEquiv.map_neg x
@[simp] theorem map_smul (e : N ≃ₗₕ[A] M) (a : A) (x : N) : e (a • x) = a • e x := e.map_smul' a x

/-- View a `HomModuleEquiv` as a `HomModuleHom`. -/
@[expose] def toHomModuleHom (e : N ≃ₗₕ[A] M) : N →ₗₕ[A] M where
  toAddHomGroupHom := e.toAddHomGroupEquiv.toAddHomGroupHom
  map_smul' := e.map_smul'

@[simp]
theorem toHomModuleHom_apply (e : N ≃ₗₕ[A] M) (x : N) : e.toHomModuleHom x = e x := rfl

/-- Construct a `HomModuleEquiv` from a bijective `HomModuleHom`. -/
noncomputable def ofBijective (f : N →ₗₕ[A] M) (hf : Bijective f) : N ≃ₗₕ[A] M where
  toAddHomGroupEquiv := AddHomGroupEquiv.ofBijective f.toAddHomGroupHom hf
  map_smul' := f.map_smul'

/-- Inverse of an `A`-Hom-module isomorphism. -/
def symm (e : N ≃ₗₕ[A] M) : M ≃ₗₕ[A] N where
  toAddHomGroupEquiv := e.toAddHomGroupEquiv.symm
  map_smul' a y := by
    apply EquivLike.injective e
    change e.toFun (e.invFun (a • y)) = e.toFun (a • e.invFun y)
    rw [e.right_inv (a • y), e.map_smul', e.right_inv y]

/-- Transitivity of `A`-Hom-module isomorphisms. -/
@[expose] def trans (e₁ : N ≃ₗₕ[A] M) (e₂ : M ≃ₗₕ[A] K) : N ≃ₗₕ[A] K where
  toFun x := e₂ (e₁ x)
  invFun z := e₁.invFun (e₂.invFun z)
  left_inv x := by
    change e₁.invFun (e₂.invFun (e₂.toFun (e₁.toFun x))) = x
    rw [e₂.left_inv, e₁.left_inv]
  right_inv z := by
    change e₂.toFun (e₁.toFun (e₁.invFun (e₂.invFun z))) = z
    rw [e₁.right_inv, e₂.right_inv]
  map_add' x y := by rw [e₁.map_add, e₂.map_add]
  map_twist' x := by rw [e₁.map_twist, e₂.map_twist]
  map_smul' a x := by rw [e₁.map_smul, e₂.map_smul]

@[simp] theorem symm_apply_apply (e : N ≃ₗₕ[A] M) (x : N) : e.symm (e x) = x := e.left_inv x
@[simp] theorem apply_symm_apply (e : N ≃ₗₕ[A] M) (y : M) : e (e.symm y) = y := e.right_inv y
@[simp] theorem trans_apply (e₁ : N ≃ₗₕ[A] M) (e₂ : M ≃ₗₕ[A] K) (x : N) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

end Basic

end HomModuleEquiv

/-- Counterexample showing both typos in `main.tex:2791`: neither `f n = α_A(a) • f n` nor
`f (a • n) = α_A(a) • f n` holds even for the identity map `f = id` on `A = M`. -/
theorem homModuleHom_source_typo_counterexample :
    (∃ (A : Type) (_ : UnitaryHomRingType1 A) (_ : IsAlphaHomRingType1 A) (a n : A),
        HomModuleHom.id A A n ≠ AddHomGroup.twist a • HomModuleHom.id A A n) ∧
      (∃ (A : Type) (_ : UnitaryHomRingType1 A) (_ : IsAlphaHomRingType1 A) (a n : A),
        HomModuleHom.id A A (a • n) ≠ AddHomGroup.twist a • HomModuleHom.id A A n) := by
  refine ⟨?_, ?_⟩
  · let A := TwistHomRingType1 (RingHom.id ℤ) (RingHom.id ℤ)
    refine ⟨A, inferInstance, inferInstance, ⟨2⟩, ⟨1⟩, fun h => ?_⟩
    have hv := congrArg TwistHomRingType1.val h
    change (1 : ℤ) = 2 * 1 at hv
    omega
  · let swapEquiv : (ℤ × ℤ) ≃+* (ℤ × ℤ) :=
      { toFun := Prod.swap, invFun := Prod.swap
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
    let A := TwistHomRingType1 swapEquiv.toRingHom swapEquiv.toRingHom
    refine ⟨A, inferInstance, inferInstance, ⟨(1, 0)⟩, ⟨(1, 1)⟩, fun h => ?_⟩
    have hv := congrArg (fun x : A => x.val.1) h
    change (swapEquiv ((1, 0) * (1, 1))).1 = (swapEquiv (swapEquiv (1, 0) * (1, 1))).1 at hv
    simp [swapEquiv] at hv

end HomModuleHomSection

/-! ### Left Hom-Submodules, Kernels, Images, and Lattice Structure -/

section LeftHomSubmoduleSection

/-- A left `A`-Hom-submodule `N` of a left `A`-Hom-module `M`: an additive Hom-subgroup closed
under left scalar multiplication by `A` (`main.tex:2792, 2794–2796`). -/
structure LeftHomSubmodule (A : Type u) (M : Type v)
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    extends AddHomSubgroup M where
  /-- Closure under left scalar multiplication: `m ∈ carrier → a • m ∈ carrier`. -/
  smul_mem' : ∀ (a : A) {m : M}, m ∈ carrier → a • m ∈ carrier

namespace LeftHomSubmodule

variable {A : Type u} {M : Type v}
  [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]

instance : SetLike (LeftHomSubmodule A M) M where
  coe N := N.carrier
  coe_injective N₁ N₂ h := by
    cases N₁ with | mk s₁ _ => cases N₂ with | mk s₂ _ =>
    cases s₁; cases s₂; congr

instance : PartialOrder (LeftHomSubmodule A M) :=
  PartialOrder.ofSetLike (LeftHomSubmodule A M)

@[ext]
theorem ext {N₁ N₂ : LeftHomSubmodule A M} (h : ∀ m : M, m ∈ N₁ ↔ m ∈ N₂) : N₁ = N₂ :=
  SetLike.ext h

@[simp]
theorem mem_carrier {N : LeftHomSubmodule A M} {m : M} : m ∈ N.carrier ↔ m ∈ N := Iff.rfl

@[simp]
theorem mem_toAddHomSubgroup {N : LeftHomSubmodule A M} {m : M} :
    m ∈ N.toAddHomSubgroup ↔ m ∈ N := Iff.rfl

theorem zero_mem (N : LeftHomSubmodule A M) : (0 : M) ∈ N := N.zero_mem'

theorem add_mem {N : LeftHomSubmodule A M} {x y : M} (hx : x ∈ N) (hy : y ∈ N) : x + y ∈ N :=
  N.add_mem' hx hy

theorem neg_mem {N : LeftHomSubmodule A M} {x : M} (hx : x ∈ N) : -x ∈ N := N.neg_mem' hx

theorem twist_mem {N : LeftHomSubmodule A M} {x : M} (hx : x ∈ N) :
    AddHomGroup.twist x ∈ N :=
  N.toAddHomSubgroup.twist_mem hx

theorem smul_mem (N : LeftHomSubmodule A M) (a : A) {x : M} (hx : x ∈ N) : a • x ∈ N :=
  N.smul_mem' a hx

theorem iterate_twist_mem {N : LeftHomSubmodule A M} {x : M} (hx : x ∈ N) (k : ℕ) :
    AddHomGroup.twist^[k] x ∈ N := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact N.twist_mem ih

instance (N : LeftHomSubmodule A M) : Add N :=
  ⟨fun x y => ⟨x.1 + y.1, N.add_mem x.2 y.2⟩⟩
instance (N : LeftHomSubmodule A M) : Zero N := ⟨⟨0, N.zero_mem⟩⟩
instance (N : LeftHomSubmodule A M) : Neg N := ⟨fun x => ⟨-x.1, N.neg_mem x.2⟩⟩
instance (N : LeftHomSubmodule A M) : SMul A N :=
  ⟨fun a x => ⟨a • x.1, N.smul_mem a x.2⟩⟩

@[simp] theorem coe_add {N : LeftHomSubmodule A M} (x y : N) : ((x + y : N) : M) = x.1 + y.1 := rfl
@[simp] theorem coe_zero {N : LeftHomSubmodule A M} : ((0 : N) : M) = 0 := rfl
@[simp] theorem coe_neg {N : LeftHomSubmodule A M} (x : N) : ((-x : N) : M) = -x.1 := rfl
@[simp] theorem coe_smul {N : LeftHomSubmodule A M} (a : A) (x : N) :
    ((a • x : N) : M) = a • x.1 := rfl

instance instAddHomGroup (N : LeftHomSubmodule A M) : AddHomGroup N where
  twist x := ⟨AddHomGroup.twist x.1, N.twist_mem x.2⟩
  add_hom_assoc a b c := Subtype.ext (AddHomGroup.add_hom_assoc_eq a.1 b.1 c.1)
  map_add a b := Subtype.ext (AddHomGroup.map_add_twist a.1 b.1)
  add_zero a := Subtype.ext (AddHomGroup.add_zero_eq a.1)
  zero_add a := Subtype.ext (AddHomGroup.zero_add_eq a.1)
  map_zero := Subtype.ext AddHomGroup.map_zero_twist
  add_neg_rev a b := Subtype.ext (AddHomGroup.add_neg_rev_eq a.1 b.1)
  exists_neg_index a := by
    have hind : ∀ (n : ℕ) (x : N),
        (((fun u : N => (⟨AddHomGroup.twist u.1, N.twist_mem u.2⟩ : N))^[n] x : N) : M) =
          AddHomGroup.twist^[n] x.1 := fun n x => by
      induction n generalizing x with
      | zero => rfl
      | succ n ih => simp [Function.iterate_succ_apply', ih]
    exact ⟨AddHomGroup.negIndex a.1,
      Subtype.ext ((hind _ _).trans (AddHomGroup.twist_negIndex_add_neg a.1)),
      Subtype.ext ((hind _ _).trans (AddHomGroup.twist_negIndex_neg_add a.1))⟩

@[simp]
theorem coe_twist {N : LeftHomSubmodule A M} (x : N) :
    ((AddHomGroup.twist x : N) : M) = AddHomGroup.twist x.1 := rfl

instance instIsAddCommHomGroup (N : LeftHomSubmodule A M) : IsAddCommHomGroup N where
  add_comm x y := Subtype.ext (AddHomGroup.add_comm_eq x.1 y.1)

instance instLeftHomModule (N : LeftHomSubmodule A M) : LeftHomModule A N where
  smul := (· • ·)
  left_smul_add a x y := Subtype.ext (LeftHomModule.left_smul_add a x.1 y.1)
  add_smul_twist a b x := Subtype.ext (LeftHomModule.add_smul_twist a b x.1)
  mul_smul_twist a b x := Subtype.ext (LeftHomModule.mul_smul_twist a b x.1)
  one_smul_hom x := Subtype.ext (LeftHomModule.one_smul_hom x.1)

/-- Canonical inclusion homomorphism `N →ₗₕ[A] M` (`main.tex:2792`). -/
@[expose] def subtype (N : LeftHomSubmodule A M) : N →ₗₕ[A] M where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_twist' _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem subtype_apply {N : LeftHomSubmodule A M} (x : N) : N.subtype x = x.1 := rfl

/-- Characterization of `LeftHomSubmodule` (Remark `main.tex:2794–2796` and Definition
`main.tex:2792`): `S ⊆ M` is a left `A`-Hom-submodule iff it contains `0` and is closed under
`+`, `-`, and `A`-scalar multiplication. -/
theorem leftHomSubmodule_iff (S : Set M) :
    (∃ N : LeftHomSubmodule A M, (N : Set M) = S) ↔
      (0 : M) ∈ S ∧ (∀ x y : M, x ∈ S → y ∈ S → x + y ∈ S) ∧
        (∀ x : M, x ∈ S → -x ∈ S) ∧ (∀ (a : A) (x : M), x ∈ S → a • x ∈ S) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨N, rfl⟩
    exact ⟨N.zero_mem, fun _ _ => N.add_mem, fun _ => N.neg_mem, fun a _ => N.smul_mem a⟩
  · rintro ⟨h0, hadd, hneg, hsmul⟩
    exact ⟨⟨⟨S, h0, @hadd, @hneg⟩, fun a _ hx => hsmul a _ hx⟩, rfl⟩

/-- The trivial submodule `{0}` whenever `-(0 : M) = 0` and `∀ a : A, a • (0 : M) = 0`
(repair of Remark `main.tex:2797`). -/
@[expose] def botOfZeroClosed (hneg : -(0 : M) = 0) (hsmul : ∀ a : A, a • (0 : M) = 0) :
    LeftHomSubmodule A M where
  carrier := {(0 : M)}
  zero_mem' := rfl
  add_mem' := by rintro x y rfl rfl; simp
  neg_mem' := by rintro x rfl; exact hneg
  smul_mem' := by rintro a x rfl; exact hsmul a

instance [IsAlphaHomRingType1 A] [IsRegularAddHomGroup M] : Bot (LeftHomSubmodule A M) :=
  ⟨botOfZeroClosed AddHomGroup.neg_zero LeftHomModule.smul_zero⟩

@[simp]
theorem mem_bot [IsAlphaHomRingType1 A] [IsRegularAddHomGroup M] {m : M} :
    m ∈ (⊥ : LeftHomSubmodule A M) ↔ m = 0 := Iff.rfl

instance : Top (LeftHomSubmodule A M) where
  top := ⟨⟨Set.univ, trivial, fun _ _ => trivial, fun _ => trivial⟩, fun _ _ _ => trivial⟩

@[simp]
theorem mem_top (m : M) : m ∈ (⊤ : LeftHomSubmodule A M) := trivial

instance : Min (LeftHomSubmodule A M) where
  min N₁ N₂ :=
    { carrier := (N₁ : Set M) ∩ (N₂ : Set M)
      zero_mem' := ⟨N₁.zero_mem, N₂.zero_mem⟩
      add_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => ⟨N₁.add_mem hx1 hy1, N₂.add_mem hx2 hy2⟩
      neg_mem' := fun ⟨hx1, hx2⟩ => ⟨N₁.neg_mem hx1, N₂.neg_mem hx2⟩
      smul_mem' := fun a _ ⟨hx1, hx2⟩ => ⟨N₁.smul_mem a hx1, N₂.smul_mem a hx2⟩ }

@[simp]
theorem mem_inf {N₁ N₂ : LeftHomSubmodule A M} {m : M} :
    m ∈ N₁ ⊓ N₂ ↔ m ∈ N₁ ∧ m ∈ N₂ := Iff.rfl

instance : InfSet (LeftHomSubmodule A M) where
  sInf S :=
    { carrier := ⋂ N ∈ S, (N : Set M)
      zero_mem' := Set.mem_iInter₂.mpr fun N _ => N.zero_mem
      add_mem' := fun hx hy => Set.mem_iInter₂.mpr fun N hN =>
        N.add_mem (Set.mem_iInter₂.mp hx N hN) (Set.mem_iInter₂.mp hy N hN)
      neg_mem' := fun hx => Set.mem_iInter₂.mpr fun N hN =>
        N.neg_mem (Set.mem_iInter₂.mp hx N hN)
      smul_mem' := fun a _ hx => Set.mem_iInter₂.mpr fun N hN =>
        N.smul_mem a (Set.mem_iInter₂.mp hx N hN) }

@[simp]
theorem mem_sInf {S : Set (LeftHomSubmodule A M)} {m : M} :
    m ∈ sInf S ↔ ∀ N ∈ S, m ∈ N := Set.mem_iInter₂

instance instSupSet : SupSet (LeftHomSubmodule A M) where
  sSup S := sInf {K : LeftHomSubmodule A M | ∀ N ∈ S, N ≤ K}

instance instMax : Max (LeftHomSubmodule A M) where
  max N₁ N₂ := sInf {K : LeftHomSubmodule A M | N₁ ≤ K ∧ N₂ ≤ K}

theorem sup_def (N₁ N₂ : LeftHomSubmodule A M) :
    N₁ ⊔ N₂ = sInf {K : LeftHomSubmodule A M | N₁ ≤ K ∧ N₂ ≤ K} := rfl

@[simp]
theorem mem_sup {N₁ N₂ : LeftHomSubmodule A M} {m : M} :
    m ∈ N₁ ⊔ N₂ ↔ ∀ K : LeftHomSubmodule A M, N₁ ≤ K → N₂ ≤ K → m ∈ K := by
  simp [sup_def]

instance instCompleteLattice [IsAlphaHomRingType1 A] [IsRegularAddHomGroup M] :
    CompleteLattice (LeftHomSubmodule A M) where
  le := (· ≤ ·)
  le_refl := le_refl
  le_trans := @le_trans (LeftHomSubmodule A M) _
  le_antisymm := @le_antisymm (LeftHomSubmodule A M) _
  sup := (· ⊔ ·)
  le_sup_left N₁ N₂ _ hm := mem_sup.mpr fun _ h1 _ => h1 hm
  le_sup_right N₁ N₂ _ hm := mem_sup.mpr fun _ _ h2 => h2 hm
  sup_le N₁ N₂ K h1 h2 _ hm := mem_sup.mp hm K h1 h2
  inf := (· ⊓ ·)
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h1 h2 _ hm := ⟨h1 hm, h2 hm⟩
  sSup := sSup
  isLUB_sSup S :=
    ⟨fun N hN _ hm => mem_sInf.mpr fun _ hK => hK N hN hm,
     fun K hK _ hm => mem_sInf.mp hm K fun _ hN => hK hN⟩
  sInf := sInf
  isGLB_sInf _ :=
    ⟨fun N hN _ hm => mem_sInf.mp hm N hN,
     fun _ hK _ hm => mem_sInf.mpr fun _ hN => hK hN hm⟩
  top := ⊤
  le_top _ _ _ := trivial
  bot := ⊥
  bot_le N _ hm := by rw [mem_bot.mp hm]; exact N.zero_mem

/-- Image of a left Hom-submodule under a `HomModuleHom` into a regular module. -/
def map {N : Type*} [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
    [IsRegularAddHomGroup M] (K : LeftHomSubmodule A N) (f : N →ₗₕ[A] M) :
    LeftHomSubmodule A M where
  carrier := f '' (K : Set N)
  zero_mem' := ⟨0, K.zero_mem, f.map_zero⟩
  add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, K.add_mem hx hy, f.map_add x y⟩
  neg_mem' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, K.neg_mem hx, f.map_neg x⟩
  smul_mem' a := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨a • x, K.smul_mem a hx, f.map_smul a x⟩

@[simp]
theorem mem_map {N : Type*} [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
    [IsRegularAddHomGroup M] (K : LeftHomSubmodule A N) (f : N →ₗₕ[A] M) {y : M} :
    y ∈ K.map f ↔ ∃ x ∈ K, f x = y := Iff.rfl

/-- Preimage of a left Hom-submodule under a `HomModuleHom` into a regular module. -/
def comap {N : Type*} [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
    [IsRegularAddHomGroup M] (L : LeftHomSubmodule A M) (f : N →ₗₕ[A] M) :
    LeftHomSubmodule A N where
  carrier := f ⁻¹' (L : Set M)
  zero_mem' := by change f 0 ∈ L; rw [f.map_zero]; exact L.zero_mem
  add_mem' {x y} hx hy := by change f (x + y) ∈ L; rw [f.map_add]; exact L.add_mem hx hy
  neg_mem' {x} hx := by change f (-x) ∈ L; rw [f.map_neg]; exact L.neg_mem hx
  smul_mem' a {x} hx := by change f (a • x) ∈ L; rw [f.map_smul]; exact L.smul_mem a hx

@[simp]
theorem mem_comap {N : Type*} [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
    [IsRegularAddHomGroup M] (L : LeftHomSubmodule A M) (f : N →ₗₕ[A] M) {x : N} :
    x ∈ L.comap f ↔ f x ∈ L := Iff.rfl

end LeftHomSubmodule

namespace HomModuleHom

variable {A : Type u} {N : Type v} {M : Type w}
  [UnitaryHomRingType1 A]
  [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
  [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]

/-- Kernel of an `A`-Hom-module homomorphism into a regular `α`-Hom-module `M`. -/
def ker [IsAlphaHomRingType1 A] [IsRegularAddHomGroup M]
    (f : N →ₗₕ[A] M) : LeftHomSubmodule A N where
  carrier := f ⁻¹' {0}
  zero_mem' := f.map_zero
  add_mem' {x y} hx hy := by
    change f (x + y) = 0
    rw [f.map_add, hx, hy, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
  neg_mem' {x} hx := by
    change f (-x) = 0
    rw [f.map_neg, hx, AddHomGroup.neg_zero]
  smul_mem' a {x} hx := by
    change f (a • x) = 0
    rw [f.map_smul, hx, LeftHomModule.smul_zero]

@[simp]
theorem mem_ker [IsAlphaHomRingType1 A] [IsRegularAddHomGroup M]
    (f : N →ₗₕ[A] M) {x : N} : x ∈ f.ker ↔ f x = 0 := Iff.rfl

end HomModuleHom

section NonRegularZeroSubmoduleCounterexample

/-- Additive 2-element Hom-group with `0 + 0 = 0`, `twist _ = 0`, and `neg _ = 1`, showing
`-(0 : M) ≠ 0` can occur in non-regular additive Hom-groups. -/
@[ext]
structure TwoElemBadAddHomGroup where
  /-- Underlying `Fin 2` element. -/
  val : Fin 2
  deriving DecidableEq

instance : AddHomGroup TwoElemBadAddHomGroup where
  add x y := ⟨if x.val = 1 ∧ y.val = 1 then 1 else 0⟩
  zero := ⟨0⟩
  neg _ := ⟨1⟩
  twist _ := ⟨0⟩
  add_hom_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
    have hdec : ∀ x y z : Fin 2,
        (⟨if (0 : Fin 2) = 1 ∧ (if y = 1 ∧ z = 1 then (1 : Fin 2) else 0) = 1
          then 1 else 0⟩ : TwoElemBadAddHomGroup) =
        ⟨if (if x = 1 ∧ y = 1 then (1 : Fin 2) else 0) = 1 ∧ (0 : Fin 2) = 1
          then 1 else 0⟩ := by decide
    exact hdec a b c
  map_add a b := by
    cases a with | mk a => cases b with | mk b =>
    have hdec : (⟨0⟩ : TwoElemBadAddHomGroup) =
        ⟨if (0 : Fin 2) = 1 ∧ (0 : Fin 2) = 1 then 1 else 0⟩ := by decide
    exact hdec
  add_zero a := by cases a with | mk a => revert a; decide
  zero_add a := by cases a with | mk a => revert a; decide
  map_zero := rfl
  add_neg_rev a b := by
    cases a with | mk a => cases b with | mk b =>
    have hdec : (⟨1⟩ : TwoElemBadAddHomGroup) =
        ⟨if (1 : Fin 2) = 1 ∧ (1 : Fin 2) = 1 then 1 else 0⟩ := by decide
    exact hdec
  exists_neg_index _ := ⟨1, rfl, rfl⟩

instance : IsAddCommHomGroup TwoElemBadAddHomGroup where
  add_comm a b := by
    cases a with | mk a => cases b with | mk b =>
    have hdec : ∀ x y : Fin 2,
        (⟨if x = 1 ∧ y = 1 then 1 else 0⟩ : TwoElemBadAddHomGroup) =
        ⟨if y = 1 ∧ x = 1 then 1 else 0⟩ := by decide
    exact hdec a b

/-- Counterexample to Remark (`main.tex:2797`): on a non-regular left Hom-module with
`-(0 : M) ≠ 0`, the singleton `{0}` is not closed under negation and hence not an
`A`-Hom-submodule. -/
theorem nonRegular_zero_not_submodule :
    let A := TwistHomRingType1 (RingHom.id (ZMod 2)) (RingHom.id (ZMod 2))
    let _ : LeftHomModule A TwoElemBadAddHomGroup :=
      { smul := fun _ _ => ⟨0⟩
        left_smul_add := fun _ _ _ => by
          change (⟨0⟩ : TwoElemBadAddHomGroup) = ⟨0⟩ + ⟨0⟩; decide
        add_smul_twist := fun _ _ _ => by
          change (⟨0⟩ : TwoElemBadAddHomGroup) = ⟨0⟩ + ⟨0⟩; decide
        mul_smul_twist := fun _ _ _ => rfl
        one_smul_hom := fun _ => rfl }
    ¬ ∃ N : LeftHomSubmodule A TwoElemBadAddHomGroup,
        (N : Set TwoElemBadAddHomGroup) = {(0 : TwoElemBadAddHomGroup)} := by
  intro A _ ⟨N, hN⟩
  have hneg : -(0 : TwoElemBadAddHomGroup) ∈ N := N.neg_mem N.zero_mem
  rw [Set.ext_iff] at hN
  have h0 : -(0 : TwoElemBadAddHomGroup) = 0 := (hN _).mp hneg
  have hne : -(0 : TwoElemBadAddHomGroup) ≠ 0 := by decide
  exact hne h0

end NonRegularZeroSubmoduleCounterexample

end LeftHomSubmoduleSection

end Papers.arxiv_2101_03333

end
