module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2101_03333.HomRingExamples

import Mathlib.Tactic.Ring

/-!
# Hom-Modules, Bimodules, and Compatible Module Constructions

Formalization of Sections 7.1 and 7.2 of Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, and
Esmael Peyghan, *Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 2601–2754).

## Main declarations

- `LeftHomModule`, `RightHomModule`, `LeftHomModule.self`, `RightHomModule.self`,
  `LeftHomModule.ofRightHomModule`, `RightHomModule.ofLeftHomModule`, `HomBimodule`,
  `HomSelfBimodule`, `HomBimodule.self`: left/right Hom-modules and `R`-`S`-bimodules over
  unitary Hom-rings of type (1), together with zero-annihilation and negation laws
  (`LeftHomModule.twist_smul`, `LeftHomModule.zero_smul`, `LeftHomModule.smul_zero`,
  `LeftHomModule.twist_iterate_neg_add_smul`, `LeftHomModule.neg_smul`,
  `LeftHomModule.smul_neg`, `RightHomModule.rsmul_zero_ring`, `RightHomModule.rsmul_twist`).
- `CompatRingType1.instModuleRegularCompatAddGroup`, `compatModule_mm1_to_mm5`,
  `mm1_mm2_source_counterexample`, `compat_twist_smul`, `modmod_part1`, `twistHomModule`,
  `toAddTwistHomGroupEquiv_smul`: compatible ordinary module of a regular Hom-module
  (Proposition 7.8), Yau-style twist construction (Theorem 7.9), and recovery of the
  original Hom-module up to canonical isomorphism.

## Source correspondence

- Section 7.1 (Definition 7.1–Proposition 7.6): `LeftHomModule`, `RightHomModule`,
  `LeftHomModule.self`, `RightHomModule.self`, `LeftHomModule.ofRightHomModule`
  (Proposition 7.3), `HomBimodule`, `HomBimodule.self`, `LeftHomModule.zero_smul`,
  `LeftHomModule.twist_smul`, `LeftHomModule.smul_zero`,
  `LeftHomModule.twist_iterate_neg_add_smul`, `LeftHomModule.neg_smul`,
  `LeftHomModule.smul_neg`, `RightHomModule.rsmul_zero_ring`.
- Section 7.2 (Proposition 7.8–Theorem 7.9): `CompatRingType1.instModuleRegularCompatAddGroup`
  (Proposition 7.8), `compatModule_mm1_to_mm5`, `compat_twist_smul`,
  `modmod_part1` and `twistHomModule` (Theorem 7.9).

## Formalization Notes

- Definition 7.1: the right-hand side of `(M1)` reads
  `λ_l(a ⊗ m_1) +_M λ_l(a ⊗ m_1)`, a typo for
  `λ_l(a ⊗ m_1) +_M λ_l(a ⊗ m_2)`.
- Proposition 7.8 proof: the printed equations `(MM1)` and `(MM2)`
  omit the inner `β⁻¹` in `(MM1)` and inner `α⁻¹` in `(MM2)` coming from `+_M'` and
  `+_A'` (`mm1_mm2_source_counterexample`). The repaired equations `(MM1)'` and `(MM2)'`
  (`compatModule_mm1_to_mm5`) match `smul_add` and `add_smul` on `RegularCompatAddGroup M`.
-/

public section

namespace Papers.arxiv_2101_03333

open Function

universe u v w

/-! ### Section 7.1: Definitions and Properties -/

section HomModuleDefs

/-- A left Hom-module `M` over a unitary Hom-ring `A` of type (1). -/
class LeftHomModule (A : Type u) (M : Type v)
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] extends SMul A M where
  /-- Left Hom-distributivity over module addition (`(M1)`). -/
  left_smul_add : ∀ (a : A) (m₁ m₂ : M),
    AddHomGroup.twist a • (m₁ + m₂) = a • m₁ + a • m₂
  /-- Right Hom-distributivity over ring addition (`(M2)`). -/
  add_smul_twist : ∀ (a b : A) (m : M),
    (a + b) • AddHomGroup.twist m = a • m + b • m
  /-- Hom-associativity of the left action (`(M3)`). -/
  mul_smul_twist : ∀ (a b : A) (m : M),
    (a * b) • AddHomGroup.twist m = AddHomGroup.twist a • (b • m)
  /-- Left Hom-unitarity (`(M4)`). -/
  one_smul_hom : ∀ m : M, (1 : A) • m = AddHomGroup.twist m

/-- A right Hom-module `M` over a unitary Hom-ring `A` of type (1). -/
class RightHomModule (A : Type u) (M : Type v)
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] where
  /-- Right scalar multiplication `m ◂ a`. -/
  rsmul : M → A → M
  /-- Right Hom-distributivity over module addition. -/
  rsmul_add : ∀ (m₁ m₂ : M) (a : A),
    rsmul (m₁ + m₂) (AddHomGroup.twist a) = rsmul m₁ a + rsmul m₂ a
  /-- Left Hom-distributivity over ring addition. -/
  rsmul_add_ring : ∀ (m : M) (a b : A),
    rsmul (AddHomGroup.twist m) (a + b) = rsmul m a + rsmul m b
  /-- Hom-associativity of the right action. -/
  rsmul_mul : ∀ (m : M) (a b : A),
    rsmul (AddHomGroup.twist m) (a * b) = rsmul (rsmul m a) (AddHomGroup.twist b)
  /-- Right Hom-unitarity. -/
  rsmul_one : ∀ m : M, rsmul m 1 = AddHomGroup.twist m

@[inherit_doc] scoped infixl:73 " ◂ " => RightHomModule.rsmul

namespace LeftHomModule

@[simp]
theorem one_smul_hom_eq {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    (m : M) : (1 : A) • m = AddHomGroup.twist m :=
  LeftHomModule.one_smul_hom m

/-- Any unitary `α`-Hom-ring of type (1) is a left Hom-module over itself via multiplication. -/
instance self (A : Type u) [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] :
    LeftHomModule A A where
  smul := (· * ·)
  left_smul_add a m₁ m₂ := HomRingType1.left_hom_distrib_eq a m₁ m₂
  add_smul_twist a b m := HomRingType1.right_hom_distrib_eq m a b
  mul_smul_twist a b m := (HomRingType1.mul_hom_assoc_alpha a b m).symm
  one_smul_hom m := by
    change (1 : A) * m = AddHomGroup.twist m
    rw [HomRingType1.one_mul_eq, HomRingType1.mulTwist_eq_twist_apply]


/-- Over a commutative Hom-ring `A`, a right `A`-Hom-module induces a left `A`-Hom-module. -/
@[instance_reducible]
def ofRightHomModule {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [IsCommHomRing A]
    [AddHomGroup M] [IsAddCommHomGroup M] [RightHomModule A M] : LeftHomModule A M where
  smul a m := m ◂ a
  left_smul_add a m₁ m₂ := RightHomModule.rsmul_add m₁ m₂ a
  add_smul_twist a b m := RightHomModule.rsmul_add_ring m a b
  mul_smul_twist a b m := by
    change AddHomGroup.twist m ◂ (a * b) = (m ◂ b) ◂ AddHomGroup.twist a
    rw [IsCommHomRing.mul_comm a b, RightHomModule.rsmul_mul]
  one_smul_hom m := RightHomModule.rsmul_one m

end LeftHomModule

namespace RightHomModule

@[simp]
theorem rsmul_one_eq {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [RightHomModule A M]
    (m : M) : m ◂ (1 : A) = AddHomGroup.twist m :=
  RightHomModule.rsmul_one m

/-- Any unitary `α`-Hom-ring of type (1) is a right Hom-module over itself via multiplication. -/
instance self (A : Type u) [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] :
    RightHomModule A A where
  rsmul := (· * ·)
  rsmul_add m₁ m₂ a := HomRingType1.right_hom_distrib_eq a m₁ m₂
  rsmul_add_ring m a b := HomRingType1.left_hom_distrib_eq m a b
  rsmul_mul m a b := HomRingType1.mul_hom_assoc_alpha m a b
  rsmul_one m := by
    rw [HomRingType1.mul_one_eq, HomRingType1.mulTwist_eq_twist_apply]

theorem self_rsmul {A : Type u} [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] (a b : A) :
    a ◂ b = a * b := rfl

/-- Over a commutative Hom-ring `A`, a left `A`-Hom-module induces a right `A`-Hom-module. -/
@[instance_reducible]
def ofLeftHomModule {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [IsCommHomRing A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M] : RightHomModule A M where
  rsmul m a := a • m
  rsmul_add m₁ m₂ a := LeftHomModule.left_smul_add a m₁ m₂
  rsmul_add_ring m a b := LeftHomModule.add_smul_twist a b m
  rsmul_mul m a b := by
    rw [IsCommHomRing.mul_comm a b, LeftHomModule.mul_smul_twist]
  rsmul_one m := LeftHomModule.one_smul_hom m

end RightHomModule

/-- An `R`-`S`-Hom-bimodule is a left `R`-module and right `S`-module satisfying
`(r • m) ◂ α_S s = α_R r • (m ◂ s)` (`\label{eq1}`). -/
class HomBimodule (R : Type u) (S : Type v) (M : Type w)
    [UnitaryHomRingType1 R] [UnitaryHomRingType1 S]
    [AddHomGroup M] [IsAddCommHomGroup M]
    [LeftHomModule R M] [RightHomModule S M] : Prop where
  /-- Compatibility between left `R`-action and right `S`-action. -/
  smul_rsmul_twist : ∀ (r : R) (m : M) (s : S),
    (r • m) ◂ AddHomGroup.twist s = AddHomGroup.twist r • (m ◂ s)

/-- Specialization of `HomBimodule` to `A`-`A`-bimodules. -/
abbrev HomSelfBimodule (A : Type u) (M : Type v)
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M]
    [LeftHomModule A M] [RightHomModule A M] : Prop :=
  HomBimodule A A M

instance HomBimodule.self (A : Type u) [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] :
    HomBimodule A A A where
  smul_rsmul_twist r m s := by
    change (r * m) ◂ AddHomGroup.twist s = AddHomGroup.twist r * (m ◂ s)
    rw [RightHomModule.self_rsmul, RightHomModule.self_rsmul]
    exact (HomRingType1.mul_hom_assoc_alpha r m s).symm

end HomModuleDefs

section HomModuleProperties

namespace LeftHomModule

variable {A : Type u} {M : Type v}
  [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]

/-- Equation `\ref{M5}`: `β (a • m) = α a • β m` for any left `α`-Hom-module. -/
@[simp]
theorem twist_smul [IsAlphaHomRingType1 A] (a : A) (m : M) :
    AddHomGroup.twist (a • m) = AddHomGroup.twist a • AddHomGroup.twist m := by
  rw [← LeftHomModule.one_smul_hom (A := A) (a • m), ← HomRingType1.twist_one_eq (A := A),
    ← mul_smul_twist 1 a m, HomRingType1.one_mul_eq, HomRingType1.mulTwist_eq_twist_apply]

theorem iterate_twist_smul [IsAlphaHomRingType1 A] (n : ℕ) (a : A) (m : M) :
    AddHomGroup.twist^[n] (a • m) =
      AddHomGroup.twist^[n] a • AddHomGroup.twist^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, twist_smul]

/-- Left zero annihilation `(0 : A) • m = 0` for any regular left Hom-module. -/
@[simp]
theorem zero_smul [IsRegularAddHomGroup M] (m : M) : (0 : A) • m = 0 := by
  let m₀ := (AddHomGroup.twistEquiv M).symm m
  have hm : AddHomGroup.twist m₀ = m := AddHomGroup.twist_twistEquiv_symm m
  have h1 : (0 : A) • m = (0 : A) • m₀ + (0 : A) • m₀ := by
    rw [← hm, ← add_smul_twist 0 0 m₀, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
  have h2 : AddHomGroup.twist ((0 : A) • m₀) = (0 : A) • m := by
    rw [← LeftHomModule.one_smul_hom (A := A) ((0 : A) • m₀),
      ← HomRingType1.twist_one_eq (A := A), ← mul_smul_twist 1 0 m₀, HomRingType1.one_mul_eq,
      HomRingType1.mulTwist_zero, hm]
  have hx : (0 : A) • m₀ = 0 :=
    AddHomGroup.add_right_cancel (by rw [AddHomGroup.zero_add_eq, h2, h1])
  rw [← h2, hx, AddHomGroup.map_zero_twist]

/-- Right zero annihilation `a • (0 : M) = 0` in a regular `α`-Hom-module. -/
@[simp]
theorem smul_zero [IsAlphaHomRingType1 A] [IsRegularAddHomGroup M] (a : A) :
    a • (0 : M) = 0 := by
  have h1 : AddHomGroup.twist (a • (0 : M)) = a • (0 : M) + a • (0 : M) := by
    rw [twist_smul]
    conv_lhs => rw [← AddHomGroup.add_zero_eq (0 : M)]
    exact left_smul_add a 0 0
  have hx : (⟨a • (0 : M)⟩ : RegularCompatAddGroup M) + ⟨a • (0 : M)⟩ =
      ⟨a • (0 : M)⟩ + 0 := by
    ext
    apply AddHomGroup.twist_injective
    rw [RegularCompatAddGroup.val_add_def, AddHomGroup.twist_twistEquiv_symm, add_zero, h1]
  exact congrArg RegularCompatAddGroup.val (add_left_cancel hx)

/-- Twisted additive-inverse annihilation for `negIndex a ≤ n` (`main.tex:2654`). -/
theorem twist_iterate_neg_add_smul [IsRegularAddHomGroup M]
    (a : A) (m : M) {n : ℕ} (hn : AddHomGroup.negIndex a ≤ n) :
    AddHomGroup.twist^[n] a • AddHomGroup.twist^[n] m +
      AddHomGroup.twist^[n] (-a) • AddHomGroup.twist^[n] m = 0 := by
  rw [← add_smul_twist, ← AddHomGroup.iterate_twist_add,
    AddHomGroup.twist_add_neg_eq_zero_of_le hn, zero_smul]

@[simp]
theorem neg_smul [IsAlphaHomRingType1 A] [IsRegularAddHomGroup M] (a : A) (m : M) :
    (-a) • m = -(a • m) := by
  apply AddHomGroup.eq_neg_of_add_eq_zero
  apply AddHomGroup.iterate_twist_injective (AddHomGroup.negIndex a)
  rw [AddHomGroup.iterate_twist_add, iterate_twist_smul, iterate_twist_smul,
    AddHomGroup.iterate_twist_zero]
  exact twist_iterate_neg_add_smul a m le_rfl

@[simp]
theorem smul_neg [IsAlphaHomRingType1 A] [IsRegularAddHomGroup M] (a : A) (m : M) :
    a • (-m) = -(a • m) := by
  apply AddHomGroup.eq_neg_of_add_eq_zero
  have h : AddHomGroup.twist a • (m + -m) = a • m + a • (-m) :=
    left_smul_add a m (-m)
  rw [AddHomGroup.add_neg_self, smul_zero] at h
  exact h.symm

/-- Combined Proposition L2646 properties for a regular left Hom-module. -/
theorem zero_and_neg_smul_props [IsAlphaHomRingType1 A] [IsRegularAddHomGroup M]
    (a : A) (m : M) :
    (0 : A) • m = 0 ∧ a • (0 : M) = 0 ∧
      (-(a • m) = (-a) • m ∧ -(a • m) = a • (-m)) ∧
      AddHomGroup.twist (-m) = -AddHomGroup.twist m :=
  ⟨zero_smul m, smul_zero a, ⟨(neg_smul a m).symm, (smul_neg a m).symm⟩,
    AddHomGroup.twist_neg m⟩

end LeftHomModule

namespace RightHomModule

variable {A : Type u} {M : Type v}
  [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [RightHomModule A M]

/-- Right-module version of `\ref{M5}`: `β (m ◂ a) = β m ◂ α a`. -/
@[simp]
theorem rsmul_twist [IsAlphaHomRingType1 A] (m : M) (a : A) :
    AddHomGroup.twist (m ◂ a) = AddHomGroup.twist m ◂ AddHomGroup.twist a := by
  rw [← RightHomModule.rsmul_one (A := A) (m ◂ a), ← HomRingType1.twist_one_eq (A := A),
    ← rsmul_mul m a 1, HomRingType1.mul_one_eq, HomRingType1.mulTwist_eq_twist_apply]

theorem iterate_rsmul_twist [IsAlphaHomRingType1 A] (n : ℕ) (m : M) (a : A) :
    AddHomGroup.twist^[n] (m ◂ a) =
      AddHomGroup.twist^[n] m ◂ AddHomGroup.twist^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, rsmul_twist]

/-- Remark L2660: `m ◂ (0 : A) = 0` for any regular right Hom-module. -/
@[simp]
theorem rsmul_zero_ring [IsRegularAddHomGroup M] (m : M) : m ◂ (0 : A) = 0 := by
  let m₀ := (AddHomGroup.twistEquiv M).symm m
  have hm : AddHomGroup.twist m₀ = m := AddHomGroup.twist_twistEquiv_symm m
  have h1 : m ◂ (0 : A) = m₀ ◂ (0 : A) + m₀ ◂ (0 : A) := by
    rw [← hm, ← rsmul_add_ring m₀ 0 0, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
  have h2 : AddHomGroup.twist (m₀ ◂ (0 : A)) = m ◂ (0 : A) := by
    rw [← RightHomModule.rsmul_one (A := A) (m₀ ◂ (0 : A)),
      ← HomRingType1.twist_one_eq (A := A), ← rsmul_mul m₀ 0 1, HomRingType1.mul_one_eq,
      HomRingType1.mulTwist_zero, hm]
  have hx : m₀ ◂ (0 : A) = 0 :=
    AddHomGroup.add_right_cancel (by rw [AddHomGroup.zero_add_eq, h2, h1])
  rw [← h2, hx, AddHomGroup.map_zero_twist]

@[simp]
theorem zero_rsmul [IsAlphaHomRingType1 A] [IsRegularAddHomGroup M] (a : A) :
    (0 : M) ◂ a = 0 := by
  have h1 : AddHomGroup.twist ((0 : M) ◂ a) = (0 : M) ◂ a + (0 : M) ◂ a := by
    rw [rsmul_twist]
    conv_lhs => rw [← AddHomGroup.add_zero_eq (0 : M)]
    exact rsmul_add 0 0 a
  have hx : (⟨(0 : M) ◂ a⟩ : RegularCompatAddGroup M) + ⟨(0 : M) ◂ a⟩ =
      ⟨(0 : M) ◂ a⟩ + 0 := by
    ext
    apply AddHomGroup.twist_injective
    rw [RegularCompatAddGroup.val_add_def, AddHomGroup.twist_twistEquiv_symm, add_zero, h1]
  exact congrArg RegularCompatAddGroup.val (add_left_cancel hx)

@[simp]
theorem rsmul_neg [IsAlphaHomRingType1 A] [IsRegularAddHomGroup M] (m : M) (a : A) :
    m ◂ (-a) = -(m ◂ a) := by
  apply AddHomGroup.eq_neg_of_add_eq_zero
  apply AddHomGroup.iterate_twist_injective (AddHomGroup.negIndex a)
  rw [AddHomGroup.iterate_twist_add, iterate_rsmul_twist, iterate_rsmul_twist,
    AddHomGroup.iterate_twist_zero, ← rsmul_add_ring, ← AddHomGroup.iterate_twist_add,
    AddHomGroup.twist_add_neg_eq_zero_of_le le_rfl, rsmul_zero_ring]

@[simp]
theorem neg_rsmul [IsAlphaHomRingType1 A] [IsRegularAddHomGroup M] (m : M) (a : A) :
    (-m) ◂ a = -(m ◂ a) := by
  apply AddHomGroup.eq_neg_of_add_eq_zero
  have h : (m + -m) ◂ AddHomGroup.twist a = m ◂ a + (-m) ◂ a :=
    rsmul_add m (-m) a
  rw [AddHomGroup.add_neg_self, zero_rsmul] at h
  exact h.symm

end RightHomModule

end HomModuleProperties

/-! ### Section 7.2: Module Constructions (`\label{CSTR1}`, `\label{modmod}`) -/

section ModuleConstructions

section CompatModule

variable {A : Type u} {M : Type v}
  [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M]
  [IsRegularAddHomGroup M] [LeftHomModule A M]

/-- Scalar action of `CompatRingType1 A` on `RegularCompatAddGroup M`:
`a •' m = β⁻¹ (a • m)` (`\label{CSTR1}`). -/
@[instance_reducible]
noncomputable instance CompatRingType1.instSMulRegularCompatAddGroup :
    SMul (CompatRingType1 A) (RegularCompatAddGroup M) where
  smul a m := ⟨(AddHomGroup.twistEquiv M).symm (a.val • m.val)⟩

theorem CompatRingType1.val_smul_def (a : CompatRingType1 A) (m : RegularCompatAddGroup M) :
    (a • m).val = (AddHomGroup.twistEquiv M).symm (a.val • m.val) := rfl

@[simp]
theorem CompatRingType1.val_smul [IsAlphaHomRingType1 A] [IsRegularAddHomGroup A]
    (a : CompatRingType1 A) (m : RegularCompatAddGroup M) :
    (a • m).val =
      (AddHomGroup.twistEquiv A).symm a.val • (AddHomGroup.twistEquiv M).symm m.val := by
  apply AddHomGroup.twist_injective
  rw [CompatRingType1.val_smul_def, AddHomGroup.twist_twistEquiv_symm, LeftHomModule.twist_smul,
    AddHomGroup.twist_twistEquiv_symm, AddHomGroup.twist_twistEquiv_symm]

theorem CompatRingType1.hom_smul_eq (a : CompatRingType1 A) (m : RegularCompatAddGroup M) :
    a.val • m.val = AddHomGroup.twist (a • m).val := by
  rw [CompatRingType1.val_smul_def, AddHomGroup.twist_twistEquiv_symm]

variable [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A]

/-- Proposition `\label{CSTR1}`: `RegularCompatAddGroup M` is an ordinary left module over
the compatible ring `CompatRingType1 A`. -/
@[instance_reducible]
noncomputable instance CompatRingType1.instModuleRegularCompatAddGroup :
    Module (CompatRingType1 A) (RegularCompatAddGroup M) where
  smul := (· • ·)
  one_smul m := by
    ext
    rw [CompatRingType1.val_smul_def, CompatRingType1.val_one, LeftHomModule.one_smul_hom,
      AddHomGroup.twistEquiv_symm_twist]
  mul_smul a b m := by
    ext
    apply AddHomGroup.iterate_twist_injective 2
    have hmul : (a * b).val = (AddHomGroup.twistEquiv A).symm (a.val * b.val) := by
      apply HomRingType1.mulTwist_injective (A := A)
      rw [CompatRingType1.val_mul_def, HomRingType1.mulTwist_mulTwistEquiv_symm,
        HomRingType1.mulTwist_eq_twist_apply, AddHomGroup.twist_twistEquiv_symm]
    simp only [CompatRingType1.val_smul_def, Function.iterate_succ_apply',
      Function.iterate_zero_apply, AddHomGroup.twist_twistEquiv_symm,
      LeftHomModule.twist_smul, hmul, LeftHomModule.mul_smul_twist]
  smul_zero a := by
    ext
    rw [CompatRingType1.val_smul_def, RegularCompatAddGroup.val_zero, LeftHomModule.smul_zero,
      AddHomGroup.twistEquiv_symm_zero]
  smul_add a m₁ m₂ := by
    ext
    apply AddHomGroup.iterate_twist_injective 2
    simp only [CompatRingType1.val_smul_def, RegularCompatAddGroup.val_add_def,
      Function.iterate_succ_apply', Function.iterate_zero_apply,
      AddHomGroup.twist_twistEquiv_symm, LeftHomModule.twist_smul, LeftHomModule.left_smul_add,
      AddHomGroup.map_add_twist]
  add_smul a b m := by
    ext
    apply AddHomGroup.iterate_twist_injective 2
    simp only [CompatRingType1.val_smul_def, CompatRingType1.val_add_def,
      Function.iterate_succ_apply', Function.iterate_zero_apply,
      AddHomGroup.twist_twistEquiv_symm, LeftHomModule.twist_smul, LeftHomModule.add_smul_twist,
      RegularCompatAddGroup.val_add_def, AddHomGroup.map_add_twist]
  zero_smul m := by
    ext
    rw [CompatRingType1.val_smul_def, CompatRingType1.val_zero, LeftHomModule.zero_smul,
      AddHomGroup.twistEquiv_symm_zero, RegularCompatAddGroup.val_zero]

/-- Repaired axioms `(MM1)'`–`(MM5)` for `\label{CSTR1}` (`main.tex:2676–2688`). -/
theorem compatModule_mm1_to_mm5 (a b : A) (m₁ m₂ : M) :
    (AddHomGroup.twistEquiv M).symm (a • (AddHomGroup.twistEquiv M).symm (m₁ + m₂)) =
        (AddHomGroup.twistEquiv M).symm
          ((AddHomGroup.twistEquiv M).symm (a • m₁) + (AddHomGroup.twistEquiv M).symm (a • m₂)) ∧
      (AddHomGroup.twistEquiv M).symm ((AddHomGroup.twistEquiv A).symm (a + b) • m₁) =
        (AddHomGroup.twistEquiv M).symm
          ((AddHomGroup.twistEquiv M).symm (a • m₁) + (AddHomGroup.twistEquiv M).symm (b • m₁)) ∧
      (AddHomGroup.twistEquiv M).symm (a • (AddHomGroup.twistEquiv M).symm (b • m₁)) =
        (AddHomGroup.twistEquiv M).symm ((AddHomGroup.twistEquiv A).symm (a * b) • m₁) ∧
      (AddHomGroup.twistEquiv M).symm ((1 : A) • m₁) = m₁ ∧
      (AddHomGroup.twistEquiv A a • m₁) =
        AddHomGroup.twist (a • (AddHomGroup.twistEquiv M).symm m₁) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := congrArg RegularCompatAddGroup.val
      (smul_add (⟨a⟩ : CompatRingType1 A) (⟨m₁⟩ : RegularCompatAddGroup M) ⟨m₂⟩)
    rw [CompatRingType1.val_smul_def, RegularCompatAddGroup.val_add_def,
      RegularCompatAddGroup.val_add_def, CompatRingType1.val_smul_def,
      CompatRingType1.val_smul_def] at h
    exact h
  · have h := congrArg RegularCompatAddGroup.val
      (add_smul (⟨a⟩ : CompatRingType1 A) ⟨b⟩ (⟨m₁⟩ : RegularCompatAddGroup M))
    rw [CompatRingType1.val_smul_def, CompatRingType1.val_add_def,
      RegularCompatAddGroup.val_add_def, CompatRingType1.val_smul_def,
      CompatRingType1.val_smul_def] at h
    exact h
  · have h := congrArg RegularCompatAddGroup.val
      (mul_smul (⟨a⟩ : CompatRingType1 A) ⟨b⟩ (⟨m₁⟩ : RegularCompatAddGroup M))
    have hmul : ((⟨a⟩ : CompatRingType1 A) * ⟨b⟩).val =
        (AddHomGroup.twistEquiv A).symm (a * b) := by
      apply HomRingType1.mulTwist_injective (A := A)
      rw [CompatRingType1.val_mul_def, HomRingType1.mulTwist_mulTwistEquiv_symm,
        HomRingType1.mulTwist_eq_twist_apply, AddHomGroup.twist_twistEquiv_symm]
    rw [CompatRingType1.val_smul_def, CompatRingType1.val_smul_def,
      CompatRingType1.val_smul_def, hmul] at h
    exact h.symm
  · exact congrArg RegularCompatAddGroup.val
      (one_smul (CompatRingType1 A) (⟨m₁⟩ : RegularCompatAddGroup M))
  · rw [LeftHomModule.twist_smul, AddHomGroup.twist_twistEquiv_symm,
      AddHomGroup.twistEquiv_apply]

/-- Equation `\label{cstr2}`: `β' (a •' m) = α' a •' β' m` on the compatible module. -/
theorem compat_twist_smul (a : CompatRingType1 A) (m : RegularCompatAddGroup M) :
    RegularCompatAddGroup.twistAddEquiv M (a • m) =
      CompatRingType1.alphaRingEquiv A a • RegularCompatAddGroup.twistAddEquiv M m := by
  ext
  rw [RegularCompatAddGroup.val_twistAddEquiv, CompatRingType1.val_smul_def,
    AddHomGroup.twist_twistEquiv_symm, CompatRingType1.val_smul_def,
    CompatRingType1.val_alphaRingEquiv, RegularCompatAddGroup.val_twistAddEquiv,
    ← LeftHomModule.twist_smul, AddHomGroup.twistEquiv_symm_twist]

/-- Theorem `\label{modmod}` Part (1): `RegularCompatAddGroup M` is a `CompatRingType1 A`-module
satisfying `\label{cstr2}`. -/
theorem modmod_part1 :
    (∀ (a : CompatRingType1 A) (m₁ m₂ : RegularCompatAddGroup M),
        a • (m₁ + m₂) = a • m₁ + a • m₂) ∧
      (∀ (a b : CompatRingType1 A) (m : RegularCompatAddGroup M), (a + b) • m = a • m + b • m) ∧
      (∀ (a b : CompatRingType1 A) (m : RegularCompatAddGroup M), (a * b) • m = a • (b • m)) ∧
      (∀ m : RegularCompatAddGroup M, (1 : CompatRingType1 A) • m = m) ∧
      (∀ (a : CompatRingType1 A) (m : RegularCompatAddGroup M),
        RegularCompatAddGroup.twistAddEquiv M (a • m) =
          CompatRingType1.alphaRingEquiv A a • RegularCompatAddGroup.twistAddEquiv M m) :=
  ⟨smul_add, add_smul, mul_smul, one_smul (CompatRingType1 A), compat_twist_smul⟩

end CompatModule

section TwistHomModule

variable {R : Type u} {M₀ : Type v} [Ring R] [AddCommGroup M₀] [Module R M₀]

/-- Scalar multiplication of `TwistHomRingType1 α α` on `AddTwistHomGroup β`:
`a • m = ⟨β (a.val • m.val)⟩`. -/
@[instance_reducible]
instance instSMulTwistHomRingAddTwistHomGroup {α : R →+* R} {β : M₀ →+ M₀} :
    SMul (TwistHomRingType1 α α) (AddTwistHomGroup β) where
  smul a m := ⟨β (a.val • m.val)⟩

@[simp]
theorem val_smul_twistHomRingType1 {α : R →+* R} {β : M₀ →+ M₀}
    (a : TwistHomRingType1 α α) (m : AddTwistHomGroup β) :
    (a • m).val = β (a.val • m.val) := rfl

/-- Theorem `\label{modmod}` Part (2): given an ordinary `R`-module `M₀`, a ring endomorphism
`α : R →+* R`, and an additive endomorphism `β : M₀ →+ M₀` satisfying `β (a • m) = α a • β m`,
`AddTwistHomGroup β` is a left Hom-module over `TwistHomRingType1 α α`. -/
@[instance_reducible, expose]
def twistHomModule (α : R →+* R) (β : M₀ →+ M₀)
    (hβ : ∀ (a : R) (m : M₀), β (a • m) = α a • β m) :
    LeftHomModule (TwistHomRingType1 α α) (AddTwistHomGroup β) where
  smul := (· • ·)
  left_smul_add a m₁ m₂ := by
    ext
    change β (α a.val • β (m₁.val + m₂.val)) = β (β (a.val • m₁.val) + β (a.val • m₂.val))
    simp only [hβ, map_add, smul_add]
  add_smul_twist a b m := by
    ext
    change β (α (a.val + b.val) • β m.val) = β (β (a.val • m.val) + β (b.val • m.val))
    simp only [hβ, map_add, add_smul]
  mul_smul_twist a b m := by
    ext
    change β (α (a.val * b.val) • β m.val) = β (α a.val • β (b.val • m.val))
    simp only [hβ, map_mul, mul_smul]
  one_smul_hom m := by
    ext
    change β ((1 : R) • m.val) = β m.val
    rw [one_smul]

instance {α : R →+* R} {β : M₀ →+ M₀}
    [hβ : Fact (∀ (a : R) (m : M₀), β (a • m) = α a • β m)] :
    LeftHomModule (TwistHomRingType1 α α) (AddTwistHomGroup β) :=
  twistHomModule α β hβ.out

/-- Applying `twistHomModule` to `CompatRingType1 A` and `RegularCompatAddGroup M` recovers the
original `LeftHomModule A M` under the canonical isomorphisms. -/
theorem toAddTwistHomGroupEquiv_smul {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    (a : A) (m : M) :
    RegularCompatAddGroup.toAddTwistHomGroupEquiv (a • m) =
      CompatRingType1.toTwistHomRingType1Equiv A a •
        RegularCompatAddGroup.toAddTwistHomGroupEquiv m := by
  ext
  change a • m = AddHomGroup.twist ((⟨a⟩ : CompatRingType1 A) •
    (⟨m⟩ : RegularCompatAddGroup M)).val
  exact CompatRingType1.hom_smul_eq ⟨a⟩ ⟨m⟩

end TwistHomModule

/-- Counterexample showing the literal equations `(MM1)` and `(MM2)` printed at
`main.tex:2676, 2679` (missing inner `β⁻¹` and `α⁻¹`) fail on regular Hom-modules. -/
theorem mm1_mm2_source_counterexample :
    (∃ (A : Type) (_ : UnitaryHomRingType1 A) (_ : IsAlphaHomRingType1 A)
        (_ : IsRegularHomRingType1 A) (M : Type) (_ : AddHomGroup M)
        (_ : IsAddCommHomGroup M) (_ : IsRegularAddHomGroup M) (_ : LeftHomModule A M)
        (a : A) (m₁ m₂ : M),
        (AddHomGroup.twistEquiv M).symm (a • (m₁ + m₂)) ≠
          (AddHomGroup.twistEquiv M).symm ((AddHomGroup.twistEquiv M).symm (a • m₁ + a • m₂))) ∧
      (∃ (A : Type) (_ : UnitaryHomRingType1 A) (_ : IsAlphaHomRingType1 A)
        (_ : IsRegularHomRingType1 A) (M : Type) (_ : AddHomGroup M)
        (_ : IsAddCommHomGroup M) (_ : IsRegularAddHomGroup M) (_ : LeftHomModule A M)
        (a b : A) (m₁ : M),
        (AddHomGroup.twistEquiv M).symm ((a + b) • m₁) ≠
          (AddHomGroup.twistEquiv M).symm
            ((AddHomGroup.twistEquiv M).symm (a • m₁ + b • m₁))) := by
  refine ⟨?_, ?_⟩
  · let R := TwistHomRingType1 (RingHom.id ℤ) (RingHom.id ℤ)
    let M := AddTwistHomGroup (-AddMonoidHom.id ℤ)
    have hreg : IsRegularAddHomGroup M := AddTwistHomGroup.isRegular_iff.mpr
      ⟨fun _ _ h => neg_injective (by simpa using h), fun b => ⟨-b, by simp⟩⟩
    have hβ : Fact (∀ (a m : ℤ),
        (-AddMonoidHom.id ℤ) (a • m) = (RingHom.id ℤ) a • (-AddMonoidHom.id ℤ) m) :=
      ⟨fun a m => by simp⟩
    refine ⟨R, inferInstance, inferInstance, inferInstance, M, inferInstance, inferInstance,
      hreg, inferInstance, (1 : R), ⟨1⟩, ⟨1⟩, fun h => ?_⟩
    have hv := congrArg (fun x : M => (AddHomGroup.twist (AddHomGroup.twist x)).val) h
    simp only [AddHomGroup.twist_twistEquiv_symm] at hv
    change -(-(1 * -(1 + 1) : ℤ)) = -(-(1 * 1) + -(1 * 1)) at hv
    omega
  · let swapEquiv : (ℤ × ℤ) ≃+* (ℤ × ℤ) :=
      { toFun := Prod.swap, invFun := Prod.swap
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
    let A := TwistHomRingType1 swapEquiv.toRingHom swapEquiv.toRingHom
    refine ⟨A, inferInstance, inferInstance, inferInstance, A, inferInstance, inferInstance,
      inferInstance, inferInstance, ⟨(1, 0)⟩, ⟨(1, 0)⟩, ⟨(1, 1)⟩, fun h => ?_⟩
    have hv := congrArg (fun x : A => (AddHomGroup.twist (AddHomGroup.twist x)).val) h
    simp only [AddHomGroup.twist_twistEquiv_symm] at hv
    have hv1 := congrArg Prod.fst hv
    change ((swapEquiv (swapEquiv (swapEquiv ((1, 0) + (1, 0)) * (1, 1)))).1 : ℤ) =
      (swapEquiv (swapEquiv ((1, 0) * (1, 1)) + swapEquiv ((1, 0) * (1, 1)))).1 at hv1
    simp [swapEquiv] at hv1

end ModuleConstructions

end Papers.arxiv_2101_03333

end
