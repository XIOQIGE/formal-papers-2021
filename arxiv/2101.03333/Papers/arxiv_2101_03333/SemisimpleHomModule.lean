module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2101_03333.HomModuleDirectSum

import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Abel

/-!
# Simple Left Hom-Modules and Regularity

Formalization of Lemma `\label{simple1}`, Theorem `\label{simple2}`, and Proposition L2835 in
Section 8 of Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, and Esmael Peyghan, *Free
Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 2823–2840).

## Main declarations

- `kerTwistSubmoduleOfZeroClosed`, `kerTwistSubmodule`, `Simple1CounterModule`,
  `simple1_counterexample`: sharp repairs and finite counterexample for Lemma `\label{simple1}`.
- `simple2_zero_twist_counterexample`, `simple2_infinite_shift_counterexample`,
  `isRegular_of_isSimple_of_regularRing`, `isRegular_of_isSimple_of_zeroClosed_finite`,
  `isRegular_of_isSimple_of_surjective`, `twistHomModule_isRegular_of_isSimple`:
  counterexamples and sharp repairs for Theorem `\label{simple2}`.
- `compatTwistLeftHomModule`, `isSimpleHomModule_addTwistHomGroup_of_isSimpleModule`,
  `isSimpleHomModule_of_isSimpleModule_compat`: Proposition L2835.

## Source correspondence

- Lemma `\label{simple1}` (lines 2823–2828): `simple1_counterexample`,
  `kerTwistSubmoduleOfZeroClosed`, `kerTwistSubmodule`.
- Theorem `\label{simple2}` (lines 2829–2834): `simple2_zero_twist_counterexample`,
  `simple2_infinite_shift_counterexample`, `isRegular_of_isSimple_of_regularRing`,
  `isRegular_of_isSimple_of_zeroClosed_finite`, `isRegular_of_isSimple_of_surjective`,
  `twistHomModule_isRegular_of_isSimple`.
- Proposition (lines 2835–2840): `compatTwistLeftHomModule`,
  `isSimpleHomModule_addTwistHomGroup_of_isSimpleModule`,
  `isSimpleHomModule_of_isSimpleModule_compat`.

## Formalization notes

- Lemma `\label{simple1}` (`main.tex:2823–2828`): for a non-regular left Hom-module with
  `-(0 : M) ≠ 0`, `ker β` need not be closed under negation (`simple1_counterexample`). Under
  `-(0 : M) = 0` and `∀ a, HomRingType1.mulTwist a • (0 : M) = 0`, `ker β` is a left
  `A`-Hom-submodule (`kerTwistSubmoduleOfZeroClosed`).
- Theorem `\label{simple2}` (`main.tex:2829–2834`): a simple left Hom-module can have `β = 0`
  (`simple2_zero_twist_counterexample`), and even with `-(0) = 0`, `a • 0 = 0`, `x + -y = 0 →
  x = y`, and `β ≠ 0`, an infinite simple module over a non-regular Hom-ring can have injective
  non-surjective `β` (`simple2_infinite_shift_counterexample`). Adding regularity of `A` or
  finiteness of `M` yields `IsRegularAddHomGroup M`.
-/

public section

namespace Papers.arxiv_2101_03333

open Function

universe u v

/-! ### Lemma `\label{simple1}`: Kernel of `β` -/

section KerTwistSubmodule

private theorem LeftHomModule.twist_smul_unital {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    (a : A) (m : M) :
    AddHomGroup.twist (a • m) = HomRingType1.mulTwist a • AddHomGroup.twist m := by
  rw [← LeftHomModule.one_smul_hom (A := A) (a • m), ← HomRingType1.twist_one_eq (A := A),
    ← LeftHomModule.mul_smul_twist 1 a m, HomRingType1.one_mul_eq]

/-- Repair of Lemma `\label{simple1}` (`main.tex:2823–2828`): whenever `-(0 : M) = 0` and
`HomRingType1.mulTwist a • (0 : M) = 0` for all `a : A`, `ker β` is a left `A`-Hom-submodule
of `M`. -/
def kerTwistSubmoduleOfZeroClosed (A : Type u) (M : Type v)
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    (hneg : -(0 : M) = 0) (hsmul : ∀ a : A, HomRingType1.mulTwist a • (0 : M) = 0) :
    LeftHomSubmodule A M where
  carrier := {m : M | AddHomGroup.twist m = 0}
  zero_mem' := AddHomGroup.map_zero_twist
  add_mem' {x y} hx hy := by
    change AddHomGroup.twist (x + y) = 0
    rw [AddHomGroup.map_add_twist, hx, hy, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
  neg_mem' {x} hx := by
    change AddHomGroup.twist (-x) = 0
    rw [AddHomGroup.twist_neg_of_neg_zero hneg x, hx, hneg]
  smul_mem' a {x} hx := by
    change AddHomGroup.twist (a • x) = 0
    rw [LeftHomModule.twist_smul_unital, hx, hsmul a]

@[simp] theorem mem_kerTwistSubmoduleOfZeroClosed {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    (hneg : -(0 : M) = 0) (hsmul : ∀ a : A, HomRingType1.mulTwist a • (0 : M) = 0) {m : M} :
    m ∈ kerTwistSubmoduleOfZeroClosed A M hneg hsmul ↔ AddHomGroup.twist m = 0 := Iff.rfl

/-- Kernel of `β` as a left `A`-Hom-submodule of a regular module over a unitary `α`-Hom-ring. -/
def kerTwistSubmodule (A : Type u) (M : Type v)
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M] :
    LeftHomSubmodule A M :=
  kerTwistSubmoduleOfZeroClosed A M AddHomGroup.neg_zero fun _ => LeftHomModule.smul_zero _

@[simp] theorem mem_kerTwistSubmodule {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    {m : M} : m ∈ kerTwistSubmodule A M ↔ AddHomGroup.twist m = 0 := Iff.rfl

/-- Five-element non-regular additive Hom-group with `-(0) = 1 ≠ 0` and `-3 = 4` showing that
`ker β = {0, 1, 2, 3}` need not be closed under negation (`main.tex:2823–2828`). -/
@[ext]
structure Simple1CounterModule where
  /-- Underlying element of `Fin 5`. -/
  val : Fin 5
  deriving DecidableEq

namespace Simple1CounterModule

/-- Twist table for `Simple1CounterModule`. -/
@[expose] def twistVal : Fin 5 → Fin 5
  | 4 => 2
  | _ => 0

/-- Negation table for `Simple1CounterModule`. -/
@[expose] def negVal : Fin 5 → Fin 5
  | 3 => 4
  | _ => 1

/-- Addition table for `Simple1CounterModule`. -/
@[expose] def addVal (x y : Fin 5) : Fin 5 :=
  if x = 0 then twistVal y
  else if y = 0 then twistVal x
  else if (x = 1 ∨ x = 4) ∧ (y = 1 ∨ y = 4) then 1
  else 0

/-- Verified finite `AddHomGroup` and commutativity identities for `Simple1CounterModule`. -/
theorem axioms_ok :
    (∀ a b c : Fin 5, addVal (twistVal a) (addVal b c) = addVal (addVal a b) (twistVal c)) ∧
      (∀ a b : Fin 5, twistVal (addVal a b) = addVal (twistVal a) (twistVal b)) ∧
      (∀ a : Fin 5, addVal a 0 = twistVal a) ∧
      (∀ a : Fin 5, addVal 0 a = twistVal a) ∧
      (∀ a b : Fin 5, negVal (addVal a b) = addVal (negVal b) (negVal a)) ∧
      (∀ a : Fin 5, addVal a (negVal a) = 0 ∨ twistVal (addVal a (negVal a)) = 0) ∧
      (∀ a : Fin 5, addVal (negVal a) a = 0 ∨ twistVal (addVal (negVal a) a) = 0) ∧
      (∀ a b : Fin 5, addVal a b = addVal b a) := by
  decide

instance : AddHomGroup Simple1CounterModule where
  add x y := ⟨addVal x.val y.val⟩
  zero := ⟨0⟩
  neg x := ⟨negVal x.val⟩
  twist x := ⟨twistVal x.val⟩
  add_hom_assoc a b c := congrArg mk (axioms_ok.1 a.val b.val c.val)
  map_add a b := congrArg mk (axioms_ok.2.1 a.val b.val)
  add_zero a := congrArg mk (axioms_ok.2.2.1 a.val)
  zero_add a := congrArg mk (axioms_ok.2.2.2.1 a.val)
  map_zero := rfl
  add_neg_rev a b := congrArg mk (axioms_ok.2.2.2.2.1 a.val b.val)
  exists_neg_index a := ⟨1,
    by cases a with | mk a => revert a; decide,
    by cases a with | mk a => revert a; decide⟩

instance : IsAddCommHomGroup Simple1CounterModule where
  add_comm a b := congrArg mk (axioms_ok.2.2.2.2.2.2.2 a.val b.val)

end Simple1CounterModule

/-- Counterexample to literal Lemma `\label{simple1}` (`main.tex:2823–2828`): over the regular
unitary `α`-Hom-ring `(ZMod 2)_{id, id}`, a non-regular module satisfying `a • 0 = 0` can have
`ker β` fail to be an `A`-submodule because `-3 = 4 ∉ ker β`. -/
theorem simple1_counterexample :
    ∃ (A : Type) (_ : UnitaryHomRingType1 A) (_ : IsAlphaHomRingType1 A)
        (_ : IsRegularHomRingType1 A) (M : Type) (_ : AddHomGroup M)
        (_ : IsAddCommHomGroup M) (_ : LeftHomModule A M),
      (∀ a : A, a • (0 : M) = 0) ∧
      ¬ ∃ N : LeftHomSubmodule A M, (N : Set M) = {m : M | AddHomGroup.twist m = 0} := by
  let A := TwistHomRingType1 (RingHom.id (ZMod 2)) (RingHom.id (ZMod 2))
  let h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  let _ : LeftHomModule A Simple1CounterModule :=
    { smul := fun a m => if a.val = 0 then 0 else AddHomGroup.twist m
      left_smul_add := fun ⟨a⟩ ⟨m₁⟩ ⟨m₂⟩ => by
        rcases h01 a with rfl | rfl
        · change (0 : Simple1CounterModule) = 0 + 0; decide
        · change AddHomGroup.twist (⟨m₁⟩ + ⟨m₂⟩ : Simple1CounterModule) =
            AddHomGroup.twist ⟨m₁⟩ + AddHomGroup.twist ⟨m₂⟩
          exact AddHomGroup.map_add_twist _ _
      add_smul_twist := fun ⟨a⟩ ⟨b⟩ ⟨m⟩ => by
        rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
          (apply Simple1CounterModule.ext; revert m; decide)
      mul_smul_twist := fun ⟨a⟩ ⟨b⟩ ⟨m⟩ => by
        rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> rfl
      one_smul_hom := fun ⟨m⟩ => rfl }
  refine ⟨A, inferInstance, inferInstance, inferInstance, Simple1CounterModule,
    inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rintro ⟨a⟩
    rcases h01 a with rfl | rfl <;> rfl
  · rintro ⟨N, hN⟩
    have h3 : (⟨3⟩ : Simple1CounterModule) ∈ (N : Set Simple1CounterModule) := by
      rw [hN]; change AddHomGroup.twist (⟨3⟩ : Simple1CounterModule) = 0; decide
    have hneg3 : -(⟨3⟩ : Simple1CounterModule) ∈ (N : Set Simple1CounterModule) := N.neg_mem h3
    rw [hN] at hneg3
    change AddHomGroup.twist (-(⟨3⟩ : Simple1CounterModule)) = 0 at hneg3
    exact absurd (congrArg Simple1CounterModule.val hneg3) (by decide)

end KerTwistSubmodule

/-! ### Theorem `\label{simple2}`: Simple Left Hom-Modules and Regularity -/

section SimpleImpliesRegular

/-- Finite counterexample to Theorem `\label{simple2}` (`main.tex:2829–2834`): a simple
zero-closed left Hom-module over `(ZMod 2)_{id, id}` with `β = 0`. -/
theorem simple2_zero_twist_counterexample :
    ∃ (A : Type) (_ : UnitaryHomRingType1 A) (_ : IsAlphaHomRingType1 A)
        (_ : IsRegularHomRingType1 A) (M : Type) (_ : AddHomGroup M)
        (_ : IsAddCommHomGroup M) (_ : LeftHomModule A M),
      Finite M ∧ IsSimpleHomModule A M ∧ -(0 : M) = 0 ∧ (∀ a : A, a • (0 : M) = 0) ∧
        (∀ m : M, AddHomGroup.twist m = 0) ∧ ¬ IsRegularAddHomGroup M := by
  let A := TwistHomRingType1 (RingHom.id (ZMod 2)) (RingHom.id (ZMod 2))
  let β : ZMod 2 →+ ZMod 2 := 0
  let M := AddTwistHomGroup β
  have : Finite M := Finite.of_equiv (ZMod 2)
    ⟨AddTwistHomGroup.mk, AddTwistHomGroup.val, fun _ => rfl, fun _ => rfl⟩
  have hβ : Fact (∀ (a m : ZMod 2), β (a • m) = RingHom.id (ZMod 2) a • β m) :=
    ⟨fun _ _ => by simp [β]⟩
  refine ⟨A, inferInstance, inferInstance, inferInstance, M, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, by ext; change -(0 : ZMod 2) = 0; simp,
    fun ⟨a⟩ => by ext; change β (a • (0 : ZMod 2)) = 0; simp, fun _ => rfl, fun hreg => ?_⟩
  · refine ⟨⟨⟨0⟩, ⟨1⟩, fun h => absurd (congrArg AddTwistHomGroup.val h) (by decide)⟩,
      fun N => ?_⟩
    by_cases h1 : (⟨1⟩ : M) ∈ N
    · right; ext ⟨x⟩; simp only [LeftHomSubmodule.mem_top, iff_true]
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) x with rfl | rfl
      · exact N.zero_mem
      · exact h1
    · left; ext ⟨x⟩; simp only [SetLike.mem_coe, Set.mem_singleton_iff]
      refine ⟨fun hx => ?_, fun hx => hx ▸ N.zero_mem⟩
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) x with rfl | rfl
      · rfl
      · exact absurd hx h1
  · have h01 : (⟨0⟩ : M) = ⟨1⟩ := hreg.bijective_twist.1 rfl
    exact absurd (congrArg AddTwistHomGroup.val h01) (by decide)

private noncomputable def natShiftRight : AddMonoid.End (ℕ →₀ ZMod 2) :=
  Finsupp.embDomain.addMonoidHom ⟨Nat.succ, Nat.succ_injective⟩

private noncomputable def natShiftLeft : AddMonoid.End (ℕ →₀ ZMod 2) :=
  Finsupp.comapDomain.addMonoidHom Nat.succ_injective

private lemma natShiftLeft_natShiftRight (x : ℕ →₀ ZMod 2) :
    natShiftLeft (natShiftRight x) = x :=
  Finsupp.comapDomain_embDomain ⟨Nat.succ, Nat.succ_injective⟩ x

private noncomputable def finCoEndSubring : Subring (AddMonoid.End (ℕ →₀ ZMod 2)) where
  carrier := {φ | ∃ (c : ZMod 2) (N : ℕ), ∀ (x : ℕ →₀ ZMod 2) (k : ℕ), N ≤ k → φ x k = c * x k}
  zero_mem' := ⟨0, 0, fun _ _ _ => by simp⟩
  one_mem' := ⟨1, 0, fun _ _ _ => by simp⟩
  add_mem' := by
    rintro φ ψ ⟨c₁, N₁, h₁⟩ ⟨c₂, N₂, h₂⟩
    refine ⟨c₁ + c₂, max N₁ N₂, fun x k hk => ?_⟩
    change φ x k + ψ x k = (c₁ + c₂) * x k
    rw [h₁ x k (le_trans (le_max_left _ _) hk), h₂ x k (le_trans (le_max_right _ _) hk), add_mul]
  neg_mem' := by
    rintro φ ⟨c, N, h⟩
    refine ⟨-c, N, fun x k hk => ?_⟩
    change -(φ x k) = (-c) * x k
    rw [h x k hk, neg_mul]
  mul_mem' := by
    rintro φ ψ ⟨c₁, N₁, h₁⟩ ⟨c₂, N₂, h₂⟩
    refine ⟨c₁ * c₂, max N₁ N₂, fun x k hk => ?_⟩
    change φ (ψ x) k = (c₁ * c₂) * x k
    rw [h₁ (ψ x) k (le_trans (le_max_left _ _) hk),
      h₂ x k (le_trans (le_max_right _ _) hk), mul_assoc]

private noncomputable def finCoEndTailCoeff (φ : finCoEndSubring) : ZMod 2 :=
  Classical.choose φ.2

private lemma finCoEndTailCoeff_eq {φ : finCoEndSubring} {c : ZMod 2} {N : ℕ}
    (hc : ∀ (x : ℕ →₀ ZMod 2) (k : ℕ), N ≤ k → φ.1 x k = c * x k) :
    finCoEndTailCoeff φ = c := by
  obtain ⟨N₀, h₀⟩ := Classical.choose_spec φ.2
  let m := max N₀ N
  have h1 := h₀ (Finsupp.single m 1) m (le_max_left _ _)
  have h2 := hc (Finsupp.single m 1) m (le_max_right _ _)
  rw [Finsupp.single_eq_same, mul_one] at h1 h2
  exact h1.symm.trans h2

private noncomputable def finCoEndTailHom : finCoEndSubring →+* ZMod 2 where
  toFun := finCoEndTailCoeff
  map_zero' := finCoEndTailCoeff_eq fun _ _ (_ : 0 ≤ _) => by simp
  map_one' := finCoEndTailCoeff_eq fun _ _ (_ : 0 ≤ _) => by simp
  map_add' φ ψ := by
    obtain ⟨c₁, N₁, h₁⟩ := φ.2
    obtain ⟨c₂, N₂, h₂⟩ := ψ.2
    rw [finCoEndTailCoeff_eq h₁, finCoEndTailCoeff_eq h₂]
    exact finCoEndTailCoeff_eq (φ := φ + ψ) (N := max N₁ N₂) fun x k hk => by
      change φ.1 x k + ψ.1 x k = (c₁ + c₂) * x k
      rw [h₁ x k (le_trans (le_max_left _ _) hk),
        h₂ x k (le_trans (le_max_right _ _) hk), add_mul]
  map_mul' φ ψ := by
    obtain ⟨c₁, N₁, h₁⟩ := φ.2
    obtain ⟨c₂, N₂, h₂⟩ := ψ.2
    rw [finCoEndTailCoeff_eq h₁, finCoEndTailCoeff_eq h₂]
    exact finCoEndTailCoeff_eq (φ := φ * ψ) (N := max N₁ N₂) fun x k hk => by
      change φ.1 (ψ.1 x) k = (c₁ * c₂) * x k
      rw [h₁ (ψ.1 x) k (le_trans (le_max_left _ _) hk),
        h₂ x k (le_trans (le_max_right _ _) hk), mul_assoc]

private lemma end_add_apply (f g : AddMonoid.End (ℕ →₀ ZMod 2)) (x : ℕ →₀ ZMod 2) :
    (f + g) x = f x + g x := rfl
private lemma end_sub_apply (f g : AddMonoid.End (ℕ →₀ ZMod 2)) (x : ℕ →₀ ZMod 2) :
    (f - g) x = f x - g x := rfl
private lemma end_mul_apply (f g : AddMonoid.End (ℕ →₀ ZMod 2)) (x : ℕ →₀ ZMod 2) :
    (f * g) x = f (g x) := rfl
private lemma end_one_apply (x : ℕ →₀ ZMod 2) :
    (1 : AddMonoid.End (ℕ →₀ ZMod 2)) x = x := rfl

private noncomputable def scaleIdHom (c : ZMod 2) : AddMonoid.End (ℕ →₀ ZMod 2) where
  toFun x := c • x
  map_zero' := smul_zero c
  map_add' x y := smul_add c x y

private lemma scaleIdHom_comm (c : ZMod 2) (f : AddMonoid.End (ℕ →₀ ZMod 2))
    (x : ℕ →₀ ZMod 2) : f (scaleIdHom c x) = scaleIdHom c (f x) := by
  change f (c • x) = c • f x
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl
  · rw [zero_smul, zero_smul, map_zero]
  · rw [one_smul, one_smul]

private noncomputable def finCoShiftFun (φ : finCoEndSubring) :
    AddMonoid.End (ℕ →₀ ZMod 2) :=
  scaleIdHom (finCoEndTailHom φ) +
    natShiftRight * ((φ.1 - scaleIdHom (finCoEndTailHom φ)) * natShiftLeft)

private lemma finCoShiftFun_mem (φ : finCoEndSubring) :
    finCoShiftFun φ ∈ finCoEndSubring := by
  obtain ⟨c, N, h⟩ := φ.2
  have hc : finCoEndTailHom φ = c := finCoEndTailCoeff_eq h
  refine ⟨c, N + 1, fun x k hk => ?_⟩
  rcases Nat.exists_eq_add_of_le hk with ⟨d, rfl⟩
  have hk0 : N + 1 + d = Nat.succ (N + d) := by omega
  rw [hk0]
  have h1 : (natShiftRight ((φ.1 - scaleIdHom (finCoEndTailHom φ)) (natShiftLeft x)))
      (Nat.succ (N + d)) = 0 := by
    change Finsupp.embDomain ⟨Nat.succ, Nat.succ_injective⟩ _
      ((⟨Nat.succ, Nat.succ_injective⟩ : ℕ ↪ ℕ) (N + d)) = 0
    rw [Finsupp.embDomain_apply_self]
    change φ.1 (natShiftLeft x) (N + d) - finCoEndTailHom φ • (natShiftLeft x) (N + d) = 0
    rw [h (natShiftLeft x) (N + d) (by omega), hc, smul_eq_mul, sub_self]
  change (scaleIdHom (finCoEndTailHom φ) x) (Nat.succ (N + d)) +
    (natShiftRight ((φ.1 - scaleIdHom (finCoEndTailHom φ)) (natShiftLeft x)))
      (Nat.succ (N + d)) = c * x (Nat.succ (N + d))
  rw [h1, add_zero]
  change finCoEndTailHom φ • x (Nat.succ (N + d)) = c * x (Nat.succ (N + d))
  rw [hc, smul_eq_mul]

private lemma natShiftLeft_finCoShiftFun (φ : finCoEndSubring) (x : ℕ →₀ ZMod 2) :
    natShiftLeft (finCoShiftFun φ x) = φ.1 (natShiftLeft x) := by
  rw [finCoShiftFun, end_add_apply, map_add, scaleIdHom_comm, end_mul_apply, end_mul_apply,
    natShiftLeft_natShiftRight, end_sub_apply, add_sub_cancel]

private noncomputable def finCoShiftRingHom : finCoEndSubring →+* finCoEndSubring where
  toFun φ := ⟨finCoShiftFun φ, finCoShiftFun_mem φ⟩
  map_zero' := by
    apply Subtype.ext; apply AddMonoidHom.ext; intro x
    change finCoShiftFun 0 x = 0
    have h0 : finCoEndTailHom 0 = 0 := map_zero _
    have hs : scaleIdHom 0 = 0 := AddMonoidHom.ext fun y => zero_smul (ZMod 2) y
    simp [finCoShiftFun, h0, hs]
  map_one' := by
    apply Subtype.ext; apply AddMonoidHom.ext; intro x
    change finCoShiftFun 1 x = x
    have h1 : finCoEndTailHom 1 = 1 := map_one _
    have hs : scaleIdHom 1 = 1 := AddMonoidHom.ext fun y => one_smul (ZMod 2) y
    simp [finCoShiftFun, h1, hs, end_one_apply]
  map_add' φ ψ := by
    apply Subtype.ext; apply AddMonoidHom.ext; intro x
    have ha : finCoEndTailHom (φ + ψ) = finCoEndTailHom φ + finCoEndTailHom ψ := map_add _ _ _
    have hsc : scaleIdHom (finCoEndTailHom φ + finCoEndTailHom ψ) =
        scaleIdHom (finCoEndTailHom φ) + scaleIdHom (finCoEndTailHom ψ) :=
      AddMonoidHom.ext fun y => add_smul _ _ y
    change finCoShiftFun (φ + ψ) x = finCoShiftFun φ x + finCoShiftFun ψ x
    simp only [finCoShiftFun, ha, hsc, Subring.coe_add, end_add_apply, end_mul_apply,
      end_sub_apply, map_add, map_sub]
    abel
  map_mul' φ ψ := by
    apply Subtype.ext; apply AddMonoidHom.ext; intro x
    have hm : finCoEndTailHom (φ * ψ) = finCoEndTailHom φ * finCoEndTailHom ψ := map_mul _ _ _
    have hsc : ∀ y : ℕ →₀ ZMod 2, scaleIdHom (finCoEndTailHom φ * finCoEndTailHom ψ) y =
        scaleIdHom (finCoEndTailHom φ) (scaleIdHom (finCoEndTailHom ψ) y) := fun y =>
      mul_smul _ _ y
    change finCoShiftFun (φ * ψ) x = finCoShiftFun φ (finCoShiftFun ψ x)
    rw [finCoShiftFun, end_add_apply, end_mul_apply, end_mul_apply, end_sub_apply, hm, hsc, hsc,
      Subring.coe_mul, end_mul_apply]
    conv_rhs =>
      rw [finCoShiftFun, end_add_apply, end_mul_apply, end_mul_apply, end_sub_apply,
        natShiftLeft_finCoShiftFun]
      lhs; arg 2
      rw [finCoShiftFun, end_add_apply, end_mul_apply, end_mul_apply, end_sub_apply]
    rw [map_add, ← scaleIdHom_comm (finCoEndTailHom φ) natShiftRight, add_assoc,
      ← map_add natShiftRight]
    congr 1; congr 1
    rw [map_sub]
    abel

private lemma shiftRight_comp_finCoEnd (φ : finCoEndSubring) (x : ℕ →₀ ZMod 2) :
    natShiftRight (φ.1 x) = (finCoShiftRingHom φ).1 (natShiftRight x) := by
  change natShiftRight (φ.1 x) = finCoShiftFun φ (natShiftRight x)
  rw [finCoShiftFun, end_add_apply, end_mul_apply, end_mul_apply,
    natShiftLeft_natShiftRight, end_sub_apply, map_sub, scaleIdHom_comm]
  abel

@[ext]
private structure InfShiftModule where
  val : ℕ →₀ ZMod 2

private noncomputable instance : Add InfShiftModule := ⟨fun x y => ⟨natShiftRight (x.val + y.val)⟩⟩
private noncomputable instance : Zero InfShiftModule := ⟨⟨0⟩⟩
private noncomputable instance : Neg InfShiftModule := ⟨fun x => ⟨-x.val⟩⟩

private noncomputable instance : AddHomGroup InfShiftModule where
  twist x := ⟨natShiftRight x.val⟩
  add_hom_assoc a b c := InfShiftModule.ext (by
    change natShiftRight (natShiftRight a.val + natShiftRight (b.val + c.val)) =
      natShiftRight (natShiftRight (a.val + b.val) + natShiftRight c.val)
    simp [map_add, add_assoc])
  map_add a b := InfShiftModule.ext (by
    change natShiftRight (natShiftRight (a.val + b.val)) =
      natShiftRight (natShiftRight a.val + natShiftRight b.val)
    simp [map_add])
  add_zero a := InfShiftModule.ext (by change natShiftRight (a.val + 0) = natShiftRight a.val; simp)
  zero_add a := InfShiftModule.ext (by change natShiftRight (0 + a.val) = natShiftRight a.val; simp)
  map_zero := InfShiftModule.ext (by change natShiftRight 0 = 0; simp)
  add_neg_rev a b := InfShiftModule.ext (by
    change -natShiftRight (a.val + b.val) = natShiftRight (-b.val + -a.val)
    simp [neg_add_rev])
  exists_neg_index a := ⟨0,
    InfShiftModule.ext (by change natShiftRight (a.val + -a.val) = 0; simp),
    InfShiftModule.ext (by change natShiftRight (-a.val + a.val) = 0; simp)⟩

private noncomputable instance : IsAddCommHomGroup InfShiftModule where
  add_comm a b := InfShiftModule.ext (by
    change natShiftRight (a.val + b.val) = natShiftRight (b.val + a.val); rw [add_comm])

/-- Infinite counterexample to Theorem `\label{simple2}` (`main.tex:2829–2834`): a simple left
module over a unitary `α`-Hom-ring satisfying `-(0) = 0`, `a • 0 = 0`, `x + -y = 0 → x = y`,
and `β ≠ 0` (`ker β = ⊥`), yet `β` is not surjective (`¬ IsRegularAddHomGroup M`). -/
theorem simple2_infinite_shift_counterexample :
    ∃ (A : Type) (_ : UnitaryHomRingType1 A) (_ : IsAlphaHomRingType1 A)
        (M : Type) (_ : AddHomGroup M) (_ : IsAddCommHomGroup M) (_ : LeftHomModule A M),
      IsSimpleHomModule A M ∧ -(0 : M) = 0 ∧ (∀ a : A, a • (0 : M) = 0) ∧
        (∀ x y : M, x + -y = 0 → x = y) ∧ (∃ m : M, AddHomGroup.twist m ≠ 0) ∧
        ¬ Surjective (AddHomGroup.twist (G := M)) ∧ ¬ IsRegularAddHomGroup M := by
  let A := TwistHomRingType1 finCoShiftRingHom finCoShiftRingHom
  let _ : LeftHomModule A InfShiftModule :=
    { smul := fun a m => ⟨a.val.1 (natShiftRight m.val)⟩
      left_smul_add := fun a m₁ m₂ => by
        apply InfShiftModule.ext
        change (finCoShiftRingHom a.val).1 (natShiftRight (natShiftRight (m₁.val + m₂.val))) =
          natShiftRight (a.val.1 (natShiftRight m₁.val) + a.val.1 (natShiftRight m₂.val))
        rw [← shiftRight_comp_finCoEnd, map_add, map_add, map_add]
      add_smul_twist := fun a b m => by
        apply InfShiftModule.ext
        change (finCoShiftRingHom (a.val + b.val)).1 (natShiftRight (natShiftRight m.val)) =
          natShiftRight (a.val.1 (natShiftRight m.val) + b.val.1 (natShiftRight m.val))
        rw [← shiftRight_comp_finCoEnd, Subring.coe_add, end_add_apply]
      mul_smul_twist := fun a b m => by
        apply InfShiftModule.ext
        change (finCoShiftRingHom (a.val * b.val)).1 (natShiftRight (natShiftRight m.val)) =
          (finCoShiftRingHom a.val).1 (natShiftRight (b.val.1 (natShiftRight m.val)))
        rw [← shiftRight_comp_finCoEnd, ← shiftRight_comp_finCoEnd]
        rfl
      one_smul_hom := fun m => by apply InfShiftModule.ext; rfl }
  have hinj : Injective natShiftRight :=
    Finsupp.embDomain_injective ⟨Nat.succ, Nat.succ_injective⟩
  have hcancel : ∀ x y : InfShiftModule, x + -y = 0 → x = y := fun ⟨x⟩ ⟨y⟩ h => by
    apply InfShiftModule.ext
    have hx : natShiftRight (x + -y) = natShiftRight 0 :=
      (congrArg InfShiftModule.val h).trans (map_zero natShiftRight).symm
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hinj hx)
  have hS : IsSimpleHomModule A InfShiftModule := by
    refine ⟨⟨⟨0⟩, ⟨Finsupp.single 0 1⟩, fun h => ?_⟩, fun N => ?_⟩
    · have hv := congrArg (fun u : InfShiftModule => u.val 0) h
      simp at hv
    · by_cases htriv : ∀ x : InfShiftModule, x ∈ N → x = 0
      · left; apply Set.ext; intro x
        exact ⟨htriv x, fun hx => hx ▸ N.zero_mem⟩
      · push Not at htriv; obtain ⟨⟨y⟩, hyN, hy0⟩ := htriv; right
        have hyne : y ≠ 0 := fun h => hy0 (InfShiftModule.ext h)
        obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hyne
        have hyi₀ : y i₀ = 1 := by
          have hmem := Finsupp.mem_support_iff.mp hi₀
          have : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
          exact this (y i₀) hmem
        apply LeftHomSubmodule.ext; rintro ⟨z⟩; simp only [LeftHomSubmodule.mem_top, iff_true]
        let φFun : AddMonoid.End (ℕ →₀ ZMod 2) :=
          { toFun := fun u => (u (i₀ + 1)) • z
            map_zero' := by simp
            map_add' := fun u v => by simp [add_smul] }
        have hφ : φFun ∈ finCoEndSubring := by
          refine ⟨0, z.support.sup id + 1, fun u k hk => ?_⟩
          change (u (i₀ + 1)) * z k = 0 * u k
          have hkz : k ∉ z.support := fun hmem =>
            by have hle : k ≤ z.support.sup id := Finset.le_sup (f := id) hmem; omega
          rw [Finsupp.notMem_support_iff.mp hkz, mul_zero, zero_mul]
        let a : A := ⟨⟨φFun, hφ⟩⟩
        have hact : a • (⟨y⟩ : InfShiftModule) = ⟨z⟩ := by
          apply InfShiftModule.ext
          change (natShiftRight y) (Nat.succ i₀) • z = z
          have hsr : natShiftRight y (Nat.succ i₀) = y i₀ := by
            change Finsupp.embDomain ⟨Nat.succ, Nat.succ_injective⟩ y
              ((⟨Nat.succ, Nat.succ_injective⟩ : ℕ ↪ ℕ) i₀) = y i₀
            exact Finsupp.embDomain_apply_self _ y i₀
          rw [hsr, hyi₀, one_smul]
        rw [← hact]
        exact N.smul_mem a hyN
  have hnosurj : ¬ Surjective (AddHomGroup.twist (G := InfShiftModule)) := fun hsurj => by
    obtain ⟨⟨x⟩, hx⟩ := hsurj ⟨Finsupp.single 0 1⟩
    have hv := congrArg (fun u : InfShiftModule => u.val 0) hx
    have h0 : natShiftRight x 0 = 0 :=
      Finsupp.embDomain_of_notMem_range ⟨Nat.succ, Nat.succ_injective⟩ x 0 (by simp)
    change natShiftRight x 0 = Finsupp.single (0 : ℕ) (1 : ZMod 2) 0 at hv
    rw [h0, Finsupp.single_eq_same] at hv
    exact absurd hv (by decide)
  refine ⟨A, inferInstance, inferInstance, InfShiftModule, inferInstance, inferInstance,
    inferInstance, hS, by apply InfShiftModule.ext; change -(0 : ℕ →₀ ZMod 2) = 0; simp,
    fun ⟨φ⟩ => by apply InfShiftModule.ext; change φ.1 (natShiftRight 0) = 0; simp,
    hcancel, ?_, hnosurj, fun hreg => hnosurj hreg.bijective_twist.2⟩
  · refine ⟨⟨Finsupp.single 0 1⟩, fun h => ?_⟩
    have hv := congrArg (fun u : InfShiftModule => u.val 1) h
    have h1 : natShiftRight (Finsupp.single 0 1) 1 = 1 := by
      change Finsupp.embDomain ⟨Nat.succ, Nat.succ_injective⟩ (Finsupp.single 0 1)
        ((⟨Nat.succ, Nat.succ_injective⟩ : ℕ ↪ ℕ) 0) = 1
      rw [Finsupp.embDomain_apply_self, Finsupp.single_eq_same]
    change natShiftRight (Finsupp.single 0 1) 1 = 0 at hv
    rw [h1] at hv
    exact absurd hv (by decide)

private lemma twist_injective_of_simple {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    (hS : IsSimpleHomModule A M) (hneg : -(0 : M) = 0)
    (hsmul : ∀ a : A, HomRingType1.mulTwist a • (0 : M) = 0)
    (hcancel : ∀ x y : M, x + -y = 0 → x = y)
    (hnt : ∃ m : M, AddHomGroup.twist m ≠ 0) :
    Injective (AddHomGroup.twist (G := M)) := by
  let K := kerTwistSubmoduleOfZeroClosed A M hneg hsmul
  have hne : K ≠ ⊤ := fun htop => by
    obtain ⟨m, hm⟩ := hnt
    have hmK : m ∈ K := by rw [htop]; trivial
    exact hm ((mem_kerTwistSubmoduleOfZeroClosed hneg hsmul).mp hmK)
  have hbot : (K : Set M) = {(0 : M)} := (hS.2 K).resolve_right hne
  have hker0 : ∀ m : M, AddHomGroup.twist m = 0 → m = 0 := fun m hm => by
    have hmK : m ∈ (K : Set M) := hm
    rwa [hbot, Set.mem_singleton_iff] at hmK
  have hiter0 : ∀ n : ℕ, ∀ m : M, AddHomGroup.twist^[n] m = 0 → m = 0 := fun n => by
    induction n with
    | zero => exact fun _ hm => hm
    | succ n ih =>
        intro m hm
        rw [Function.iterate_succ_apply'] at hm
        exact ih _ (hker0 _ hm)
  intro x y hxy
  apply hcancel x y
  apply hker0
  rw [AddHomGroup.map_add_twist, AddHomGroup.twist_neg_of_neg_zero hneg, hxy,
    ← AddHomGroup.twist_neg_of_neg_zero hneg, ← AddHomGroup.map_add_twist]
  have hneg_y := AddHomGroup.twist_negIndex_add_neg y
  rw [hiter0 (AddHomGroup.negIndex y) (y + -y) hneg_y, AddHomGroup.map_zero_twist]

/-- Sharp repair 1 for Theorem `\label{simple2}` (`main.tex:2829–2834`): over a unitary regular
`α`-Hom-ring `A`, every zero-closed cancellative simple left `A`-Hom-module with nonzero twist
map `β` is regular (no finiteness assumption needed). -/
theorem isRegular_of_isSimple_of_regularRing {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    (hS : IsSimpleHomModule A M) (hneg : -(0 : M) = 0) (hsmul : ∀ a : A, a • (0 : M) = 0)
    (hcancel : ∀ x y : M, x + -y = 0 → x = y) (hnt : ∃ m : M, AddHomGroup.twist m ≠ 0) :
    IsRegularAddHomGroup M := by
  have hinj : Injective (AddHomGroup.twist (G := M)) :=
    twist_injective_of_simple hS hneg (fun _ => hsmul _) hcancel hnt
  let R : LeftHomSubmodule A M :=
    { carrier := Set.range (AddHomGroup.twist (G := M))
      zero_mem' := ⟨0, AddHomGroup.map_zero_twist⟩
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, AddHomGroup.map_add_twist x y⟩
      neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, AddHomGroup.twist_neg_of_neg_zero hneg x⟩
      smul_mem' := fun a => by
        rintro _ ⟨x, rfl⟩
        let a₀ := (AddHomGroup.twistEquiv A).symm a
        refine ⟨a₀ • x, ?_⟩
        rw [LeftHomModule.twist_smul, AddHomGroup.twist_twistEquiv_symm] }
  have hRne : (R : Set M) ≠ {(0 : M)} := fun hbot => by
    obtain ⟨m, hm⟩ := hnt
    have hmem : AddHomGroup.twist m ∈ (R : Set M) := ⟨m, rfl⟩
    rw [hbot, Set.mem_singleton_iff] at hmem
    exact hm hmem
  have hRtop : R = ⊤ := (hS.2 R).resolve_left hRne
  refine ⟨⟨hinj, fun y => ?_⟩⟩
  have hy : y ∈ R := by rw [hRtop]; trivial
  exact hy

/-- Sharp repair 2 for Theorem `\label{simple2}`: finite zero-closed cancellative simple left
Hom-modules with nonzero `β` are regular even over non-regular unitary Hom-rings. -/
theorem isRegular_of_isSimple_of_zeroClosed_finite {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M] [Finite M]
    (hS : IsSimpleHomModule A M) (hneg : -(0 : M) = 0) (hsmul : ∀ a : A, a • (0 : M) = 0)
    (hcancel : ∀ x y : M, x + -y = 0 → x = y) (hnt : ∃ m : M, AddHomGroup.twist m ≠ 0) :
    IsRegularAddHomGroup M :=
  let hinj := twist_injective_of_simple hS hneg (fun _ => hsmul _) hcancel hnt
  ⟨⟨hinj, Finite.surjective_of_injective hinj⟩⟩

/-- Sharp repair 3 for Theorem `\label{simple2}`: surjective-twist zero-closed cancellative
simple left Hom-modules with nonzero `β` are regular. -/
theorem isRegular_of_isSimple_of_surjective {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    (hS : IsSimpleHomModule A M) (hneg : -(0 : M) = 0) (hsmul : ∀ a : A, a • (0 : M) = 0)
    (hcancel : ∀ x y : M, x + -y = 0 → x = y) (hnt : ∃ m : M, AddHomGroup.twist m ≠ 0)
    (hsurj : Surjective (AddHomGroup.twist (G := M))) :
    IsRegularAddHomGroup M :=
  ⟨⟨twist_injective_of_simple hS hneg (fun _ => hsmul _) hcancel hnt, hsurj⟩⟩

/-- Sharp repair 4 for Theorem `\label{simple2}`: for `twistHomModule α β hβ`, simplicity and
`β ≠ 0` automatically imply regularity (both `ker β` and `range β` are submodules). -/
theorem twistHomModule_isRegular_of_isSimple {R : Type u} {M₀ : Type v}
    [Ring R] [AddCommGroup M₀] [Module R M₀] (α : R →+* R) (β : M₀ →+ M₀)
    [hβ : Fact (∀ (a : R) (m : M₀), β (a • m) = α a • β m)]
    (hS : IsSimpleHomModule (TwistHomRingType1 α α) (AddTwistHomGroup β)) (hne : β ≠ 0) :
    IsRegularAddHomGroup (AddTwistHomGroup β) := by
  have hnt : ∃ m : AddTwistHomGroup β, AddHomGroup.twist m ≠ 0 := by
    have h0 : ∃ x : M₀, β x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (DFunLike.ext β 0 hall)
    obtain ⟨x, hx⟩ := h0
    exact ⟨⟨x⟩, fun h => hx (congrArg AddTwistHomGroup.val h)⟩
  have hker : Injective β := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    let K : LeftHomSubmodule (TwistHomRingType1 α α) (AddTwistHomGroup β) :=
      kerTwistSubmoduleOfZeroClosed (TwistHomRingType1 α α) (AddTwistHomGroup β)
        (by ext; simp) fun _ => by ext; simp
    have hKne : K ≠ ⊤ := fun htop => by
      obtain ⟨m, hm⟩ := hnt
      have hmK : m ∈ K := by rw [htop]; trivial
      exact hm ((mem_kerTwistSubmoduleOfZeroClosed _ _).mp hmK)
    have hKbot := (hS.2 K).resolve_right hKne
    intro x hx
    have hxK : (⟨x⟩ : AddTwistHomGroup β) ∈ (K : Set (AddTwistHomGroup β)) := by
      change (⟨β x⟩ : AddTwistHomGroup β) = ⟨0⟩
      ext; exact hx
    rw [hKbot, Set.mem_singleton_iff] at hxK
    exact congrArg AddTwistHomGroup.val hxK
  have hsurj : Surjective β := by
    let Rsub : LeftHomSubmodule (TwistHomRingType1 α α) (AddTwistHomGroup β) :=
      { carrier := {m : AddTwistHomGroup β | m.val ∈ Set.range β}
        zero_mem' := ⟨0, map_zero β⟩
        add_mem' := by
          rintro _ _ ⟨x, hx⟩ ⟨y, hy⟩
          exact ⟨β (x + y), by change β (β (x + y)) = β (_ + _); rw [← hx, ← hy, map_add]⟩
        neg_mem' := by
          rintro _ ⟨x, hx⟩
          exact ⟨-x, by change β (-x) = -_; rw [map_neg, hx]⟩
        smul_mem' := fun a ⟨y⟩ _ => ⟨a.val • y, rfl⟩ }
    have hRne : (Rsub : Set (AddTwistHomGroup β)) ≠ {(0 : AddTwistHomGroup β)} := fun hbot => by
      obtain ⟨m, hm⟩ := hnt
      have hmem : AddHomGroup.twist m ∈ (Rsub : Set (AddTwistHomGroup β)) := ⟨m.val, rfl⟩
      rw [hbot, Set.mem_singleton_iff] at hmem
      exact hm hmem
    have hRtop : Rsub = ⊤ := (hS.2 Rsub).resolve_left hRne
    intro y
    have hy : (⟨y⟩ : AddTwistHomGroup β) ∈ Rsub := by rw [hRtop]; trivial
    exact hy
  exact AddTwistHomGroup.isRegular_iff.mpr ⟨hker, hsurj⟩

end SimpleImpliesRegular

/-! ### Proposition L2835: Simple Compatible Module Induces Simple Twisted Hom-Module -/

section SimpleFromCompat

/-- Left `A`-Hom-module structure on `AddTwistHomGroup β` induced by a `CompatRingType1 A`-module
`M₀` and an endomorphism `β : M₀ →+ M₀` satisfying `\label{cstr2}` (`main.tex:2835–2840`). -/
@[instance_reducible, expose]
noncomputable def compatTwistLeftHomModule {A : Type u} {M₀ : Type v}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A]
    [AddCommGroup M₀] [Module (CompatRingType1 A) M₀] (β : M₀ →+ M₀)
    (hβ : ∀ (a : CompatRingType1 A) (m : M₀),
      β (a • m) = CompatRingType1.alphaRingEquiv A a • β m) :
    LeftHomModule A (AddTwistHomGroup β) where
  smul a m := ⟨β ((⟨a⟩ : CompatRingType1 A) • m.val)⟩
  left_smul_add a m₁ m₂ := by
    ext
    change β ((⟨AddHomGroup.twist a⟩ : CompatRingType1 A) • β (m₁.val + m₂.val)) =
      β (β ((⟨a⟩ : CompatRingType1 A) • m₁.val) + β ((⟨a⟩ : CompatRingType1 A) • m₂.val))
    have h1 : (⟨AddHomGroup.twist a⟩ : CompatRingType1 A) =
        CompatRingType1.alphaRingEquiv A ⟨a⟩ := rfl
    rw [h1, ← hβ ⟨a⟩ (m₁.val + m₂.val), smul_add, map_add]
  add_smul_twist a b m := by
    ext
    change β ((⟨a + b⟩ : CompatRingType1 A) • β m.val) =
      β (β ((⟨a⟩ : CompatRingType1 A) • m.val) + β ((⟨b⟩ : CompatRingType1 A) • m.val))
    have h1 : (⟨a + b⟩ : CompatRingType1 A) =
        CompatRingType1.alphaRingEquiv A ((⟨a⟩ : CompatRingType1 A) + ⟨b⟩) := by
      apply CompatRingType1.ext
      rw [CompatRingType1.val_alphaRingEquiv, CompatRingType1.val_add_def,
        AddHomGroup.twist_twistEquiv_symm]
    rw [h1, ← hβ ((⟨a⟩ : CompatRingType1 A) + ⟨b⟩) m.val, add_smul, map_add]
  mul_smul_twist a b m := by
    ext
    change β ((⟨a * b⟩ : CompatRingType1 A) • β m.val) =
      β ((⟨AddHomGroup.twist a⟩ : CompatRingType1 A) • β ((⟨b⟩ : CompatRingType1 A) • m.val))
    have h1 : (⟨a * b⟩ : CompatRingType1 A) =
        CompatRingType1.alphaRingEquiv A ((⟨a⟩ : CompatRingType1 A) * ⟨b⟩) := by
      apply CompatRingType1.ext
      rw [CompatRingType1.val_alphaRingEquiv, ← HomRingType1.mulTwist_eq_twist_apply,
        CompatRingType1.val_mul_def, HomRingType1.mulTwist_mulTwistEquiv_symm]
    have h2 : (⟨AddHomGroup.twist a⟩ : CompatRingType1 A) =
        CompatRingType1.alphaRingEquiv A ⟨a⟩ := rfl
    rw [h1, h2, ← hβ ((⟨a⟩ : CompatRingType1 A) * ⟨b⟩) m.val,
      ← hβ ⟨a⟩ ((⟨b⟩ : CompatRingType1 A) • m.val), mul_smul]
  one_smul_hom m := by
    ext
    change β ((1 : CompatRingType1 A) • m.val) = β m.val
    rw [one_smul]

/-- Proposition L2835 (`main.tex:2835–2840`): if `M₀` is a simple `CompatRingType1 A`-module and
`β : M₀ ≃+ M₀` satisfies `\label{cstr2}`, then `AddTwistHomGroup β.toAddMonoidHom` is a simple
left `A`-Hom-module. -/
theorem isSimpleHomModule_addTwistHomGroup_of_isSimpleModule {A : Type u} {M₀ : Type v}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A]
    [AddCommGroup M₀] [Module (CompatRingType1 A) M₀] [hM₀ : IsSimpleModule (CompatRingType1 A) M₀]
    (β : M₀ ≃+ M₀)
    (hβ : ∀ (a : CompatRingType1 A) (m : M₀),
      β (a • m) = CompatRingType1.alphaRingEquiv A a • β m) :
    @IsSimpleHomModule A (AddTwistHomGroup β.toAddMonoidHom) _ _ _
      (compatTwistLeftHomModule β.toAddMonoidHom hβ) := by
  let _ : LeftHomModule A (AddTwistHomGroup β.toAddMonoidHom) :=
    compatTwistLeftHomModule β.toAddMonoidHom hβ
  have : Nontrivial M₀ := hM₀.nontrivial
  refine ⟨?_, fun N => ?_⟩
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne M₀
    exact ⟨⟨⟨x⟩, ⟨y⟩, fun h => hxy (congrArg AddTwistHomGroup.val h)⟩⟩
  · by_cases htriv : ∀ m : AddTwistHomGroup β.toAddMonoidHom, m ∈ N → m = 0
    · left; ext m
      exact ⟨htriv m, fun hm => hm ▸ N.zero_mem⟩
    · push Not at htriv; obtain ⟨⟨x⟩, hxN, hx0⟩ := htriv; right
      have hxne : x ≠ 0 := fun h => hx0 (by ext; exact h)
      have hbx : β x ≠ 0 := fun h => hxne (β.injective (h.trans (map_zero β).symm))
      have hspan : Submodule.span (CompatRingType1 A) {β x} = ⊤ :=
        hM₀.span_singleton_eq_top (CompatRingType1 A) hbx
      ext ⟨m⟩; simp only [LeftHomSubmodule.mem_top, iff_true]
      have hm : m ∈ Submodule.span (CompatRingType1 A) {β x} := by rw [hspan]; trivial
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hm
      let a := ((CompatRingType1.alphaRingEquiv A).symm r).val
      have ha : (⟨a⟩ : CompatRingType1 A) = (CompatRingType1.alphaRingEquiv A).symm r := rfl
      have hact : a • (⟨x⟩ : AddTwistHomGroup β.toAddMonoidHom) = ⟨m⟩ := by
        ext
        change β ((⟨a⟩ : CompatRingType1 A) • x) = m
        rw [ha, hβ, (CompatRingType1.alphaRingEquiv A).apply_symm_apply, hr]
      rw [← hact]
      exact N.smul_mem a hxN

/-- Corollary: a regular left `A`-Hom-module whose compatible module is simple is itself simple. -/
theorem isSimpleHomModule_of_isSimpleModule_compat {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    (hS : IsSimpleModule (CompatRingType1 A) (RegularCompatAddGroup M)) :
    IsSimpleHomModule A M := by
  let β := RegularCompatAddGroup.twistAddEquiv M
  let _ : LeftHomModule A (AddTwistHomGroup β.toAddMonoidHom) :=
    compatTwistLeftHomModule β.toAddMonoidHom compat_twist_smul
  have : IsRegularAddHomGroup (AddTwistHomGroup β.toAddMonoidHom) :=
    AddTwistHomGroup.isRegular_iff.mpr β.bijective
  let e : M ≃ₗₕ[A] AddTwistHomGroup β.toAddMonoidHom :=
    { toAddHomGroupEquiv := RegularCompatAddGroup.toAddTwistHomGroupEquiv
      map_smul' := fun a m => by
        ext
        change a • m = (β ((⟨a⟩ : CompatRingType1 A) • (⟨m⟩ : RegularCompatAddGroup M))).val
        exact CompatRingType1.hom_smul_eq ⟨a⟩ ⟨m⟩ }
  exact e.isSimpleHomModule_iff.mpr
    (isSimpleHomModule_addTwistHomGroup_of_isSimpleModule β compat_twist_smul)

end SimpleFromCompat

end Papers.arxiv_2101_03333

end
