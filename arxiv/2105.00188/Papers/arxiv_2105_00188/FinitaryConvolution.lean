module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00188.Carriers
public import Papers.arxiv_2105_00188.LRMultisemigroup
public import Papers.arxiv_2105_00188.ModalQuantale
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sigma

/-!
# Finitary Semiring, Modal Semiring, and Boolean Modal Semiring Convolutions

This module formalizes finitary semiring and modal-semiring convolution constructions and
quantale-to-semiring wrappers of Uli Fahrenberg, Christian Johnsen, Georg Struth, and
Krzysztof Ziemiański, *$\ell r$-Multisemigroups and Modal Convolution Algebras*
(`arXiv:2105.00188v1`).

## Main declarations

- `Papers.arxiv_2105_00188.BooleanModalSemiring`, `SupSemiring`,
  `SupSemiring.instModalSemiring`, `SupSemiring.instBooleanModalSemiring`: Boolean modal
  semirings and the canonical `+ := ⊔` semiring wrapper on a quantale.
- `Papers.arxiv_2105_00188.FinConv.instBooleanAlgebra`, `FinConv.semiringOfPartial`,
  `FinConv.idemSemiring`, `FinConv.modalSemiring`, `FinConv.booleanModalSemiring`: pointwise
  Boolean algebra, finitary semiring, idempotent semiring, modal semiring, and Boolean modal
  semiring convolutions on `FinConv X S`.

## Source correspondence

- `chantale.tex` (`arXiv:2105.00188v1`):
  - Section 7 (`\label{S:conv-alg}`, lines 1814–1860).
  - Section 11 (Boolean modal semiring convolution remark, lines 2807–2816).

## Formalization Notes

- `\label{P:interchange-semiring-correspondence}` (lines 1823–1826): associativity of finitary
  semiring convolution requires either partiality `IsPartialOp X` (`FinConv.semiringOfPartial`) or
  additive idempotence `[IdemSemiring S]` (`FinConv.idemSemiring`); see `README.md` and
  `Errata.lean` (`fin3_finMul_not_assoc`).
- `\label{P:interchange-modal-semiring-correspondence}` (lines 1849–1853): finitary lifted `Dom` and
  `Cod` require finite $\ell r$-fibres `HasFiniteLRFibres X` (`FinConv.modalSemiring`); see
  `README.md` and `Errata.lean` (`finConv_nat_finCofinSet_no_domainSemiring`).
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)

universe u v

/-! ### 1. Boolean Modal Semirings and `SupSemiring` Quantale Wrapper -/

/-- A Boolean modal semiring `(S, ⊔, ⊓, ᶜ, ⊥, ⊤, +, ·, 0, 1, dom, cod)`: a Boolean algebra and
modal semiring whose addition coincides with Boolean join (`a + b = a ⊔ b`, hence `0 = ⊥`). -/
class BooleanModalSemiring (S : Type u) extends BooleanAlgebra S, ModalSemiring S where
  /-- Semiring addition coincides with Boolean join `⊔`. -/
  add_eq_sup : ∀ a b : S, a + b = a ⊔ b

namespace BooleanModalSemiring

variable {S : Type u} [BooleanModalSemiring S]

/-- In a Boolean modal semiring, additive zero `0` coincides with `⊥`. -/
@[simp]
theorem zero_eq_bot : (0 : S) = ⊥ := by
  calc
    (0 : S) = (0 : S) ⊔ ⊥ := (sup_bot_eq (0 : S)).symm
    _ = (0 : S) + ⊥ := (add_eq_sup (0 : S) (⊥ : S)).symm
    _ = ⊥ := zero_add (⊥ : S)

/-- Left distributivity of multiplication over Boolean join `⊔`. -/
theorem mul_sup_distrib (a b c : S) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [← add_eq_sup b c, mul_add, add_eq_sup (a * b) (a * c)]

/-- Right distributivity of multiplication over Boolean join `⊔`. -/
theorem sup_mul_distrib (a b c : S) : (a ⊔ b) * c = a * c ⊔ b * c := by
  rw [← add_eq_sup a b, add_mul, add_eq_sup (a * c) (b * c)]

/-- Right annihilation of `⊥` in a Boolean modal semiring. -/
@[simp]
theorem mul_bot (a : S) : a * (⊥ : S) = ⊥ := by
  rw [← zero_eq_bot, mul_zero]

/-- Left annihilation of `⊥` in a Boolean modal semiring. -/
@[simp]
theorem bot_mul (a : S) : (⊥ : S) * a = ⊥ := by
  rw [← zero_eq_bot, zero_mul]

end BooleanModalSemiring

/-- Wrapper equipping any quantale or modal quantale `Q` with its finitary idempotent semiring
addition `+ := ⊔` and zero `0 := ⊥`. -/
@[ext]
structure SupSemiring (Q : Type u) where
  /-- Wrap `a : Q` as an element of `SupSemiring Q`. -/
  ofQuantale ::
  /-- Underlying quantale element `a : Q`. -/
  toQuantale : Q

namespace SupSemiring

variable {Q : Type u}

/-- Equivalence between `SupSemiring Q` and `Q`. -/
def equivQuantale : SupSemiring Q ≃ Q := ⟨toQuantale, ofQuantale, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Pointwise order on `SupSemiring Q`. -/
instance instLE [LE Q] : LE (SupSemiring Q) := ⟨fun a b ↦ a.toQuantale ≤ b.toQuantale⟩
/-- Pointwise strict order on `SupSemiring Q`. -/
instance instLT [LT Q] : LT (SupSemiring Q) := ⟨fun a b ↦ a.toQuantale < b.toQuantale⟩
/-- Pointwise top element on `SupSemiring Q`. -/
instance instTop [Top Q] : Top (SupSemiring Q) := ⟨⟨⊤⟩⟩
/-- Pointwise bottom element on `SupSemiring Q`. -/
instance instBot [Bot Q] : Bot (SupSemiring Q) := ⟨⟨⊥⟩⟩
/-- Pointwise binary join on `SupSemiring Q`. -/
instance instMax [Max Q] : Max (SupSemiring Q) := ⟨fun a b ↦ ⟨a.toQuantale ⊔ b.toQuantale⟩⟩
/-- Pointwise binary meet on `SupSemiring Q`. -/
instance instMin [Min Q] : Min (SupSemiring Q) := ⟨fun a b ↦ ⟨a.toQuantale ⊓ b.toQuantale⟩⟩
/-- Pointwise complement on `SupSemiring Q`. -/
instance instCompl [Compl Q] : Compl (SupSemiring Q) := ⟨fun a ↦ ⟨a.toQuantaleᶜ⟩⟩
/-- Pointwise relative complement on `SupSemiring Q`. -/
instance instSDiff [SDiff Q] : SDiff (SupSemiring Q) := ⟨fun a b ↦ ⟨a.toQuantale \ b.toQuantale⟩⟩
/-- Pointwise Heyting implication on `SupSemiring Q`. -/
instance instHImp [HImp Q] : HImp (SupSemiring Q) := ⟨fun a b ↦ ⟨a.toQuantale ⇨ b.toQuantale⟩⟩

/-- Boolean algebra structure on `SupSemiring Q` inherited from `Q`. -/
instance instBooleanAlgebra [BooleanAlgebra Q] : BooleanAlgebra (SupSemiring Q) :=
  Function.Injective.booleanAlgebra toQuantale (fun _ _ ↦ SupSemiring.ext) (fun {_ _} ↦ Iff.rfl)
    (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl rfl (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Modal semiring structure on `SupSemiring Q` induced by any `ModalQuantale Q`. -/
instance instModalSemiring [CompleteLattice Q] [ModalQuantale Q] :
    ModalSemiring (SupSemiring Q) where
  zero := ⟨⊥⟩
  one := ⟨1⟩
  add a b := ⟨a.toQuantale ⊔ b.toQuantale⟩
  mul a b := ⟨a.toQuantale * b.toQuantale⟩
  nsmul n a := if n = 0 then ⟨⊥⟩ else a
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    cases n with
    | zero => exact SupSemiring.ext (bot_sup_eq _).symm
    | succ k => exact SupSemiring.ext (sup_idem _).symm
  add_assoc a b c := SupSemiring.ext (sup_assoc _ _ _)
  zero_add a := SupSemiring.ext (bot_sup_eq _)
  add_zero a := SupSemiring.ext (sup_bot_eq _)
  add_comm a b := SupSemiring.ext (sup_comm _ _)
  mul_assoc a b c := SupSemiring.ext (mul_assoc _ _ _)
  one_mul a := SupSemiring.ext (one_mul _)
  mul_one a := SupSemiring.ext (mul_one _)
  zero_mul a := SupSemiring.ext (NonUnitalPrequantale.bot_mul _)
  mul_zero a := SupSemiring.ext (NonUnitalPrequantale.mul_bot _)
  left_distrib a b c := SupSemiring.ext (NonUnitalPrequantale.mul_sup_distrib _ _ _)
  right_distrib a b c := SupSemiring.ext (NonUnitalPrequantale.sup_mul_distrib _ _ _)
  dom a := ⟨ModalPrequantale.dom a.toQuantale⟩
  cod a := ⟨ModalPrequantale.cod a.toQuantale⟩
  add_dom_mul a := SupSemiring.ext (sup_eq_right.mpr (ModalPrequantale.le_dom_mul _))
  dom_mul_dom a b := SupSemiring.ext (ModalQuantale.dom_locality _ _)
  dom_add_one a := SupSemiring.ext (sup_eq_right.mpr (ModalPrequantale.dom_le_one _))
  dom_zero := SupSemiring.ext ModalPrequantale.dom_bot
  dom_add a b := SupSemiring.ext (ModalPrequantale.dom_sup _ _)
  add_mul_cod a := SupSemiring.ext (sup_eq_right.mpr (ModalPrequantale.le_mul_cod _))
  cod_cod_mul a b := SupSemiring.ext (ModalQuantale.cod_locality _ _)
  cod_add_one a := SupSemiring.ext (sup_eq_right.mpr (ModalPrequantale.cod_le_one _))
  cod_zero := SupSemiring.ext ModalPrequantale.cod_bot
  cod_add a b := SupSemiring.ext (ModalPrequantale.cod_sup _ _)
  dom_cod a := SupSemiring.ext (ModalPrequantale.dom_cod _)
  cod_dom a := SupSemiring.ext (ModalPrequantale.cod_dom _)

/-- Every Boolean modal quantale `Q` induces a `BooleanModalSemiring` on `SupSemiring Q`. -/
instance instBooleanModalSemiring [CompleteBooleanAlgebra Q] [ModalQuantale Q] :
    BooleanModalSemiring (SupSemiring Q) where
  add_eq_sup _ _ := rfl

end SupSemiring

/-! ### 2. Pointwise Order and Finitely Decomposable Convolutions on `FinConv X S` -/

namespace FinConv

section PointwiseOrder

variable {X : Type u} {S : Type v}

/-- Pointwise order on `FinConv X S`. -/
instance instLE [LE S] : LE (FinConv X S) := ⟨fun f g ↦ ∀ x, f x ≤ g x⟩
/-- Pointwise strict order on `FinConv X S`. -/
instance instLT [Preorder S] : LT (FinConv X S) :=
  ⟨fun f g ↦ (∀ x, f x ≤ g x) ∧ ¬∀ x, g x ≤ f x⟩
/-- Pointwise top element on `FinConv X S`. -/
instance instTop [Top S] : Top (FinConv X S) := ⟨ofFun fun _ ↦ ⊤⟩
/-- Pointwise bottom element on `FinConv X S`. -/
instance instBot [Bot S] : Bot (FinConv X S) := ⟨ofFun fun _ ↦ ⊥⟩
/-- Pointwise binary join on `FinConv X S`. -/
instance instMax [Max S] : Max (FinConv X S) := ⟨fun f g ↦ ofFun fun x ↦ f x ⊔ g x⟩
/-- Pointwise binary meet on `FinConv X S`. -/
instance instMin [Min S] : Min (FinConv X S) := ⟨fun f g ↦ ofFun fun x ↦ f x ⊓ g x⟩
/-- Pointwise Boolean complement on `FinConv X S`. -/
instance instCompl [Compl S] : Compl (FinConv X S) := ⟨fun f ↦ ofFun fun x ↦ (f x)ᶜ⟩
/-- Pointwise relative complement on `FinConv X S`. -/
instance instSDiff [SDiff S] : SDiff (FinConv X S) := ⟨fun f g ↦ ofFun fun x ↦ f x \ g x⟩
/-- Pointwise Heyting implication on `FinConv X S`. -/
instance instHImp [HImp S] : HImp (FinConv X S) := ⟨fun f g ↦ ofFun fun x ↦ f x ⇨ g x⟩

@[simp] lemma le_iff [LE S] {f g : FinConv X S} : f ≤ g ↔ ∀ x, f x ≤ g x := by rfl
@[simp] lemma top_apply [Top S] (x : X) : (⊤ : FinConv X S) x = ⊤ := by rfl
@[simp] lemma bot_apply [Bot S] (x : X) : (⊥ : FinConv X S) x = ⊥ := by rfl
@[simp] lemma sup_apply [Max S] (f g : FinConv X S) (x : X) : (f ⊔ g) x = f x ⊔ g x := by rfl
@[simp] lemma inf_apply [Min S] (f g : FinConv X S) (x : X) : (f ⊓ g) x = f x ⊓ g x := by rfl
@[simp] lemma compl_apply [Compl S] (f : FinConv X S) (x : X) : fᶜ x = (f x)ᶜ := by rfl

/-- Pointwise join-semilattice structure on `FinConv X S`. -/
instance instSemilatticeSup [SemilatticeSup S] : SemilatticeSup (FinConv X S) :=
  Function.Injective.semilatticeSup toFun (fun _ _ ↦ FinConv.ext) (fun {_ _} ↦ Iff.rfl)
    (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl)

/-- Pointwise `OrderBot` structure on `FinConv X S`. -/
instance instOrderBot [LE S] [OrderBot S] : OrderBot (FinConv X S) where
  bot_le _ _ := bot_le

/-- Pointwise Boolean algebra structure on `FinConv X S`. -/
instance instBooleanAlgebra [BooleanAlgebra S] : BooleanAlgebra (FinConv X S) :=
  Function.Injective.booleanAlgebra toFun (fun _ _ ↦ FinConv.ext) (fun {_ _} ↦ Iff.rfl)
    (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl rfl (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end PointwiseOrder

section SemiringConvolutions

variable {X : Type u} {S : Type v}

private lemma finMul_one_left [LRMultimagma X] [Semiring S] (hfd : IsFinitelyDecomposable X)
    (f : FinConv X S) : finMul hfd finOne f = f := by
  ext x
  rw [finMul_apply]
  have hmem : (leftMap x, x) ∈ decompFinset hfd x := by
    rw [mem_decompFinset_iff, LRMultimagma.leftMap_mcomp_self]; rfl
  rw [Finset.sum_eq_single (leftMap x, x)]
  · have hlx : leftMap x ∈ leftUnits X := mem_leftUnits_iff.mpr (leftMap_idem x)
    simp [hlx]
  · intro p hp hne
    have hnot : p.1 ∉ leftUnits X := fun hp1 ↦ by
      rcases (mem_mcomp_of_mem_leftUnits hp1).mp (mem_decompFinset_iff.mp hp) with ⟨h1, h2⟩
      exact hne (Prod.ext (h1.trans (congrArg leftMap h2.symm)) h2.symm)
    simp [hnot]
  · exact absurd hmem

private lemma finMul_one_right [LRMultimagma X] [Semiring S] (hfd : IsFinitelyDecomposable X)
    (f : FinConv X S) : finMul hfd f finOne = f := by
  ext x; rw [finMul_apply]
  have hmem : (x, rightMap x) ∈ decompFinset hfd x := by
    rw [mem_decompFinset_iff, LRMultimagma.self_mcomp_rightMap]; rfl
  rw [Finset.sum_eq_single (x, rightMap x)]
  · have hrx : rightMap x ∈ leftUnits X := by
      rw [leftUnits_eq_rightUnits]
      exact mem_rightUnits_iff.mpr (rightMap_idem x)
    simp [hrx]
  · intro p hp hne
    have hnot : p.2 ∉ leftUnits X := fun hp2 ↦ by
      have hp2r : p.2 ∈ rightUnits X := leftUnits_eq_rightUnits (X := X) ▸ hp2
      rcases (mem_mcomp_of_mem_rightUnits hp2r).mp (mem_decompFinset_iff.mp hp) with ⟨h1, h2⟩
      exact hne (Prod.ext h2.symm (h1.trans (congrArg rightMap h2.symm)))
    simp [hnot]
  · exact absurd hmem

private lemma idem_sum_le {ι : Type*} [IdemSemiring S] (s : Finset ι) (t : ι → S) (c : S)
    (h : ∀ i ∈ s, t i ≤ c) : (∑ i ∈ s, t i) ≤ c := by
  classical
  revert h
  exact Finset.induction_on s (fun _ ↦ by simp [zero_le]) fun a s' ha ih hs ↦ by
    rw [Finset.sum_insert ha]
    exact add_le (hs a (Finset.mem_insert_self a s'))
      (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))

private lemma idem_le_sum {ι : Type*} [IdemSemiring S] {s : Finset ι} {i : ι} (hi : i ∈ s)
    (t : ι → S) : t i ≤ ∑ j ∈ s, t j := Finset.single_le_sum (fun _ _ ↦ zero_le) hi

@[instance_reducible]
private noncomputable def mkSemiring [LRMultimagma X] [Semiring S] (hfd : IsFinitelyDecomposable X)
    (hassoc : ∀ f g h : FinConv X S,
      finMul hfd (finMul hfd f g) h = finMul hfd f (finMul hfd g h)) :
    Semiring (FinConv X S) where
  __ := (inferInstance : AddCommMonoid (FinConv X S))
  mul := finMul hfd
  one := finOne
  mul_assoc := hassoc
  one_mul := finMul_one_left hfd
  mul_one := finMul_one_right hfd
  zero_mul f := by ext x; change finMul hfd 0 f x = (0 : FinConv X S) x; simp
  mul_zero f := by ext x; change finMul hfd f 0 x = (0 : FinConv X S) x; simp
  left_distrib f g h := by
    ext x; change finMul hfd f (g + h) x = finMul hfd f g x + finMul hfd f h x
    simp [mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    ext x; change finMul hfd (f + g) h x = finMul hfd f h x + finMul hfd g h x
    simp [add_mul, Finset.sum_add_distrib]

/-- Finitary semiring convolution over a finitely decomposable partial $\ell r$-multisemigroup `X`
and an arbitrary semiring `S`. -/
@[instance_reducible]
noncomputable def semiringOfPartial [LRMultisemigroup X] (hfd : IsFinitelyDecomposable X)
    (hpart : IsPartialOp X) [Semiring S] : Semiring (FinConv X S) :=
  mkSemiring hfd fun f g h ↦ by
    ext x
    simp only [finMul_apply, Finset.sum_mul, Finset.mul_sum]
    have hLsum :
        (∑ uz ∈ decompFinset hfd x, ∑ ab ∈ decompFinset hfd uz.1, f ab.1 * g ab.2 * h uz.2) =
          ∑ p ∈ (decompFinset hfd x).sigma (fun uz ↦ decompFinset hfd uz.1),
            f p.2.1 * g p.2.2 * h p.1.2 :=
      Finset.sum_sigma' (decompFinset hfd x) (fun uz ↦ decompFinset hfd uz.1)
        (fun uz ab ↦ f ab.1 * g ab.2 * h uz.2)
    have hRsum :
        (∑ av ∈ decompFinset hfd x, ∑ bz ∈ decompFinset hfd av.2, f av.1 * (g bz.1 * h bz.2)) =
          ∑ q ∈ (decompFinset hfd x).sigma (fun av ↦ decompFinset hfd av.2),
            f q.1.1 * (g q.2.1 * h q.2.2) :=
      Finset.sum_sigma' (decompFinset hfd x) (fun av ↦ decompFinset hfd av.2)
        (fun av bz ↦ f av.1 * (g bz.1 * h bz.2))
    rw [hLsum, hRsum]
    have hassocR : ∀ p ∈ (decompFinset hfd x).sigma (fun uz ↦ decompFinset hfd uz.1),
        ∃ v ∈ mcomp p.2.2 p.1.2, x ∈ mcomp p.2.1 v := fun p hp ↦ by
      rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
      have hm : x ∈ Hyperop.hopRight mcomp (mcomp p.2.1 p.2.2) p.1.2 :=
        Hyperop.mem_hopRight_iff.mpr ⟨p.1.1, mem_decompFinset_iff.mp hp2,
          mem_decompFinset_iff.mp hp1⟩
      rwa [Multisemigroup.mcomp_assoc p.2.1 p.2.2 p.1.2, Hyperop.mem_hopLeft_iff] at hm
    have hassocL : ∀ q ∈ (decompFinset hfd x).sigma (fun av ↦ decompFinset hfd av.2),
        ∃ u ∈ mcomp q.1.1 q.2.1, x ∈ mcomp u q.2.2 := fun q hq ↦ by
      rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
      have hm : x ∈ Hyperop.hopLeft mcomp q.1.1 (mcomp q.2.1 q.2.2) :=
        Hyperop.mem_hopLeft_iff.mpr ⟨q.1.2, mem_decompFinset_iff.mp hq2,
          mem_decompFinset_iff.mp hq1⟩
      rwa [← Multisemigroup.mcomp_assoc q.1.1 q.2.1 q.2.2, Hyperop.mem_hopRight_iff] at hm
    have hLmem : ∀ q hq, (hassocL q hq).choose ∈ mcomp q.1.1 q.2.1 :=
      fun q hq ↦ (hassocL q hq).choose_spec.1
    have hRmem : ∀ p hp, (hassocR p hp).choose ∈ mcomp p.2.2 p.1.2 :=
      fun p hp ↦ (hassocR p hp).choose_spec.1
    refine Finset.sum_bij'
      (fun p hp ↦ ⟨(p.2.1, (hassocR p hp).choose), (p.2.2, p.1.2)⟩)
      (fun q hq ↦ ⟨((hassocL q hq).choose, q.2.2), (q.1.1, q.2.1)⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases (hassocR p hp).choose_spec with ⟨hvb, hxv⟩
      exact Finset.mem_sigma.mpr ⟨mem_decompFinset_iff.mpr hxv, mem_decompFinset_iff.mpr hvb⟩
    · intro q hq
      rcases (hassocL q hq).choose_spec with ⟨huab, hxu⟩
      exact Finset.mem_sigma.mpr ⟨mem_decompFinset_iff.mpr hxu, mem_decompFinset_iff.mpr huab⟩
    · rintro ⟨⟨u, z⟩, ⟨a, b⟩⟩ hp; dsimp only
      have hq : ⟨(a, (hassocR ⟨(u, z), (a, b)⟩ hp).choose), (b, z)⟩ ∈
          (decompFinset hfd x).sigma (fun av ↦ decompFinset hfd av.2) :=
        Finset.mem_sigma.mpr ⟨mem_decompFinset_iff.mpr (hassocR _ hp).choose_spec.2,
          mem_decompFinset_iff.mpr (hassocR _ hp).choose_spec.1⟩
      exact congrArg (fun w ↦ (⟨(w, z), (a, b)⟩ : Σ _ : X × X, X × X))
        (isPartialOp_iff.mp hpart a b (hLmem _ hq)
          (mem_decompFinset_iff.mp (Finset.mem_sigma.mp hp).2))
    · rintro ⟨⟨a, v⟩, ⟨b, z⟩⟩ hq; dsimp only
      have hp : ⟨((hassocL ⟨(a, v), (b, z)⟩ hq).choose, z), (a, b)⟩ ∈
          (decompFinset hfd x).sigma (fun uz ↦ decompFinset hfd uz.1) :=
        Finset.mem_sigma.mpr ⟨mem_decompFinset_iff.mpr (hassocL _ hq).choose_spec.2,
          mem_decompFinset_iff.mpr (hassocL _ hq).choose_spec.1⟩
      exact congrArg (fun w ↦ (⟨(a, w), (b, z)⟩ : Σ _ : X × X, X × X))
        (isPartialOp_iff.mp hpart b z (hRmem _ hp)
          (mem_decompFinset_iff.mp (Finset.mem_sigma.mp hq).2))
    · intro p _; exact mul_assoc (f p.2.1) (g p.2.2) (h p.1.2)

@[simp]
lemma semiringOfPartial_mul [LRMultisemigroup X] (hfd : IsFinitelyDecomposable X)
    (hpart : IsPartialOp X) [Semiring S] (f g : FinConv X S) :
    (semiringOfPartial hfd hpart).mul f g = finMul hfd f g := by rfl

@[simp]
lemma semiringOfPartial_one [LRMultisemigroup X] (hfd : IsFinitelyDecomposable X)
    (hpart : IsPartialOp X) [Semiring S] :
    (semiringOfPartial (S := S) hfd hpart).one = finOne := by rfl

private lemma le_finMul_of_mem [Multimagma X] [IdemSemiring S] {hfd : IsFinitelyDecomposable X}
    {f g : FinConv X S} {x a b : X} (h : x ∈ mcomp a b) : f a * g b ≤ finMul hfd f g x := by
  rw [finMul_apply]; exact idem_le_sum (s := decompFinset hfd x) (i := (a, b))
    (mem_decompFinset_iff.mpr h) fun p ↦ f p.1 * g p.2

private lemma le_finDom_of_eq [LRMultimagma X] [IdemSemiring S] (d : S → S)
    {hfib : HasFiniteLRFibres X} {f : FinConv X S} {e y : X} (h : leftMap y = e) :
    d (f y) ≤ finDom d hfib f e := by
  rw [finDom_apply]; exact idem_le_sum (s := leftFibreFinset hfib e) (i := y)
    (mem_leftFibreFinset_iff.mpr h) fun z ↦ d (f z)

private lemma le_finCod_of_eq [LRMultimagma X] [IdemSemiring S] (c : S → S)
    {hfib : HasFiniteLRFibres X} {f : FinConv X S} {e y : X} (h : rightMap y = e) :
    c (f y) ≤ finCod c hfib f e := by
  rw [finCod_apply]; exact idem_le_sum (s := rightFibreFinset hfib e) (i := y)
    (mem_rightFibreFinset_iff.mpr h) fun z ↦ c (f z)

/-- Finitary idempotent-semiring convolution over any finitely decomposable $\ell r$-multisemigroup
`X` and idempotent semiring `S` (requiring no partiality on `X`). -/
@[instance_reducible]
noncomputable def idemSemiring [LRMultisemigroup X] (hfd : IsFinitelyDecomposable X)
    [IdemSemiring S] : IdemSemiring (FinConv X S) where
  __ := mkSemiring hfd fun f g h ↦ by
    ext x
    apply le_antisymm
    · rw [finMul_apply]; refine idem_sum_le _ _ _ fun uz huz ↦ ?_
      rw [finMul_apply, Finset.sum_mul]; refine idem_sum_le _ _ _ fun ab hab ↦ ?_
      have hm : x ∈ Hyperop.hopRight mcomp (mcomp ab.1 ab.2) uz.2 :=
        Hyperop.mem_hopRight_iff.mpr ⟨uz.1, mem_decompFinset_iff.mp hab,
          mem_decompFinset_iff.mp huz⟩
      rw [Multisemigroup.mcomp_assoc ab.1 ab.2 uz.2, Hyperop.mem_hopLeft_iff] at hm
      rcases hm with ⟨v, hvb, hxv⟩; rw [mul_assoc]
      exact (mul_le_mul_right (le_finMul_of_mem hvb) (f ab.1)).trans (le_finMul_of_mem hxv)
    · rw [finMul_apply]; refine idem_sum_le _ _ _ fun av hav ↦ ?_
      rw [finMul_apply, Finset.mul_sum]; refine idem_sum_le _ _ _ fun bz hbz ↦ ?_
      have hm : x ∈ Hyperop.hopLeft mcomp av.1 (mcomp bz.1 bz.2) :=
        Hyperop.mem_hopLeft_iff.mpr ⟨av.2, mem_decompFinset_iff.mp hbz,
          mem_decompFinset_iff.mp hav⟩
      rw [← Multisemigroup.mcomp_assoc av.1 bz.1 bz.2, Hyperop.mem_hopRight_iff] at hm
      rcases hm with ⟨u, huab, hxu⟩; rw [← mul_assoc]
      exact (mul_le_mul_left (le_finMul_of_mem huab) (h bz.2)).trans (le_finMul_of_mem hxu)
  __ := (inferInstance : SemilatticeSup (FinConv X S))
  __ := (inferInstance : OrderBot (FinConv X S))
  add_eq_sup f g := FinConv.ext (funext fun x ↦ IdemSemiring.add_eq_sup (f x) (g x))

private lemma dom_sum [DomainSemiring S] {ι : Type*} (s : Finset ι) (t : ι → S) :
    DomainSemiring.dom (∑ i ∈ s, t i) = ∑ i ∈ s, DomainSemiring.dom (t i) := by
  classical
  exact Finset.induction_on s (by simp [DomainSemiring.dom_zero]) fun a s ha ih ↦ by
    simp [Finset.sum_insert ha, DomainSemiring.dom_add, ih]

private lemma cod_sum [CodomainSemiring S] {ι : Type*} (s : Finset ι) (t : ι → S) :
    CodomainSemiring.cod (∑ i ∈ s, t i) = ∑ i ∈ s, CodomainSemiring.cod (t i) := by
  classical
  exact Finset.induction_on s (by simp [CodomainSemiring.cod_zero]) fun a s ha ih ↦ by
    simp [Finset.sum_insert ha, CodomainSemiring.cod_add, ih]

section ModalSemiringLift

attribute [local instance] DomainSemiring.toIdemSemiring CodomainSemiring.toIdemSemiring

private lemma cod_le_one [CodomainSemiring S] (a : S) : CodomainSemiring.cod a ≤ 1 :=
  add_eq_right_iff_le.mp (CodomainSemiring.cod_add_one a)

private lemma mul_cod_self [CodomainSemiring S] (a : S) : a * CodomainSemiring.cod a = a :=
  le_antisymm ((mul_le_mul_right (cod_le_one a) a).trans_eq (mul_one a))
    (add_eq_right_iff_le.mp (CodomainSemiring.add_mul_cod a))

private lemma cod_mono [CodomainSemiring S] {a b : S} (h : a ≤ b) :
    CodomainSemiring.cod a ≤ CodomainSemiring.cod b := by
  rw [← add_eq_right_iff_le] at h ⊢; rw [← CodomainSemiring.cod_add, h]

/-- Finitary modal-semiring convolution over a finitely decomposable local $\ell r$-multisemigroup
`X` with finite $\ell r$-fibres and a modal semiring `S`. -/
@[instance_reducible]
noncomputable def modalSemiring [LocalLRMultisemigroup X] (hfd : IsFinitelyDecomposable X)
    (hfib : HasFiniteLRFibres X) [ModalSemiring S] : ModalSemiring (FinConv X S) where
  __ := (idemSemiring (S := S) hfd).toSemiring
  dom := finDom DomainSemiring.dom hfib
  cod := finCod CodomainSemiring.cod hfib
  add_dom_mul f := by
    ext x
    change f x + finMul hfd (finDom DomainSemiring.dom hfib f) f x =
      finMul hfd (finDom DomainSemiring.dom hfib f) f x
    rw [add_eq_right_iff_le]
    have hmem : x ∈ mcomp (leftMap x) x := by rw [LRMultimagma.leftMap_mcomp_self]; rfl
    calc
      f x = DomainSemiring.dom (f x) * f x := (DomainSemiring.dom_mul_self (f x)).symm
      _ ≤ finDom DomainSemiring.dom hfib f (leftMap x) * f x :=
        mul_le_mul_left (le_finDom_of_eq DomainSemiring.dom rfl) (f x)
      _ ≤ finMul hfd (finDom DomainSemiring.dom hfib f) f x := le_finMul_of_mem hmem
  dom_mul_dom f g := by
    ext e
    change finDom DomainSemiring.dom hfib (finMul hfd f (finDom DomainSemiring.dom hfib g)) e =
      finDom DomainSemiring.dom hfib (finMul hfd f g) e
    apply le_antisymm
    · rw [finDom_apply]; refine idem_sum_le _ _ _ fun x hx ↦ ?_
      rw [finMul_apply, dom_sum]; refine idem_sum_le _ _ _ fun yu hyu ↦ ?_
      rw [finDom_apply, Finset.mul_sum, dom_sum]; refine idem_sum_le _ _ _ fun z hz ↦ ?_
      have hxyu : x ∈ mcomp yu.1 (leftMap z) :=
        (mem_leftFibreFinset_iff.mp hz) ▸ mem_decompFinset_iff.mp hyu
      have he : e ∈ leftImage (mcomp yu.1 z) := by
        rw [locality_left yu.1 z]
        exact mem_leftImage_iff.mpr ⟨x, hxyu, mem_leftFibreFinset_iff.mp hx⟩
      rcases mem_leftImage_iff.mp he with ⟨w, hwyz, hwe⟩
      rw [DomainSemiring.dom_mul_dom]
      exact (DomainSemiring.dom_mono (le_finMul_of_mem hwyz)).trans
        (le_finDom_of_eq DomainSemiring.dom hwe)
    · rw [finDom_apply]; refine idem_sum_le _ _ _ fun w hw ↦ ?_
      rw [finMul_apply, dom_sum]; refine idem_sum_le _ _ _ fun yz hyz ↦ ?_
      have he : e ∈ leftImage (mcomp yz.1 (leftMap yz.2)) := by
        rw [← locality_left yz.1 yz.2]
        exact mem_leftImage_iff.mpr ⟨w, mem_decompFinset_iff.mp hyz, mem_leftFibreFinset_iff.mp hw⟩
      rcases mem_leftImage_iff.mp he with ⟨x, hxy, hxe⟩
      rw [← DomainSemiring.dom_mul_dom]
      exact (DomainSemiring.dom_mono ((mul_le_mul_right (le_finDom_of_eq DomainSemiring.dom rfl)
        (f yz.1)).trans (le_finMul_of_mem hxy))).trans (le_finDom_of_eq DomainSemiring.dom hxe)
  dom_add_one f := by
    ext x; change finDom DomainSemiring.dom hfib f x + finOne x = finOne x
    rw [add_eq_right_iff_le, finDom_apply]; refine idem_sum_le _ _ _ fun y hy ↦ ?_
    have hx : x ∈ leftUnits X :=
      mem_leftUnits_iff.mpr (by rw [← mem_leftFibreFinset_iff.mp hy, leftMap_idem])
    simp only [finOne_apply, hx, ↓reduceIte]; exact DomainSemiring.dom_le_one (f y)
  dom_zero := by
    ext x; change finDom DomainSemiring.dom hfib 0 x = (0 : FinConv X S) x
    rw [finDom_apply]; simp [DomainSemiring.dom_zero]
  dom_add f g := by
    ext x; change finDom DomainSemiring.dom hfib (f + g) x =
      finDom DomainSemiring.dom hfib f x + finDom DomainSemiring.dom hfib g x
    simp [finDom_apply, DomainSemiring.dom_add, Finset.sum_add_distrib]
  add_mul_cod f := by
    ext x
    change f x + finMul hfd f (finCod CodomainSemiring.cod hfib f) x =
      finMul hfd f (finCod CodomainSemiring.cod hfib f) x
    rw [add_eq_right_iff_le]
    have hmem : x ∈ mcomp x (rightMap x) := by rw [LRMultimagma.self_mcomp_rightMap]; rfl
    calc
      f x = f x * CodomainSemiring.cod (f x) := (mul_cod_self (f x)).symm
      _ ≤ f x * finCod CodomainSemiring.cod hfib f (rightMap x) :=
        mul_le_mul_right (le_finCod_of_eq CodomainSemiring.cod rfl) (f x)
      _ ≤ finMul hfd f (finCod CodomainSemiring.cod hfib f) x := le_finMul_of_mem hmem
  cod_cod_mul f g := by
    ext e
    change finCod CodomainSemiring.cod hfib (finMul hfd (finCod CodomainSemiring.cod hfib f) g) e =
      finCod CodomainSemiring.cod hfib (finMul hfd f g) e
    apply le_antisymm
    · rw [finCod_apply]; refine idem_sum_le _ _ _ fun x hx ↦ ?_
      rw [finMul_apply, cod_sum]; refine idem_sum_le _ _ _ fun uz huz ↦ ?_
      rw [finCod_apply, Finset.sum_mul, cod_sum]; refine idem_sum_le _ _ _ fun y hy ↦ ?_
      have hxuz : x ∈ mcomp (rightMap y) uz.2 :=
        (mem_rightFibreFinset_iff.mp hy) ▸ mem_decompFinset_iff.mp huz
      have he : e ∈ rightImage (mcomp y uz.2) := by
        rw [locality_right y uz.2]
        exact mem_rightImage_iff.mpr ⟨x, hxuz, mem_rightFibreFinset_iff.mp hx⟩
      rcases mem_rightImage_iff.mp he with ⟨w, hwyz, hwe⟩
      rw [CodomainSemiring.cod_cod_mul]
      exact (cod_mono (le_finMul_of_mem hwyz)).trans (le_finCod_of_eq CodomainSemiring.cod hwe)
    · rw [finCod_apply]; refine idem_sum_le _ _ _ fun w hw ↦ ?_
      rw [finMul_apply, cod_sum]; refine idem_sum_le _ _ _ fun yz hyz ↦ ?_
      have he : e ∈ rightImage (mcomp (rightMap yz.1) yz.2) := by
        rw [← locality_right yz.1 yz.2]
        exact mem_rightImage_iff.mpr ⟨w, mem_decompFinset_iff.mp hyz,
          mem_rightFibreFinset_iff.mp hw⟩
      rcases mem_rightImage_iff.mp he with ⟨x, hxy, hxe⟩
      rw [← CodomainSemiring.cod_cod_mul]
      exact (cod_mono ((mul_le_mul_left (le_finCod_of_eq CodomainSemiring.cod rfl)
        (g yz.2)).trans (le_finMul_of_mem hxy))).trans (le_finCod_of_eq CodomainSemiring.cod hxe)
  cod_add_one f := by
    ext x; change finCod CodomainSemiring.cod hfib f x + finOne x = finOne x
    rw [add_eq_right_iff_le, finCod_apply]; refine idem_sum_le _ _ _ fun y hy ↦ ?_
    have hx : x ∈ leftUnits X := by
      rw [leftUnits_eq_rightUnits]
      exact mem_rightUnits_iff.mpr (by rw [← mem_rightFibreFinset_iff.mp hy, rightMap_idem])
    simp only [finOne_apply, hx, ↓reduceIte]; exact cod_le_one (f y)
  cod_zero := by
    ext x; change finCod CodomainSemiring.cod hfib 0 x = (0 : FinConv X S) x
    rw [finCod_apply]; simp [CodomainSemiring.cod_zero]
  cod_add f g := by
    ext x; change finCod CodomainSemiring.cod hfib (f + g) x =
      finCod CodomainSemiring.cod hfib f x + finCod CodomainSemiring.cod hfib g x
    simp [finCod_apply, CodomainSemiring.cod_add, Finset.sum_add_distrib]
  dom_cod f := by
    have hdc : ∀ a : S, DomainSemiring.dom (CodomainSemiring.cod a) = CodomainSemiring.cod a :=
      ModalSemiring.dom_cod
    ext e; simp only [finDom_apply, finCod_apply, dom_sum, hdc]; apply le_antisymm
    · refine idem_sum_le _ _ _ fun x hx ↦ idem_sum_le _ _ _ fun y hy ↦
        idem_le_sum (mem_rightFibreFinset_iff.mpr (by
          rw [← mem_leftFibreFinset_iff.mp hx, ← mem_rightFibreFinset_iff.mp hy,
            leftMap_rightMap])) fun z ↦ CodomainSemiring.cod (f z)
    · refine idem_sum_le _ _ _ fun y hy ↦ ?_
      exact (idem_le_sum (mem_rightFibreFinset_iff.mpr rfl)
        (fun z ↦ CodomainSemiring.cod (f z))).trans (idem_le_sum (mem_leftFibreFinset_iff.mpr
          ((leftMap_rightMap y).trans (mem_rightFibreFinset_iff.mp hy)))
          fun x ↦ ∑ z ∈ rightFibreFinset hfib x, CodomainSemiring.cod (f z))
  cod_dom f := by
    have hcd : ∀ a : S, CodomainSemiring.cod (DomainSemiring.dom a) = DomainSemiring.dom a :=
      ModalSemiring.cod_dom
    ext e; simp only [finDom_apply, finCod_apply, cod_sum, hcd]; apply le_antisymm
    · refine idem_sum_le _ _ _ fun x hx ↦ idem_sum_le _ _ _ fun y hy ↦
        idem_le_sum (mem_leftFibreFinset_iff.mpr (by
          rw [← mem_rightFibreFinset_iff.mp hx, ← mem_leftFibreFinset_iff.mp hy,
            rightMap_leftMap])) fun z ↦ DomainSemiring.dom (f z)
    · refine idem_sum_le _ _ _ fun y hy ↦ ?_
      exact (idem_le_sum (mem_leftFibreFinset_iff.mpr rfl)
        (fun z ↦ DomainSemiring.dom (f z))).trans (idem_le_sum (mem_rightFibreFinset_iff.mpr
          ((rightMap_leftMap y).trans (mem_leftFibreFinset_iff.mp hy)))
          fun x ↦ ∑ z ∈ leftFibreFinset hfib x, DomainSemiring.dom (f z))

end ModalSemiringLift

/-- Finitary Boolean modal-semiring convolution over a finitely decomposable local
$\ell r$-multisemigroup `X` with finite $\ell r$-fibres and a Boolean modal semiring `S`. -/
@[instance_reducible]
noncomputable def booleanModalSemiring [LocalLRMultisemigroup X] (hfd : IsFinitelyDecomposable X)
    (hfib : HasFiniteLRFibres X) [BooleanModalSemiring S] :
    BooleanModalSemiring (FinConv X S) where
  __ := (inferInstance : BooleanAlgebra (FinConv X S))
  __ := modalSemiring (S := S) hfd hfib
  add_eq_sup f g := FinConv.ext (funext fun x ↦ BooleanModalSemiring.add_eq_sup (f x) (g x))

/-- Non-degenerate witness for `FinConv.idemSemiring`: over the non-partial finite
$\ell r$-multisemigroup on `Fin 3` (with `1 ⊙ 1 = {1, 2}`) and Boolean idempotent semiring
`Bool`, `FinConv.idemSemiring` yields a nontrivial `IdemSemiring (FinConv X S)` even though
`¬ IsPartialOp X` (`FinConv.semiringOfPartial` does not apply). -/
theorem finConv_idemSemiring_nondegenerate_witness :
    ∃ (X : Type) (_ : LRMultisemigroup X) (hfd : IsFinitelyDecomposable X)
      (S : Type) (_ : IdemSemiring S) (I : IdemSemiring (FinConv X S)),
      I = FinConv.idemSemiring hfd ∧ ¬IsPartialOp X ∧
        ∃ f : FinConv X S, f ≠ 0 ∧ f + f = f ∧
          ∃ x y : X, x ≠ y ∧ (f * f) x = 1 ∧ (f * f) y = 1 := by
  let op (x y : Fin 3) : Set (Fin 3) :=
    if x = 0 then {y} else if y = 0 then {x} else if x = 1 ∧ y = 1 then {1, 2} else {2}
  have hfin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ x, P x := by
    intro P h0 h1 h2 x
    rcases x with ⟨_ | _ | _ | _, hx⟩
    · exact h0
    · exact h1
    · exact h2
    · omega
  let lr : LRMultisemigroup (Fin 3) :=
    { mcomp := op, leftMap := fun _ ↦ 0, rightMap := fun _ ↦ 0
      defined_imp_right_eq_left := fun _ _ _ ↦ rfl
      leftMap_mcomp_self := fun x ↦ by simp [op]
      self_mcomp_rightMap := hfin3 rfl rfl rfl
      mcomp_assoc := fun a b c ↦ Set.ext fun z ↦ by
        revert a b c z
        refine hfin3 ?_ ?_ ?_ <;> refine hfin3 ?_ ?_ ?_ <;>
          refine hfin3 ?_ ?_ ?_ <;> refine hfin3 ?_ ?_ ?_ <;>
          simp [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, op] }
  let sFin3 : Finset (Fin 3) := {0, 1, 2}
  have hsFin3 : ∀ x : Fin 3, x ∈ sFin3 :=
    hfin3 (by simp [sFin3]) (by simp [sFin3]) (by simp [sFin3])
  let hfd : IsFinitelyDecomposable (Fin 3) :=
    @isFinitelyDecomposable_iff (Fin 3) lr.toMultimagma |>.mpr fun _ ↦
      (sFin3 ×ˢ sFin3).finite_toSet.subset fun ⟨a, b⟩ _ ↦
        Finset.mem_product.mpr ⟨hsFin3 a, hsFin3 b⟩
  let semBool : Semiring Bool :=
    { zero := false, one := true, add := (· || ·), mul := (· && ·)
      nsmul := fun n b ↦ if n = 0 then false else b
      nsmul_zero := fun _ ↦ rfl
      nsmul_succ := fun n b ↦ by cases n <;> cases b <;> rfl
      add_assoc := Bool.or_assoc, zero_add := Bool.false_or, add_zero := Bool.or_false
      add_comm := Bool.or_comm, mul_assoc := Bool.and_assoc
      one_mul := Bool.true_and, mul_one := Bool.and_true
      zero_mul := Bool.false_and, mul_zero := Bool.and_false
      left_distrib := Bool.and_or_distrib_left, right_distrib := Bool.and_or_distrib_right }
  let sIdem : IdemSemiring Bool := @IdemSemiring.ofSemiring Bool semBool Bool.or_self
  let I : IdemSemiring (FinConv (Fin 3) Bool) := @FinConv.idemSemiring (Fin 3) Bool lr hfd sIdem
  have hnot : ¬@IsPartialOp (Fin 3) lr.toMultimagma := fun h ↦ by
    have h1 : (1 : Fin 3) ∈ lr.mcomp 1 1 := by change (1 : Fin 3) ∈ op 1 1; simp [op]
    have h2 : (2 : Fin 3) ∈ lr.mcomp 1 1 := by change (2 : Fin 3) ∈ op 1 1; simp [op]
    exact absurd ((@isPartialOp_iff (Fin 3) lr.toMultimagma).mp h 1 1 h1 h2) (by decide)
  let f : FinConv (Fin 3) Bool := FinConv.ofFun fun x ↦ decide (x = 1)
  have hf0 : f ≠ @Zero.zero (FinConv (Fin 3) Bool) I.toZero := fun h ↦ by
    have h1 := congrArg (fun k : FinConv (Fin 3) Bool ↦ k 1) h
    simp [f] at h1
  have h11 : (1 : Fin 3) ∈ lr.mcomp 1 1 := by change (1 : Fin 3) ∈ op 1 1; simp [op]
  have h21 : (2 : Fin 3) ∈ lr.mcomp 1 1 := by change (2 : Fin 3) ∈ op 1 1; simp [op]
  have hff1 : (I.mul f f) 1 = sIdem.one := by
    have hle := @le_finMul_of_mem (Fin 3) Bool lr.toMultimagma sIdem hfd f f 1 1 1 h11
    have hadd := (@add_eq_right_iff_le Bool sIdem _ _).mpr hle
    change (sIdem.add (sIdem.mul (f 1) (f 1)) ((I.mul f f) 1)) = (I.mul f f) 1 at hadd
    have htrue : (true || (I.mul f f) 1) = (I.mul f f) 1 := hadd
    rw [Bool.true_or] at htrue
    exact htrue.symm
  have hff2 : (I.mul f f) 2 = sIdem.one := by
    have hle := @le_finMul_of_mem (Fin 3) Bool lr.toMultimagma sIdem hfd f f 2 1 1 h21
    have hadd := (@add_eq_right_iff_le Bool sIdem _ _).mpr hle
    change (sIdem.add (sIdem.mul (f 1) (f 1)) ((I.mul f f) 2)) = (I.mul f f) 2 at hadd
    have htrue : (true || (I.mul f f) 2) = (I.mul f f) 2 := hadd
    rw [Bool.true_or] at htrue
    exact htrue.symm
  have hff : I.add f f = f := FinConv.ext (funext fun x ↦ Bool.or_self (f x))
  exact ⟨Fin 3, lr, hfd, Bool, sIdem, I, rfl, hnot, f, hf0, hff,
    1, 2, by decide, hff1, hff2⟩

/-- Non-degenerate witness for `FinConv.booleanModalSemiring`: over the finite pair-groupoid
local $\ell r$-multisemigroup `Bool × Bool` with finite $\ell r$-fibres and the 2-element
Boolean modal semiring on `Bool`, `FinConv.booleanModalSemiring` yields a non-commutative
`BooleanModalSemiring (FinConv X S)` with `dom f ≠ f` and `cod f ≠ dom f`. -/
theorem finConv_booleanModalSemiring_nondegenerate_witness :
    ∃ (X : Type) (_ : LocalLRMultisemigroup X) (hfd : IsFinitelyDecomposable X)
      (hfib : HasFiniteLRFibres X) (S : Type) (_ : BooleanModalSemiring S)
      (B : BooleanModalSemiring (FinConv X S)),
      B = FinConv.booleanModalSemiring hfd hfib ∧
        (∃ f g : FinConv X S, f * g ≠ g * f) ∧
        (∃ f : FinConv X S, DomainSemiring.dom f ≠ f ∧
          CodomainSemiring.cod f ≠ DomainSemiring.dom f) := by
  let mcompPair (p q : Bool × Bool) : Set (Bool × Bool) := {r | p.2 = q.1 ∧ r = (p.1, q.2)}
  let mm : Multimagma (Bool × Bool) := ⟨mcompPair⟩
  let lrBase : LRMultisemigroup (Bool × Bool) :=
    { __ := mm
      leftMap := fun p ↦ (p.1, p.1)
      rightMap := fun p ↦ (p.2, p.2)
      defined_imp_right_eq_left := fun x y h ↦ by
        rcases (@defined_iff (Bool × Bool) mm x y).mp h with ⟨_, hpq, _⟩
        simp [hpq]
      leftMap_mcomp_self := fun p ↦ Set.ext fun r ↦ by
        change r ∈ mcompPair (p.1, p.1) p ↔ r = p
        simp [mcompPair, Prod.ext_iff]
      self_mcomp_rightMap := fun p ↦ Set.ext fun r ↦ by
        change r ∈ mcompPair p (p.2, p.2) ↔ r = p
        simp [mcompPair, Prod.ext_iff]
      mcomp_assoc := fun a b c ↦ Set.ext fun z ↦ by
        change z ∈ Hyperop.hopRight mcompPair (mcompPair a b) c ↔
          z ∈ Hyperop.hopLeft mcompPair a (mcompPair b c)
        simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mcompPair,
          Set.mem_ofPred_eq]
        exact ⟨fun ⟨u, ⟨hab, hu⟩, huc, hz⟩ ↦ ⟨(b.1, c.2), ⟨by rw [hu] at huc; exact huc, rfl⟩,
            ⟨hab, hz.trans (by rw [hu])⟩⟩,
          fun ⟨v, ⟨hbc, hv⟩, hav, hz⟩ ↦ ⟨(a.1, b.2), ⟨by rw [hv] at hav; exact hav, rfl⟩,
            ⟨hbc, hz.trans (by rw [hv])⟩⟩⟩ }
  let lr : LocalLRMultisemigroup (Bool × Bool) :=
    { __ := lrBase
      lr_local := (@isLRLocal_iff (Bool × Bool) lrBase.toLRMultimagma).mpr fun p q hpq ↦
        (@defined_iff (Bool × Bool) lrBase.toMultimagma p q).mpr
          ⟨(p.1, q.2), (Prod.ext_iff.mp hpq).1, rfl⟩ }
  let sBool : Finset Bool := {false, true}
  let sPair : Finset (Bool × Bool) := sBool ×ˢ sBool
  have hsPair : ∀ p : Bool × Bool, p ∈ sPair := fun ⟨a, b⟩ ↦ by
    cases a <;> cases b <;> simp [sPair, sBool]
  let hfd : IsFinitelyDecomposable (Bool × Bool) :=
    @isFinitelyDecomposable_iff (Bool × Bool) lr.toMultimagma |>.mpr fun _ ↦
      (sPair ×ˢ sPair).finite_toSet.subset fun ⟨p, q⟩ _ ↦ Finset.mem_product.mpr ⟨hsPair p,
        hsPair q⟩
  let hfib : HasFiniteLRFibres (Bool × Bool) :=
    @hasFiniteLRFibres_iff (Bool × Bool) lr.toLRMultimagma |>.mpr
      ⟨fun _ ↦ sPair.finite_toSet.subset fun p _ ↦ hsPair p,
       fun _ ↦ sPair.finite_toSet.subset fun p _ ↦ hsPair p⟩
  let bms : BooleanModalSemiring Bool :=
    { __ := (inferInstance : BooleanAlgebra Bool)
      zero := false, one := true, add := (· || ·), mul := (· && ·)
      nsmul := fun n b ↦ if n = 0 then false else b
      nsmul_zero := fun _ ↦ rfl
      nsmul_succ := fun n b ↦ by cases n <;> cases b <;> rfl
      add_assoc := Bool.or_assoc, zero_add := Bool.false_or, add_zero := Bool.or_false
      add_comm := Bool.or_comm, mul_assoc := Bool.and_assoc
      one_mul := Bool.true_and, mul_one := Bool.and_true
      zero_mul := Bool.false_and, mul_zero := Bool.and_false
      left_distrib := Bool.and_or_distrib_left, right_distrib := Bool.and_or_distrib_right
      dom := id, cod := id
      add_dom_mul := fun a ↦ by cases a <;> rfl
      dom_mul_dom := fun _ _ ↦ rfl
      dom_add_one := fun a ↦ by cases a <;> rfl
      dom_zero := rfl, dom_add := fun _ _ ↦ rfl
      add_mul_cod := fun a ↦ by cases a <;> rfl
      cod_cod_mul := fun _ _ ↦ rfl
      cod_add_one := fun a ↦ by cases a <;> rfl
      cod_zero := rfl, cod_add := fun _ _ ↦ rfl
      dom_cod := fun _ ↦ rfl, cod_dom := fun _ ↦ rfl
      add_eq_sup := fun _ _ ↦ rfl }
  let sIdem : IdemSemiring Bool := @DomainSemiring.toIdemSemiring Bool bms.toDomainSemiring
  let B : BooleanModalSemiring (FinConv (Bool × Bool) Bool) :=
    @FinConv.booleanModalSemiring (Bool × Bool) Bool lr hfd hfib bms
  let f : FinConv (Bool × Bool) Bool := FinConv.ofFun fun p ↦ decide (p = (false, true))
  let g : FinConv (Bool × Bool) Bool := FinConv.ofFun fun p ↦ decide (p = (true, false))
  have hmul : B.mul f g ≠ B.mul g f := fun h ↦ by
    have hmem : (false, false) ∈ lr.mcomp (false, true) (true, false) := ⟨rfl, rfl⟩
    have hle := @le_finMul_of_mem (Bool × Bool) Bool lr.toMultimagma sIdem hfd f g
      (false, false) (false, true) (true, false) hmem
    have hadd := (@add_eq_right_iff_le Bool sIdem _ _).mpr hle
    have hfg : (B.mul f g) (false, false) = true := by
      change (true || (B.mul f g) (false, false)) = (B.mul f g) (false, false) at hadd
      rw [Bool.true_or] at hadd
      exact hadd.symm
    have hgf : (B.mul g f) (false, false) = false := by
      have hmul_eq : B.mul g f =
          @finMul (Bool × Bool) Bool lr.toMultimagma sIdem.toAddCommMonoid sIdem.toMul hfd g f :=
        rfl
      have hle_false : @LE.le Bool sIdem.toLE ((B.mul g f) (false, false)) false := by
        rw [hmul_eq, finMul_apply]
        refine @idem_sum_le Bool ((Bool × Bool) × (Bool × Bool)) sIdem
          (@decompFinset (Bool × Bool) lr.toMultimagma hfd (false, false))
          (fun p ↦ sIdem.mul (g p.1) (f p.2)) false fun p hp ↦ ?_
        have hp' : (false, false) ∈ mcompPair p.1 p.2 :=
          (@mem_decompFinset_iff (Bool × Bool) lr.toMultimagma hfd (false, false) p).mp hp
        rcases p with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
        have hfalse : sIdem.mul (g (a1, a2)) (f (b1, b2)) = false := by
          rcases hp' with ⟨hp1, hp2⟩
          cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
            simp_all [g, f] <;> rfl
        rw [hfalse]
        exact @le_refl Bool sIdem.toPreorder false
      have hsum' := (@add_eq_right_iff_le Bool sIdem _ _).mpr hle_false
      change ((B.mul g f) (false, false) || false) = false at hsum'
      simpa [Bool.or_false] using hsum'
    have h0 := congrArg (fun k : FinConv (Bool × Bool) Bool ↦ k (false, false)) h
    rw [hfg, hgf] at h0
    exact Bool.noConfusion h0
  have hdom : B.dom f ≠ f := fun h ↦ by
    have hle := @le_finDom_of_eq (Bool × Bool) Bool lr.toLRMultimagma sIdem bms.dom hfib f
      (false, false) (false, true) rfl
    have hadd := (@add_eq_right_iff_le Bool sIdem _ _).mpr hle
    have htrue : (B.dom f) (false, false) = true := by
      change (true || (B.dom f) (false, false)) = (B.dom f) (false, false) at hadd
      rw [Bool.true_or] at hadd
      exact hadd.symm
    have h0 := congrArg (fun k : FinConv (Bool × Bool) Bool ↦ k (false, false)) h
    have hfalse : f (false, false) = false := rfl
    rw [h0, hfalse] at htrue
    exact Bool.noConfusion htrue
  have hcod : B.cod f ≠ B.dom f := fun h ↦ by
    have hle := @le_finCod_of_eq (Bool × Bool) Bool lr.toLRMultimagma sIdem bms.cod hfib f
      (true, true) (false, true) rfl
    have hadd := (@add_eq_right_iff_le Bool sIdem _ _).mpr hle
    have htrue : (B.cod f) (true, true) = true := by
      change (true || (B.cod f) (true, true)) = (B.cod f) (true, true) at hadd
      rw [Bool.true_or] at hadd
      exact hadd.symm
    have hdom_tt : (B.dom f) (true, true) = false := by
      have hdom_eq : B.dom f =
          @finDom (Bool × Bool) Bool lr.toLRMultimagma bms.toAddCommMonoid bms.dom hfib f :=
        rfl
      have hle_false : @LE.le Bool sIdem.toLE ((B.dom f) (true, true)) false := by
        rw [hdom_eq, finDom_apply]
        refine @idem_sum_le Bool (Bool × Bool) sIdem
          (@leftFibreFinset (Bool × Bool) lr.toLRMultimagma hfib (true, true))
          (fun y ↦ bms.dom (f y)) false fun y hy ↦ ?_
        have hy1 : (y.1, y.1) = (true, true) :=
          (@mem_leftFibreFinset_iff (Bool × Bool) lr.toLRMultimagma hfib (true, true) y).mp hy
        rcases y with ⟨y1, y2⟩
        have htrue1 : y1 = true := (Prod.mk.inj hy1).1
        subst htrue1
        have hfalse : bms.dom (f (true, y2)) = false := by cases y2 <;> rfl
        rw [hfalse]
        exact @le_refl Bool sIdem.toPreorder false
      have hsum' := (@add_eq_right_iff_le Bool sIdem _ _).mpr hle_false
      change ((B.dom f) (true, true) || false) = false at hsum'
      simpa [Bool.or_false] using hsum'
    have h0 := congrArg (fun k : FinConv (Bool × Bool) Bool ↦ k (true, true)) h
    rw [h0, hdom_tt] at htrue
    exact Bool.noConfusion htrue
  exact ⟨Bool × Bool, lr, hfd, hfib, Bool, bms, B, rfl, ⟨f, g, hmul⟩, ⟨f, hdom, hcod⟩⟩

end SemiringConvolutions

end FinConv

end Papers.arxiv_2105_00188
