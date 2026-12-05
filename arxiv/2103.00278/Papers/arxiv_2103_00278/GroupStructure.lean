module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili,
   "Right-cancellable protomodular algebras", arXiv:2103.00278 (v1),
   https://arxiv.org/abs/2103.00278. Original paper copyright (c) 2021 Dali Zangurashvili,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2103_00278.Defs
public import Papers.arxiv_2103_00278.HigherAssoc
public import Papers.arxiv_2103_00278.Syntax
public import Papers.arxiv_2103_00278.GroupTerms
public import Papers.arxiv_2103_00278.RightCancellable

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Group Operations on Right-Cancellable Protomodular Algebras

Formalization of the first half of Section 5 of Dali Zangurashvili,
*Right-cancellable protomodular algebras* (`arXiv:2103.00278v1`):

- **Basepoint group structure (Proposition 5.1, Lemma 5.2, Example 5.3, Corollary 5.4)**:
  For any right-cancellable `n`-protomodular algebra `A` and basepoint `u : A`, the operation
  `groupOpAt u a b = theta (fun i ↦ alpha i a u) b` and right division
  `divAt u a b = theta (fun i ↦ alpha i a b) u` satisfy Lemma 5.2 (`alpha_groupOpAt_right`) and
  form a `1`-ary right-cancellable protomodular algebra satisfying Lemma 3.5, yielding the group
  structure `groupAt h u` with unit `u`, inverse `theta (fun i ↦ alpha i u a) u`, and division
  `divAt u`. Its group Mal'cev operation coincides with `malcevOp`, establishing `IsAssocMalcev`
  for `malcevOp` (`isAssocMalcev_malcevOp_of_isRightCancellable`), and Example 5.3 specializes the
  formulas to `n = 1` and `LeftSemiloop`.
- **Varietal characterization (Theorem 5.5 & Remark 5.6)**:
  Four-way equivalence `theorem5_5_tfae` for a variety `V`: existence of a group term,
  right-cancellable protomodular terms of arity `≥ 1`, consociative protomodular terms of arity
  `≥ 1` with equal constants, and protomodular terms of arity `≥ 1` whose Mal'cev term is
  associative (matching identity (5.12), proved via `eq512_iff_isAssocMalcev_malcevOp`). The
  `n = 0` boundary witness `exists_arityZero_protomodular_not_hasGroupTerm` on `Language.empty`
  shows why `1 ≤ pt.arity` is necessary, and Remark 5.6
  (`exists_isConsociative_not_isRightCancellable`, `exists_isRightCancellable_not_isConsociative`)
  separates right-cancellability from consociativity for individual protomodular algebras.

## Main declarations

- `ProtomodularAlgebra.groupOpAt`, `ProtomodularAlgebra.divAt`,
  `ProtomodularAlgebra.alpha_groupOpAt_right`, `ProtomodularAlgebra.alpha_divAt_base`,
  `ProtomodularAlgebra.divAt_mul_base_cancel`, `ProtomodularAlgebra.groupAt`,
  `ProtomodularAlgebra.groupAt_mul`, `ProtomodularAlgebra.groupAt_one`,
  `ProtomodularAlgebra.groupAt_inv`, `ProtomodularAlgebra.groupAt_div`.
- `ProtomodularAlgebra.groupOpAt_one_eq`, `ProtomodularAlgebra.groupAt_inv_one_eq`,
  `LeftSemiloop.groupOpAt_eq`, `LeftSemiloop.groupAt_inv_eq`,
  `ProtomodularAlgebra.malcevOp_eq_groupMalcevOp`,
  `ProtomodularAlgebra.isAssocMalcev_malcevOp_of_isRightCancellable`.
- `ProtomodularTerms.malcevTerm`, `ProtomodularTerms.realize_malcevTerm`,
  `ProtomodularAlgebra.groupOfConsociative`,
  `ProtomodularAlgebra.isAssocMalcev_malcevOp_of_isConsociative_const_eq`,
  `eq512_iff_isAssocMalcev_malcevOp`, `theorem5_5_tfae`,
  `exists_arityZero_protomodular_not_hasGroupTerm`,
  `exists_isConsociative_not_isRightCancellable`, `exists_isRightCancellable_not_isConsociative`.

## Source correspondence

`arXiv:2103.00278v1`: Section 5 (Proposition 5.1, Lemma 5.2, eqs. (5.3)–(5.4) and (5.9)–(5.12),
Example 5.3, Corollary 5.4, Theorem 5.5, Remark 5.6).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_00278

open PaperLib
open FirstOrder FirstOrder.Language

attribute [local simp, local grind =] ProtomodularAlgebra.alpha_self
attribute [local simp] ProtomodularAlgebra.theta_alpha
attribute [local simp, local grind =] LeftSemiloop.div_self LeftSemiloop.div_mul_cancel
attribute [local simp, local grind =] RightSemiloop.ldiv_self RightSemiloop.mul_ldiv_cancel
universe u v w

/-! ### 1. Basepoint Group Operation (Lemma 5.2, Proposition 5.1, Example 5.3, Corollary 5.4) -/

namespace ProtomodularAlgebra

section BasepointOps

variable {n : ℕ} {A : Type*} [ProtomodularAlgebra n A]

/-- Group-like multiplication at basepoint `u : A`:
`groupOpAt u a b = theta (fun i ↦ alpha i a u) b` (eq. (5.3)). -/
def groupOpAt (u a b : A) : A :=
  theta (n := n) (fun i ↦ alpha i a u) b

/-- Definitional unfolding of `ProtomodularAlgebra.groupOpAt`. -/
theorem groupOpAt_def :
    (groupOpAt (n := n) (A := A)) = fun u a b ↦ theta (n := n) (fun i ↦ alpha i a u) b := (rfl)

/-- Evaluation rule for `ProtomodularAlgebra.groupOpAt`. -/
@[simp, grind =] theorem groupOpAt_apply (u a b : A) :
    groupOpAt (n := n) u a b = theta (n := n) (fun i ↦ alpha i a u) b := (rfl)

/-- `groupOpAt u a b` coincides with `malcevOp a u b`. -/
theorem groupOpAt_eq_malcevOp (u a b : A) :
    groupOpAt (n := n) u a b = malcevOp (n := n) a u b := (rfl)

/-- Basepoint `u` is a right identity for `groupOpAt u`. -/
theorem groupOpAt_base_right (u a : A) : groupOpAt (n := n) u a u = a := by
  rw [groupOpAt_apply, theta_alpha]

/-- Basepoint `u` is a left identity for `groupOpAt u`. -/
theorem groupOpAt_base_left (u b : A) : groupOpAt (n := n) u u b = b := by
  simp only [groupOpAt_apply, alpha_self, theta_const]

/-- Auxiliary right-division operation at basepoint `u : A`:
`divAt u a b = theta (fun i ↦ alpha i a b) u` (eq. (5.9)). -/
def divAt (u a b : A) : A :=
  theta (n := n) (fun i ↦ alpha i a b) u

/-- Definitional unfolding of `ProtomodularAlgebra.divAt`. -/
theorem divAt_def :
    (divAt (n := n) (A := A)) = fun u a b ↦ theta (n := n) (fun i ↦ alpha i a b) u := (rfl)

/-- Evaluation rule for `ProtomodularAlgebra.divAt`. -/
@[simp, grind =] theorem divAt_apply (u a b : A) :
    divAt (n := n) u a b = theta (n := n) (fun i ↦ alpha i a b) u := (rfl)

/-- `divAt u a b` coincides with `malcevOp a b u`. -/
theorem divAt_eq_malcevOp (u a b : A) :
    divAt (n := n) u a b = malcevOp (n := n) a b u := (rfl)

/-- Diagonal identity for `divAt u`: `divAt u a a = u`. -/
theorem divAt_self (u a : A) : divAt (n := n) u a a = u := by
  simp only [divAt_apply, alpha_self, theta_const]

/-- **Lemma 5.2**: For a right-cancellable protomodular algebra `A` and basepoint `u : A`,
`alpha i (groupOpAt u a c) (groupOpAt u b c) = alpha i a b`. -/
theorem alpha_groupOpAt_right (h : IsRightCancellable n A) (i : Fin n) (a b c u : A) :
    alpha i (groupOpAt (n := n) u a c) (groupOpAt (n := n) u b c) = alpha i a b := by
  calc alpha i (groupOpAt u a c) (groupOpAt u b c)
      = alpha i (theta (fun j ↦ alpha j a u) c) (theta (fun j ↦ alpha j b u) c) := (rfl)
    _ = alpha i (theta (fun j ↦ alpha j a u) u) (theta (fun j ↦ alpha j b u) u) :=
        (isRightCancellable_iff n A).mp h i _ _ c u
    _ = alpha i a b := by rw [theta_alpha, theta_alpha]

/-- Equation (5.10): in a right-cancellable protomodular algebra,
`alpha i (divAt u a b) u = alpha i a b`. -/
theorem alpha_divAt_base (h : IsRightCancellable n A) (i : Fin n) (a b u : A) :
    alpha i (divAt (n := n) u a b) u = alpha i a b := by
  calc alpha i (divAt u a b) u
      = alpha i (theta (fun j ↦ alpha j a b) u) (theta (const (n := n)) u) := by
          rw [divAt_apply, theta_const]
    _ = alpha i (theta (fun j ↦ alpha j a b) b) (theta (const (n := n)) b) :=
        (isRightCancellable_iff n A).mp h i _ _ u b
    _ = alpha i a b := by rw [theta_alpha, theta_const]

/-- Equation (5.11): `(a /_u b) ·_u b = a` in a right-cancellable protomodular algebra. -/
theorem divAt_mul_base_cancel (h : IsRightCancellable n A) (u a b : A) :
    groupOpAt (n := n) u (divAt (n := n) u a b) b = a := by
  calc groupOpAt (n := n) u (divAt (n := n) u a b) b
      = theta (n := n) (fun i ↦ alpha i (divAt (n := n) u a b) u) b := (rfl)
    _ = theta (n := n) (fun i ↦ alpha i a b) b :=
        congrArg (fun f ↦ theta (n := n) f b) (funext fun i ↦ alpha_divAt_base h i a b u)
    _ = a := theta_alpha a b

/-- Right-cancellation identity `(a ·_u b) /_u b = a` in a right-cancellable protomodular
algebra. -/
theorem mul_divAt_base_cancel (h : IsRightCancellable n A) (u a b : A) :
    divAt (n := n) u (groupOpAt (n := n) u a b) b = a := by
  calc divAt (n := n) u (groupOpAt (n := n) u a b) b
      = theta (n := n) (fun i ↦ alpha i (groupOpAt (n := n) u a b) b) u := by rw [divAt_apply]
    _ = theta (n := n) (fun i ↦ alpha i (groupOpAt (n := n) u a b)
          (groupOpAt (n := n) u u b)) u := by rw [groupOpAt_base_left (n := n) u b]
    _ = theta (n := n) (fun i ↦ alpha i a u) u :=
        congrArg (fun f ↦ theta (n := n) f u) (funext fun i ↦ alpha_groupOpAt_right h i a u b u)
    _ = a := theta_alpha a u

end BasepointOps

section Prop51

variable {n : ℕ} {A : Type*} [ProtomodularAlgebra n A]

@[instance_reducible]
private def divGroupProtomodular1 (h : IsRightCancellable n A) (u : A) :
    ProtomodularAlgebra 1 A where
  theta x y := groupOpAt (n := n) u (x 0) y
  alpha _ x y := divAt (n := n) u x y
  const _ := u
  alpha_self _ a := divAt_self u a
  theta_alpha a b := divAt_mul_base_cancel h u a b

private theorem isRightCancellable_divGroupProtomodular1 (h : IsRightCancellable n A) (u : A) :
    @IsRightCancellable 1 A (divGroupProtomodular1 h u) := by
  let _ : ProtomodularAlgebra 1 A := divGroupProtomodular1 h u
  rw [isRightCancellable_iff]
  intro i a a' b b'
  change divAt (n := n) u (groupOpAt u (a 0) b) (groupOpAt u (a' 0) b) =
    divAt (n := n) u (groupOpAt u (a 0) b') (groupOpAt u (a' 0) b')
  have hl : (fun j : Fin n ↦ alpha j (groupOpAt u (a 0) b) (groupOpAt u (a' 0) b)) =
      fun j : Fin n ↦ alpha j (a 0) (a' 0) :=
    funext fun j ↦ alpha_groupOpAt_right h j (a 0) (a' 0) b u
  have hr : (fun j : Fin n ↦ alpha j (groupOpAt u (a 0) b') (groupOpAt u (a' 0) b')) =
      fun j : Fin n ↦ alpha j (a 0) (a' 0) :=
    funext fun j ↦ alpha_groupOpAt_right h j (a 0) (a' 0) b' u
  simp only [divAt_apply, hl, hr]

private theorem exists_group_of_isRightCancellable (h : IsRightCancellable n A) (u : A) :
    ∃ inst : Group A,
      (∀ a b : A, groupOpAt (n := n) u a b = @Mul.mul A inst.toMul a b) ∧
      u = @One.one A inst.toOne ∧
      (∀ a b : A, divAt (n := n) u a b = @Div.div A inst.toDiv a b) ∧
      (∀ a : A, theta (n := n) (fun i ↦ alpha i u a) u = @Inv.inv A inst.toInv a) := by
  let P1 := divGroupProtomodular1 h u
  have h1 : @IsRightCancellable 1 A P1 ∧
      ∀ a : A, @theta 1 A P1 (fun _ ↦ a) (@const 1 A P1 0) = a :=
    ⟨isRightCancellable_divGroupProtomodular1 h u, fun a ↦ groupOpAt_base_right u a⟩
  obtain ⟨inst, hmul, hone⟩ := (@lemma3_5_tfae A P1).out 1 3 |>.mp h1
  let _ : Group A := inst
  have hdiv (a b : A) : divAt (n := n) u a b = a / b := by
    have hα : divAt (n := n) u a b = a * b⁻¹ := @alpha_eq_mul_inv_of_group A P1 inst hmul a b
    exact hα.trans (div_eq_mul_inv a b).symm
  refine ⟨inst, hmul, hone, hdiv, fun a ↦ ?_⟩
  calc theta (n := n) (fun i ↦ alpha i u a) u
      = divAt (n := n) u u a := (rfl)
    _ = u / a := hdiv u a
    _ = 1 / a := congrArg (· / a) hone
    _ = a⁻¹ := one_div a

/-- **Proposition 5.1**: On any right-cancellable protomodular algebra `A` with basepoint `u : A`,
`a * b = groupOpAt u a b`, `1 = u`, `a⁻¹ = theta (fun i ↦ alpha i u a) u`, and `a / b = divAt u a b`
define a `Group` structure on `A`. -/
@[instance_reducible]
def groupAt (h : IsRightCancellable n A) (u : A) : Group A where
  mul := groupOpAt (n := n) u
  one := u
  inv a := theta (n := n) (fun i ↦ alpha i u a) u
  div := divAt (n := n) u
  mul_assoc a b c := by
    obtain ⟨inst, hmul, _, _, _⟩ := exists_group_of_isRightCancellable h u
    change groupOpAt (n := n) u (groupOpAt (n := n) u a b) c =
      groupOpAt (n := n) u a (groupOpAt (n := n) u b c)
    rw [hmul, hmul, hmul, hmul]; exact inst.mul_assoc a b c
  one_mul a := by
    obtain ⟨inst, hmul, hone, _, _⟩ := exists_group_of_isRightCancellable h u
    change groupOpAt (n := n) u u a = a
    rw [hmul, hone]; exact inst.one_mul a
  mul_one a := by
    obtain ⟨inst, hmul, hone, _, _⟩ := exists_group_of_isRightCancellable h u
    change groupOpAt (n := n) u a u = a
    rw [hmul, hone]; exact inst.mul_one a
  inv_mul_cancel a := by
    obtain ⟨inst, hmul, hone, _, hinv⟩ := exists_group_of_isRightCancellable h u
    change groupOpAt (n := n) u (theta (n := n) (fun i ↦ alpha i u a) u) a = u
    rw [hmul, hinv, hone]; exact inst.inv_mul_cancel a
  div_eq_mul_inv a b := by
    obtain ⟨inst, hmul, _, hdiv, hinv⟩ := exists_group_of_isRightCancellable h u
    change divAt (n := n) u a b =
      groupOpAt (n := n) u a (theta (n := n) (fun i ↦ alpha i u b) u)
    rw [hdiv, hmul, hinv]; exact inst.div_eq_mul_inv a b

/-- Multiplication in `ProtomodularAlgebra.groupAt` is `groupOpAt u`. -/
@[simp] theorem groupAt_mul (h : IsRightCancellable n A) (u a b : A) :
    @HMul.hMul A A A (@instHMul A (groupAt h u).toMul) a b = groupOpAt (n := n) u a b := (rfl)

/-- Identity element in `ProtomodularAlgebra.groupAt` is `u`. -/
@[simp] theorem groupAt_one (h : IsRightCancellable n A) (u : A) :
    @One.one A (groupAt h u).toOne = u := (rfl)

/-- Inversion in `ProtomodularAlgebra.groupAt` is `theta (fun i ↦ alpha i u a) u` (eq. (5.4)). -/
@[simp] theorem groupAt_inv (h : IsRightCancellable n A) (u a : A) :
    @Inv.inv A (groupAt h u).toInv a = theta (n := n) (fun i ↦ alpha i u a) u := (rfl)

/-- Division in `ProtomodularAlgebra.groupAt` is `divAt u`. -/
@[simp] theorem groupAt_div (h : IsRightCancellable n A) (u a b : A) :
    @HDiv.hDiv A A A (@instHDiv A (groupAt h u).toDiv) a b = divAt (n := n) u a b := (rfl)

/-- Inversion in `groupAt h u` coincides with `divAt u u a`. -/
theorem groupAt_inv_eq_divAt (h : IsRightCancellable n A) (u a : A) :
    @Inv.inv A (groupAt h u).toInv a = divAt (n := n) u u a := (rfl)

/-- Equation (5.4) via (5.10): `alpha i (a⁻¹) u = alpha i u a` in `groupAt h u`. -/
theorem alpha_groupAt_inv (h : IsRightCancellable n A) (i : Fin n) (u a : A) :
    alpha i (@Inv.inv A (groupAt h u).toInv a) u = alpha i u a := by
  rw [groupAt_inv_eq_divAt]; exact alpha_divAt_base h i u a u

/-- Direct verification of left-inverse identity for eq. (5.4) from eq. (5.10). -/
theorem groupOpAt_inv_cancel_left (h : IsRightCancellable n A) (u a : A) :
    groupOpAt (n := n) u (theta (n := n) (fun i ↦ alpha i u a) u) a = u :=
  divAt_mul_base_cancel h u u a

/-- Right-inverse identity for eq. (5.4) in `groupAt h u`. -/
theorem groupOpAt_inv_cancel_right (h : IsRightCancellable n A) (u a : A) :
    groupOpAt (n := n) u a (theta (n := n) (fun i ↦ alpha i u a) u) = u := by
  let _ : Group A := groupAt h u
  change @Mul.mul A (groupAt h u).toMul a (@Inv.inv A (groupAt h u).toInv a) =
    @One.one A (groupAt h u).toOne
  exact _root_.mul_inv_cancel a

end Prop51

section Example53

private theorem fin1_const_eq {A : Type*} (x : Fin 1 → A) : x = fun _ : Fin 1 ↦ x 0 :=
  funext fun i ↦ congrArg x (Subsingleton.elim i 0)

/-- **Example 5.3** (`1`-ary multiplication): for `n = 1`, `groupOpAt u a b` simplifies to
`theta (fun _ ↦ alpha 0 a u) b`. -/
theorem groupOpAt_one_eq {A : Type*} [ProtomodularAlgebra 1 A] (u a b : A) :
    groupOpAt (n := 1) u a b = theta (n := 1) (fun _ ↦ alpha (0 : Fin 1) a u) b := by
  rw [groupOpAt_apply, fin1_const_eq (fun i ↦ alpha i a u)]

/-- **Example 5.3** (`1`-ary inversion): for `n = 1`, inversion in `groupAt h u` simplifies to
`theta (fun _ ↦ alpha 0 u a) u`. -/
theorem groupAt_inv_one_eq {A : Type*} [ProtomodularAlgebra 1 A]
    (h : IsRightCancellable 1 A) (u a : A) :
    @Inv.inv A (groupAt h u).toInv a = theta (n := 1) (fun _ ↦ alpha (0 : Fin 1) u a) u := by
  rw [groupAt_inv, fin1_const_eq (fun i ↦ alpha i u a)]

end Example53

section Corollary54

variable {n : ℕ} {A : Type*} [ProtomodularAlgebra n A]

/-- For any basepoint `u : A`, `malcevOp` coincides with the group Mal'cev operation of
`groupAt h u`. -/
theorem malcevOp_eq_groupMalcevOp (h : IsRightCancellable n A) (u a b c : A) :
    malcevOp (n := n) a b c = @groupMalcevOp A (groupAt h u) a b c := by
  let _ : Group A := groupAt h u
  calc malcevOp (n := n) a b c
      = theta (n := n) (fun i ↦ alpha i a b) c := by rw [malcevOp_def]
    _ = theta (n := n) (fun i ↦ alpha i (divAt (n := n) u a b) u) c :=
        congrArg (fun f ↦ theta (n := n) f c) (funext fun i ↦ (alpha_divAt_base h i a b u).symm)
    _ = groupOpAt (n := n) u (divAt (n := n) u a b) c := (groupOpAt_apply u _ c).symm
    _ = (a / b) * c := by
        change @HMul.hMul A A A (@instHMul A (groupAt h u).toMul)
          (@HDiv.hDiv A A A (@instHDiv A (groupAt h u).toDiv) a b) c = _
        rw [groupAt_div, groupAt_mul]
    _ = @groupMalcevOp A (groupAt h u) a b c := (groupMalcevOp_apply a b c).symm

/-- **Corollary 5.4**: On any right-cancellable protomodular algebra `A`, the canonical Mal'cev
operation `malcevOp` is associative (`IsAssocMalcev`). -/
theorem isAssocMalcev_malcevOp_of_isRightCancellable (h : IsRightCancellable n A) :
    IsAssocMalcev (malcevOp (n := n) (A := A)) := by
  rw [isAssocMalcev_iff]
  intro x t s y z
  have hgrp := @isAssocMalcev_groupMalcevOp A (groupAt h x)
  rw [isAssocMalcev_iff] at hgrp
  simpa only [malcevOp_eq_groupMalcevOp h x] using hgrp x t s y z

end Corollary54

end ProtomodularAlgebra

namespace LeftSemiloop

variable {A : Type*} [LeftSemiloop A]

/-- **Example 5.3** (left semi-loop multiplication): `groupOpAt u a b = (a / u) * b`. -/
theorem groupOpAt_eq (u a b : A) :
    ProtomodularAlgebra.groupOpAt (n := 1) u a b = (a / u) * b := by
  rw [ProtomodularAlgebra.groupOpAt_one_eq]; rfl

/-- **Example 5.3** (left semi-loop inversion): inversion at basepoint `u` is `(u / a) * u`. -/
theorem groupAt_inv_eq (h : ProtomodularAlgebra.IsRightCancellable 1 A) (u a : A) :
    @Inv.inv A (ProtomodularAlgebra.groupAt h u).toInv a = (u / a) * u := by
  rw [ProtomodularAlgebra.groupAt_inv_one_eq]; rfl

/-- **Example 5.3** (left semi-loop division): `divAt u a b = (a / b) * u`. -/
theorem divAt_eq (u a b : A) :
    ProtomodularAlgebra.divAt (n := 1) u a b = (a / b) * u := by
  rw [ProtomodularAlgebra.divAt_apply]
  change (fun i : Fin 1 ↦ (a / b : A)) 0 * u = (a / b) * u
  rfl

end LeftSemiloop

/-! ### 2. Theorem 5.5: Varietal Equivalence and Consociative Group Structure -/

namespace ProtomodularTerms

variable {L : Language.{u, v}}

/-- Canonical syntactic Mal'cev term
`θ(α₀(x, y), …, αₙ₋₁(x, y), z)` associated to `pt : ProtomodularTerms L`. -/
def malcevTerm (pt : ProtomodularTerms L) : L.Term (Fin 3) :=
  pt.theta.subst (Fin.snoc (fun i ↦ (pt.alpha i).subst ![Term.var 0, Term.var 1]) (Term.var 2))

/-- Definitional unfolding of `ProtomodularTerms.malcevTerm`. -/
theorem malcevTerm_def (pt : ProtomodularTerms L) :
    pt.malcevTerm = pt.theta.subst
      (Fin.snoc (fun i ↦ (pt.alpha i).subst ![Term.var 0, Term.var 1]) (Term.var 2)) := (rfl)

/-- Realization of `pt.malcevTerm` on `![x, y, z]` evaluates `θ(α₀(x, y), …, αₙ₋₁(x, y), z)`. -/
theorem realize_malcevTerm_eq (pt : ProtomodularTerms L) {M : Type w} [L.Structure M]
    (x y z : M) :
    pt.malcevTerm.realize ![x, y, z] =
      pt.theta.realize (Fin.snoc (fun i ↦ (pt.alpha i).realize ![x, y]) z) := by
  rw [malcevTerm_def, Term.realize_subst]
  congr 1; funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [Fin.snoc_last]; rfl
  · simp only [Fin.snoc_castSucc, Term.realize_subst]
    congr 1; funext k; fin_cases k <;> rfl

/-- Realization of `pt.malcevTerm` coincides with `ProtomodularAlgebra.malcevOp` whenever
`pt.HoldsIn M`. -/
theorem realize_malcevTerm (pt : ProtomodularTerms L) {M : Type w} [L.Structure M]
    (h : pt.HoldsIn M) (x y z : M) :
    pt.malcevTerm.realize ![x, y, z] =
      @ProtomodularAlgebra.malcevOp pt.arity M (pt.toProtomodularAlgebra M h) x y z := by
  let _ : ProtomodularAlgebra pt.arity M := pt.toProtomodularAlgebra M h
  rw [realize_malcevTerm_eq, ProtomodularAlgebra.malcevOp_def]
  simp only [toProtomodularAlgebra_theta, toProtomodularAlgebra_alpha]

end ProtomodularTerms

namespace ProtomodularAlgebra

section ConsociativeGroup

variable {n : ℕ} {A : Type*} [ProtomodularAlgebra n A]

/-- In a consociative protomodular algebra whose constants all equal `e`, `theta` factors as
`theta a y = theta (fun _ ↦ theta a e) y`. -/
theorem theta_eq_mul_of_isConsociative (hc : IsConsociative n A) (e : A)
    (he : ∀ i : Fin n, const (n := n) i = e) (a : Fin n → A) (y : A) :
    theta (n := n) a y = theta (n := n) (fun _ ↦ theta (n := n) a e) y := by
  have hconst : const (n := n) (A := A) = fun _ ↦ e := funext he
  calc theta (n := n) a y
      = theta (n := n) a (theta (n := n) const y) := by rw [theta_const]
    _ = theta (n := n) a (theta (n := n) (fun _ ↦ e) y) := by rw [hconst]
    _ = theta (n := n) (fun _ ↦ theta (n := n) a e) y :=
        (isConsociative_iff n A).mp hc a (fun _ ↦ e) y

/-- Group structure on a consociative protomodular algebra whose constants all equal `e`, with
`x * y = theta (fun _ ↦ x) y`, `1 = e`, and `x⁻¹ = theta (fun i ↦ alpha i e x) e`. -/
@[instance_reducible]
def groupOfConsociative (hc : IsConsociative n A) (e : A)
    (he : ∀ i : Fin n, const (n := n) i = e) : Group A where
  mul x y := theta (n := n) (fun _ ↦ x) y
  one := e
  inv x := theta (n := n) (fun i ↦ alpha i e x) e
  mul_assoc x y z := by
    change theta (n := n) (fun _ ↦ theta (n := n) (fun _ ↦ x) y) z =
      theta (n := n) (fun _ ↦ x) (theta (n := n) (fun _ ↦ y) z)
    exact ((isConsociative_iff n A).mp hc (fun _ ↦ x) (fun _ ↦ y) z).symm
  one_mul x := by
    have hconst : const (n := n) (A := A) = fun _ ↦ e := funext he
    change theta (n := n) (fun _ ↦ e) x = x
    rw [← hconst, theta_const]
  mul_one x := by
    have hconst : const (n := n) (A := A) = fun _ ↦ e := funext he
    change theta (n := n) (fun _ ↦ x) e = x
    conv_lhs => rw [← theta_alpha (n := n) x e]
    calc theta (n := n) (fun _ ↦ theta (n := n) (fun i ↦ alpha i x e) e) e
        = theta (n := n) (fun i ↦ alpha i x e) (theta (n := n) (fun _ ↦ e) e) :=
            ((isConsociative_iff n A).mp hc (fun i ↦ alpha i x e) (fun _ ↦ e) e).symm
      _ = theta (n := n) (fun i ↦ alpha i x e) (theta (n := n) const e) := by rw [← hconst]
      _ = theta (n := n) (fun i ↦ alpha i x e) e := by rw [theta_const]
      _ = x := theta_alpha x e
  inv_mul_cancel x := by
    change theta (n := n) (fun _ ↦ theta (n := n) (fun i ↦ alpha i e x) e) x = e
    rw [← theta_eq_mul_of_isConsociative hc e he (fun i ↦ alpha i e x) x, theta_alpha]

/-- Multiplication in `groupOfConsociative` is `theta (fun _ ↦ x) y`. -/
@[simp] theorem groupOfConsociative_mul (hc : IsConsociative n A) (e : A)
    (he : ∀ i : Fin n, const (n := n) i = e) (x y : A) :
    @HMul.hMul A A A (@instHMul A (groupOfConsociative hc e he).toMul) x y =
      theta (n := n) (fun _ ↦ x) y := (rfl)

/-- Identity element in `groupOfConsociative` is `e`. -/
@[simp] theorem groupOfConsociative_one (hc : IsConsociative n A) (e : A)
    (he : ∀ i : Fin n, const (n := n) i = e) :
    @One.one A (groupOfConsociative hc e he).toOne = e := (rfl)

/-- Inversion in `groupOfConsociative` is `theta (fun i ↦ alpha i e x) e`. -/
@[simp] theorem groupOfConsociative_inv (hc : IsConsociative n A) (e : A)
    (he : ∀ i : Fin n, const (n := n) i = e) (x : A) :
    @Inv.inv A (groupOfConsociative hc e he).toInv x =
      theta (n := n) (fun i ↦ alpha i e x) e := (rfl)

/-- `malcevOp` agrees with `groupMalcevOp` of `groupOfConsociative`. -/
theorem malcevOp_eq_groupMalcevOp_of_isConsociative (hc : IsConsociative n A) (e : A)
    (he : ∀ i : Fin n, const (n := n) i = e) (a b c : A) :
    malcevOp (n := n) a b c = @groupMalcevOp A (groupOfConsociative hc e he) a b c := by
  let _ : Group A := groupOfConsociative hc e he
  let q : A := theta (n := n) (fun i ↦ alpha i a b) e
  have hqb : q * b = a := by
    rw [groupOfConsociative_mul]
    exact (theta_eq_mul_of_isConsociative hc e he (fun i ↦ alpha i a b) b).symm.trans
      (theta_alpha a b)
  have hq_div : q = a / b := eq_div_of_mul_eq' hqb
  calc malcevOp (n := n) a b c
      = theta (n := n) (fun i ↦ alpha i a b) c := by rw [malcevOp_def]
    _ = theta (n := n) (fun _ ↦ q) c :=
        theta_eq_mul_of_isConsociative hc e he (fun i ↦ alpha i a b) c
    _ = q * c := (groupOfConsociative_mul hc e he q c).symm
    _ = (a / b) * c := by rw [hq_div]
    _ = @groupMalcevOp A (groupOfConsociative hc e he) a b c := (groupMalcevOp_apply a b c).symm

/-- For `1 ≤ n`, consociativity and equality of all constants `const i = const j` imply that
`malcevOp` is associative (`IsAssocMalcev`). -/
theorem isAssocMalcev_malcevOp_of_isConsociative_const_eq (hn : 1 ≤ n)
    (hc : IsConsociative n A) (he : ∀ i j : Fin n, const (n := n) (A := A) i = const j) :
    IsAssocMalcev (malcevOp (n := n) (A := A)) := by
  let e : A := const ⟨0, hn⟩
  have he' : ∀ i : Fin n, const (n := n) i = e := fun i ↦ he i ⟨0, hn⟩
  have hgrp := @isAssocMalcev_groupMalcevOp A (groupOfConsociative hc e he')
  have hfn : malcevOp (n := n) (A := A) =
      @groupMalcevOp A (groupOfConsociative hc e he') := by
    funext a b c; exact malcevOp_eq_groupMalcevOp_of_isConsociative hc e he' a b c
  exact hfn ▸ hgrp

end ConsociativeGroup

end ProtomodularAlgebra

/-- Equivalence between the verbatim associativity identity (5.12) for `pt : ProtomodularTerms L`
and `IsAssocMalcev` of the induced operation `ProtomodularAlgebra.malcevOp`. -/
theorem eq512_iff_isAssocMalcev_malcevOp {L : Language.{u, v}} (pt : ProtomodularTerms L)
    (M : Type w) [L.Structure M] (h : pt.HoldsIn M) :
    (∀ a b c d s : M,
      pt.theta.realize (Fin.snoc (fun i ↦ (pt.alpha i).realize ![a, b])
        (pt.theta.realize (Fin.snoc (fun i ↦ (pt.alpha i).realize ![c, d]) s))) =
      pt.theta.realize (Fin.snoc (fun i ↦ (pt.alpha i).realize
        ![pt.theta.realize (Fin.snoc (fun j ↦ (pt.alpha j).realize ![a, b]) c), d]) s)) ↔
      @IsAssocMalcev M
        (@ProtomodularAlgebra.malcevOp pt.arity M (pt.toProtomodularAlgebra M h)) := by
  let _ : ProtomodularAlgebra pt.arity M := pt.toProtomodularAlgebra M h
  rw [isAssocMalcev_iff]
  simp only [ProtomodularAlgebra.malcevOp_def, ProtomodularTerms.toProtomodularAlgebra_theta,
    ProtomodularTerms.toProtomodularAlgebra_alpha]

private theorem realize_gt_alpha {L : Language.{u, v}} (gt : GroupTerms L) {M : Type w}
    [L.Structure M] (i : Fin gt.toProtomodularTerms.arity) (a b : M) :
    (gt.toProtomodularTerms.alpha i).realize ![a, b] =
      gt.mul.realize ![a, gt.inv.realize ![b] ] := by
  change (gt.mul.subst ![Term.var 0, gt.inv.subst ![Term.var 1] ]).realize ![a, b] = _
  rw [Term.realize_subst]
  congr 1; funext j; fin_cases j
  · rfl
  · change (gt.inv.subst ![Term.var 1]).realize ![a, b] = gt.inv.realize ![b]
    rw [Term.realize_subst]; congr 1; funext k; fin_cases k; rfl

private theorem realize_gt_theta {L : Language.{u, v}} (gt : GroupTerms L) {M : Type w}
    [L.Structure M] (a : Fin gt.toProtomodularTerms.arity → M) (b : M) :
    gt.toProtomodularTerms.theta.realize (Fin.snoc a b) =
      gt.mul.realize ![a ⟨0, Nat.zero_lt_one⟩, b] := by
  change gt.mul.realize (Fin.snoc a b) = _
  congr 1; funext j; fin_cases j <;> rfl

/-- **Theorem 5.5**: For any variety `V` over a first-order language `L`, the following are
equivalent:
- `(i)` `V` contains a group term (`HasGroupTerm V`);
- `(ii)` `V` admits protomodular terms of arity `≥ 1` making all `V`-models right-cancellable;
- `(iii)` `V` admits consociative protomodular terms of arity `≥ 1` with equal constants;
- `(iv)` `V` admits protomodular terms of arity `≥ 1` whose induced Mal'cev operation is
  associative (satisfying identity (5.12)). -/
theorem theorem5_5_tfae {L : Language.{u, v}} (V : L.Variety) :
    List.TFAE
      [ HasGroupTerm V,
        ∃ pt : ProtomodularTerms L, 1 ≤ pt.arity ∧
          ∃ hpt : Variety.HoldsProtomodularTerms V pt,
            ∀ (M : Type u) [L.Structure M] (hM : V.Models M),
              @ProtomodularAlgebra.IsRightCancellable pt.arity M
                (pt.toProtomodularAlgebra M (hpt.holdsIn M hM)),
        ∃ pt : ProtomodularTerms L, 1 ≤ pt.arity ∧
          ∃ hpt : Variety.HoldsProtomodularTerms V pt,
            (∀ (M : Type u) [L.Structure M] (hM : V.Models M),
              @ProtomodularAlgebra.IsConsociative pt.arity M
                (pt.toProtomodularAlgebra M (hpt.holdsIn M hM))) ∧
            ∀ (M : Type u) [L.Structure M], V.Models M → ∀ (i j : Fin pt.arity),
              (pt.const i).realize (Empty.elim : Empty → M) =
                (pt.const j).realize (Empty.elim : Empty → M),
        ∃ pt : ProtomodularTerms L, 1 ≤ pt.arity ∧
          ∃ hpt : Variety.HoldsProtomodularTerms V pt,
            ∀ (M : Type u) [L.Structure M] (hM : V.Models M),
              @IsAssocMalcev M (@ProtomodularAlgebra.malcevOp pt.arity M
                (pt.toProtomodularAlgebra M (hpt.holdsIn M hM))) ] := by
  tfae_have 1 → 2 := by
    intro h
    obtain ⟨gt, hgt⟩ := (hasGroupTerm_iff V).mp h
    have hpt := holdsProtomodularTerms_toProtomodularTerms hgt
    refine ⟨gt.toProtomodularTerms, le_refl 1, hpt, fun M _ hM ↦ ?_⟩
    have hgtM := (Variety.holdsGroupTerms_iff V gt).mp hgt M hM
    let _ : Group M := gt.toGroup M hgtM
    let PM := gt.toProtomodularTerms.toProtomodularAlgebra M (hpt.holdsIn M hM)
    refine (@ProtomodularAlgebra.isRightCancellable_iff
      gt.toProtomodularTerms.arity M PM).mpr fun i a a' b b' ↦ ?_
    have hα (x y : M) : @ProtomodularAlgebra.alpha _ M PM i x y = x * y⁻¹ := by
      rw [ProtomodularTerms.toProtomodularAlgebra_alpha, realize_gt_alpha,
        ← GroupTerms.toGroup_inv gt M hgtM, ← GroupTerms.toGroup_mul gt M hgtM]
    have hθ (x : Fin gt.toProtomodularTerms.arity → M) (y : M) :
        @ProtomodularAlgebra.theta _ M PM x y = x ⟨0, Nat.zero_lt_one⟩ * y := by
      rw [ProtomodularTerms.toProtomodularAlgebra_theta, realize_gt_theta,
        ← GroupTerms.toGroup_mul gt M hgtM]
    rw [hα, hα, hθ, hθ, hθ, hθ]
    simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  tfae_have 2 → 4 := by
    rintro ⟨pt, hn, hpt, hrc⟩
    exact ⟨pt, hn, hpt, fun M _ hM ↦
      @ProtomodularAlgebra.isAssocMalcev_malcevOp_of_isRightCancellable pt.arity M
        (pt.toProtomodularAlgebra M (hpt.holdsIn M hM)) (hrc M hM)⟩
  tfae_have 1 → 3 := by
    intro h
    obtain ⟨gt, hgt⟩ := (hasGroupTerm_iff V).mp h
    have hpt := holdsProtomodularTerms_toProtomodularTerms hgt
    refine ⟨gt.toProtomodularTerms, le_refl 1, hpt, ⟨fun M _ hM ↦ ?_, fun M _ _ i j ↦ ?_⟩⟩
    · have hgtM := (Variety.holdsGroupTerms_iff V gt).mp hgt M hM
      let _ : Group M := gt.toGroup M hgtM
      let PM := gt.toProtomodularTerms.toProtomodularAlgebra M (hpt.holdsIn M hM)
      refine (@ProtomodularAlgebra.isConsociative_iff
        gt.toProtomodularTerms.arity M PM).mpr fun a b c ↦ ?_
      have hθ (x : Fin gt.toProtomodularTerms.arity → M) (y : M) :
          @ProtomodularAlgebra.theta _ M PM x y = x ⟨0, Nat.zero_lt_one⟩ * y := by
        rw [ProtomodularTerms.toProtomodularAlgebra_theta, realize_gt_theta,
          ← GroupTerms.toGroup_mul gt M hgtM]
      simp only [hθ]; exact (mul_assoc _ _ _).symm
    · rfl
  tfae_have 3 → 4 := by
    rintro ⟨pt, hn, hpt, hcons, hconst⟩
    refine ⟨pt, hn, hpt, fun M _ hM ↦ ?_⟩
    exact @ProtomodularAlgebra.isAssocMalcev_malcevOp_of_isConsociative_const_eq pt.arity M
      (pt.toProtomodularAlgebra M (hpt.holdsIn M hM)) hn (hcons M hM)
      fun i j ↦ by simpa only [ProtomodularTerms.toProtomodularAlgebra_const] using hconst M hM i j
  tfae_have 4 → 1 := by
    rintro ⟨pt, hn, hpt, hassoc⟩
    refine (hasGroupTerm_iff_nonempty_closedTerm_and_assocMalcevTerm V).mpr
      ⟨⟨pt.const ⟨0, hn⟩⟩, (Variety.hasAssocMalcevTerm_iff V).mpr
        ⟨pt.malcevTerm, (isAssocMalcevTerm_iff V pt.malcevTerm).mpr ⟨?_, ?_⟩⟩⟩
    · rw [isMalcevTerm_iff]
      intro M _ hM
      let PM := pt.toProtomodularAlgebra M (hpt.holdsIn M hM)
      have hfun : (fun x y z : M ↦ pt.malcevTerm.realize ![x, y, z]) =
          @ProtomodularAlgebra.malcevOp pt.arity M PM := by
        funext x y z; exact pt.realize_malcevTerm (hpt.holdsIn M hM) x y z
      exact hfun ▸ @ProtomodularAlgebra.isMalcevOperation_malcevOp pt.arity M PM
    · intro M _ hM
      let PM := pt.toProtomodularAlgebra M (hpt.holdsIn M hM)
      have hfun : (fun x y z : M ↦ pt.malcevTerm.realize ![x, y, z]) =
          @ProtomodularAlgebra.malcevOp pt.arity M PM := by
        funext x y z; exact pt.realize_malcevTerm (hpt.holdsIn M hM) x y z
      exact hfun ▸ hassoc M hM
  tfae_finish

/-! ### 3. Arity-`0` Boundary Witness and Remark 5.6 -/

/-- The trivial variety over `Language.empty` axiomatized by `x ≈ y`. -/
def trivialEmptyVariety : Language.empty.Variety :=
  ⟨{⟨2, Term.var 0, Term.var 1⟩}⟩

/-- Definitional unfolding of `trivialEmptyVariety`. -/
theorem trivialEmptyVariety_def :
    trivialEmptyVariety = ⟨{⟨2, Term.var 0, Term.var 1⟩}⟩ := (rfl)

/-- Canonical arity-`0` protomodular terms over `Language.empty` with `theta = Term.var 0`. -/
def emptyProtomodularTerms0 : ProtomodularTerms Language.empty where
  arity := 0
  const := Fin.elim0
  alpha := Fin.elim0
  theta := Term.var 0

/-- Definitional unfolding of `emptyProtomodularTerms0`. -/
theorem emptyProtomodularTerms0_def :
    emptyProtomodularTerms0 = ⟨0, Fin.elim0, Fin.elim0, Term.var 0⟩ := (rfl)

/-- Arity of `emptyProtomodularTerms0` is `0`. -/
@[simp] theorem emptyProtomodularTerms0_arity : emptyProtomodularTerms0.arity = 0 := (rfl)

private theorem subsingleton_of_models_trivialEmptyVariety {M : Type u}
    [Language.empty.Structure M] (hM : trivialEmptyVariety.Models M) : Subsingleton M := by
  rw [FirstOrder.Language.Variety.models_iff, trivialEmptyVariety_def] at hM
  refine ⟨fun a b ↦ hM ⟨2, Term.var 0, Term.var 1⟩ (Set.mem_singleton _) ![a, b]⟩

/-- Boundary witness for Theorem 5.5 showing `1 ≤ pt.arity` is necessary: in
`trivialEmptyVariety`, the arity-`0` terms `emptyProtomodularTerms0` hold and satisfy all of
right-cancellability, consociativity, vacuous constant equality, and associative Mal'cev
identity (5.12), yet `trivialEmptyVariety` has no group term since `Language.empty` has no
closed terms. -/
theorem exists_arityZero_protomodular_not_hasGroupTerm :
    ∃ (V : Language.empty.Variety) (pt : ProtomodularTerms Language.empty)
      (hpt : Variety.HoldsProtomodularTerms V pt),
      pt.arity = 0 ∧
      (∀ (M : Type) [Language.empty.Structure M] (hM : V.Models M),
        @ProtomodularAlgebra.IsRightCancellable pt.arity M
          (pt.toProtomodularAlgebra M (hpt.holdsIn M hM))) ∧
      (∀ (M : Type) [Language.empty.Structure M] (hM : V.Models M),
        @ProtomodularAlgebra.IsConsociative pt.arity M
          (pt.toProtomodularAlgebra M (hpt.holdsIn M hM))) ∧
      (∀ (M : Type) [Language.empty.Structure M], V.Models M → ∀ (i j : Fin pt.arity),
        (pt.const i).realize (Empty.elim : Empty → M) =
          (pt.const j).realize (Empty.elim : Empty → M)) ∧
      (∀ (M : Type) [Language.empty.Structure M] (hM : V.Models M),
        @IsAssocMalcev M (@ProtomodularAlgebra.malcevOp pt.arity M
          (pt.toProtomodularAlgebra M (hpt.holdsIn M hM)))) ∧
      ¬ HasGroupTerm V := by
  have hpt : Variety.HoldsProtomodularTerms trivialEmptyVariety emptyProtomodularTerms0 :=
    (Variety.holdsProtomodularTerms_iff _ _).mpr fun M _ hM ↦ by
      let _ := subsingleton_of_models_trivialEmptyVariety hM
      exact ProtomodularTerms.HoldsIn.of_subsingleton emptyProtomodularTerms0 M
  refine ⟨trivialEmptyVariety, emptyProtomodularTerms0, hpt, rfl,
    fun M _ _ i ↦ Fin.elim0 i, fun M _ hM ↦ ?_, fun M _ _ i ↦ Fin.elim0 i,
    fun M _ hM ↦ ?_, fun hgt ↦ ?_⟩
  · let _ := subsingleton_of_models_trivialEmptyVariety hM
    let _ := emptyProtomodularTerms0.toProtomodularAlgebra M (hpt.holdsIn M hM)
    rw [ProtomodularAlgebra.isConsociative_iff, isConsociativeOp_iff]
    intro _ _ _; exact Subsingleton.elim _ _
  · let _ := subsingleton_of_models_trivialEmptyVariety hM
    let _ := emptyProtomodularTerms0.toProtomodularAlgebra M (hpt.holdsIn M hM)
    rw [isAssocMalcev_iff]
    intro _ _ _ _ _; exact Subsingleton.elim _ _
  · obtain ⟨gt, _⟩ := (hasGroupTerm_iff trivialEmptyVariety).mp hgt
    exact isEmpty_empty_term_empty.false gt.const

/-- **Remark 5.6 (first part)**: Consociativity does not imply right-cancellability for
individual protomodular algebras, as witnessed by `ProtomodularAlgebra.ofBooleanAlgebra Bool`. -/
theorem exists_isConsociative_not_isRightCancellable :
    ∃ (n : ℕ) (A : Type) (inst : ProtomodularAlgebra n A),
      @ProtomodularAlgebra.IsConsociative n A inst ∧
        ¬ @ProtomodularAlgebra.IsRightCancellable n A inst :=
  ⟨2, Bool, ProtomodularAlgebra.ofBooleanAlgebra Bool,
    ProtomodularAlgebra.isConsociative_ofBooleanAlgebra Bool,
    BooleanAlgebra.not_ofBooleanAlgebra_isRightCancellable Bool⟩

/-- **Remark 5.6 (second part)**: Right-cancellability does not imply consociativity for
individual protomodular algebras, as witnessed by `Ex32Semiloop`. -/
theorem exists_isRightCancellable_not_isConsociative :
    ∃ (n : ℕ) (A : Type) (inst : ProtomodularAlgebra n A),
      @ProtomodularAlgebra.IsRightCancellable n A inst ∧
        ¬ @ProtomodularAlgebra.IsConsociative n A inst :=
  ⟨1, Ex32Semiloop, LeftSemiloop.toProtomodularAlgebra,
    Ex32Semiloop.isRightCancellable, Ex32Semiloop.not_isConsociative⟩

end Papers.arxiv_2103_00278
