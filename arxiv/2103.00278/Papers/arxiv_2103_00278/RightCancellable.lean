module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili,
   "Right-cancellable protomodular algebras", arXiv:2103.00278 (v1),
   https://arxiv.org/abs/2103.00278. Original paper copyright (c) 2021 Dali Zangurashvili,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2103_00278.Defs
public import Papers.arxiv_2103_00278.HigherAssoc

import Mathlib.Tactic.TFAE

/-!
# Right-Cancellable Protomodular Algebras

Formalization of Section 3 of Dali Zangurashvili, *Right-cancellable protomodular algebras*
(`arXiv:2103.00278v1`):

- **Example 3.2**: Groups are right-cancellable (`ProtomodularAlgebra.isRightCancellable_ofGroup`);
  the 3-element left semi-loop `Ex32Semiloop` on `Fin 3` is right-cancellable yet neither a group
  nor consociative; `Loop.CommLoop6` yields a left semi-loop that is not right-cancellable.
- **Example 3.3**: The 2-element right-cancellable non-strict `2`-ary protomodular algebra
  `Ex33Alg` on `Fin 2`.
- **Example 3.4**: The 4-element right-cancellable `3`-ary protomodular algebra `Ex34Alg` on
  `Fin 4`, with `@[simp]` evaluation lemmas for downstream translation-group computations.
- **Lemma 3.5 & Propositions 3.6–3.7**: Characterization of groups among right-cancellable `1`-ary
  protomodular algebras (`ProtomodularAlgebra.lemma3_5_tfae`,
  `ProtomodularAlgebra.alpha_eq_mul_inv_of_group`), every right-cancellable loop is a group
  (`loop_isGroup_of_isRightCancellable`, `loopGroupOfIsRightCancellable`), and every finite
  right-cancellable `1`-ary protomodular algebra is strict / a left semi-loop
  (`ProtomodularAlgebra.isStrict_of_finite_isRightCancellable`).
- **Remarks 3.8–3.9**: Non-trivial Boolean algebras are right-cancellable under symmetric
  difference (`BooleanAlgebra.ofBooleanAlgebraGroup_isRightCancellable`) but not under the
  `2`-ary lattice terms (`BooleanAlgebra.not_ofBooleanAlgebra_isRightCancellable`), and similarly
  for non-trivial generalized Boolean algebras, Heyting semi-lattices, and generalized Heyting
  algebras.
- **Lemma 3.10 & Remark 3.11**: One-sided cancellation conditions `IsRightCancellableLeft` and
  `IsRightCancellableRight`, equivalence of (i) and (ii) under `1`-associativity or
  consociativity, and the Moufang counterexample `Loop.OctonionUnitLoop` satisfying both
  one-sided conditions while failing right-cancellability.

## Main declarations

- `ProtomodularAlgebra.isRightCancellable_ofGroup`, `Ex32Semiloop`,
  `not_isRightCancellable_commLoop6`, `Ex33Alg`, `Ex34Alg`.
- `ProtomodularAlgebra.alpha_eq_mul_inv_of_group`, `ProtomodularAlgebra.lemma3_5_tfae`,
  `loop_isGroup_of_isRightCancellable`, `loopGroupOfIsRightCancellable`,
  `ProtomodularAlgebra.isStrict_of_finite_isRightCancellable`.
- `BooleanAlgebra.ofBooleanAlgebraGroup_isRightCancellable`,
  `BooleanAlgebra.not_ofBooleanAlgebra_isRightCancellable`,
  `GeneralizedBooleanAlgebra.not_ofGeneralizedBooleanAlgebra_isRightCancellable`,
  `HeytingSemilattice.not_ofHeytingSemilattice_isRightCancellable`,
  `GeneralizedHeytingAlgebra.not_ofHeytingSemilattice_isRightCancellable`.
- `ProtomodularAlgebra.IsRightCancellableLeft`, `ProtomodularAlgebra.IsRightCancellableRight`,
  `ProtomodularAlgebra.isRightCancellable_iff_left_of_isOneAssoc`,
  `ProtomodularAlgebra.isRightCancellable_iff_left_of_isConsociative`,
  `Loop.HasLeftInverseProperty.isRightCancellableLeft_ofLoop`,
  `exists_isRightCancellableLeft_and_right_not_isRightCancellable`.

## Source correspondence

`arXiv:2103.00278v1`, Section 3 (Examples 3.2–3.4, Lemma 3.5, Propositions 3.6–3.7,
Remarks 3.8–3.9, Lemma 3.10, Remark 3.11).

## Formalization notes

In Example 3.4 of `arXiv:2103.00278v1`, the definition of the subset $t_2$ prints
"$a_1 > 1$ and either $a_2 \le 1$ or $a_2 \le 1$", repeating $a_2 \le 1$ in place of
$a_3 \le 1$. With the intended partition condition $a_1 > 1 \land (a_2 \le 1 \lor a_3 \le 1)$,
the four blocks $t_0, t_1, t_2, t_3$ partition $\{0, 1, 2, 3\}^3$ and verify all axioms of a
right-cancellable $\mathbb{V}_3$-algebra (`Ex34Alg`).
-/

public section

namespace Papers.arxiv_2103_00278

attribute [local simp, local grind =] ProtomodularAlgebra.alpha_self
attribute [local simp] ProtomodularAlgebra.theta_alpha
attribute [local simp, local grind =] LeftSemiloop.div_self LeftSemiloop.div_mul_cancel
attribute [local simp, local grind =] RightSemiloop.ldiv_self RightSemiloop.mul_ldiv_cancel
/-! ### 1. Example 3.2: Groups, `Ex32Semiloop`, and Non-Right-Cancellable Left Semi-Loops -/

namespace ProtomodularAlgebra

/-- Every group considered as a `1`-ary protomodular algebra is right-cancellable. -/
theorem isRightCancellable_ofGroup (G : Type*) [Group G] :
    @IsRightCancellable 1 G (ofGroup G) := by
  let _ : ProtomodularAlgebra 1 G := ofGroup G
  rw [isRightCancellable_iff]
  intro i a a' b b'
  simp only [ofGroup_alpha, ofGroup_theta, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

end ProtomodularAlgebra

/-- The 3-element left semi-loop on `Fin 3` from Example 3.2, with `a * b = a / b = b - a`
(mod 3) and unit `0`. -/
@[ext] structure Ex32Semiloop where
  /-- Underlying element in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace Ex32Semiloop

/-- Equivalence between `Ex32Semiloop` and `Fin 3`. -/
@[expose] def equivFin3 : Ex32Semiloop ≃ Fin 3 :=
  ⟨Ex32Semiloop.val, Ex32Semiloop.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Fintype` instance on `Ex32Semiloop`. -/
instance instFintype : Fintype Ex32Semiloop := Fintype.ofEquiv (Fin 3) equivFin3.symm

/-- `LeftSemiloop` structure on `Ex32Semiloop` with `a * b = a / b = b - a` (mod 3). -/
instance instLeftSemiloop : LeftSemiloop Ex32Semiloop where
  mul a b := ⟨b.val - a.val⟩
  div a b := ⟨b.val - a.val⟩
  one := ⟨0⟩
  div_self a := Ex32Semiloop.ext ((by decide : ∀ x : Fin 3, x - x = 0) a.val)
  div_mul_cancel a b := Ex32Semiloop.ext ((by decide : ∀ x y : Fin 3, y - (y - x) = x) a.val b.val)
  mul_div_cancel a b := Ex32Semiloop.ext ((by decide : ∀ x y : Fin 3, y - (y - x) = x) a.val b.val)

/-- Evaluation of `1 : Ex32Semiloop`. -/
@[simp] theorem val_one : (1 : Ex32Semiloop).val = 0 := rfl

/-- Evaluation of multiplication on `Ex32Semiloop`. -/
@[simp] theorem val_mul (a b : Ex32Semiloop) : (a * b).val = b.val - a.val := rfl

/-- Evaluation of division on `Ex32Semiloop`. -/
@[simp] theorem val_div (a b : Ex32Semiloop) : (a / b).val = b.val - a.val := rfl

/-- Evaluation of `theta` on `Ex32Semiloop`. -/
@[simp] theorem val_theta (a : Fin 1 → Ex32Semiloop) (b : Ex32Semiloop) :
    (ProtomodularAlgebra.theta a b).val = b.val - (a 0).val := rfl

/-- Evaluation of `alpha` on `Ex32Semiloop`. -/
@[simp] theorem val_alpha (i : Fin 1) (a b : Ex32Semiloop) :
    (ProtomodularAlgebra.alpha i a b).val = b.val - a.val := rfl

/-- Evaluation of `const` on `Ex32Semiloop`. -/
@[simp] theorem val_const (i : Fin 1) :
    (ProtomodularAlgebra.const (n := 1) (A := Ex32Semiloop) i).val = 0 := rfl

/-- `Ex32Semiloop` is right-cancellable. -/
theorem isRightCancellable : ProtomodularAlgebra.IsRightCancellable 1 Ex32Semiloop := by
  rw [ProtomodularAlgebra.isRightCancellable_iff]
  intro i a a' b b'
  apply Ex32Semiloop.ext
  exact (by decide : ∀ x y z w : Fin 3, (z - y) - (z - x) = (w - y) - (w - x))
    (a 0).val (a' 0).val b.val b'.val

/-- `Ex32Semiloop` is not associative. -/
theorem not_mul_assoc : ¬ ∀ a b c : Ex32Semiloop, (a * b) * c = a * (b * c) := by
  intro h; have h101 := congrArg Ex32Semiloop.val (h ⟨1⟩ ⟨0⟩ ⟨1⟩)
  simp only [val_mul] at h101; revert h101; decide

/-- `1` is not a right identity in `Ex32Semiloop`, so `Ex32Semiloop` is not a group. -/
theorem exists_mul_one_ne : ∃ a : Ex32Semiloop, a * 1 ≠ a :=
  ⟨⟨1⟩, by intro h; have hv := congrArg Ex32Semiloop.val h; revert hv; decide⟩

/-- `Ex32Semiloop` is not consociative (`2`-associative). -/
theorem not_isConsociative : ¬ ProtomodularAlgebra.IsConsociative 1 Ex32Semiloop := by
  rw [ProtomodularAlgebra.isConsociative_iff, isConsociativeOp_iff]
  intro h; have h100 := congrArg Ex32Semiloop.val (h (fun _ ↦ ⟨1⟩) (fun _ ↦ ⟨0⟩) ⟨0⟩)
  simp only [val_theta] at h100; revert h100; decide

end Ex32Semiloop

/-- Existence of a right-cancellable left semi-loop that is neither associative nor consociative. -/
theorem exists_leftSemiloop_isRightCancellable_not_group :
    ∃ (A : Type) (_ : LeftSemiloop A),
      ProtomodularAlgebra.IsRightCancellable 1 A ∧
      (¬ ∀ a b c : A, (a * b) * c = a * (b * c)) ∧
      ¬ ProtomodularAlgebra.IsConsociative 1 A :=
  ⟨Ex32Semiloop, Ex32Semiloop.instLeftSemiloop, Ex32Semiloop.isRightCancellable,
    Ex32Semiloop.not_mul_assoc, Ex32Semiloop.not_isConsociative⟩

/-- Transpose 3-element right semi-loop on `Fin 3` with `a * b = ldiv a b = a - b` (mod 3)
and right unit `0`, witnessing a non-associative right-cancellable `RightSemiloop`. -/
@[ext] structure Ex32RightSemiloop where
  /-- Underlying element in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace Ex32RightSemiloop

/-- `RightSemiloop` structure on `Ex32RightSemiloop` with `a * b = ldiv a b = a - b` (mod 3). -/
instance instRightSemiloop : RightSemiloop Ex32RightSemiloop where
  mul a b := ⟨a.val - b.val⟩
  ldiv a b := ⟨a.val - b.val⟩
  one := ⟨0⟩
  ldiv_self a := Ex32RightSemiloop.ext ((by decide : ∀ x : Fin 3, x - x = 0) a.val)
  mul_ldiv_cancel a b :=
    Ex32RightSemiloop.ext ((by decide : ∀ x y : Fin 3, y - (y - x) = x) a.val b.val)
  ldiv_mul_cancel a b :=
    Ex32RightSemiloop.ext ((by decide : ∀ x y : Fin 3, y - (y - x) = x) a.val b.val)

/-- Evaluation of `1 : Ex32RightSemiloop`. -/
@[simp] theorem val_one : (1 : Ex32RightSemiloop).val = 0 := rfl

/-- Evaluation of multiplication on `Ex32RightSemiloop`. -/
@[simp] theorem val_mul (a b : Ex32RightSemiloop) : (a * b).val = a.val - b.val := rfl

/-- Evaluation of left division on `Ex32RightSemiloop`. -/
@[simp] theorem val_ldiv (a b : Ex32RightSemiloop) :
    (RightSemiloop.ldiv a b).val = a.val - b.val := rfl

/-- `Ex32RightSemiloop` is right-cancellable. -/
theorem isRightCancellable : ProtomodularAlgebra.IsRightCancellable 1 Ex32RightSemiloop := by
  rw [ProtomodularAlgebra.isRightCancellable_iff]
  intro _ a a' b b'
  apply Ex32RightSemiloop.ext
  exact (by decide : ∀ x y z w : Fin 3, (z - y) - (z - x) = (w - y) - (w - x))
    (a 0).val (a' 0).val b.val b'.val

/-- `Ex32RightSemiloop` is not associative. -/
theorem not_mul_assoc : ¬ ∀ a b c : Ex32RightSemiloop, (a * b) * c = a * (b * c) := by
  intro h; have h101 := congrArg Ex32RightSemiloop.val (h ⟨1⟩ ⟨0⟩ ⟨1⟩)
  simp only [val_mul] at h101; revert h101; decide

end Ex32RightSemiloop

/-- The 6-element commutative loop `Loop.CommLoop6` is not right-cancellable. -/
theorem not_isRightCancellable_commLoop6 :
    ¬ @ProtomodularAlgebra.IsRightCancellable 1 Loop.CommLoop6
      (ProtomodularAlgebra.ofLoop Loop.CommLoop6) := by
  let _ : ProtomodularAlgebra 1 Loop.CommLoop6 := ProtomodularAlgebra.ofLoop Loop.CommLoop6
  rw [ProtomodularAlgebra.isRightCancellable_iff]
  intro h
  have h0 := congrArg Loop.CommLoop6.val (h 0 (fun _ ↦ ⟨1⟩) (fun _ ↦ ⟨2⟩) ⟨0⟩ ⟨3⟩)
  simp only [ProtomodularAlgebra.ofLoop_alpha, ProtomodularAlgebra.ofLoop_theta] at h0
  change Loop.CommLoop6.divVal (Loop.CommLoop6.mulVal 2 0) (Loop.CommLoop6.mulVal 1 0) =
    Loop.CommLoop6.divVal (Loop.CommLoop6.mulVal 2 3) (Loop.CommLoop6.mulVal 1 3) at h0
  revert h0; decide

/-- Not every left semi-loop is right-cancellable. -/
theorem exists_leftSemiloop_not_isRightCancellable :
    ∃ (A : Type) (_ : LeftSemiloop A), ¬ ProtomodularAlgebra.IsRightCancellable 1 A := by
  refine ⟨Loop.CommLoop6, LeftSemiloop.ofLoop Loop.CommLoop6, fun h ↦ ?_⟩
  apply not_isRightCancellable_commLoop6
  let _ : ProtomodularAlgebra 1 Loop.CommLoop6 := ProtomodularAlgebra.ofLoop Loop.CommLoop6
  rw [ProtomodularAlgebra.isRightCancellable_iff]
  intro i a a' b b'
  have hi := (@ProtomodularAlgebra.isRightCancellable_iff 1 Loop.CommLoop6
    (@LeftSemiloop.toProtomodularAlgebra Loop.CommLoop6 (LeftSemiloop.ofLoop Loop.CommLoop6))).mp
    h i a a' b b'
  simpa only [LeftSemiloop.toProtomodularAlgebra_alpha, LeftSemiloop.toProtomodularAlgebra_theta,
    LeftSemiloop.ofLoop_div, LeftSemiloop.ofLoop_mul, ProtomodularAlgebra.ofLoop_alpha,
    ProtomodularAlgebra.ofLoop_theta] using hi

/-! ### 2. Example 3.3: A Right-Cancellable Non-Strict `2`-Ary Algebra on `Fin 2` -/

/-- The 2-element right-cancellable `2`-ary protomodular algebra from Example 3.3. -/
@[ext] structure Ex33Alg where
  /-- Underlying element in `Fin 2`. -/
  val : Fin 2
  deriving DecidableEq

namespace Ex33Alg

/-- `ProtomodularAlgebra 2` instance on `Ex33Alg`. -/
instance instProtomodularAlgebra : ProtomodularAlgebra 2 Ex33Alg where
  theta a b := ⟨if (a 0).val = (a 1).val then 1 - b.val else b.val⟩
  alpha i a b := ⟨if i = 0 then 0 else if a.val = b.val then 1 else 0⟩
  const i := ⟨if i = 0 then 0 else 1⟩
  alpha_self i a := Ex33Alg.ext ((by
    decide : ∀ i a : Fin 2,
      (if i = 0 then (0 : Fin 2) else if a = a then 1 else 0) = if i = 0 then 0 else 1) i a.val)
  theta_alpha a b := Ex33Alg.ext ((by
    decide : ∀ a b : Fin 2,
      (if (if (0 : Fin 2) = 0 then (0 : Fin 2) else if a = b then 1 else 0) =
          (if (1 : Fin 2) = 0 then 0 else if a = b then 1 else 0)
        then 1 - b else b) = a) a.val b.val)

/-- Evaluation of `theta` on `Ex33Alg`. -/
@[simp] theorem val_theta (a : Fin 2 → Ex33Alg) (b : Ex33Alg) :
    (ProtomodularAlgebra.theta a b).val =
      if (a 0).val = (a 1).val then 1 - b.val else b.val := rfl

/-- Evaluation of `alpha 0` on `Ex33Alg`. -/
@[simp] theorem val_alpha_zero (a b : Ex33Alg) :
    (ProtomodularAlgebra.alpha (0 : Fin 2) a b).val = 0 := rfl

/-- Evaluation of `alpha 1` on `Ex33Alg`. -/
@[simp] theorem val_alpha_one (a b : Ex33Alg) :
    (ProtomodularAlgebra.alpha (1 : Fin 2) a b).val = if a.val = b.val then 1 else 0 := rfl

/-- Evaluation of `const 0` on `Ex33Alg`. -/
@[simp] theorem val_const_zero :
    (ProtomodularAlgebra.const (n := 2) (A := Ex33Alg) 0).val = 0 := rfl

/-- Evaluation of `const 1` on `Ex33Alg`. -/
@[simp] theorem val_const_one :
    (ProtomodularAlgebra.const (n := 2) (A := Ex33Alg) 1).val = 1 := rfl

/-- `Ex33Alg` is right-cancellable. -/
theorem isRightCancellable : ProtomodularAlgebra.IsRightCancellable 2 Ex33Alg := by
  rw [ProtomodularAlgebra.isRightCancellable_iff]
  intro i a a' b b'
  apply Ex33Alg.ext
  exact (by
    decide : ∀ i a₀ a₁ a'₀ a'₁ b b' : Fin 2,
      (if i = 0 then (0 : Fin 2) else
        if (if a₀ = a₁ then 1 - b else b) = (if a'₀ = a'₁ then 1 - b else b) then 1 else 0) =
      (if i = 0 then 0 else
        if (if a₀ = a₁ then 1 - b' else b') = (if a'₀ = a'₁ then 1 - b' else b')
          then 1 else 0)) i (a 0).val (a 1).val (a' 0).val (a' 1).val b.val b'.val

/-- `Ex33Alg` is not strict. -/
theorem not_isStrict : ¬ ProtomodularAlgebra.IsStrict 2 Ex33Alg := by
  rw [ProtomodularAlgebra.isStrict_iff]; intro h
  have h0 := congrArg Ex33Alg.val (h 0 ![⟨1⟩, ⟨0⟩] ⟨0⟩)
  simp only [val_alpha_zero, Matrix.cons_val_zero] at h0; revert h0; decide

end Ex33Alg

/-! ### 3. Example 3.4: A 4-Element Right-Cancellable `3`-Ary Algebra on `Fin 4` -/

/-- The 4-element right-cancellable `3`-ary protomodular algebra from Example 3.4, with the
partition block `t_2` given by `a_0 > 1 ∧ (a_1 ≤ 1 ∨ a_2 ≤ 1)` in 0-based indexing. -/
@[ext] structure Ex34Alg where
  /-- Underlying element in `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

namespace Ex34Alg

/-- Partition block index in `Fin 4` (`t_0, t_1, t_2, t_3`) for Example 3.4. -/
@[expose] def rowVal (a₀ a₁ a₂ : Fin 4) : Fin 4 :=
  if a₀ ≤ 1 then (if a₁ ≤ 1 ∧ a₂ ≤ 1 then 0 else 1)
  else (if a₁ ≤ 1 ∨ a₂ ≤ 1 then 2 else 3)

/-- Definitional evaluation formula for `Ex34Alg.rowVal`. -/
theorem rowVal_apply (a₀ a₁ a₂ : Fin 4) :
    rowVal a₀ a₁ a₂ =
      if a₀ ≤ 1 then (if a₁ ≤ 1 ∧ a₂ ≤ 1 then 0 else 1)
      else (if a₁ ≤ 1 ∨ a₂ ≤ 1 then 2 else 3) := rfl

/-- `4 × 4` Cayley table for `theta` indexed by block `r : Fin 4` and last argument `b : Fin 4`. -/
@[expose] def thetaRowVal (r b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] r b

/-- `4 × 4` Cayley tables for `alpha 0`, `alpha 1`, `alpha 2` on `Fin 4`. -/
@[expose] def alphaVal (i : Fin 3) (a b : Fin 4) : Fin 4 :=
  match i with
  | 0 => ![![0, 1, 3, 2], ![1, 0, 2, 3], ![3, 2, 0, 1], ![2, 3, 1, 0]] a b
  | 1 => ![![0, 2, 0, 3], ![2, 0, 3, 0], ![0, 3, 0, 2], ![3, 0, 2, 0]] a b
  | 2 => ![![1, 1, 2, 2], ![1, 1, 2, 2], ![2, 2, 1, 1], ![2, 2, 1, 1]] a b

/-- Constants `(0, 0, 1)` on `Fin 4` for Example 3.4. -/
@[expose] def constVal (i : Fin 3) : Fin 4 := ![0, 0, 1] i

/-- Equivalence between `Ex34Alg` and `Fin 4`. -/
@[expose] def equivFin4 : Ex34Alg ≃ Fin 4 :=
  ⟨Ex34Alg.val, Ex34Alg.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Fintype` instance on `Ex34Alg`. -/
instance instFintype : Fintype Ex34Alg := Fintype.ofEquiv (Fin 4) equivFin4.symm

/-- `ProtomodularAlgebra 3` instance on `Ex34Alg`. -/
instance instProtomodularAlgebra : ProtomodularAlgebra 3 Ex34Alg where
  theta a b := ⟨thetaRowVal (rowVal (a 0).val (a 1).val (a 2).val) b.val⟩
  alpha i a b := ⟨alphaVal i a.val b.val⟩
  const i := ⟨constVal i⟩
  alpha_self i a :=
    Ex34Alg.ext ((by decide : ∀ i : Fin 3, ∀ a : Fin 4, alphaVal i a a = constVal i) i a.val)
  theta_alpha a b := Ex34Alg.ext ((by
    decide : ∀ a b : Fin 4,
      thetaRowVal (rowVal (alphaVal 0 a b) (alphaVal 1 a b) (alphaVal 2 a b)) b = a) a.val b.val)

/-- Evaluation of `theta` on `Ex34Alg` in terms of `Fin 4` tables. -/
@[simp] theorem val_theta (a : Fin 3 → Ex34Alg) (b : Ex34Alg) :
    (ProtomodularAlgebra.theta a b).val =
      ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]
        (if (a 0).val ≤ 1 then (if (a 1).val ≤ 1 ∧ (a 2).val ≤ 1 then 0 else 1)
         else (if (a 1).val ≤ 1 ∨ (a 2).val ≤ 1 then 2 else 3))
        b.val := rfl

/-- Evaluation of `alpha 0` on `Ex34Alg`. -/
@[simp] theorem val_alpha_zero (a b : Ex34Alg) :
    (ProtomodularAlgebra.alpha (0 : Fin 3) a b).val =
      ![![0, 1, 3, 2], ![1, 0, 2, 3], ![3, 2, 0, 1], ![2, 3, 1, 0]] a.val b.val := rfl

/-- Evaluation of `alpha 1` on `Ex34Alg`. -/
@[simp] theorem val_alpha_one (a b : Ex34Alg) :
    (ProtomodularAlgebra.alpha (1 : Fin 3) a b).val =
      ![![0, 2, 0, 3], ![2, 0, 3, 0], ![0, 3, 0, 2], ![3, 0, 2, 0]] a.val b.val := rfl

/-- Evaluation of `alpha 2` on `Ex34Alg`. -/
@[simp] theorem val_alpha_two (a b : Ex34Alg) :
    (ProtomodularAlgebra.alpha (2 : Fin 3) a b).val =
      ![![1, 1, 2, 2], ![1, 1, 2, 2], ![2, 2, 1, 1], ![2, 2, 1, 1]] a.val b.val := rfl

/-- Evaluation of `const` on `Ex34Alg`. -/
@[simp] theorem val_const (i : Fin 3) :
    (ProtomodularAlgebra.const (n := 3) (A := Ex34Alg) i).val = ![0, 0, 1] i := rfl

/-- `Ex34Alg` is right-cancellable. -/
theorem isRightCancellable : ProtomodularAlgebra.IsRightCancellable 3 Ex34Alg := by
  rw [ProtomodularAlgebra.isRightCancellable_iff]
  intro i a a' b b'
  exact Ex34Alg.ext ((by
    decide : ∀ i : Fin 3, ∀ r r' b b' : Fin 4,
      alphaVal i (thetaRowVal r b) (thetaRowVal r' b) =
        alphaVal i (thetaRowVal r b') (thetaRowVal r' b'))
    i (rowVal (a 0).val (a 1).val (a 2).val) (rowVal (a' 0).val (a' 1).val (a' 2).val)
    b.val b'.val)

end Ex34Alg

/-! ### 4. Lemma 3.5 and Propositions 3.6–3.7 -/

namespace ProtomodularAlgebra

private theorem fin1_eq_const {A : Type*} (f : Fin 1 → A) : (fun _ : Fin 1 ↦ f 0) = f :=
  funext fun i ↦ congrArg f (Subsingleton.elim 0 i)

/-- In a `1`-ary protomodular algebra whose `theta` agrees with multiplication of a group `inst`,
`alpha 0 a b` equals `a * b⁻¹` in `inst`. -/
theorem alpha_eq_mul_inv_of_group {A : Type*} [ProtomodularAlgebra 1 A] (inst : Group A)
    (htheta : ∀ a b : A, theta (n := 1) (fun _ ↦ a) b = @Mul.mul A inst.toMul a b) (a b : A) :
    alpha (0 : Fin 1) a b = @Mul.mul A inst.toMul a (@Inv.inv A inst.toInv b) := by
  let _ : Group A := inst
  have h1 : theta (n := 1) (fun _ ↦ alpha (0 : Fin 1) a b) b = a := by
    rw [fin1_eq_const (fun i ↦ alpha i a b), theta_alpha]
  exact eq_mul_inv_of_mul_eq ((htheta (alpha (0 : Fin 1) a b) b).symm.trans h1)

/-- **Lemma 3.5**: For a `1`-ary protomodular algebra `A` with constant `e = const 0`,
right-cancellability with `theta a e = a`, right-cancellability with `alpha 0 a e = a`, and
`theta` being a group operation with identity `e` are equivalent. -/
theorem lemma3_5_tfae {A : Type*} [ProtomodularAlgebra 1 A] :
    List.TFAE
      [ IsRightCancellable 1 A ∧ ∀ a : A, theta (n := 1) (fun _ ↦ a) (const (n := 1) 0) = a,
        IsRightCancellable 1 A ∧ ∀ a : A, alpha (0 : Fin 1) a (const (n := 1) 0) = a,
        ∃ inst : Group A,
          (∀ a b : A, theta (n := 1) (fun _ ↦ a) b = @Mul.mul A inst.toMul a b) ∧
          const (n := 1) (0 : Fin 1) = @One.one A inst.toOne ] := by
  let e : A := const (n := 1) (0 : Fin 1)
  have he : (fun _ : Fin 1 ↦ e) = const (n := 1) (A := A) := fin1_eq_const (const (n := 1))
  have step12 : ∀ (ht : ∀ a : A, theta (n := 1) (fun _ ↦ a) e = a) (a : A),
      alpha (0 : Fin 1) a e = a := fun ht a ↦ by
    have h1 : theta (n := 1) (fun _ ↦ alpha (0 : Fin 1) a e) e = a := by
      rw [fin1_eq_const (fun i ↦ alpha i a e), theta_alpha]
    exact (ht (alpha (0 : Fin 1) a e)).symm.trans h1
  tfae_have 1 → 2 := fun ⟨hrc, ht⟩ ↦ ⟨hrc, step12 ht⟩
  tfae_have 2 → 1 := by
    rintro ⟨hrc, halpha⟩
    refine ⟨hrc, fun a ↦ ?_⟩
    have h1 : theta (n := 1) (fun _ ↦ alpha (0 : Fin 1) a e) e = a := by
      rw [fin1_eq_const (fun i ↦ alpha i a e), theta_alpha]
    dsimp only [e] at h1
    simpa only [halpha a] using h1
  tfae_have 1 → 3 := by
    rintro ⟨hrc, htheta⟩
    let mul : A → A → A := fun a b ↦ theta (n := 1) (fun _ ↦ a) b
    have halpha := step12 htheta
    have hcancel : ∀ a a' b : A, alpha (0 : Fin 1) (mul a b) (mul a' b) = alpha (0 : Fin 1) a a' :=
      fun a a' b ↦ by
        have h0 := (isRightCancellable_iff 1 A).mp hrc 0 (fun _ ↦ a) (fun _ ↦ a') b e
        dsimp only [e] at h0
        simpa only [htheta a, htheta a'] using h0
    have hassoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c) := fun a b c ↦ by
      have he_b : mul e b = b := by change theta (n := 1) (fun _ ↦ e) b = b; rw [he, theta_const]
      have hdiv : alpha (0 : Fin 1) (mul (mul a b) c) (mul b c) = a := by
        calc alpha (0 : Fin 1) (mul (mul a b) c) (mul b c)
            = alpha (0 : Fin 1) (mul a b) b := hcancel (mul a b) b c
          _ = alpha (0 : Fin 1) (mul a b) (mul e b) := by rw [he_b]
          _ = alpha (0 : Fin 1) a e := hcancel a e b
          _ = a := halpha a
      have hrecon : mul (alpha (0 : Fin 1) (mul (mul a b) c) (mul b c)) (mul b c) =
          mul (mul a b) c := by
        change theta (n := 1) (fun _ ↦ alpha (0 : Fin 1) _ _) _ = _
        rw [fin1_eq_const (fun i ↦ alpha i _ _), theta_alpha]
      rw [hdiv] at hrecon
      exact hrecon.symm
    let inst : Group A :=
      { mul := mul, one := e, inv := fun a ↦ alpha (0 : Fin 1) e a, mul_assoc := hassoc
        one_mul := fun a ↦ by change theta (n := 1) (fun _ ↦ e) a = a; rw [he, theta_const]
        mul_one := htheta
        inv_mul_cancel := fun a ↦ by
          change theta (n := 1) (fun _ ↦ alpha (0 : Fin 1) e a) a = e
          rw [fin1_eq_const (fun i ↦ alpha i e a), theta_alpha] }
    exact ⟨inst, fun _ _ ↦ rfl, rfl⟩
  tfae_have 3 → 1 := by
    rintro ⟨inst, htheta, hone⟩
    let _ : Group A := inst
    have htheta' : ∀ x y : A, theta (n := 1) (fun _ ↦ x) y = x * y := htheta
    have hone' : const (n := 1) (0 : Fin 1) = (1 : A) := hone
    have hα : ∀ x y : A, alpha (0 : Fin 1) x y = x * y⁻¹ :=
      alpha_eq_mul_inv_of_group inst htheta
    refine ⟨?_, fun a ↦ by rw [htheta' a _, hone', mul_one]⟩
    rw [isRightCancellable_iff]
    intro i a a' b b'
    rw [Subsingleton.elim i 0, ← fin1_eq_const a, ← fin1_eq_const a',
      htheta', htheta', htheta', htheta', hα, hα]
    simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  tfae_finish

end ProtomodularAlgebra

/-- **Proposition 3.6**: Any loop that is right-cancellable as a `1`-ary protomodular algebra is
associative (and hence a group). -/
theorem loop_isGroup_of_isRightCancellable {Q : Type*} [Loop Q]
    (h : @ProtomodularAlgebra.IsRightCancellable 1 Q (ProtomodularAlgebra.ofLoop Q)) :
    ∀ x y z : Q, (x * y) * z = x * (y * z) := by
  let _ : ProtomodularAlgebra 1 Q := ProtomodularAlgebra.ofLoop Q
  have h1 : ProtomodularAlgebra.IsRightCancellable 1 Q ∧
      ∀ a : Q, ProtomodularAlgebra.theta (n := 1) (fun _ ↦ a)
        (ProtomodularAlgebra.const (n := 1) 0) = a :=
    ⟨h, fun a ↦ mul_one a⟩
  obtain ⟨inst, htheta, _⟩ := (ProtomodularAlgebra.lemma3_5_tfae (A := Q)).out 1 3 |>.mp h1
  intro x y z
  have hmul : ∀ u v : Q, u * v = @Mul.mul Q inst.toMul u v := htheta
  rw [hmul, hmul, hmul, hmul]
  exact inst.mul_assoc x y z

/-- Canonical `Group` structure on a right-cancellable loop `Q`, sharing `Loop.toMulOneClass`. -/
@[expose, instance_reducible]
def loopGroupOfIsRightCancellable {Q : Type*} [Loop Q]
    (h : @ProtomodularAlgebra.IsRightCancellable 1 Q (ProtomodularAlgebra.ofLoop Q)) :
    Group Q :=
  Loop.groupOfMulAssoc (loop_isGroup_of_isRightCancellable h)

/-- Multiplication in `loopGroupOfIsRightCancellable` agrees with loop multiplication. -/
@[simp] theorem loopGroupOfIsRightCancellable_mul {Q : Type*} [Loop Q]
    (h : @ProtomodularAlgebra.IsRightCancellable 1 Q (ProtomodularAlgebra.ofLoop Q))
    (x y : Q) :
    @HMul.hMul Q Q Q (@instHMul Q (loopGroupOfIsRightCancellable h).toMul) x y = x * y := rfl

/-- Identity in `loopGroupOfIsRightCancellable` agrees with `1 : Q`. -/
@[simp] theorem loopGroupOfIsRightCancellable_one {Q : Type*} [Loop Q]
    (h : @ProtomodularAlgebra.IsRightCancellable 1 Q (ProtomodularAlgebra.ofLoop Q)) :
    @One.one Q (loopGroupOfIsRightCancellable h).toOne = (1 : Q) := rfl

/-- Inversion in `loopGroupOfIsRightCancellable` agrees with `Loop.leftInv`. -/
@[simp] theorem loopGroupOfIsRightCancellable_inv {Q : Type*} [Loop Q]
    (h : @ProtomodularAlgebra.IsRightCancellable 1 Q (ProtomodularAlgebra.ofLoop Q)) (x : Q) :
    @Inv.inv Q (loopGroupOfIsRightCancellable h).toInv x = Loop.leftInv x := rfl

namespace ProtomodularAlgebra

/-- **Proposition 3.7**: Every finite right-cancellable `1`-ary protomodular algebra is strict
(hence a left semi-loop). -/
theorem isStrict_of_finite_isRightCancellable {A : Type*} [ProtomodularAlgebra 1 A] [Finite A] :
    IsRightCancellable 1 A → IsStrict 1 A :=
  fun _ ↦ isStrict_of_finite

/-- `LeftSemiloop` structure induced on any finite right-cancellable `1`-ary protomodular
algebra. -/
@[instance_reducible]
def leftSemiloopOfFiniteIsRightCancellable {A : Type*} [ProtomodularAlgebra 1 A] [Finite A]
    (h : IsRightCancellable 1 A) : LeftSemiloop A :=
  toLeftSemiloop (isStrict_of_finite_isRightCancellable h)

end ProtomodularAlgebra

/-! ### 5. Remarks 3.8–3.9: Boolean Algebras, Locally Boolean Lattices, and Heyting Algebras -/

namespace BooleanAlgebra

/-- **Remark 3.8 (first part)**: Every Boolean algebra `B` equipped with its symmetric-difference
group protomodular terms is right-cancellable. -/
theorem ofBooleanAlgebraGroup_isRightCancellable (B : Type*) [BooleanAlgebra B] :
    @ProtomodularAlgebra.IsRightCancellable 1 B
      (ProtomodularAlgebra.ofBooleanAlgebraGroup B) := by
  let _ : ProtomodularAlgebra 1 B := ProtomodularAlgebra.ofBooleanAlgebraGroup B
  rw [ProtomodularAlgebra.isRightCancellable_iff]
  intro i a a' b b'
  simp only [ProtomodularAlgebra.ofBooleanAlgebraGroup_alpha,
    ProtomodularAlgebra.ofBooleanAlgebraGroup_theta]
  calc symmDiff (symmDiff (a 0) b) (symmDiff (a' 0) b)
      = symmDiff (a 0) (symmDiff b (symmDiff b (a' 0))) := by
          rw [symmDiff_comm (a' 0) b, symmDiff_assoc]
    _ = symmDiff (a 0) (a' 0) := by rw [symmDiff_symmDiff_cancel_left]
    _ = symmDiff (a 0) (symmDiff b' (symmDiff b' (a' 0))) := by
          rw [symmDiff_symmDiff_cancel_left]
    _ = symmDiff (symmDiff (a 0) b') (symmDiff (a' 0) b') := by
          rw [← symmDiff_assoc, symmDiff_comm b' (a' 0)]

/-- **Remark 3.8 (second part)**: Every non-trivial Boolean algebra `B` fails to be
right-cancellable with respect to the `2`-ary lattice terms `ofBooleanAlgebra B`. -/
theorem not_ofBooleanAlgebra_isRightCancellable (B : Type*) [BooleanAlgebra B] [Nontrivial B] :
    ¬ @ProtomodularAlgebra.IsRightCancellable 2 B (ProtomodularAlgebra.ofBooleanAlgebra B) := by
  let _ : ProtomodularAlgebra 2 B := ProtomodularAlgebra.ofBooleanAlgebra B
  rw [ProtomodularAlgebra.isRightCancellable_iff]
  intro h
  have h0 := h 1 ![⊥, ⊥] ![⊥, ⊤] ⊥ ⊤
  simp only [ProtomodularAlgebra.ofBooleanAlgebra_alpha_one,
    ProtomodularAlgebra.ofBooleanAlgebra_theta, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, bot_sup_eq, inf_bot_eq, inf_top_eq, compl_bot, compl_top] at h0
  exact top_ne_bot h0

end BooleanAlgebra

namespace GeneralizedBooleanAlgebra

/-- **Remark 3.9 (first part)**: Every non-trivial generalized Boolean algebra (locally Boolean
distributive lattice) fails to be right-cancellable under `ofGeneralizedBooleanAlgebra`. -/
theorem not_ofGeneralizedBooleanAlgebra_isRightCancellable (L : Type*)
    [GeneralizedBooleanAlgebra L] [Nontrivial L] :
    ¬ @ProtomodularAlgebra.IsRightCancellable 2 L
      (ProtomodularAlgebra.ofGeneralizedBooleanAlgebra L) := by
  let _ : ProtomodularAlgebra 2 L := ProtomodularAlgebra.ofGeneralizedBooleanAlgebra L
  rw [ProtomodularAlgebra.isRightCancellable_iff]
  intro h
  obtain ⟨x, hx⟩ := exists_ne (⊥ : L)
  have h0 := h 1 ![⊥, x] ![⊥, ⊥] ⊥ x
  simp only [ProtomodularAlgebra.ofGeneralizedBooleanAlgebra_alpha_one,
    ProtomodularAlgebra.ofGeneralizedBooleanAlgebra_theta, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, bot_sup_eq, sdiff_bot, bot_sdiff,
    sdiff_self] at h0
  exact hx h0.symm

end GeneralizedBooleanAlgebra

namespace HeytingSemilattice

/-- **Remark 3.9 (second part)**: Every non-trivial Heyting semi-lattice `H` (including
infinite Heyting semi-lattices without binary joins, as well as generalized Heyting algebras and
Heyting algebras) fails to be right-cancellable under Johnstone's protomodular terms
`ofHeytingSemilattice`. -/
theorem not_ofHeytingSemilattice_isRightCancellable (H : Type*)
    [HeytingSemilattice H] [Nontrivial H] :
    ¬ @ProtomodularAlgebra.IsRightCancellable 2 H
      (ProtomodularAlgebra.ofHeytingSemilattice H) := by
  let _ : ProtomodularAlgebra 2 H := ProtomodularAlgebra.ofHeytingSemilattice H
  rw [ProtomodularAlgebra.isRightCancellable_iff]
  intro h
  obtain ⟨x, hx⟩ := exists_ne (⊤ : H)
  have h0 := h 0 ![x, ⊤] ![⊤, ⊤] ⊤ x
  simp only [ProtomodularAlgebra.ofHeytingSemilattice_alpha_zero,
    ProtomodularAlgebra.ofHeytingSemilattice_theta, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, HeytingSemilattice.himp_top, HeytingSemilattice.himp_self,
    inf_top_eq, HeytingSemilattice.top_himp] at h0
  exact hx h0.symm

end HeytingSemilattice

namespace GeneralizedHeytingAlgebra

/-- **Remark 3.9 (second part)**: Every non-trivial generalized Heyting algebra (including every
non-trivial Heyting algebra) fails to be right-cancellable under `ofHeytingSemilattice`,
obtained by specializing `HeytingSemilattice.not_ofHeytingSemilattice_isRightCancellable`. -/
theorem not_ofHeytingSemilattice_isRightCancellable (H : Type*)
    [GeneralizedHeytingAlgebra H] [Nontrivial H] :
    ¬ @ProtomodularAlgebra.IsRightCancellable 2 H
      (ProtomodularAlgebra.ofHeytingSemilattice H) :=
  HeytingSemilattice.not_ofHeytingSemilattice_isRightCancellable H

end GeneralizedHeytingAlgebra

/-! ### 6. Lemma 3.10 and Remark 3.11: One-Sided Conditions and the Octonion Loop -/

namespace ProtomodularAlgebra

section OneSided

variable (n : ℕ) (A : Type*) [ProtomodularAlgebra n A]

/-- Condition (ii) of Lemma 3.10: `alpha i b (theta a b)` is independent of `b`. -/
@[expose] def IsRightCancellableLeft : Prop :=
  ∀ (i : Fin n) (a : Fin n → A) (b b' : A), alpha i b (theta a b) = alpha i b' (theta a b')

/-- Definitional unfolding of `IsRightCancellableLeft`. -/
theorem isRightCancellableLeft_def :
    IsRightCancellableLeft n A =
      ∀ (i : Fin n) (a : Fin n → A) (b b' : A),
        alpha i b (theta a b) = alpha i b' (theta a b') := rfl

/-- Unfolding equivalence for `IsRightCancellableLeft`. -/
@[grind =] theorem isRightCancellableLeft_iff :
    IsRightCancellableLeft n A ↔
      ∀ (i : Fin n) (a : Fin n → A) (b b' : A),
        alpha i b (theta a b) = alpha i b' (theta a b') := Iff.rfl

/-- Condition (iii) of Lemma 3.10: `alpha i (theta a b) b` is independent of `b`. -/
@[expose] def IsRightCancellableRight : Prop :=
  ∀ (i : Fin n) (a : Fin n → A) (b b' : A), alpha i (theta a b) b = alpha i (theta a b') b'

/-- Definitional unfolding of `IsRightCancellableRight`. -/
theorem isRightCancellableRight_def :
    IsRightCancellableRight n A =
      ∀ (i : Fin n) (a : Fin n → A) (b b' : A),
        alpha i (theta a b) b = alpha i (theta a b') b' := rfl

/-- Unfolding equivalence for `IsRightCancellableRight`. -/
@[grind =] theorem isRightCancellableRight_iff :
    IsRightCancellableRight n A ↔
      ∀ (i : Fin n) (a : Fin n → A) (b b' : A),
        alpha i (theta a b) b = alpha i (theta a b') b' := Iff.rfl

end OneSided

section Lemma310

variable {n : ℕ} {A : Type*} [ProtomodularAlgebra n A]

/-- **Lemma 3.10 ((i) → (ii))**: Right-cancellability implies `IsRightCancellableLeft`. -/
theorem IsRightCancellable.to_left (h : IsRightCancellable n A) :
    IsRightCancellableLeft n A := by
  rw [isRightCancellableLeft_iff]
  intro i a b b'
  simpa only [theta_const] using (isRightCancellable_iff n A).mp h i const a b b'

/-- **Lemma 3.10 ((i) → (iii))**: Right-cancellability implies `IsRightCancellableRight`. -/
theorem IsRightCancellable.to_right (h : IsRightCancellable n A) :
    IsRightCancellableRight n A := by
  rw [isRightCancellableRight_iff]
  intro i a b b'
  simpa only [theta_const] using (isRightCancellable_iff n A).mp h i a const b b'

/-- **Lemma 3.10 (`1`-associative case)**: Under `1`-associativity, right-cancellability is
equivalent to `IsRightCancellableLeft`. -/
theorem isRightCancellable_iff_left_of_isOneAssoc (h1 : IsOneAssoc n A) :
    IsRightCancellable n A ↔ IsRightCancellableLeft n A := by
  refine ⟨IsRightCancellable.to_left, fun hL ↦ ?_⟩
  rw [isRightCancellable_iff]
  intro i a a' b b'
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  let c : Fin n → A := fun j ↦ alpha j b (theta a b)
  let c' : Fin n → A := fun j ↦ alpha j b' (theta a b')
  have hcc' : c = c' := funext fun j ↦ (isRightCancellableLeft_iff n A).mp hL j a b b'
  let d : Fin n → A := fun j ↦ if j.val = 0 then theta a' (c ⟨0, hn⟩) else c j
  have h1op : IsOneAssocOp (theta (n := n) (A := A)) := (isOneAssoc_iff n A).mp h1
  have hb : theta a' b = theta d (theta a b) := by
    conv_lhs => rw [← theta_alpha (n := n) b (theta a b)]
    exact IsOneAssocOp.apply_last_eq_apply_zero hn h1op a' c (theta a b)
  have hb' : theta a' b' = theta d (theta a b') := by
    conv_lhs => rw [← theta_alpha (n := n) b' (theta a b')]
    change theta a' (theta c' (theta a b')) = theta d (theta a b')
    rw [← hcc']
    exact IsOneAssocOp.apply_last_eq_apply_zero hn h1op a' c (theta a b')
  rw [hb, hb']
  exact (isRightCancellableLeft_iff n A).mp hL i d (theta a b) (theta a b')

/-- **Lemma 3.10 (`2`-associative case)**: Under consociativity, right-cancellability is
equivalent to `IsRightCancellableLeft`. -/
theorem isRightCancellable_iff_left_of_isConsociative (h2 : IsConsociative n A) :
    IsRightCancellable n A ↔ IsRightCancellableLeft n A := by
  refine ⟨IsRightCancellable.to_left, fun hL ↦ ?_⟩
  rw [isRightCancellable_iff]
  intro i a a' b b'
  let c : Fin n → A := fun j ↦ alpha j b (theta a b)
  let c' : Fin n → A := fun j ↦ alpha j b' (theta a b')
  have hcc' : c = c' := funext fun j ↦ (isRightCancellableLeft_iff n A).mp hL j a b b'
  let d : Fin n → A := fun j ↦ theta a' (c j)
  have h2op : IsConsociativeOp (theta (n := n) (A := A)) := (isConsociative_iff n A).mp h2
  have hb : theta a' b = theta d (theta a b) := by
    conv_lhs => rw [← theta_alpha (n := n) b (theta a b)]
    exact (isConsociativeOp_iff.mp h2op) a' c (theta a b)
  have hb' : theta a' b' = theta d (theta a b') := by
    conv_lhs => rw [← theta_alpha (n := n) b' (theta a b')]
    change theta a' (theta c' (theta a b')) = theta d (theta a b')
    rw [← hcc']
    exact (isConsociativeOp_iff.mp h2op) a' c (theta a b')
  rw [hb, hb']
  exact (isRightCancellableLeft_iff n A).mp hL i d (theta a b) (theta a b')

/-- Every strict protomodular algebra satisfies `IsRightCancellableRight`. -/
theorem IsStrict.isRightCancellableRight (hs : IsStrict n A) : IsRightCancellableRight n A := by
  rw [isRightCancellableRight_iff]
  intro i a b b'
  rw [(isStrict_iff n A).mp hs i a b, (isStrict_iff n A).mp hs i a b']

end Lemma310

end ProtomodularAlgebra

/-- Every loop with the left inverse property satisfies `IsRightCancellableLeft` as a `1`-ary
protomodular algebra. -/
theorem Loop.HasLeftInverseProperty.isRightCancellableLeft_ofLoop {Q : Type*} [Loop Q]
    (hL : Loop.HasLeftInverseProperty Q) :
    @ProtomodularAlgebra.IsRightCancellableLeft 1 Q (ProtomodularAlgebra.ofLoop Q) := by
  let _ : ProtomodularAlgebra 1 Q := ProtomodularAlgebra.ofLoop Q
  rw [ProtomodularAlgebra.isRightCancellableLeft_iff]
  intro i a b b'
  simp only [ProtomodularAlgebra.ofLoop_alpha, ProtomodularAlgebra.ofLoop_theta]
  exact (Quasigroup.rdiv_eq_iff.mpr (hL (a 0) b)).trans
    (Quasigroup.rdiv_eq_iff.mpr (hL (a 0) b')).symm

/-- Every loop satisfies `IsRightCancellableRight` as a `1`-ary protomodular algebra. -/
theorem isRightCancellableRight_ofLoop (Q : Type*) [Loop Q] :
    @ProtomodularAlgebra.IsRightCancellableRight 1 Q (ProtomodularAlgebra.ofLoop Q) :=
  @ProtomodularAlgebra.IsStrict.isRightCancellableRight 1 Q (ProtomodularAlgebra.ofLoop Q)
    (ProtomodularAlgebra.isStrict_ofLoop Q)

/-- The Cayley–Dickson octonion unit loop satisfies `IsRightCancellableLeft`. -/
theorem isRightCancellableLeft_octonionUnitLoop :
    @ProtomodularAlgebra.IsRightCancellableLeft 1 Loop.OctonionUnitLoop
      (ProtomodularAlgebra.ofLoop Loop.OctonionUnitLoop) :=
  Loop.HasLeftInverseProperty.isRightCancellableLeft_ofLoop
    Loop.OctonionUnitLoop.hasInverseProperty.1

/-- The Cayley–Dickson octonion unit loop satisfies `IsRightCancellableRight`. -/
theorem isRightCancellableRight_octonionUnitLoop :
    @ProtomodularAlgebra.IsRightCancellableRight 1 Loop.OctonionUnitLoop
      (ProtomodularAlgebra.ofLoop Loop.OctonionUnitLoop) :=
  isRightCancellableRight_ofLoop Loop.OctonionUnitLoop

/-- The Cayley–Dickson octonion unit loop is not right-cancellable. -/
theorem not_isRightCancellable_octonionUnitLoop :
    ¬ @ProtomodularAlgebra.IsRightCancellable 1 Loop.OctonionUnitLoop
      (ProtomodularAlgebra.ofLoop Loop.OctonionUnitLoop) :=
  fun h ↦ Loop.OctonionUnitLoop.not_mul_assoc (loop_isGroup_of_isRightCancellable h)

/-- **Remark 3.11**: Neither `IsRightCancellableLeft` nor `IsRightCancellableRight` (nor both
together) implies `IsRightCancellable` in general, as witnessed by `Loop.OctonionUnitLoop`. -/
theorem exists_isRightCancellableLeft_and_right_not_isRightCancellable :
    ∃ (A : Type) (inst : ProtomodularAlgebra 1 A),
      @ProtomodularAlgebra.IsRightCancellableLeft 1 A inst ∧
      @ProtomodularAlgebra.IsRightCancellableRight 1 A inst ∧
      ¬ @ProtomodularAlgebra.IsRightCancellable 1 A inst :=
  ⟨Loop.OctonionUnitLoop, ProtomodularAlgebra.ofLoop Loop.OctonionUnitLoop,
    isRightCancellableLeft_octonionUnitLoop, isRightCancellableRight_octonionUnitLoop,
    not_isRightCancellable_octonionUnitLoop⟩

end Papers.arxiv_2103_00278
