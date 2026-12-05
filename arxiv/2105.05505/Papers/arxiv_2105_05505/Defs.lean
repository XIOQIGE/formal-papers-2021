module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wieslaw A. Dudek, Robert A. R. Monzo,
   "Biquasigroups linear over a group", arXiv:2105.05505, https://arxiv.org/abs/2105.05505.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.Loop.Medial
public import PaperLib.Algebra.Loop.WardQuasigroup
public import PaperLib.Algebra.TQuasigroup.Basic
public import Mathlib.Data.ZMod.Aut

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Biquasigroups, Ward Double Quasigroups, and Linear Biquasigroups

Core definitions, identities (2)--(9), and constructors over groups and `ZMod n` for
`arXiv:2105.05505`.

## Main declarations

- `Papers.arxiv_2105_05505.Biquasigroup`: algebra `(Q, ∘, *)` with two quasigroup operations.
- `Papers.arxiv_2105_05505.Biquasigroup.IsWardDouble`, `Law3`..`Law9`: the eight identities
  `(e2)`--`(e9)`.
- `Papers.arxiv_2105_05505.Biquasigroup.IsLinearOver`, `LinearOver`, `IsLinearSecondOver`,
  `LinearSecondOver`, `IsMedial`, `IsParamedial`, `IsUnipotent`, `IsIdempotent`: linear, medial,
  paramedial, unipotent, and idempotent biquasigroups.
- `Papers.arxiv_2105_05505.Biquasigroup.ofLinear`, `ofLinearSecond`, `ofZMod`: constructors.

## Source correspondence

`main.tex`:
- Section 1 (`main.tex:64-103`): `Biquasigroup`, `Biquasigroup.IsWardDouble`, `Law3`..`Law9`.
- Section 2.1 (`main.tex:111-121`) and Section 2.10 (`main.tex:466-469`):
  `Biquasigroup.IsLinearOver`, `LinearOver`, `IsLinearSecondOver`, `LinearSecondOver`,
  `IsMedial`, `IsParamedial`, `IsUnipotent`, `IsIdempotent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_05505

/-! ### Biquasigroup Carrier and Operations -/

/-- A **biquasigroup** `(Q, ∘, *)` is a type `Q` equipped with two quasigroup structures
`circ` (written `B.circOp`) and `star` (written `B.starOp`). -/
@[ext]
structure Biquasigroup (Q : Type*) where
  /-- First quasigroup structure `(Q, ∘)`. -/
  circ : Quasigroup Q
  /-- Second quasigroup structure `(Q, *)`. -/
  star : Quasigroup Q

namespace Biquasigroup

section Ops

variable {Q : Type*} (B : Biquasigroup Q)

/-- First binary operation `x ∘ y` of a biquasigroup `B`. -/
@[expose]
def circOp (x y : Q) : Q :=
  @HMul.hMul Q Q Q (@instHMul Q B.circ.toMul) x y

/-- Second binary operation `x * y` of a biquasigroup `B`. -/
@[expose]
def starOp (x y : Q) : Q :=
  @HMul.hMul Q Q Q (@instHMul Q B.star.toMul) x y

/-- Left division `x \∘ y` in the first quasigroup `(Q, ∘)`. -/
@[expose]
def circLdiv (x y : Q) : Q :=
  @Quasigroup.ldiv Q B.circ x y

/-- Right division `x /∘ y` in the first quasigroup `(Q, ∘)`. -/
@[expose]
def circRdiv (x y : Q) : Q :=
  @Quasigroup.rdiv Q B.circ x y

/-- Left division `x \* y` in the second quasigroup `(Q, *)`. -/
@[expose]
def starLdiv (x y : Q) : Q :=
  @Quasigroup.ldiv Q B.star x y

/-- Right division `x /* y` in the second quasigroup `(Q, *)`. -/
@[expose]
def starRdiv (x y : Q) : Q :=
  @Quasigroup.rdiv Q B.star x y

@[simp, grind =]
theorem circOp_mul_ldiv (x y : Q) : B.circOp x (B.circLdiv x y) = y :=
  @Quasigroup.mul_ldiv_cancel Q B.circ x y

@[simp, grind =]
theorem circLdiv_mul (x y : Q) : B.circLdiv x (B.circOp x y) = y :=
  @Quasigroup.ldiv_mul_cancel Q B.circ x y

@[simp, grind =]
theorem circRdiv_mul (x y : Q) : B.circOp (B.circRdiv x y) y = x :=
  @Quasigroup.rdiv_mul_cancel Q B.circ x y

@[simp, grind =]
theorem circMul_rdiv (x y : Q) : B.circRdiv (B.circOp x y) y = x :=
  @Quasigroup.mul_rdiv_cancel Q B.circ x y

@[simp, grind =]
theorem starOp_mul_ldiv (x y : Q) : B.starOp x (B.starLdiv x y) = y :=
  @Quasigroup.mul_ldiv_cancel Q B.star x y

@[simp, grind =]
theorem starLdiv_mul (x y : Q) : B.starLdiv x (B.starOp x y) = y :=
  @Quasigroup.ldiv_mul_cancel Q B.star x y

@[simp, grind =]
theorem starRdiv_mul (x y : Q) : B.starOp (B.starRdiv x y) y = x :=
  @Quasigroup.rdiv_mul_cancel Q B.star x y

@[simp, grind =]
theorem starMul_rdiv (x y : Q) : B.starRdiv (B.starOp x y) y = x :=
  @Quasigroup.mul_rdiv_cancel Q B.star x y

theorem circ_mul_left_cancel {x y z : Q} (h : B.circOp x y = B.circOp x z) : y = z :=
  @Quasigroup.mul_left_cancel Q B.circ x y z h

theorem circ_mul_right_cancel {x y z : Q} (h : B.circOp y x = B.circOp z x) : y = z :=
  @Quasigroup.mul_right_cancel Q B.circ x y z h

theorem star_mul_left_cancel {x y z : Q} (h : B.starOp x y = B.starOp x z) : y = z :=
  @Quasigroup.mul_left_cancel Q B.star x y z h

theorem star_mul_right_cancel {x y z : Q} (h : B.starOp y x = B.starOp z x) : y = z :=
  @Quasigroup.mul_right_cancel Q B.star x y z h

theorem circ_left_surjective (x : Q) : Function.Surjective (B.circOp x) :=
  fun y ↦ ⟨B.circLdiv x y, B.circOp_mul_ldiv x y⟩

theorem circ_right_surjective (y : Q) : Function.Surjective (fun x ↦ B.circOp x y) :=
  fun x ↦ ⟨B.circRdiv x y, B.circRdiv_mul x y⟩

theorem star_left_surjective (x : Q) : Function.Surjective (B.starOp x) :=
  fun y ↦ ⟨B.starLdiv x y, B.starOp_mul_ldiv x y⟩

theorem star_right_surjective (y : Q) : Function.Surjective (fun x ↦ B.starOp x y) :=
  fun x ↦ ⟨B.starRdiv x y, B.starRdiv_mul x y⟩

private lemma mul_ext {Q : Type*} {m₁ m₂ : Mul Q}
    (hm : ∀ x y : Q, @HMul.hMul Q Q Q (@instHMul Q m₁) x y =
      @HMul.hMul Q Q Q (@instHMul Q m₂) x y) : m₁ = m₂ := by
  cases m₁
  cases m₂
  congr 1
  funext x y
  exact hm x y

private lemma quasigroup_ext {Q : Type*} {c₁ c₂ : Quasigroup Q}
    (hm : ∀ x y : Q, @HMul.hMul Q Q Q (@instHMul Q c₁.toMul) x y =
      @HMul.hMul Q Q Q (@instHMul Q c₂.toMul) x y) : c₁ = c₂ := by
  have hl : ∀ x y : Q, @Quasigroup.ldiv Q c₁ x y = @Quasigroup.ldiv Q c₂ x y := fun x y ↦ by
    apply @Quasigroup.mul_left_cancel Q c₁ x
    rw [@Quasigroup.mul_ldiv_cancel Q c₁, hm, @Quasigroup.mul_ldiv_cancel Q c₂]
  have hr : ∀ x y : Q, @Quasigroup.rdiv Q c₁ x y = @Quasigroup.rdiv Q c₂ x y := fun x y ↦ by
    apply @Quasigroup.mul_right_cancel Q c₁ y
    rw [@Quasigroup.rdiv_mul_cancel Q c₁, hm, @Quasigroup.rdiv_mul_cancel Q c₂]
  cases c₁
  cases c₂
  congr 1
  · exact mul_ext hm
  · funext x y; exact hl x y
  · funext x y; exact hr x y

/-- Two biquasigroups on `Q` are equal if and only if their operations `circOp` and `starOp`
agree pointwise. -/
theorem ext_ops {B₁ B₂ : Biquasigroup Q}
    (hc : ∀ x y : Q, B₁.circOp x y = B₂.circOp x y)
    (hs : ∀ x y : Q, B₁.starOp x y = B₂.starOp x y) : B₁ = B₂ := by
  cases B₁ with | mk c₁ s₁ =>
  cases B₂ with | mk c₂ s₂ =>
  congr 1
  · exact quasigroup_ext hc
  · exact quasigroup_ext hs

end Ops

/-! ### Identities (2)--(9) and Structural Predicates -/

section Identities

variable {Q : Type*} (B : Biquasigroup Q)

/-- Identity `(2)` (Ward double quasigroup): `(x ∘ z) * (y ∘ z) = x * y`. -/
def IsWardDouble : Prop :=
  ∀ x y z : Q, B.starOp (B.circOp x z) (B.circOp y z) = B.starOp x y

/-- Identity `(3)` (Ward quasigroup on `∘`): `(x ∘ z) ∘ (y ∘ z) = x ∘ y`. -/
def Law3 : Prop :=
  ∀ x y z : Q, B.circOp (B.circOp x z) (B.circOp y z) = B.circOp x y

/-- Identity `(4)`: `(x ∘ z) ∘ (y ∘ z) = x * y`. -/
def Law4 : Prop :=
  ∀ x y z : Q, B.circOp (B.circOp x z) (B.circOp y z) = B.starOp x y

/-- Identity `(5)`: `(x ∘ z) ∘ (y * z) = x ∘ y`. -/
def Law5 : Prop :=
  ∀ x y z : Q, B.circOp (B.circOp x z) (B.starOp y z) = B.circOp x y

/-- Identity `(6)`: `(x ∘ z) * (y ∘ z) = x ∘ y`. -/
def Law6 : Prop :=
  ∀ x y z : Q, B.starOp (B.circOp x z) (B.circOp y z) = B.circOp x y

/-- Identity `(7)`: `(x ∘ z) ∘ (y * z) = x * y`. -/
def Law7 : Prop :=
  ∀ x y z : Q, B.circOp (B.circOp x z) (B.starOp y z) = B.starOp x y

/-- Identity `(8)`: `(x ∘ z) * (y * z) = x ∘ y`. -/
def Law8 : Prop :=
  ∀ x y z : Q, B.starOp (B.circOp x z) (B.starOp y z) = B.circOp x y

/-- Identity `(9)`: `(x ∘ z) * (y * z) = x * y`. -/
def Law9 : Prop :=
  ∀ x y z : Q, B.starOp (B.circOp x z) (B.starOp y z) = B.starOp x y

theorem isWardDouble_def :
    B.IsWardDouble = ∀ x y z : Q, B.starOp (B.circOp x z) (B.circOp y z) = B.starOp x y := by
  unfold IsWardDouble; rfl

theorem law3_def :
    B.Law3 = ∀ x y z : Q, B.circOp (B.circOp x z) (B.circOp y z) = B.circOp x y := by
  unfold Law3; rfl

theorem law4_def :
    B.Law4 = ∀ x y z : Q, B.circOp (B.circOp x z) (B.circOp y z) = B.starOp x y := by
  unfold Law4; rfl

theorem law5_def :
    B.Law5 = ∀ x y z : Q, B.circOp (B.circOp x z) (B.starOp y z) = B.circOp x y := by
  unfold Law5; rfl

theorem law6_def :
    B.Law6 = ∀ x y z : Q, B.starOp (B.circOp x z) (B.circOp y z) = B.circOp x y := by
  unfold Law6; rfl

theorem law7_def :
    B.Law7 = ∀ x y z : Q, B.circOp (B.circOp x z) (B.starOp y z) = B.starOp x y := by
  unfold Law7; rfl

theorem law8_def :
    B.Law8 = ∀ x y z : Q, B.starOp (B.circOp x z) (B.starOp y z) = B.circOp x y := by
  unfold Law8; rfl

theorem law9_def :
    B.Law9 = ∀ x y z : Q, B.starOp (B.circOp x z) (B.starOp y z) = B.starOp x y := by
  unfold Law9; rfl

@[simp, grind =]
theorem isWardDouble_iff :
    B.IsWardDouble ↔ ∀ x y z : Q, B.starOp (B.circOp x z) (B.circOp y z) = B.starOp x y := by
  rw [isWardDouble_def]

@[simp, grind =]
theorem law3_iff :
    B.Law3 ↔ ∀ x y z : Q, B.circOp (B.circOp x z) (B.circOp y z) = B.circOp x y := by
  rw [law3_def]

@[simp, grind =]
theorem law4_iff :
    B.Law4 ↔ ∀ x y z : Q, B.circOp (B.circOp x z) (B.circOp y z) = B.starOp x y := by
  rw [law4_def]

@[simp, grind =]
theorem law5_iff :
    B.Law5 ↔ ∀ x y z : Q, B.circOp (B.circOp x z) (B.starOp y z) = B.circOp x y := by
  rw [law5_def]

@[simp, grind =]
theorem law6_iff :
    B.Law6 ↔ ∀ x y z : Q, B.starOp (B.circOp x z) (B.circOp y z) = B.circOp x y := by
  rw [law6_def]

@[simp, grind =]
theorem law7_iff :
    B.Law7 ↔ ∀ x y z : Q, B.circOp (B.circOp x z) (B.starOp y z) = B.starOp x y := by
  rw [law7_def]

@[simp, grind =]
theorem law8_iff :
    B.Law8 ↔ ∀ x y z : Q, B.starOp (B.circOp x z) (B.starOp y z) = B.circOp x y := by
  rw [law8_def]

@[simp, grind =]
theorem law9_iff :
    B.Law9 ↔ ∀ x y z : Q, B.starOp (B.circOp x z) (B.starOp y z) = B.starOp x y := by
  rw [law9_def]

/-- A biquasigroup `B` is **unipotent** if there exists `q : Q` with `x ∘ x = q = x * x` for
all `x : Q`. -/
def IsUnipotent : Prop :=
  ∃ q : Q, (∀ x : Q, B.circOp x x = q) ∧ (∀ x : Q, B.starOp x x = q)

theorem isUnipotent_def :
    B.IsUnipotent = ∃ q : Q, (∀ x : Q, B.circOp x x = q) ∧ (∀ x : Q, B.starOp x x = q) := by
  unfold IsUnipotent; rfl

@[simp, grind =]
theorem isUnipotent_iff :
    B.IsUnipotent ↔ ∃ q : Q, (∀ x : Q, B.circOp x x = q) ∧ (∀ x : Q, B.starOp x x = q) := by
  rw [isUnipotent_def]

/-- A biquasigroup `B` is **idempotent** if both `(Q, ∘)` and `(Q, *)` are idempotent. -/
def IsIdempotent : Prop :=
  (∀ x : Q, B.circOp x x = x) ∧ (∀ x : Q, B.starOp x x = x)

theorem isIdempotent_def :
    B.IsIdempotent = ((∀ x : Q, B.circOp x x = x) ∧ (∀ x : Q, B.starOp x x = x)) := by
  unfold IsIdempotent; rfl

@[simp, grind =]
theorem isIdempotent_iff :
    B.IsIdempotent ↔ (∀ x : Q, B.circOp x x = x) ∧ (∀ x : Q, B.starOp x x = x) := by
  rw [isIdempotent_def]

end Identities

/-! ### Linear Quasigroups and Linear / Medial / Paramedial Biquasigroups -/

section Linear

/-- A multiplication `mul : Q → Q → Q` on an additive group `(Q, +)` is **linear** (of the
first type) with automorphisms `φ, ψ : AddAut Q` and shift `a : Q` if
`mul x y = φ x + a + ψ y` for all `x, y : Q`. -/
def IsLinearOp {Q : Type*} [AddGroup Q] (mul : Q → Q → Q) (φ ψ : AddAut Q) (a : Q) : Prop :=
  ∀ x y : Q, mul x y = φ x + a + ψ y

theorem isLinearOp_def {Q : Type*} [AddGroup Q] (mul : Q → Q → Q) (φ ψ : AddAut Q) (a : Q) :
    IsLinearOp mul φ ψ a = ∀ x y : Q, mul x y = φ x + a + ψ y := by
  unfold IsLinearOp; rfl

@[simp, grind =]
theorem isLinearOp_iff {Q : Type*} [AddGroup Q] (mul : Q → Q → Q) (φ ψ : AddAut Q) (a : Q) :
    IsLinearOp mul φ ψ a ↔ ∀ x y : Q, mul x y = φ x + a + ψ y := by
  rw [isLinearOp_def]

/-- Quasigroup structure on `(Q, +)` induced by the linear operation `x · y = φ x + a + ψ y`
over a (not necessarily commutative) additive group `(Q, +)`. -/
@[instance_reducible]
def linearQuasigroup {Q : Type*} [AddGroup Q] (φ ψ : AddAut Q) (a : Q) : Quasigroup Q where
  mul x y := φ x + a + ψ y
  ldiv x z := ψ.symm (-a + (-φ x + z))
  rdiv z y := φ.symm (z + -ψ y + -a)
  mul_ldiv_cancel x z := by
    change φ x + a + ψ (ψ.symm (-a + (-φ x + z))) = z
    rw [ψ.apply_symm_apply, ← add_assoc, add_assoc (φ x) a (-a), add_neg_cancel, add_zero,
      ← add_assoc, add_neg_cancel, zero_add]
  ldiv_mul_cancel x y := by
    change ψ.symm (-a + (-φ x + (φ x + a + ψ y))) = y
    have h : -a + (-φ x + (φ x + a + ψ y)) = ψ y := by
      rw [add_assoc (φ x) a (ψ y), ← add_assoc (-φ x) (φ x) (a + ψ y), neg_add_cancel, zero_add,
        ← add_assoc, neg_add_cancel, zero_add]
    rw [h, ψ.symm_apply_apply]
  rdiv_mul_cancel z y := by
    change φ (φ.symm (z + -ψ y + -a)) + a + ψ y = z
    rw [φ.apply_symm_apply, add_assoc (z + -ψ y) (-a) a, neg_add_cancel, add_zero,
      add_assoc z (-ψ y) (ψ y), neg_add_cancel, add_zero]
  mul_rdiv_cancel x y := by
    change φ.symm (φ x + a + ψ y + -ψ y + -a) = x
    have h : φ x + a + ψ y + -ψ y + -a = φ x := by
      rw [add_assoc (φ x + a) (ψ y) (-ψ y), add_neg_cancel, add_zero,
        add_assoc (φ x) a (-a), add_neg_cancel, add_zero]
    rw [h, φ.symm_apply_apply]

@[simp]
theorem linearQuasigroup_mul {Q : Type*} [AddGroup Q] (φ ψ : AddAut Q) (a x y : Q) :
    @HMul.hMul Q Q Q (@instHMul Q (linearQuasigroup φ ψ a).toMul) x y = φ x + a + ψ y := by
  unfold linearQuasigroup
  rfl

/-- Quasigroup structure on `(Q, +)` induced by the second-type linear operation
`x · y = φ x + ψ y + a`. -/
@[instance_reducible]
def linearSecondQuasigroup {Q : Type*} [AddGroup Q] (φ ψ : AddAut Q) (a : Q) : Quasigroup Q where
  mul x y := φ x + ψ y + a
  ldiv x z := ψ.symm (-φ x + (z + -a))
  rdiv z y := φ.symm (z + -a + -ψ y)
  mul_ldiv_cancel x z := by
    change φ x + ψ (ψ.symm (-φ x + (z + -a))) + a = z
    rw [ψ.apply_symm_apply, ← add_assoc (φ x), add_neg_cancel, zero_add, add_assoc,
      neg_add_cancel, add_zero]
  ldiv_mul_cancel x y := by
    change ψ.symm (-φ x + (φ x + ψ y + a + -a)) = y
    have h : -φ x + (φ x + ψ y + a + -a) = ψ y := by
      rw [add_assoc (φ x + ψ y) a (-a), add_neg_cancel, add_zero, ← add_assoc, neg_add_cancel,
        zero_add]
    rw [h, ψ.symm_apply_apply]
  rdiv_mul_cancel z y := by
    change φ (φ.symm (z + -a + -ψ y)) + ψ y + a = z
    rw [φ.apply_symm_apply, add_assoc (z + -a) (-ψ y) (ψ y), neg_add_cancel, add_zero,
      add_assoc z (-a) a, neg_add_cancel, add_zero]
  mul_rdiv_cancel x y := by
    change φ.symm (φ x + ψ y + a + -a + -ψ y) = x
    have h : φ x + ψ y + a + -a + -ψ y = φ x := by
      rw [add_assoc (φ x + ψ y) a (-a), add_neg_cancel, add_zero, add_assoc (φ x) (ψ y) (-ψ y),
        add_neg_cancel, add_zero]
    rw [h, φ.symm_apply_apply]

@[simp]
theorem linearSecondQuasigroup_mul {Q : Type*} [AddGroup Q] (φ ψ : AddAut Q) (a x y : Q) :
    @HMul.hMul Q Q Q (@instHMul Q (linearSecondQuasigroup φ ψ a).toMul) x y =
      φ x + ψ y + a := by
  unfold linearSecondQuasigroup
  rfl

/-- A biquasigroup `B` on `(Q, +)` is **linear** with data `(φ, ψ, α, β, a, b)` if
`x ∘ y = φ x + a + ψ y` and `x * y = α x + b + β y`. -/
def IsLinearOver {Q : Type*} [AddGroup Q] (B : Biquasigroup Q)
    (φ ψ α β : AddAut Q) (a b : Q) : Prop :=
  (∀ x y : Q, B.circOp x y = φ x + a + ψ y) ∧
    (∀ x y : Q, B.starOp x y = α x + b + β y)

theorem isLinearOver_def {Q : Type*} [AddGroup Q] (B : Biquasigroup Q)
    (φ ψ α β : AddAut Q) (a b : Q) :
    B.IsLinearOver φ ψ α β a b =
      ((∀ x y : Q, B.circOp x y = φ x + a + ψ y) ∧
        (∀ x y : Q, B.starOp x y = α x + b + β y)) := by
  unfold IsLinearOver; rfl

@[simp, grind =]
theorem isLinearOver_iff {Q : Type*} [AddGroup Q] (B : Biquasigroup Q)
    (φ ψ α β : AddAut Q) (a b : Q) :
    B.IsLinearOver φ ψ α β a b ↔
      (∀ x y : Q, B.circOp x y = φ x + a + ψ y) ∧
        (∀ x y : Q, B.starOp x y = α x + b + β y) := by
  rw [isLinearOver_def]

/-- A biquasigroup `B` is **linear over `(Q, +)`** if there exist automorphisms
`φ, ψ, α, β : AddAut Q` and shifts `a, b : Q` witnessing `B.IsLinearOver φ ψ α β a b`. -/
def LinearOver {Q : Type*} [AddGroup Q] (B : Biquasigroup Q) : Prop :=
  ∃ φ ψ α β : AddAut Q, ∃ a b : Q, B.IsLinearOver φ ψ α β a b

theorem linearOver_def {Q : Type*} [AddGroup Q] (B : Biquasigroup Q) :
    B.LinearOver = ∃ φ ψ α β : AddAut Q, ∃ a b : Q, B.IsLinearOver φ ψ α β a b := by
  unfold LinearOver; rfl

@[simp, grind =]
theorem linearOver_iff {Q : Type*} [AddGroup Q] (B : Biquasigroup Q) :
    B.LinearOver ↔ ∃ φ ψ α β : AddAut Q, ∃ a b : Q, B.IsLinearOver φ ψ α β a b := by
  rw [linearOver_def]

/-- Construct a linear biquasigroup `(Q, ∘, *)` over `(Q, +)` from `(φ, ψ, α, β, a, b)`. -/
def ofLinear {Q : Type*} [AddGroup Q] (φ ψ α β : AddAut Q) (a b : Q) : Biquasigroup Q where
  circ := linearQuasigroup φ ψ a
  star := linearQuasigroup α β b

@[simp, grind =]
theorem ofLinear_circOp {Q : Type*} [AddGroup Q] (φ ψ α β : AddAut Q) (a b x y : Q) :
    (ofLinear φ ψ α β a b).circOp x y = φ x + a + ψ y := by
  unfold ofLinear
  exact linearQuasigroup_mul φ ψ a x y

@[simp, grind =]
theorem ofLinear_starOp {Q : Type*} [AddGroup Q] (φ ψ α β : AddAut Q) (a b x y : Q) :
    (ofLinear φ ψ α β a b).starOp x y = α x + b + β y := by
  unfold ofLinear
  exact linearQuasigroup_mul α β b x y

theorem ofLinear_isLinearOver {Q : Type*} [AddGroup Q] (φ ψ α β : AddAut Q) (a b : Q) :
    (ofLinear φ ψ α β a b).IsLinearOver φ ψ α β a b := by
  rw [isLinearOver_iff]
  exact ⟨fun x y ↦ ofLinear_circOp φ ψ α β a b x y, fun x y ↦ ofLinear_starOp φ ψ α β a b x y⟩

/-- A biquasigroup `B` is **linear of the second type** over `(Q, +)` with data `(φ, ψ, α, β, a, b)`
if `x ∘ y = φ x + ψ y + a` and `x * y = α x + β y + b`. -/
def IsLinearSecondOver {Q : Type*} [AddGroup Q] (B : Biquasigroup Q)
    (φ ψ α β : AddAut Q) (a b : Q) : Prop :=
  (∀ x y : Q, B.circOp x y = φ x + ψ y + a) ∧
    (∀ x y : Q, B.starOp x y = α x + β y + b)

theorem isLinearSecondOver_def {Q : Type*} [AddGroup Q] (B : Biquasigroup Q)
    (φ ψ α β : AddAut Q) (a b : Q) :
    B.IsLinearSecondOver φ ψ α β a b =
      ((∀ x y : Q, B.circOp x y = φ x + ψ y + a) ∧
        (∀ x y : Q, B.starOp x y = α x + β y + b)) := by
  unfold IsLinearSecondOver; rfl

@[simp, grind =]
theorem isLinearSecondOver_iff {Q : Type*} [AddGroup Q] (B : Biquasigroup Q)
    (φ ψ α β : AddAut Q) (a b : Q) :
    B.IsLinearSecondOver φ ψ α β a b ↔
      (∀ x y : Q, B.circOp x y = φ x + ψ y + a) ∧
        (∀ x y : Q, B.starOp x y = α x + β y + b) := by
  rw [isLinearSecondOver_def]

/-- A biquasigroup `B` is **linear of the second type over `(Q, +)`** if there exist
`φ, ψ, α, β : AddAut Q` and `a, b : Q` with `B.IsLinearSecondOver φ ψ α β a b`. -/
def LinearSecondOver {Q : Type*} [AddGroup Q] (B : Biquasigroup Q) : Prop :=
  ∃ φ ψ α β : AddAut Q, ∃ a b : Q, B.IsLinearSecondOver φ ψ α β a b

theorem linearSecondOver_def {Q : Type*} [AddGroup Q] (B : Biquasigroup Q) :
    B.LinearSecondOver =
      ∃ φ ψ α β : AddAut Q, ∃ a b : Q, B.IsLinearSecondOver φ ψ α β a b := by
  unfold LinearSecondOver; rfl

@[simp, grind =]
theorem linearSecondOver_iff {Q : Type*} [AddGroup Q] (B : Biquasigroup Q) :
    B.LinearSecondOver ↔
      ∃ φ ψ α β : AddAut Q, ∃ a b : Q, B.IsLinearSecondOver φ ψ α β a b := by
  rw [linearSecondOver_def]

/-- Construct a second-type linear biquasigroup over `(Q, +)`. -/
def ofLinearSecond {Q : Type*} [AddGroup Q] (φ ψ α β : AddAut Q) (a b : Q) :
    Biquasigroup Q where
  circ := linearSecondQuasigroup φ ψ a
  star := linearSecondQuasigroup α β b

@[simp, grind =]
theorem ofLinearSecond_circOp {Q : Type*} [AddGroup Q] (φ ψ α β : AddAut Q) (a b x y : Q) :
    (ofLinearSecond φ ψ α β a b).circOp x y = φ x + ψ y + a := by
  unfold ofLinearSecond
  exact linearSecondQuasigroup_mul φ ψ a x y

@[simp, grind =]
theorem ofLinearSecond_starOp {Q : Type*} [AddGroup Q] (φ ψ α β : AddAut Q) (a b x y : Q) :
    (ofLinearSecond φ ψ α β a b).starOp x y = α x + β y + b := by
  unfold ofLinearSecond
  exact linearSecondQuasigroup_mul α β b x y

theorem ofLinearSecond_isLinearSecondOver {Q : Type*} [AddGroup Q]
    (φ ψ α β : AddAut Q) (a b : Q) :
    (ofLinearSecond φ ψ α β a b).IsLinearSecondOver φ ψ α β a b := by
  rw [isLinearSecondOver_iff]
  exact ⟨fun x y ↦ ofLinearSecond_circOp φ ψ α β a b x y,
    fun x y ↦ ofLinearSecond_starOp φ ψ α β a b x y⟩

/-- Promote an `AddGroup Q` with pointwise commutativity `∀ x y, x + y = y + x` to an
`AddCommGroup Q` sharing the same operations. -/
@[instance_reducible]
def addCommGroupOfComm {Q : Type*} (g : AddGroup Q) (hcomm : ∀ x y : Q, x + y = y + x) :
    AddCommGroup Q :=
  { g with add_comm := hcomm }

/-- A biquasigroup `B` is **medial over a commutative group `(Q, +)`** if both `(Q, ∘)` and
`(Q, *)` are medial and linear over `(Q, +)` (matching Section 2.1). -/
def IsMedialOver {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q) : Prop :=
  @Quasigroup.IsMedial Q B.circ.toMul ∧ @Quasigroup.IsMedial Q B.star.toMul ∧ B.LinearOver

theorem isMedialOver_def {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q) :
    B.IsMedialOver =
      (@Quasigroup.IsMedial Q B.circ.toMul ∧ @Quasigroup.IsMedial Q B.star.toMul ∧
        B.LinearOver) := by
  unfold IsMedialOver; rfl

@[simp, grind =]
theorem isMedialOver_iff {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q) :
    B.IsMedialOver ↔
      @Quasigroup.IsMedial Q B.circ.toMul ∧ @Quasigroup.IsMedial Q B.star.toMul ∧
        B.LinearOver := by
  rw [isMedialOver_def]

/-- A biquasigroup `B` is **medial** if there exists a commutative group structure `(Q, +)` over
which `B` is medial. -/
def IsMedial {Q : Type*} (B : Biquasigroup Q) : Prop :=
  ∃ grp : AddCommGroup Q, @IsMedialOver Q grp B

theorem isMedial_def {Q : Type*} (B : Biquasigroup Q) :
    B.IsMedial = ∃ grp : AddCommGroup Q, @IsMedialOver Q grp B := by
  unfold IsMedial; rfl

@[simp, grind =]
theorem isMedial_iff {Q : Type*} (B : Biquasigroup Q) :
    B.IsMedial ↔ ∃ grp : AddCommGroup Q, @IsMedialOver Q grp B := by
  rw [isMedial_def]

/-- A biquasigroup `B` is **paramedial over a commutative group `(Q, +)`** if both `(Q, ∘)` and
`(Q, *)` are paramedial and linear over `(Q, +)` (matching Section 2.1). -/
def IsParamedialOver {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q) : Prop :=
  @Quasigroup.IsParamedial Q B.circ.toMul ∧ @Quasigroup.IsParamedial Q B.star.toMul ∧ B.LinearOver

theorem isParamedialOver_def {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q) :
    B.IsParamedialOver =
      (@Quasigroup.IsParamedial Q B.circ.toMul ∧ @Quasigroup.IsParamedial Q B.star.toMul ∧
        B.LinearOver) := by
  unfold IsParamedialOver; rfl

@[simp, grind =]
theorem isParamedialOver_iff {Q : Type*} [AddCommGroup Q] (B : Biquasigroup Q) :
    B.IsParamedialOver ↔
      @Quasigroup.IsParamedial Q B.circ.toMul ∧ @Quasigroup.IsParamedial Q B.star.toMul ∧
        B.LinearOver := by
  rw [isParamedialOver_def]

/-- A biquasigroup `B` is **paramedial** if there exists a commutative group structure `(Q, +)`
over which `B` is paramedial. -/
def IsParamedial {Q : Type*} (B : Biquasigroup Q) : Prop :=
  ∃ grp : AddCommGroup Q, @IsParamedialOver Q grp B

theorem isParamedial_def {Q : Type*} (B : Biquasigroup Q) :
    B.IsParamedial = ∃ grp : AddCommGroup Q, @IsParamedialOver Q grp B := by
  unfold IsParamedial; rfl

@[simp, grind =]
theorem isParamedial_iff {Q : Type*} (B : Biquasigroup Q) :
    B.IsParamedial ↔ ∃ grp : AddCommGroup Q, @IsParamedialOver Q grp B := by
  rw [isParamedial_def]

/-- Characterization of `B.IsMedialOver` for a linear biquasigroup over `(Q, +)`. -/
theorem isMedialOver_of_isLinearOver_iff {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    {φ ψ α β : AddAut Q} {a b : Q} (h : B.IsLinearOver φ ψ α β a b) :
    B.IsMedialOver ↔ (∀ x : Q, φ (ψ x) = ψ (φ x)) ∧ (∀ x : Q, α (β x) = β (α x)) := by
  have h1 : @Quasigroup.IsAffineOp Q B.circ.toMul _ φ ψ a := fun x y ↦ by
    change B.circOp x y = φ x + ψ y + a
    rw [h.1 x y]; abel
  have h2 : @Quasigroup.IsAffineOp Q B.star.toMul _ α β b := fun x y ↦ by
    change B.starOp x y = α x + β y + b
    rw [h.2 x y]; abel
  rw [isMedialOver_iff]
  constructor
  · rintro ⟨hm1, hm2, _⟩
    exact ⟨(@Quasigroup.isAffineOp_isMedial_iff Q B.circ.toMul _ φ ψ a h1).mp hm1,
      (@Quasigroup.isAffineOp_isMedial_iff Q B.star.toMul _ α β b h2).mp hm2⟩
  · rintro ⟨hc1, hc2⟩
    exact ⟨(@Quasigroup.isAffineOp_isMedial_iff Q B.circ.toMul _ φ ψ a h1).mpr hc1,
      (@Quasigroup.isAffineOp_isMedial_iff Q B.star.toMul _ α β b h2).mpr hc2,
      ⟨φ, ψ, α, β, a, b, h⟩⟩

/-- Characterization of `B.IsParamedialOver` for a linear biquasigroup over `(Q, +)`. -/
theorem isParamedialOver_of_isLinearOver_iff {Q : Type*} [AddCommGroup Q] {B : Biquasigroup Q}
    {φ ψ α β : AddAut Q} {a b : Q} (h : B.IsLinearOver φ ψ α β a b) :
    B.IsParamedialOver ↔
      (∀ x : Q, φ (φ x) = ψ (ψ x)) ∧ (∀ x : Q, α (α x) = β (β x)) := by
  have h1 : @Quasigroup.IsAffineOp Q B.circ.toMul _ φ ψ a := fun x y ↦ by
    change B.circOp x y = φ x + ψ y + a
    rw [h.1 x y]; abel
  have h2 : @Quasigroup.IsAffineOp Q B.star.toMul _ α β b := fun x y ↦ by
    change B.starOp x y = α x + β y + b
    rw [h.2 x y]; abel
  rw [isParamedialOver_iff]
  constructor
  · rintro ⟨hp1, hp2, _⟩
    exact ⟨(@Quasigroup.isAffineOp_isParamedial_iff Q B.circ.toMul _ φ ψ a h1).mp hp1,
      (@Quasigroup.isAffineOp_isParamedial_iff Q B.star.toMul _ α β b h2).mp hp2⟩
  · rintro ⟨hc1, hc2⟩
    exact ⟨(@Quasigroup.isAffineOp_isParamedial_iff Q B.circ.toMul _ φ ψ a h1).mpr hc1,
      (@Quasigroup.isAffineOp_isParamedial_iff Q B.star.toMul _ α β b h2).mpr hc2,
      ⟨φ, ψ, α, β, a, b, h⟩⟩

/-- Every additive automorphism of `ZMod n` is left multiplication by a unit `u : (ZMod n)ˣ`. -/
theorem zmod_addAut_eq_mul (n : ℕ) (φ : AddAut (ZMod n)) :
    ∃ u : (ZMod n)ˣ, ∀ x : ZMod n, φ x = (u : ZMod n) * x := by
  refine ⟨(ZMod.AddAutEquivUnits n φ).toMul, fun x ↦ ?_⟩
  have h : (ZMod.AddAutEquivUnits n).symm (ZMod.AddAutEquivUnits n φ) = φ :=
    (ZMod.AddAutEquivUnits n).symm_apply_apply φ
  have hx := congrArg (fun (f : AddAut (ZMod n)) ↦ f x) h
  rw [ZMod.AddAutEquivUnits_symm_apply] at hx
  let u := (ZMod.AddAutEquivUnits n φ).toMul
  have hm : (AddAut.mulLeft u).toAdd x = (u : ZMod n) * x :=
    (Units.smul_def u x).trans (smul_eq_mul (u : ZMod n) x)
  exact hx.symm.trans hm

/-- Construct a medial linear biquasigroup on `ZMod n` with `x ∘ y = a * x + b * y + c` and
`x * y = d * x + e * y + f` from unit coefficients `a, b, d, e : ZMod n`. -/
noncomputable def ofZMod {n : ℕ} (a b c d e f : ZMod n)
    (ha : IsUnit a) (hb : IsUnit b) (hd : IsUnit d) (he : IsUnit e) :
    Biquasigroup (ZMod n) :=
  ofLinear (AddAut.mulLeft ha.unit).toAdd (AddAut.mulLeft hb.unit).toAdd
    (AddAut.mulLeft hd.unit).toAdd (AddAut.mulLeft he.unit).toAdd c f

@[simp, grind =]
theorem ofZMod_circOp {n : ℕ} (a b c d e f : ZMod n)
    (ha : IsUnit a) (hb : IsUnit b) (hd : IsUnit d) (he : IsUnit e) (x y : ZMod n) :
    (ofZMod a b c d e f ha hb hd he).circOp x y = a * x + b * y + c := by
  unfold ofZMod
  rw [ofLinear_circOp]
  change (ha.unit • x) + c + (hb.unit • y) = a * x + b * y + c
  simp only [Units.smul_def, smul_eq_mul, IsUnit.unit_spec]
  ring

@[simp, grind =]
theorem ofZMod_starOp {n : ℕ} (a b c d e f : ZMod n)
    (ha : IsUnit a) (hb : IsUnit b) (hd : IsUnit d) (he : IsUnit e) (x y : ZMod n) :
    (ofZMod a b c d e f ha hb hd he).starOp x y = d * x + e * y + f := by
  unfold ofZMod
  rw [ofLinear_starOp]
  change (hd.unit • x) + f + (he.unit • y) = d * x + e * y + f
  simp only [Units.smul_def, smul_eq_mul, IsUnit.unit_spec]
  ring

theorem ofZMod_isLinearOver {n : ℕ} (a b c d e f : ZMod n)
    (ha : IsUnit a) (hb : IsUnit b) (hd : IsUnit d) (he : IsUnit e) :
    (ofZMod a b c d e f ha hb hd he).IsLinearOver
      (AddAut.mulLeft ha.unit).toAdd (AddAut.mulLeft hb.unit).toAdd
      (AddAut.mulLeft hd.unit).toAdd (AddAut.mulLeft he.unit).toAdd c f := by
  unfold ofZMod
  exact ofLinear_isLinearOver _ _ _ _ c f

theorem ofZMod_isMedialOver {n : ℕ} (a b c d e f : ZMod n)
    (ha : IsUnit a) (hb : IsUnit b) (hd : IsUnit d) (he : IsUnit e) :
    (ofZMod a b c d e f ha hb hd he).IsMedialOver := by
  let B := ofZMod a b c d e f ha hb hd he
  have hlin : B.IsLinearOver (AddAut.mulLeft ha.unit).toAdd (AddAut.mulLeft hb.unit).toAdd
      (AddAut.mulLeft hd.unit).toAdd (AddAut.mulLeft he.unit).toAdd c f :=
    ofZMod_isLinearOver a b c d e f ha hb hd he
  rw [isMedialOver_of_isLinearOver_iff hlin]
  constructor
  · intro x
    change ha.unit • (hb.unit • x) = hb.unit • (ha.unit • x)
    simp only [Units.smul_def, smul_eq_mul, IsUnit.unit_spec]
    ring
  · intro x
    change hd.unit • (he.unit • x) = he.unit • (hd.unit • x)
    simp only [Units.smul_def, smul_eq_mul, IsUnit.unit_spec]
    ring

end Linear

end Biquasigroup

end Papers.arxiv_2105_05505
