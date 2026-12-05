module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niovi Kehayopulu, "Comment to: "Generalized
   hyperideals in locally associative left almost semihypergroups"", arXiv:2103.03107 (v1),
   https://arxiv.org/abs/2103.03107. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.LeftAlmostHyperstructure.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs

/-!
# Left Almost Groupoids, Hypergroupoids, and Power Non-Associativity

Formalization of Niovi Kehayopulu's note *"Comment to: 'Generalized hyperideals in locally
associative left almost semihypergroups'"* (`arXiv:2103.03107v1`,
`main.tex`):

1. **$\mathcal{LA}$-groupoids, semigroups, and ordered structures** (`main.tex`, lines 61--72):
   variety separation, commutative-semigroup and identity bridges, ordered semigroup associativity
   vs. `AffineOrderedMagma`, and `NilpotentFourMagma`.
2. **Hypergroupoids and induced subset multiplication** (`main.tex`, lines 74--107, 158--167):
   `subsetMul`, singleton laws, setwise $\mathcal{LA}$-groupoid and mediality bridges, and mutual
   independence of `IsLine86Hyperop` from `Hyperop.IsLeftInversive`.
3. **Non-associativity of $*$ and $n$-ary powers** (`main.tex`, lines 142--154, 269--270):
   `leftPow`, `rightPow`, cube non-associativity, and distinct $n$-fold parenthesized powers for
   all $n \ge 3$ (`leftAssocTree`, `rightCubeLeftTree`).
4. **Passing from $\mathcal{LA}$-groupoids to $\mathcal{LA}$-hypergroupoids** (`main.tex`,
   lines 49--54, 210--278): singleton embedding, `singleton_magma_hom`, non-singleton witness
   `Hyperop.ParityShift6`, and strict joint non-vacuity.

## Main declarations

- `exists_laGroupoid_not_semigroup`, `exists_semigroup_not_laGroupoid`,
  `neither_subvariety_semigroup_laGroupoid`, `commSemigroup_isLeftInversiveMul`,
  `commSemigroup_toLeftAlmostGroupoid`, `laGroupoid_medial`,
  `laGroupoid_left_comm_of_left_id`, `laGroupoid_comm_of_id`, `laGroupoid_assoc_of_id`,
  `laGroupoid_toCommMonoid`, `orderedSemigroup_mul_le_mul_assoc`,
  `not_exists_nonAssociative_orderedSemigroup`, `exists_nonAssociative_orderedMagma`,
  `exists_semigroup_and_laGroupoid_not_comm`, `exists_laGroupoid_not_commSemigroup`
- `subsetMul`, `singleton_subsetMul_singleton`, `singleton_subsetMul`, `subsetMul_singleton`,
  `laHypergroupoid_nonemptySubset_laGroupoid`, `laHypergroupoid_hopSet_medial`,
  `laHypergroupoid_iff_setwise`, `laHypergroupoid_iff_set`, `IsLine86Hyperop`,
  `exists_leftInversive_not_line86`, `exists_line86_not_leftInversive`
- `leftPow`, `rightPow`, `leftPow_eq_rightPow_of_assoc`, `laGroupoid_cube_ne`,
  `multivaluedLAHypergroupoid_elem_cube_ne`, `multivaluedLAHypergroupoid_not_isAssoc`,
  `multivaluedLAHypergroupoid_subset_cube_ne`, `multivaluedLAHypergroupoid_subset_evalConst_ne`,
  `multivaluedLAHypergroupoid_subset_pow_ne`, `evalConst_eq_of_assoc`,
  `exists_distinct_powers_laGroupoid`, `exists_distinct_hopSet_powers_laHypergroupoid`,
  `exists_distinct_powers_nonemptySubset`
- `singleton_isLAHypergroupoid_iff`, `laGroupoid_induces_laHypergroupoid`,
  `singleton_magma_hom`, `forall_laGroupoid_singleton_isLeftInversive`,
  `not_exists_laGroupoid_not_singletonLAHypergroupoid`, `exists_laHypergroupoid_not_singleton`,
  `joint_nonvacuity_laHyperstructure`, `joint_nonvacuity_laHyperstructure_strict`
-/

@[expose] public section

namespace Papers.arxiv_2103_03107

open PaperLib

/-! ### Section 1: Left Almost Groupoids, Semigroups, and Ordered Semigroups -/

/-- There exists a nonempty left almost groupoid (`Hyperop.DiffMagma (Fin 3)`) whose binary
multiplication is not associative. -/
theorem exists_laGroupoid_not_semigroup :
    ∃ (S : Type) (_ : Nonempty S) (_ : LeftAlmostGroupoid S),
      ¬ ∀ a b c : S, (a * b) * c = a * (b * c) :=
  ⟨Hyperop.DiffMagma (Fin 3), ⟨Hyperop.DiffMagma.ofVal 0⟩, inferInstance,
    Hyperop.DiffMagma.not_mul_assoc ⟨1, by decide⟩⟩

/-- There exists a nonempty semigroup (`Hyperop.LeftZeroMagma Bool`) whose binary multiplication
does not satisfy the left inversive law. -/
theorem exists_semigroup_not_laGroupoid :
    ∃ (S : Type) (_ : Nonempty S) (_ : Semigroup S),
      ¬ Hyperop.IsLeftInversiveMul (fun a b : S ↦ a * b) :=
  ⟨Hyperop.LeftZeroMagma Bool, ⟨Hyperop.LeftZeroMagma.ofVal false⟩, inferInstance,
    Hyperop.LeftZeroMagma.not_isLeftInversiveMul⟩

/-- Neither the class of left almost groupoids nor the class of semigroups is contained in the
other. -/
theorem neither_subvariety_semigroup_laGroupoid :
    (∃ (S₁ : Type) (_ : Nonempty S₁) (_ : LeftAlmostGroupoid S₁),
      ¬ ∀ a b c : S₁, (a * b) * c = a * (b * c)) ∧
    (∃ (S₂ : Type) (_ : Nonempty S₂) (_ : Semigroup S₂),
      ¬ Hyperop.IsLeftInversiveMul (fun a b : S₂ ↦ a * b)) :=
  ⟨exists_laGroupoid_not_semigroup, exists_semigroup_not_laGroupoid⟩

/-- Every commutative semigroup satisfies the left inversive law
`(a * b) * c = (c * b) * a`. -/
theorem commSemigroup_isLeftInversiveMul (S : Type*) [CommSemigroup S] :
    Hyperop.IsLeftInversiveMul (fun a b : S ↦ a * b) :=
  Hyperop.isLeftInversiveMul_iff.mpr (CommSemigroup.toLeftAlmostGroupoid S).mul_left_inversive

/-- Every commutative semigroup canonically forms a `LeftAlmostGroupoid`. -/
@[instance_reducible]
def commSemigroup_toLeftAlmostGroupoid (S : Type*) [CommSemigroup S] : LeftAlmostGroupoid S :=
  CommSemigroup.toLeftAlmostGroupoid S

/-- Every `LeftAlmostGroupoid` satisfies `(a * b) * (c * d) = (a * c) * (b * d)`. -/
theorem laGroupoid_medial {S : Type*} [LeftAlmostGroupoid S] (a b c d : S) :
    (a * b) * (c * d) = (a * c) * (b * d) :=
  LeftAlmostGroupoid.mul_medial a b c d

/-- In a `LeftAlmostGroupoid` with left identity `e`, `a * (b * c) = b * (a * c)`. -/
theorem laGroupoid_left_comm_of_left_id {S : Type*} [LeftAlmostGroupoid S]
    {e : S} (he : ∀ x : S, e * x = x) (a b c : S) :
    a * (b * c) = b * (a * c) :=
  LeftAlmostGroupoid.mul_left_comm_of_left_id he a b c

/-- In a `LeftAlmostGroupoid` with two-sided identity `e`, multiplication is commutative. -/
theorem laGroupoid_comm_of_id {S : Type*} [LeftAlmostGroupoid S]
    {e : S} (hel : ∀ x : S, e * x = x) (her : ∀ x : S, x * e = x) (a b : S) :
    a * b = b * a :=
  LeftAlmostGroupoid.mul_comm_of_id hel her a b

/-- In a `LeftAlmostGroupoid` with two-sided identity `e`, multiplication is associative. -/
theorem laGroupoid_assoc_of_id {S : Type*} [LeftAlmostGroupoid S]
    {e : S} (hel : ∀ x : S, e * x = x) (her : ∀ x : S, x * e = x) (a b c : S) :
    (a * b) * c = a * (b * c) :=
  LeftAlmostGroupoid.mul_assoc_of_id hel her a b c

/-- A `LeftAlmostGroupoid` equipped with a two-sided identity `e` forms a `CommMonoid`. -/
@[instance_reducible]
def laGroupoid_toCommMonoid (S : Type*) [LeftAlmostGroupoid S]
    (e : S) (hel : ∀ x : S, e * x = x) (her : ∀ x : S, x * e = x) : CommMonoid S :=
  LeftAlmostGroupoid.toCommMonoid S e hel her

/-- In any partially ordered semigroup `(S, *, ≤)`, multiplication is both associative and
order-compatible: `a₁ ≤ a₂`, `b₁ ≤ b₂`, and `c₁ ≤ c₂` imply `(a₁ * b₁) * c₁ ≤ a₂ * (b₂ * c₂)`. -/
theorem orderedSemigroup_mul_le_mul_assoc {S : Type*} [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] {a₁ a₂ b₁ b₂ c₁ c₂ : S}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    (a₁ * b₁) * c₁ ≤ a₂ * (b₂ * c₂) := by
  rw [mul_assoc]
  exact le_trans
    (CovariantClass.elim (μ := fun x y : S ↦ x * y) a₁
      (le_trans (CovariantClass.elim (μ := fun x y : S ↦ x * y) b₁ hc)
        (CovariantClass.elim (μ := Function.swap (· * ·)) c₂ hb)))
    (CovariantClass.elim (μ := Function.swap (· * ·)) (b₂ * c₂) ha)

/-- No nonempty partially ordered semigroup `(S, *, ≤)` can fail associativity. -/
theorem not_exists_nonAssociative_orderedSemigroup.{u} :
    ¬ ∃ (S : Type u) (_ : Nonempty S) (_ : Semigroup S) (_ : PartialOrder S)
      (_ : MulLeftMono S) (_ : MulRightMono S),
      ¬ ∀ a b c : S, (a * b) * c = a * (b * c) := by
  rintro ⟨S, _, _, _, _, _, h⟩
  exact h mul_assoc

/-- Ordered magma wrapper on `ℤ` with inherited partial order and affine multiplication
`x * y = x + 2 * y`, witnessing a non-associative partially ordered magma. -/
@[ext]
structure AffineOrderedMagma where
  /-- Wrap an integer into `AffineOrderedMagma`. -/
  ofVal ::
  /-- Underlying integer in `AffineOrderedMagma`. -/
  val : ℤ

namespace AffineOrderedMagma

/-- Unwrapping `AffineOrderedMagma.ofVal x` recovers `x`. -/
@[simp] theorem val_ofVal (x : ℤ) : (ofVal x).val = x := rfl

/-- Re-wrapping the underlying integer of `AffineOrderedMagma` yields the same element. -/
@[simp] theorem ofVal_val (x : AffineOrderedMagma) : ofVal x.val = x := rfl

/-- `AffineOrderedMagma` is nonempty, inhabited by `0`. -/
instance instNonempty : Nonempty AffineOrderedMagma := ⟨ofVal 0⟩

/-- Partial order on `AffineOrderedMagma` inherited from `ℤ`. -/
instance instPartialOrder : PartialOrder AffineOrderedMagma where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := AffineOrderedMagma.ext (le_antisymm h₁ h₂)

/-- Order characterization in `AffineOrderedMagma`: `x ≤ y ↔ x.val ≤ y.val`. -/
@[simp, grind =] theorem le_iff (x y : AffineOrderedMagma) : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

/-- Strict order characterization in `AffineOrderedMagma`: `x < y ↔ x.val < y.val`. -/
@[simp, grind =] theorem lt_iff (x y : AffineOrderedMagma) : x < y ↔ x.val < y.val := Iff.rfl

/-- Affine binary multiplication on `AffineOrderedMagma`: `x * y = x + 2 * y`. -/
instance instMul : Mul AffineOrderedMagma where
  mul x y := ofVal (x.val + 2 * y.val)

/-- Underlying integer of a product in `AffineOrderedMagma`. -/
@[simp, grind =] theorem val_mul (x y : AffineOrderedMagma) :
    (x * y).val = x.val + 2 * y.val := rfl

/-- Left multiplication in `AffineOrderedMagma` is monotone. -/
instance instMulLeftMono : MulLeftMono AffineOrderedMagma where
  elim x y₁ y₂ h := show x.val + 2 * y₁.val ≤ x.val + 2 * y₂.val by
    have : y₁.val ≤ y₂.val := h; omega

/-- Right multiplication in `AffineOrderedMagma` is monotone. -/
instance instMulRightMono : MulRightMono AffineOrderedMagma where
  elim y x₁ x₂ h := show x₁.val + 2 * y.val ≤ x₂.val + 2 * y.val by
    have : x₁.val ≤ x₂.val := h; omega

/-- Multiplication in `AffineOrderedMagma` fails associativity: `(0 * 0) * 1 ≠ 0 * (0 * 1)`. -/
theorem not_mul_assoc : ¬ ∀ a b c : AffineOrderedMagma, (a * b) * c = a * (b * c) := by
  intro hass
  have h := congrArg val (hass (ofVal 0) (ofVal 0) (ofVal 1))
  simp only [val_mul] at h; omega

end AffineOrderedMagma

/-- There exists a nonempty partially ordered magma (`AffineOrderedMagma`) whose multiplication is
not associative, contrasting with `not_exists_nonAssociative_orderedSemigroup`. -/
theorem exists_nonAssociative_orderedMagma :
    ∃ (S : Type) (_ : Nonempty S) (_ : Mul S) (_ : PartialOrder S)
      (_ : MulLeftMono S) (_ : MulRightMono S),
      ¬ ∀ a b c : S, (a * b) * c = a * (b * c) :=
  ⟨AffineOrderedMagma, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    AffineOrderedMagma.not_mul_assoc⟩

/-- Four-element carrier `Fin 4` equipped with the nilpotent multiplication `x * y = 3` when
`x = 1` and `y = 2`, and `0` otherwise, providing a non-commutative structure that is both a
semigroup and a left almost groupoid. -/
@[ext]
structure NilpotentFourMagma where
  /-- Wrap a residue in `Fin 4` into `NilpotentFourMagma`. -/
  ofVal ::
  /-- Underlying residue in `Fin 4`. -/
  val : Fin 4

namespace NilpotentFourMagma

/-- Unwrapping `NilpotentFourMagma.ofVal x` recovers `x`. -/
@[simp] theorem val_ofVal (x : Fin 4) : (ofVal x).val = x := rfl

/-- Re-wrapping the underlying residue of `NilpotentFourMagma` yields the same element. -/
@[simp] theorem ofVal_val (x : NilpotentFourMagma) : ofVal x.val = x := rfl

/-- Canonical equivalence between `NilpotentFourMagma` and `Fin 4`. -/
def equiv : NilpotentFourMagma ≃ Fin 4 where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `NilpotentFourMagma.equiv` extracts the underlying element of `Fin 4`. -/
@[simp, grind =] theorem equiv_apply (x : NilpotentFourMagma) : equiv x = x.val := rfl

/-- Applying the inverse of `NilpotentFourMagma.equiv` wraps an element via `ofVal`. -/
@[simp, grind =] theorem equiv_symm_apply (x : Fin 4) : equiv.symm x = ofVal x := rfl

/-- Decidable equality on `NilpotentFourMagma`, inherited from `Fin 4`. -/
instance instDecidableEq : DecidableEq NilpotentFourMagma :=
  fun a b ↦ decidable_of_iff (a.val = b.val) NilpotentFourMagma.ext_iff.symm

/-- `NilpotentFourMagma` is finite of cardinality `4`, via `NilpotentFourMagma.equiv`. -/
instance instFintype : Fintype NilpotentFourMagma :=
  Fintype.ofEquiv (Fin 4) equiv.symm

/-- `NilpotentFourMagma` is nontrivial ($0 \ne 1$). -/
instance instNontrivial : Nontrivial NilpotentFourMagma :=
  ⟨⟨ofVal 0, ofVal 1, by decide⟩⟩

/-- Binary multiplication on `NilpotentFourMagma`: `x * y = 3` when `x = 1` and `y = 2`, and `0`
otherwise. -/
instance instMul : Mul NilpotentFourMagma where
  mul x y := ofVal (if x.val = 1 ∧ y.val = 2 then 3 else 0)

/-- Underlying residue of a product in `NilpotentFourMagma`. -/
@[simp, grind =] theorem val_mul (x y : NilpotentFourMagma) :
    (x * y).val = if x.val = 1 ∧ y.val = 2 then 3 else 0 := rfl

private lemma val_mul_ne_one (x y : NilpotentFourMagma) : (x * y).val ≠ 1 := by
  rw [val_mul]; split_ifs <;> decide

private lemma val_mul_ne_two (x y : NilpotentFourMagma) : (x * y).val ≠ 2 := by
  rw [val_mul]; split_ifs <;> decide

/-- Every left-associated triple product `(a * b) * c` in `NilpotentFourMagma` equals `0`. -/
theorem mul_mul_left_eq_zero (a b c : NilpotentFourMagma) : (a * b) * c = ofVal 0 := by
  ext; rw [val_mul, val_ofVal]
  split_ifs with h
  · exact absurd h.1 (val_mul_ne_one a b)
  · rfl

/-- Every right-associated triple product `a * (b * c)` in `NilpotentFourMagma` equals `0`. -/
theorem mul_mul_right_eq_zero (a b c : NilpotentFourMagma) : a * (b * c) = ofVal 0 := by
  ext; rw [val_mul, val_ofVal]
  split_ifs with h
  · exact absurd h.2 (val_mul_ne_two b c)
  · rfl

/-- `NilpotentFourMagma` forms a `Semigroup`, as every triple product vanishes. -/
instance instSemigroup : Semigroup NilpotentFourMagma where
  mul_assoc a b c := by rw [mul_mul_left_eq_zero, mul_mul_right_eq_zero]

/-- `NilpotentFourMagma` forms a `LeftAlmostGroupoid`, as every triple product vanishes. -/
instance instLeftAlmostGroupoid : LeftAlmostGroupoid NilpotentFourMagma where
  mul_left_inversive a b c := by rw [mul_mul_left_eq_zero, mul_mul_left_eq_zero]

/-- In `NilpotentFourMagma`, `1 * 2 = 3`. -/
theorem mul_one_two : ofVal 1 * ofVal 2 = ofVal 3 := by ext; rw [val_mul]; decide

/-- In `NilpotentFourMagma`, `2 * 1 = 0`. -/
theorem mul_two_one : ofVal 2 * ofVal 1 = ofVal 0 := by ext; rw [val_mul]; decide

/-- Multiplication in `NilpotentFourMagma` is not commutative (`1 * 2 = 3 ≠ 0 = 2 * 1`). -/
theorem not_comm : ¬ ∀ a b : NilpotentFourMagma, a * b = b * a := by
  intro hcomm; have h := hcomm (ofVal 1) (ofVal 2)
  rw [mul_one_two, mul_two_one] at h; exact absurd h (by decide)

end NilpotentFourMagma

/-- There exists a nontrivial carrier (`NilpotentFourMagma`) that is simultaneously a semigroup
and a left almost groupoid, yet fails commutativity. -/
theorem exists_semigroup_and_laGroupoid_not_comm :
    ∃ (S : Type) (_ : Nontrivial S) (_ : Semigroup S) (_ : LeftAlmostGroupoid S),
      ¬ ∀ a b : S, a * b = b * a :=
  ⟨NilpotentFourMagma, inferInstance, inferInstance, inferInstance, NilpotentFourMagma.not_comm⟩

/-- There exists a nonempty left almost groupoid (`NilpotentFourMagma`) that is not a commutative
semigroup. -/
theorem exists_laGroupoid_not_commSemigroup :
    ∃ (S : Type) (_ : Nonempty S) (_ : LeftAlmostGroupoid S),
      ¬ ∀ a b : S, a * b = b * a :=
  ⟨NilpotentFourMagma, ⟨NilpotentFourMagma.ofVal 0⟩, inferInstance, NilpotentFourMagma.not_comm⟩

/-! ### Section 2: Hypergroupoids, Induced Subset Product, and Left Almost Hypergroupoids -/

/-- Induced binary multiplication $A * B = \bigcup_{a \in A} \bigcup_{b \in B} (a \circ b)$ on
nonempty subsets `Hyperop.NonemptySubset H` of a hypergroupoid `H`. -/
public abbrev subsetMul {H : Type*} [Hypergroupoid H] (A B : Hyperop.NonemptySubset H) :
    Hyperop.NonemptySubset H :=
  A * B

/-- Definitional unfolding of `subsetMul` to `*` on `Hyperop.NonemptySubset H`. -/
theorem subsetMul_def {H : Type*} [Hypergroupoid H] (A B : Hyperop.NonemptySubset H) :
    subsetMul A B = A * B := rfl

/-- Underlying subset of `subsetMul A B` expressed via `Hyperop.hopSet`. -/
theorem coe_subsetMul {H : Type*} [Hypergroupoid H] (A B : Hyperop.NonemptySubset H) :
    (subsetMul A B : Set H) = Hyperop.hopSet Hypergroupoid.hop A.1 B.1 := rfl

/-- Multiplication of singleton subsets `{a} * {b}` in `Hyperop.NonemptySubset H` recovers
`Hypergroupoid.hop a b`. -/
@[grind =] theorem singleton_subsetMul_singleton {H : Type*} [Hypergroupoid H] (a b : H) :
    (Hyperop.NonemptySubset.singleton a * Hyperop.NonemptySubset.singleton b :
      Hyperop.NonemptySubset H).1 = Hypergroupoid.hop a b :=
  Hyperop.NonemptySubset.singleton_mul_singleton a b

/-- Left multiplication by a singleton `{a}` in `Hyperop.NonemptySubset H` equals
`Hyperop.hopLeft`: `{a} * B = a ∘ B`. -/
@[grind =] theorem singleton_subsetMul {H : Type*} [Hypergroupoid H]
    (a : H) (B : Hyperop.NonemptySubset H) :
    (Hyperop.NonemptySubset.singleton a * B : Set H) =
      Hyperop.hopLeft Hypergroupoid.hop a B.1 :=
  Hyperop.NonemptySubset.singleton_mul a B

/-- Right multiplication by a singleton `{b}` in `Hyperop.NonemptySubset H` equals
`Hyperop.hopRight`: `A * {b} = A ∘ b`. -/
@[grind =] theorem subsetMul_singleton {H : Type*} [Hypergroupoid H]
    (A : Hyperop.NonemptySubset H) (b : H) :
    (A * Hyperop.NonemptySubset.singleton b : Set H) =
      Hyperop.hopRight Hypergroupoid.hop A.1 b :=
  Hyperop.NonemptySubset.mul_singleton A b

/-- The nonempty subsets `Hyperop.NonemptySubset H` of a `LeftAlmostHypergroupoid H` form a
`LeftAlmostGroupoid` under setwise multiplication. -/
@[instance_reducible]
def laHypergroupoid_nonemptySubset_laGroupoid (H : Type*) [LeftAlmostHypergroupoid H] :
    LeftAlmostGroupoid (Hyperop.NonemptySubset H) :=
  LeftAlmostHypergroupoid.instLeftAlmostGroupoidNonemptySubset H

/-- Lifted subset medial law `(A * B) * (C * D) = (A * C) * (B * D)` in a
`LeftAlmostHypergroupoid H`. -/
theorem laHypergroupoid_hopSet_medial {H : Type*} [LeftAlmostHypergroupoid H]
    (A B C D : Set H) :
    Hyperop.hopSet Hypergroupoid.hop
        (Hyperop.hopSet Hypergroupoid.hop A B) (Hyperop.hopSet Hypergroupoid.hop C D) =
      Hyperop.hopSet Hypergroupoid.hop
        (Hyperop.hopSet Hypergroupoid.hop A C) (Hyperop.hopSet Hypergroupoid.hop B D) :=
  LeftAlmostHypergroupoid.hopSet_medial A B C D

/-- A hypergroupoid `(H, hop)` satisfies `Hyperop.IsLeftInversive` if and only if its nonempty
subset algebra `(Hyperop.NonemptySubset H, *)` satisfies `(A * B) * C = (C * B) * A` for all
nonempty subsets `A, B, C`. -/
theorem laHypergroupoid_iff_setwise (H : Type*) [Hypergroupoid H] :
    Hyperop.IsLeftInversive (Hypergroupoid.hop (H := H)) ↔
      ∀ A B C : Hyperop.NonemptySubset H, (A * B) * C = (C * B) * A :=
  (Hypergroupoid.isLeftInversive_iff_nonemptySubset H).trans Hyperop.isLeftInversiveMul_iff

/-- A hypergroupoid `(H, hop)` satisfies `Hyperop.IsLeftInversive` if and only if its full
powerset lifting `Hyperop.hopSet Hypergroupoid.hop` satisfies `(A * B) * C = (C * B) * A` for
all subsets `A, B, C : Set H`. -/
theorem laHypergroupoid_iff_set (H : Type*) [Hypergroupoid H] :
    Hyperop.IsLeftInversive (Hypergroupoid.hop (H := H)) ↔
      ∀ A B C : Set H,
        Hyperop.hopSet Hypergroupoid.hop (Hyperop.hopSet Hypergroupoid.hop A B) C =
          Hyperop.hopSet Hypergroupoid.hop (Hyperop.hopSet Hypergroupoid.hop C B) A :=
  Hyperop.isLeftInversive_iff_hopSet

/-- Predicate asserting the equation `(x ∘ y) * {z} = (z ∘ y) * {z}` for all `x, y, z : H`. -/
def IsLine86Hyperop {H : Type*} (hop : H → H → Set H) : Prop :=
  ∀ x y z : H, Hyperop.hopSet hop (hop x y) {z} = Hyperop.hopSet hop (hop z y) {z}

/-- Definitional unfolding of `IsLine86Hyperop`. -/
lemma isLine86Hyperop_def {H : Type*} (hop : H → H → Set H) :
    IsLine86Hyperop hop =
      ∀ x y z : H, Hyperop.hopSet hop (hop x y) {z} = Hyperop.hopSet hop (hop z y) {z} := rfl

/-- Characterization of `IsLine86Hyperop` by universal quantification over elements. -/
@[simp, grind =] theorem isLine86Hyperop_iff {H : Type*} {hop : H → H → Set H} :
    IsLine86Hyperop hop ↔
      ∀ x y z : H, Hyperop.hopSet hop (hop x y) {z} = Hyperop.hopSet hop (hop z y) {z} :=
  Iff.rfl

private lemma mem_hopSet_singletonHop_right {S : Type*} (mul : S → S → S) (x y z w : S) :
    w ∈ Hyperop.hopSet (Hyperop.singletonHop mul) (Hyperop.singletonHop mul x y) {z} ↔
      w = mul (mul x y) z := by
  simp only [Hyperop.mem_hopSet_iff, Hyperop.mem_singletonHop_iff, Set.mem_singleton_iff,
    exists_eq_left]

/-- The singleton hyperoperation induced by `Hyperop.DiffMagma (Fin 3)` satisfies
`Hyperop.IsLeftInversive` while failing `IsLine86Hyperop`. -/
theorem exists_leftInversive_not_line86 :
    Hyperop.IsLeftInversive
      (@Hypergroupoid.hop (Hyperop.DiffMagma (Fin 3))
        (Hyperop.singletonHypergroupoid (fun x y : Hyperop.DiffMagma (Fin 3) ↦ x * y))) ∧
    ¬ IsLine86Hyperop
      (@Hypergroupoid.hop (Hyperop.DiffMagma (Fin 3))
        (Hyperop.singletonHypergroupoid (fun x y : Hyperop.DiffMagma (Fin 3) ↦ x * y))) := by
  refine ⟨(Hyperop.isLeftInversive_singletonHop_iff _).mpr
    (LeftAlmostGroupoid.isLeftInversiveMul (Hyperop.DiffMagma (Fin 3))), ?_⟩
  intro h86
  let mul : Hyperop.DiffMagma (Fin 3) → Hyperop.DiffMagma (Fin 3) → Hyperop.DiffMagma (Fin 3) :=
    (· * ·)
  have hspec := isLine86Hyperop_iff.mp h86
    (Hyperop.DiffMagma.ofVal 1) (Hyperop.DiffMagma.ofVal 0) (Hyperop.DiffMagma.ofVal 0)
  have hmem : Hyperop.DiffMagma.ofVal (1 : Fin 3) ∈
      Hyperop.hopSet (Hyperop.singletonHop mul)
        (Hyperop.singletonHop mul (Hyperop.DiffMagma.ofVal 1) (Hyperop.DiffMagma.ofVal 0))
        {Hyperop.DiffMagma.ofVal 0} := by
    rw [mem_hopSet_singletonHop_right]; ext; simp only [mul, Hyperop.DiffMagma.val_mul]; decide
  have hmemR : Hyperop.DiffMagma.ofVal (1 : Fin 3) ∈
      Hyperop.hopSet (Hyperop.singletonHop mul)
        (Hyperop.singletonHop mul (Hyperop.DiffMagma.ofVal 0) (Hyperop.DiffMagma.ofVal 0))
        {Hyperop.DiffMagma.ofVal 0} := hspec ▸ hmem
  rw [mem_hopSet_singletonHop_right] at hmemR
  have hv := congrArg Hyperop.DiffMagma.val hmemR
  simp only [mul, Hyperop.DiffMagma.val_mul] at hv; exact absurd hv (by decide)

/-- The total singleton hyperoperation `hop x y = {y}` on `Bool` satisfies `IsLine86Hyperop`
while failing `Hyperop.IsLeftInversive`, completing the independence of the two laws. -/
theorem exists_line86_not_leftInversive :
    ∃ (H : Type) (_ : Nonempty H) (hop : H → H → Set H),
      Hyperop.IsTotal hop ∧ IsLine86Hyperop hop ∧ ¬ Hyperop.IsLeftInversive hop := by
  refine ⟨Bool, ⟨false⟩, fun _ y ↦ {y}, fun _ y ↦ Set.singleton_nonempty y, ?_, ?_⟩
  · intro x y z; simp only [Hyperop.hopSet_singleton_singleton]
  · intro h; have hft := h false false true
    simp only [Hyperop.hopSet_singleton_singleton, Set.singleton_eq_singleton_iff] at hft
    exact Bool.false_ne_true hft.symm

/-! ### Section 3: Non-Associativity of `*` and Ambiguity of Iterated Powers -/

/-- Left-associated iterated binary power `leftPow mul x n`, sending `0 ↦ x` and
`k + 1 ↦ mul (leftPow mul x k) x`. -/
def leftPow {α : Type*} (mul : α → α → α) (x : α) : ℕ → α
  | 0 => x
  | k + 1 => mul (leftPow mul x k) x

/-- Base case `leftPow mul x 0 = x`. -/
@[simp, grind =] theorem leftPow_zero {α : Type*} (mul : α → α → α) (x : α) :
    leftPow mul x 0 = x := rfl

/-- Recursive step `leftPow mul x (k + 1) = mul (leftPow mul x k) x`. -/
@[simp, grind =] theorem leftPow_succ {α : Type*} (mul : α → α → α) (x : α) (k : ℕ) :
    leftPow mul x (k + 1) = mul (leftPow mul x k) x := rfl

/-- Right-associated iterated binary power `rightPow mul x n`, sending `0 ↦ x` and
`k + 1 ↦ mul x (rightPow mul x k)`. -/
def rightPow {α : Type*} (mul : α → α → α) (x : α) : ℕ → α
  | 0 => x
  | k + 1 => mul x (rightPow mul x k)

/-- Base case `rightPow mul x 0 = x`. -/
@[simp, grind =] theorem rightPow_zero {α : Type*} (mul : α → α → α) (x : α) :
    rightPow mul x 0 = x := rfl

/-- Recursive step `rightPow mul x (k + 1) = mul x (rightPow mul x k)`. -/
@[simp, grind =] theorem rightPow_succ {α : Type*} (mul : α → α → α) (x : α) (k : ℕ) :
    rightPow mul x (k + 1) = mul x (rightPow mul x k) := rfl

private lemma mul_leftPow_comm {α : Type*} (mul : α → α → α)
    (hmul : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)) (x : α) (k : ℕ) :
    mul x (leftPow mul x k) = leftPow mul x (k + 1) :=
  Nat.rec rfl (fun k ih ↦ by rw [leftPow_succ, ← hmul, ih, ← leftPow_succ mul x (k + 1)]) k

/-- When `mul` is associative, `leftPow mul x n = rightPow mul x n`. -/
theorem leftPow_eq_rightPow_of_assoc {α : Type*} (mul : α → α → α)
    (hmul : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)) (x : α) (n : ℕ) :
    leftPow mul x n = rightPow mul x n :=
  Nat.rec rfl (fun _ ih ↦ by rw [rightPow_succ, ← ih, mul_leftPow_comm mul hmul]) n

/-- In `Hyperop.DiffMagma (Fin 3)`, the left-associated cube `(a * a) * a` at `a = 1` differs
from the right-associated cube `a * (a * a)`. -/
theorem laGroupoid_cube_ne :
    leftPow (· * ·) (Hyperop.DiffMagma.ofVal (1 : Fin 3)) 2 ≠
      rightPow (· * ·) (Hyperop.DiffMagma.ofVal (1 : Fin 3)) 2 := by
  intro h; have hv := congrArg Hyperop.DiffMagma.val h
  simp only [leftPow_succ, leftPow_zero, rightPow_succ, rightPow_zero,
    Hyperop.DiffMagma.val_mul] at hv
  exact absurd hv (by decide)

/-- In the genuinely multivalued left almost hypergroupoid `Hyperop.ParityShift6`, the
elementwise cube satisfies `(1 ∘ 1) * {1} ≠ {1} * (1 ∘ 1)`. -/
theorem multivaluedLAHypergroupoid_elem_cube_ne :
    Hyperop.hopSet Hypergroupoid.hop
        (Hypergroupoid.hop (Hyperop.ParityShift6.ofVal 1) (Hyperop.ParityShift6.ofVal 1))
        {Hyperop.ParityShift6.ofVal 1} ≠
      Hyperop.hopSet Hypergroupoid.hop
        {Hyperop.ParityShift6.ofVal 1}
        (Hypergroupoid.hop (Hyperop.ParityShift6.ofVal 1) (Hyperop.ParityShift6.ofVal 1)) :=
  Hyperop.ParityShift6.elem_cube_ne

/-- The hyperoperation of `Hyperop.ParityShift6` is not associative. -/
theorem multivaluedLAHypergroupoid_not_isAssoc :
    ¬ Hyperop.IsAssoc (Hypergroupoid.hop (H := Hyperop.ParityShift6)) :=
  fun hassoc ↦ multivaluedLAHypergroupoid_elem_cube_ne
    (Hyperop.isAssoc_iff_hopSet.mp hassoc
      (Hyperop.ParityShift6.ofVal 1) (Hyperop.ParityShift6.ofVal 1)
      (Hyperop.ParityShift6.ofVal 1))

/-- In the nonempty subset algebra `Hyperop.NonemptySubset Hyperop.ParityShift6`, the singleton
`A = {1}` satisfies `(A * A) * A ≠ A * (A * A)`. -/
theorem multivaluedLAHypergroupoid_subset_cube_ne :
    (Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 1) *
        Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 1)) *
      Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 1) ≠
    Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 1) *
      (Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 1) *
        Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 1)) := fun h ↦
  Hyperop.ParityShift6.nonemptySubset_evalConst_ne
    (by simpa only [FreeMagma.evalConst_mul, FreeMagma.evalConst_of] using h)

/-- In `Hyperop.NonemptySubset Hyperop.ParityShift6`, the two length-$3$ parenthesized trees
in `FreeMagma Unit` evaluate to distinct subsets at `{1}`. -/
theorem multivaluedLAHypergroupoid_subset_evalConst_ne :
    FreeMagma.evalConst (· * ·)
        (Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 1))
        ((FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of ()) ≠
      FreeMagma.evalConst (· * ·)
        (Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 1))
        (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())) :=
  Hyperop.ParityShift6.nonemptySubset_evalConst_ne

/-- In `Hyperop.NonemptySubset Hyperop.ParityShift6`, `leftPow` and `rightPow` differ at `n = 2`
and `A = {1}`. -/
theorem multivaluedLAHypergroupoid_subset_pow_ne :
    leftPow (· * ·) (Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 1)) 2 ≠
      rightPow (· * ·) (Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 1)) 2 :=
  multivaluedLAHypergroupoid_subset_cube_ne

/-- Left-associated parenthesized binary tree in `FreeMagma Unit` with `k + 1` leaves. -/
def leftAssocTree : ℕ → FreeMagma Unit
  | 0 => FreeMagma.of ()
  | k + 1 => leftAssocTree k * FreeMagma.of ()

/-- Base case `leftAssocTree 0 = FreeMagma.of ()`. -/
@[simp, grind =] theorem leftAssocTree_zero : leftAssocTree 0 = FreeMagma.of () := rfl

/-- Recursive step `leftAssocTree (k + 1) = leftAssocTree k * FreeMagma.of ()`. -/
@[simp, grind =] theorem leftAssocTree_succ (k : ℕ) :
    leftAssocTree (k + 1) = leftAssocTree k * FreeMagma.of () := rfl

/-- The left-associated tree `leftAssocTree k` has `k + 1` leaves. -/
@[simp] theorem leftAssocTree_length (k : ℕ) : (leftAssocTree k).length = k + 1 :=
  Nat.rec rfl (fun _ ih ↦ by simp only [leftAssocTree_succ, FreeMagma.length, ih]) k

/-- Left-extended right-associated cube tree in `FreeMagma Unit` with `k + 3` leaves. -/
def rightCubeLeftTree : ℕ → FreeMagma Unit
  | 0 => FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())
  | k + 1 => rightCubeLeftTree k * FreeMagma.of ()

/-- Base case `rightCubeLeftTree 0 = FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())`. -/
@[simp, grind =] theorem rightCubeLeftTree_zero :
    rightCubeLeftTree 0 = FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()) := rfl

/-- Recursive step `rightCubeLeftTree (k + 1) = rightCubeLeftTree k * FreeMagma.of ()`. -/
@[simp, grind =] theorem rightCubeLeftTree_succ (k : ℕ) :
    rightCubeLeftTree (k + 1) = rightCubeLeftTree k * FreeMagma.of () := rfl

/-- The tree `rightCubeLeftTree k` has `k + 3` leaves. -/
@[simp] theorem rightCubeLeftTree_length (k : ℕ) : (rightCubeLeftTree k).length = k + 3 :=
  Nat.rec rfl (fun _ ih ↦ by simp only [rightCubeLeftTree_succ, FreeMagma.length, ih]) k

/-- In an associative magma `(α, mul)`, any two parenthesized trees `t₁, t₂ : FreeMagma Unit`
of equal leaf count evaluate to the same element at `x : α`. -/
theorem evalConst_eq_of_assoc {α : Type*} (mul : α → α → α)
    (hmul : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)) (x : α)
    {t₁ t₂ : FreeMagma Unit} (hlen : t₁.length = t₂.length) :
    FreeMagma.evalConst mul x t₁ = FreeMagma.evalConst mul x t₂ :=
  FreeMagma.evalConst_eq_of_isAssoc mul hmul x hlen

private lemma diffMagma_rightCubeLeftTree (k : ℕ) :
    FreeMagma.evalConst (· * ·) (Hyperop.DiffMagma.ofVal (1 : Fin 3))
      (rightCubeLeftTree k) = Hyperop.DiffMagma.ofVal 2 := by
  induction k with
  | zero =>
    ext; simp only [rightCubeLeftTree_zero, FreeMagma.evalConst_mul, FreeMagma.evalConst_of,
      Hyperop.DiffMagma.val_mul]; decide
  | succ k ih =>
    rw [rightCubeLeftTree_succ, FreeMagma.evalConst_mul, FreeMagma.evalConst_of, ih]
    ext; simp only [Hyperop.DiffMagma.val_mul]; decide

private lemma diffMagma_leftAssocTree_ne_two (k : ℕ) :
    (FreeMagma.evalConst (· * ·) (Hyperop.DiffMagma.ofVal (1 : Fin 3))
      (leftAssocTree (k + 2))).val ≠ 2 := by
  induction k with
  | zero =>
    simp only [leftAssocTree_succ, leftAssocTree_zero, FreeMagma.evalConst_mul,
      FreeMagma.evalConst_of, Hyperop.DiffMagma.val_mul]; decide
  | succ k ih =>
    rw [leftAssocTree_succ, FreeMagma.evalConst_mul, FreeMagma.evalConst_of,
      Hyperop.DiffMagma.val_mul]
    set v := (FreeMagma.evalConst (· * ·) (Hyperop.DiffMagma.ofVal (1 : Fin 3))
      (leftAssocTree (k + 2))).val
    have hlt : v.val < 3 := v.isLt
    have hne : v.val ≠ 2 := fun h ↦ ih (Fin.ext h)
    rcases (by omega : v.val = 0 ∨ v.val = 1) with h0 | h1
    · rw [(Fin.ext h0 : v = 0)]; decide
    · rw [(Fin.ext h1 : v = 1)]; decide

/-- For every `n ≥ 3`, there exist two parenthesized binary trees `t₁, t₂ : FreeMagma Unit` of
length `n` whose evaluations at `1` in `Hyperop.DiffMagma (Fin 3)` are distinct. -/
theorem exists_distinct_powers_laGroupoid :
    ∀ n : ℕ, 3 ≤ n → ∃ t₁ t₂ : FreeMagma Unit, t₁.length = n ∧ t₂.length = n ∧
      FreeMagma.evalConst (· * ·) (Hyperop.DiffMagma.ofVal (1 : Fin 3)) t₁ ≠
        FreeMagma.evalConst (· * ·) (Hyperop.DiffMagma.ofVal (1 : Fin 3)) t₂ := by
  intro n hn
  refine ⟨leftAssocTree (n - 3 + 2), rightCubeLeftTree (n - 3),
    by rw [leftAssocTree_length]; omega, by rw [rightCubeLeftTree_length]; omega, fun heq ↦ ?_⟩
  have hval := congrArg Hyperop.DiffMagma.val heq
  rw [diffMagma_rightCubeLeftTree (n - 3), Hyperop.DiffMagma.val_ofVal] at hval
  exact diffMagma_leftAssocTree_ne_two (n - 3) hval

private lemma parityShift6_two_mem_rightCubeLeftTree (k : ℕ) :
    Hyperop.ParityShift6.ofVal 2 ∈
      FreeMagma.evalConst (Hyperop.hopSet Hypergroupoid.hop)
        ({Hyperop.ParityShift6.ofVal 1} : Set Hyperop.ParityShift6) (rightCubeLeftTree k) := by
  induction k with
  | zero =>
    simp only [rightCubeLeftTree_zero, FreeMagma.evalConst_mul, FreeMagma.evalConst_of,
      Hyperop.hopSet_singleton_left, Hyperop.hopLeft_singleton, Hyperop.mem_hopLeft_iff,
      Hyperop.ParityShift6.hop_eq]
    exact ⟨Hyperop.ParityShift6.ofVal 0, Or.inl (by decide), Or.inr (by decide)⟩
  | succ k ih =>
    simp only [rightCubeLeftTree_succ, FreeMagma.evalConst_mul, FreeMagma.evalConst_of,
      Hyperop.hopSet_singleton_right, Hyperop.mem_hopRight_iff, Hyperop.ParityShift6.hop_eq]
    exact ⟨Hyperop.ParityShift6.ofVal 2, ih, Or.inr (by decide)⟩

private lemma parityShift6_step {a x : Hyperop.ParityShift6}
    (ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 3 ∨ a.val = 4)
    (hxa : x ∈ Hypergroupoid.hop a (Hyperop.ParityShift6.ofVal 1)) :
    x.val = 0 ∨ x.val = 1 ∨ x.val = 3 ∨ x.val = 4 := by
  rw [Hyperop.ParityShift6.hop_eq] at hxa
  rcases hxa with rfl | rfl <;> rcases ha with h | h | h | h <;> rw [h] <;> decide

private lemma parityShift6_leftAssocTree_val_mem (k : ℕ) :
    ∀ x ∈ FreeMagma.evalConst (Hyperop.hopSet Hypergroupoid.hop)
        ({Hyperop.ParityShift6.ofVal 1} : Set Hyperop.ParityShift6) (leftAssocTree (k + 2)),
      x.val = 0 ∨ x.val = 1 ∨ x.val = 3 ∨ x.val = 4 := by
  induction k with
  | zero =>
    intro x hx
    simp only [leftAssocTree_succ, leftAssocTree_zero, FreeMagma.evalConst_mul,
      FreeMagma.evalConst_of, Hyperop.hopSet_singleton_right, Hyperop.hopRight_singleton,
      Hyperop.mem_hopRight_iff] at hx
    rcases hx with ⟨a, ha, hxa⟩
    rw [Hyperop.ParityShift6.hop_eq] at ha
    rcases ha with rfl | rfl <;> exact parityShift6_step (by decide) hxa
  | succ k ih =>
    intro x hx
    rw [leftAssocTree_succ, FreeMagma.evalConst_mul, FreeMagma.evalConst_of,
      Hyperop.hopSet_singleton_right, Hyperop.mem_hopRight_iff] at hx
    rcases hx with ⟨a, ha, hxa⟩
    exact parityShift6_step (ih a ha) hxa

/-- For every `n ≥ 3`, there exist two parenthesized binary trees `t₁, t₂ : FreeMagma Unit` of
length `n` whose setwise hyperproduct evaluations at `{1}` in `Hyperop.ParityShift6` are
distinct. -/
theorem exists_distinct_hopSet_powers_laHypergroupoid :
    ∀ n : ℕ, 3 ≤ n → ∃ t₁ t₂ : FreeMagma Unit, t₁.length = n ∧ t₂.length = n ∧
      FreeMagma.evalConst (Hyperop.hopSet Hypergroupoid.hop)
          ({Hyperop.ParityShift6.ofVal 1} : Set Hyperop.ParityShift6) t₁ ≠
        FreeMagma.evalConst (Hyperop.hopSet Hypergroupoid.hop)
          ({Hyperop.ParityShift6.ofVal 1} : Set Hyperop.ParityShift6) t₂ := by
  intro n hn
  refine ⟨leftAssocTree (n - 3 + 2), rightCubeLeftTree (n - 3),
    by rw [leftAssocTree_length]; omega, by rw [rightCubeLeftTree_length]; omega, fun heq ↦ ?_⟩
  have hmem : Hyperop.ParityShift6.ofVal 2 ∈
      FreeMagma.evalConst (Hyperop.hopSet Hypergroupoid.hop)
        ({Hyperop.ParityShift6.ofVal 1} : Set Hyperop.ParityShift6)
        (leftAssocTree (n - 3 + 2)) :=
    heq ▸ parityShift6_two_mem_rightCubeLeftTree (n - 3)
  exact absurd (parityShift6_leftAssocTree_val_mem (n - 3) _ hmem) (by decide)

private lemma coe_evalConst_singleton {H : Type*} [Hypergroupoid H] (a : H)
    (t : FreeMagma Unit) :
    ((FreeMagma.evalConst (· * ·) (Hyperop.NonemptySubset.singleton a) t :
      Hyperop.NonemptySubset H) : Set H) =
      FreeMagma.evalConst (Hyperop.hopSet Hypergroupoid.hop) ({a} : Set H) t := by
  induction t using FreeMagma.recOnMul with
  | ih1 _ => rfl
  | ih2 t₁ t₂ ih₁ ih₂ =>
    simp only [FreeMagma.evalConst_mul, Hyperop.NonemptySubset.coe_mul, ih₁, ih₂]

/-- For every `n ≥ 3`, there exist two parenthesized binary trees `t₁, t₂ : FreeMagma Unit` of
length `n` whose evaluations at `{1}` in `Hyperop.NonemptySubset Hyperop.ParityShift6` are
distinct. -/
theorem exists_distinct_powers_nonemptySubset :
    ∀ n : ℕ, 3 ≤ n → ∃ t₁ t₂ : FreeMagma Unit, t₁.length = n ∧ t₂.length = n ∧
      FreeMagma.evalConst (· * ·)
          (Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 1)) t₁ ≠
        FreeMagma.evalConst (· * ·)
          (Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 1)) t₂ := by
  intro n hn
  rcases exists_distinct_hopSet_powers_laHypergroupoid n hn with ⟨t₁, t₂, ht₁, ht₂, hne⟩
  exact ⟨t₁, t₂, ht₁, ht₂, fun heq ↦ hne (by
    simpa only [coe_evalConst_singleton] using congrArg Subtype.val heq)⟩

/-! ### Section 4: Passing from Left Almost Groupoids to Left Almost Hypergroupoids -/

/-- A singleton hyperoperation `x ∘ y = {mul x y}` is left inversive iff `mul` is. -/
theorem singleton_isLAHypergroupoid_iff {S : Type*} (mul : S → S → S) :
    Hyperop.IsLeftInversive (Hyperop.singletonHop mul) ↔ Hyperop.IsLeftInversiveMul mul :=
  Hyperop.isLeftInversive_singletonHop_iff mul

/-- Every `LeftAlmostGroupoid S` canonically induces a `LeftAlmostHypergroupoid S` via
`x ∘ y = {x * y}`. -/
@[instance_reducible]
def laGroupoid_induces_laHypergroupoid (S : Type*) [LeftAlmostGroupoid S] :
    LeftAlmostHypergroupoid S :=
  LeftAlmostGroupoid.toLeftAlmostHypergroupoid S

/-- The singleton embedding `x ↦ {x}` is a magma homomorphism from `(S, mul)` into
`(Hyperop.NonemptySubset S, *)` under `Hyperop.singletonHypergroupoid mul`. -/
theorem singleton_magma_hom {S : Type*} (mul : S → S → S) (a b : S) :
    let _ := Hyperop.singletonHypergroupoid mul
    Hyperop.NonemptySubset.singleton a * Hyperop.NonemptySubset.singleton b =
      Hyperop.NonemptySubset.singleton (mul a b) := by
  let _ := Hyperop.singletonHypergroupoid mul
  apply Hyperop.NonemptySubset.ext
  simp only [Hyperop.NonemptySubset.coe_mul, Hyperop.NonemptySubset.coe_singleton,
    Hyperop.hopSet_singleton_singleton]
  rfl

/-- Every `LeftAlmostGroupoid S` induces a left inversive singleton hyperoperation. -/
theorem forall_laGroupoid_singleton_isLeftInversive (S : Type*) [LeftAlmostGroupoid S] :
    Hyperop.IsLeftInversive (Hyperop.singletonHop (fun x y : S ↦ x * y)) :=
  (singleton_isLAHypergroupoid_iff (fun x y : S ↦ x * y)).mpr
    (LeftAlmostGroupoid.isLeftInversiveMul S)

/-- No `LeftAlmostGroupoid S` fails `Hyperop.IsLeftInversive` on `x ∘ y = {x * y}`. -/
theorem not_exists_laGroupoid_not_singletonLAHypergroupoid.{u} :
    ¬ ∃ (S : Type u) (_ : LeftAlmostGroupoid S),
      ¬ Hyperop.IsLeftInversive (Hyperop.singletonHop (fun x y : S ↦ x * y)) :=
  fun ⟨S, _, h⟩ ↦ h (forall_laGroupoid_singleton_isLeftInversive S)

/-- There exists a nontrivial left almost hypergroupoid (`Hyperop.ParityShift6`) whose
hyperoperation is not induced by any single-valued binary operation `mul : H → H → H`. -/
theorem exists_laHypergroupoid_not_singleton :
    ∃ (H : Type) (_ : Nontrivial H) (inst : LeftAlmostHypergroupoid H),
      ¬ ∃ mul : H → H → H, ∀ x y : H,
        @Hypergroupoid.hop H inst.toHypergroupoid x y = Hyperop.singletonHop mul x y := by
  refine ⟨Hyperop.ParityShift6, inferInstance, inferInstance, ?_⟩
  rintro ⟨mul, hmul⟩
  rcases Hyperop.ParityShift6.hop_nontrivial
    (Hyperop.ParityShift6.ofVal 0) (Hyperop.ParityShift6.ofVal 0) with ⟨u, hu, v, hv, huv⟩
  rw [hmul] at hu hv; rw [Hyperop.mem_singletonHop_iff] at hu hv
  exact huv (hu.trans hv.symm)

/-- Joint non-vacuity witness showing that `LeftAlmostGroupoid`, `LeftAlmostHypergroupoid`,
`Hyperop.NonemptySubset`, `Hyperop.IsLeftInversive`, and `Hyperop.IsLeftInversiveMul` are
jointly inhabited on nontrivial carriers. -/
theorem joint_nonvacuity_laHyperstructure :
    ∃ (S H : Type) (_ : Nontrivial S) (_ : Nontrivial H)
      (_ : LeftAlmostGroupoid S) (_ : LeftAlmostHypergroupoid H)
      (_ : Nonempty (Hyperop.NonemptySubset H)),
      Hyperop.IsLeftInversiveMul (fun a b : S ↦ a * b) ∧
      Hyperop.IsLeftInversive (Hypergroupoid.hop (H := H)) ∧
      Hyperop.IsLeftInversiveMul (fun A B : Hyperop.NonemptySubset H ↦ A * B) :=
  ⟨Hyperop.DiffMagma (Fin 3), Hyperop.ParityShift6, inferInstance, inferInstance,
    inferInstance, inferInstance,
    ⟨Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 0)⟩,
    LeftAlmostGroupoid.isLeftInversiveMul (Hyperop.DiffMagma (Fin 3)),
    LeftAlmostHypergroupoid.isLeftInversive Hyperop.ParityShift6,
    LeftAlmostGroupoid.isLeftInversiveMul (Hyperop.NonemptySubset Hyperop.ParityShift6)⟩

/-- Strict joint non-vacuity witness showing that `LeftAlmostGroupoid`,
`LeftAlmostHypergroupoid`, and `Hyperop.NonemptySubset` are jointly inhabited on nontrivial
carriers where `S` is non-associative, every hyperproduct in `H` is nontrivial, and
`Hyperop.NonemptySubset H` is non-associative. -/
theorem joint_nonvacuity_laHyperstructure_strict :
    ∃ (S H : Type) (_ : Nontrivial S) (_ : Nontrivial H)
      (_ : LeftAlmostGroupoid S) (_ : LeftAlmostHypergroupoid H)
      (_ : Nonempty (Hyperop.NonemptySubset H)),
      Hyperop.IsLeftInversiveMul (fun a b : S ↦ a * b) ∧
      (¬ ∀ a b c : S, (a * b) * c = a * (b * c)) ∧
      Hyperop.IsLeftInversive (Hypergroupoid.hop (H := H)) ∧
      (∀ x y : H, (Hypergroupoid.hop x y).Nontrivial) ∧
      Hyperop.IsLeftInversiveMul (fun A B : Hyperop.NonemptySubset H ↦ A * B) ∧
      (¬ ∀ A B C : Hyperop.NonemptySubset H, (A * B) * C = A * (B * C)) :=
  ⟨Hyperop.DiffMagma (Fin 3), Hyperop.ParityShift6, inferInstance, inferInstance,
    inferInstance, inferInstance,
    ⟨Hyperop.NonemptySubset.singleton (Hyperop.ParityShift6.ofVal 0)⟩,
    LeftAlmostGroupoid.isLeftInversiveMul (Hyperop.DiffMagma (Fin 3)),
    Hyperop.DiffMagma.not_mul_assoc ⟨1, by decide⟩,
    LeftAlmostHypergroupoid.isLeftInversive Hyperop.ParityShift6,
    Hyperop.ParityShift6.hop_nontrivial,
    LeftAlmostGroupoid.isLeftInversiveMul (Hyperop.NonemptySubset Hyperop.ParityShift6),
    fun hass ↦ multivaluedLAHypergroupoid_subset_cube_ne (hass _ _ _)⟩

end Papers.arxiv_2103_03107
