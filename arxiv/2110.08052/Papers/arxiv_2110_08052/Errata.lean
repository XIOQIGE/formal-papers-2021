module

/- Source paper attribution (adapted work):
   Title: Dynamical IP*-sets in weak rings
   Authors: Pintu Debnath, Sayan Goswami
   Source: arXiv:2110.08052v1 (2021-10-14 LaTeX source), https://arxiv.org/abs/2110.08052v1
   Copyright: Copyright © 2021 Pintu Debnath and Sayan Goswami (retained under CC BY 4.0)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer: Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: Adapted from the source preprint as an AI-generated Lean 4 formalization.
   Non-endorsement: No endorsement by the original authors or arXiv is implied. -/

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2110_08052.DynamicalIP
public import Papers.arxiv_2110_08052.Zigzag

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Formalization Notes, Counterexamples, and Repaired References

Formalizes counterexamples to two literal discrepancies in `arXiv:2110.08052v1` (2021-10-14 LaTeX
source) together with repaired references:

1. **Literal Theorem 2.5 (`main.tex:345-350`)**: The source states the conclusion for a sum
   subsystem `y` of `x` as `FS(x) ∪ AP(x) ⊆ A` rather than `FS(y) ∪ AP(y) ⊆ A`. On the weak ring
   `(ℤ, +, *)`, the additive IP*-set `{n : ℤ | Even n}` and constant sequence `fun _ ↦ (1 : ℤ)`
   refute `fsSet x ∪ apSet x ⊆ A` (and thus the literal existential conclusion), while
   `Papers.arxiv_2110_08052.theorem_2_5_repaired` records the valid subsystem statement via
   `Papers.arxiv_2110_08052.weakRing_ipStarSet_fs_ap`.
2. **Proof step in Lemma 2.8 (`main.tex:387-393`)**: Given a measure-preserving action `T` of
   `(S, +)` on `(X, μ)` and `s, t : S`, the source proof defines `R u := T (s * u * t)` and asserts
   that `(X, μ, R)` is a measure-preserving system. When `(S, +)` has a two-sided additive
   identity `e`, Definition 1.5(3) requires `R e = id`, which can fail whenever `s * e * t ≠ e`.
   The two-element weak ring `Papers.arxiv_2110_08052.BoolJoin` (`a + b = ⟨a.val || b.val⟩`,
   `a * b = ⟨true⟩`) with unique two-sided additive identity
   `Papers.arxiv_2110_08052.zeroJoin = ⟨false⟩`, acting on `(Bool, Measure.dirac false)` via
   `T ⟨false⟩ = id` and `T ⟨true⟩ = fun _ ↦ false`, provides a finite probability measure-preserving
   action where `R u := T (⟨true⟩ * u * ⟨true⟩)` violates `R zeroJoin = id` and hence fails
   `Papers.arxiv_2110_08052.IsAddMeasurePreservingAction`. Lemma 2.8 itself holds unconditionally
   by retracting onto `{x | T (s * e * t) x = x}` with the pushforward measure along
   `T (s * e * t)`.

## Main declarations

- `Papers.arxiv_2110_08052.erratum_theorem_2_5_counterexample`,
  `Papers.arxiv_2110_08052.theorem_2_5_repaired`
- `Papers.arxiv_2110_08052.BoolJoin`, `Papers.arxiv_2110_08052.boolJoin_add_def`,
  `Papers.arxiv_2110_08052.boolJoin_add_val`, `Papers.arxiv_2110_08052.boolJoin_mul_def`,
  `Papers.arxiv_2110_08052.boolJoin_mul_val`, `Papers.arxiv_2110_08052.isWeakRing_boolJoin`,
  `Papers.arxiv_2110_08052.zeroJoin`, `Papers.arxiv_2110_08052.zeroJoin_def`,
  `Papers.arxiv_2110_08052.zeroJoin_val`, `Papers.arxiv_2110_08052.zeroJoin_is_add_identity`,
  `Papers.arxiv_2110_08052.eq_zeroJoin_of_is_add_identity`
- `Papers.arxiv_2110_08052.boolJoinAction`, `Papers.arxiv_2110_08052.boolJoinAction_def`,
  `Papers.arxiv_2110_08052.boolJoinAction_false`, `Papers.arxiv_2110_08052.boolJoinAction_true`,
  `Papers.arxiv_2110_08052.boolJoinAction_zeroJoin`,
  `Papers.arxiv_2110_08052.isAddMeasurePreservingAction_boolJoinAction`,
  `Papers.arxiv_2110_08052.erratum_lemma_2_8_proof_counterexample`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.08052v1`, 2021-10-14):
- Thm. 2.5 (`main.tex:345-350`): `Papers.arxiv_2110_08052.erratum_theorem_2_5_counterexample`,
  `Papers.arxiv_2110_08052.theorem_2_5_repaired`.
- Proof of Lem. 2.8 (`main.tex:387-393`): `Papers.arxiv_2110_08052.BoolJoin`,
  `Papers.arxiv_2110_08052.zeroJoin`, `Papers.arxiv_2110_08052.boolJoinAction`,
  `Papers.arxiv_2110_08052.isAddMeasurePreservingAction_boolJoinAction`,
  `Papers.arxiv_2110_08052.erratum_lemma_2_8_proof_counterexample`.

## Formalization notes

- **Discrepancy 1 (`main.tex:345-350`)**: Literal Theorem 2.5 writes `FS(x) ∪ AP(x) ⊆ A` instead of
  `FS(y) ∪ AP(y) ⊆ A` for the sum subsystem `y`. Counterexample:
  `Papers.arxiv_2110_08052.erratum_theorem_2_5_counterexample`; repaired theorem:
  `Papers.arxiv_2110_08052.theorem_2_5_repaired`.
- **Discrepancy 2 (`main.tex:387-393`)**: The proof of Lemma 2.8 asserts that `R u := T (s * u * t)`
  yields a measure-preserving system on `(X, μ)`. When `(S, +)` has a two-sided additive identity
  `e` and `s * e * t ≠ e`, `R e = T (s * e * t)` can fail to be `id`, violating Definition 1.5(3).
  Counterexample: `Papers.arxiv_2110_08052.erratum_lemma_2_8_proof_counterexample` over
  `Papers.arxiv_2110_08052.BoolJoin`. Lemma 2.8 itself remains valid via retracting onto
  `{x | T (s * e * t) x = x}`.
-/

@[expose] public section

namespace Papers.arxiv_2110_08052

/-! ### 1. Discrepancy 1: Literal Weak-Ring Subsystem Typo -/

section ErratumTheorem25

/-- Counterexample showing that replacing `fsSet y ∪ apSet y ⊆ A` by `fsSet x ∪ apSet x ⊆ A` fails
on the weak ring `(ℤ, +, *)` for the additive IP*-set `{n : ℤ | Even n}` and the constant sequence
`fun _ ↦ (1 : ℤ)`. -/
theorem erratum_theorem_2_5_counterexample :
    IsWeakRing ℤ ∧ IsAddIPStarSet ({n : ℤ | Even n}) ∧
      ¬ (fsSet (fun _ : ℕ+ ↦ (1 : ℤ)) ∪ apSet (fun _ : ℕ+ ↦ (1 : ℤ)) ⊆
        {n : ℤ | Even n}) ∧
      ¬ ∃ y : ℕ+ → ℤ, IsSumSubsystem y (fun _ : ℕ+ ↦ (1 : ℤ)) ∧
        fsSet (fun _ : ℕ+ ↦ (1 : ℤ)) ∪ apSet (fun _ : ℕ+ ↦ (1 : ℤ)) ⊆
          {n : ℤ | Even n} := by
  have hnot :
      ¬ (fsSet (fun _ : ℕ+ ↦ (1 : ℤ)) ∪ apSet (fun _ : ℕ+ ↦ (1 : ℤ)) ⊆ {n : ℤ | Even n}) :=
    fun hsub ↦ Int.not_even_one
      (hsub (Set.subset_union_left (apply_mem_fsSet (fun _ : ℕ+ ↦ (1 : ℤ)) 1)))
  exact ⟨isWeakRing_iff_distribClass.mpr ⟨inferInstance, inferInstance⟩,
    even_isAddIPStarSet_int, hnot, fun ⟨_, _, hsub⟩ ↦ hnot hsub⟩

/-- Repaired weak-ring finite-sum and all-product theorem: in any weak ring `(S, +, *)`, every
additive IP*-set `A ⊆ S` and every sequence `x : ℕ+ → S` admit a sum subsystem `y` of `x` with
`fsSet y ∪ apSet y ⊆ A`. -/
theorem theorem_2_5_repaired {S : Type*} [AddSemigroup S] [Semigroup S]
    [LeftDistribClass S] [RightDistribClass S] {A : Set S} (hA : IsAddIPStarSet A) :
    ∀ x : ℕ+ → S, ∃ y : ℕ+ → S, IsSumSubsystem y x ∧ fsSet y ∪ apSet y ⊆ A :=
  fun x ↦ weakRing_ipStarSet_fs_ap hA x

end ErratumTheorem25

/-! ### 2. Two-Element Weak Ring `BoolJoin` -/

section BoolJoinModel

/-- Two-element weak ring on `Bool` with Boolean disjunction as addition and constant `true` as
multiplication. -/
@[ext]
structure BoolJoin where
  /-- The underlying Boolean value. -/
  val : Bool
  deriving DecidableEq

/-- Semigroup addition `a + b = ⟨a.val || b.val⟩` on `Combinatorics.BoolJoin`. -/
instance instAddSemigroupBoolJoin : AddSemigroup BoolJoin where
  add a b := ⟨a.val || b.val⟩
  add_assoc a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl

/-- Constant semigroup multiplication `a * b = ⟨true⟩` on `Combinatorics.BoolJoin`. -/
instance instSemigroupBoolJoin : Semigroup BoolJoin where
  mul _ _ := ⟨true⟩
  mul_assoc _ _ _ := rfl

/-- Left distributivity of constant `⟨true⟩` multiplication over disjunction on
`Combinatorics.BoolJoin`. -/
instance instLeftDistribClassBoolJoin : LeftDistribClass BoolJoin where
  left_distrib _ _ _ := rfl

/-- Right distributivity of constant `⟨true⟩` multiplication over disjunction on
`Combinatorics.BoolJoin`. -/
instance instRightDistribClassBoolJoin : RightDistribClass BoolJoin where
  right_distrib _ _ _ := rfl

/-- Definitional expansion of addition on `Combinatorics.BoolJoin`. -/
theorem boolJoin_add_def (a b : BoolJoin) : a + b = ⟨a.val || b.val⟩ := rfl

/-- Evaluation of `(a + b).val` in `Combinatorics.BoolJoin`. -/
@[simp, grind =]
theorem boolJoin_add_val (a b : BoolJoin) : (a + b).val = (a.val || b.val) := rfl

/-- Definitional expansion of multiplication on `Combinatorics.BoolJoin`. -/
theorem boolJoin_mul_def (a b : BoolJoin) : a * b = ⟨true⟩ := rfl

/-- Evaluation of `(a * b).val` in `Combinatorics.BoolJoin`. -/
@[simp, grind =]
theorem boolJoin_mul_val (a b : BoolJoin) : (a * b).val = true := rfl

/-- `Combinatorics.BoolJoin` is a two-sided weak ring. -/
theorem isWeakRing_boolJoin : IsWeakRing BoolJoin :=
  isWeakRing_iff_distribClass.mpr ⟨inferInstance, inferInstance⟩

/-- The canonical two-sided additive identity `⟨false⟩` of `Combinatorics.BoolJoin`. -/
def zeroJoin : BoolJoin := ⟨false⟩

/-- Definitional expansion of `Combinatorics.zeroJoin`. -/
theorem zeroJoin_def : zeroJoin = ⟨false⟩ := rfl

/-- Evaluation of `Combinatorics.zeroJoin.val`. -/
@[simp, grind =]
theorem zeroJoin_val : zeroJoin.val = false := rfl

/-- `Combinatorics.zeroJoin` is a two-sided additive identity in `Combinatorics.BoolJoin`. -/
theorem zeroJoin_is_add_identity (s : BoolJoin) :
    zeroJoin + s = s ∧ s + zeroJoin = s := by
  cases s with
  | mk b => cases b <;> constructor <;> rfl

/-- `Combinatorics.zeroJoin` is the unique two-sided additive identity in
`Combinatorics.BoolJoin`. -/
theorem eq_zeroJoin_of_is_add_identity {e : BoolJoin}
    (he : ∀ s : BoolJoin, e + s = s ∧ s + e = s) : e = zeroJoin := by
  have h := congrArg BoolJoin.val (he zeroJoin).1
  rw [boolJoin_add_val, zeroJoin_val, Bool.or_false] at h
  exact BoolJoin.ext h

end BoolJoinModel

/-! ### 3. Discrepancy 2: Naive Conjugate Map Failing Identity Requirement -/

section ErratumLemma28Proof

open MeasureTheory

/-- Additive action of `Papers.arxiv_2110_08052.BoolJoin` on `Bool` sending `⟨false⟩` to `id` and
`⟨true⟩` to the constant `false` map. -/
def boolJoinAction (s : BoolJoin) : Bool → Bool :=
  if s.val then fun _ ↦ false else id

/-- Definitional expansion of `Papers.arxiv_2110_08052.boolJoinAction`. -/
theorem boolJoinAction_def (s : BoolJoin) :
    boolJoinAction s = (if s.val then fun _ ↦ false else id) := rfl

/-- Evaluation of `Papers.arxiv_2110_08052.boolJoinAction` at `⟨false⟩`. -/
@[simp, grind =]
theorem boolJoinAction_false : boolJoinAction ⟨false⟩ = id := rfl

/-- Evaluation of `Papers.arxiv_2110_08052.boolJoinAction` at `⟨true⟩`. -/
@[simp, grind =]
theorem boolJoinAction_true : boolJoinAction ⟨true⟩ = fun _ ↦ false := rfl

/-- Evaluation of `Papers.arxiv_2110_08052.boolJoinAction` at `Papers.arxiv_2110_08052.zeroJoin`. -/
theorem boolJoinAction_zeroJoin : boolJoinAction zeroJoin = id := by
  rw [zeroJoin_def, boolJoinAction_false]

/-- `Papers.arxiv_2110_08052.boolJoinAction` is a measure-preserving action of
`(Papers.arxiv_2110_08052.BoolJoin, +)` on the probability space `(Bool, Measure.dirac false)`. -/
theorem isAddMeasurePreservingAction_boolJoinAction :
    IsAddMeasurePreservingAction boolJoinAction (Measure.dirac (false : Bool)) := by
  rw [isAddMeasurePreservingAction_iff]
  refine ⟨fun s ↦ ?_, fun s t ↦ ?_, fun e he ↦ ?_⟩
  · cases s with
    | mk b =>
      cases b
      · rw [boolJoinAction_false]
        exact MeasurePreserving.id _
      · rw [boolJoinAction_true]
        exact ⟨measurable_const, Measure.map_dirac' measurable_const false⟩
  · cases s with
    | mk b₁ =>
      cases t with
      | mk b₂ =>
        cases b₁ <;> cases b₂ <;> rfl
  · rw [eq_zeroJoin_of_is_add_identity he]
    exact boolJoinAction_zeroJoin

/-- Counterexample to the proof step `R u := T (s * u * t)` preserving the action axioms when the
additive semigroup of a weak ring has a two-sided additive identity `e` with `s * e * t ≠ e`: on
`(Papers.arxiv_2110_08052.BoolJoin, +, *)` acting on `(Bool, Measure.dirac false)` via
`Papers.arxiv_2110_08052.boolJoinAction`, `{false}` is a measurable set of positive measure, while
for `s = ⟨true⟩` and `t = ⟨true⟩`, `R zeroJoin ≠ id` and hence `R` is not an additive
measure-preserving action. -/
theorem erratum_lemma_2_8_proof_counterexample :
    IsWeakRing BoolJoin ∧
      IsProbabilityMeasure (Measure.dirac (false : Bool)) ∧
      IsAddMeasurePreservingAction boolJoinAction (Measure.dirac (false : Bool)) ∧
      MeasurableSet ({false} : Set Bool) ∧
      0 < (Measure.dirac (false : Bool)) {false} ∧
      (∀ s : BoolJoin, zeroJoin + s = s ∧ s + zeroJoin = s) ∧
      (fun u : BoolJoin ↦ boolJoinAction ((⟨true⟩ : BoolJoin) * u * ⟨true⟩)) zeroJoin ≠ id ∧
      ¬ IsAddMeasurePreservingAction
        (fun u : BoolJoin ↦ boolJoinAction ((⟨true⟩ : BoolJoin) * u * ⟨true⟩))
        (Measure.dirac (false : Bool)) := by
  have hmeas : MeasurableSet ({false} : Set Bool) := measurableSet_singleton false
  have hpos : 0 < (Measure.dirac (false : Bool)) {false} := by
    rw [Measure.dirac_apply' false hmeas, Set.indicator_of_mem (Set.mem_singleton false)]
    exact zero_lt_one
  have hneq :
      (fun u : BoolJoin ↦ boolJoinAction ((⟨true⟩ : BoolJoin) * u * ⟨true⟩)) zeroJoin ≠ id := by
    intro hid
    dsimp only at hid
    rw [boolJoin_mul_def, boolJoinAction_true] at hid
    exact Bool.false_ne_true (congrFun hid true)
  refine ⟨isWeakRing_boolJoin, inferInstance, isAddMeasurePreservingAction_boolJoinAction,
    hmeas, hpos, zeroJoin_is_add_identity, hneq, fun hR ↦ ?_⟩
  exact hneq (hR.identity_eq zeroJoin zeroJoin_is_add_identity)

end ErratumLemma28Proof

end Papers.arxiv_2110_08052

end
