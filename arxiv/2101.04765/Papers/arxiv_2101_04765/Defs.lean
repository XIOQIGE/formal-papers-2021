module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, Erick Moreno-Centeno,
   "Joint aggregation of cardinal and ordinal evaluations with an application to a student paper
   competition", arXiv:2101.04765 (v1), https://arxiv.org/abs/2101.04765. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.SocialChoice.SeparationDeviation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions and Formulations for Joint Cardinal–Ordinal Aggregation

This module formalizes the core mathematical definitions, optimization formulations, convexity
properties, integer relaxation bounds, and inconsistency detection mechanisms from Hochbaum and
Moreno-Centeno, *Joint aggregation of cardinal and ordinal evaluations with an application to a
student paper competition* (`arXiv:2101.04765v1`).

## Conventions

- **Cardinal ratings** (`a : K → V → Option ℝ`, `x : V → ℝ`): higher numerical values represent
  better evaluations.
- **Ordinal rankings** (`b : K → V → Option ℕ`, `scoreRank a : V → ℕ`): lower rank numbers
  (`1 = best`) represent better evaluations.

## Main declarations

- **Score-induced complete ranking**: `scoreRank`, `scoreRank_example`, `ordinalSign_scoreRank`,
  `ordinalSign_scoreRank_sub`.
- **Standalone aggregation objectives**: `npckConsensusObj`, `convexOn_npckConsensusObj`,
  `npksConsensusObj`, `npksRelaxedObj`, `convexOn_npksRelaxedObj`,
  `npksConsensusObj_int_le_npksRelaxedObj`.
- **Combined Aggregate Rating (CAT) model**: `catObjective`, `catNonlinearObjective`,
  `catObjective_eq_catNonlinearObjective`, `catConvexPenalty`, `catConvexObjective`,
  `catConvexObjective_eq_sdObjective`, `convexOn_catConvexObjective`,
  `catObjective_int_le_catConvexObjective`.
- **Inconsistency detection**: `judgeSeparationPenalty`, `judgeSeparationPenalty_eq_npckDist`,
  `objectSeparationPenalty`, `sum_objectSeparationPenalty_eq_sum_judgeSeparationPenalty`, and the
  PROMETHEE partial order `(P, T, I)` (`prometheeLiteralPref`, `prometheePref`, `prometheeTie`,
  `prometheeIncomp`, `isStrictOrder_prometheePref`, `equivalence_prometheeTie`,
  `promethee_trichotomy`, `prometheeIncomp_iff_conflict`).

## Source correspondence

Corresponds to `2013-07-02.SPC.tex` (`arXiv:2101.04765v1`):
- Section 4.1 (L718–722): `scoreRank` and `scoreRank_example`.
- Section 4.3 (`\eqref{eqn:minnpck}`): `npckConsensusObj` and `convexOn_npckConsensusObj`.
- Sections 4.4–4.5 (`\eqref{eqn:minnpks}`, `\eqref{eqn:sepkemrelaxH}`, `\eqref{eqn:sepkemrelax}`):
  `npksConsensusObj`, `npksRelaxedObj`, `convexOn_npksRelaxedObj`,
  `npksConsensusObj_int_le_npksRelaxedObj`.
- Section 5 (`\eqref{eqn:nlobj}`, `\eqref{eqn:scobj}`, `\eqref{eqn:scH}`, Remark L1024–1030):
  `catObjective`, `catNonlinearObjective`, `catObjective_eq_catNonlinearObjective`,
  `catConvexPenalty`, `catConvexObjective`, `catConvexObjective_eq_sdObjective`,
  `convexOn_catConvexObjective`, `catObjective_int_le_catConvexObjective`.
- Section 5 (L1056–1099, `\eqref{eqn:partial}`): `judgeSeparationPenalty`,
  `objectSeparationPenalty`, `prometheeLiteralPref`, `prometheePref`, `prometheeTie`,
  `prometheeIncomp`.

## Formalization Notes

In `\eqref{eqn:partial}` (L1087–1095), the stated inequalities for `a P b` compare the ordinal
consensus ranking `xo` in the same direction as the cardinal consensus rating `xc`
(`prometheeLiteralPref`), which conflicts with the paper's `1 = best` convention for `xo` and
with the analysis in Section 6 / Figure 1 (``). Both `prometheeLiteralPref`
(literal inequality) and `prometheePref` (repaired `1 = best` convention) are recorded here.
-/

public section

namespace Papers.arxiv_2101_04765

open PaperLib

/-! ### Section 1: Score-Induced Complete Ranking (`scoreRank`) -/

section ScoreRank

/-- Complete ranking induced by a score vector `a : V → α`, assigning to object `i` one plus the
number of objects in `V` with strictly higher score (`1` is best). -/
def scoreRank {V α : Type*} [Fintype V] [LinearOrder α] (a : V → α) (i : V) : ℕ :=
  1 + (Finset.univ.filter fun j : V ↦ a i < a j).card

/-- Unapplied definitional equality for `scoreRank`. -/
lemma scoreRank_def {V α : Type*} [Fintype V] [LinearOrder α] (a : V → α) :
    scoreRank a = fun i ↦ 1 + (Finset.univ.filter fun j : V ↦ a i < a j).card := by
  funext i
  rw [scoreRank]

/-- Evaluation formula for `scoreRank`. -/
@[simp]
lemma scoreRank_apply {V α : Type*} [Fintype V] [LinearOrder α] (a : V → α) (i : V) :
    scoreRank a i = 1 + (Finset.univ.filter fun j : V ↦ a i < a j).card := by
  rw [scoreRank]

/-- Every score-induced rank is at least `1`. -/
theorem one_le_scoreRank {V α : Type*} [Fintype V] [LinearOrder α] (a : V → α) (i : V) :
    1 ≤ scoreRank a i := by
  rw [scoreRank_apply]
  exact Nat.le_add_right 1 _

/-- Every score-induced rank is bounded above by the cardinality of `V`. -/
theorem scoreRank_le_card {V α : Type*} [Fintype V] [LinearOrder α] (a : V → α) (i : V) :
    scoreRank a i ≤ Fintype.card V := by
  classical
  rw [scoreRank_apply]
  have hsub :
      (Finset.univ.filter fun j : V ↦ a i < a j) ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
    rintro rfl
    exact lt_irrefl _ hj.2
  have hcard :
      (Finset.univ.filter fun j : V ↦ a i < a j).card ≤ (Finset.univ.erase i).card :=
    Finset.card_le_card hsub
  have herase : (Finset.univ.erase i).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card V := Finset.card_pos.mpr ⟨i, Finset.mem_univ i⟩
  omega

/-- A strictly higher score induces a strictly smaller (better) rank. -/
theorem scoreRank_lt_of_gt {V α : Type*} [Fintype V] [LinearOrder α]
    {a : V → α} {i j : V} (h : a j < a i) : scoreRank a i < scoreRank a j := by
  rw [scoreRank_apply, scoreRank_apply]
  refine Nat.add_lt_add_left (Finset.card_lt_card ?_) 1
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩, ?_⟩
    simp
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ k, lt_trans h hk.2⟩

/-- Equal scores induce equal ranks. -/
theorem scoreRank_eq_of_eq {V α : Type*} [Fintype V] [LinearOrder α]
    {a : V → α} {i j : V} (h : a i = a j) : scoreRank a i = scoreRank a j := by
  simp [scoreRank_apply, h]

/-- Strict rank order reverses score order: `scoreRank a i < scoreRank a j` iff `a j < a i`. -/
theorem scoreRank_lt_iff_gt {V α : Type*} [Fintype V] [LinearOrder α]
    {a : V → α} {i j : V} : scoreRank a i < scoreRank a j ↔ a j < a i := by
  constructor
  · intro hlt
    rcases lt_trichotomy (a i) (a j) with h | h | h
    · exact absurd hlt (not_lt_of_gt (scoreRank_lt_of_gt h))
    · exact absurd hlt (by rw [scoreRank_eq_of_eq h]; exact lt_irrefl _)
    · exact h
  · exact scoreRank_lt_of_gt

/-- Weak rank order reverses score order: `scoreRank a i ≤ scoreRank a j` iff `a j ≤ a i`. -/
theorem scoreRank_le_iff_ge {V α : Type*} [Fintype V] [LinearOrder α]
    {a : V → α} {i j : V} : scoreRank a i ≤ scoreRank a j ↔ a j ≤ a i := by
  rw [← not_lt, scoreRank_lt_iff_gt, not_lt]

/-- Two objects share the same induced rank if and only if they have equal scores. -/
theorem scoreRank_eq_iff {V α : Type*} [Fintype V] [LinearOrder α]
    {a : V → α} {i j : V} : scoreRank a i = scoreRank a j ↔ a i = a j := by
  rw [le_antisymm_iff, scoreRank_le_iff_ge, scoreRank_le_iff_ge, and_comm, ← le_antisymm_iff]

/-- Concrete verification of `scoreRank` on the example score vector `(4.5, 5, 3, 2.7, 3)`,
yielding the ranking `(2, 1, 3, 5, 3)`. -/
theorem scoreRank_example :
    scoreRank (![(4.5 : ℚ), 5, 3, 2.7, 3] : Fin 5 → ℚ) = (![2, 1, 3, 5, 3] : Fin 5 → ℕ) := by
  ext i
  rw [scoreRank_apply, Finset.card_filter, Fin.sum_univ_five]
  fin_cases i <;> norm_num

/-- Pairwise ordinal comparison of `scoreRank a` reverses the pairwise ordinal comparison of
the underlying scores `a`. -/
theorem ordinalSign_scoreRank {V α : Type*} [Fintype V] [LinearOrder α]
    (a : V → α) (i j : V) :
    SocialChoice.ordinalSign (scoreRank a i) (scoreRank a j) =
      SocialChoice.ordinalSign (a j) (a i) := by
  rcases lt_trichotomy (a i) (a j) with h | h | h
  · rw [SocialChoice.ordinalSign_of_gt (scoreRank_lt_of_gt h), SocialChoice.ordinalSign_of_gt h]
  · rw [scoreRank_eq_of_eq h, h, SocialChoice.ordinalSign_self, SocialChoice.ordinalSign_self]
  · rw [SocialChoice.ordinalSign_of_lt (scoreRank_lt_of_gt h), SocialChoice.ordinalSign_of_lt h]

/-- Over an ordered additive commutative group `G`, the ordinal sign of `scoreRank a` agrees
with `SignType.sign (a j - a i)`. -/
theorem ordinalSign_scoreRank_sub {V G : Type*} [Fintype V]
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (a : V → G) (i j : V) :
    SocialChoice.ordinalSign (scoreRank a i) (scoreRank a j) = SignType.sign (a j - a i) := by
  rw [ordinalSign_scoreRank, SocialChoice.ordinalSign_eq_sign_sub]

/-- Over an ordered additive commutative group `G`, the ordinal sign of `scoreRank a` equals
`-SignType.sign (a i - a j)`. -/
theorem ordinalSign_scoreRank_neg_sub {V G : Type*} [Fintype V]
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (a : V → G) (i j : V) :
    SocialChoice.ordinalSign (scoreRank a i) (scoreRank a j) = -SignType.sign (a i - a j) := by
  rw [ordinalSign_scoreRank, SocialChoice.ordinalSign_swap, SocialChoice.ordinalSign_eq_sign_sub]

end ScoreRank

/-! ### Section 2: Standalone Cardinal and Ordinal Consensus Objectives -/

section ConsensusObjectives

private lemma convexOn_abs_real : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t|) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    dsimp only
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩

private lemma convexOn_smul_abs_real {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ c * |t|) := by
  simpa [smul_eq_mul] using convexOn_abs_real.smul hc

/-- Consensus rating objective: sum of Normalized Projected Cook–Kress distances from a complete
rating vector `x : V → ℝ` to all incomplete cardinal ratings `a k`. -/
noncomputable def npckConsensusObj {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) : ℝ :=
  ∑ k : K, SocialChoice.npckDist R (a k) (fun i ↦ some (x i))

/-- Unapplied definitional equality for `npckConsensusObj`. -/
lemma npckConsensusObj_def {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) :
    npckConsensusObj R a =
      fun x ↦ ∑ k : K, SocialChoice.npckDist R (a k) (fun i ↦ some (x i)) := by
  funext x
  rw [npckConsensusObj]

/-- Evaluation formula for `npckConsensusObj`. -/
@[simp]
lemma npckConsensusObj_apply {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) :
    npckConsensusObj R a x =
      ∑ k : K, SocialChoice.npckDist R (a k) (fun i ↦ some (x i)) := by
  rw [npckConsensusObj]

/-- The consensus rating objective is always nonnegative. -/
theorem npckConsensusObj_nonneg {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) :
    0 ≤ npckConsensusObj R a x := by
  rw [npckConsensusObj_apply]
  exact Finset.sum_nonneg fun k _ ↦ SocialChoice.npckDist_nonneg R _ _

/-- The consensus rating objective `npckConsensusObj R a` is convex on `V → ℝ`, as a special case
of the Separation–Deviation objective `SocialChoice.sdObjective`. -/
theorem convexOn_npckConsensusObj {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) :
    ConvexOn ℝ Set.univ (npckConsensusObj R a) := by
  let f : K → V → V → ℝ → ℝ := fun k i j t ↦
    if (a k i).isSome ∧ (a k j).isSome then
      SocialChoice.npckConst R (SocialChoice.evalDomain (a k)).card * |t|
    else 0
  have heq : npckConsensusObj R a = SocialChoice.sdObjective f (fun _ _ _ ↦ 0) a := by
    funext x
    rw [npckConsensusObj_apply]
    exact SocialChoice.npckConsensus_eq_sdObjective R a x
  rw [heq]
  refine SocialChoice.convexOn_sdObjective (fun k i j ↦ ?_)
    (fun _ _ ↦ convexOn_const (0 : ℝ) convex_univ) a
  by_cases h : (a k i).isSome ∧ (a k j).isSome
  · simp only [f, h]
    exact convexOn_smul_abs_real (SocialChoice.npckConst_nonneg R _)
  · simp only [f, h]
    exact convexOn_const (0 : ℝ) convex_univ

/-- Consensus ranking objective: sum of Normalized Projected Kemeny–Snell distances from a
complete ranking `y : V → α` to all incomplete ordinal rankings `b k`. -/
noncomputable def npksConsensusObj {K V α : Type*} [Fintype K] [Fintype V] [LinearOrder α]
    (b : K → V → Option ℕ) (y : V → α) : ℝ :=
  ∑ k : K, SocialChoice.npksDist (b k) (fun i ↦ some (y i))

/-- Unapplied definitional equality for `npksConsensusObj`. -/
lemma npksConsensusObj_def {K V α : Type*} [Fintype K] [Fintype V] [LinearOrder α]
    (b : K → V → Option ℕ) :
    npksConsensusObj (α := α) b =
      fun y ↦ ∑ k : K, SocialChoice.npksDist (b k) (fun i ↦ some (y i)) := by
  funext y
  rw [npksConsensusObj]

/-- Evaluation formula for `npksConsensusObj`. -/
@[simp]
lemma npksConsensusObj_apply {K V α : Type*} [Fintype K] [Fintype V] [LinearOrder α]
    (b : K → V → Option ℕ) (y : V → α) :
    npksConsensusObj b y =
      ∑ k : K, SocialChoice.npksDist (b k) (fun i ↦ some (y i)) := by
  rw [npksConsensusObj]

/-- The consensus ranking objective is always nonnegative. -/
theorem npksConsensusObj_nonneg {K V α : Type*} [Fintype K] [Fintype V] [LinearOrder α]
    (b : K → V → Option ℕ) (y : V → α) :
    0 ≤ npksConsensusObj b y := by
  rw [npksConsensusObj_apply]
  exact Finset.sum_nonneg fun k _ ↦ SocialChoice.npksDist_nonneg _ _

/-- Convexified relaxation of the consensus ranking objective using the piecewise-linear
penalty `SocialChoice.npksConvexPenalty`. -/
noncomputable def npksRelaxedObj {K V : Type*} [Fintype K] [Fintype V]
    (b : K → V → Option ℕ) (x : V → ℝ) : ℝ :=
  ∑ k : K, SocialChoice.npksConst (SocialChoice.evalDomain (b k)).card *
    ∑ i ∈ SocialChoice.evalDomain (b k), ∑ j ∈ SocialChoice.evalDomain (b k),
      SocialChoice.npksConvexPenalty (SocialChoice.ordinalGap (b k) i j) (x i - x j)

/-- Unapplied definitional equality for `npksRelaxedObj`. -/
lemma npksRelaxedObj_def {K V : Type*} [Fintype K] [Fintype V] (b : K → V → Option ℕ) :
    npksRelaxedObj b = fun x ↦
      ∑ k : K, SocialChoice.npksConst (SocialChoice.evalDomain (b k)).card *
        ∑ i ∈ SocialChoice.evalDomain (b k), ∑ j ∈ SocialChoice.evalDomain (b k),
          SocialChoice.npksConvexPenalty (SocialChoice.ordinalGap (b k) i j) (x i - x j) := by
  funext x
  rw [npksRelaxedObj]

/-- Evaluation formula for `npksRelaxedObj`. -/
@[simp]
lemma npksRelaxedObj_apply {K V : Type*} [Fintype K] [Fintype V]
    (b : K → V → Option ℕ) (x : V → ℝ) :
    npksRelaxedObj b x =
      ∑ k : K, SocialChoice.npksConst (SocialChoice.evalDomain (b k)).card *
        ∑ i ∈ SocialChoice.evalDomain (b k), ∑ j ∈ SocialChoice.evalDomain (b k),
          SocialChoice.npksConvexPenalty (SocialChoice.ordinalGap (b k) i j) (x i - x j) := by
  rw [npksRelaxedObj]

/-- The convexified consensus ranking objective is always nonnegative. -/
theorem npksRelaxedObj_nonneg {K V : Type*} [Fintype K] [Fintype V]
    (b : K → V → Option ℕ) (x : V → ℝ) :
    0 ≤ npksRelaxedObj b x := by
  rw [npksRelaxedObj_apply]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (SocialChoice.npksConst_nonneg _) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    SocialChoice.npksConvexPenalty_nonneg _ _

/-- Exact embedding of `npksRelaxedObj` into `SocialChoice.sdObjective` with zero cardinal
separation targets, convex piecewise-linear separation penalties, and zero deviation penalties. -/
theorem npksRelaxedObj_eq_sdObjective {K V : Type*} [Fintype K] [Fintype V]
    (b : K → V → Option ℕ) (x : V → ℝ) :
    npksRelaxedObj b x =
      SocialChoice.sdObjective
        (fun k i j t ↦
          if (b k i).isSome ∧ (b k j).isSome then
            SocialChoice.npksConst (SocialChoice.evalDomain (b k)).card *
              SocialChoice.npksConvexPenalty (SocialChoice.ordinalGap (b k) i j) t
          else 0)
        (fun _ _ _ ↦ 0) (fun _ _ ↦ none) x := by
  rw [npksRelaxedObj_apply, SocialChoice.sdObjective_def]
  simp only [Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hgap : ∀ i j : V, SocialChoice.separationGap (fun _ : V ↦ (none : Option ℝ)) i j = 0 :=
    fun _ _ ↦ by simp [SocialChoice.separationGap_def]
  simp_rw [hgap, sub_zero]
  rw [SocialChoice.evalDomain_def, Finset.sum_filter]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (b k i).isSome = true
  · simp only [hi, ↓reduceIte, true_and, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  · simp only [hi, Bool.false_eq_true, ↓reduceIte, false_and, Finset.sum_const_zero, mul_zero]

/-- The convexified consensus ranking objective `npksRelaxedObj b` is convex on `V → ℝ`. -/
theorem convexOn_npksRelaxedObj {K V : Type*} [Fintype K] [Fintype V]
    (b : K → V → Option ℕ) :
    ConvexOn ℝ Set.univ (npksRelaxedObj b) := by
  let f : K → V → V → ℝ → ℝ := fun k i j t ↦
    if (b k i).isSome ∧ (b k j).isSome then
      SocialChoice.npksConst (SocialChoice.evalDomain (b k)).card *
        SocialChoice.npksConvexPenalty (SocialChoice.ordinalGap (b k) i j) t
    else 0
  have heq : npksRelaxedObj b = SocialChoice.sdObjective f (fun _ _ _ ↦ 0) (fun _ _ ↦ none) := by
    funext x
    exact npksRelaxedObj_eq_sdObjective b x
  rw [heq]
  refine SocialChoice.convexOn_sdObjective (fun k i j ↦ ?_)
    (fun _ _ ↦ convexOn_const (0 : ℝ) convex_univ) _
  by_cases h : (b k i).isSome ∧ (b k j).isSome
  · simp only [f, h]
    simpa [smul_eq_mul] using
      (SocialChoice.convexOn_npksConvexPenalty (SocialChoice.ordinalGap (b k) i j)).smul
        (SocialChoice.npksConst_nonneg (SocialChoice.evalDomain (b k)).card)
  · simp only [f, h]
    exact convexOn_const (0 : ℝ) convex_univ

/-- For every integer vector `x : V → ℤ`, the convexified objective `npksRelaxedObj` upper-bounds
the exact NPKS consensus ranking objective `npksConsensusObj`. -/
theorem npksConsensusObj_int_le_npksRelaxedObj {K V : Type*} [Fintype K] [Fintype V]
    (b : K → V → Option ℕ) (x : V → ℤ) :
    npksConsensusObj b x ≤ npksRelaxedObj b (fun i ↦ (x i : ℝ)) := by
  rw [npksConsensusObj_apply, npksRelaxedObj_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [SocialChoice.npksDist_def, SocialChoice.commonDomain_some_right]
  refine mul_le_mul_of_nonneg_left ?_ (SocialChoice.npksConst_nonneg _)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [SocialChoice.ordinalGap_some, SocialChoice.ordinalSign_eq_sign_sub, abs_sub_comm]
  have hle := SocialChoice.npksConvexPenalty_int_ge (SocialChoice.ordinalGap (b k) i j) (x i - x j)
  simpa [Int.cast_sub] using hle

end ConsensusObjectives

/-! ### Section 3: The (CAT) Joint Aggregation Model and Convex Relaxation -/

section CATModel

private lemma ordinalGap_swap {V α : Type*} [LinearOrder α] (b : V → Option α) (i j : V) :
    SocialChoice.ordinalGap b j i = -SocialChoice.ordinalGap b i j := by
  cases hi : b i with
  | none =>
    cases hj : b j <;> simp [SocialChoice.ordinalGap_def, hi, hj]
  | some bi =>
    cases hj : b j with
    | none => simp [SocialChoice.ordinalGap_def, hi, hj]
    | some bj =>
      rw [SocialChoice.ordinalGap_of_some hj hi, SocialChoice.ordinalGap_of_some hi hj,
        SocialChoice.ordinalSign_swap]

private lemma sign_intCast_sub (m n : ℤ) :
    SignType.sign ((m : ℝ) - (n : ℝ)) = SignType.sign (m - n) := by
  have heq : (m : ℝ) - (n : ℝ) = ((m - n : ℤ) : ℝ) := by rw [Int.cast_sub]
  rw [heq]
  rcases lt_trichotomy (m - n) 0 with h | h | h
  · have h' : ((m - n : ℤ) : ℝ) < 0 := by exact_mod_cast h
    rw [sign_neg h, sign_neg h']
  · simp [h]
  · have h' : (0 : ℝ) < ((m - n : ℤ) : ℝ) := by exact_mod_cast h
    rw [sign_pos h, sign_pos h']

/-- Combined Aggregate Rating (CAT) objective: sum of NPCK rating distances from `x` to `a k`
and NPKS ranking distances from `scoreRank x` to `b k`. -/
noncomputable def catObjective {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) (x : V → ℝ) : ℝ :=
  ∑ k : K, SocialChoice.npckDist R (a k) (fun i ↦ some (x i)) +
    ∑ k : K, SocialChoice.npksDist (b k) (fun i ↦ some (scoreRank x i))

/-- Unapplied definitional equality for `catObjective`. -/
lemma catObjective_def {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) :
    catObjective R a b = fun x ↦
      ∑ k : K, SocialChoice.npckDist R (a k) (fun i ↦ some (x i)) +
        ∑ k : K, SocialChoice.npksDist (b k) (fun i ↦ some (scoreRank x i)) := by
  funext x
  rw [catObjective]

/-- Evaluation formula for `catObjective`. -/
@[simp]
lemma catObjective_apply {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) (x : V → ℝ) :
    catObjective R a b x =
      ∑ k : K, SocialChoice.npckDist R (a k) (fun i ↦ some (x i)) +
        ∑ k : K, SocialChoice.npksDist (b k) (fun i ↦ some (scoreRank x i)) := by
  rw [catObjective]

/-- The (CAT) objective is always nonnegative. -/
theorem catObjective_nonneg {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) (x : V → ℝ) :
    0 ≤ catObjective R a b x := by
  rw [catObjective_apply]
  exact add_nonneg
    (Finset.sum_nonneg fun k _ ↦ SocialChoice.npckDist_nonneg R _ _)
    (Finset.sum_nonneg fun k _ ↦ SocialChoice.npksDist_nonneg _ _)

/-- Explicit nonlinear pairwise formulation of the (CAT) objective using `SignType.sign (x i - x j)`
and reversed ordinal separation gaps `SocialChoice.ordinalGap (b k) j i`. -/
noncomputable def catNonlinearObjective {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) (x : V → ℝ) : ℝ :=
  ∑ k : K, SocialChoice.npckConst R (SocialChoice.evalDomain (a k)).card *
      ∑ i ∈ SocialChoice.evalDomain (a k), ∑ j ∈ SocialChoice.evalDomain (a k),
        |(x i - x j) - SocialChoice.separationGap (a k) i j| +
    ∑ k : K, SocialChoice.npksConst (SocialChoice.evalDomain (b k)).card *
      ∑ i ∈ SocialChoice.evalDomain (b k), ∑ j ∈ SocialChoice.evalDomain (b k),
        (1 / 2 : ℝ) *
          |((SignType.sign (x i - x j) : SignType) : ℝ) - (SocialChoice.ordinalGap (b k) j i : ℝ)|

/-- Unapplied definitional equality for `catNonlinearObjective`. -/
lemma catNonlinearObjective_def {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) :
    catNonlinearObjective R a b = fun x ↦
      ∑ k : K, SocialChoice.npckConst R (SocialChoice.evalDomain (a k)).card *
          ∑ i ∈ SocialChoice.evalDomain (a k), ∑ j ∈ SocialChoice.evalDomain (a k),
            |(x i - x j) - SocialChoice.separationGap (a k) i j| +
        ∑ k : K, SocialChoice.npksConst (SocialChoice.evalDomain (b k)).card *
          ∑ i ∈ SocialChoice.evalDomain (b k), ∑ j ∈ SocialChoice.evalDomain (b k),
            (1 / 2 : ℝ) * |((SignType.sign (x i - x j) : SignType) : ℝ) -
              (SocialChoice.ordinalGap (b k) j i : ℝ)| := by
  funext x
  rw [catNonlinearObjective]

/-- Evaluation formula for `catNonlinearObjective`. -/
@[simp]
lemma catNonlinearObjective_apply {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) (x : V → ℝ) :
    catNonlinearObjective R a b x =
      ∑ k : K, SocialChoice.npckConst R (SocialChoice.evalDomain (a k)).card *
          ∑ i ∈ SocialChoice.evalDomain (a k), ∑ j ∈ SocialChoice.evalDomain (a k),
            |(x i - x j) - SocialChoice.separationGap (a k) i j| +
        ∑ k : K, SocialChoice.npksConst (SocialChoice.evalDomain (b k)).card *
          ∑ i ∈ SocialChoice.evalDomain (b k), ∑ j ∈ SocialChoice.evalDomain (b k),
            (1 / 2 : ℝ) * |((SignType.sign (x i - x j) : SignType) : ℝ) -
              (SocialChoice.ordinalGap (b k) j i : ℝ)| := by
  rw [catNonlinearObjective]

/-- Exact algebraic equivalence between `catObjective` and `catNonlinearObjective`: reversing
`b k` from `(i, j)` to `(j, i)` accounts for the opposite polarity between cardinal ratings
(`high = best`) and ordinal rankings (`1 = best`). -/
theorem catObjective_eq_catNonlinearObjective {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) (x : V → ℝ) :
    catObjective R a b x = catNonlinearObjective R a b x := by
  rw [catObjective_apply, catNonlinearObjective_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SocialChoice.npckDist_def, SocialChoice.commonDomain_some_right]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SocialChoice.separationGap_some, abs_sub_comm]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SocialChoice.npksDist_def, SocialChoice.commonDomain_some_right]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [SocialChoice.ordinalGap_some, ordinalSign_scoreRank_neg_sub, ordinalGap_swap (b k) j i]
    have hneg1 : ((-SignType.sign (x i - x j) : SignType) : ℝ) =
        -((SignType.sign (x i - x j) : SignType) : ℝ) := SignType.coe_neg _
    have hneg2 : ((-SocialChoice.ordinalGap (b k) j i : SignType) : ℝ) =
        -(SocialChoice.ordinalGap (b k) j i : ℝ) := SignType.coe_neg _
    rw [hneg1, hneg2]
    rw [show -(SocialChoice.ordinalGap (b k) j i : ℝ) -
        (-((SignType.sign (x i - x j) : SignType) : ℝ)) =
      ((SignType.sign (x i - x j) : SignType) : ℝ) -
        (SocialChoice.ordinalGap (b k) j i : ℝ) by ring]

/-- Convexified pairwise ordinal penalty `h_{ij}(z)` for the (CAT) model, matching
`SocialChoice.npksConvexPenalty` evaluated at the reversed ordinal gap `ordinalGap b j i`. -/
noncomputable def catConvexPenalty {V : Type*} (b : V → Option ℕ) (i j : V) (z : ℝ) : ℝ :=
  SocialChoice.npksConvexPenalty (SocialChoice.ordinalGap b j i) z

/-- Unapplied definitional equality for `catConvexPenalty`. -/
lemma catConvexPenalty_def {V : Type*} (b : V → Option ℕ) (i j : V) :
    catConvexPenalty b i j = fun z ↦
      SocialChoice.npksConvexPenalty (SocialChoice.ordinalGap b j i) z := by
  funext z
  rw [catConvexPenalty]

/-- Evaluation formula for `catConvexPenalty`. -/
@[simp]
lemma catConvexPenalty_apply {V : Type*} (b : V → Option ℕ) (i j : V) (z : ℝ) :
    catConvexPenalty b i j z =
      SocialChoice.npksConvexPenalty (SocialChoice.ordinalGap b j i) z := by
  rw [catConvexPenalty]

/-- The (CAT) convexified pairwise penalty is always nonnegative. -/
theorem catConvexPenalty_nonneg {V : Type*} (b : V → Option ℕ) (i j : V) (z : ℝ) :
    0 ≤ catConvexPenalty b i j z := by
  rw [catConvexPenalty_apply]
  exact SocialChoice.npksConvexPenalty_nonneg _ _

/-- The (CAT) convexified pairwise penalty `catConvexPenalty b i j` is convex on `ℝ`. -/
theorem convexOn_catConvexPenalty {V : Type*} (b : V → Option ℕ) (i j : V) :
    ConvexOn ℝ Set.univ (catConvexPenalty b i j) := by
  rw [catConvexPenalty_def]
  exact SocialChoice.convexOn_npksConvexPenalty _

/-- Convexified (CAT) objective obtained by replacing the discontinuous sign-comparison penalty in
`catNonlinearObjective` with `catConvexPenalty`. -/
noncomputable def catConvexObjective {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) (x : V → ℝ) : ℝ :=
  ∑ k : K, SocialChoice.npckConst R (SocialChoice.evalDomain (a k)).card *
      ∑ i ∈ SocialChoice.evalDomain (a k), ∑ j ∈ SocialChoice.evalDomain (a k),
        |(x i - x j) - SocialChoice.separationGap (a k) i j| +
    ∑ k : K, SocialChoice.npksConst (SocialChoice.evalDomain (b k)).card *
      ∑ i ∈ SocialChoice.evalDomain (b k), ∑ j ∈ SocialChoice.evalDomain (b k),
        catConvexPenalty (b k) i j (x i - x j)

/-- Unapplied definitional equality for `catConvexObjective`. -/
lemma catConvexObjective_def {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) :
    catConvexObjective R a b = fun x ↦
      ∑ k : K, SocialChoice.npckConst R (SocialChoice.evalDomain (a k)).card *
          ∑ i ∈ SocialChoice.evalDomain (a k), ∑ j ∈ SocialChoice.evalDomain (a k),
            |(x i - x j) - SocialChoice.separationGap (a k) i j| +
        ∑ k : K, SocialChoice.npksConst (SocialChoice.evalDomain (b k)).card *
          ∑ i ∈ SocialChoice.evalDomain (b k), ∑ j ∈ SocialChoice.evalDomain (b k),
            catConvexPenalty (b k) i j (x i - x j) := by
  funext x
  rw [catConvexObjective]

/-- Evaluation formula for `catConvexObjective`. -/
@[simp]
lemma catConvexObjective_apply {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) (x : V → ℝ) :
    catConvexObjective R a b x =
      ∑ k : K, SocialChoice.npckConst R (SocialChoice.evalDomain (a k)).card *
          ∑ i ∈ SocialChoice.evalDomain (a k), ∑ j ∈ SocialChoice.evalDomain (a k),
            |(x i - x j) - SocialChoice.separationGap (a k) i j| +
        ∑ k : K, SocialChoice.npksConst (SocialChoice.evalDomain (b k)).card *
          ∑ i ∈ SocialChoice.evalDomain (b k), ∑ j ∈ SocialChoice.evalDomain (b k),
            catConvexPenalty (b k) i j (x i - x j) := by
  rw [catConvexObjective]

/-- The convexified (CAT) objective is always nonnegative. -/
theorem catConvexObjective_nonneg {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) (x : V → ℝ) :
    0 ≤ catConvexObjective R a b x := by
  rw [catConvexObjective_apply]
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (SocialChoice.npckConst_nonneg R _) ?_
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (SocialChoice.npksConst_nonneg _) ?_
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ catConvexPenalty_nonneg _ _ _ _

/-- Exact embedding of `catConvexObjective` into the Separation–Deviation objective
`SocialChoice.sdObjective` over `K ⊕ K` (cardinal and ordinal evaluators), with convex
separation penalty functions and zero deviation penalties. -/
theorem catConvexObjective_eq_sdObjective {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) (x : V → ℝ) :
    catConvexObjective R a b x =
      SocialChoice.sdObjective
        (fun k i j t ↦
          match k with
          | Sum.inl k' =>
            if (a k' i).isSome ∧ (a k' j).isSome then
              SocialChoice.npckConst R (SocialChoice.evalDomain (a k')).card * |t|
            else 0
          | Sum.inr k' =>
            if (b k' i).isSome ∧ (b k' j).isSome then
              SocialChoice.npksConst (SocialChoice.evalDomain (b k')).card *
                catConvexPenalty (b k') i j t
            else 0)
        (fun (_ : K ⊕ K) _ _ ↦ 0)
        (Sum.elim a (fun (_ : K) _ ↦ none))
        x := by
  rw [catConvexObjective_apply, SocialChoice.sdObjective_def]
  simp only [Finset.sum_const_zero, add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SocialChoice.evalDomain_def, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (a k i).isSome = true
    · simp only [hi, ↓reduceIte, true_and, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, false_and, Finset.sum_const_zero, mul_zero]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hgap : ∀ i j : V, SocialChoice.separationGap (fun _ : V ↦ (none : Option ℝ)) i j = 0 :=
      fun _ _ ↦ by simp [SocialChoice.separationGap_def]
    simp_rw [hgap, sub_zero]
    rw [SocialChoice.evalDomain_def, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (b k i).isSome = true
    · simp only [hi, ↓reduceIte, true_and, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, false_and, Finset.sum_const_zero, mul_zero]

/-- The convexified (CAT) objective `catConvexObjective R a b` is convex on `V → ℝ`, establishing
its Separation–Deviation convex structure. -/
theorem convexOn_catConvexObjective {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) :
    ConvexOn ℝ Set.univ (catConvexObjective R a b) := by
  let f : K ⊕ K → V → V → ℝ → ℝ := fun k i j t ↦
    match k with
    | Sum.inl k' =>
      if (a k' i).isSome ∧ (a k' j).isSome then
        SocialChoice.npckConst R (SocialChoice.evalDomain (a k')).card * |t|
      else 0
    | Sum.inr k' =>
      if (b k' i).isSome ∧ (b k' j).isSome then
        SocialChoice.npksConst (SocialChoice.evalDomain (b k')).card *
          catConvexPenalty (b k') i j t
      else 0
  have heq : catConvexObjective R a b =
      SocialChoice.sdObjective f (fun _ _ _ ↦ 0) (Sum.elim a (fun _ _ ↦ none)) := by
    funext x
    exact catConvexObjective_eq_sdObjective R a b x
  rw [heq]
  refine SocialChoice.convexOn_sdObjective (fun k i j ↦ ?_)
    (fun _ _ ↦ convexOn_const (0 : ℝ) convex_univ) _
  cases k with
  | inl k' =>
    dsimp only [f]
    by_cases h : (a k' i).isSome ∧ (a k' j).isSome
    · simp only [h]
      exact convexOn_smul_abs_real (SocialChoice.npckConst_nonneg R _)
    · simp only [h]
      exact convexOn_const (0 : ℝ) convex_univ
  | inr k' =>
    dsimp only [f]
    by_cases h : (b k' i).isSome ∧ (b k' j).isSome
    · simp only [h]
      simpa [smul_eq_mul] using
        (convexOn_catConvexPenalty (b k') i j).smul (SocialChoice.npksConst_nonneg _)
    · simp only [h]
      exact convexOn_const (0 : ℝ) convex_univ

/-- For every integer score vector `x : V → ℤ`, the convexified (CAT) objective
`catConvexObjective` upper-bounds the exact (CAT) objective `catObjective`. -/
theorem catObjective_int_le_catConvexObjective {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (b : K → V → Option ℕ) (x : V → ℤ) :
    catObjective R a b (fun i ↦ (x i : ℝ)) ≤ catConvexObjective R a b (fun i ↦ (x i : ℝ)) := by
  rw [catObjective_eq_catNonlinearObjective, catNonlinearObjective_apply, catConvexObjective_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (SocialChoice.npksConst_nonneg _)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [sign_intCast_sub (x i) (x j), catConvexPenalty_apply]
  have hle :=
    SocialChoice.npksConvexPenalty_int_ge (SocialChoice.ordinalGap (b k) j i) (x i - x j)
  simpa [Int.cast_sub] using hle

end CATModel

/-! ### Section 4: Inconsistency Detection Mechanisms -/

section InconsistencyDetection

/-- Separation-penalty contribution of judge `k` relative to an aggregate rating vector `x`. -/
noncomputable def judgeSeparationPenalty {K V : Type*} [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) (k : K) : ℝ :=
  SocialChoice.npckConst R (SocialChoice.evalDomain (a k)).card *
    ∑ i ∈ SocialChoice.evalDomain (a k), ∑ j ∈ SocialChoice.evalDomain (a k),
      |(x i - x j) - SocialChoice.separationGap (a k) i j|

/-- Unapplied definitional equality for `judgeSeparationPenalty`. -/
lemma judgeSeparationPenalty_def {K V : Type*} [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) :
    judgeSeparationPenalty R a x = fun k ↦
      SocialChoice.npckConst R (SocialChoice.evalDomain (a k)).card *
        ∑ i ∈ SocialChoice.evalDomain (a k), ∑ j ∈ SocialChoice.evalDomain (a k),
          |(x i - x j) - SocialChoice.separationGap (a k) i j| := by
  funext k
  rw [judgeSeparationPenalty]

/-- Evaluation formula for `judgeSeparationPenalty`. -/
@[simp]
lemma judgeSeparationPenalty_apply {K V : Type*} [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) (k : K) :
    judgeSeparationPenalty R a x k =
      SocialChoice.npckConst R (SocialChoice.evalDomain (a k)).card *
        ∑ i ∈ SocialChoice.evalDomain (a k), ∑ j ∈ SocialChoice.evalDomain (a k),
          |(x i - x j) - SocialChoice.separationGap (a k) i j| := by
  rw [judgeSeparationPenalty]

/-- Judge `k`'s separation penalty equals the NPCK distance between `a k` and `x`. -/
theorem judgeSeparationPenalty_eq_npckDist {K V : Type*} [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) (k : K) :
    judgeSeparationPenalty R a x k = SocialChoice.npckDist R (a k) (fun i ↦ some (x i)) := by
  rw [judgeSeparationPenalty_apply, SocialChoice.npckDist_def, SocialChoice.commonDomain_some_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SocialChoice.separationGap_some, abs_sub_comm]

/-- Every judge's separation penalty is nonnegative. -/
theorem judgeSeparationPenalty_nonneg {K V : Type*} [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) (k : K) :
    0 ≤ judgeSeparationPenalty R a x k := by
  rw [judgeSeparationPenalty_eq_npckDist]
  exact SocialChoice.npckDist_nonneg R _ _

/-- Separation-penalty contribution of object `i` relative to an aggregate rating vector `x`,
summing over all judges `k` who rated object `i`. -/
noncomputable def objectSeparationPenalty {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) (i : V) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : K ↦ (a k i).isSome),
    SocialChoice.npckConst R (SocialChoice.evalDomain (a k)).card *
      ∑ j ∈ SocialChoice.evalDomain (a k),
        |(x i - x j) - SocialChoice.separationGap (a k) i j|

/-- Unapplied definitional equality for `objectSeparationPenalty`. -/
lemma objectSeparationPenalty_def {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) :
    objectSeparationPenalty R a x = fun i ↦
      ∑ k ∈ Finset.univ.filter (fun k : K ↦ (a k i).isSome),
        SocialChoice.npckConst R (SocialChoice.evalDomain (a k)).card *
          ∑ j ∈ SocialChoice.evalDomain (a k),
            |(x i - x j) - SocialChoice.separationGap (a k) i j| := by
  funext i
  rw [objectSeparationPenalty]

/-- Evaluation formula for `objectSeparationPenalty`. -/
@[simp]
lemma objectSeparationPenalty_apply {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) (i : V) :
    objectSeparationPenalty R a x i =
      ∑ k ∈ Finset.univ.filter (fun k : K ↦ (a k i).isSome),
        SocialChoice.npckConst R (SocialChoice.evalDomain (a k)).card *
          ∑ j ∈ SocialChoice.evalDomain (a k),
            |(x i - x j) - SocialChoice.separationGap (a k) i j| := by
  rw [objectSeparationPenalty]

/-- Every object's separation penalty is nonnegative. -/
theorem objectSeparationPenalty_nonneg {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) (i : V) :
    0 ≤ objectSeparationPenalty R a x i := by
  rw [objectSeparationPenalty_apply]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (SocialChoice.npckConst_nonneg R _) ?_
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Summing object separation penalties over all objects equals summing judge separation
penalties over all judges. -/
theorem sum_objectSeparationPenalty_eq_sum_judgeSeparationPenalty
    {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) :
    ∑ i : V, objectSeparationPenalty R a x i = ∑ k : K, judgeSeparationPenalty R a x k := by
  simp_rw [objectSeparationPenalty_apply, judgeSeparationPenalty_apply, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [SocialChoice.evalDomain_def, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_ite, mul_zero]

section PROMETHEE

/-- Literal inequality printed in the source PROMETHEE preference definition (`xo(a) ≥ xo(b)` and
`xo(a) > xo(b)` in the same direction as `xc`), recorded verbatim for discrepancy analysis. -/
def prometheeLiteralPref {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) (a b : V) : Prop :=
  (xc b < xc a ∧ xo b ≤ xo a) ∨ (xc b ≤ xc a ∧ xo b < xo a)

/-- Unapplied definitional equality for `prometheeLiteralPref`. -/
lemma prometheeLiteralPref_def {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) :
    prometheeLiteralPref xc xo = fun a b ↦
      (xc b < xc a ∧ xo b ≤ xo a) ∨ (xc b ≤ xc a ∧ xo b < xo a) := by
  funext a b
  rw [prometheeLiteralPref]

/-- Logical characterization of `prometheeLiteralPref`. -/
@[simp]
lemma prometheeLiteralPref_iff {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) (a b : V) :
    prometheeLiteralPref xc xo a b ↔
      (xc b < xc a ∧ xo b ≤ xo a) ∨ (xc b ≤ xc a ∧ xo b < xo a) := by
  rw [prometheeLiteralPref]

/-- Decidability of `prometheeLiteralPref` over linear orders. -/
instance instDecidablePrometheeLiteralPref {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) (a b : V) :
    Decidable (prometheeLiteralPref xc xo a b) :=
  decidable_of_iff _ (prometheeLiteralPref_iff xc xo a b).symm

/-- Repaired PROMETHEE strict preference `a P b` combining a consensus rating `xc` (`high = best`)
and a consensus ranking `xo` (`1 = best`): `a` dominates `b` when `a` has at least as good score
and rank, and is strictly better in at least one. -/
def prometheePref {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) (a b : V) : Prop :=
  (xc b < xc a ∧ xo a ≤ xo b) ∨ (xc b ≤ xc a ∧ xo a < xo b)

/-- Unapplied definitional equality for `prometheePref`. -/
lemma prometheePref_def {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) :
    prometheePref xc xo = fun a b ↦
      (xc b < xc a ∧ xo a ≤ xo b) ∨ (xc b ≤ xc a ∧ xo a < xo b) := by
  funext a b
  rw [prometheePref]

/-- Logical characterization of `prometheePref`. -/
@[simp]
lemma prometheePref_iff {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) (a b : V) :
    prometheePref xc xo a b ↔
      (xc b < xc a ∧ xo a ≤ xo b) ∨ (xc b ≤ xc a ∧ xo a < xo b) := by
  rw [prometheePref]

/-- Decidability of `prometheePref` over linear orders. -/
instance instDecidablePrometheePref {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) (a b : V) :
    Decidable (prometheePref xc xo a b) :=
  decidable_of_iff _ (prometheePref_iff xc xo a b).symm

/-- PROMETHEE tie relation `a T b`: `a` and `b` have identical consensus rating and rank. -/
def prometheeTie {V α β : Type*} (xc : V → α) (xo : V → β) (a b : V) : Prop :=
  xc a = xc b ∧ xo a = xo b

/-- Unapplied definitional equality for `prometheeTie`. -/
lemma prometheeTie_def {V α β : Type*} (xc : V → α) (xo : V → β) :
    prometheeTie xc xo = fun a b ↦ xc a = xc b ∧ xo a = xo b := by
  funext a b
  rw [prometheeTie]

/-- Logical characterization of `prometheeTie`. -/
@[simp]
lemma prometheeTie_iff {V α β : Type*} (xc : V → α) (xo : V → β) (a b : V) :
    prometheeTie xc xo a b ↔ xc a = xc b ∧ xo a = xo b := by
  rw [prometheeTie]

/-- Decidability of `prometheeTie` when equality on `α` and `β` is decidable. -/
instance instDecidablePrometheeTie {V α β : Type*} [DecidableEq α] [DecidableEq β]
    (xc : V → α) (xo : V → β) (a b : V) :
    Decidable (prometheeTie xc xo a b) :=
  decidable_of_iff _ (prometheeTie_iff xc xo a b).symm

/-- PROMETHEE incomparability relation `a I b`: neither `a P b`, `b P a`, nor `a T b`. -/
def prometheeIncomp {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) (a b : V) : Prop :=
  ¬ prometheePref xc xo a b ∧ ¬ prometheePref xc xo b a ∧ ¬ prometheeTie xc xo a b

/-- Unapplied definitional equality for `prometheeIncomp`. -/
lemma prometheeIncomp_def {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) :
    prometheeIncomp xc xo = fun a b ↦
      ¬ prometheePref xc xo a b ∧ ¬ prometheePref xc xo b a ∧ ¬ prometheeTie xc xo a b := by
  funext a b
  rw [prometheeIncomp]

/-- Logical characterization of `prometheeIncomp`. -/
@[simp]
lemma prometheeIncomp_iff {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) (a b : V) :
    prometheeIncomp xc xo a b ↔
      ¬ prometheePref xc xo a b ∧ ¬ prometheePref xc xo b a ∧ ¬ prometheeTie xc xo a b := by
  rw [prometheeIncomp]

/-- Decidability of `prometheeIncomp` over linear orders. -/
instance instDecidablePrometheeIncomp {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) (a b : V) :
    Decidable (prometheeIncomp xc xo a b) :=
  decidable_of_iff _ (prometheeIncomp_iff xc xo a b).symm

/-- PROMETHEE preference `prometheePref xc xo` is irreflexive. -/
theorem prometheePref_irrefl {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) (a : V) : ¬ prometheePref xc xo a a := by
  simp

/-- PROMETHEE preference `prometheePref xc xo` is asymmetric. -/
theorem prometheePref_asymm {V α β : Type*} [LinearOrder α] [LinearOrder β]
    {xc : V → α} {xo : V → β} {a b : V}
    (hab : prometheePref xc xo a b) : ¬ prometheePref xc xo b a := by
  rw [prometheePref_iff] at hab ⊢
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
  · exact absurd (lt_trans h1 h3) (lt_irrefl _)
  · exact absurd h1 (not_lt_of_ge h3)
  · exact absurd h3 (not_lt_of_ge h1)
  · exact absurd (lt_trans h2 h4) (lt_irrefl _)

/-- PROMETHEE preference `prometheePref xc xo` is transitive. -/
theorem prometheePref_trans {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) {a b c : V}
    (hab : prometheePref xc xo a b) (hbc : prometheePref xc xo b c) :
    prometheePref xc xo a c := by
  rw [prometheePref_iff] at hab hbc ⊢
  rcases hab with ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩ <;>
    rcases hbc with ⟨hbc1, hbc2⟩ | ⟨hbc1, hbc2⟩
  · exact Or.inl ⟨lt_trans hbc1 hab1, le_trans hab2 hbc2⟩
  · exact Or.inl ⟨lt_of_le_of_lt hbc1 hab1, le_trans hab2 hbc2.le⟩
  · exact Or.inl ⟨lt_of_lt_of_le hbc1 hab1, le_trans hab2.le hbc2⟩
  · exact Or.inr ⟨le_trans hbc1 hab1, lt_trans hab2 hbc2⟩

/-- PROMETHEE preference `prometheePref xc xo` defines a strict partial order on `V`. -/
theorem isStrictOrder_prometheePref {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) : IsStrictOrder V (prometheePref xc xo) :=
  @IsStrictOrder.mk V (prometheePref xc xo)
    ⟨fun a ↦ prometheePref_irrefl xc xo a⟩
    ⟨fun _ _ _ h1 h2 ↦ prometheePref_trans xc xo h1 h2⟩

/-- PROMETHEE tie `prometheeTie xc xo` is an equivalence relation on `V`. -/
theorem equivalence_prometheeTie {V α β : Type*} (xc : V → α) (xo : V → β) :
    Equivalence (prometheeTie xc xo) where
  refl _ := (prometheeTie_iff _ _ _ _).mpr ⟨rfl, rfl⟩
  symm h := by
    rw [prometheeTie_iff] at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩
  trans h1 h2 := by
    rw [prometheeTie_iff] at h1 h2 ⊢
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Strict PROMETHEE preference precludes a tie. -/
theorem prometheePref_not_tie {V α β : Type*} [LinearOrder α] [LinearOrder β]
    {xc : V → α} {xo : V → β} {a b : V}
    (hab : prometheePref xc xo a b) : ¬ prometheeTie xc xo a b := by
  rw [prometheePref_iff] at hab
  rw [prometheeTie_iff]
  rintro ⟨hc, ho⟩
  rcases hab with ⟨h, _⟩ | ⟨_, h⟩
  · exact absurd hc (ne_of_gt h)
  · exact absurd ho (ne_of_lt h)

/-- PROMETHEE incomparability is symmetric. -/
theorem prometheeIncomp_symm {V α β : Type*} [LinearOrder α] [LinearOrder β]
    {xc : V → α} {xo : V → β} {a b : V}
    (hab : prometheeIncomp xc xo a b) : prometheeIncomp xc xo b a := by
  rw [prometheeIncomp_iff] at hab ⊢
  refine ⟨hab.2.1, hab.1, fun hba ↦ hab.2.2 ?_⟩
  exact (equivalence_prometheeTie xc xo).symm hba

/-- PROMETHEE incomparability is irreflexive. -/
theorem prometheeIncomp_irrefl {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) (a : V) : ¬ prometheeIncomp xc xo a a := by
  rw [prometheeIncomp_iff]
  intro h
  exact h.2.2 ((equivalence_prometheeTie xc xo).refl a)

/-- Exhaustive `(P, T, I)` partition for every pair `(a, b) : V`. -/
theorem promethee_trichotomy {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) (a b : V) :
    prometheePref xc xo a b ∨ prometheePref xc xo b a ∨
      prometheeTie xc xo a b ∨ prometheeIncomp xc xo a b := by
  by_cases h1 : prometheePref xc xo a b
  · exact Or.inl h1
  · by_cases h2 : prometheePref xc xo b a
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : prometheeTie xc xo a b
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ((prometheeIncomp_iff xc xo a b).mpr ⟨h1, h2, h3⟩)))

/-- Two objects are incomparable in `(P, T, I)` if and only if their consensus rating and
consensus ranking strictly conflict (`xc a < xc b` while `xo a < xo b`, or vice versa). -/
theorem prometheeIncomp_iff_conflict {V α β : Type*} [LinearOrder α] [LinearOrder β]
    (xc : V → α) (xo : V → β) (a b : V) :
    prometheeIncomp xc xo a b ↔
      (xc a < xc b ∧ xo a < xo b) ∨ (xc b < xc a ∧ xo b < xo a) := by
  rw [prometheeIncomp_iff, prometheePref_iff, prometheePref_iff, prometheeTie_iff]
  rcases lt_trichotomy (xc a) (xc b) with hc | hc | hc <;>
    rcases lt_trichotomy (xo a) (xo b) with ho | ho | ho
  · simp [hc, hc.not_gt, hc.ne, ho, ho.not_gt, ho.ne]
  · simp [hc, hc.le, ho]
  · simp [hc, hc.le, ho, ho.not_gt]
  · simp [hc, ho, ho.le]
  · simp [hc, ho]
  · simp [hc, ho, ho.le]
  · simp [hc, hc.le, ho, ho.not_gt]
  · simp [hc, hc.le, ho]
  · simp [hc, hc.not_gt, hc.ne', ho, ho.not_gt, ho.ne']

end PROMETHEE

end InconsistencyDetection

end Papers.arxiv_2101_04765

end
