module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurelien Mekuko Yonta, Matias Núñez, Issofa
   Moyouwou, Nicolas Gabriel Andjiga, "An axiomatic derivation of Condorcet-consistent social
   decision rules", arXiv:2111.14417 (v1), https://arxiv.org/abs/2111.14417. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_14417.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Top Consistency Separating Condorcet-Consistent and `L`-Scoring Rules (`arXiv:2111.14417v1`)

This module formalizes Section 3.1 of Aurelien Mekuko Yonta, Matias Núñez, Issofa Moyouwou, and
Nicolas Gabriel Andjiga, *An axiomatic derivation of Condorcet-consistent social decision rules*
(`arXiv:2111.14417v1`), under standard Lean axioms.

It proves that top consistency (TC) separates Condorcet-consistent social decision rules from
`L`-scoring social decision rules whenever there are at least three alternatives and at least two
voters (`n ≠ 3`).

## Main declarations

- `Papers.arxiv_2111_14417.niceSet_subset_condorcetWinners_of_isCondorcetConsistent`: for any
  Condorcet-consistent social decision rule `C`, the nice set `𝓝_C(R)` is contained in `CW(R)`.
- `Papers.arxiv_2111_14417.isTopConsistent_of_isCondorcetConsistent`: every
  Condorcet-consistent social decision rule satisfies top consistency (Proposition 1).
- `Papers.arxiv_2111_14417.not_isTopConsistent_of_isLScoringSDR`: for `m ≥ 3` alternatives and
  `n ≥ 2` voters with `n ≠ 3`, every `L`-scoring social decision rule fails top consistency
  (Proposition 2).
- `Papers.arxiv_2111_14417.scoringFallbackSDR`,
  `Papers.arxiv_2111_14417.isLScoringSDR_scoringFallbackSDR`,
  `Papers.arxiv_2111_14417.bordaFinThree_not_isTopConsistent`: concrete positional scoring
  social decision rule and Borda witness on `N = Fin 2`, `A = Fin 3` verifying joint
  satisfiability of the hypotheses of Proposition 2.

## Source correspondence

- Section 3.1, Proposition 1 (`001_11_2021_Condorcet_Axiomatic_Derivation.tex` lines 445–486):
  `niceSet_subset_condorcetWinners_of_isCondorcetConsistent`,
  `isTopConsistent_of_isCondorcetConsistent`.
- Section 3.1, Proposition 2 (`001_11_2021_Condorcet_Axiomatic_Derivation.tex` lines 488–559):
  `not_isTopConsistent_of_isLScoringSDR`, `scoringFallbackSDR`,
  `bordaFinThree_not_isTopConsistent`.
-/

public section

namespace Papers.arxiv_2111_14417

open GameTheory

/-! ### Condorcet-Consistent Rules Satisfy Top Consistency (Section 3.1, Proposition 1) -/

/-- Under a Condorcet-consistent social decision rule `C` on a finite nonempty electorate `N`,
every alternative in the nice set `niceSet C R` is a Condorcet winner of `R`. -/
theorem niceSet_subset_condorcetWinners_of_isCondorcetConsistent
    {N A : Type*} [Finite N] [Nonempty N]
    {C : SocialDecisionRule N A} (hC : IsCondorcetConsistent C)
    (R : N → WeakOrderPref A) :
    niceSet C R ⊆ condorcetWinners R := by
  intro y hy
  rw [mem_condorcetWinners_iff, isCondorcetWinner_iff]
  intro z hzy
  by_contra hlt
  push Not at hlt
  have hcw_zy : condorcetWinners (topShiftProfile R z y) = {z} := by
    ext t
    constructor
    · intro ht
      rcases condorcetWinners_topShiftProfile_subset_pair R ht with rfl | hty
      · rfl
      · rw [Set.mem_singleton_iff.mp hty] at ht
        have hle := (mem_condorcetWinners_topShiftProfile_right_iff R hzy).mp ht
        omega
    · rintro rfl
      exact (mem_condorcetWinners_topShiftProfile_left_iff R hzy).mpr (Nat.le_of_lt hlt)
  have hC_zy : C (topShiftProfile R z y) = {z} := by
    rw [apply_topShiftProfile_eq_condorcetWinners hC R hzy, hcw_zy]
  have hy_in : y ∈ C (topShiftProfile R z y) := by
    rw [topShiftProfile_comm R z y]
    exact mem_niceSet_iff.mp hy z hzy
  rw [hC_zy, Set.mem_singleton_iff] at hy_in
  exact hzy hy_in.symm

/-- Every Condorcet-consistent social decision rule on a finite nonempty electorate satisfies top
consistency. -/
theorem isTopConsistent_of_isCondorcetConsistent {N A : Type*} [Finite N] [Nonempty N]
    {C : SocialDecisionRule N A} (hC : IsCondorcetConsistent C) :
    IsTopConsistent C := by
  rw [isTopConsistent_iff]
  intro R hne
  have hsub : niceSet C R ⊆ condorcetWinners R :=
    niceSet_subset_condorcetWinners_of_isCondorcetConsistent hC R
  have hcw_ne : (condorcetWinners R).Nonempty := hne.mono hsub
  have hCR : C R = condorcetWinners R := isCondorcetConsistent_iff.mp hC R hcw_ne
  refine Set.Subset.antisymm ?_ (hCR ▸ hsub)
  intro y hy
  rw [hCR, mem_condorcetWinners_iff, isCondorcetWinner_iff] at hy
  rw [mem_niceSet_iff]
  intro z hzy
  have hy_cw : y ∈ condorcetWinners (topShiftProfile R y z) :=
    (mem_condorcetWinners_topShiftProfile_left_iff R hzy.symm).mpr (hy z hzy)
  rw [apply_topShiftProfile_eq_condorcetWinners hC R hzy.symm]
  exact hy_cw

/-! ### Linear Preference Constructions and Rank Calculations for Scoring Profiles -/

section RankHelpers

private noncomputable def finLinearPref (A : Type*) [Fintype A] : WeakOrderPref A where
  rel x y := Fintype.equivFin A x ≤ Fintype.equivFin A y
  isPreferenceRel :=
    Order.isPreferenceRel_iff.mpr
      ⟨fun _ _ ↦ le_total _ _, fun _ _ _ hxy hyz ↦ le_trans hxy hyz⟩

private theorem isLinear_finLinearPref (A : Type*) [Fintype A] :
    (finLinearPref A).IsLinear := by
  rw [WeakOrderPref.isLinear_iff]
  intro x y hxy hyx
  exact (Fintype.equivFin A).injective (le_antisymm hxy hyx)

/-- Linear order `xyz[l]` ranking `x` first, `y` second, `z` third, and `A \ {x, y, z}` according
to `l`. -/
private def threeTopPref {A : Type*} (x y z : A) (l : WeakOrderPref A) : WeakOrderPref A :=
  topShiftPref {x} (topShiftPref {y} (topShiftPref {z} l))

private theorem threeTopPref_def {A : Type*} (x y z : A) (l : WeakOrderPref A) :
    threeTopPref x y z l = topShiftPref {x} (topShiftPref {y} (topShiftPref {z} l)) := by rfl

/-- Linear order `xy[l]z` ranking `x` first, `y` second, `A \ {x, y, z}` according to `l`, and `z`
strictly last. -/
private def twoTopOneBottomPref {A : Type*} (x y z : A) (l : WeakOrderPref A) :
    WeakOrderPref A :=
  topShiftPref {x} (topShiftPref {y} (bottomShiftPref {z} l))

private theorem twoTopOneBottomPref_def {A : Type*} (x y z : A) (l : WeakOrderPref A) :
    twoTopOneBottomPref x y z l =
      topShiftPref {x} (topShiftPref {y} (bottomShiftPref {z} l)) := by rfl

private theorem isLinear_threeTopPref {A : Type*} {x y z : A} {l : WeakOrderPref A}
    (hl : l.IsLinear) : (threeTopPref x y z l).IsLinear := by
  rw [threeTopPref_def]
  exact isLinear_topShiftPref (isLinear_topShiftPref (isLinear_topShiftPref hl))

private theorem isLinear_twoTopOneBottomPref {A : Type*} {x y z : A} {l : WeakOrderPref A}
    (hl : l.IsLinear) : (twoTopOneBottomPref x y z l).IsLinear := by
  rw [twoTopOneBottomPref_def]
  have hbot : (bottomShiftPref ({z} : Set A) l).IsLinear := by
    rw [bottomShiftPref_def]
    exact isLinear_lexSplitPref hl hl
  exact isLinear_topShiftPref (isLinear_topShiftPref hbot)

private theorem strict_topShiftPref_singleton {A : Type*} {u t : A} (w : WeakOrderPref A)
    (htu : t ≠ u) : (topShiftPref ({u} : Set A) w).Strict u t := by
  rw [topShiftPref_def]
  exact strict_lexSplitPref_of_mem_of_notMem w w (by simp) (by simp [htu])

private theorem strict_topShiftPref_singleton_of_notMem {A : Type*} {u a b : A}
    {w : WeakOrderPref A} (hau : a ≠ u) (hbu : b ≠ u) (hab : w.Strict a b) :
    (topShiftPref ({u} : Set A) w).Strict a b := by
  rw [topShiftPref_def, strict_lexSplitPref_of_notMem (by simp [hau]) (by simp [hbu])]
  exact hab

private theorem strict_threeTopPref_first {A : Type*} {x y z t : A} (l : WeakOrderPref A)
    (htx : t ≠ x) : (threeTopPref x y z l).Strict x t := by
  rw [threeTopPref_def]
  exact strict_topShiftPref_singleton _ htx

private theorem strict_threeTopPref_second {A : Type*} {x y z t : A} (l : WeakOrderPref A)
    (hxy : x ≠ y) (htx : t ≠ x) (hty : t ≠ y) : (threeTopPref x y z l).Strict y t := by
  rw [threeTopPref_def]
  exact strict_topShiftPref_singleton_of_notMem hxy.symm htx
    (strict_topShiftPref_singleton _ hty)

private theorem strict_threeTopPref_third {A : Type*} {x y z t : A} (l : WeakOrderPref A)
    (hxz : x ≠ z) (hyz : y ≠ z) (htx : t ≠ x) (hty : t ≠ y) (htz : t ≠ z) :
    (threeTopPref x y z l).Strict z t := by
  rw [threeTopPref_def]
  exact strict_topShiftPref_singleton_of_notMem hxz.symm htx
    (strict_topShiftPref_singleton_of_notMem hyz.symm hty
      (strict_topShiftPref_singleton _ htz))

private theorem strict_twoTopOneBottomPref_first {A : Type*} {x y z t : A}
    (l : WeakOrderPref A) (htx : t ≠ x) : (twoTopOneBottomPref x y z l).Strict x t := by
  rw [twoTopOneBottomPref_def]
  exact strict_topShiftPref_singleton _ htx

private theorem strict_twoTopOneBottomPref_second {A : Type*} {x y z t : A}
    (l : WeakOrderPref A) (hxy : x ≠ y) (htx : t ≠ x) (hty : t ≠ y) :
    (twoTopOneBottomPref x y z l).Strict y t := by
  rw [twoTopOneBottomPref_def]
  exact strict_topShiftPref_singleton_of_notMem hxy.symm htx
    (strict_topShiftPref_singleton _ hty)

private theorem strict_twoTopOneBottomPref_bottom {A : Type*} {x y z t : A}
    (l : WeakOrderPref A) (hxz : x ≠ z) (hyz : y ≠ z) (htz : t ≠ z) :
    (twoTopOneBottomPref x y z l).Strict t z := by
  by_cases htx : t = x
  · subst htx
    exact strict_twoTopOneBottomPref_first l hxz.symm
  · by_cases hty : t = y
    · subst hty
      exact strict_twoTopOneBottomPref_second l (Ne.intro fun h ↦ htx h.symm) hxz.symm hyz.symm
    · rw [twoTopOneBottomPref_def]
      refine strict_topShiftPref_singleton_of_notMem htx hxz.symm
        (strict_topShiftPref_singleton_of_notMem hty hyz.symm ?_)
      rw [bottomShiftPref_def]
      exact strict_lexSplitPref_of_mem_of_notMem l l (by simp [htz]) (by simp)

/-- General rank-1 formula: an alternative strictly preferred to all others has rank `1`. -/
private theorem altRank_eq_one_of_forall_strict {A : Type*} [Finite A]
    {w : WeakOrderPref A} {x : A} (h : ∀ s : A, s ≠ x → w.Strict x s) :
    altRank w x = 1 := by
  classical
  cases nonempty_fintype A
  rw [altRank_eq_card_filter]
  have hset : (Finset.univ.filter fun s : A ↦ w s x) = {x} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hsx
      by_contra hsne
      exact (WeakOrderPref.strict_iff.mp (h s hsne)).2 hsx
    · rintro rfl
      exact w.refl _
  rw [hset, Finset.card_singleton]

/-- General rank-2 formula: an alternative strictly below `x` and strictly above all others has
rank `2`. -/
private theorem altRank_eq_two_of_strict {A : Type*} [Finite A]
    {w : WeakOrderPref A} {x y : A} (hxy : x ≠ y) (hwxy : w.Strict x y)
    (h : ∀ s : A, s ≠ x → s ≠ y → w.Strict y s) :
    altRank w y = 2 := by
  classical
  cases nonempty_fintype A
  rw [altRank_eq_card_filter]
  have hset : (Finset.univ.filter fun s : A ↦ w s y) = {x, y} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hsy
      by_cases hsx : s = x
      · exact Or.inl hsx
      · by_cases hsy' : s = y
        · exact Or.inr hsy'
        · exact absurd hsy (WeakOrderPref.strict_iff.mp (h s hsx hsy')).2
    · rintro (rfl | rfl)
      · exact (WeakOrderPref.strict_iff.mp hwxy).1
      · exact w.refl _
  rw [hset, Finset.card_pair hxy]

/-- General rank-3 formula: an alternative strictly below `x, y` and strictly above all others has
rank `3`. -/
private theorem altRank_eq_three_of_strict {A : Type*} [Finite A]
    {w : WeakOrderPref A} {x y z : A} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hwxy : w.Strict x y) (hwyz : w.Strict y z)
    (h : ∀ s : A, s ≠ x → s ≠ y → s ≠ z → w.Strict z s) :
    altRank w z = 3 := by
  classical
  cases nonempty_fintype A
  rw [altRank_eq_card_filter]
  have hset : (Finset.univ.filter fun s : A ↦ w s z) = {x, y, z} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hsz
      by_cases hsx : s = x
      · exact Or.inl hsx
      · by_cases hsy : s = y
        · exact Or.inr (Or.inl hsy)
        · by_cases hsz' : s = z
          · exact Or.inr (Or.inr hsz')
          · exact absurd hsz (WeakOrderPref.strict_iff.mp (h s hsx hsy hsz')).2
    · rintro (rfl | rfl | rfl)
      · exact (WeakOrderPref.strict_iff.mp (w.strict_trans hwxy hwyz)).1
      · exact (WeakOrderPref.strict_iff.mp hwyz).1
      · exact w.refl _
  have hxnot : x ∉ ({y, z} : Finset A) := by simp [hxy, hxz]
  rw [hset, Finset.card_insert_of_notMem hxnot, Finset.card_pair hyz]

/-- General bottom-rank formula: an alternative strictly below all others has rank `card A`. -/
private theorem altRank_eq_card_of_forall_strict {A : Type*} [Fintype A]
    {w : WeakOrderPref A} {z : A} (h : ∀ s : A, s ≠ z → w.Strict s z) :
    altRank w z = Fintype.card A := by
  classical
  rw [altRank_eq_card_filter, Finset.filter_true_of_mem, Finset.card_univ]
  intro s _
  by_cases hsz : s = z
  · subst hsz
    exact w.refl s
  · exact (WeakOrderPref.strict_iff.mp (h s hsz)).1

/-- Any alternative weakly dominated by two distinct other alternatives has rank at least `3`. -/
private theorem three_le_altRank_of_two_above {A : Type*} [Finite A]
    {w : WeakOrderPref A} {x y t : A} (hxy : x ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hwxt : w x t) (hwyt : w y t) :
    3 ≤ altRank w t := by
  classical
  cases nonempty_fintype A
  rw [altRank_eq_card_filter]
  have hsub : ({x, y, t} : Finset A) ⊆ Finset.univ.filter fun s : A ↦ w s t := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hs with rfl | rfl | rfl
    · exact hwxt
    · exact hwyt
    · exact w.refl _
  have hxnot : x ∉ ({y, t} : Finset A) := by simp [hxy, htx.symm]
  have hcard : ({x, y, t} : Finset A).card = 3 := by
    rw [Finset.card_insert_of_notMem hxnot, Finset.card_pair hty.symm]
  exact hcard ▸ Finset.card_le_card hsub

/-- Any alternative weakly dominated by three pairwise distinct other alternatives has rank at
least `4`. -/
private theorem four_le_altRank_of_three_above {A : Type*} [Finite A]
    {w : WeakOrderPref A} {x y z t : A} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (htx : t ≠ x) (hty : t ≠ y) (htz : t ≠ z)
    (hwxt : w x t) (hwyt : w y t) (hwzt : w z t) :
    4 ≤ altRank w t := by
  classical
  cases nonempty_fintype A
  rw [altRank_eq_card_filter]
  have hsub : ({x, y, z, t} : Finset A) ⊆ Finset.univ.filter fun s : A ↦ w s t := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hs with rfl | rfl | rfl | rfl
    · exact hwxt
    · exact hwyt
    · exact hwzt
    · exact w.refl _
  have hxnot : x ∉ ({y, z, t} : Finset A) := by simp [hxy, hxz, htx.symm]
  have hynot : y ∉ ({z, t} : Finset A) := by simp [hyz, hty.symm]
  have hcard : ({x, y, z, t} : Finset A).card = 4 := by
    rw [Finset.card_insert_of_notMem hxnot, Finset.card_insert_of_notMem hynot,
      Finset.card_pair htz.symm]
  exact hcard ▸ Finset.card_le_card hsub

/-- Ranks in `threeTopPref x y z l`: `x` has rank `1`, `y` has rank `2`, `z` has rank `3`, and
every `t ∉ {x, y, z}` has rank at least `4`. -/
private theorem altRank_threeTopPref_first {A : Type*} [Finite A] {x y z : A}
    (l : WeakOrderPref A) : altRank (threeTopPref x y z l) x = 1 :=
  altRank_eq_one_of_forall_strict fun _ htx ↦ strict_threeTopPref_first l htx

private theorem altRank_threeTopPref_second {A : Type*} [Finite A] {x y z : A}
    (l : WeakOrderPref A) (hxy : x ≠ y) : altRank (threeTopPref x y z l) y = 2 :=
  altRank_eq_two_of_strict hxy (strict_threeTopPref_first l hxy.symm)
    fun _ hsx hsy ↦ strict_threeTopPref_second l hxy hsx hsy

private theorem altRank_threeTopPref_third {A : Type*} [Finite A] {x y z : A}
    (l : WeakOrderPref A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    altRank (threeTopPref x y z l) z = 3 :=
  altRank_eq_three_of_strict hxy hxz hyz
    (strict_threeTopPref_first l hxy.symm)
    (strict_threeTopPref_second l hxy hxz.symm hyz.symm)
    fun _ hsx hsy hsz ↦ strict_threeTopPref_third l hxz hyz hsx hsy hsz

private theorem four_le_altRank_threeTopPref {A : Type*} [Finite A] {x y z t : A}
    (l : WeakOrderPref A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (htx : t ≠ x) (hty : t ≠ y) (htz : t ≠ z) :
    4 ≤ altRank (threeTopPref x y z l) t :=
  four_le_altRank_of_three_above hxy hxz hyz htx hty htz
    (WeakOrderPref.strict_iff.mp (strict_threeTopPref_first l htx)).1
    (WeakOrderPref.strict_iff.mp (strict_threeTopPref_second l hxy htx hty)).1
    (WeakOrderPref.strict_iff.mp (strict_threeTopPref_third l hxz hyz htx hty htz)).1

/-- Ranks in `twoTopOneBottomPref x y z l`: `x` has rank `1`, `y` has rank `2`, `z` has rank
`Fintype.card A`, and every `t ∉ {x, y, z}` has rank at least `3`. -/
private theorem altRank_twoTopOneBottomPref_first {A : Type*} [Finite A] {x y z : A}
    (l : WeakOrderPref A) : altRank (twoTopOneBottomPref x y z l) x = 1 :=
  altRank_eq_one_of_forall_strict fun _ htx ↦ strict_twoTopOneBottomPref_first l htx

private theorem altRank_twoTopOneBottomPref_second {A : Type*} [Finite A] {x y z : A}
    (l : WeakOrderPref A) (hxy : x ≠ y) : altRank (twoTopOneBottomPref x y z l) y = 2 :=
  altRank_eq_two_of_strict hxy (strict_twoTopOneBottomPref_first l hxy.symm)
    fun _ hsx hsy ↦ strict_twoTopOneBottomPref_second l hxy hsx hsy

private theorem altRank_twoTopOneBottomPref_bottom {A : Type*} [Fintype A] {x y z : A}
    (l : WeakOrderPref A) (hxz : x ≠ z) (hyz : y ≠ z) :
    altRank (twoTopOneBottomPref x y z l) z = Fintype.card A :=
  altRank_eq_card_of_forall_strict fun _ hsz ↦ strict_twoTopOneBottomPref_bottom l hxz hyz hsz

private theorem three_le_altRank_twoTopOneBottomPref {A : Type*} [Finite A] {x y z t : A}
    (l : WeakOrderPref A) (hxy : x ≠ y) (htx : t ≠ x) (hty : t ≠ y) :
    3 ≤ altRank (twoTopOneBottomPref x y z l) t :=
  three_le_altRank_of_two_above hxy htx hty
    (WeakOrderPref.strict_iff.mp (strict_twoTopOneBottomPref_first l htx)).1
    (WeakOrderPref.strict_iff.mp (strict_twoTopOneBottomPref_second l hxy htx hty)).1

/-- Ranks in `topShiftPref {u, v} w` when `w.Strict u v`: `u` has rank `1`, `v` has rank `2`, and
every `t ∉ {u, v}` has rank at least `3`. -/
private theorem altRank_topShiftPref_pair_first {A : Type*} [Finite A]
    {w : WeakOrderPref A} {u v : A} (huv : w.Strict u v) :
    altRank (topShiftPref ({u, v} : Set A) w) u = 1 := by
  refine altRank_eq_one_of_forall_strict fun s hsu ↦ ?_
  rw [topShiftPref_def]
  by_cases hsv : s = v
  · subst hsv
    exact (strict_lexSplitPref_of_mem (by simp) (by simp)).mpr huv
  · exact strict_lexSplitPref_of_mem_of_notMem w w (by simp) (by simp [hsu, hsv])

private theorem altRank_topShiftPref_pair_second {A : Type*} [Finite A]
    {w : WeakOrderPref A} {u v : A} (huv : w.Strict u v) :
    altRank (topShiftPref ({u, v} : Set A) w) v = 2 := by
  have hne : u ≠ v := fun h ↦ w.strict_irrefl u (h ▸ huv)
  have huv' : (topShiftPref ({u, v} : Set A) w).Strict u v := by
    rw [topShiftPref_def]
    exact (strict_lexSplitPref_of_mem (by simp) (by simp)).mpr huv
  refine altRank_eq_two_of_strict hne huv' fun s hsu hsv ↦ ?_
  rw [topShiftPref_def]
  exact strict_lexSplitPref_of_mem_of_notMem w w (by simp) (by simp [hsu, hsv])

private theorem three_le_altRank_topShiftPref_pair {A : Type*} [Finite A]
    (w : WeakOrderPref A) {u v t : A} (huv : u ≠ v) (htu : t ≠ u) (htv : t ≠ v) :
    3 ≤ altRank (topShiftPref ({u, v} : Set A) w) t := by
  have hut : (topShiftPref ({u, v} : Set A) w).Strict u t := by
    rw [topShiftPref_def]
    exact strict_lexSplitPref_of_mem_of_notMem w w (by simp) (by simp [htu, htv])
  have hvt : (topShiftPref ({u, v} : Set A) w).Strict v t := by
    rw [topShiftPref_def]
    exact strict_lexSplitPref_of_mem_of_notMem w w (by simp) (by simp [htu, htv])
  exact three_le_altRank_of_two_above huv htu htv
    (WeakOrderPref.strict_iff.mp hut).1 (WeakOrderPref.strict_iff.mp hvt).1

private theorem altRank_topShiftPref_pair_comm_first {A : Type*} [Finite A]
    {w : WeakOrderPref A} {u v : A} (hvu : w.Strict v u) :
    altRank (topShiftPref ({u, v} : Set A) w) v = 1 := by
  rw [Set.pair_comm u v]
  exact altRank_topShiftPref_pair_first hvu

private theorem altRank_topShiftPref_pair_comm_second {A : Type*} [Finite A]
    {w : WeakOrderPref A} {u v : A} (hvu : w.Strict v u) :
    altRank (topShiftPref ({u, v} : Set A) w) u = 2 := by
  rw [Set.pair_comm u v]
  exact altRank_topShiftPref_pair_second hvu

/-! ### Score Evaluation Helpers on Sum-Indexed Voter Partitions -/

private theorem score_of_altRank_eq_one {A : Type*} [Fintype A] (hm : 3 ≤ Fintype.card A)
    (α : Fin (Fintype.card A) → ℝ) {w : WeakOrderPref A} {x : A} (h : altRank w x = 1) :
    α (altRankFin w x) = α ⟨0, by omega⟩ := by
  congr 1
  ext
  simp [h]

private theorem score_of_altRank_eq_two {A : Type*} [Fintype A] (hm : 3 ≤ Fintype.card A)
    (α : Fin (Fintype.card A) → ℝ) {w : WeakOrderPref A} {x : A} (h : altRank w x = 2) :
    α (altRankFin w x) = α ⟨1, by omega⟩ := by
  congr 1
  ext
  simp [h]

private theorem score_of_altRank_eq_three {A : Type*} [Fintype A] (hm : 3 ≤ Fintype.card A)
    (α : Fin (Fintype.card A) → ℝ) {w : WeakOrderPref A} {x : A} (h : altRank w x = 3) :
    α (altRankFin w x) = α ⟨2, by omega⟩ := by
  congr 1
  ext
  simp [h]

private theorem score_of_altRank_eq_card {A : Type*} [Fintype A] (hm : 3 ≤ Fintype.card A)
    (α : Fin (Fintype.card A) → ℝ) {w : WeakOrderPref A} {x : A}
    (h : altRank w x = Fintype.card A) :
    α (altRankFin w x) = α ⟨Fintype.card A - 1, by omega⟩ := by
  congr 1
  ext
  simp [h]

private theorem score_le_third_of_three_le {A : Type*} [Fintype A] (hm : 3 ≤ Fintype.card A)
    {α : Fin (Fintype.card A) → ℝ} (hanti : Antitone α) {w : WeakOrderPref A} {x : A}
    (h : 3 ≤ altRank w x) :
    α (altRankFin w x) ≤ α ⟨2, by omega⟩ :=
  hanti (Fin.mk_le_mk.mpr (by rw [val_altRankFin]; omega))

private theorem score_le_first {A : Type*} [Fintype A] (hm : 3 ≤ Fintype.card A)
    {α : Fin (Fintype.card A) → ℝ} (hanti : Antitone α) (w : WeakOrderPref A) (x : A) :
    α (altRankFin w x) ≤ α ⟨0, by omega⟩ :=
  hanti (Fin.mk_le_mk.mpr (Nat.zero_le _))

private theorem positionalScore_comp_equiv {N M A : Type*} [Fintype N] [Fintype M] [Fintype A]
    (e : N ≃ M) (α : Fin (Fintype.card A) → ℝ) (R₀ : M → WeakOrderPref A) (x : A) :
    positionalScore α (fun i ↦ R₀ (e i)) x = positionalScore α R₀ x := by
  rw [positionalScore_apply, positionalScore_apply]
  exact Equiv.sum_comp e (fun m ↦ α (altRankFin (R₀ m) x))

private theorem scoringWinners_comp_equiv {N M A : Type*} [Fintype N] [Fintype M] [Fintype A]
    (e : N ≃ M) (α : Fin (Fintype.card A) → ℝ) (R₀ : M → WeakOrderPref A) :
    scoringWinners α (fun i ↦ R₀ (e i)) = scoringWinners α R₀ := by
  ext x
  simp only [mem_scoringWinners_iff_forall, positionalScore_comp_equiv]

private theorem topShiftProfile_comp_equiv {N M A : Type*} (e : N ≃ M)
    (R₀ : M → WeakOrderPref A) (x y : A) :
    topShiftProfile (fun i ↦ R₀ (e i)) x y = fun i ↦ topShiftProfile R₀ x y (e i) := by
  funext i
  simp

private theorem topShiftProfile_sumElim {M₁ M₂ A : Type*}
    (R₁ : M₁ → WeakOrderPref A) (R₂ : M₂ → WeakOrderPref A) (x y : A) :
    topShiftProfile (Sum.elim R₁ R₂) x y =
      Sum.elim (topShiftProfile R₁ x y) (topShiftProfile R₂ x y) := by
  funext m
  cases m <;> simp

private theorem topShiftProfile_const {M A : Type*} (w : WeakOrderPref A) (x y : A) :
    topShiftProfile (fun _ : M ↦ w) x y = fun _ ↦ topShiftPref ({x, y} : Set A) w := by
  funext _
  simp

private theorem topShiftProfile_vecThree {A : Type*} (v₀ v₁ v₂ : WeakOrderPref A) (x y : A) :
    topShiftProfile ![v₀, v₁, v₂] x y =
      ![topShiftPref ({x, y} : Set A) v₀, topShiftPref ({x, y} : Set A) v₁,
        topShiftPref ({x, y} : Set A) v₂] := by
  funext k
  fin_cases k <;> simp

private theorem positionalScore_sumPair {A : Type*} [Fintype A] (p : ℕ)
    (α : Fin (Fintype.card A) → ℝ) (w₁ w₂ : WeakOrderPref A) (x : A) :
    positionalScore α (Sum.elim (fun _ : Fin p ↦ w₁) (fun _ : Fin p ↦ w₂)) x =
      (p : ℝ) * α (altRankFin w₁ x) + (p : ℝ) * α (altRankFin w₂ x) := by
  rw [positionalScore_apply, Fintype.sum_sum_type]
  simp [Finset.sum_const, nsmul_eq_mul]

private theorem positionalScore_sumThreePair {A : Type*} [Fintype A] (p : ℕ)
    (α : Fin (Fintype.card A) → ℝ) (v₀ v₁ v₂ u₁ u₂ : WeakOrderPref A) (x : A) :
    positionalScore α
        (Sum.elim ![v₀, v₁, v₂] (Sum.elim (fun _ : Fin p ↦ u₁) (fun _ : Fin p ↦ u₂))) x =
      α (altRankFin v₀ x) + α (altRankFin v₁ x) + α (altRankFin v₂ x) +
        (p : ℝ) * α (altRankFin u₁ x) + (p : ℝ) * α (altRankFin u₂ x) := by
  rw [positionalScore_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end RankHelpers

/-! ### Four Case Lemmas for Proposition 2 (Section 3.1) -/

section ScoringFailsTC

/-- Case 1a: `n = 2p` (`p ≥ 1`) and `α₀ = α₁` or `α₀ > α₁ > α₂`, using `ab[l]c` on `N₁` and
`cab[l]` on `N₂`. -/
private theorem not_isTopConsistent_even_case_a {N A : Type*} [Fintype N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) {p : ℕ} (hp : 1 ≤ p) (eN : N ≃ Fin p ⊕ Fin p)
    {a b c : A} (_hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {C : SocialDecisionRule N A} {α : Fin (Fintype.card A) → ℝ}
    (hα : IsScoringVector α)
    (hCα : ∀ R : N → WeakOrderPref A, IsLinearProfile R → C R = scoringWinners α R)
    (h1_gt_last : α ⟨Fintype.card A - 1, by omega⟩ < α ⟨1, by omega⟩)
    (hTC : IsTopConsistent C) : False := by
  have hanti : Antitone α := (isScoringVector_iff.mp hα).1
  have h2_le_1 : α ⟨2, by omega⟩ ≤ α ⟨1, by omega⟩ := hanti (Fin.mk_le_mk.mpr (by omega))
  have h1_le_0 : α ⟨1, by omega⟩ ≤ α ⟨0, by omega⟩ := hanti (Fin.mk_le_mk.mpr (by omega))
  let l := finLinearPref A
  have hl : l.IsLinear := isLinear_finLinearPref A
  let w₁ := twoTopOneBottomPref a b c l
  let w₂ := threeTopPref c a b l
  let R₀ : Fin p ⊕ Fin p → WeakOrderPref A := Sum.elim (fun _ ↦ w₁) (fun _ ↦ w₂)
  let R : N → WeakOrderPref A := fun i ↦ R₀ (eN i)
  have hR_lin : IsLinearProfile R := by
    rw [isLinearProfile_iff]
    intro i
    change (R₀ (eN i)).IsLinear
    rcases eN i with _ | _
    · exact isLinear_twoTopOneBottomPref hl
    · exact isLinear_threeTopPref hl
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_notMem : c ∉ C R := by
    rw [hCα R hR_lin, scoringWinners_comp_equiv eN, mem_scoringWinners_iff_forall]
    intro hc_win
    have hSa := positionalScore_sumPair p α w₁ w₂ a
    rw [score_of_altRank_eq_one hm α (altRank_twoTopOneBottomPref_first l),
      score_of_altRank_eq_two hm α (altRank_threeTopPref_second l hac.symm)] at hSa
    have hSc := positionalScore_sumPair p α w₁ w₂ c
    rw [score_of_altRank_eq_card hm α (altRank_twoTopOneBottomPref_bottom l hac hbc),
      score_of_altRank_eq_one hm α (altRank_threeTopPref_first l)] at hSc
    have hle := hc_win a
    nlinarith
  have hc_nice : c ∈ niceSet C R := by
    rw [mem_niceSet_iff]
    intro x hxc
    rw [hCα _ (hR_lin.topShiftProfile c x), topShiftProfile_comp_equiv,
      scoringWinners_comp_equiv eN, topShiftProfile_sumElim, topShiftProfile_const,
      topShiftProfile_const, mem_scoringWinners_iff_forall]
    have hw₁_xc : w₁.Strict x c := strict_twoTopOneBottomPref_bottom l hac hbc hxc
    have hw₂_cx : w₂.Strict c x := strict_threeTopPref_first l hxc
    have hSc := positionalScore_sumPair p α
      (topShiftPref ({c, x} : Set A) w₁) (topShiftPref ({c, x} : Set A) w₂) c
    rw [score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_comm_second hw₁_xc),
      score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_first hw₂_cx)] at hSc
    intro y
    by_cases hyc : y = c
    · rw [hyc]
    · by_cases hyx : y = x
      · rw [hyx]
        have hSx := positionalScore_sumPair p α
          (topShiftPref ({c, x} : Set A) w₁) (topShiftPref ({c, x} : Set A) w₂) x
        rw [score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_comm_first hw₁_xc),
          score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_second hw₂_cx)] at hSx
        linarith
      · have hSy := positionalScore_sumPair p α
          (topShiftPref ({c, x} : Set A) w₁) (topShiftPref ({c, x} : Set A) w₂) y
        have hy1 := score_le_third_of_three_le hm hanti
          (three_le_altRank_topShiftPref_pair w₁ hxc.symm hyc hyx)
        have hy2 := score_le_third_of_three_le hm hanti
          (three_le_altRank_topShiftPref_pair w₂ hxc.symm hyc hyx)
        nlinarith
  have hCR := isTopConsistent_iff.mp hTC R ⟨c, hc_nice⟩
  exact hc_notMem (hCR ▸ hc_nice)

/-- Case 1b: `n = 2p` (`p ≥ 1`) and `α₀ > α₁ = α₂`, using `ab[l]c` on `N₁` and `cba[l]` on
`N₂`. -/
private theorem not_isTopConsistent_even_case_b {N A : Type*} [Fintype N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) {p : ℕ} (hp : 1 ≤ p) (eN : N ≃ Fin p ⊕ Fin p)
    {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {C : SocialDecisionRule N A} {α : Fin (Fintype.card A) → ℝ}
    (hα : IsScoringVector α)
    (hCα : ∀ R : N → WeakOrderPref A, IsLinearProfile R → C R = scoringWinners α R)
    (h12_eq : α ⟨2, by omega⟩ = α ⟨1, by omega⟩)
    (h01_gt : α ⟨1, by omega⟩ < α ⟨0, by omega⟩)
    (hTC : IsTopConsistent C) : False := by
  have hanti : Antitone α := (isScoringVector_iff.mp hα).1
  let l := finLinearPref A
  have hl : l.IsLinear := isLinear_finLinearPref A
  let w₁ := twoTopOneBottomPref a b c l
  let w₂ := threeTopPref c b a l
  let R₀ : Fin p ⊕ Fin p → WeakOrderPref A := Sum.elim (fun _ ↦ w₁) (fun _ ↦ w₂)
  let R : N → WeakOrderPref A := fun i ↦ R₀ (eN i)
  have hR_lin : IsLinearProfile R := by
    rw [isLinearProfile_iff]
    intro i
    change (R₀ (eN i)).IsLinear
    rcases eN i with _ | _
    · exact isLinear_twoTopOneBottomPref hl
    · exact isLinear_threeTopPref hl
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_notMem : b ∉ C R := by
    rw [hCα R hR_lin, scoringWinners_comp_equiv eN, mem_scoringWinners_iff_forall]
    intro hb_win
    have hSa := positionalScore_sumPair p α w₁ w₂ a
    rw [score_of_altRank_eq_one hm α (altRank_twoTopOneBottomPref_first l),
      score_of_altRank_eq_three hm α
        (altRank_threeTopPref_third l hbc.symm hac.symm hab.symm)] at hSa
    have hSb := positionalScore_sumPair p α w₁ w₂ b
    rw [score_of_altRank_eq_two hm α (altRank_twoTopOneBottomPref_second l hab),
      score_of_altRank_eq_two hm α (altRank_threeTopPref_second l hbc.symm)] at hSb
    have hle := hb_win a
    nlinarith
  have hb_nice : b ∈ niceSet C R := by
    rw [mem_niceSet_iff]
    intro x hxb
    rw [hCα _ (hR_lin.topShiftProfile b x), topShiftProfile_comp_equiv,
      scoringWinners_comp_equiv eN, topShiftProfile_sumElim, topShiftProfile_const,
      topShiftProfile_const, mem_scoringWinners_iff_forall]
    by_cases hxa : x = a
    · rw [hxa]
      have hw₁_ab : w₁.Strict a b := strict_twoTopOneBottomPref_first l hab.symm
      have hw₂_ba : w₂.Strict b a := strict_threeTopPref_second l hbc.symm hac hab
      have hSb := positionalScore_sumPair p α
        (topShiftPref ({b, a} : Set A) w₁) (topShiftPref ({b, a} : Set A) w₂) b
      rw [score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_comm_second hw₁_ab),
        score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_first hw₂_ba)] at hSb
      intro y
      by_cases hyb : y = b
      · rw [hyb]
      · by_cases hya : y = a
        · rw [hya]
          have hSa := positionalScore_sumPair p α
            (topShiftPref ({b, a} : Set A) w₁) (topShiftPref ({b, a} : Set A) w₂) a
          rw [score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_comm_first hw₁_ab),
            score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_second hw₂_ba)] at hSa
          linarith
        · have hSy := positionalScore_sumPair p α
            (topShiftPref ({b, a} : Set A) w₁) (topShiftPref ({b, a} : Set A) w₂) y
          have hy1 := score_le_third_of_three_le hm hanti
            (three_le_altRank_topShiftPref_pair w₁ hab.symm hyb hya)
          have hy2 := score_le_third_of_three_le hm hanti
            (three_le_altRank_topShiftPref_pair w₂ hab.symm hyb hya)
          nlinarith
    · by_cases hxc : x = c
      · rw [hxc]
        have hw₁_bc : w₁.Strict b c := strict_twoTopOneBottomPref_bottom l hac hbc hbc
        have hw₂_cb : w₂.Strict c b := strict_threeTopPref_first l hbc
        have hSb := positionalScore_sumPair p α
          (topShiftPref ({b, c} : Set A) w₁) (topShiftPref ({b, c} : Set A) w₂) b
        rw [score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_first hw₁_bc),
          score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_comm_second hw₂_cb)] at hSb
        intro y
        by_cases hyb : y = b
        · rw [hyb]
        · by_cases hyc : y = c
          · rw [hyc]
            have hSc := positionalScore_sumPair p α
              (topShiftPref ({b, c} : Set A) w₁) (topShiftPref ({b, c} : Set A) w₂) c
            rw [score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_second hw₁_bc),
              score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_comm_first hw₂_cb)] at hSc
            linarith
          · have hSy := positionalScore_sumPair p α
              (topShiftPref ({b, c} : Set A) w₁) (topShiftPref ({b, c} : Set A) w₂) y
            have hy1 := score_le_third_of_three_le hm hanti
              (three_le_altRank_topShiftPref_pair w₁ hbc hyb hyc)
            have hy2 := score_le_third_of_three_le hm hanti
              (three_le_altRank_topShiftPref_pair w₂ hbc hyb hyc)
            nlinarith
      · have hw₁_bx : w₁.Strict b x := strict_twoTopOneBottomPref_second l hab hxa hxb
        have hw₂_bx : w₂.Strict b x := strict_threeTopPref_second l hbc.symm hxc hxb
        have hSb := positionalScore_sumPair p α
          (topShiftPref ({b, x} : Set A) w₁) (topShiftPref ({b, x} : Set A) w₂) b
        rw [score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_first hw₁_bx),
          score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_first hw₂_bx)] at hSb
        intro y
        have hSy := positionalScore_sumPair p α
          (topShiftPref ({b, x} : Set A) w₁) (topShiftPref ({b, x} : Set A) w₂) y
        have hy1 := score_le_first hm hanti (topShiftPref ({b, x} : Set A) w₁) y
        have hy2 := score_le_first hm hanti (topShiftPref ({b, x} : Set A) w₂) y
        nlinarith
  have hCR := isTopConsistent_iff.mp hTC R ⟨b, hb_nice⟩
  exact hb_notMem (hCR ▸ hb_nice)

/-- Case 2a: `n = 3 + 2p` (`p ≥ 1`) and `α₀ = α₁`, where `niceSet C R = Set.univ` while
`c ∉ C R`. -/
private theorem not_isTopConsistent_odd_case_a {N A : Type*} [Fintype N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) {p : ℕ} (hp : 1 ≤ p)
    (eN : N ≃ Fin 3 ⊕ (Fin p ⊕ Fin p))
    {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {C : SocialDecisionRule N A} {α : Fin (Fintype.card A) → ℝ}
    (hα : IsScoringVector α)
    (hCα : ∀ R : N → WeakOrderPref A, IsLinearProfile R → C R = scoringWinners α R)
    (h01_eq : α ⟨0, by omega⟩ = α ⟨1, by omega⟩)
    (hTC : IsTopConsistent C) : False := by
  have hm0 : 0 < Fintype.card A := by omega
  obtain ⟨hanti, hfirst_last⟩ := (isScoringVector_iff_first_gt_last hm0).mp hα
  let l := finLinearPref A
  have hl : l.IsLinear := isLinear_finLinearPref A
  let v₀ := threeTopPref a b c l
  let v₁ := threeTopPref b c a l
  let v₂ := threeTopPref c a b l
  let u₁ := twoTopOneBottomPref a b c l
  let u₂ := twoTopOneBottomPref b a c l
  let R₀ : Fin 3 ⊕ (Fin p ⊕ Fin p) → WeakOrderPref A :=
    Sum.elim ![v₀, v₁, v₂] (Sum.elim (fun _ ↦ u₁) (fun _ ↦ u₂))
  let R : N → WeakOrderPref A := fun i ↦ R₀ (eN i)
  have hR_lin : IsLinearProfile R := by
    rw [isLinearProfile_iff]
    intro i
    change (R₀ (eN i)).IsLinear
    rcases eN i with k | (_ | _)
    · fin_cases k <;> exact isLinear_threeTopPref hl
    · exact isLinear_twoTopOneBottomPref hl
    · exact isLinear_twoTopOneBottomPref hl
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnice_univ : niceSet C R = Set.univ := by
    ext x
    simp only [mem_niceSet_iff, Set.mem_univ, iff_true]
    intro y hyx
    rw [hCα _ (hR_lin.topShiftProfile x y), mem_scoringWinners_iff_forall]
    intro z
    rw [positionalScore_apply, positionalScore_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hscore_x : α (altRankFin (topShiftProfile R x y i) x) = α ⟨0, by omega⟩ := by
      rw [topShiftProfile_apply]
      rcases (isLinearProfile_iff.mp hR_lin i).strict_or_strict hyx.symm with hxy | hyx'
      · exact score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_first hxy)
      · rw [score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_comm_second hyx')]
        exact h01_eq.symm
    rw [hscore_x]
    exact score_le_first hm hanti (topShiftProfile R x y i) z
  have hc_notMem : c ∉ C R := by
    rw [hCα R hR_lin, scoringWinners_comp_equiv eN, mem_scoringWinners_iff_forall]
    intro hc_win
    have hSa := positionalScore_sumThreePair p α v₀ v₁ v₂ u₁ u₂ a
    rw [score_of_altRank_eq_one hm α (altRank_threeTopPref_first l),
      score_of_altRank_eq_three hm α (altRank_threeTopPref_third l hbc hab.symm hac.symm),
      score_of_altRank_eq_two hm α (altRank_threeTopPref_second l hac.symm),
      score_of_altRank_eq_one hm α (altRank_twoTopOneBottomPref_first l),
      score_of_altRank_eq_two hm α (altRank_twoTopOneBottomPref_second l hab.symm)] at hSa
    have hSc := positionalScore_sumThreePair p α v₀ v₁ v₂ u₁ u₂ c
    rw [score_of_altRank_eq_three hm α (altRank_threeTopPref_third l hab hac hbc),
      score_of_altRank_eq_two hm α (altRank_threeTopPref_second l hbc),
      score_of_altRank_eq_one hm α (altRank_threeTopPref_first l),
      score_of_altRank_eq_card hm α (altRank_twoTopOneBottomPref_bottom l hac hbc),
      score_of_altRank_eq_card hm α (altRank_twoTopOneBottomPref_bottom l hbc hac)] at hSc
    have hle := hc_win a
    nlinarith
  have hc_nice : c ∈ niceSet C R := by simp [hnice_univ]
  have hCR := isTopConsistent_iff.mp hTC R ⟨c, hc_nice⟩
  exact hc_notMem (hCR ▸ hc_nice)

/-- Case 2b: `n = 3 + 2p` (`p ≥ 1`) and `α₀ > α₁`, where `a ∈ niceSet C R`, `b ∈ C R`, and
`b ∉ niceSet C R`. -/
private theorem not_isTopConsistent_odd_case_b {N A : Type*} [Fintype N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) {p : ℕ} (hp : 1 ≤ p)
    (eN : N ≃ Fin 3 ⊕ (Fin p ⊕ Fin p))
    {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {C : SocialDecisionRule N A} {α : Fin (Fintype.card A) → ℝ}
    (hα : IsScoringVector α)
    (hCα : ∀ R : N → WeakOrderPref A, IsLinearProfile R → C R = scoringWinners α R)
    (h01_gt : α ⟨1, by omega⟩ < α ⟨0, by omega⟩)
    (hTC : IsTopConsistent C) : False := by
  have hanti : Antitone α := (isScoringVector_iff.mp hα).1
  have h2_le_1 : α ⟨2, by omega⟩ ≤ α ⟨1, by omega⟩ := hanti (Fin.mk_le_mk.mpr (by omega))
  have hlast_le_1 : α ⟨Fintype.card A - 1, by omega⟩ ≤ α ⟨1, by omega⟩ :=
    hanti (Fin.mk_le_mk.mpr (by omega))
  let l := finLinearPref A
  have hl : l.IsLinear := isLinear_finLinearPref A
  let v₀ := threeTopPref a b c l
  let v₁ := threeTopPref b c a l
  let v₂ := threeTopPref c a b l
  let u₁ := twoTopOneBottomPref a b c l
  let u₂ := twoTopOneBottomPref b a c l
  let R₀ : Fin 3 ⊕ (Fin p ⊕ Fin p) → WeakOrderPref A :=
    Sum.elim ![v₀, v₁, v₂] (Sum.elim (fun _ ↦ u₁) (fun _ ↦ u₂))
  let R : N → WeakOrderPref A := fun i ↦ R₀ (eN i)
  have hR_lin : IsLinearProfile R := by
    rw [isLinearProfile_iff]
    intro i
    change (R₀ (eN i)).IsLinear
    rcases eN i with k | (_ | _)
    · fin_cases k <;> exact isLinear_threeTopPref hl
    · exact isLinear_twoTopOneBottomPref hl
    · exact isLinear_twoTopOneBottomPref hl
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  -- Pair `{a, b}` in `topShiftProfile R a b`: `a` wins uniquely (`S_α(a) - S_α(b) = α₀ - α₁ > 0`).
  have hv₀_ab : v₀.Strict a b := strict_threeTopPref_first l hab.symm
  have hv₁_ba : v₁.Strict b a := strict_threeTopPref_first l hab
  have hv₂_ab : v₂.Strict a b := strict_threeTopPref_second l hac.symm hbc hab.symm
  have hu₁_ab : u₁.Strict a b := strict_twoTopOneBottomPref_first l hab.symm
  have hu₂_ba : u₂.Strict b a := strict_twoTopOneBottomPref_first l hab
  have hSab_a := positionalScore_sumThreePair p α
    (topShiftPref ({a, b} : Set A) v₀) (topShiftPref ({a, b} : Set A) v₁)
    (topShiftPref ({a, b} : Set A) v₂) (topShiftPref ({a, b} : Set A) u₁)
    (topShiftPref ({a, b} : Set A) u₂) a
  rw [score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_first hv₀_ab),
    score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_comm_second hv₁_ba),
    score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_first hv₂_ab),
    score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_first hu₁_ab),
    score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_comm_second hu₂_ba)] at hSab_a
  have hSab_b := positionalScore_sumThreePair p α
    (topShiftPref ({a, b} : Set A) v₀) (topShiftPref ({a, b} : Set A) v₁)
    (topShiftPref ({a, b} : Set A) v₂) (topShiftPref ({a, b} : Set A) u₁)
    (topShiftPref ({a, b} : Set A) u₂) b
  rw [score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_second hv₀_ab),
    score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_comm_first hv₁_ba),
    score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_second hv₂_ab),
    score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_second hu₁_ab),
    score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_comm_first hu₂_ba)] at hSab_b
  have ha_mem_ab : a ∈ C (topShiftProfile R a b) := by
    rw [hCα _ (hR_lin.topShiftProfile a b), topShiftProfile_comp_equiv,
      scoringWinners_comp_equiv eN, topShiftProfile_sumElim, topShiftProfile_sumElim,
      topShiftProfile_vecThree, topShiftProfile_const, topShiftProfile_const,
      mem_scoringWinners_iff_forall]
    intro z
    by_cases hza : z = a
    · rw [hza]
    · by_cases hzb : z = b
      · rw [hzb]; linarith
      · have hSab_z := positionalScore_sumThreePair p α
          (topShiftPref ({a, b} : Set A) v₀) (topShiftPref ({a, b} : Set A) v₁)
          (topShiftPref ({a, b} : Set A) v₂) (topShiftPref ({a, b} : Set A) u₁)
          (topShiftPref ({a, b} : Set A) u₂) z
        have hz0 := score_le_third_of_three_le hm hanti
          (three_le_altRank_topShiftPref_pair v₀ hab hza hzb)
        have hz1 := score_le_third_of_three_le hm hanti
          (three_le_altRank_topShiftPref_pair v₁ hab hza hzb)
        have hz2 := score_le_third_of_three_le hm hanti
          (three_le_altRank_topShiftPref_pair v₂ hab hza hzb)
        have hz3 := score_le_third_of_three_le hm hanti
          (three_le_altRank_topShiftPref_pair u₁ hab hza hzb)
        have hz4 := score_le_third_of_three_le hm hanti
          (three_le_altRank_topShiftPref_pair u₂ hab hza hzb)
        nlinarith
  have hb_notMem_ab : b ∉ C (topShiftProfile R a b) := by
    rw [hCα _ (hR_lin.topShiftProfile a b), topShiftProfile_comp_equiv,
      scoringWinners_comp_equiv eN, topShiftProfile_sumElim, topShiftProfile_sumElim,
      topShiftProfile_vecThree, topShiftProfile_const, topShiftProfile_const,
      mem_scoringWinners_iff_forall]
    intro hb_win
    have hle := hb_win a
    linarith
  have hb_not_nice : b ∉ niceSet C R := by
    intro hb_nice
    have hmem := mem_niceSet_iff.mp hb_nice a hab
    rw [topShiftProfile_comm R b a] at hmem
    exact hb_notMem_ab hmem
  have ha_nice : a ∈ niceSet C R := by
    rw [mem_niceSet_iff]
    intro y hya
    by_cases hyb : y = b
    · rw [hyb]; exact ha_mem_ab
    · by_cases hyc : y = c
      · rw [hyc]
        have hv₀_ac : v₀.Strict a c := strict_threeTopPref_first l hac.symm
        have hv₁_ca : v₁.Strict c a := strict_threeTopPref_second l hbc hab hac
        have hv₂_ca : v₂.Strict c a := strict_threeTopPref_first l hac
        have hu₁_ac : u₁.Strict a c := strict_twoTopOneBottomPref_first l hac.symm
        have hu₂_ac : u₂.Strict a c := strict_twoTopOneBottomPref_bottom l hbc hac hac
        rw [hCα _ (hR_lin.topShiftProfile a c), topShiftProfile_comp_equiv,
          scoringWinners_comp_equiv eN, topShiftProfile_sumElim, topShiftProfile_sumElim,
          topShiftProfile_vecThree, topShiftProfile_const, topShiftProfile_const,
          mem_scoringWinners_iff_forall]
        have hSac_a := positionalScore_sumThreePair p α
          (topShiftPref ({a, c} : Set A) v₀) (topShiftPref ({a, c} : Set A) v₁)
          (topShiftPref ({a, c} : Set A) v₂) (topShiftPref ({a, c} : Set A) u₁)
          (topShiftPref ({a, c} : Set A) u₂) a
        rw [score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_first hv₀_ac),
          score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_comm_second hv₁_ca),
          score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_comm_second hv₂_ca),
          score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_first hu₁_ac),
          score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_first hu₂_ac)] at hSac_a
        intro z
        by_cases hza : z = a
        · rw [hza]
        · by_cases hzc : z = c
          · rw [hzc]
            have hSac_c := positionalScore_sumThreePair p α
              (topShiftPref ({a, c} : Set A) v₀) (topShiftPref ({a, c} : Set A) v₁)
              (topShiftPref ({a, c} : Set A) v₂) (topShiftPref ({a, c} : Set A) u₁)
              (topShiftPref ({a, c} : Set A) u₂) c
            rw [score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_second hv₀_ac),
              score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_comm_first hv₁_ca),
              score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_comm_first hv₂_ca),
              score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_second hu₁_ac),
              score_of_altRank_eq_two hm α (altRank_topShiftPref_pair_second hu₂_ac)] at hSac_c
            nlinarith
          · have hSac_z := positionalScore_sumThreePair p α
              (topShiftPref ({a, c} : Set A) v₀) (topShiftPref ({a, c} : Set A) v₁)
              (topShiftPref ({a, c} : Set A) v₂) (topShiftPref ({a, c} : Set A) u₁)
              (topShiftPref ({a, c} : Set A) u₂) z
            have hz0 := score_le_third_of_three_le hm hanti
              (three_le_altRank_topShiftPref_pair v₀ hac hza hzc)
            have hz1 := score_le_third_of_three_le hm hanti
              (three_le_altRank_topShiftPref_pair v₁ hac hza hzc)
            have hz2 := score_le_third_of_three_le hm hanti
              (three_le_altRank_topShiftPref_pair v₂ hac hza hzc)
            have hz3 := score_le_third_of_three_le hm hanti
              (three_le_altRank_topShiftPref_pair u₁ hac hza hzc)
            have hz4 := score_le_third_of_three_le hm hanti
              (three_le_altRank_topShiftPref_pair u₂ hac hza hzc)
            nlinarith
      · -- `y ∉ {a, b, c}`: every voter strictly prefers `a` to `y`.
        rw [hCα _ (hR_lin.topShiftProfile a y), mem_scoringWinners_iff_forall]
        intro z
        rw [positionalScore_apply, positionalScore_apply]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hstrict_ay : (R i).Strict a y := by
          change (R₀ (eN i)).Strict a y
          rcases eN i with k | (_ | _)
          · fin_cases k
            · exact strict_threeTopPref_first l hya
            · exact strict_threeTopPref_third l hab.symm hac.symm hyb hyc hya
            · exact strict_threeTopPref_second l hac.symm hyc hya
          · exact strict_twoTopOneBottomPref_first l hya
          · exact strict_twoTopOneBottomPref_second l hab.symm hyb hya
        rw [topShiftProfile_apply,
          score_of_altRank_eq_one hm α (altRank_topShiftPref_pair_first hstrict_ay)]
        exact score_le_first hm hanti (topShiftPref ({a, y} : Set A) (R i)) z
  have hb_mem : b ∈ C R := by
    rw [hCα R hR_lin, scoringWinners_comp_equiv eN, mem_scoringWinners_iff_forall]
    have hSb := positionalScore_sumThreePair p α v₀ v₁ v₂ u₁ u₂ b
    rw [score_of_altRank_eq_two hm α (altRank_threeTopPref_second l hab),
      score_of_altRank_eq_one hm α (altRank_threeTopPref_first l),
      score_of_altRank_eq_three hm α (altRank_threeTopPref_third l hac.symm hbc.symm hab),
      score_of_altRank_eq_two hm α (altRank_twoTopOneBottomPref_second l hab),
      score_of_altRank_eq_one hm α (altRank_twoTopOneBottomPref_first l)] at hSb
    intro z
    by_cases hzb : z = b
    · rw [hzb]
    · by_cases hza : z = a
      · rw [hza]
        have hSa := positionalScore_sumThreePair p α v₀ v₁ v₂ u₁ u₂ a
        rw [score_of_altRank_eq_one hm α (altRank_threeTopPref_first l),
          score_of_altRank_eq_three hm α (altRank_threeTopPref_third l hbc hab.symm hac.symm),
          score_of_altRank_eq_two hm α (altRank_threeTopPref_second l hac.symm),
          score_of_altRank_eq_one hm α (altRank_twoTopOneBottomPref_first l),
          score_of_altRank_eq_two hm α (altRank_twoTopOneBottomPref_second l hab.symm)] at hSa
        linarith
      · by_cases hzc : z = c
        · rw [hzc]
          have hSc := positionalScore_sumThreePair p α v₀ v₁ v₂ u₁ u₂ c
          rw [score_of_altRank_eq_three hm α (altRank_threeTopPref_third l hab hac hbc),
            score_of_altRank_eq_two hm α (altRank_threeTopPref_second l hbc),
            score_of_altRank_eq_one hm α (altRank_threeTopPref_first l),
            score_of_altRank_eq_card hm α (altRank_twoTopOneBottomPref_bottom l hac hbc),
            score_of_altRank_eq_card hm α (altRank_twoTopOneBottomPref_bottom l hbc hac)] at hSc
          nlinarith
        · have hSz := positionalScore_sumThreePair p α v₀ v₁ v₂ u₁ u₂ z
          have hz0 := score_le_third_of_three_le hm hanti (Nat.le_of_succ_le
            (four_le_altRank_threeTopPref l hab hac hbc hza hzb hzc))
          have hz1 := score_le_third_of_three_le hm hanti (Nat.le_of_succ_le
            (four_le_altRank_threeTopPref l hbc hab.symm hac.symm hzb hzc hza))
          have hz2 := score_le_third_of_three_le hm hanti (Nat.le_of_succ_le
            (four_le_altRank_threeTopPref l hac.symm hbc.symm hab hzc hza hzb))
          have hz3 := score_le_third_of_three_le hm hanti
            (three_le_altRank_twoTopOneBottomPref (z := c) l hab hza hzb)
          have hz4 := score_le_third_of_three_le hm hanti
            (three_le_altRank_twoTopOneBottomPref (z := c) l hab.symm hzb hza)
          nlinarith
  have hCR := isTopConsistent_iff.mp hTC R ⟨a, ha_nice⟩
  exact hb_not_nice (hCR ▸ hb_mem)

/-- For at least three alternatives (`3 ≤ Fintype.card A`) and at least two voters
(`2 ≤ Fintype.card N`) with `Fintype.card N ≠ 3`, every `L`-scoring social decision rule fails to
satisfy top consistency. -/
theorem not_isTopConsistent_of_isLScoringSDR {N A : Type*} [Fintype N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) (hn : 2 ≤ Fintype.card N) (hn3 : Fintype.card N ≠ 3)
    {C : SocialDecisionRule N A} (hC : IsLScoringSDR C) :
    ¬ IsTopConsistent C := by
  rcases isLScoringSDR_iff.mp hC with ⟨α, hα, hCα⟩
  intro hTC
  have hm0 : 0 < Fintype.card A := by omega
  obtain ⟨hanti, hfirst_last⟩ := (isScoringVector_iff_first_gt_last hm0).mp hα
  let eA := (Fintype.equivFin A).symm
  let a : A := eA ⟨0, by omega⟩
  let b : A := eA ⟨1, by omega⟩
  let c : A := eA ⟨2, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := eA.injective h; simp at this
  have hac : a ≠ c := fun h ↦ by have := eA.injective h; simp at this
  have hbc : b ≠ c := fun h ↦ by have := eA.injective h; simp at this
  rcases Nat.even_or_odd (Fintype.card N) with ⟨p, hp⟩ | ⟨k, hk⟩
  · have hp1 : 1 ≤ p := by omega
    have hcard : Fintype.card N = Fintype.card (Fin p ⊕ Fin p) := by
      simp [Fintype.card_sum]
      omega
    let eN : N ≃ Fin p ⊕ Fin p := Fintype.equivOfCardEq hcard
    have h1_le_0 : α ⟨1, by omega⟩ ≤ α ⟨0, by omega⟩ := hanti (Fin.mk_le_mk.mpr (by omega))
    have h2_le_1 : α ⟨2, by omega⟩ ≤ α ⟨1, by omega⟩ := hanti (Fin.mk_le_mk.mpr (by omega))
    have hlast_le_2 : α ⟨Fintype.card A - 1, by omega⟩ ≤ α ⟨2, by omega⟩ :=
      hanti (Fin.mk_le_mk.mpr (by omega))
    rcases lt_or_eq_of_le h1_le_0 with h01_gt | h01_eq
    · rcases lt_or_eq_of_le h2_le_1 with h12_gt | h12_eq
      · exact not_isTopConsistent_even_case_a hm hp1 eN hab hac hbc hα hCα (by linarith) hTC
      · exact not_isTopConsistent_even_case_b hm hp1 eN hab hac hbc hα hCα h12_eq h01_gt hTC
    · exact not_isTopConsistent_even_case_a hm hp1 eN hab hac hbc hα hCα (by linarith) hTC
  · have hk2 : 2 ≤ k := by omega
    let p : ℕ := k - 1
    have hp1 : 1 ≤ p := by omega
    have hcard : Fintype.card N = Fintype.card (Fin 3 ⊕ (Fin p ⊕ Fin p)) := by
      simp [Fintype.card_sum]
      omega
    let eN : N ≃ Fin 3 ⊕ (Fin p ⊕ Fin p) := Fintype.equivOfCardEq hcard
    have h1_le_0 : α ⟨1, by omega⟩ ≤ α ⟨0, by omega⟩ := hanti (Fin.mk_le_mk.mpr (by omega))
    rcases lt_or_eq_of_le h1_le_0 with h01_gt | h01_eq
    · exact not_isTopConsistent_odd_case_b hm hp1 eN hab hac hbc hα hCα h01_gt hTC
    · exact not_isTopConsistent_odd_case_a hm hp1 eN hab hac hbc hα hCα h01_eq.symm hTC

/-! ### Concrete Positional Scoring Rule and Borda Witness -/

/-- The unrestricted positional scoring social decision rule selecting `scoringWinners α R` on
every preference profile `R`. -/
noncomputable def scoringFallbackSDR {N A : Type*} [Fintype N] [Fintype A] [Nonempty A]
    (α : Fin (Fintype.card A) → ℝ) : SocialDecisionRule N A where
  toFun := scoringWinners α
  nonempty' := scoringWinners_nonempty α

@[simp]
theorem scoringFallbackSDR_apply {N A : Type*} [Fintype N] [Fintype A] [Nonempty A]
    (α : Fin (Fintype.card A) → ℝ) (R : N → WeakOrderPref A) :
    scoringFallbackSDR α R = scoringWinners α R := by rfl

/-- For any scoring vector `α`, `scoringFallbackSDR α` is an `L`-scoring social decision rule. -/
theorem isLScoringSDR_scoringFallbackSDR {N A : Type*} [Fintype N] [Fintype A] [Nonempty A]
    {α : Fin (Fintype.card A) → ℝ} (hα : IsScoringVector α) :
    IsLScoringSDR (scoringFallbackSDR (N := N) α) := by
  rw [isLScoringSDR_iff]
  exact ⟨α, hα, fun _ _ ↦ rfl⟩

/-- Borda scoring weights `(2, 1, 0)` on `Fin 3`. -/
def bordaFinThreeWeights (k : Fin (Fintype.card (Fin 3))) : ℝ :=
  (2 : ℝ) - (k.1 : ℝ)

theorem isScoringVector_bordaFinThreeWeights :
    IsScoringVector bordaFinThreeWeights := by
  rw [isScoringVector_iff]
  refine ⟨fun i j hij ↦ ?_, ⟨0, by decide⟩, ⟨2, by decide⟩, ?_⟩
  · have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij
    dsimp [bordaFinThreeWeights]
    linarith
  · simp [bordaFinThreeWeights]

/-- Concrete Borda `L`-scoring rule on `N = Fin 2` and `A = Fin 3` witnessing joint satisfiability
of all hypotheses of `not_isTopConsistent_of_isLScoringSDR`, together with failure of top
consistency. -/
theorem bordaFinThree_not_isTopConsistent :
    3 ≤ Fintype.card (Fin 3) ∧
      2 ≤ Fintype.card (Fin 2) ∧
      Fintype.card (Fin 2) ≠ 3 ∧
      IsLScoringSDR (scoringFallbackSDR (N := Fin 2) bordaFinThreeWeights) ∧
      ¬ IsTopConsistent (scoringFallbackSDR (N := Fin 2) bordaFinThreeWeights) := by
  have hm : 3 ≤ Fintype.card (Fin 3) := by decide
  have hn : 2 ≤ Fintype.card (Fin 2) := by decide
  have hn3 : Fintype.card (Fin 2) ≠ 3 := by decide
  have hL : IsLScoringSDR (scoringFallbackSDR (N := Fin 2) bordaFinThreeWeights) :=
    isLScoringSDR_scoringFallbackSDR isScoringVector_bordaFinThreeWeights
  exact ⟨hm, hn, hn3, hL, not_isTopConsistent_of_isLScoringSDR hm hn hn3 hL⟩

end ScoringFailsTC

end Papers.arxiv_2111_14417
