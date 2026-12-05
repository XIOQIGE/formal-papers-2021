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

import Mathlib.Data.Fintype.Card

/-!
# Independence of Top Consistency, Top Anonymity, Top Neutrality, and Top Monotonicity

This module formalizes the first four independence examples of Section 4 of Aurelien Mekuko Yonta,
Matias Núñez, Issofa Moyouwou, and Nicolas Gabriel Andjiga, *An axiomatic derivation of
Condorcet-consistent social decision rules* (`arXiv:2111.14417v1`), establishing that top
consistency (`TC`, even when weakened to `WTC`), top anonymity (`TA`), top neutrality (`TN`), and
top monotonicity (`TM`) cannot be dropped on any finite electorate and alternative set with
`2 ≤ Fintype.card N` and `3 ≤ Fintype.card A`, under standard Lean axioms. Rule `C₅` (top
rationality) and the combined independence theorem live in
`Papers.arxiv_2111_14417.RationalityIndependence`.

## Main declarations

- `Papers.arxiv_2111_14417.twoProfileCondorcetSDR`,
  `Papers.arxiv_2111_14417.exists_sdr_drop_topConsistent`: rule `C₁` selecting
  `condorcetWinners R` on `2`-profiles and `Set.univ` otherwise (`WTC`, `TA`, `TN`, `TS`, `TM`,
  `TR`, `¬ IsCondorcetConsistent`, `¬ IsTopConsistent`).
- `Papers.arxiv_2111_14417.serialDictStep`,
  `Papers.arxiv_2111_14417.serialDictatorshipSDR`,
  `Papers.arxiv_2111_14417.mem_serialDictatorshipSDR_iff`,
  `Papers.arxiv_2111_14417.exists_sdr_drop_topAnonymous`: iterative top-refinement serial
  dictatorship `C₂`, its lexicographic characterization, and independence of `TA`.
- `Papers.arxiv_2111_14417.restrictComplPref`,
  `Papers.arxiv_2111_14417.excludeAltCondorcetSDR`,
  `Papers.arxiv_2111_14417.exists_sdr_drop_topNeutral`: rule `C₃` restricting Condorcet winners
  to `{x : A // x ≠ a}` with fallback `{a}ᶜ`, proving independence of `TN`.
- `Papers.arxiv_2111_14417.literalStrictParetoSet`,
  `Papers.arxiv_2111_14417.literalStrictParetoSet_eq_empty`,
  `Papers.arxiv_2111_14417.literalStrictParetoNe_universalIndiff_fin_eq_empty`,
  `Papers.arxiv_2111_14417.exists_sdr_drop_topMonotone`: counterexamples to the literal strict
  formula printed for `C₄`, together with independence of `TM` via `GameTheory.weakParetoSDR`.

## Source correspondence

- Section 4 (`001_11_2021_Condorcet_Axiomatic_Derivation.tex` lines 877–957):
  `C₁` (lines 883–900), `C₂` (lines 906–928), `C₃` (lines 929–945), and `C₄` (lines 946–957).

## Formalization Notes

- In Section 4 (`001_11_2021_Condorcet_Axiomatic_Derivation.tex` lines 950–951), the displayed
  set `{x ∈ A : ∀ y ∈ A, ∃ i ∈ N, x ≻_{R_i} y}` is empty on every profile (`y = x` violates
  irreflexivity), and even restricting to `y ≠ x` gives `∅` on universal indifference
  (`literalStrictParetoSet_eq_empty`, `literalStrictParetoNe_universalIndiff_fin_eq_empty`).
  Replacing `≻_{R_i}` with `≽_{R_i}` recovers `GameTheory.weakParetoSDR`
  (`README.md#formalization-notes`). See `RationalityIndependence.lean` for `C₅`.
-/

public section

namespace Papers.arxiv_2111_14417

open GameTheory

/-! ### Internal Helpers -/

private theorem exists_distinct_voters {N : Type*} [Fintype N] (hn : 2 ≤ Fintype.card N) :
    ∃ i₀ i₁ : N, i₀ ≠ i₁ :=
  Fintype.one_lt_card_iff.mp (by omega)

private theorem exists_ne_pair_of_three_le_card {A : Type*} [Fintype A]
    (hm : 3 ≤ Fintype.card A) (x y : A) : ∃ z : A, z ≠ x ∧ z ≠ y := by
  classical
  have hsub : (Finset.univ \ {x, y}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : (Finset.univ : Finset A).card ≤ ({x, y} : Finset A).card := by
      refine Finset.card_le_card fun z hz ↦ ?_
      by_contra hzn
      exact Finset.notMem_empty z (hemp ▸ Finset.mem_sdiff.mpr ⟨hz, hzn⟩)
    have hpair : ({x, y} : Finset A).card ≤ 2 := (Finset.card_insert_le x {y}).trans (by simp)
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨z, hz⟩ := hsub
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
  push Not at hz
  exact ⟨z, hz.2.1, hz.2.2⟩

private theorem exists_three_distinct {A : Type*} [Fintype A] (hm : 3 ≤ Fintype.card A) :
    ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a⟩ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨b, hba, -⟩ := exists_ne_pair_of_three_le_card hm a a
  obtain ⟨c, hca, hcb⟩ := exists_ne_pair_of_three_le_card hm a b
  exact ⟨a, b, c, hba.symm, hca.symm, hcb.symm⟩

private theorem condorcetWinners_topShiftProfile_topMonotone_step {N A : Type*}
    [Finite N] [Nonempty N] {R Q : N → WeakOrderPref A} {x y z : A}
    (hxy : x ≠ y) (hzx : z ≠ x)
    (hx : x ∈ condorcetWinners (topShiftProfile R x y))
    (hadd : IsAdditionalSupport R Q x z) :
    x ∈ condorcetWinners (topShiftProfile Q x y) ∧
      z ∉ condorcetWinners (topShiftProfile Q x y) := by
  have hle := (mem_condorcetWinners_topShiftProfile_left_iff R hxy).mp hx
  have hmono := strictPrefCount_mono_of_isMaskinShift (isAdditionalSupport_iff.mp hadd).1 y
  refine ⟨(mem_condorcetWinners_topShiftProfile_left_iff Q hxy).mpr (by omega), ?_⟩
  by_cases hzy : z = y
  · subst hzy
    have hlt := strictPrefCount_lt_of_isAdditionalSupport hadd
    rw [mem_condorcetWinners_topShiftProfile_right_iff Q hxy]
    omega
  · intro hzmem
    rcases Set.mem_insert_iff.mp (condorcetWinners_topShiftProfile_subset_pair Q hzmem) with
      rfl | hzy'
    · exact hzx rfl
    · exact hzy (Set.mem_singleton_iff.mp hzy')

/-- Weak order `a ≻ b ≻ (rest tied)` used to build explicit counterexample profiles. -/
private def twoTopChainPref {A : Type*} (a b : A) : WeakOrderPref A :=
  lexSplitPref {a} (WeakOrderPref.universalIndiff A)
    (lexSplitPref {b} (WeakOrderPref.universalIndiff A) (WeakOrderPref.universalIndiff A))

private theorem strict_twoTopChainPref_first {A : Type*} (a b : A) {z : A} (hz : z ≠ a) :
    (twoTopChainPref a b).Strict a z :=
  strict_lexSplitPref_of_mem_of_notMem _ _ (Set.mem_singleton a) (Set.mem_singleton_iff.not.mpr hz)

private theorem strict_twoTopChainPref_second {A : Type*} {a b z : A}
    (hba : b ≠ a) (hza : z ≠ a) (hzb : z ≠ b) : (twoTopChainPref a b).Strict b z :=
  (strict_lexSplitPref_of_notMem (Set.mem_singleton_iff.not.mpr hba)
    (Set.mem_singleton_iff.not.mpr hza)).mpr
    (strict_lexSplitPref_of_mem_of_notMem _ _ (Set.mem_singleton b)
      (Set.mem_singleton_iff.not.mpr hzb))

private theorem not_strict_twoTopChainPref_of_ne {A : Type*} {a b t : A}
    (hta : t ≠ a) (htb : t ≠ b) (z : A) : ¬ (twoTopChainPref a b).Strict t z := by
  rw [WeakOrderPref.not_strict_iff]
  dsimp [twoTopChainPref]
  by_cases hza : z = a
  · subst hza
    exact (lexSplitPref_apply _ _ _ _ _).mpr
      (Or.inl ⟨Set.mem_singleton z, Set.mem_singleton_iff.not.mpr hta⟩)
  · refine (lexSplitPref_apply_of_notMem (Set.mem_singleton_iff.not.mpr hza)
      (Set.mem_singleton_iff.not.mpr hta)).mpr ?_
    by_cases hzb : z = b
    · subst hzb
      exact (lexSplitPref_apply _ _ _ _ _).mpr
        (Or.inl ⟨Set.mem_singleton z, Set.mem_singleton_iff.not.mpr htb⟩)
    · exact (lexSplitPref_apply_of_notMem (Set.mem_singleton_iff.not.mpr hzb)
        (Set.mem_singleton_iff.not.mpr htb)).mpr (WeakOrderPref.universalIndiff_apply z t)

private theorem condorcetWinners_eq_singleton_of_forall_strict {N A : Type*} [Finite N]
    [Nonempty N] {R : N → WeakOrderPref A} {a : A}
    (hall : ∀ z : A, z ≠ a → ∀ i : N, (R i).Strict a z) :
    condorcetWinners R = {a} := by
  cases nonempty_fintype N
  ext z
  rw [mem_condorcetWinners_iff, isCondorcetWinner_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_contra hza
    have h1 := strictPrefCount_eq_card_of_forall (hall z hza)
    have h2 : strictPrefCount R z a = 0 :=
      strictPrefCount_eq_zero_of_forall_not fun i hza' ↦
        WeakOrderPref.strict_asymm (hall z hza i) hza'
    have hle := hz a (Ne.symm hza)
    rw [h1, h2] at hle
    exact absurd hle (Nat.not_le.mpr Fintype.card_pos)
  · rintro rfl y hya
    rw [strictPrefCount_eq_zero_of_forall_not fun i hya' ↦
      WeakOrderPref.strict_asymm (hall y hya i) hya']
    exact Nat.zero_le _

/-! ### Rule `C₁`: Top Consistency Cannot Be Dropped (Nor Weakened to WTC) -/

section RuleC1

/-- Choice set of `C₁`: returns `condorcetWinners R` when `R` is a `2`-profile and `Set.univ`
otherwise. -/
noncomputable def twoProfileCondorcetSet {N A : Type*} (R : N → WeakOrderPref A) : Set A :=
  by classical exact if IsTwoProfile R then condorcetWinners R else Set.univ

theorem twoProfileCondorcetSet_of_isTwoProfile {N A : Type*} {R : N → WeakOrderPref A}
    (hR : IsTwoProfile R) : twoProfileCondorcetSet R = condorcetWinners R := by
  dsimp [twoProfileCondorcetSet]
  split_ifs; rfl

theorem twoProfileCondorcetSet_of_not_isTwoProfile {N A : Type*} {R : N → WeakOrderPref A}
    (hR : ¬ IsTwoProfile R) : twoProfileCondorcetSet R = Set.univ := by
  dsimp [twoProfileCondorcetSet]
  split_ifs; rfl

theorem twoProfileCondorcetSet_nonempty {N A : Type*} [Finite N] [Nonempty N] [Nonempty A]
    (R : N → WeakOrderPref A) : (twoProfileCondorcetSet R).Nonempty := by
  by_cases hR : IsTwoProfile R
  · rw [twoProfileCondorcetSet_of_isTwoProfile hR]
    exact hR.condorcetWinners_nonempty
  · rw [twoProfileCondorcetSet_of_not_isTwoProfile hR]
    exact Set.univ_nonempty

/-- Social decision rule `C₁` selecting `condorcetWinners R` on `2`-profiles and `Set.univ`
otherwise. -/
noncomputable def twoProfileCondorcetSDR (N A : Type*) [Finite N] [Nonempty N] [Nonempty A] :
    SocialDecisionRule N A where
  toFun := twoProfileCondorcetSet
  nonempty' := twoProfileCondorcetSet_nonempty

@[simp]
theorem twoProfileCondorcetSDR_apply {N A : Type*} [Finite N] [Nonempty N] [Nonempty A]
    (R : N → WeakOrderPref A) : twoProfileCondorcetSDR N A R = twoProfileCondorcetSet R := by rfl

theorem twoProfileCondorcetSDR_topShiftProfile {N A : Type*} [Finite N] [Nonempty N] [Nonempty A]
    (R : N → WeakOrderPref A) {x y : A} (hxy : x ≠ y) :
    twoProfileCondorcetSDR N A (topShiftProfile R x y) =
      condorcetWinners (topShiftProfile R x y) :=
  twoProfileCondorcetSet_of_isTwoProfile (isTwoProfile_topShiftProfile R hxy)

/-- The nice set of `twoProfileCondorcetSDR` coincides with `condorcetWinners R` on every
profile. -/
theorem niceSet_twoProfileCondorcetSDR_eq {N A : Type*} [Finite N] [Nonempty N] [Nonempty A]
    (R : N → WeakOrderPref A) :
    niceSet (twoProfileCondorcetSDR N A) R = condorcetWinners R := by
  ext x
  rw [mem_niceSet_iff, mem_condorcetWinners_iff, isCondorcetWinner_iff]
  refine ⟨fun hx y hyx ↦ ?_, fun hx y hyx ↦ ?_⟩
  · have hmem := hx y hyx
    rw [twoProfileCondorcetSDR_topShiftProfile R hyx.symm] at hmem
    exact (mem_condorcetWinners_topShiftProfile_left_iff R hyx.symm).mp hmem
  · rw [twoProfileCondorcetSDR_topShiftProfile R hyx.symm]
    exact (mem_condorcetWinners_topShiftProfile_left_iff R hyx.symm).mpr (hx y hyx)

theorem isWeakTopConsistent_twoProfileCondorcetSDR {N A : Type*}
    [Finite N] [Nonempty N] [Nonempty A] :
    IsWeakTopConsistent (twoProfileCondorcetSDR N A) := by
  rw [isWeakTopConsistent_iff]
  intro R
  rw [niceSet_twoProfileCondorcetSDR_eq, twoProfileCondorcetSDR_apply]
  by_cases hR : IsTwoProfile R
  · rw [twoProfileCondorcetSet_of_isTwoProfile hR]
  · rw [twoProfileCondorcetSet_of_not_isTwoProfile hR]
    exact Set.subset_univ _

theorem isTopAnonymous_twoProfileCondorcetSDR {N A : Type*}
    [Finite N] [Nonempty N] [Nonempty A] :
    IsTopAnonymous (twoProfileCondorcetSDR N A) := by
  rw [isTopAnonymous_iff]
  intro R hR π
  rw [twoProfileCondorcetSDR_apply, twoProfileCondorcetSDR_apply,
    twoProfileCondorcetSet_of_isTwoProfile hR,
    twoProfileCondorcetSet_of_isTwoProfile (hR.permuteProfile π),
    condorcetWinners_permuteProfile]

theorem isTopNeutral_twoProfileCondorcetSDR {N A : Type*}
    [Finite N] [Nonempty N] [Nonempty A] :
    IsTopNeutral (twoProfileCondorcetSDR N A) := by
  rw [isTopNeutral_iff]
  intro R hR σ
  rw [twoProfileCondorcetSDR_apply, twoProfileCondorcetSDR_apply,
    twoProfileCondorcetSet_of_isTwoProfile hR,
    twoProfileCondorcetSet_of_isTwoProfile (hR.relabelProfile σ),
    condorcetWinners_relabelProfile]

theorem isTopSymmetric_twoProfileCondorcetSDR {N A : Type*}
    [Finite N] [Nonempty N] [Nonempty A] :
    IsTopSymmetric (twoProfileCondorcetSDR N A) :=
  isTopSymmetric_iff.mpr
    ⟨isTopNeutral_twoProfileCondorcetSDR, isTopAnonymous_twoProfileCondorcetSDR⟩

theorem isTopMonotone_twoProfileCondorcetSDR {N A : Type*}
    [Finite N] [Nonempty N] [Nonempty A] :
    IsTopMonotone (twoProfileCondorcetSDR N A) := by
  rw [isTopMonotone_iff]
  intro R Q x y hxy z hzx hx hadd
  rw [twoProfileCondorcetSDR_topShiftProfile R hxy] at hx
  rw [twoProfileCondorcetSDR_topShiftProfile Q hxy]
  exact condorcetWinners_topShiftProfile_topMonotone_step hxy hzx hx hadd

theorem isTopRational_twoProfileCondorcetSDR {N A : Type*}
    [Finite N] [Nonempty N] [Nonempty A] :
    IsTopRational (twoProfileCondorcetSDR N A) := by
  rw [isTopRational_iff]
  intro R x y hxy
  rw [twoProfileCondorcetSDR_topShiftProfile R hxy]
  obtain ⟨w, hw⟩ := condorcetWinners_topShiftProfile_nonempty R hxy
  exact ⟨w, hw, condorcetWinners_topShiftProfile_subset_pair R hw⟩

private theorem exists_nonTwoProfile_unique_condorcetWinner {N A : Type*} [Fintype N] [Fintype A]
    (hn : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ∃ (R : N → WeakOrderPref A) (a b : A),
      a ≠ b ∧ ¬ IsTwoProfile R ∧ condorcetWinners R = {a} := by
  classical
  have hN : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀, i₁, hi₀₁⟩ := exists_distinct_voters hn
  obtain ⟨a, b, c, hab, -, hbc⟩ := exists_three_distinct hm
  let R : N → WeakOrderPref A := fun i ↦
    if i = i₀ then twoTopChainPref a b else twoTopChainPref a c
  refine ⟨R, a, b, hab, ?_, condorcetWinners_eq_singleton_of_forall_strict fun z hz i ↦ ?_⟩
  · intro hTwo
    rcases isTwoProfile_iff.mp hTwo with ⟨x, y, hxy, htop⟩
    obtain ⟨z₀, hz₀x, hz₀y⟩ := exists_ne_pair_of_three_le_card hm x y
    have hz₀ : z₀ ∉ ({x, y} : Set A) := by simp [hz₀x, hz₀y]
    obtain ⟨t, htmem, hta⟩ : ∃ t ∈ ({x, y} : Set A), t ≠ a := by
      by_cases hxa : x = a
      · exact ⟨y, by simp, fun hya ↦ hxy (hxa.trans hya.symm)⟩
      · exact ⟨x, by simp, hxa⟩
    have htStrict : ∀ i : N, (R i).Strict t z₀ := fun i ↦ by
      rcases Set.mem_insert_iff.mp htmem with rfl | hty
      · exact (htop z₀ hz₀ i).1
      · rw [Set.mem_singleton_iff.mp hty]
        exact (htop z₀ hz₀ i).2
    have htb : t = b := by
      by_contra htb
      have h0 := htStrict i₀
      dsimp [R] at h0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
      exact not_strict_twoTopChainPref_of_ne hta htb z₀ h0
    have htc : t = c := by
      by_contra htc
      have h1 := htStrict i₁
      dsimp [R] at h1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi₀₁] at h1
      exact not_strict_twoTopChainPref_of_ne hta htc z₀ h1
    exact hbc (htb.symm.trans htc)
  · dsimp [R]
    split_ifs
    · exact strict_twoTopChainPref_first a b hz
    · exact strict_twoTopChainPref_first a c hz

theorem not_isCondorcetConsistent_twoProfileCondorcetSDR {N A : Type*}
    [Fintype N] [Nonempty N] [Fintype A] [Nonempty A]
    (hn : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ¬ IsCondorcetConsistent (twoProfileCondorcetSDR N A) := by
  intro hCC
  obtain ⟨R, a, b, hab, hnotTwo, hCW⟩ := exists_nonTwoProfile_unique_condorcetWinner hn hm
  have hEq := isCondorcetConsistent_iff.mp hCC R (hCW ▸ Set.singleton_nonempty a)
  rw [twoProfileCondorcetSDR_apply, twoProfileCondorcetSet_of_not_isTwoProfile hnotTwo, hCW] at hEq
  exact hab (Set.mem_singleton_iff.mp (hEq ▸ Set.mem_univ b)).symm

theorem not_isTopConsistent_twoProfileCondorcetSDR {N A : Type*}
    [Fintype N] [Nonempty N] [Fintype A] [Nonempty A]
    (hn : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ¬ IsTopConsistent (twoProfileCondorcetSDR N A) := by
  intro hTC
  obtain ⟨R, a, b, hab, hnotTwo, hCW⟩ := exists_nonTwoProfile_unique_condorcetWinner hn hm
  have hnice : niceSet (twoProfileCondorcetSDR N A) R = {a} := by
    rw [niceSet_twoProfileCondorcetSDR_eq, hCW]
  have hEq := isTopConsistent_iff.mp hTC R (hnice ▸ Set.singleton_nonempty a)
  rw [twoProfileCondorcetSDR_apply, twoProfileCondorcetSet_of_not_isTwoProfile hnotTwo,
    hnice] at hEq
  exact hab (Set.mem_singleton_iff.mp (hEq ▸ Set.mem_univ b)).symm

/-- Existence of an SDR satisfying `WTC`, `TA`, `TN`, `TS`, `TM`, and `TR` while failing both
`IsCondorcetConsistent` and `TC`. -/
theorem exists_sdr_drop_topConsistent {N A : Type*} [Fintype N] [Fintype A]
    (hn : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ∃ C : SocialDecisionRule N A,
      IsWeakTopConsistent C ∧ IsTopAnonymous C ∧ IsTopNeutral C ∧ IsTopSymmetric C ∧
        IsTopMonotone C ∧ IsTopRational C ∧ ¬ IsCondorcetConsistent C ∧ ¬ IsTopConsistent C := by
  have hN : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  have hA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  exact ⟨twoProfileCondorcetSDR N A,
    isWeakTopConsistent_twoProfileCondorcetSDR, isTopAnonymous_twoProfileCondorcetSDR,
    isTopNeutral_twoProfileCondorcetSDR, isTopSymmetric_twoProfileCondorcetSDR,
    isTopMonotone_twoProfileCondorcetSDR, isTopRational_twoProfileCondorcetSDR,
    not_isCondorcetConsistent_twoProfileCondorcetSDR hn hm,
    not_isTopConsistent_twoProfileCondorcetSDR hn hm⟩

end RuleC1

/-! ### Rule `C₂`: Top Anonymity Cannot Be Dropped (Serial Dictatorship) -/

section RuleC2

/-- Auxiliary recursion defining the iterative top-refinement sets along an electorate enumeration
`e : Fin n ≃ N` (`1 ≤ n`). -/
def serialDictAux {N A : Type*} {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ N)
    (R : N → WeakOrderPref A) : ℕ → Set A
  | 0 => (R (e ⟨0, by omega⟩)).topSet Set.univ
  | k + 1 =>
    if hk : k + 1 < n then
      (R (e ⟨k + 1, hk⟩)).topSet (serialDictAux hn e R k)
    else
      serialDictAux hn e R k

/-- Stage-`k` survivor set `B_{k+1}(R)` of serial dictatorship along `e : Fin n ≃ N`. -/
def serialDictStep {N A : Type*} {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ N)
    (R : N → WeakOrderPref A) (k : Fin n) : Set A :=
  serialDictAux hn e R k.1

@[simp]
theorem serialDictStep_zero {N A : Type*} {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ N)
    (R : N → WeakOrderPref A) :
    serialDictStep hn e R ⟨0, by omega⟩ = (R (e ⟨0, by omega⟩)).topSet Set.univ := by rfl

theorem serialDictStep_succ {N A : Type*} {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ N)
    (R : N → WeakOrderPref A) {k : ℕ} (hk : k + 1 < n) :
    serialDictStep hn e R ⟨k + 1, hk⟩ =
      (R (e ⟨k + 1, hk⟩)).topSet (serialDictStep hn e R ⟨k, by omega⟩) := by
  simp [serialDictStep, serialDictAux, hk]

theorem serialDictStep_nonempty {N A : Type*} [Finite A] [Nonempty A] {n : ℕ}
    (hn : 1 ≤ n) (e : Fin n ≃ N) (R : N → WeakOrderPref A) (k : Fin n) :
    (serialDictStep hn e R k).Nonempty := by
  have haux : ∀ m : ℕ, (serialDictAux hn e R m).Nonempty := fun m ↦ by
    induction m with
    | zero => exact (R (e ⟨0, by omega⟩)).topSet_nonempty Set.finite_univ Set.univ_nonempty
    | succ m ih =>
      dsimp [serialDictAux]
      split_ifs with hm1
      · exact (R (e ⟨m + 1, hm1⟩)).topSet_nonempty (Set.toFinite _) ih
      · exact ih
  exact haux k.1

/-- Lexicographic characterization of the `m`-th iterative top-refinement set `serialDictStep`. -/
theorem mem_serialDictStep_iff {N A : Type*} {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ N)
    (R : N → WeakOrderPref A) (m : Fin n) (x : A) :
    x ∈ serialDictStep hn e R m ↔
      ∀ (y : A) (k : Fin n), k ≤ m →
        (∀ j : Fin n, j < k → (R (e j)).Indiff x y) → R (e k) x y := by
  rcases m with ⟨m, hm⟩
  induction m generalizing x with
  | zero =>
    rw [serialDictStep_zero, WeakOrderPref.mem_topSet_iff]
    refine ⟨fun hx y k hk _ ↦ ?_, fun hx ↦ ⟨Set.mem_univ x, fun y _ ↦
      hx y ⟨0, by omega⟩ le_rfl (fun j hj ↦ absurd hj (not_lt.mpr (Nat.zero_le j.1)))⟩⟩
    have hk0 : k = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_le_zero hk)
    subst hk0
    exact hx.2 y (Set.mem_univ y)
  | succ m ih =>
    have hm' : m < n := by omega
    rw [serialDictStep_succ hn e R hm, WeakOrderPref.mem_topSet_iff, ih x hm']
    constructor
    · rintro ⟨hxPrev, hxTop⟩ y k hk hind
      rcases Nat.of_le_succ hk with hle | heq
      · exact hxPrev y k hle hind
      · have hkEq : k = ⟨m + 1, hm⟩ := Fin.ext heq
        subst hkEq
        refine hxTop y ((ih y hm').mpr fun z k' hk' hindyz ↦ ?_)
        have hindxz : ∀ j : Fin n, j < k' → (R (e j)).Indiff x z := fun j hj ↦
          WeakOrderPref.indiff_trans (hind j (Nat.lt_of_lt_of_le hj (Nat.le_succ_of_le hk')))
            (hindyz j hj)
        exact (R (e k')).trans
          (WeakOrderPref.indiff_iff.mp (hind k' (Nat.lt_succ_of_le hk'))).2
          (hxPrev z k' hk' hindxz)
    · intro hx
      refine ⟨fun y k hk hind ↦ hx y k (Nat.le_succ_of_le hk) hind, fun y hyPrev ↦ ?_⟩
      rw [ih y hm'] at hyPrev
      refine hx y ⟨m + 1, hm⟩ le_rfl ?_
      suffices hall : ∀ t : ℕ, (ht : t ≤ m) → (R (e ⟨t, by omega⟩)).Indiff x y by
        exact fun j hj ↦ hall j.1 (Nat.lt_succ_iff.mp hj)
      intro t
      induction t using Nat.strong_induction_on with
      | ind t iht =>
        intro ht
        have hindt : ∀ j : Fin n, j < ⟨t, by omega⟩ → (R (e j)).Indiff x y :=
          fun j hj ↦ iht j.1 hj (Nat.le_of_lt (Nat.lt_of_lt_of_le hj ht))
        exact WeakOrderPref.indiff_iff.mpr
          ⟨hx y ⟨t, by omega⟩ (Nat.le_succ_of_le ht) hindt,
            hyPrev x ⟨t, by omega⟩ ht fun j hj ↦ WeakOrderPref.indiff_symm (hindt j hj)⟩

/-- Serial dictatorship SDR `C₂` selecting the final survivor set `B_n(R)` along `e : Fin n ≃ N`. -/
def serialDictatorshipSDR {N A : Type*} [Finite A] [Nonempty A] {n : ℕ}
    (hn : 1 ≤ n) (e : Fin n ≃ N) : SocialDecisionRule N A where
  toFun R := serialDictStep hn e R ⟨n - 1, by omega⟩
  nonempty' R := serialDictStep_nonempty hn e R ⟨n - 1, by omega⟩

@[simp]
theorem serialDictatorshipSDR_apply {N A : Type*} [Finite A] [Nonempty A] {n : ℕ}
    (hn : 1 ≤ n) (e : Fin n ≃ N) (R : N → WeakOrderPref A) :
    serialDictatorshipSDR hn e R = serialDictStep hn e R ⟨n - 1, by omega⟩ := by rfl

/-- Lexicographic characterization of `serialDictatorshipSDR`: `x` wins iff at every stage `k`,
indifference with `y` at all earlier voters `j < k` implies weak preference for `x` over `y` at
voter `e k`. -/
theorem mem_serialDictatorshipSDR_iff {N A : Type*} [Finite A] [Nonempty A] {n : ℕ}
    (hn : 1 ≤ n) (e : Fin n ≃ N) (R : N → WeakOrderPref A) (x : A) :
    x ∈ serialDictatorshipSDR hn e R ↔
      ∀ (y : A) (k : Fin n),
        (∀ j : Fin n, j < k → (R (e j)).Indiff x y) → R (e k) x y := by
  rw [serialDictatorshipSDR_apply, mem_serialDictStep_iff]
  exact ⟨fun hx y k hind ↦ hx y k (Nat.le_sub_one_of_lt k.2) hind, fun hx y k _ hind ↦ hx y k hind⟩

private theorem indiff_forall_of_mem_serialDictatorshipSDR {N A : Type*} [Finite A] [Nonempty A]
    {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ N) {R : N → WeakOrderPref A} {x y : A}
    (hx : x ∈ serialDictatorshipSDR hn e R) (hy : y ∈ serialDictatorshipSDR hn e R)
    (k : Fin n) : (R (e k)).Indiff x y := by
  rcases k with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    have hind : ∀ j : Fin n, j < ⟨k, hk⟩ → (R (e j)).Indiff x y :=
      fun j hj ↦ ihk j.1 hj j.2
    exact WeakOrderPref.indiff_iff.mpr
      ⟨(mem_serialDictatorshipSDR_iff hn e R x).mp hx y ⟨k, hk⟩ hind,
        (mem_serialDictatorshipSDR_iff hn e R y).mp hy x ⟨k, hk⟩
          fun j hj ↦ WeakOrderPref.indiff_symm (hind j hj)⟩

theorem serialDictatorshipSDR_topShiftProfile_subset_pair {N A : Type*} [Finite A] [Nonempty A]
    {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ N) (R : N → WeakOrderPref A) (x y : A) :
    serialDictatorshipSDR hn e (topShiftProfile R x y) ⊆ {x, y} := by
  intro z hz
  by_contra hznot
  have hzx := (mem_serialDictatorshipSDR_iff hn e (topShiftProfile R x y) z).mp hz x
    ⟨0, by omega⟩ (fun j hj ↦ absurd hj (not_lt.mpr (Nat.zero_le j.1)))
  have hxz := topShiftProfile_strict_of_mem_of_notMem R x y (e ⟨0, by omega⟩)
    (Set.mem_insert x {y}) hznot
  exact (WeakOrderPref.strict_iff.mp hxz).2 hzx

theorem mem_serialDictatorshipSDR_topShiftProfile_left_iff {N A : Type*} [Finite A] [Nonempty A]
    {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ N) (R : N → WeakOrderPref A) {x y : A} :
    x ∈ serialDictatorshipSDR hn e (topShiftProfile R x y) ↔
      ∀ k : Fin n, (∀ j : Fin n, j < k → (R (e j)).Indiff x y) → R (e k) x y := by
  rw [mem_serialDictatorshipSDR_iff]
  have hx : x ∈ ({x, y} : Set A) := Set.mem_insert x {y}
  have hy : y ∈ ({x, y} : Set A) := Set.mem_insert_of_mem x (Set.mem_singleton y)
  constructor
  · intro h k hind
    refine (topShiftProfile_rel_pair R x y (e k) hx hy).mp (h y k fun j hj ↦ ?_)
    rw [topShiftProfile_apply, topShiftPref_def, indiff_lexSplitPref_of_mem hx hy]
    exact hind j hj
  · intro h z k hind
    by_cases hzx : z = x
    · rw [hzx]
      exact (topShiftProfile R x y (e k)).refl x
    · by_cases hzy : z = y
      · rw [hzy]
        refine (topShiftProfile_rel_pair R x y (e k) hx hy).mpr (h k fun j hj ↦ ?_)
        have hj' := hind j hj
        rwa [hzy, topShiftProfile_apply, topShiftPref_def,
          indiff_lexSplitPref_of_mem hx hy] at hj'
      · have hznot : z ∉ ({x, y} : Set A) := by simp [hzx, hzy]
        exact (WeakOrderPref.strict_iff.mp
          (topShiftProfile_strict_of_mem_of_notMem R x y (e k) hx hznot)).1

/-- The nice set of `serialDictatorshipSDR` equals `serialDictatorshipSDR` on every profile. -/
theorem niceSet_serialDictatorshipSDR_eq {N A : Type*} [Finite A] [Nonempty A] {n : ℕ}
    (hn : 1 ≤ n) (e : Fin n ≃ N) (R : N → WeakOrderPref A) :
    niceSet (serialDictatorshipSDR hn e) R = serialDictatorshipSDR hn e R := by
  ext x
  rw [mem_niceSet_iff, mem_serialDictatorshipSDR_iff]
  refine ⟨fun hx y k hind ↦ ?_, fun hx y _ ↦
    (mem_serialDictatorshipSDR_topShiftProfile_left_iff hn e R).mpr (hx y)⟩
  by_cases hyx : y = x
  · rw [hyx]
    exact (R (e k)).refl x
  · exact (mem_serialDictatorshipSDR_topShiftProfile_left_iff hn e R).mp (hx y hyx) k hind

theorem isTopConsistent_serialDictatorshipSDR {N A : Type*} [Finite A] [Nonempty A] {n : ℕ}
    (hn : 1 ≤ n) (e : Fin n ≃ N) :
    IsTopConsistent (serialDictatorshipSDR (A := A) hn e) :=
  isTopConsistent_iff.mpr fun R _ ↦ (niceSet_serialDictatorshipSDR_eq hn e R).symm

theorem isNeutral_serialDictatorshipSDR {N A : Type*} [Finite A] [Nonempty A] {n : ℕ}
    (hn : 1 ≤ n) (e : Fin n ≃ N) :
    IsNeutral (serialDictatorshipSDR (A := A) hn e) := by
  rw [isNeutral_iff]
  intro R σ
  ext a
  rw [mem_serialDictatorshipSDR_iff]
  constructor
  · intro ha
    refine ⟨σ.symm a, (mem_serialDictatorshipSDR_iff hn e R (σ.symm a)).mpr fun y k hind ↦ ?_,
      σ.apply_symm_apply a⟩
    have h := ha (σ y) k fun j hj ↦ by
      rw [relabelProfile_apply, WeakOrderPref.indiff_relabel_iff, σ.symm_apply_apply]
      exact hind j hj
    rwa [relabelProfile_apply, WeakOrderPref.relabel_apply, σ.symm_apply_apply] at h
  · rintro ⟨x, hx, rfl⟩ y k hind
    rw [relabelProfile_apply, WeakOrderPref.relabel_apply, σ.symm_apply_apply]
    refine (mem_serialDictatorshipSDR_iff hn e R x).mp hx (σ.symm y) k fun j hj ↦ ?_
    have h := hind j hj
    rwa [relabelProfile_apply, WeakOrderPref.indiff_relabel_iff, σ.symm_apply_apply] at h

theorem isTopNeutral_serialDictatorshipSDR {N A : Type*} [Finite A] [Nonempty A] {n : ℕ}
    (hn : 1 ≤ n) (e : Fin n ≃ N) :
    IsTopNeutral (serialDictatorshipSDR (A := A) hn e) :=
  isTopNeutral_iff.mpr fun R _ σ ↦ isNeutral_iff.mp (isNeutral_serialDictatorshipSDR hn e) R σ

theorem isTopMonotone_serialDictatorshipSDR {N A : Type*} [Finite A] [Nonempty A] {n : ℕ}
    (hn : 1 ≤ n) (e : Fin n ≃ N) :
    IsTopMonotone (serialDictatorshipSDR (A := A) hn e) := by
  rw [isTopMonotone_iff]
  intro R Q x y hxy z hzx hx hadd
  have hM : IsMaskinShift R Q x := (isAdditionalSupport_iff.mp hadd).1
  have hxQ : x ∈ serialDictatorshipSDR hn e (topShiftProfile Q x y) := by
    rw [mem_serialDictatorshipSDR_topShiftProfile_left_iff] at hx ⊢
    intro k hindQ
    have hindR : ∀ j : Fin n, j < k → (R (e j)).Indiff x y := by
      intro ⟨j, hjlt⟩ hj
      induction j using Nat.strong_induction_on with
      | ind j ihj =>
        have hprev : ∀ t : Fin n, t < ⟨j, hjlt⟩ → (R (e t)).Indiff x y :=
          fun t ht ↦ ihj t.1 ht t.2 (Nat.lt_trans ht hj)
        rcases WeakOrderPref.rel_iff_strict_or_indiff.mp (hx ⟨j, hjlt⟩ hprev) with hs | hi
        · have hQs := (isMaskinShift_iff.mp hM (e ⟨j, hjlt⟩) y).1 hs
          exact absurd (WeakOrderPref.indiff_iff.mp (hindQ ⟨j, hjlt⟩ hj)).2
            (WeakOrderPref.strict_iff.mp hQs).2
        · exact hi
    rcases WeakOrderPref.rel_iff_strict_or_indiff.mp (hx k hindR) with hs | hi
    · exact (WeakOrderPref.strict_iff.mp ((isMaskinShift_iff.mp hM (e k) y).1 hs)).1
    · exact (isMaskinShift_iff.mp hM (e k) y).2 hi
  refine ⟨hxQ, fun hzQ ↦ ?_⟩
  by_cases hzy : z = y
  · subst hzy
    rcases (isAdditionalSupport_iff.mp hadd).2 with ⟨i, -, hQstrict⟩
    have hind := indiff_forall_of_mem_serialDictatorshipSDR hn e hxQ hzQ (e.symm i)
    rw [e.apply_symm_apply, topShiftProfile_apply, topShiftPref_def,
      indiff_lexSplitPref_of_mem (Set.mem_insert x {z})
        (Set.mem_insert_of_mem x (Set.mem_singleton z))] at hind
    exact (WeakOrderPref.strict_iff.mp hQstrict).2 (WeakOrderPref.indiff_iff.mp hind).2
  · rcases Set.mem_insert_iff.mp
      (serialDictatorshipSDR_topShiftProfile_subset_pair hn e Q x y hzQ) with rfl | hzy'
    · exact hzx rfl
    · exact hzy (Set.mem_singleton_iff.mp hzy')

theorem isTopRational_serialDictatorshipSDR {N A : Type*} [Finite A] [Nonempty A] {n : ℕ}
    (hn : 1 ≤ n) (e : Fin n ≃ N) :
    IsTopRational (serialDictatorshipSDR (A := A) hn e) := by
  rw [isTopRational_iff]
  intro R x y _
  obtain ⟨w, hw⟩ := (serialDictatorshipSDR hn e).apply_nonempty (topShiftProfile R x y)
  exact ⟨w, hw, serialDictatorshipSDR_topShiftProfile_subset_pair hn e R x y hw⟩

private theorem serialDictatorshipSDR_eq_singleton_of_first_strict {N A : Type*}
    [Finite A] [Nonempty A] {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ N)
    {R : N → WeakOrderPref A} {a : A}
    (hfirst : ∀ y : A, y ≠ a → (R (e ⟨0, by omega⟩)).Strict a y) :
    serialDictatorshipSDR hn e R = {a} := by
  ext z
  rw [mem_serialDictatorshipSDR_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_contra hza
    have h0 := hz a ⟨0, by omega⟩ (fun j hj ↦ absurd hj (not_lt.mpr (Nat.zero_le j.1)))
    exact (WeakOrderPref.strict_iff.mp (hfirst z hza)).2 h0
  · rintro rfl y k hind
    by_cases hyz : y = z
    · rw [hyz]
      exact (R (e k)).refl z
    · by_cases hk0 : k = ⟨0, by omega⟩
      · subst hk0
        exact (WeakOrderPref.strict_iff.mp (hfirst y hyz)).1
      · have h0lt : (⟨0, by omega⟩ : Fin n) < k :=
          Nat.pos_of_ne_zero fun h0 ↦ hk0 (Fin.ext h0)
        exact absurd (WeakOrderPref.indiff_iff.mp (hind ⟨0, by omega⟩ h0lt)).2
          (WeakOrderPref.strict_iff.mp (hfirst y hyz)).2

private theorem exists_serialDict_counterexample_profile {N A : Type*} [Fintype N] [Fintype A]
    [Nonempty A] {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ N)
    (hn2 : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ∃ (R : N → WeakOrderPref A) (π : Equiv.Perm N) (a b : A),
      a ≠ b ∧ IsTwoProfile R ∧ serialDictatorshipSDR hn e R = {a} ∧
        serialDictatorshipSDR hn e (permuteProfile π R) = {b} ∧ b ∈ condorcetWinners R := by
  classical
  have hn2' : 2 ≤ n := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨a, b, -, hab, -, -⟩ := exists_three_distinct hm
  let i₀ : N := e ⟨0, by omega⟩
  let i₁ : N := e ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := e.injective.ne (by simp)
  let R : N → WeakOrderPref A := fun i ↦
    if i = i₀ then twoTopChainPref a b else twoTopChainPref b a
  have hTwo : IsTwoProfile R := by
    refine isTwoProfile_iff.mpr ⟨a, b, hab, fun z hz i ↦ ?_⟩
    have hza : z ≠ a := fun h ↦ hz (by simp [h])
    have hzb : z ≠ b := fun h ↦ hz (by simp [h])
    dsimp [R]
    split_ifs
    · exact ⟨strict_twoTopChainPref_first a b hza,
        strict_twoTopChainPref_second hab.symm hza hzb⟩
    · exact ⟨strict_twoTopChainPref_second hab hzb hza,
        strict_twoTopChainPref_first b a hzb⟩
  have hCR : serialDictatorshipSDR hn e R = {a} := by
    refine serialDictatorshipSDR_eq_singleton_of_first_strict hn e fun y hya ↦ ?_
    change (if i₀ = i₀ then twoTopChainPref a b else twoTopChainPref b a).Strict a y
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact strict_twoTopChainPref_first a b hya
  let π : Equiv.Perm N := Equiv.swap i₀ i₁
  have hCπR : serialDictatorshipSDR hn e (permuteProfile π R) = {b} := by
    refine serialDictatorshipSDR_eq_singleton_of_first_strict hn e fun y hyb ↦ ?_
    rw [permuteProfile_apply]
    change (if Equiv.swap i₀ i₁ i₀ = i₀ then twoTopChainPref a b
      else twoTopChainPref b a).Strict b y
    rw [Equiv.swap_apply_left, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi₀₁]
    exact strict_twoTopChainPref_first b a hyb
  have hcab : strictPrefCount R a b = 1 := by
    rw [strictPrefCount_eq_card_filter]
    have hset : (Finset.univ.filter fun i : N ↦ (R i).Strict a b) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, R]
      split_ifs with hi
      · exact iff_of_true (strict_twoTopChainPref_first a b hab.symm) hi
      · exact iff_of_false (WeakOrderPref.strict_asymm (strict_twoTopChainPref_first b a hab)) hi
    rw [hset, Finset.card_singleton]
  have hcba : strictPrefCount R b a = Fintype.card N - 1 := by
    rw [strictPrefCount_eq_card_filter]
    have hset : (Finset.univ.filter fun i : N ↦ (R i).Strict b a) = Finset.univ.erase i₀ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true,
        R]
      split_ifs with hi
      · exact iff_of_false
          (WeakOrderPref.strict_asymm (strict_twoTopChainPref_first a b hab.symm)) (not_not.mpr hi)
      · exact iff_of_true (strict_twoTopChainPref_first b a hab) hi
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
  have hbCW : b ∈ condorcetWinners R := by
    rw [mem_condorcetWinners_iff, isCondorcetWinner_iff]
    intro y hyb
    by_cases hya : y = a
    · subst hya; rw [hcab, hcba]; omega
    · rw [strictPrefCount_eq_zero_of_forall_not fun i hyb' ↦ ?_]
      · exact Nat.zero_le _
      · dsimp [R] at hyb'; split_ifs at hyb'
        · exact WeakOrderPref.strict_asymm (strict_twoTopChainPref_second hab.symm hya hyb) hyb'
        · exact WeakOrderPref.strict_asymm (strict_twoTopChainPref_first b a hyb) hyb'
  exact ⟨R, π, a, b, hab, hTwo, hCR, hCπR, hbCW⟩

theorem not_isTopAnonymous_serialDictatorshipSDR {N A : Type*} [Fintype N] [Fintype A]
    [Nonempty A] {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ N)
    (hn2 : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ¬ IsTopAnonymous (serialDictatorshipSDR (A := A) hn e) := by
  intro hTA
  obtain ⟨R, π, a, b, hab, hTwo, hCR, hCπR, -⟩ :=
    exists_serialDict_counterexample_profile hn e hn2 hm
  have hEq := isTopAnonymous_iff.mp hTA R hTwo π
  rw [hCπR, hCR] at hEq
  exact hab (Set.mem_singleton_iff.mp (hEq ▸ Set.mem_singleton b)).symm

theorem not_isCondorcetConsistent_serialDictatorshipSDR {N A : Type*} [Fintype N] [Fintype A]
    [Nonempty A] {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ N)
    (hn2 : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ¬ IsCondorcetConsistent (serialDictatorshipSDR (A := A) hn e) := by
  intro hCC
  obtain ⟨R, -, a, b, hab, -, hCR, -, hbCW⟩ :=
    exists_serialDict_counterexample_profile hn e hn2 hm
  have hEq := isCondorcetConsistent_iff.mp hCC R ⟨b, hbCW⟩
  rw [hCR] at hEq
  exact hab (Set.mem_singleton_iff.mp (hEq.symm ▸ hbCW)).symm

/-- Existence of an SDR satisfying `TC`, `TN`, `TM`, and `TR` while failing both
`IsCondorcetConsistent` and `TA`. -/
theorem exists_sdr_drop_topAnonymous {N A : Type*} [Fintype N] [Fintype A]
    (hn : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ∃ C : SocialDecisionRule N A,
      IsTopConsistent C ∧ IsTopNeutral C ∧ IsTopMonotone C ∧ IsTopRational C ∧
        ¬ IsCondorcetConsistent C ∧ ¬ IsTopAnonymous C := by
  have hA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hn1 : 1 ≤ Fintype.card N := by omega
  let e : Fin (Fintype.card N) ≃ N := (Fintype.equivFin N).symm
  exact ⟨serialDictatorshipSDR hn1 e,
    isTopConsistent_serialDictatorshipSDR hn1 e, isTopNeutral_serialDictatorshipSDR hn1 e,
    isTopMonotone_serialDictatorshipSDR hn1 e, isTopRational_serialDictatorshipSDR hn1 e,
    not_isCondorcetConsistent_serialDictatorshipSDR hn1 e hn hm,
    not_isTopAnonymous_serialDictatorshipSDR hn1 e hn hm⟩

end RuleC2

/-! ### Rule `C₃`: Top Neutrality Cannot Be Dropped -/

section RuleC3

/-- Restriction `w|_{A \ {a}}` of a weak order `w : WeakOrderPref A` to `{x : A // x ≠ a}`. -/
def restrictComplPref {A : Type*} (a : A) (w : WeakOrderPref A) :
    WeakOrderPref {x : A // x ≠ a} where
  rel u v := w u.1 v.1
  isPreferenceRel :=
    Order.isPreferenceRel_iff.mpr ⟨fun u v ↦ w.complete u.1 v.1, fun _ _ _ ↦ w.trans⟩

@[simp]
theorem restrictComplPref_apply {A : Type*} (a : A) (w : WeakOrderPref A)
    (u v : {x : A // x ≠ a}) : restrictComplPref a w u v ↔ w u.1 v.1 := by rfl

@[simp]
theorem strict_restrictComplPref_iff {A : Type*} (a : A) (w : WeakOrderPref A)
    (u v : {x : A // x ≠ a}) : (restrictComplPref a w).Strict u v ↔ w.Strict u.1 v.1 := by
  simp [WeakOrderPref.strict_iff]

@[simp]
theorem strictPrefCount_restrictComplPref {N A : Type*} (a : A) (R : N → WeakOrderPref A)
    (u v : {x : A // x ≠ a}) :
    strictPrefCount (fun i ↦ restrictComplPref a (R i)) u v = strictPrefCount R u.1 v.1 := by
  rw [strictPrefCount_def, strictPrefCount_def]
  exact Nat.card_congr
    { toFun := fun i ↦ ⟨i.1, (strict_restrictComplPref_iff a (R i.1) u v).mp i.2⟩
      invFun := fun i ↦ ⟨i.1, (strict_restrictComplPref_iff a (R i.1) u v).mpr i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Embedded Condorcet winner set `CW(R|_{A \ {a}}) ⊆ A`. -/
def condorcetWinnersCompl {N A : Type*} (a : A) (R : N → WeakOrderPref A) : Set A :=
  Subtype.val '' condorcetWinners (fun i ↦ restrictComplPref a (R i))

theorem mem_condorcetWinnersCompl_iff {N A : Type*} {a : A} {R : N → WeakOrderPref A} {x : A} :
    x ∈ condorcetWinnersCompl a R ↔
      x ≠ a ∧ ∀ y : A, y ≠ a → y ≠ x → strictPrefCount R y x ≤ strictPrefCount R x y := by
  dsimp [condorcetWinnersCompl]
  constructor
  · rintro ⟨⟨x, hxa⟩, hx, rfl⟩
    refine ⟨hxa, fun y hya hyx ↦ ?_⟩
    have hne : (⟨y, hya⟩ : {z : A // z ≠ a}) ≠ ⟨x, hxa⟩ := fun h ↦ hyx (congrArg Subtype.val h)
    have h := isCondorcetWinner_iff.mp (mem_condorcetWinners_iff.mp hx) ⟨y, hya⟩ hne
    simpa using h
  · rintro ⟨hxa, hx⟩
    refine ⟨⟨x, hxa⟩, mem_condorcetWinners_iff.mpr (isCondorcetWinner_iff.mpr fun v hv ↦ ?_), rfl⟩
    have hvx : v.1 ≠ x := fun h ↦ hv (Subtype.ext h)
    simpa using hx v.1 v.2 hvx

private theorem notMem_condorcetWinnersCompl_topShiftProfile {N A : Type*} [Finite N] [Nonempty N]
    {a x y z : A} (R : N → WeakOrderPref A) (hxa : x ≠ a) (hznot : z ∉ ({x, y} : Set A)) :
    z ∉ condorcetWinnersCompl a (topShiftProfile R x y) := by
  cases nonempty_fintype N
  rw [mem_condorcetWinnersCompl_iff]
  rintro ⟨-, hz⟩
  have hzx : x ≠ z := fun h ↦ hznot (h ▸ Set.mem_insert x {y})
  have h1 : strictPrefCount (topShiftProfile R x y) x z = Fintype.card N :=
    strictPrefCount_eq_card_of_forall fun i ↦
      topShiftProfile_strict_of_mem_of_notMem R x y i (Set.mem_insert x {y}) hznot
  have h2 : strictPrefCount (topShiftProfile R x y) z x = 0 :=
    strictPrefCount_eq_zero_of_forall_not fun i hzx' ↦
      WeakOrderPref.strict_asymm
        (topShiftProfile_strict_of_mem_of_notMem R x y i (Set.mem_insert x {y}) hznot) hzx'
  have hle := hz x hxa hzx
  rw [h1, h2] at hle
  exact absurd hle (Nat.not_le.mpr Fintype.card_pos)

/-- Choice set of `C₃`: selects `CW(R|_{A \ {a}})` when nonempty and `{a}ᶜ` otherwise. -/
noncomputable def excludeAltCondorcetSet {N A : Type*} (a : A)
    (R : N → WeakOrderPref A) : Set A :=
  by classical exact
    if (condorcetWinnersCompl a R).Nonempty then condorcetWinnersCompl a R else {a}ᶜ

theorem excludeAltCondorcetSet_of_nonempty {N A : Type*} {a : A} {R : N → WeakOrderPref A}
    (h : (condorcetWinnersCompl a R).Nonempty) :
    excludeAltCondorcetSet a R = condorcetWinnersCompl a R := by
  dsimp [excludeAltCondorcetSet]
  split_ifs; rfl

theorem excludeAltCondorcetSet_of_not_nonempty {N A : Type*} {a : A} {R : N → WeakOrderPref A}
    (h : ¬ (condorcetWinnersCompl a R).Nonempty) :
    excludeAltCondorcetSet a R = {a}ᶜ := by
  dsimp [excludeAltCondorcetSet]
  split_ifs; rfl

theorem excludeAltCondorcetSet_nonempty {N A : Type*} [Fintype A] (hm : 3 ≤ Fintype.card A)
    (a : A) (R : N → WeakOrderPref A) : (excludeAltCondorcetSet a R).Nonempty := by
  by_cases h : (condorcetWinnersCompl a R).Nonempty
  · rwa [excludeAltCondorcetSet_of_nonempty h]
  · rw [excludeAltCondorcetSet_of_not_nonempty h]
    obtain ⟨b, hba, -⟩ := exists_ne_pair_of_three_le_card hm a a
    exact ⟨b, hba⟩

/-- Social decision rule `C₃` parametrized by an excluded alternative `a : A`. -/
noncomputable def excludeAltCondorcetSDR (N : Type*) {A : Type*} [Fintype A]
    (hm : 3 ≤ Fintype.card A) (a : A) : SocialDecisionRule N A where
  toFun := excludeAltCondorcetSet a
  nonempty' := excludeAltCondorcetSet_nonempty hm a

@[simp]
theorem excludeAltCondorcetSDR_apply {N A : Type*} [Fintype A] (hm : 3 ≤ Fintype.card A)
    (a : A) (R : N → WeakOrderPref A) :
    excludeAltCondorcetSDR N hm a R = excludeAltCondorcetSet a R := by rfl

theorem excludeAltCondorcetSDR_topShiftProfile_of_ne {N A : Type*} [Finite N] [Nonempty N]
    [Fintype A] (hm : 3 ≤ Fintype.card A) {a x y : A} (R : N → WeakOrderPref A)
    (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a) :
    excludeAltCondorcetSDR N hm a (topShiftProfile R x y) =
      condorcetWinners (topShiftProfile R x y) := by
  have heqSet : condorcetWinnersCompl a (topShiftProfile R x y) =
      condorcetWinners (topShiftProfile R x y) := by
    ext z
    constructor
    · intro hz
      by_cases hzx : z = x
      · subst hzx
        have h := (mem_condorcetWinnersCompl_iff.mp hz).2 y hya hxy.symm
        exact (mem_condorcetWinners_topShiftProfile_left_iff R hxy).mpr (by simpa using h)
      · by_cases hzy : z = y
        · subst hzy
          have h := (mem_condorcetWinnersCompl_iff.mp hz).2 x hxa hxy
          exact (mem_condorcetWinners_topShiftProfile_right_iff R hxy).mpr (by simpa using h)
        · exact absurd hz
            (notMem_condorcetWinnersCompl_topShiftProfile R hxa (by simp [hzx, hzy]))
    · intro hz
      have hza : z ≠ a := by
        rcases Set.mem_insert_iff.mp (condorcetWinners_topShiftProfile_subset_pair R hz) with
          rfl | hzy
        · exact hxa
        · rw [Set.mem_singleton_iff.mp hzy]
          exact hya
      exact mem_condorcetWinnersCompl_iff.mpr
        ⟨hza, fun w _ hwz ↦ isCondorcetWinner_iff.mp (mem_condorcetWinners_iff.mp hz) w hwz⟩
  rw [excludeAltCondorcetSDR_apply, excludeAltCondorcetSet_of_nonempty
    (heqSet ▸ condorcetWinners_topShiftProfile_nonempty R hxy), heqSet]

theorem excludeAltCondorcetSDR_topShiftProfile_right_self {N A : Type*} [Finite N] [Nonempty N]
    [Fintype A] (hm : 3 ≤ Fintype.card A) {a x : A} (R : N → WeakOrderPref A) (hxa : x ≠ a) :
    excludeAltCondorcetSDR N hm a (topShiftProfile R x a) = {x} := by
  have heqSet : condorcetWinnersCompl a (topShiftProfile R x a) = {x} := by
    ext z
    rw [Set.mem_singleton_iff]
    constructor
    · intro hz
      by_contra hzx
      have hza := (mem_condorcetWinnersCompl_iff.mp hz).1
      exact notMem_condorcetWinnersCompl_topShiftProfile R hxa (by simp [hzx, hza]) hz
    · rintro rfl
      refine mem_condorcetWinnersCompl_iff.mpr ⟨hxa, fun y hya hyx ↦ ?_⟩
      have hynot : y ∉ ({z, a} : Set A) := by simp [hyx, hya]
      rw [strictPrefCount_eq_zero_of_forall_not fun i hyz ↦
        WeakOrderPref.strict_asymm
          (topShiftProfile_strict_of_mem_of_notMem R z a i (Set.mem_insert z {a}) hynot) hyz]
      exact Nat.zero_le _
  rw [excludeAltCondorcetSDR_apply,
    excludeAltCondorcetSet_of_nonempty (heqSet ▸ Set.singleton_nonempty x), heqSet]

theorem excludeAltCondorcetSDR_topShiftProfile_left_self {N A : Type*} [Finite N] [Nonempty N]
    [Fintype A] (hm : 3 ≤ Fintype.card A) {a y : A} (R : N → WeakOrderPref A) (hya : y ≠ a) :
    excludeAltCondorcetSDR N hm a (topShiftProfile R a y) = {y} := by
  rw [topShiftProfile_comm R a y]
  exact excludeAltCondorcetSDR_topShiftProfile_right_self hm R hya

/-- The nice set of `excludeAltCondorcetSDR` equals `condorcetWinnersCompl a R` on every
profile. -/
theorem niceSet_excludeAltCondorcetSDR_eq {N A : Type*} [Finite N] [Nonempty N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) (a : A) (R : N → WeakOrderPref A) :
    niceSet (excludeAltCondorcetSDR N hm a) R = condorcetWinnersCompl a R := by
  ext x
  rw [mem_niceSet_iff, mem_condorcetWinnersCompl_iff]
  constructor
  · intro hx
    have hxa : x ≠ a := by
      rintro rfl
      obtain ⟨b, hba, -⟩ := exists_ne_pair_of_three_le_card hm x x
      have hmem := hx b hba
      rw [excludeAltCondorcetSDR_topShiftProfile_left_self hm R hba] at hmem
      exact hba (Set.mem_singleton_iff.mp hmem).symm
    refine ⟨hxa, fun y hya hyx ↦ ?_⟩
    have hmem := hx y hyx
    rw [excludeAltCondorcetSDR_topShiftProfile_of_ne hm R hyx.symm hxa hya] at hmem
    exact (mem_condorcetWinners_topShiftProfile_left_iff R hyx.symm).mp hmem
  · rintro ⟨hxa, hx⟩ y hyx
    by_cases hya : y = a
    · subst hya
      rw [excludeAltCondorcetSDR_topShiftProfile_right_self hm R hxa]
      exact Set.mem_singleton x
    · rw [excludeAltCondorcetSDR_topShiftProfile_of_ne hm R hyx.symm hxa hya]
      exact (mem_condorcetWinners_topShiftProfile_left_iff R hyx.symm).mpr (hx y hya hyx)

theorem isTopConsistent_excludeAltCondorcetSDR {N A : Type*} [Finite N] [Nonempty N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) (a : A) :
    IsTopConsistent (excludeAltCondorcetSDR N hm a) := by
  rw [isTopConsistent_iff]
  intro R hne
  rw [niceSet_excludeAltCondorcetSDR_eq hm a R] at hne ⊢
  rw [excludeAltCondorcetSDR_apply, excludeAltCondorcetSet_of_nonempty hne]

theorem isTopAnonymous_excludeAltCondorcetSDR {N A : Type*} [Fintype A] (hm : 3 ≤ Fintype.card A)
    (a : A) : IsTopAnonymous (excludeAltCondorcetSDR N hm a) := by
  rw [isTopAnonymous_iff]
  intro R _ π
  have heq : condorcetWinnersCompl a (permuteProfile π R) = condorcetWinnersCompl a R := by
    ext x
    simp [mem_condorcetWinnersCompl_iff]
  by_cases h : (condorcetWinnersCompl a R).Nonempty
  · rw [excludeAltCondorcetSDR_apply, excludeAltCondorcetSDR_apply,
      excludeAltCondorcetSet_of_nonempty (heq ▸ h), excludeAltCondorcetSet_of_nonempty h, heq]
  · rw [excludeAltCondorcetSDR_apply, excludeAltCondorcetSDR_apply,
      excludeAltCondorcetSet_of_not_nonempty (heq ▸ h), excludeAltCondorcetSet_of_not_nonempty h]

theorem isTopMonotone_excludeAltCondorcetSDR {N A : Type*} [Finite N] [Nonempty N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) (a : A) :
    IsTopMonotone (excludeAltCondorcetSDR N hm a) := by
  rw [isTopMonotone_iff]
  intro R Q x y hxy z hzx hx hadd
  by_cases hxa : x = a
  · subst hxa
    rw [excludeAltCondorcetSDR_topShiftProfile_left_self hm R hxy.symm] at hx
    exact absurd (Set.mem_singleton_iff.mp hx) hxy
  · by_cases hya : y = a
    · subst hya
      rw [excludeAltCondorcetSDR_topShiftProfile_right_self hm Q hxa]
      exact ⟨Set.mem_singleton x, fun hz ↦ hzx (Set.mem_singleton_iff.mp hz)⟩
    · rw [excludeAltCondorcetSDR_topShiftProfile_of_ne hm R hxy hxa hya] at hx
      rw [excludeAltCondorcetSDR_topShiftProfile_of_ne hm Q hxy hxa hya]
      exact condorcetWinners_topShiftProfile_topMonotone_step hxy hzx hx hadd

theorem isTopRational_excludeAltCondorcetSDR {N A : Type*} [Finite N] [Nonempty N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) (a : A) :
    IsTopRational (excludeAltCondorcetSDR N hm a) := by
  rw [isTopRational_iff]
  intro R x y hxy
  by_cases hxa : x = a
  · subst hxa
    rw [excludeAltCondorcetSDR_topShiftProfile_left_self hm R hxy.symm]
    exact ⟨y, Set.mem_singleton y, by simp⟩
  · by_cases hya : y = a
    · subst hya
      rw [excludeAltCondorcetSDR_topShiftProfile_right_self hm R hxa]
      exact ⟨x, Set.mem_singleton x, by simp⟩
    · rw [excludeAltCondorcetSDR_topShiftProfile_of_ne hm R hxy hxa hya]
      obtain ⟨w, hw⟩ := condorcetWinners_topShiftProfile_nonempty R hxy
      exact ⟨w, hw, condorcetWinners_topShiftProfile_subset_pair R hw⟩

theorem not_isTopNeutral_excludeAltCondorcetSDR {N A : Type*} [Finite N] [Nonempty N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) (a : A) :
    ¬ IsTopNeutral (excludeAltCondorcetSDR N hm a) := by
  classical
  intro hTN
  obtain ⟨b, hba, -⟩ := exists_ne_pair_of_three_le_card hm a a
  let R₀ : N → WeakOrderPref A := fun _ ↦ WeakOrderPref.universalIndiff A
  let R : N → WeakOrderPref A := topShiftProfile R₀ a b
  let σ : Equiv.Perm A := Equiv.swap a b
  have hCR : excludeAltCondorcetSDR N hm a R = {b} :=
    excludeAltCondorcetSDR_topShiftProfile_left_self hm R₀ hba
  have hCσR : excludeAltCondorcetSDR N hm a (relabelProfile σ R) = {b} := by
    change excludeAltCondorcetSDR N hm a (relabelProfile σ (topShiftProfile R₀ a b)) = {b}
    rw [relabelProfile_topShiftProfile, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact excludeAltCondorcetSDR_topShiftProfile_right_self hm (relabelProfile σ R₀) hba
  have hEq := isTopNeutral_iff.mp hTN R (isTwoProfile_topShiftProfile R₀ hba.symm) σ
  have hσb : σ b = a := Equiv.swap_apply_right a b
  rw [hCσR, hCR, Set.image_singleton, hσb] at hEq
  exact hba (Set.mem_singleton_iff.mp (hEq ▸ Set.mem_singleton b))

theorem not_isCondorcetConsistent_excludeAltCondorcetSDR {N A : Type*} [Finite N] [Nonempty N]
    [Fintype A] (hm : 3 ≤ Fintype.card A) (a : A) :
    ¬ IsCondorcetConsistent (excludeAltCondorcetSDR N hm a) := by
  intro hCC
  obtain ⟨b, hba, -⟩ := exists_ne_pair_of_three_le_card hm a a
  let u := WeakOrderPref.universalIndiff A
  let R₀ : N → WeakOrderPref A := fun _ ↦ lexSplitPref {a} u u
  let R : N → WeakOrderPref A := topShiftProfile R₀ a b
  have haCW : a ∈ condorcetWinners R := by
    refine (mem_condorcetWinners_topShiftProfile_left_iff R₀ hba.symm).mpr ?_
    rw [strictPrefCount_eq_zero_of_forall_not fun _ hba' ↦
      WeakOrderPref.strict_asymm
        (strict_lexSplitPref_of_mem_of_notMem u u (Set.mem_singleton a)
          (Set.mem_singleton_iff.not.mpr hba)) hba']
    exact Nat.zero_le _
  have hEq := isCondorcetConsistent_iff.mp hCC R ⟨a, haCW⟩
  rw [excludeAltCondorcetSDR_topShiftProfile_left_self hm R₀ hba] at hEq
  exact hba.symm (Set.mem_singleton_iff.mp (hEq.symm ▸ haCW))

/-- Existence of an SDR satisfying `TC`, `TA`, `TM`, and `TR` while failing both
`IsCondorcetConsistent` and `TN`. -/
theorem exists_sdr_drop_topNeutral {N A : Type*} [Fintype N] [Fintype A]
    (hn : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ∃ C : SocialDecisionRule N A,
      IsTopConsistent C ∧ IsTopAnonymous C ∧ IsTopMonotone C ∧ IsTopRational C ∧
        ¬ IsCondorcetConsistent C ∧ ¬ IsTopNeutral C := by
  have hN : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  exact ⟨excludeAltCondorcetSDR N hm a,
    isTopConsistent_excludeAltCondorcetSDR hm a, isTopAnonymous_excludeAltCondorcetSDR hm a,
    isTopMonotone_excludeAltCondorcetSDR hm a, isTopRational_excludeAltCondorcetSDR hm a,
    not_isCondorcetConsistent_excludeAltCondorcetSDR hm a,
    not_isTopNeutral_excludeAltCondorcetSDR hm a⟩

end RuleC3

/-! ### Rule `C₄`: Discrepancy Counterexample and Repaired Weak-Pareto Rule -/

section RuleC4

/-- The literal strict-preference set `{x : A | ∀ y : A, ∃ i : N, (R i).Strict x y}` printed in
the source formula for `C₄`. -/
def literalStrictParetoSet {N A : Type*} (R : N → WeakOrderPref A) : Set A :=
  {x : A | ∀ y : A, ∃ i : N, (R i).Strict x y}

theorem literalStrictParetoSet_def {N A : Type*} (R : N → WeakOrderPref A) :
    literalStrictParetoSet R = {x : A | ∀ y : A, ∃ i : N, (R i).Strict x y} := by rfl

theorem mem_literalStrictParetoSet_iff {N A : Type*} {R : N → WeakOrderPref A} {x : A} :
    x ∈ literalStrictParetoSet R ↔ ∀ y : A, ∃ i : N, (R i).Strict x y := by rfl

/-- Counterexample to the literal formula for `C₄`: because strict preference is irreflexive,
`literalStrictParetoSet R = ∅` on every profile `R`. -/
@[simp]
theorem literalStrictParetoSet_eq_empty {N A : Type*} (R : N → WeakOrderPref A) :
    literalStrictParetoSet R = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    let ⟨i, hi⟩ := mem_literalStrictParetoSet_iff.mp hx x
    (R i).strict_irrefl x hi

/-- Counterexample showing that even after restricting the universal quantifier in `C₄` to
`y ≠ x`, the strict-preference formula produces `∅` on `N = Fin 2`, `A = Fin 3` under the
universal-indifference profile. -/
theorem literalStrictParetoNe_universalIndiff_fin_eq_empty :
    2 ≤ Fintype.card (Fin 2) ∧ 3 ≤ Fintype.card (Fin 3) ∧
      {x : Fin 3 | ∀ y : Fin 3, y ≠ x →
        ∃ i : Fin 2, ((fun _ : Fin 2 ↦ WeakOrderPref.universalIndiff (Fin 3)) i).Strict x y} =
        ∅ := by
  refine ⟨by simp, by simp, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  have hne : x + 1 ≠ x := (by decide : ∀ z : Fin 3, z + 1 ≠ z) x
  obtain ⟨_, hi⟩ := hx (x + 1) hne
  exact WeakOrderPref.not_strict_universalIndiff x (x + 1) hi

theorem weakParetoSet_topShiftProfile_subset_pair {N A : Type*} (R : N → WeakOrderPref A)
    (x y : A) : weakParetoSet (topShiftProfile R x y) ⊆ {x, y} := by
  intro z hz
  by_contra hznot
  obtain ⟨i, hi⟩ := mem_weakParetoSet_iff.mp hz x
  exact (WeakOrderPref.strict_iff.mp
    (topShiftProfile_strict_of_mem_of_notMem R x y i (Set.mem_insert x {y}) hznot)).2 hi

theorem mem_weakParetoSet_topShiftProfile_left_iff {N A : Type*} [Nonempty N]
    (R : N → WeakOrderPref A) (x y : A) :
    x ∈ weakParetoSet (topShiftProfile R x y) ↔ ∃ i : N, R i x y := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have hx : x ∈ ({x, y} : Set A) := Set.mem_insert x {y}
  have hy : y ∈ ({x, y} : Set A) := Set.mem_insert_of_mem x (Set.mem_singleton y)
  rw [mem_weakParetoSet_iff]
  refine ⟨fun h ↦ let ⟨i, hi⟩ := h y; ⟨i, (topShiftProfile_rel_pair R x y i hx hy).mp hi⟩, ?_⟩
  rintro ⟨i, hi⟩ z
  by_cases hzx : z = x
  · rw [hzx]; exact ⟨i₀, (topShiftProfile R x y i₀).refl x⟩
  · by_cases hzy : z = y
    · rw [hzy]; exact ⟨i, (topShiftProfile_rel_pair R x y i hx hy).mpr hi⟩
    · exact ⟨i₀, (WeakOrderPref.strict_iff.mp
        (topShiftProfile_strict_of_mem_of_notMem R x y i₀ hx (by simp [hzx, hzy]))).1⟩

/-- The nice set of `GameTheory.weakParetoSDR` equals `weakParetoSet R` on every profile. -/
theorem niceSet_weakParetoSDR_eq {N A : Type*} [Finite A] [Nonempty A] [Nonempty N]
    (R : N → WeakOrderPref A) :
    niceSet (weakParetoSDR N A) R = weakParetoSet R := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  ext x
  rw [mem_niceSet_iff, mem_weakParetoSet_iff]
  refine ⟨fun hx y ↦ ?_, fun hx y _ ↦ ?_⟩
  · by_cases hyx : y = x
    · rw [hyx]; exact ⟨i₀, (R i₀).refl x⟩
    · have hmem := hx y hyx
      rwa [weakParetoSDR_apply, mem_weakParetoSet_topShiftProfile_left_iff] at hmem
  · rw [weakParetoSDR_apply, mem_weakParetoSet_topShiftProfile_left_iff]
    exact hx y

theorem isTopConsistent_weakParetoSDR {N A : Type*} [Finite A] [Nonempty A] [Nonempty N] :
    IsTopConsistent (weakParetoSDR N A) :=
  isTopConsistent_iff.mpr fun R _ ↦ by rw [weakParetoSDR_apply, niceSet_weakParetoSDR_eq]

theorem isTopAnonymous_weakParetoSDR {N A : Type*} [Finite A] [Nonempty A] [Nonempty N] :
    IsTopAnonymous (weakParetoSDR N A) := by
  rw [isTopAnonymous_iff]
  intro R _ π
  ext x
  simp only [weakParetoSDR_apply, mem_weakParetoSet_iff, permuteProfile_apply]
  exact forall_congr' fun _ ↦
    ⟨fun ⟨i, hi⟩ ↦ ⟨π i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨π.symm j, by simpa using hj⟩⟩

theorem isTopNeutral_weakParetoSDR {N A : Type*} [Finite A] [Nonempty A] [Nonempty N] :
    IsTopNeutral (weakParetoSDR N A) := by
  rw [isTopNeutral_iff]
  intro R _ σ
  ext a
  simp only [weakParetoSDR_apply, mem_weakParetoSet_iff, relabelProfile_apply,
    WeakOrderPref.relabel_apply]
  constructor
  · intro ha
    refine ⟨σ.symm a, mem_weakParetoSet_iff.mpr fun y ↦ ?_, σ.apply_symm_apply a⟩
    obtain ⟨i, hi⟩ := ha (σ y)
    rw [σ.symm_apply_apply] at hi
    exact ⟨i, hi⟩
  · rintro ⟨x, hx, rfl⟩ y
    rw [σ.symm_apply_apply]
    exact mem_weakParetoSet_iff.mp hx (σ.symm y)

theorem isTopSymmetric_weakParetoSDR {N A : Type*} [Finite A] [Nonempty A] [Nonempty N] :
    IsTopSymmetric (weakParetoSDR N A) :=
  isTopSymmetric_iff.mpr ⟨isTopNeutral_weakParetoSDR, isTopAnonymous_weakParetoSDR⟩

theorem isTopRational_weakParetoSDR {N A : Type*} [Finite A] [Nonempty A] [Nonempty N] :
    IsTopRational (weakParetoSDR N A) := by
  rw [isTopRational_iff]
  intro R x y _
  rw [weakParetoSDR_apply]
  obtain ⟨w, hw⟩ := weakParetoSet_nonempty (topShiftProfile R x y)
  exact ⟨w, hw, weakParetoSet_topShiftProfile_subset_pair R x y hw⟩

private theorem exists_weakPareto_counterexample {N A : Type*} [Fintype N] [Nonempty N]
    [Fintype A] [Nonempty A] (hn : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ∃ (R Q : N → WeakOrderPref A) (a b : A),
      a ≠ b ∧ a ∈ weakParetoSDR N A (topShiftProfile R a b) ∧ IsAdditionalSupport R Q a b ∧
        b ∈ weakParetoSDR N A (topShiftProfile Q a b) ∧ condorcetWinners Q = {a} ∧
        b ∈ weakParetoSDR N A Q := by
  classical
  obtain ⟨i₀, i₁, hi₀₁⟩ := exists_distinct_voters hn
  obtain ⟨a, b, -, hab, -, -⟩ := exists_three_distinct hm
  let u := WeakOrderPref.universalIndiff A
  let R : N → WeakOrderPref A := fun _ ↦ u
  let Q : N → WeakOrderPref A := fun i ↦ if i = i₀ then lexSplitPref {a} u u else u
  have haR : a ∈ weakParetoSDR N A (topShiftProfile R a b) := by
    rw [weakParetoSDR_apply, mem_weakParetoSet_topShiftProfile_left_iff]
    exact ⟨i₀, WeakOrderPref.universalIndiff_apply a b⟩
  have hadd : IsAdditionalSupport R Q a b := by
    rw [isAdditionalSupport_iff, isMaskinShift_iff]
    refine ⟨fun i z ↦ ⟨fun hs ↦ absurd hs (WeakOrderPref.not_strict_universalIndiff a z),
      fun _ ↦ ?_⟩, ⟨i₀, WeakOrderPref.universalIndiff_apply b a, ?_⟩⟩
    · dsimp [Q]; split_ifs
      · by_cases hza : z = a
        · rw [hza]; exact (lexSplitPref {a} u u).refl a
        · exact (WeakOrderPref.strict_iff.mp (strict_lexSplitPref_of_mem_of_notMem u u
            (Set.mem_singleton a) (Set.mem_singleton_iff.not.mpr hza))).1
      · exact WeakOrderPref.universalIndiff_apply a z
    · dsimp [Q]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact strict_lexSplitPref_of_mem_of_notMem u u (Set.mem_singleton a)
        (Set.mem_singleton_iff.not.mpr hab.symm)
  have hi₁Q : Q i₁ = u := by dsimp [Q]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi₀₁
  have hbQtop : b ∈ weakParetoSDR N A (topShiftProfile Q a b) := by
    rw [weakParetoSDR_apply, topShiftProfile_comm Q a b, mem_weakParetoSet_topShiftProfile_left_iff]
    exact ⟨i₁, hi₁Q ▸ WeakOrderPref.universalIndiff_apply b a⟩
  have hnotStrict : ∀ y : A, y ≠ a → ∀ i : N, ¬ (Q i).Strict y a := fun y hya i ↦ by
    dsimp [Q]; split_ifs
    · exact WeakOrderPref.strict_asymm (strict_lexSplitPref_of_mem_of_notMem u u
        (Set.mem_singleton a) (Set.mem_singleton_iff.not.mpr hya))
    · exact WeakOrderPref.not_strict_universalIndiff y a
  have hCW : condorcetWinners Q = {a} := by
    ext z; rw [mem_condorcetWinners_iff, isCondorcetWinner_iff, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, ?_⟩
    · by_contra hza
      have h1 : strictPrefCount Q a z = 1 := by
        rw [strictPrefCount_eq_card_filter]
        have hset : (Finset.univ.filter fun i : N ↦ (Q i).Strict a z) = {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Q]
          split_ifs with hi
          · exact iff_of_true (strict_lexSplitPref_of_mem_of_notMem u u (Set.mem_singleton a)
              (Set.mem_singleton_iff.not.mpr hza)) hi
          · exact iff_of_false (WeakOrderPref.not_strict_universalIndiff a z) hi
        rw [hset, Finset.card_singleton]
      have hle := hz a (Ne.symm hza)
      rw [h1, strictPrefCount_eq_zero_of_forall_not (hnotStrict z hza)] at hle; omega
    · rintro rfl y hya
      rw [strictPrefCount_eq_zero_of_forall_not (hnotStrict y hya)]; exact Nat.zero_le _
  have hbWP : b ∈ weakParetoSDR N A Q := by
    rw [weakParetoSDR_apply, mem_weakParetoSet_iff]
    exact fun y ↦ ⟨i₁, hi₁Q ▸ WeakOrderPref.universalIndiff_apply b y⟩
  exact ⟨R, Q, a, b, hab, haR, hadd, hbQtop, hCW, hbWP⟩

theorem not_isTopMonotone_weakParetoSDR {N A : Type*} [Fintype N] [Nonempty N] [Fintype A]
    [Nonempty A] (hn : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ¬ IsTopMonotone (weakParetoSDR N A) := by
  intro hTM
  obtain ⟨R, Q, a, b, hab, haR, hadd, hbQtop, -, -⟩ := exists_weakPareto_counterexample hn hm
  exact (isTopMonotone_iff.mp hTM R Q hab b hab.symm haR hadd).2 hbQtop

theorem not_isCondorcetConsistent_weakParetoSDR {N A : Type*} [Fintype N] [Nonempty N] [Fintype A]
    [Nonempty A] (hn : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ¬ IsCondorcetConsistent (weakParetoSDR N A) := by
  intro hCC
  obtain ⟨-, Q, a, b, hab, -, -, -, hCW, hbWP⟩ := exists_weakPareto_counterexample hn hm
  have hEq := isCondorcetConsistent_iff.mp hCC Q (hCW ▸ Set.singleton_nonempty a)
  rw [hCW] at hEq
  exact hab (Set.mem_singleton_iff.mp (hEq ▸ hbWP)).symm

/-- Existence of an SDR satisfying `TC`, `TA`, `TN`, `TS`, and `TR` while failing both
`IsCondorcetConsistent` and `TM`. -/
theorem exists_sdr_drop_topMonotone {N A : Type*} [Fintype N] [Fintype A]
    (hn : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ∃ C : SocialDecisionRule N A,
      IsTopConsistent C ∧ IsTopAnonymous C ∧ IsTopNeutral C ∧ IsTopSymmetric C ∧
        IsTopRational C ∧ ¬ IsCondorcetConsistent C ∧ ¬ IsTopMonotone C := by
  have hN : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  have hA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  exact ⟨weakParetoSDR N A,
    isTopConsistent_weakParetoSDR, isTopAnonymous_weakParetoSDR,
    isTopNeutral_weakParetoSDR, isTopSymmetric_weakParetoSDR, isTopRational_weakParetoSDR,
    not_isCondorcetConsistent_weakParetoSDR hn hm, not_isTopMonotone_weakParetoSDR hn hm⟩

end RuleC4

end Papers.arxiv_2111_14417
