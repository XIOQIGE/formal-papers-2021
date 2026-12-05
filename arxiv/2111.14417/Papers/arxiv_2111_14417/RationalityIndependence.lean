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

public import Papers.arxiv_2111_14417.Independence

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Independence of Top Rationality (`C₅`) and Combined Independence (`arXiv:2111.14417v1`, Sec. 4)

This module formalizes rule `C₅` and the combined independence theorem from Section 4 of Aurelien
Mekuko Yonta, Matias Núñez, Issofa Moyouwou, and Nicolas Gabriel Andjiga, *An axiomatic derivation
of Condorcet-consistent social decision rules* (`arXiv:2111.14417v1`), together with compiling
counterexamples showing discrepancies in the source paper's prose description of `C₅`, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_14417.complementTwoProfileSet`,
  `Papers.arxiv_2111_14417.complementTwoProfileSDR`,
  `Papers.arxiv_2111_14417.niceSet_complementTwoProfileSDR_eq_empty`,
  `Papers.arxiv_2111_14417.exists_sdr_drop_topRational`: rule `C₅` selecting `({x, y} : Set A)ᶜ`
  when `R = R^{{x, y}}` (`x ≠ y`) and `Set.univ` otherwise, proving independence of `TR`.
- `Papers.arxiv_2111_14417.complementTwoProfileSDR_ne_topTwoRanked_finThree`,
  `Papers.arxiv_2111_14417.complementTwoProfileSDR_ne_topTwoRanked_nonTwoProfile_finFour`,
  `Papers.arxiv_2111_14417.topShiftProfile_diag_not_distinct_pair_finThree`: counterexamples
  refuting the source prose characterization of `C₅` ("alternatives ranked first or second by at
  least one voter") in both directions and documenting why `x ≠ y` is required in `R = R^{{x, y}}`.
- `Papers.arxiv_2111_14417.independence_of_axioms`: combined independence theorem for `C₁`–`C₅`.

## Source correspondence

- Section 4 (`001_11_2021_Condorcet_Axiomatic_Derivation.tex` lines 958–974): `C₅`.

## Formalization Notes

- In Section 4 (`001_11_2021_Condorcet_Axiomatic_Derivation.tex` lines 962–973), rule `C₅` is
  defined by the displayed formula `A \ {x, y}` if `R = R^{{x, y}}` and `A` otherwise, while line
  971 asserts that `C₅(R)` equals the set of alternatives ranked first or second by at least one
  voter. That prose description disagrees with the displayed formula in both directions
  (`complementTwoProfileSDR_ne_topTwoRanked_finThree`,
  `complementTwoProfileSDR_ne_topTwoRanked_nonTwoProfile_finFour`), and the condition
  `R = R^{{x, y}}` in line 964 implicitly requires `x ≠ y`
  (`topShiftProfile_diag_not_distinct_pair_finThree`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_14417

open GameTheory

/-! ### Internal Helpers -/

private theorem exists_ne_pair_of_three_le_card' {A : Type*} [Fintype A]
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

private theorem exists_three_distinct' {A : Type*} [Fintype A] (hm : 3 ≤ Fintype.card A) :
    ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a⟩ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨b, hba, -⟩ := exists_ne_pair_of_three_le_card' hm a a
  obtain ⟨c, hca, hcb⟩ := exists_ne_pair_of_three_le_card' hm a b
  exact ⟨a, b, c, hba.symm, hca.symm, hcb.symm⟩

/-! ### Rule `C₅`: Top Rationality Cannot Be Dropped -/

section RuleC5

/-- Choice set of `C₅`: returns `({x, y} : Set A)ᶜ` whenever `R = R^{{x, y}}` (`x ≠ y`) and
`Set.univ` otherwise. -/
noncomputable def complementTwoProfileSet {N A : Type*} (R : N → WeakOrderPref A) : Set A :=
  by classical exact
    if h : ∃ x y : A, x ≠ y ∧ R = topShiftProfile R x y then
      ({h.choose, h.choose_spec.choose} : Set A)ᶜ
    else
      Set.univ

/-- On a nonempty electorate, `complementTwoProfileSet R = ({x, y} : Set A)ᶜ` whenever `x ≠ y` and
`R = topShiftProfile R x y`. -/
theorem complementTwoProfileSet_of_eq_topShiftProfile {N A : Type*} [Nonempty N]
    {R : N → WeakOrderPref A} {x y : A} (hxy : x ≠ y) (hR : R = topShiftProfile R x y) :
    complementTwoProfileSet R = ({x, y} : Set A)ᶜ := by
  dsimp [complementTwoProfileSet]
  split_ifs with h
  · obtain ⟨huv, huvR⟩ := h.choose_spec.choose_spec
    rw [pair_eq_of_eq_topShiftProfile huv hxy huvR hR]
  · exact absurd ⟨x, y, hxy, hR⟩ h

@[simp]
theorem complementTwoProfileSet_topShiftProfile {N A : Type*} [Nonempty N]
    (R : N → WeakOrderPref A) {x y : A} (hxy : x ≠ y) :
    complementTwoProfileSet (topShiftProfile R x y) = ({x, y} : Set A)ᶜ :=
  complementTwoProfileSet_of_eq_topShiftProfile hxy (topShiftProfile_idem R x y).symm

theorem complementTwoProfileSet_of_not_isTwoProfile {N A : Type*} {R : N → WeakOrderPref A}
    (hR : ¬ IsTwoProfile R) : complementTwoProfileSet R = Set.univ := by
  dsimp [complementTwoProfileSet]
  split_ifs with h
  · exact absurd (isTwoProfile_iff_exists_eq_topShiftProfile.mpr h) hR
  · rfl

theorem complementTwoProfileSet_nonempty {N A : Type*} [Fintype A] (hm : 3 ≤ Fintype.card A)
    (R : N → WeakOrderPref A) : (complementTwoProfileSet R).Nonempty := by
  dsimp [complementTwoProfileSet]
  split_ifs with h
  · obtain ⟨z, hz1, hz2⟩ :=
      exists_ne_pair_of_three_le_card' hm h.choose h.choose_spec.choose
    exact ⟨z, by simp [hz1, hz2]⟩
  · have hA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    exact Set.univ_nonempty

/-- Social decision rule `C₅` selecting `A \ {x, y}` when `R = R^{{x, y}}` (`x ≠ y`) and `Set.univ`
otherwise. -/
noncomputable def complementTwoProfileSDR (N : Type*) {A : Type*} [Fintype A]
    (hm : 3 ≤ Fintype.card A) : SocialDecisionRule N A where
  toFun := complementTwoProfileSet
  nonempty' := complementTwoProfileSet_nonempty hm

@[simp]
theorem complementTwoProfileSDR_apply {N A : Type*} [Fintype A] (hm : 3 ≤ Fintype.card A)
    (R : N → WeakOrderPref A) :
    complementTwoProfileSDR N hm R = complementTwoProfileSet R := by rfl

/-- The nice set of `complementTwoProfileSDR` is empty on every profile `R`. -/
@[simp]
theorem niceSet_complementTwoProfileSDR_eq_empty {N A : Type*} [Nonempty N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) (R : N → WeakOrderPref A) :
    niceSet (complementTwoProfileSDR N hm) R = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨y, hyx, -⟩ := exists_ne_pair_of_three_le_card' hm x x
  have hmem := mem_niceSet_iff.mp hx y hyx
  rw [complementTwoProfileSDR_apply, complementTwoProfileSet_topShiftProfile R hyx.symm] at hmem
  exact hmem (Set.mem_insert x {y})

theorem isTopConsistent_complementTwoProfileSDR {N A : Type*} [Nonempty N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) :
    IsTopConsistent (complementTwoProfileSDR N hm) := by
  rw [isTopConsistent_iff]
  intro R hne
  rw [niceSet_complementTwoProfileSDR_eq_empty hm R] at hne
  exact absurd hne Set.not_nonempty_empty

theorem isTopAnonymous_complementTwoProfileSDR {N A : Type*} [Nonempty N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) :
    IsTopAnonymous (complementTwoProfileSDR N hm) := by
  rw [isTopAnonymous_iff]
  intro R hR π
  rcases isTwoProfile_iff_exists_eq_topShiftProfile.mp hR with ⟨x, y, hxy, hEq⟩
  have hπEq : permuteProfile π R = topShiftProfile (permuteProfile π R) x y := by
    conv_lhs => rw [hEq]
    rw [permuteProfile_topShiftProfile]
  rw [complementTwoProfileSDR_apply, complementTwoProfileSDR_apply,
    complementTwoProfileSet_of_eq_topShiftProfile hxy hπEq,
    complementTwoProfileSet_of_eq_topShiftProfile hxy hEq]

theorem isTopNeutral_complementTwoProfileSDR {N A : Type*} [Nonempty N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) :
    IsTopNeutral (complementTwoProfileSDR N hm) := by
  rw [isTopNeutral_iff]
  intro R hR σ
  rcases isTwoProfile_iff_exists_eq_topShiftProfile.mp hR with ⟨x, y, hxy, hEq⟩
  have hσEq : relabelProfile σ R = topShiftProfile (relabelProfile σ R) (σ x) (σ y) := by
    conv_lhs => rw [hEq]
    rw [relabelProfile_topShiftProfile]
  rw [complementTwoProfileSDR_apply, complementTwoProfileSDR_apply,
    complementTwoProfileSet_of_eq_topShiftProfile (σ.injective.ne hxy) hσEq,
    complementTwoProfileSet_of_eq_topShiftProfile hxy hEq]
  ext a
  constructor
  · intro ha
    refine ⟨σ.symm a, fun hmem ↦ ha ?_, σ.apply_symm_apply a⟩
    rcases Set.mem_insert_iff.mp hmem with h1 | h2
    · exact Set.mem_insert_iff.mpr (Or.inl (σ.symm_apply_eq.mp h1))
    · exact Set.mem_insert_iff.mpr
        (Or.inr (Set.mem_singleton_iff.mpr (σ.symm_apply_eq.mp (Set.mem_singleton_iff.mp h2))))
  · rintro ⟨z, hz, rfl⟩ hmem
    apply hz
    rcases Set.mem_insert_iff.mp hmem with h1 | h2
    · exact Set.mem_insert_iff.mpr (Or.inl (σ.injective h1))
    · exact Set.mem_insert_iff.mpr
        (Or.inr (Set.mem_singleton_iff.mpr (σ.injective (Set.mem_singleton_iff.mp h2))))

theorem isTopSymmetric_complementTwoProfileSDR {N A : Type*} [Nonempty N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) :
    IsTopSymmetric (complementTwoProfileSDR N hm) :=
  isTopSymmetric_iff.mpr
    ⟨isTopNeutral_complementTwoProfileSDR hm, isTopAnonymous_complementTwoProfileSDR hm⟩

theorem isTopMonotone_complementTwoProfileSDR {N A : Type*} [Nonempty N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) :
    IsTopMonotone (complementTwoProfileSDR N hm) := by
  rw [isTopMonotone_iff]
  intro R _ x y hxy _ _ hx _
  rw [complementTwoProfileSDR_apply, complementTwoProfileSet_topShiftProfile R hxy] at hx
  exact absurd (Set.mem_insert x {y}) hx

theorem not_isTopRational_complementTwoProfileSDR {N A : Type*} [Nonempty N] [Fintype A]
    (hm : 3 ≤ Fintype.card A) :
    ¬ IsTopRational (complementTwoProfileSDR N hm) := by
  intro hTR
  obtain ⟨a, b, -, hab, -, -⟩ := exists_three_distinct' hm
  let R : N → WeakOrderPref A := fun _ ↦ WeakOrderPref.universalIndiff A
  obtain ⟨w, hw1, hw2⟩ := isTopRational_iff.mp hTR R hab
  rw [complementTwoProfileSDR_apply, complementTwoProfileSet_topShiftProfile R hab] at hw1
  exact hw1 hw2

theorem not_isCondorcetConsistent_complementTwoProfileSDR {N A : Type*} [Finite N] [Nonempty N]
    [Fintype A] (hm : 3 ≤ Fintype.card A) :
    ¬ IsCondorcetConsistent (complementTwoProfileSDR N hm) := by
  intro hCC
  obtain ⟨a, b, -, hab, -, -⟩ := exists_three_distinct' hm
  let R₀ : N → WeakOrderPref A := fun _ ↦ WeakOrderPref.universalIndiff A
  let R : N → WeakOrderPref A := topShiftProfile R₀ a b
  obtain ⟨w, hw⟩ := condorcetWinners_topShiftProfile_nonempty R₀ hab
  have hEq := isCondorcetConsistent_iff.mp hCC R ⟨w, hw⟩
  rw [complementTwoProfileSDR_apply, complementTwoProfileSet_topShiftProfile R₀ hab] at hEq
  exact (hEq.symm ▸ hw) (condorcetWinners_topShiftProfile_subset_pair R₀ hw)

/-- Existence of an SDR satisfying `TC`, `TA`, `TN`, `TS`, and `TM` while failing both
`IsCondorcetConsistent` and `TR`. -/
theorem exists_sdr_drop_topRational {N A : Type*} [Fintype N] [Fintype A]
    (hn : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    ∃ C : SocialDecisionRule N A,
      IsTopConsistent C ∧ IsTopAnonymous C ∧ IsTopNeutral C ∧ IsTopSymmetric C ∧
        IsTopMonotone C ∧ ¬ IsCondorcetConsistent C ∧ ¬ IsTopRational C := by
  have hN : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  exact ⟨complementTwoProfileSDR N hm,
    isTopConsistent_complementTwoProfileSDR hm, isTopAnonymous_complementTwoProfileSDR hm,
    isTopNeutral_complementTwoProfileSDR hm, isTopSymmetric_complementTwoProfileSDR hm,
    isTopMonotone_complementTwoProfileSDR hm,
    not_isCondorcetConsistent_complementTwoProfileSDR hm,
    not_isTopRational_complementTwoProfileSDR hm⟩

end RuleC5

/-! ### Source Prose Counterexamples for Rule `C₅` -/

section RuleC5Counterexamples

private theorem altRank_ofLe_fin {m : ℕ} (x : Fin m) :
    altRank (WeakOrderPref.ofLe (Fin m)) x = x.1 + 1 := by
  rw [altRank_def]
  have hcard : Nat.card {y : Fin m // WeakOrderPref.ofLe (Fin m) y x} =
      Nat.card (Fin (x.1 + 1)) := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun y ↦ ⟨y.1.1, Nat.lt_succ_of_le ((WeakOrderPref.ofLe_apply y.1 x).mp y.2)⟩
        invFun := fun k ↦
          ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 x.2⟩,
            (WeakOrderPref.ofLe_apply _ x).mpr (Nat.le_of_lt_succ k.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rwa [Nat.card_fin] at hcard

/-- Counterexample on `N = Fin 2`, `A = Fin 3` (`0 ≻ 1 ≻ 2` for both voters) showing that on a
`2`-profile `R = R^{{0, 1}}`, the displayed rule `C₅(R) = {2}` is the exact complement of the set
`{0, 1}` of alternatives ranked first or second by at least one voter. -/
theorem complementTwoProfileSDR_ne_topTwoRanked_finThree :
    let R : Fin 2 → WeakOrderPref (Fin 3) := fun _ ↦ WeakOrderPref.ofLe (Fin 3)
    2 ≤ Fintype.card (Fin 2) ∧ 3 ≤ Fintype.card (Fin 3) ∧
      R = topShiftProfile R 0 1 ∧
      complementTwoProfileSDR (Fin 2) (by decide : 3 ≤ Fintype.card (Fin 3)) R =
        ({2} : Set (Fin 3)) ∧
      {x : Fin 3 | ∃ i : Fin 2, altRank (R i) x ≤ 2} = ({0, 1} : Set (Fin 3)) ∧
      complementTwoProfileSDR (Fin 2) (by decide : 3 ≤ Fintype.card (Fin 3)) R ≠
        {x : Fin 3 | ∃ i : Fin 2, altRank (R i) x ≤ 2} := by
  intro R
  have hR : R = topShiftProfile R 0 1 := by
    rw [eq_topShiftProfile_iff]
    intro z hz i
    have hz2 : z = 2 := by
      fin_cases z
      · exact absurd (Set.mem_insert 0 {1}) hz
      · exact absurd (Set.mem_insert_of_mem 0 (Set.mem_singleton 1)) hz
      · rfl
    subst hz2
    exact ⟨(WeakOrderPref.strict_ofLe_iff 0 2).mpr (by decide),
      (WeakOrderPref.strict_ofLe_iff 1 2).mpr (by decide)⟩
  have hC5 : complementTwoProfileSDR (Fin 2) (by decide : 3 ≤ Fintype.card (Fin 3)) R =
      ({2} : Set (Fin 3)) := by
    rw [complementTwoProfileSDR_apply,
      complementTwoProfileSet_of_eq_topShiftProfile (by decide : (0 : Fin 3) ≠ 1) hR]
    ext z
    fin_cases z <;> simp
  have htop2 : {x : Fin 3 | ∃ i : Fin 2, altRank (R i) x ≤ 2} = ({0, 1} : Set (Fin 3)) := by
    ext x
    simp only [Set.mem_ofPred_eq, R, altRank_ofLe_fin, exists_const, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hne : complementTwoProfileSDR (Fin 2) (by decide : 3 ≤ Fintype.card (Fin 3)) R ≠
      {x : Fin 3 | ∃ i : Fin 2, altRank (R i) x ≤ 2} := by
    rw [hC5, htop2]
    intro h
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h ▸ Set.mem_singleton 2
    simp at h2
  exact ⟨by decide, by decide, hR, hC5, htop2, hne⟩

/-- Counterexample on `N = Fin 2`, `A = Fin 4` (with `R₀ : 0 ≻ 1 ≻ 2 ≻ 3` and
`R₁ : 0 ≻ 2 ≻ 1 ≻ 3`) showing that even off `W_2^N`, `C₅(R) = Set.univ` includes `3` while `3`
is ranked fourth (not first or second) by every voter. -/
theorem complementTwoProfileSDR_ne_topTwoRanked_nonTwoProfile_finFour :
    let σ12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let R : Fin 2 → WeakOrderPref (Fin 4) := fun i ↦
      if i = 0 then WeakOrderPref.ofLe (Fin 4) else (WeakOrderPref.ofLe (Fin 4)).relabel σ12
    2 ≤ Fintype.card (Fin 2) ∧ 3 ≤ Fintype.card (Fin 4) ∧
      ¬ IsTwoProfile R ∧
      complementTwoProfileSDR (Fin 2) (by decide : 3 ≤ Fintype.card (Fin 4)) R = Set.univ ∧
      (3 : Fin 4) ∉ {x : Fin 4 | ∃ i : Fin 2, altRank (R i) x ≤ 2} ∧
      complementTwoProfileSDR (Fin 2) (by decide : 3 ≤ Fintype.card (Fin 4)) R ≠
        {x : Fin 4 | ∃ i : Fin 2, altRank (R i) x ≤ 2} := by
  intro σ12 R
  have hnotTwo : ¬ IsTwoProfile R := by
    intro hTwo
    rcases isTwoProfile_iff.mp hTwo with ⟨x, y, hxy, htop⟩
    have hx_top : ∀ z : Fin 4, z ≠ x → z ≠ y →
        (R 0).Strict x z ∧ (R 1).Strict x z := fun z hzx hzy ↦
      ⟨(htop z (by simp [hzx, hzy]) 0).1, (htop z (by simp [hzx, hzy]) 1).1⟩
    have hy_top : ∀ z : Fin 4, z ≠ x → z ≠ y →
        (R 0).Strict y z ∧ (R 1).Strict y z := fun z hzx hzy ↦
      ⟨(htop z (by simp [hzx, hzy]) 0).2, (htop z (by simp [hzx, hzy]) 1).2⟩
    have hcase : ∀ a b : Fin 4, a ≠ b →
        (∀ z : Fin 4, z ≠ a → z ≠ b →
          (R 0).Strict a z ∧ (R 1).Strict a z ∧ (R 0).Strict b z ∧ (R 1).Strict b z) → False := by
      intro a b hab h
      fin_cases a <;> fin_cases b
      · exact hab rfl
      · have h0 := (h 2 (by decide) (by decide)).2.2.2
        simp [R, σ12] at h0
      · have h0 := (h 1 (by decide) (by decide)).2.2.1
        simp [R] at h0
      · have h0 := (h 1 (by decide) (by decide)).2.2.1
        simp [R] at h0
      · have h0 := (h 2 (by decide) (by decide)).2
        simp [R, σ12] at h0
      · exact hab rfl
      · have h0 := (h 0 (by decide) (by decide)).1
        simp [R] at h0
      · have h0 := (h 0 (by decide) (by decide)).1
        simp [R] at h0
      · have h0 := (h 1 (by decide) (by decide)).1
        simp [R] at h0
      · have h0 := (h 0 (by decide) (by decide)).1
        simp [R] at h0
      · exact hab rfl
      · have h0 := (h 0 (by decide) (by decide)).1
        simp [R] at h0
      · have h0 := (h 1 (by decide) (by decide)).1
        simp [R] at h0
      · have h0 := (h 0 (by decide) (by decide)).1
        simp [R] at h0
      · have h0 := (h 0 (by decide) (by decide)).1
        simp [R] at h0
      · exact hab rfl
    exact hcase x y hxy fun z hzx hzy ↦
      ⟨(hx_top z hzx hzy).1, (hx_top z hzx hzy).2,
        (hy_top z hzx hzy).1, (hy_top z hzx hzy).2⟩
  have hC5 : complementTwoProfileSDR (Fin 2) (by decide : 3 ≤ Fintype.card (Fin 4)) R =
      Set.univ := by
    rw [complementTwoProfileSDR_apply, complementTwoProfileSet_of_not_isTwoProfile hnotTwo]
  have h3not : (3 : Fin 4) ∉ {x : Fin 4 | ∃ i : Fin 2, altRank (R i) x ≤ 2} := by
    classical
    rintro ⟨i, hi⟩
    by_cases hi0 : i = 0
    · rw [hi0] at hi
      have hr : altRank (R 0) (3 : Fin 4) = 4 := by
        simpa [R] using altRank_ofLe_fin (3 : Fin 4)
      omega
    · have hi1 : i = 1 := Fin.ext (by omega)
      rw [hi1] at hi
      have hr : altRank (R 1) (3 : Fin 4) = 4 := by
        rw [altRank_eq_card_filter]
        have hall : (Finset.univ.filter fun y : Fin 4 ↦ R 1 y 3) = Finset.univ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, R,
            Fin.reduceEq, ite_false, WeakOrderPref.relabel_apply, WeakOrderPref.ofLe_apply]
          exact (Fin.le_last (σ12 y)).trans_eq (by decide : (3 : Fin 4) = σ12 3)
        rw [hall, Finset.card_univ, Fintype.card_fin]
      omega
  have hne : complementTwoProfileSDR (Fin 2) (by decide : 3 ≤ Fintype.card (Fin 4)) R ≠
      {x : Fin 4 | ∃ i : Fin 2, altRank (R i) x ≤ 2} := by
    intro h
    apply h3not
    rw [← h, hC5]
    trivial
  exact ⟨by decide, by decide, hnotTwo, hC5, h3not, hne⟩

/-- Counterexample showing why `R = topShiftProfile R x y` in the displayed rule `C₅` requires
`x ≠ y`: on `N = Fin 2`, `A = Fin 3` (`0 ≻ 1 ≻ 2`), both `R = topShiftProfile R 0 0` and
`R = topShiftProfile R 0 1` hold simultaneously, whereas
`({0} : Set (Fin 3))ᶜ ≠ ({0, 1} : Set (Fin 3))ᶜ`. -/
theorem topShiftProfile_diag_not_distinct_pair_finThree :
    let R : Fin 2 → WeakOrderPref (Fin 3) := fun _ ↦ WeakOrderPref.ofLe (Fin 3)
    R = topShiftProfile R 0 0 ∧
      R = topShiftProfile R 0 1 ∧
      ({0, 0} : Set (Fin 3))ᶜ ≠ ({0, 1} : Set (Fin 3))ᶜ := by
  intro R
  have h00 : R = topShiftProfile R 0 0 := by
    rw [eq_topShiftProfile_iff]
    intro z hz i
    fin_cases z
    · exact absurd (Set.mem_insert 0 {0}) hz
    · exact ⟨(WeakOrderPref.strict_ofLe_iff 0 1).mpr (by decide),
        (WeakOrderPref.strict_ofLe_iff 0 1).mpr (by decide)⟩
    · exact ⟨(WeakOrderPref.strict_ofLe_iff 0 2).mpr (by decide),
        (WeakOrderPref.strict_ofLe_iff 0 2).mpr (by decide)⟩
  have h01 := (complementTwoProfileSDR_ne_topTwoRanked_finThree).2.2.1
  refine ⟨h00, h01, fun h ↦ ?_⟩
  have hmem : (1 : Fin 3) ∈ ({0, 0} : Set (Fin 3))ᶜ := by decide
  rw [h] at hmem
  exact hmem (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))

end RuleC5Counterexamples

/-! ### Combined Independence Theorem -/

/-- Complete logical independence of `TC` (even weakened to `WTC`), `TA`, `TN`, `TM`, and `TR` in
the characterization of Condorcet-consistent social decision rules on any finite electorate `N`
and finite alternative set `A` with `2 ≤ Fintype.card N` and `3 ≤ Fintype.card A`. -/
theorem independence_of_axioms {N A : Type*} [Fintype N] [Fintype A]
    (hn : 2 ≤ Fintype.card N) (hm : 3 ≤ Fintype.card A) :
    (∃ C₁ : SocialDecisionRule N A,
      IsWeakTopConsistent C₁ ∧ IsTopAnonymous C₁ ∧ IsTopNeutral C₁ ∧ IsTopSymmetric C₁ ∧
        IsTopMonotone C₁ ∧ IsTopRational C₁ ∧ ¬ IsCondorcetConsistent C₁ ∧
        ¬ IsTopConsistent C₁) ∧
    (∃ C₂ : SocialDecisionRule N A,
      IsTopConsistent C₂ ∧ IsTopNeutral C₂ ∧ IsTopMonotone C₂ ∧ IsTopRational C₂ ∧
        ¬ IsCondorcetConsistent C₂ ∧ ¬ IsTopAnonymous C₂) ∧
    (∃ C₃ : SocialDecisionRule N A,
      IsTopConsistent C₃ ∧ IsTopAnonymous C₃ ∧ IsTopMonotone C₃ ∧ IsTopRational C₃ ∧
        ¬ IsCondorcetConsistent C₃ ∧ ¬ IsTopNeutral C₃) ∧
    (∃ C₄ : SocialDecisionRule N A,
      IsTopConsistent C₄ ∧ IsTopAnonymous C₄ ∧ IsTopNeutral C₄ ∧ IsTopSymmetric C₄ ∧
        IsTopRational C₄ ∧ ¬ IsCondorcetConsistent C₄ ∧ ¬ IsTopMonotone C₄) ∧
    (∃ C₅ : SocialDecisionRule N A,
      IsTopConsistent C₅ ∧ IsTopAnonymous C₅ ∧ IsTopNeutral C₅ ∧ IsTopSymmetric C₅ ∧
        IsTopMonotone C₅ ∧ ¬ IsCondorcetConsistent C₅ ∧ ¬ IsTopRational C₅) :=
  ⟨exists_sdr_drop_topConsistent hn hm,
    exists_sdr_drop_topAnonymous hn hm,
    exists_sdr_drop_topNeutral hn hm,
    exists_sdr_drop_topMonotone hn hm,
    exists_sdr_drop_topRational hn hm⟩

end Papers.arxiv_2111_14417
