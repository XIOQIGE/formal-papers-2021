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
public import Papers.arxiv_2111_14417.Characterization

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Condorcet Domain and Maskin Monotonicity

This module formalizes Section 5 of Aurelien Mekuko Yonta, Matias Núñez, Issofa Moyouwou, and
Nicolas Gabriel Andjiga, *An axiomatic derivation of Condorcet-consistent social decision rules*
(`arXiv:2111.14417v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_14417.IsCondorcetWinner.of_isMaskinShift`,
  `Papers.arxiv_2111_14417.isMaskinMonotoneOn_of_isCondorcetConsistentOn`: preservation of
  Condorcet winners under Maskin monotonic shifts and Maskin monotonicity of Condorcet-consistent
  social decision rules on the Condorcet domain `W_*^N` (Proposition 6).
- `Papers.arxiv_2111_14417.not_isMaskinMonotone_of_isCondorcetConsistent`,
  `Papers.arxiv_2111_14417.condorcetFallbackSDR_finThree_not_isMaskinMonotone`: failure of
  Maskin monotonicity for every Condorcet-consistent social decision rule on the unrestricted
  domain `W^N` when `|N| ≥ 3`, `|N| ≠ 4`, and `|A| ≥ 3` (Proposition 7).
- `Papers.arxiv_2111_14417.isTopConsistent_of_isWeakTopConsistent_of_isMaskinMonotone`,
  `Papers.arxiv_2111_14417.isTopConsistentOn_of_isWeakTopConsistentOn_of_isMaskinMonotoneOn`:
  derivation of top consistency (TC) from weak top consistency (WTC) and Maskin monotonicity (MM)
  on both the unrestricted domain and the Condorcet domain (Proposition 8).
- `topShiftCondorcetProfile_subset_pair_of_isTopMonotoneOn_of_isTopRationalOn` and
  `apply_topShiftCondorcetProfile_eq_of_eqOn_pair` (in `Papers.arxiv_2111_14417`),
  `Papers.arxiv_2111_14417.mem_of_isCondorcetWinner_of_axiomsOn`,
  `Papers.arxiv_2111_14417.isCondorcetConsistentOn_iff_tc`: Condorcet-domain counterparts of
  Propositions 3–5 and Theorem 1.
- `Papers.arxiv_2111_14417.isTopConsistentOn_iff_isWeakTopConsistentOn_and_isMaskinMonotoneOn`,
  `Papers.arxiv_2111_14417.isCondorcetConsistentOn_condorcetDomain_iff`: equivalence of TC with
  WTC and MM under TS, TM, and TR on `W_*^N`, and the five-axiom characterization of
  Condorcet-consistent rules on the Condorcet domain (Theorem 2).
- `Papers.arxiv_2111_14417.condorcetRestrictedSDR`,
  `Papers.arxiv_2111_14417.condorcetRestrictedSDR_finThree_axioms`: canonical
  Condorcet-consistent restricted social decision rule on `W_*^N` and concrete non-vacuity witness
  on `Fin 3`.

## Source correspondence

- Section 5 (`001_11_2021_Condorcet_Axiomatic_Derivation.tex` lines 975–1137):
  - Proposition 6 (`\label{[MM2]}`, lines 997–1036):
    `isMaskinMonotoneOn_of_isCondorcetConsistentOn`.
  - Proposition 7 (`\label{CC fails MM}`, lines 1042–1089):
    `not_isMaskinMonotone_of_isCondorcetConsistent`.
  - Proposition 8 (`\label{WTC+MM donne TC}`, lines 1091–1119):
    `isTopConsistent_of_isWeakTopConsistent_of_isMaskinMonotone`,
    `isTopConsistentOn_of_isWeakTopConsistentOn_of_isMaskinMonotoneOn`,
    `isTopConsistentOn_iff_isWeakTopConsistentOn_and_isMaskinMonotoneOn`.
  - Theorem 2 (lines 1121–1137): `isCondorcetConsistentOn_condorcetDomain_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_14417

open GameTheory

/-! ### Proposition 6: Maskin Monotonicity on the Condorcet Domain -/

/-- A Condorcet winner in profile `R` remains a Condorcet winner in any profile `Q` obtained by a
Maskin monotonic shift in its favor on a finite electorate. -/
theorem IsCondorcetWinner.of_isMaskinShift
    {N A : Type*} [Finite N] {R Q : N → WeakOrderPref A} {x : A}
    (hx : IsCondorcetWinner R x) (hM : IsMaskinShift R Q x) :
    IsCondorcetWinner Q x := by
  rw [isCondorcetWinner_iff] at hx ⊢
  intro y hyx
  have hm := hx y hyx
  have hp := strictPrefCount_mono_of_isMaskinShift hM y
  omega

/-- Every Condorcet-consistent restricted social decision rule on the Condorcet domain `W_*^N`
satisfies Maskin monotonicity. -/
theorem isMaskinMonotoneOn_of_isCondorcetConsistentOn
    {N A : Type*} [Finite N]
    {C : RestrictedSDR (condorcetDomain N A)}
    (hC : IsCondorcetConsistentOn C) :
    IsMaskinMonotoneOn C := by
  rw [isMaskinMonotoneOn_iff]
  intro x R Q hxCR hM
  have hCR : C R = condorcetWinners R.1 :=
    isCondorcetConsistentOn_iff.mp hC R (mem_condorcetDomain_iff.mp R.2)
  have hCQ : C Q = condorcetWinners Q.1 :=
    isCondorcetConsistentOn_iff.mp hC Q (mem_condorcetDomain_iff.mp Q.2)
  rw [hCR, mem_condorcetWinners_iff] at hxCR
  rw [hCQ, mem_condorcetWinners_iff]
  exact IsCondorcetWinner.of_isMaskinShift hxCR hM

/-! ### Proposition 7: Failure of Maskin Monotonicity on the Unrestricted Domain -/

section UnrestrictedFailure

/-- Preference `xyzl` placing `x` strictly first, `y` strictly second, `z` strictly third, and
ranking all remaining alternatives according to `l`. -/
private def threeTopPref {A : Type*} (x y z : A) (l : WeakOrderPref A) : WeakOrderPref A :=
  topShiftPref ({x} : Set A) (topShiftPref ({y} : Set A) (topShiftPref ({z} : Set A) l))

private theorem strict_threeTopPref_first {A : Type*} (x y z : A) (l : WeakOrderPref A)
    {v : A} (hv : v ≠ x) : (threeTopPref x y z l).Strict x v := by
  dsimp [threeTopPref]
  rw [topShiftPref_def]
  exact strict_lexSplitPref_of_mem_of_notMem _ _ (by simp) (by simp [hv])

private theorem strict_threeTopPref_second {A : Type*} {x y : A} (hxy : x ≠ y) (z : A)
    (l : WeakOrderPref A) {v : A} (hvx : v ≠ x) (hvy : v ≠ y) :
    (threeTopPref x y z l).Strict y v := by
  dsimp [threeTopPref]
  rw [topShiftPref_def, strict_lexSplitPref_of_notMem (by simp [hxy.symm]) (by simp [hvx]),
    topShiftPref_def]
  exact strict_lexSplitPref_of_mem_of_notMem _ _ (by simp) (by simp [hvy])

private theorem strict_threeTopPref_third {A : Type*} {x y z : A}
    (hxz : x ≠ z) (hyz : y ≠ z) (l : WeakOrderPref A)
    {v : A} (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) :
    (threeTopPref x y z l).Strict z v := by
  dsimp [threeTopPref]
  rw [topShiftPref_def, strict_lexSplitPref_of_notMem (by simp [hxz.symm]) (by simp [hvx]),
    topShiftPref_def, strict_lexSplitPref_of_notMem (by simp [hyz.symm]) (by simp [hvy]),
    topShiftPref_def]
  exact strict_lexSplitPref_of_mem_of_notMem _ _ (by simp) (by simp [hvz])

private theorem strict_threeTopPref_of_mem_of_notMem {A : Type*} {x y z : A}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (l : WeakOrderPref A)
    {u v : A} (hu : u ∈ ({x, y, z} : Set A)) (hv : v ∉ ({x, y, z} : Set A)) :
    (threeTopPref x y z l).Strict u v := by
  have hvx : v ≠ x := fun h ↦ hv (by simp [h])
  have hvy : v ≠ y := fun h ↦ hv (by simp [h])
  have hvz : v ≠ z := fun h ↦ hv (by simp [h])
  rcases Set.mem_insert_iff.mp hu with rfl | huyz
  · exact strict_threeTopPref_first u y z l hvx
  · rcases Set.mem_insert_iff.mp huyz with rfl | huz
    · exact strict_threeTopPref_second hxy z l hvx hvy
    · rw [Set.mem_singleton_iff.mp huz]
      exact strict_threeTopPref_third hxz hyz l hvx hvy hvz

private theorem threeTopPref_rel_of_notMem {A : Type*} (x y z : A) (l : WeakOrderPref A)
    {u v : A} (hu : u ∉ ({x, y, z} : Set A)) (hv : v ∉ ({x, y, z} : Set A)) :
    threeTopPref x y z l u v ↔ l u v := by
  have hux : u ∉ ({x} : Set A) := fun h ↦ hu (by simp [Set.mem_singleton_iff.mp h])
  have huy : u ∉ ({y} : Set A) := fun h ↦ hu (by simp [Set.mem_singleton_iff.mp h])
  have huz : u ∉ ({z} : Set A) := fun h ↦ hu (by simp [Set.mem_singleton_iff.mp h])
  have hvx : v ∉ ({x} : Set A) := fun h ↦ hv (by simp [Set.mem_singleton_iff.mp h])
  have hvy : v ∉ ({y} : Set A) := fun h ↦ hv (by simp [Set.mem_singleton_iff.mp h])
  have hvz : v ∉ ({z} : Set A) := fun h ↦ hv (by simp [Set.mem_singleton_iff.mp h])
  dsimp [threeTopPref]
  rw [topShiftPref_def, lexSplitPref_apply_of_notMem hux hvx,
    topShiftPref_def, lexSplitPref_apply_of_notMem huy hvy,
    topShiftPref_def, lexSplitPref_apply_of_notMem huz hvz]

/-- Maskin shift for an alternative `d ∉ {a, b, c}` when every voter in `R` ranks `{a, b, c}` in
the top three positions above `l` and `Q` assigns `threeTopPref a b c l` to all voters. -/
private theorem isMaskinShift_const_threeTopPref_of_notMem {N A : Type*}
    {a b c d : A} (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c)
    (hd : d ∉ ({a, b, c} : Set A)) (l : WeakOrderPref A)
    {R : N → WeakOrderPref A}
    (hR : ∀ i : N, ∃ x y z : A, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ({x, y, z} : Set A) = {a, b, c} ∧ R i = threeTopPref x y z l) :
    IsMaskinShift R (fun _ : N ↦ threeTopPref a b c l) d := by
  rw [isMaskinShift_iff]
  intro i v
  obtain ⟨x, y, z, hxy, hxz, hyz, hset, hRi⟩ := hR i
  rw [hRi]
  have hd_xyz : d ∉ ({x, y, z} : Set A) := by rwa [hset]
  by_cases hv : v ∈ ({a, b, c} : Set A)
  · have hv_xyz : v ∈ ({x, y, z} : Set A) := by rwa [hset]
    have hvd := strict_threeTopPref_of_mem_of_notMem hxy hxz hyz l hv_xyz hd_xyz
    exact ⟨fun hdv ↦ absurd hdv (WeakOrderPref.strict_asymm hvd),
      fun hdv ↦ absurd (WeakOrderPref.indiff_iff.mp hdv).1 (WeakOrderPref.strict_iff.mp hvd).2⟩
  · have hv_xyz : v ∉ ({x, y, z} : Set A) := by rwa [hset]
    have h1 := threeTopPref_rel_of_notMem x y z l hd_xyz hv_xyz
    have h2 := threeTopPref_rel_of_notMem x y z l hv_xyz hd_xyz
    have h3 := threeTopPref_rel_of_notMem a b c l hd hv
    have h4 := threeTopPref_rel_of_notMem a b c l hv hd
    refine ⟨fun hs ↦ ?_, fun hi ↦ h3.mpr (h1.mp (WeakOrderPref.indiff_iff.mp hi).1)⟩
    rw [WeakOrderPref.strict_iff] at hs ⊢
    exact ⟨h3.mpr (h1.mp hs.1), fun h ↦ hs.2 (h2.mpr (h4.mp h))⟩

/-- Reversing the first two alternatives `x` and `y` in `threeTopPref x y z l` (`xyzl → yxzl`)
is a Maskin monotonic shift in favor of the third alternative `z`. -/
private theorem isMaskinShift_threeTopPref_swap_first_two {N A : Type*}
    {x y z : A} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (l : WeakOrderPref A)
    {R Q : N → WeakOrderPref A}
    (hRQ : ∀ i : N, Q i = R i ∨
      (R i = threeTopPref x y z l ∧ Q i = threeTopPref y x z l)) :
    IsMaskinShift R Q z := by
  rw [isMaskinShift_iff]
  intro i v
  rcases hRQ i with hsame | ⟨hRi, hQi⟩
  · rw [hsame]
    exact ⟨id, fun h ↦ (WeakOrderPref.indiff_iff.mp h).1⟩
  · rw [hRi, hQi]
    by_cases hvx : v = x
    · subst hvx
      have hxz' := strict_threeTopPref_first v y z l hxz.symm
      exact ⟨fun h ↦ absurd h (WeakOrderPref.strict_asymm hxz'),
        fun h ↦ absurd (WeakOrderPref.indiff_iff.mp h).1 (WeakOrderPref.strict_iff.mp hxz').2⟩
    · by_cases hvy : v = y
      · subst hvy
        have hyz' := strict_threeTopPref_second hxy z l hxz.symm hyz.symm
        exact ⟨fun h ↦ absurd h (WeakOrderPref.strict_asymm hyz'),
          fun h ↦ absurd (WeakOrderPref.indiff_iff.mp h).1
            (WeakOrderPref.strict_iff.mp hyz').2⟩
      · by_cases hvz : v = z
        · subst hvz
          exact ⟨fun h ↦ absurd h (WeakOrderPref.strict_irrefl _ _),
            fun _ ↦ WeakOrderPref.refl _ _⟩
        · have hzv := strict_threeTopPref_third hyz hxz l hvy hvx hvz
          exact ⟨fun _ ↦ hzv, fun _ ↦ (WeakOrderPref.strict_iff.mp hzv).1⟩

/-- Four-block profile on `N` partitioning voters via `eN : N ≃ Fin n` into intervals of sizes
`k₁`, `k₂`, `k₃`, and `n - (k₁ + k₂ + k₃)`. -/
private def fourBlockProfile {N A : Type*} {n : ℕ} (eN : N ≃ Fin n) (k₁ k₂ k₃ : ℕ)
    (w₁ w₂ w₃ w₄ : WeakOrderPref A) (i : N) : WeakOrderPref A :=
  if (eN i).1 < k₁ then w₁
  else if (eN i).1 < k₁ + k₂ then w₂
  else if (eN i).1 < k₁ + k₂ + k₃ then w₃
  else w₄

private theorem card_filter_fin_interval {N : Type*} [Fintype N] {n : ℕ}
    (eN : N ≃ Fin n) {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun i : N ↦ a ≤ (eN i).1 ∧ (eN i).1 < b).card = b - a := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  have hcard : Nat.card (Fin (b - a)) = b - a := Nat.card_fin (b - a)
  rw [← hcard]
  refine Nat.card_congr ?_
  exact
    { toFun := fun i ↦
        ⟨(eN i.1).1 - a, by
          have := (Finset.mem_filter.mp i.2).2
          omega⟩
      invFun := fun t ↦
        ⟨eN.symm ⟨a + t.1, by omega⟩, by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [Equiv.apply_symm_apply]
          omega⟩
      left_inv := fun i ↦ by
        apply Subtype.ext
        apply eN.injective
        rw [Equiv.apply_symm_apply]
        ext
        dsimp
        have := (Finset.mem_filter.mp i.2).2.1
        omega
      right_inv := fun t ↦ by
        ext
        simp only [Equiv.apply_symm_apply]
        omega }

/-- Exact pairwise strict-preference count formula across `fourBlockProfile`. -/
private theorem strictPrefCount_fourBlockProfile {N A : Type*} [Finite N] {n : ℕ}
    (eN : N ≃ Fin n) {k₁ k₂ k₃ : ℕ} (hk : k₁ + k₂ + k₃ ≤ n)
    (w₁ w₂ w₃ w₄ : WeakOrderPref A) (x y : A)
    [Decidable (w₁.Strict x y)] [Decidable (w₂.Strict x y)]
    [Decidable (w₃.Strict x y)] [Decidable (w₄.Strict x y)] :
    strictPrefCount (fourBlockProfile eN k₁ k₂ k₃ w₁ w₂ w₃ w₄) x y =
      (if w₁.Strict x y then k₁ else 0) +
      (if w₂.Strict x y then k₂ else 0) +
      (if w₃.Strict x y then k₃ else 0) +
      (if w₄.Strict x y then n - (k₁ + k₂ + k₃) else 0) := by
  classical
  cases nonempty_fintype N
  let P := fourBlockProfile eN k₁ k₂ k₃ w₁ w₂ w₃ w₄
  let B₁ : Finset N := Finset.univ.filter fun i : N ↦ 0 ≤ (eN i).1 ∧ (eN i).1 < k₁
  let B₂ : Finset N := Finset.univ.filter fun i : N ↦ k₁ ≤ (eN i).1 ∧ (eN i).1 < k₁ + k₂
  let B₃ : Finset N :=
    Finset.univ.filter fun i : N ↦ k₁ + k₂ ≤ (eN i).1 ∧ (eN i).1 < k₁ + k₂ + k₃
  let B₄ : Finset N :=
    Finset.univ.filter fun i : N ↦ k₁ + k₂ + k₃ ≤ (eN i).1 ∧ (eN i).1 < n
  have hB₁_card : B₁.card = k₁ := by
    have h := card_filter_fin_interval eN (Nat.zero_le k₁) (by omega)
    change B₁.card = k₁ - 0 at h
    omega
  have hB₂_card : B₂.card = k₂ := by
    have h := card_filter_fin_interval eN (Nat.le_add_right k₁ k₂) (by omega)
    change B₂.card = k₁ + k₂ - k₁ at h
    omega
  have hB₃_card : B₃.card = k₃ := by
    have h := card_filter_fin_interval eN (Nat.le_add_right (k₁ + k₂) k₃) hk
    change B₃.card = k₁ + k₂ + k₃ - (k₁ + k₂) at h
    omega
  have hB₄_card : B₄.card = n - (k₁ + k₂ + k₃) :=
    card_filter_fin_interval eN hk le_rfl
  let S := Finset.univ.filter fun i : N ↦ (P i).Strict x y
  let S₁ := B₁.filter fun i : N ↦ (P i).Strict x y
  let S₂ := B₂.filter fun i : N ↦ (P i).Strict x y
  let S₃ := B₃.filter fun i : N ↦ (P i).Strict x y
  let S₄ := B₄.filter fun i : N ↦ (P i).Strict x y
  have hS_eq : S = (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) := by
    ext i
    simp only [S, S₁, S₂, S₃, S₄, B₁, B₂, B₃, B₄, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hi_lt : (eN i).1 < n := (eN i).2
    constructor
    · intro hs
      by_cases h1 : (eN i).1 < k₁
      · exact Or.inl (Or.inl ⟨⟨Nat.zero_le _, h1⟩, hs⟩)
      · by_cases h2 : (eN i).1 < k₁ + k₂
        · exact Or.inl (Or.inr ⟨⟨by omega, h2⟩, hs⟩)
        · by_cases h3 : (eN i).1 < k₁ + k₂ + k₃
          · exact Or.inr (Or.inl ⟨⟨by omega, h3⟩, hs⟩)
          · exact Or.inr (Or.inr ⟨⟨by omega, hi_lt⟩, hs⟩)
    · rintro ((⟨_, hs⟩ | ⟨_, hs⟩) | (⟨_, hs⟩ | ⟨_, hs⟩)) <;> exact hs
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).2
    omega
  have hdisj34 : Disjoint S₃ S₄ := by
    rw [Finset.disjoint_left]
    intro i hi3 hi4
    have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi3).1).2
    have h4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi4).1).2
    omega
  have hdisj1234 : Disjoint (S₁ ∪ S₂) (S₃ ∪ S₄) := by
    rw [Finset.disjoint_left]
    intro i hi12 hi34
    have hlt : (eN i).1 < k₁ + k₂ := by
      rcases Finset.mem_union.mp hi12 with hi1 | hi2
      · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2
        omega
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).2.2
    have hge : k₁ + k₂ ≤ (eN i).1 := by
      rcases Finset.mem_union.mp hi34 with hi3 | hi4
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi3).1).2.1
      · have h4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi4).1).2
        omega
    omega
  have hS₁ : S₁.card = if w₁.Strict x y then k₁ else 0 := by
    have hcongr : S₁ = B₁.filter fun _ ↦ w₁.Strict x y := by
      refine Finset.filter_congr fun i hi ↦ ?_
      have h1 := (Finset.mem_filter.mp hi).2.2
      simp [P, fourBlockProfile, h1]
    rw [hcongr]
    split_ifs with hw
    · rw [Finset.filter_true_of_mem (fun _ _ ↦ hw), hB₁_card]
    · simp [hw]
  have hS₂ : S₂.card = if w₂.Strict x y then k₂ else 0 := by
    have hcongr : S₂ = B₂.filter fun _ ↦ w₂.Strict x y := by
      refine Finset.filter_congr fun i hi ↦ ?_
      have h2 := (Finset.mem_filter.mp hi).2
      have hn1 : ¬ (eN i).1 < k₁ := by omega
      simp [P, fourBlockProfile, hn1, h2.2]
    rw [hcongr]
    split_ifs with hw
    · rw [Finset.filter_true_of_mem (fun _ _ ↦ hw), hB₂_card]
    · simp [hw]
  have hS₃ : S₃.card = if w₃.Strict x y then k₃ else 0 := by
    have hcongr : S₃ = B₃.filter fun _ ↦ w₃.Strict x y := by
      refine Finset.filter_congr fun i hi ↦ ?_
      have h3 := (Finset.mem_filter.mp hi).2
      have hn1 : ¬ (eN i).1 < k₁ := by omega
      have hn2 : ¬ (eN i).1 < k₁ + k₂ := by omega
      simp [P, fourBlockProfile, hn1, hn2, h3.2]
    rw [hcongr]
    split_ifs with hw
    · rw [Finset.filter_true_of_mem (fun _ _ ↦ hw), hB₃_card]
    · simp [hw]
  have hS₄ : S₄.card = if w₄.Strict x y then n - (k₁ + k₂ + k₃) else 0 := by
    have hcongr : S₄ = B₄.filter fun _ ↦ w₄.Strict x y := by
      refine Finset.filter_congr fun i hi ↦ ?_
      have h4 := (Finset.mem_filter.mp hi).2
      have hn1 : ¬ (eN i).1 < k₁ := by omega
      have hn2 : ¬ (eN i).1 < k₁ + k₂ := by omega
      have hn3 : ¬ (eN i).1 < k₁ + k₂ + k₃ := by omega
      simp [P, fourBlockProfile, hn1, hn2, hn3]
    rw [hcongr]
    split_ifs with hw
    · rw [Finset.filter_true_of_mem (fun _ _ ↦ hw), hB₄_card]
    · simp [hw]
  rw [strictPrefCount_eq_card_filter]
  change S.card = _
  rw [hS_eq, Finset.card_union_of_disjoint hdisj1234, Finset.card_union_of_disjoint hdisj12,
    Finset.card_union_of_disjoint hdisj34, hS₁, hS₂, hS₃, hS₄]
  split_ifs <;> omega

/-- Criterion for `condorcetWinners P = {w}` when `w` strictly beats `u` and `v` by majority and
is unanimously strictly preferred to every alternative outside `{w, u, v}`. -/
private theorem condorcetWinners_eq_singleton_of_three {N A : Type*} [Fintype N]
    (hn : 1 ≤ Fintype.card N) {P : N → WeakOrderPref A} {w u v : A}
    (hwu : w ≠ u) (hwv : w ≠ v)
    (htop : ∀ (i : N) {d : A}, d ∉ ({w, u, v} : Set A) → (P i).Strict w d)
    (hu : strictPrefCount P u w < strictPrefCount P w u)
    (hv : strictPrefCount P v w < strictPrefCount P w v) :
    condorcetWinners P = {w} := by
  ext z
  rw [mem_condorcetWinners_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    rw [isCondorcetWinner_iff] at hz
    by_cases hzw : z = w
    · exact hzw
    · exfalso
      by_cases hzu : z = u
      · subst hzu
        have := hz w hwu
        omega
      · by_cases hzv : z = v
        · subst hzv
          have := hz w hwv
          omega
        · have hznot : z ∉ ({w, u, v} : Set A) := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          have h1 : strictPrefCount P w z = Fintype.card N :=
            strictPrefCount_eq_card_of_forall fun i ↦ htop i hznot
          have h2 : strictPrefCount P z w = 0 :=
            strictPrefCount_eq_zero_of_forall_not fun i hzw' ↦
              WeakOrderPref.strict_asymm (htop i hznot) hzw'
          have hle := hz w (Ne.symm hzw)
          omega
  · rintro rfl
    rw [isCondorcetWinner_iff]
    intro y hyw
    by_cases hyu : y = u
    · subst hyu; omega
    · by_cases hyv : y = v
      · subst hyv; omega
      · have hynot : y ∉ ({z, u, v} : Set A) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        have h0 : strictPrefCount P y z = 0 :=
          strictPrefCount_eq_zero_of_forall_not fun i hyw' ↦
            WeakOrderPref.strict_asymm (htop i hynot) hyw'
        rw [h0]
        exact Nat.zero_le _

private theorem strict_fourBlockProfile_of_notMem {N A : Type*} {n : ℕ}
    (eN : N ≃ Fin n) (k₁ k₂ k₃ : ℕ) {w₁ w₂ w₃ w₄ : WeakOrderPref A}
    {S : Set A} {w : A}
    (h₁ : ∀ {d : A}, d ∉ S → w₁.Strict w d)
    (h₂ : ∀ {d : A}, d ∉ S → w₂.Strict w d)
    (h₃ : ∀ {d : A}, d ∉ S → w₃.Strict w d)
    (h₄ : ∀ {d : A}, d ∉ S → w₄.Strict w d)
    (i : N) {d : A} (hd : d ∉ S) :
    (fourBlockProfile eN k₁ k₂ k₃ w₁ w₂ w₃ w₄ i).Strict w d := by
  dsimp only [fourBlockProfile]
  split_ifs
  · exact h₁ hd
  · exact h₂ hd
  · exact h₃ hd
  · exact h₄ hd

/-- For `|N| ≥ 3`, `|N| ≠ 4`, and `|A| ≥ 3`, no Condorcet-consistent social decision rule on the
unrestricted domain `W^N` satisfies Maskin monotonicity. -/
theorem not_isMaskinMonotone_of_isCondorcetConsistent
    {N A : Type*} [Fintype N] [Fintype A]
    (hn : 3 ≤ Fintype.card N) (hn4 : Fintype.card N ≠ 4)
    (hm : 3 ≤ Fintype.card A)
    {C : SocialDecisionRule N A} (hC : IsCondorcetConsistent C) :
    ¬ IsMaskinMonotone C := by
  classical
  intro hMM
  let eN : N ≃ Fin (Fintype.card N) := Fintype.equivFin N
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let a : A := eA.symm ⟨0, by omega⟩
  let b : A := eA.symm ⟨1, by omega⟩
  let c : A := eA.symm ⟨2, by omega⟩
  have hab : a ≠ b := fun h ↦ by simpa [a, b] using congrArg eA h
  have hac : a ≠ c := fun h ↦ by simpa [a, c] using congrArg eA h
  have hbc : b ≠ c := fun h ↦ by simpa [b, c] using congrArg eA h
  let l : WeakOrderPref A :=
    ⟨fun x y ↦ eA x ≤ eA y, Order.isPreferenceRel_iff.mpr
      ⟨fun _ _ ↦ le_total _ _, fun _ _ _ hxy hyz ↦ le_trans hxy hyz⟩⟩
  let abc := threeTopPref a b c l
  let bca := threeTopPref b c a l
  let cab := threeTopPref c a b l
  let cba := threeTopPref c b a l
  let acb := threeTopPref a c b l
  let bac := threeTopPref b a c l
  have hset_bca : ({b, c, a} : Set A) = {a, b, c} := by ext t; simp; tauto
  have hset_cab : ({c, a, b} : Set A) = {a, b, c} := by ext t; simp; tauto
  have hset_cba : ({c, b, a} : Set A) = {a, b, c} := by ext t; simp; tauto
  have hset_acb : ({a, c, b} : Set A) = {a, b, c} := by ext t; simp; tauto
  have hset_bac : ({b, a, c} : Set A) = {a, b, c} := by ext t; simp; tauto
  have htop_abc : ∀ {w d : A}, w ∈ ({a, b, c} : Set A) → d ∉ ({a, b, c} : Set A) →
      abc.Strict w d :=
    fun hw hd ↦ strict_threeTopPref_of_mem_of_notMem hab hac hbc l hw hd
  have htop_bca : ∀ {w d : A}, w ∈ ({a, b, c} : Set A) → d ∉ ({a, b, c} : Set A) →
      bca.Strict w d := by
    intro w d hw hd
    rw [← hset_bca] at hw hd
    exact strict_threeTopPref_of_mem_of_notMem hbc hab.symm hac.symm l hw hd
  have htop_cab : ∀ {w d : A}, w ∈ ({a, b, c} : Set A) → d ∉ ({a, b, c} : Set A) →
      cab.Strict w d := by
    intro w d hw hd
    rw [← hset_cab] at hw hd
    exact strict_threeTopPref_of_mem_of_notMem hac.symm hbc.symm hab l hw hd
  have htop_cba : ∀ {w d : A}, w ∈ ({a, b, c} : Set A) → d ∉ ({a, b, c} : Set A) →
      cba.Strict w d := by
    intro w d hw hd
    rw [← hset_cba] at hw hd
    exact strict_threeTopPref_of_mem_of_notMem hbc.symm hac.symm hab.symm l hw hd
  have htop_acb : ∀ {w d : A}, w ∈ ({a, b, c} : Set A) → d ∉ ({a, b, c} : Set A) →
      acb.Strict w d := by
    intro w d hw hd
    rw [← hset_acb] at hw hd
    exact strict_threeTopPref_of_mem_of_notMem hac hab hbc.symm l hw hd
  have htop_bac : ∀ {w d : A}, w ∈ ({a, b, c} : Set A) → d ∉ ({a, b, c} : Set A) →
      bac.Strict w d := by
    intro w d hw hd
    rw [← hset_bac] at hw hd
    exact strict_threeTopPref_of_mem_of_notMem hab.symm hbc hac l hw hd
  -- Choose voter block sizes `(k₁, k₂, k₃)` according to `Fintype.card N % 3`
  have hex_blocks : ∃ k₁ k₂ k₃ : ℕ,
      k₁ + k₂ + k₃ ≤ Fintype.card N ∧
      Fintype.card N < 2 * (k₂ + k₃ + (Fintype.card N - (k₁ + k₂ + k₃))) ∧
      Fintype.card N < 2 * (k₁ + k₃) ∧
      Fintype.card N < 2 * (k₁ + k₂) := by
    let p := Fintype.card N / 3
    let r := Fintype.card N % 3
    have hdiv : 3 * p + r = Fintype.card N := Nat.div_add_mod (Fintype.card N) 3
    have hr : r < 3 := Nat.mod_lt (Fintype.card N) (by omega)
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr0 | hr1 | hr2
    · exact ⟨p, p, p, by omega, by omega, by omega, by omega⟩
    · exact ⟨p + 1, p, p, by omega, by omega, by omega, by omega⟩
    · exact ⟨p + 1, p, p, by omega, by omega, by omega, by omega⟩
  obtain ⟨k₁, k₂, k₃, hk, hmaj_a, hmaj_b, hmaj_c⟩ := hex_blocks
  let R : N → WeakOrderPref A := fourBlockProfile eN k₁ k₂ k₃ abc bca cab cba
  -- Step 1: `C R ⊆ {a, b, c}`
  have hCR_sub : C R ⊆ ({a, b, c} : Set A) := by
    intro d hdCR
    by_contra hd_not
    let Qd : N → WeakOrderPref A := fun _ ↦ abc
    have hR_perm : ∀ i : N, ∃ x y z : A, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ({x, y, z} : Set A) = {a, b, c} ∧ R i = threeTopPref x y z l := by
      intro i
      dsimp only [R, fourBlockProfile]
      split_ifs
      · exact ⟨a, b, c, hab, hac, hbc, rfl, rfl⟩
      · exact ⟨b, c, a, hbc, hab.symm, hac.symm, hset_bca, rfl⟩
      · exact ⟨c, a, b, hac.symm, hbc.symm, hab, hset_cab, rfl⟩
      · exact ⟨c, b, a, hbc.symm, hac.symm, hab.symm, hset_cba, rfl⟩
    have hShift_d : IsMaskinShift R Qd d :=
      isMaskinShift_const_threeTopPref_of_notMem hab hac hbc hd_not l hR_perm
    have hdQd : d ∈ C Qd := isMaskinMonotone_iff.mp hMM d R Qd hdCR hShift_d
    have hCW_Qd : condorcetWinners Qd = {a} := by
      refine condorcetWinners_eq_singleton_of_three (by omega) hab hac
        (fun _ {_} ht ↦ htop_abc (by simp) ht) ?_ ?_
      · have h1 : strictPrefCount Qd a b = Fintype.card N :=
          strictPrefCount_eq_card_of_forall fun _ ↦ strict_threeTopPref_first a b c l hab.symm
        have h2 : strictPrefCount Qd b a = 0 :=
          strictPrefCount_eq_zero_of_forall_not fun _ h ↦
            WeakOrderPref.strict_asymm (strict_threeTopPref_first a b c l hab.symm) h
        omega
      · have h1 : strictPrefCount Qd a c = Fintype.card N :=
          strictPrefCount_eq_card_of_forall fun _ ↦ strict_threeTopPref_first a b c l hac.symm
        have h2 : strictPrefCount Qd c a = 0 :=
          strictPrefCount_eq_zero_of_forall_not fun _ h ↦
            WeakOrderPref.strict_asymm (strict_threeTopPref_first a b c l hac.symm) h
        omega
    have hCQd : C Qd = {a} := by
      rw [GameTheory.isCondorcetConsistent_iff.mp hC Qd (by rw [hCW_Qd]; simp), hCW_Qd]
    rw [hCQd, Set.mem_singleton_iff] at hdQd
    exact hd_not (by simp [hdQd])
  obtain ⟨w, hwCR⟩ := C.apply_nonempty R
  rcases Set.mem_insert_iff.mp (hCR_sub hwCR) with rfl | hwbc
  · -- Case `a ∈ C R`: switch `bca` block to `cba`, making `c` the unique Condorcet winner
    let Qa : N → WeakOrderPref A := fourBlockProfile eN k₁ k₂ k₃ abc cba cab cba
    have hShift_a : IsMaskinShift R Qa a := by
      refine isMaskinShift_threeTopPref_swap_first_two hbc hab.symm hac.symm l (fun i ↦ ?_)
      dsimp only [R, Qa, fourBlockProfile]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
    have haQa : a ∈ C Qa := isMaskinMonotone_iff.mp hMM a R Qa hwCR hShift_a
    have hCW_Qa : condorcetWinners Qa = {c} := by
      refine condorcetWinners_eq_singleton_of_three (by omega) hac.symm hbc.symm
        (fun i {d} hd ↦ ?_) ?_ ?_
      · rw [hset_cab] at hd
        exact strict_fourBlockProfile_of_notMem eN k₁ k₂ k₃
          (htop_abc (by simp)) (htop_cba (by simp)) (htop_cab (by simp)) (htop_cba (by simp))
          i hd
      · have hca := strictPrefCount_fourBlockProfile eN hk abc cba cab cba c a
        have hac_cnt := strictPrefCount_fourBlockProfile eN hk abc cba cab cba a c
        have h4 : abc.Strict a c := strict_threeTopPref_first a b c l hac.symm
        have h2 : cba.Strict c a := strict_threeTopPref_first c b a l hac
        have h3 : cab.Strict c a := strict_threeTopPref_first c a b l hac
        have h1 : ¬ abc.Strict c a := WeakOrderPref.strict_asymm h4
        have h5 : ¬ cba.Strict a c := WeakOrderPref.strict_asymm h2
        have h6 : ¬ cab.Strict a c := WeakOrderPref.strict_asymm h3
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte] at hca hac_cnt
        dsimp only [Qa]
        omega
      · have hcb := strictPrefCount_fourBlockProfile eN hk abc cba cab cba c b
        have hbc_cnt := strictPrefCount_fourBlockProfile eN hk abc cba cab cba b c
        have h4 : abc.Strict b c := strict_threeTopPref_second hab c l hac.symm hbc.symm
        have h2 : cba.Strict c b := strict_threeTopPref_first c b a l hbc
        have h3 : cab.Strict c b := strict_threeTopPref_first c a b l hbc
        have h1 : ¬ abc.Strict c b := WeakOrderPref.strict_asymm h4
        have h5 : ¬ cba.Strict b c := WeakOrderPref.strict_asymm h2
        have h6 : ¬ cab.Strict b c := WeakOrderPref.strict_asymm h3
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte] at hcb hbc_cnt
        dsimp only [Qa]
        omega
    have hCQa : C Qa = {c} := by
      rw [GameTheory.isCondorcetConsistent_iff.mp hC Qa (by rw [hCW_Qa]; simp), hCW_Qa]
    rw [hCQa, Set.mem_singleton_iff] at haQa
    exact hac haQa
  · rcases Set.mem_insert_iff.mp hwbc with rfl | hwc
    · -- Case `b ∈ C R`: switch `cab` block to `acb`, making `a` the unique Condorcet winner
      let Qb : N → WeakOrderPref A := fourBlockProfile eN k₁ k₂ k₃ abc bca acb cba
      have hShift_b : IsMaskinShift R Qb b := by
        refine isMaskinShift_threeTopPref_swap_first_two hac.symm hbc.symm hab l (fun i ↦ ?_)
        dsimp only [R, Qb, fourBlockProfile]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl rfl
      have hbQb : b ∈ C Qb := isMaskinMonotone_iff.mp hMM b R Qb hwCR hShift_b
      have hCW_Qb : condorcetWinners Qb = {a} := by
        refine condorcetWinners_eq_singleton_of_three (by omega) hab hac
          (fun i {d} hd ↦ strict_fourBlockProfile_of_notMem eN k₁ k₂ k₃
            (htop_abc (by simp)) (htop_bca (by simp)) (htop_acb (by simp)) (htop_cba (by simp))
            i hd) ?_ ?_
        · have hab_cnt := strictPrefCount_fourBlockProfile eN hk abc bca acb cba a b
          have hba_cnt := strictPrefCount_fourBlockProfile eN hk abc bca acb cba b a
          have h1 : abc.Strict a b := strict_threeTopPref_first a b c l hab.symm
          have h2 : bca.Strict b a := strict_threeTopPref_first b c a l hab
          have h3 : acb.Strict a b := strict_threeTopPref_first a c b l hab.symm
          have h4 : cba.Strict b a := strict_threeTopPref_second hbc.symm a l hac hab
          have h5 : ¬ bca.Strict a b := WeakOrderPref.strict_asymm h2
          have h6 : ¬ cba.Strict a b := WeakOrderPref.strict_asymm h4
          have h7 : ¬ abc.Strict b a := WeakOrderPref.strict_asymm h1
          have h8 : ¬ acb.Strict b a := WeakOrderPref.strict_asymm h3
          simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte] at hab_cnt hba_cnt
          dsimp only [Qb]
          omega
        · have hac_cnt := strictPrefCount_fourBlockProfile eN hk abc bca acb cba a c
          have hca_cnt := strictPrefCount_fourBlockProfile eN hk abc bca acb cba c a
          have h1 : abc.Strict a c := strict_threeTopPref_first a b c l hac.symm
          have h2 : bca.Strict c a := strict_threeTopPref_second hbc a l hab hac
          have h3 : acb.Strict a c := strict_threeTopPref_first a c b l hac.symm
          have h4 : cba.Strict c a := strict_threeTopPref_first c b a l hac
          have h5 : ¬ bca.Strict a c := WeakOrderPref.strict_asymm h2
          have h6 : ¬ cba.Strict a c := WeakOrderPref.strict_asymm h4
          have h7 : ¬ abc.Strict c a := WeakOrderPref.strict_asymm h1
          have h8 : ¬ acb.Strict c a := WeakOrderPref.strict_asymm h3
          simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte] at hac_cnt hca_cnt
          dsimp only [Qb]
          omega
      have hCQb : C Qb = {a} := by
        rw [GameTheory.isCondorcetConsistent_iff.mp hC Qb (by rw [hCW_Qb]; simp), hCW_Qb]
      rw [hCQb, Set.mem_singleton_iff] at hbQb
      exact hab.symm hbQb
    · -- Case `c ∈ C R`: switch `abc` block to `bac`, making `b` the unique Condorcet winner
      rw [Set.mem_singleton_iff.mp hwc] at hwCR
      let Qc : N → WeakOrderPref A := fourBlockProfile eN k₁ k₂ k₃ bac bca cab cba
      have hShift_c : IsMaskinShift R Qc c := by
        refine isMaskinShift_threeTopPref_swap_first_two hab hac hbc l (fun i ↦ ?_)
        dsimp only [R, Qc, fourBlockProfile]
        split_ifs
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
      have hcQc : c ∈ C Qc := isMaskinMonotone_iff.mp hMM c R Qc hwCR hShift_c
      have hCW_Qc : condorcetWinners Qc = {b} := by
        refine condorcetWinners_eq_singleton_of_three (by omega) hab.symm hbc
          (fun i {d} hd ↦ ?_) ?_ ?_
        · rw [hset_bac] at hd
          exact strict_fourBlockProfile_of_notMem eN k₁ k₂ k₃
            (htop_bac (by simp)) (htop_bca (by simp)) (htop_cab (by simp)) (htop_cba (by simp))
            i hd
        · have hba_cnt := strictPrefCount_fourBlockProfile eN hk bac bca cab cba b a
          have hab_cnt := strictPrefCount_fourBlockProfile eN hk bac bca cab cba a b
          have h1 : bac.Strict b a := strict_threeTopPref_first b a c l hab
          have h2 : bca.Strict b a := strict_threeTopPref_first b c a l hab
          have h3 : cab.Strict a b := strict_threeTopPref_second hac.symm b l hbc hab.symm
          have h4 : cba.Strict b a := strict_threeTopPref_second hbc.symm a l hac hab
          have h5 : ¬ cab.Strict b a := WeakOrderPref.strict_asymm h3
          have h6 : ¬ bac.Strict a b := WeakOrderPref.strict_asymm h1
          have h7 : ¬ bca.Strict a b := WeakOrderPref.strict_asymm h2
          have h8 : ¬ cba.Strict a b := WeakOrderPref.strict_asymm h4
          simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte] at hba_cnt hab_cnt
          dsimp only [Qc]
          omega
        · have hbc_cnt := strictPrefCount_fourBlockProfile eN hk bac bca cab cba b c
          have hcb_cnt := strictPrefCount_fourBlockProfile eN hk bac bca cab cba c b
          have h1 : bac.Strict b c := strict_threeTopPref_first b a c l hbc.symm
          have h2 : bca.Strict b c := strict_threeTopPref_first b c a l hbc.symm
          have h3 : cab.Strict c b := strict_threeTopPref_first c a b l hbc
          have h4 : cba.Strict c b := strict_threeTopPref_first c b a l hbc
          have h5 : ¬ cab.Strict b c := WeakOrderPref.strict_asymm h3
          have h6 : ¬ cba.Strict b c := WeakOrderPref.strict_asymm h4
          have h7 : ¬ bac.Strict c b := WeakOrderPref.strict_asymm h1
          have h8 : ¬ bca.Strict c b := WeakOrderPref.strict_asymm h2
          simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte] at hbc_cnt hcb_cnt
          dsimp only [Qc]
          omega
      have hCQc : C Qc = {b} := by
        rw [GameTheory.isCondorcetConsistent_iff.mp hC Qc (by rw [hCW_Qc]; simp), hCW_Qc]
      rw [hCQc, Set.mem_singleton_iff] at hcQc
      exact hbc.symm hcQc

/-- Concrete non-vacuity witness on three voters and three alternatives:
`condorcetFallbackSDR (Fin 3) (Fin 3)` is Condorcet-consistent on the unrestricted domain yet
fails Maskin monotonicity. -/
theorem condorcetFallbackSDR_finThree_not_isMaskinMonotone :
    IsCondorcetConsistent (condorcetFallbackSDR (Fin 3) (Fin 3)) ∧
      ¬ IsMaskinMonotone (condorcetFallbackSDR (Fin 3) (Fin 3)) := by
  have hCC := isCondorcetConsistent_condorcetFallbackSDR (Fin 3) (Fin 3)
  exact ⟨hCC, not_isMaskinMonotone_of_isCondorcetConsistent
    (by decide) (by decide) (by decide) hCC⟩

end UnrestrictedFailure

/-! ### Proposition 8: Weak Top Consistency and Maskin Monotonicity Imply Top Consistency -/

/-- Any unrestricted social decision rule satisfying weak top consistency (WTC) and Maskin
monotonicity (MM) also satisfies top consistency (TC). -/
theorem isTopConsistent_of_isWeakTopConsistent_of_isMaskinMonotone
    {N A : Type*} {C : SocialDecisionRule N A}
    (hWTC : IsWeakTopConsistent C) (hMM : IsMaskinMonotone C) :
    IsTopConsistent C := by
  rw [isTopConsistent_iff]
  intro R _
  by_contra hne
  have hsub : niceSet C R ⊆ C R := isWeakTopConsistent_iff.mp hWTC R
  have hnot_sub : ¬ C R ⊆ niceSet C R := fun h ↦ hne (Set.Subset.antisymm h hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨x, hxCR, hxnot_nice⟩ := hnot_sub
  rw [mem_niceSet_iff] at hxnot_nice
  push Not at hxnot_nice
  obtain ⟨y, hyx, hxnot_top⟩ := hxnot_nice
  exact hxnot_top (isMaskinMonotone_iff.mp hMM x R (topShiftProfile R x y) hxCR
    (isMaskinShift_topShiftProfile_left R x y))

/-- Any restricted social decision rule on the Condorcet domain `W_*^N` satisfying weak top
consistency and Maskin monotonicity also satisfies top consistency. -/
theorem isTopConsistentOn_of_isWeakTopConsistentOn_of_isMaskinMonotoneOn
    {N A : Type*} [Finite N] [Nonempty N]
    {C : RestrictedSDR (condorcetDomain N A)}
    (hWTC : IsWeakTopConsistentOn C) (hMM : IsMaskinMonotoneOn C) :
    IsTopConsistentOn C := by
  rw [isTopConsistentOn_iff]
  intro R _
  by_contra hne
  have hsub : niceSetOn C R ⊆ C R := isWeakTopConsistentOn_iff.mp hWTC R
  have hnot_sub : ¬ C R ⊆ niceSetOn C R := fun h ↦ hne (Set.Subset.antisymm h hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨x, hxCR, hxnot_nice⟩ := hnot_sub
  rw [mem_niceSetOn_iff] at hxnot_nice
  push Not at hxnot_nice
  obtain ⟨y, hxy, hxnot_top⟩ := hxnot_nice
  have hShift : IsMaskinShift R.1 (topShiftCondorcetProfile R.1 hxy).1 x := by
    rw [coe_topShiftCondorcetProfile]
    exact isMaskinShift_topShiftProfile_left R.1 x y
  exact hxnot_top (isMaskinMonotoneOn_iff.mp hMM x R (topShiftCondorcetProfile R.1 hxy)
    hxCR hShift)

/-! ### Condorcet-Domain Characterization and Theorem 2 -/

section CondorcetDomainCharacterization

private theorem topShiftCondorcetProfile_comm {N A : Type*} [Finite N] [Nonempty N]
    (R : N → WeakOrderPref A) {x y : A} (hxy : x ≠ y) :
    topShiftCondorcetProfile R hxy = topShiftCondorcetProfile R hxy.symm := by
  apply Subtype.ext
  rw [coe_topShiftCondorcetProfile, coe_topShiftCondorcetProfile]
  exact topShiftProfile_comm R x y

private theorem topShiftCondorcetProfile_idem {N A : Type*} [Finite N] [Nonempty N]
    (R : N → WeakOrderPref A) {x y : A} (hxy : x ≠ y) :
    topShiftCondorcetProfile (topShiftProfile R x y) hxy =
      topShiftCondorcetProfile R hxy := by
  apply Subtype.ext
  rw [coe_topShiftCondorcetProfile, coe_topShiftCondorcetProfile]
  exact topShiftProfile_idem R x y

/-- Auxiliary Condorcet-domain profile construction: given `R, Q` agreeing on `{x, y}` (`x ≠ y`)
and `z ∉ {x, y}`, produces `H : condorcetDomain N A` satisfying `H^{{x, y}} = R^{{x, y}}` and
`H ⊳^{x, z} Q^{{x, y}}`. -/
private theorem exists_condorcetDomain_additionalSupport_topShiftProfile
    {N A : Type*} [Finite N] [Nonempty N] [Finite A]
    (R Q : N → WeakOrderPref A) {x y z : A} (hxy : x ≠ y)
    (hz : z ∉ ({x, y} : Set A))
    (hEq : ∀ i : N, ∀ a ∈ ({x, y} : Set A), ∀ b ∈ ({x, y} : Set A),
      R i a b ↔ Q i a b) :
    ∃ H : condorcetDomain N A,
      topShiftProfile H.1 x y = topShiftProfile R x y ∧
      IsAdditionalSupport H.1 (topShiftProfile Q x y) x z := by
  classical
  cases nonempty_fintype N
  obtain ⟨i₀⟩ := ‹Nonempty N›
  let H_raw : N → WeakOrderPref A := fun i ↦
    if i = i₀ then bottomShiftPref ({x, y} : Set A) (R i)
    else topShiftPref ({x, y} : Set A) (R i)
  have hH_pair : ∀ (i : N) {a b : A}, a ∈ ({x, y} : Set A) → b ∈ ({x, y} : Set A) →
      (H_raw i a b ↔ R i a b) := by
    intro i a b ha hb
    dsimp only [H_raw]
    split_ifs
    · rw [bottomShiftPref_def]
      exact lexSplitPref_apply_of_notMem (by simp [ha]) (by simp [hb])
    · rw [topShiftPref_def]
      exact lexSplitPref_apply_of_mem ha hb
  have hH_top : topShiftProfile H_raw x y = topShiftProfile R x y := by
    funext i
    rw [topShiftProfile_apply, topShiftProfile_apply]
    dsimp only [H_raw]
    split_ifs
    · exact topShiftPref_bottomShiftPref ({x, y} : Set A) (R i)
    · exact topShiftPref_idem ({x, y} : Set A) (R i)
  have hH_dom : H_raw ∈ condorcetDomain N A := by
    rw [mem_condorcetDomain_iff]
    have hcard_pos : 1 ≤ Fintype.card N := Fintype.card_pos
    rcases (by omega : Fintype.card N = 1 ∨ 2 ≤ Fintype.card N) with hcard1 | hcard2
    · have hall_eq : ∀ i : N, i = i₀ :=
        fun i ↦ Fintype.card_le_one_iff.mp (by omega) i i₀
      have hne_univ : (Set.univ : Set A).Nonempty := ⟨x, trivial⟩
      obtain ⟨w, hw_mem⟩ := (H_raw i₀).topSet_nonempty Set.finite_univ hne_univ
      have hw : ∀ y ∈ Set.univ, H_raw i₀ w y := (WeakOrderPref.mem_topSet_iff.mp hw_mem).2
      refine ⟨w, mem_condorcetWinners_iff.mpr (isCondorcetWinner_iff.mpr fun t _ ↦ ?_)⟩
      have h0 : strictPrefCount H_raw t w = 0 := by
        refine strictPrefCount_eq_zero_of_forall_not fun i htw ↦ ?_
        rw [hall_eq i] at htw
        exact (WeakOrderPref.strict_iff.mp htw).2 (hw t trivial)
      rw [h0]
      exact Nat.zero_le _
    · obtain ⟨w, hw⟩ := condorcetWinners_topShiftProfile_nonempty R hxy
      have hw_pair : w ∈ ({x, y} : Set A) := condorcetWinners_topShiftProfile_subset_pair R hw
      refine ⟨w, mem_condorcetWinners_iff.mpr (isCondorcetWinner_iff.mpr fun t htw ↦ ?_)⟩
      by_cases ht : t ∈ ({x, y} : Set A)
      · have hcnt1 : strictPrefCount H_raw t w =
            strictPrefCount (topShiftProfile R x y) t w := by
          rw [strictPrefCount_def, strictPrefCount_def]
          refine Nat.card_congr ?_
          have hiff (i : N) : (H_raw i).Strict t w ↔ (topShiftProfile R x y i).Strict t w := by
            rw [WeakOrderPref.strict_iff, hH_pair i ht hw_pair, hH_pair i hw_pair ht,
              topShiftProfile_strict_pair R x y i ht hw_pair, WeakOrderPref.strict_iff]
          exact
            { toFun := fun i ↦ ⟨i.1, (hiff i.1).mp i.2⟩
              invFun := fun i ↦ ⟨i.1, (hiff i.1).mpr i.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        have hcnt2 : strictPrefCount H_raw w t =
            strictPrefCount (topShiftProfile R x y) w t := by
          rw [strictPrefCount_def, strictPrefCount_def]
          refine Nat.card_congr ?_
          have hiff (i : N) : (H_raw i).Strict w t ↔ (topShiftProfile R x y i).Strict w t := by
            rw [WeakOrderPref.strict_iff, hH_pair i hw_pair ht, hH_pair i ht hw_pair,
              topShiftProfile_strict_pair R x y i hw_pair ht, WeakOrderPref.strict_iff]
          exact
            { toFun := fun i ↦ ⟨i.1, (hiff i.1).mp i.2⟩
              invFun := fun i ↦ ⟨i.1, (hiff i.1).mpr i.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [hcnt1, hcnt2]
        exact isCondorcetWinner_iff.mp (mem_condorcetWinners_iff.mp hw) t htw
      · have htw_iff : ∀ i : N, (H_raw i).Strict t w ↔ i = i₀ := by
          intro i
          dsimp only [H_raw]
          split_ifs with hi
          · refine iff_of_true ?_ hi
            rw [bottomShiftPref_def]
            exact strict_lexSplitPref_of_mem_of_notMem _ _ ht (by simp [hw_pair])
          · refine iff_of_false ?_ hi
            rw [topShiftPref_def]
            exact WeakOrderPref.strict_asymm
              (strict_lexSplitPref_of_mem_of_notMem _ _ hw_pair ht)
        have hwt_iff : ∀ i : N, (H_raw i).Strict w t ↔ i ≠ i₀ := by
          intro i
          dsimp only [H_raw]
          split_ifs with hi
          · refine iff_of_false ?_ (not_not.mpr hi)
            rw [bottomShiftPref_def]
            exact WeakOrderPref.strict_asymm
              (strict_lexSplitPref_of_mem_of_notMem _ _ ht (by simp [hw_pair]))
          · refine iff_of_true ?_ hi
            rw [topShiftPref_def]
            exact strict_lexSplitPref_of_mem_of_notMem _ _ hw_pair ht
        have hcnt_tw : strictPrefCount H_raw t w = 1 := by
          rw [strictPrefCount_eq_card_filter]
          have hset : (Finset.univ.filter fun i : N ↦ (H_raw i).Strict t w) = {i₀} := by
            ext i
            simp [htw_iff i]
          rw [hset, Finset.card_singleton]
        have hcnt_wt : strictPrefCount H_raw w t = Fintype.card N - 1 := by
          rw [strictPrefCount_eq_card_filter]
          have hset : (Finset.univ.filter fun i : N ↦ (H_raw i).Strict w t) =
              Finset.univ.erase i₀ := by
            ext i
            simp [hwt_iff i]
          rw [hset, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
        omega
  have hAdd : IsAdditionalSupport H_raw (topShiftProfile Q x y) x z := by
    rw [isAdditionalSupport_iff]
    have hx : x ∈ ({x, y} : Set A) := by simp
    refine ⟨isMaskinShift_iff.mpr fun i u ↦ ?_, i₀, ?_,
      topShiftProfile_strict_of_mem_of_notMem Q x y i₀ hx hz⟩
    · by_cases hu : u ∈ ({x, y} : Set A)
      · have hQ_xu := topShiftProfile_rel_pair Q x y i hx hu
        have hQ_ux := topShiftProfile_rel_pair Q x y i hu hx
        refine ⟨fun hs ↦ ?_, fun hi ↦ ?_⟩
        · rw [WeakOrderPref.strict_iff] at hs ⊢
          exact ⟨hQ_xu.mpr ((hEq i x hx u hu).mp ((hH_pair i hx hu).mp hs.1)),
            fun h ↦ hs.2 ((hH_pair i hu hx).mpr ((hEq i u hu x hx).mpr (hQ_ux.mp h)))⟩
        · rw [WeakOrderPref.indiff_iff] at hi
          exact hQ_xu.mpr ((hEq i x hx u hu).mp ((hH_pair i hx hu).mp hi.1))
      · have htop := topShiftProfile_strict_of_mem_of_notMem Q x y i hx hu
        exact ⟨fun _ ↦ htop, fun _ ↦ (WeakOrderPref.strict_iff.mp htop).1⟩
    · dsimp only [H_raw]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, bottomShiftPref_def]
      exact (WeakOrderPref.strict_iff.mp
        (strict_lexSplitPref_of_mem_of_notMem _ _ hz (by simp [hx]))).1
  exact ⟨⟨H_raw, hH_dom⟩, hH_top, hAdd⟩

/-- Under top monotonicity and top rationality on the Condorcet domain `W_*^N`,
`C(R^{{x, y}}) ⊆ {x, y}` for all distinct alternatives `x ≠ y`. -/
theorem topShiftCondorcetProfile_subset_pair_of_isTopMonotoneOn_of_isTopRationalOn
    {N A : Type*} [Finite N] [Nonempty N] [Finite A]
    {C : RestrictedSDR (condorcetDomain N A)}
    (hTM : IsTopMonotoneOn C) (hTR : IsTopRationalOn C)
    (R : N → WeakOrderPref A) {x y : A} (hxy : x ≠ y) :
    C (topShiftCondorcetProfile R hxy) ⊆ {x, y} := by
  have hleft : ∀ {u v : A} (huv : u ≠ v), u ∈ C (topShiftCondorcetProfile R huv) →
      C (topShiftCondorcetProfile R huv) ⊆ {u, v} := by
    intro u v huv hu z hzC
    by_contra hznot
    have hzu : z ≠ u := fun h ↦ hznot (by simp [h])
    obtain ⟨H, hH_top, hAdd⟩ :=
      exists_condorcetDomain_additionalSupport_topShiftProfile R R huv hznot
        (fun _ _ _ _ _ ↦ Iff.rfl)
    have hH_eq : topShiftCondorcetProfile H.1 huv = topShiftCondorcetProfile R huv := by
      apply Subtype.ext
      rw [coe_topShiftCondorcetProfile, coe_topShiftCondorcetProfile]
      exact hH_top
    have huH : u ∈ C (topShiftCondorcetProfile H.1 huv) := by rwa [hH_eq]
    have hAdd' : IsAdditionalSupport H.1 (topShiftCondorcetProfile R huv).1 u z := by
      rwa [coe_topShiftCondorcetProfile]
    have hnot := (isTopMonotoneOn_iff.mp hTM H (topShiftCondorcetProfile R huv)
      huv z hzu huH hAdd').2
    rw [coe_topShiftCondorcetProfile, topShiftCondorcetProfile_idem] at hnot
    exact hnot hzC
  have hTR_R : (C (topShiftCondorcetProfile R hxy) ∩ {x, y}).Nonempty := by
    have h := isTopRationalOn_iff.mp hTR (topShiftCondorcetProfile R hxy) hxy
    rwa [coe_topShiftCondorcetProfile, topShiftCondorcetProfile_idem] at h
  obtain ⟨w, hwC, hwxy⟩ := hTR_R
  rcases Set.mem_insert_iff.mp hwxy with rfl | hwy
  · exact hleft hxy hwC
  · rw [Set.mem_singleton_iff.mp hwy] at hwC
    rw [topShiftCondorcetProfile_comm R hxy] at hwC ⊢
    rw [Set.pair_comm x y]
    exact hleft hxy.symm hwC

/-- Under top monotonicity and top rationality on the Condorcet domain `W_*^N`,
`C(R^{{x, y}}) = C(Q^{{x, y}})` whenever every voter ranks `{x, y}` identically in `R` and `Q`. -/
theorem apply_topShiftCondorcetProfile_eq_of_eqOn_pair
    {N A : Type*} [Finite N] [Nonempty N] [Finite A]
    {C : RestrictedSDR (condorcetDomain N A)}
    (hTM : IsTopMonotoneOn C) (hTR : IsTopRationalOn C)
    (R Q : N → WeakOrderPref A) {x y : A} (hxy : x ≠ y)
    (hEq : ∀ i : N, ∀ a ∈ ({x, y} : Set A), ∀ b ∈ ({x, y} : Set A),
      R i a b ↔ Q i a b) :
    C (topShiftCondorcetProfile R hxy) = C (topShiftCondorcetProfile Q hxy) := by
  by_cases hex : ∃ z : A, z ∉ ({x, y} : Set A)
  · rcases hex with ⟨z, hz⟩
    have hsub : ∀ {R₁ R₂ : N → WeakOrderPref A},
        (∀ i : N, ∀ a ∈ ({x, y} : Set A), ∀ b ∈ ({x, y} : Set A),
          R₁ i a b ↔ R₂ i a b) →
        C (topShiftCondorcetProfile R₁ hxy) ⊆ C (topShiftCondorcetProfile R₂ hxy) := by
      intro R₁ R₂ hEq₁₂ w hw
      have hw_pair :=
        topShiftCondorcetProfile_subset_pair_of_isTopMonotoneOn_of_isTopRationalOn
          hTM hTR R₁ hxy hw
      rcases Set.mem_insert_iff.mp hw_pair with rfl | hwy
      · have hzw : z ≠ w := fun h ↦ hz (by simp [h])
        obtain ⟨H, hH_top, hAdd⟩ :=
          exists_condorcetDomain_additionalSupport_topShiftProfile R₁ R₂ hxy hz hEq₁₂
        have hH_eq : topShiftCondorcetProfile H.1 hxy = topShiftCondorcetProfile R₁ hxy := by
          apply Subtype.ext
          rw [coe_topShiftCondorcetProfile, coe_topShiftCondorcetProfile]
          exact hH_top
        have hwH : w ∈ C (topShiftCondorcetProfile H.1 hxy) := by rwa [hH_eq]
        have hAdd' : IsAdditionalSupport H.1 (topShiftCondorcetProfile R₂ hxy).1 w z := by
          rwa [coe_topShiftCondorcetProfile]
        have hmem := (isTopMonotoneOn_iff.mp hTM H (topShiftCondorcetProfile R₂ hxy)
          hxy z hzw hwH hAdd').1
        rwa [coe_topShiftCondorcetProfile, topShiftCondorcetProfile_idem] at hmem
      · rw [Set.mem_singleton_iff.mp hwy] at hw ⊢
        rw [topShiftCondorcetProfile_comm R₁ hxy] at hw
        rw [topShiftCondorcetProfile_comm R₂ hxy]
        have hz' : z ∉ ({y, x} : Set A) := by rwa [Set.pair_comm]
        have hzy : z ≠ y := fun h ↦ hz' (by simp [h])
        have hEq_yx : ∀ i : N, ∀ a ∈ ({y, x} : Set A), ∀ b ∈ ({y, x} : Set A),
            R₁ i a b ↔ R₂ i a b := by
          intro i a ha b hb
          rw [Set.pair_comm] at ha hb
          exact hEq₁₂ i a ha b hb
        obtain ⟨H, hH_top, hAdd⟩ :=
          exists_condorcetDomain_additionalSupport_topShiftProfile R₁ R₂ hxy.symm hz' hEq_yx
        have hH_eq : topShiftCondorcetProfile H.1 hxy.symm =
            topShiftCondorcetProfile R₁ hxy.symm := by
          apply Subtype.ext
          rw [coe_topShiftCondorcetProfile, coe_topShiftCondorcetProfile]
          exact hH_top
        have hyH : y ∈ C (topShiftCondorcetProfile H.1 hxy.symm) := by rwa [hH_eq]
        have hAdd' : IsAdditionalSupport H.1 (topShiftCondorcetProfile R₂ hxy.symm).1 y z := by
          rwa [coe_topShiftCondorcetProfile]
        have hmem := (isTopMonotoneOn_iff.mp hTM H (topShiftCondorcetProfile R₂ hxy.symm)
          hxy.symm z hzy hyH hAdd').1
        rwa [coe_topShiftCondorcetProfile, topShiftCondorcetProfile_idem] at hmem
    exact Set.Subset.antisymm (hsub hEq)
      (hsub fun i a ha b hb ↦ (hEq i a ha b hb).symm)
  · push Not at hex
    have hRQ : R = Q := by
      funext i
      exact WeakOrderPref.ext_rel_iff.mpr fun a b ↦ hEq i a (hex a) b (hex b)
    subst hRQ
    rfl

/-- Under weak top consistency, top monotonicity, top symmetry, and top rationality on the
Condorcet domain `W_*^N`, every Condorcet winner of `R` belongs to `C(R)`. -/
theorem mem_of_isCondorcetWinner_of_axiomsOn
    {N A : Type*} [Finite N] [Nonempty N] [Finite A]
    {C : RestrictedSDR (condorcetDomain N A)}
    (hWTC : IsWeakTopConsistentOn C) (hTM : IsTopMonotoneOn C)
    (hTS : IsTopSymmetricOn C) (hTR : IsTopRationalOn C)
    {R : condorcetDomain N A} {x : A} (hx : IsCondorcetWinner R.1 x) :
    x ∈ C R := by
  classical
  by_contra hxnot
  have hxnot_nice : x ∉ niceSetOn C R := fun h ↦ hxnot (isWeakTopConsistentOn_iff.mp hWTC R h)
  rw [mem_niceSetOn_iff] at hxnot_nice
  push Not at hxnot_nice
  obtain ⟨y, hxy, hxnot_top⟩ := hxnot_nice
  have hsub :=
    topShiftCondorcetProfile_subset_pair_of_isTopMonotoneOn_of_isTopRationalOn
      hTM hTR R.1 hxy
  have hCRxy : C (topShiftCondorcetProfile R.1 hxy) = {y} := by
    obtain ⟨w, hw⟩ := C.apply_nonempty (topShiftCondorcetProfile R.1 hxy)
    ext z
    constructor
    · intro hz
      rcases Set.mem_insert_iff.mp (hsub hz) with rfl | hzy
      · exact absurd hz hxnot_top
      · exact hzy
    · rintro rfl
      rcases Set.mem_insert_iff.mp (hsub hw) with rfl | hwy
      · exact absurd hw hxnot_top
      · rwa [Set.mem_singleton_iff.mp hwy] at hw
  have hle : strictPrefCount R.1 y x ≤ strictPrefCount R.1 x y :=
    isCondorcetWinner_iff.mp hx y hxy.symm
  obtain ⟨π, Q, U, hQ_top, hQ_eqOn, hU_def, hU_top, hU_eq, hU_lt⟩ :=
    exists_topShift_swap_profile R.1 hxy hle
  have hQ_two : IsTwoProfile Q :=
    isTwoProfile_iff_exists_eq_topShiftProfile.mpr ⟨x, y, hxy, hQ_top⟩
  let Q' : condorcetDomain N A := ⟨Q, mem_condorcetDomain_iff.mpr hQ_two.condorcetWinners_nonempty⟩
  have hQ'_eq : Q' = topShiftCondorcetProfile Q hxy := by
    apply Subtype.ext
    rw [coe_topShiftCondorcetProfile]
    exact hQ_top
  have hCQ : C Q' = {y} := by
    rw [hQ'_eq, apply_topShiftCondorcetProfile_eq_of_eqOn_pair hTM hTR Q R.1 hxy
      (fun i a ha b hb ↦ (hQ_eqOn i a ha b hb).symm), hCRxy]
  obtain ⟨hTN, hTA⟩ := isTopSymmetricOn_iff.mp hTS
  have hH_two : IsTwoProfile (relabelProfile (Equiv.swap x y) Q) :=
    hQ_two.relabelProfile (Equiv.swap x y)
  have hH_dom : relabelProfile (Equiv.swap x y) Q ∈ condorcetDomain N A :=
    mem_condorcetDomain_iff.mpr hH_two.condorcetWinners_nonempty
  let H' : condorcetDomain N A := ⟨relabelProfile (Equiv.swap x y) Q, hH_dom⟩
  have hCH : C H' = {x} := by
    rw [isTopNeutralOn_iff.mp hTN Q' hQ_two (Equiv.swap x y) hH_dom, hCQ,
      Set.image_singleton, Equiv.swap_apply_right]
  have hU_two : IsTwoProfile U :=
    isTwoProfile_iff_exists_eq_topShiftProfile.mpr ⟨x, y, hxy, hU_top⟩
  have hU_dom : U ∈ condorcetDomain N A :=
    mem_condorcetDomain_iff.mpr hU_two.condorcetWinners_nonempty
  let U' : condorcetDomain N A := ⟨U, hU_dom⟩
  have hperm_dom : permuteProfile π H'.1 ∈ condorcetDomain N A := by
    rw [← hU_def]
    exact hU_dom
  have hU'_eq_perm : U' = ⟨permuteProfile π H'.1, hperm_dom⟩ := Subtype.ext hU_def
  have hCU : C U' = {x} := by
    rw [hU'_eq_perm, isTopAnonymousOn_iff.mp hTA H' hH_two π hperm_dom, hCH]
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hAdd : IsAdditionalSupport U'.1 (topShiftCondorcetProfile R.1 hxy).1 x y := by
      rw [coe_topShiftCondorcetProfile]
      exact (hU_lt hlt).1
    have hxU : x ∈ C (topShiftCondorcetProfile U'.1 hxy) := by
      have hU_id : topShiftCondorcetProfile U'.1 hxy = U' := by
        apply Subtype.ext
        rw [coe_topShiftCondorcetProfile]
        exact hU_top.symm
      rw [hU_id, hCU]
      exact Set.mem_singleton x
    have hxR := (isTopMonotoneOn_iff.mp hTM U' (topShiftCondorcetProfile R.1 hxy)
      hxy y hxy.symm hxU hAdd).1
    rw [coe_topShiftCondorcetProfile, topShiftCondorcetProfile_idem] at hxR
    exact hxnot_top hxR
  · have hU_R : U' = topShiftCondorcetProfile R.1 hxy := by
      apply Subtype.ext
      rw [coe_topShiftCondorcetProfile]
      exact hU_eq heq
    rw [hU_R, hCRxy] at hCU
    have : x ∈ ({y} : Set A) := by rw [hCU]; exact Set.mem_singleton x
    exact hxy (Set.mem_singleton_iff.mp this)

/-- Characterization of Condorcet-consistent restricted social decision rules on `W_*^N` via top
consistency, top symmetry, top monotonicity, and top rationality. -/
theorem isCondorcetConsistentOn_iff_tc
    {N A : Type*} [Finite N] [Nonempty N] [Finite A]
    (C : RestrictedSDR (condorcetDomain N A)) :
    IsCondorcetConsistentOn C ↔
      IsTopConsistentOn C ∧ IsTopSymmetricOn C ∧ IsTopMonotoneOn C ∧ IsTopRationalOn C := by
  classical
  constructor
  · intro hC
    have hC_apply (P : condorcetDomain N A) : C P = condorcetWinners P.1 :=
      isCondorcetConsistentOn_iff.mp hC P (mem_condorcetDomain_iff.mp P.2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine isTopConsistentOn_iff.mpr fun R _ ↦ ?_
      rw [hC_apply R]
      ext x
      rw [mem_condorcetWinners_iff, isCondorcetWinner_iff, mem_niceSetOn_iff]
      refine ⟨fun hx y hxy ↦ ?_, fun hx y hyx ↦ ?_⟩
      · rw [hC_apply (topShiftCondorcetProfile R.1 hxy), coe_topShiftCondorcetProfile]
        exact (mem_condorcetWinners_topShiftProfile_left_iff R.1 hxy).mpr (hx y hxy.symm)
      · have hx_mem := hx y hyx.symm
        rw [hC_apply (topShiftCondorcetProfile R.1 hyx.symm),
          coe_topShiftCondorcetProfile] at hx_mem
        exact (mem_condorcetWinners_topShiftProfile_left_iff R.1 hyx.symm).mp hx_mem
    · refine isTopSymmetricOn_iff.mpr ⟨isTopNeutralOn_iff.mpr ?_, isTopAnonymousOn_iff.mpr ?_⟩
      · intro R _ σ hσ
        rw [hC_apply ⟨relabelProfile σ R.1, hσ⟩, condorcetWinners_relabelProfile, hC_apply R]
      · intro R _ π hπ
        rw [hC_apply ⟨permuteProfile π R.1, hπ⟩, condorcetWinners_permuteProfile, hC_apply R]
    · refine isTopMonotoneOn_iff.mpr fun R Q {x y} hxy z hzx hxR hAdd ↦ ?_
      rw [hC_apply (topShiftCondorcetProfile R.1 hxy), coe_topShiftCondorcetProfile] at hxR
      rw [hC_apply (topShiftCondorcetProfile Q.1 hxy), coe_topShiftCondorcetProfile]
      have hle_R := (mem_condorcetWinners_topShiftProfile_left_iff R.1 hxy).mp hxR
      have hmono := strictPrefCount_mono_of_isMaskinShift
        (isAdditionalSupport_iff.mp hAdd).1 y
      have hle_Q : strictPrefCount Q.1 y x ≤ strictPrefCount Q.1 x y := by omega
      refine ⟨(mem_condorcetWinners_topShiftProfile_left_iff Q.1 hxy).mpr hle_Q, ?_⟩
      by_cases hzy : z = y
      · subst hzy
        have hlt := (strictPrefCount_lt_of_isAdditionalSupport hAdd).1
        rw [mem_condorcetWinners_topShiftProfile_right_iff Q.1 hxy]
        omega
      · intro hzQ
        have hz_pair := condorcetWinners_topShiftProfile_subset_pair Q.1 hzQ
        rcases Set.mem_insert_iff.mp hz_pair with rfl | hzy'
        · exact hzx rfl
        · exact hzy (Set.mem_singleton_iff.mp hzy')
    · refine isTopRationalOn_iff.mpr fun R {x y} hxy ↦ ?_
      rw [hC_apply (topShiftCondorcetProfile R.1 hxy), coe_topShiftCondorcetProfile,
        Set.inter_eq_left.mpr (condorcetWinners_topShiftProfile_subset_pair R.1)]
      exact condorcetWinners_topShiftProfile_nonempty R.1 hxy
  · rintro ⟨hTC, hTS, hTM, hTR⟩
    have hWTC := hTC.isWeakTopConsistentOn
    refine isCondorcetConsistentOn_iff.mpr fun R hCW ↦ ?_
    have hCW_sub : condorcetWinners R.1 ⊆ C R := fun z hz ↦
      mem_of_isCondorcetWinner_of_axiomsOn hWTC hTM hTS hTR (mem_condorcetWinners_iff.mp hz)
    obtain ⟨a, ha⟩ := hCW
    have ha_nice : a ∈ niceSetOn C R := by
      refine mem_niceSetOn_iff.mpr fun y hay ↦ ?_
      have ha_top : IsCondorcetWinner (topShiftCondorcetProfile R.1 hay).1 a := by
        rw [coe_topShiftCondorcetProfile]
        exact mem_condorcetWinners_iff.mp
          ((mem_condorcetWinners_topShiftProfile_left_iff R.1 hay).mpr
            (isCondorcetWinner_iff.mp (mem_condorcetWinners_iff.mp ha) y hay.symm))
      exact mem_of_isCondorcetWinner_of_axiomsOn hWTC hTM hTS hTR ha_top
    have hCR_nice : C R = niceSetOn C R := isTopConsistentOn_iff.mp hTC R ⟨a, ha_nice⟩
    refine Set.Subset.antisymm (fun x hxC ↦ ?_) hCW_sub
    by_contra hxnot
    rw [mem_condorcetWinners_iff, isCondorcetWinner_iff] at hxnot
    push Not at hxnot
    obtain ⟨c, hcx, hlt⟩ := hxnot
    have hc_mem : c ∈ C (topShiftCondorcetProfile R.1 hcx) := by
      have hc_cw : IsCondorcetWinner (topShiftCondorcetProfile R.1 hcx).1 c := by
        rw [coe_topShiftCondorcetProfile]
        exact mem_condorcetWinners_iff.mp
          ((mem_condorcetWinners_topShiftProfile_left_iff R.1 hcx).mpr (Nat.le_of_lt hlt))
      exact mem_of_isCondorcetWinner_of_axiomsOn hWTC hTM hTS hTR hc_cw
    have hx_mem : x ∈ C (topShiftCondorcetProfile R.1 hcx) := by
      have hx_nice : x ∈ niceSetOn C R := hCR_nice ▸ hxC
      rw [topShiftCondorcetProfile_comm R.1 hcx]
      exact mem_niceSetOn_iff.mp hx_nice c hcx.symm
    have hsub_cx :=
      topShiftCondorcetProfile_subset_pair_of_isTopMonotoneOn_of_isTopRationalOn
        hTM hTR R.1 hcx
    have hCRcx : C (topShiftCondorcetProfile R.1 hcx) = {c, x} := by
      refine Set.Subset.antisymm hsub_cx (fun z hz ↦ ?_)
      rcases Set.mem_insert_iff.mp hz with rfl | hzx
      · exact hc_mem
      · rwa [Set.mem_singleton_iff.mp hzx]
    obtain ⟨π, Q, U, hQ_top, hQ_eqOn, hU_def, hU_top, -, hU_lt⟩ :=
      exists_topShift_swap_profile R.1 hcx (Nat.le_of_lt hlt)
    have hQ_two : IsTwoProfile Q :=
      isTwoProfile_iff_exists_eq_topShiftProfile.mpr ⟨c, x, hcx, hQ_top⟩
    let Q' : condorcetDomain N A :=
      ⟨Q, mem_condorcetDomain_iff.mpr hQ_two.condorcetWinners_nonempty⟩
    have hCQ : C Q' = {c, x} := by
      have hQ'_eq : Q' = topShiftCondorcetProfile Q hcx := by
        apply Subtype.ext
        rw [coe_topShiftCondorcetProfile]
        exact hQ_top
      rw [hQ'_eq, apply_topShiftCondorcetProfile_eq_of_eqOn_pair hTM hTR Q R.1 hcx
        (fun i u hu v hv ↦ (hQ_eqOn i u hu v hv).symm), hCRcx]
    obtain ⟨hTN, hTA⟩ := isTopSymmetricOn_iff.mp hTS
    have hH_two : IsTwoProfile (relabelProfile (Equiv.swap c x) Q) :=
      hQ_two.relabelProfile (Equiv.swap c x)
    have hH_dom : relabelProfile (Equiv.swap c x) Q ∈ condorcetDomain N A :=
      mem_condorcetDomain_iff.mpr hH_two.condorcetWinners_nonempty
    let H' : condorcetDomain N A := ⟨relabelProfile (Equiv.swap c x) Q, hH_dom⟩
    have hCH : C H' = {c, x} := by
      rw [isTopNeutralOn_iff.mp hTN Q' hQ_two (Equiv.swap c x) hH_dom, hCQ,
        Set.image_insert_eq, Set.image_singleton, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Set.pair_comm]
    have hU_two : IsTwoProfile U :=
      isTwoProfile_iff_exists_eq_topShiftProfile.mpr ⟨c, x, hcx, hU_top⟩
    have hU_dom : U ∈ condorcetDomain N A :=
      mem_condorcetDomain_iff.mpr hU_two.condorcetWinners_nonempty
    let U' : condorcetDomain N A := ⟨U, hU_dom⟩
    have hperm_dom : permuteProfile π H'.1 ∈ condorcetDomain N A := by
      rw [← hU_def]
      exact hU_dom
    have hU'_eq_perm : U' = ⟨permuteProfile π H'.1, hperm_dom⟩ := Subtype.ext hU_def
    have hCU : C U' = {c, x} := by
      rw [hU'_eq_perm, isTopAnonymousOn_iff.mp hTA H' hH_two π hperm_dom, hCH]
    have hAdd : IsAdditionalSupport (topShiftCondorcetProfile R.1 hcx).1 U'.1 x c := by
      rw [coe_topShiftCondorcetProfile]
      exact (hU_lt hlt).2
    have hx_top : x ∈ C (topShiftCondorcetProfile (topShiftCondorcetProfile R.1 hcx).1
        hcx.symm) := by
      rw [coe_topShiftCondorcetProfile,
        topShiftCondorcetProfile_comm (topShiftProfile R.1 c x) hcx.symm,
        topShiftCondorcetProfile_idem]
      exact hx_mem
    have hc_not := (isTopMonotoneOn_iff.mp hTM (topShiftCondorcetProfile R.1 hcx) U'
      hcx.symm c hcx hx_top hAdd).2
    have hU_id : topShiftCondorcetProfile U'.1 hcx.symm = U' := by
      apply Subtype.ext
      rw [coe_topShiftCondorcetProfile]
      exact (topShiftProfile_comm U x c).trans hU_top.symm
    rw [hU_id, hCU] at hc_not
    exact hc_not (by simp)

/-- Under top symmetry, top monotonicity, and top rationality on the Condorcet domain `W_*^N`, top
consistency is equivalent to the conjunction of weak top consistency and Maskin monotonicity. -/
theorem isTopConsistentOn_iff_isWeakTopConsistentOn_and_isMaskinMonotoneOn
    {N A : Type*} [Finite N] [Nonempty N] [Finite A]
    {C : RestrictedSDR (condorcetDomain N A)}
    (hTS : IsTopSymmetricOn C) (hTM : IsTopMonotoneOn C) (hTR : IsTopRationalOn C) :
    IsTopConsistentOn C ↔ IsWeakTopConsistentOn C ∧ IsMaskinMonotoneOn C := by
  constructor
  · intro hTC
    exact ⟨hTC.isWeakTopConsistentOn,
      isMaskinMonotoneOn_of_isCondorcetConsistentOn
        ((isCondorcetConsistentOn_iff_tc C).mpr ⟨hTC, hTS, hTM, hTR⟩)⟩
  · rintro ⟨hWTC, hMM⟩
    exact isTopConsistentOn_of_isWeakTopConsistentOn_of_isMaskinMonotoneOn hWTC hMM

/-- A restricted social decision rule `C` on the Condorcet domain `W_*^N` is Condorcet-consistent
if and only if `C` satisfies weak top consistency (WTC), top symmetry (TS), top monotonicity (TM),
top rationality (TR), and Maskin monotonicity (MM). -/
theorem isCondorcetConsistentOn_condorcetDomain_iff
    {N A : Type*} [Finite N] [Nonempty N] [Finite A]
    (C : RestrictedSDR (condorcetDomain N A)) :
    IsCondorcetConsistentOn C ↔
      IsWeakTopConsistentOn C ∧ IsTopSymmetricOn C ∧ IsTopMonotoneOn C ∧
        IsTopRationalOn C ∧ IsMaskinMonotoneOn C := by
  constructor
  · intro hC
    obtain ⟨hTC, hTS, hTM, hTR⟩ := (isCondorcetConsistentOn_iff_tc C).mp hC
    exact ⟨hTC.isWeakTopConsistentOn, hTS, hTM, hTR,
      isMaskinMonotoneOn_of_isCondorcetConsistentOn hC⟩
  · rintro ⟨hWTC, hTS, hTM, hTR, hMM⟩
    have hTC := isTopConsistentOn_of_isWeakTopConsistentOn_of_isMaskinMonotoneOn hWTC hMM
    exact (isCondorcetConsistentOn_iff_tc C).mpr ⟨hTC, hTS, hTM, hTR⟩

/-! ### Canonical Condorcet-Domain Rule and Non-Vacuity Witness -/

/-- The canonical Condorcet-consistent restricted social decision rule on `condorcetDomain N A`
mapping every profile `R ∈ W_*^N` to `condorcetWinners R.1`. -/
def condorcetRestrictedSDR (N A : Type*) : RestrictedSDR (condorcetDomain N A) where
  toFun R := condorcetWinners R.1
  nonempty' R := mem_condorcetDomain_iff.mp R.2

/-- Pointwise evaluation of `condorcetRestrictedSDR N A`. -/
@[simp]
theorem condorcetRestrictedSDR_apply {N A : Type*} (R : condorcetDomain N A) :
    condorcetRestrictedSDR N A R = condorcetWinners R.1 := by rfl

/-- `condorcetRestrictedSDR N A` is Condorcet-consistent on `condorcetDomain N A`. -/
theorem isCondorcetConsistentOn_condorcetRestrictedSDR (N A : Type*) :
    IsCondorcetConsistentOn (condorcetRestrictedSDR N A) :=
  isCondorcetConsistentOn_iff.mpr fun _ _ ↦ rfl

/-- Concrete non-vacuity witness on three voters and three alternatives: `condorcetDomain (Fin 3)
(Fin 3)` is nonempty, and `condorcetRestrictedSDR (Fin 3) (Fin 3)` simultaneously satisfies
Condorcet consistency, weak top consistency, top symmetry, top monotonicity, top rationality, and
Maskin monotonicity. -/
theorem condorcetRestrictedSDR_finThree_axioms :
    (condorcetDomain (Fin 3) (Fin 3)).Nonempty ∧
      IsCondorcetConsistentOn (condorcetRestrictedSDR (Fin 3) (Fin 3)) ∧
      IsWeakTopConsistentOn (condorcetRestrictedSDR (Fin 3) (Fin 3)) ∧
      IsTopSymmetricOn (condorcetRestrictedSDR (Fin 3) (Fin 3)) ∧
      IsTopMonotoneOn (condorcetRestrictedSDR (Fin 3) (Fin 3)) ∧
      IsTopRationalOn (condorcetRestrictedSDR (Fin 3) (Fin 3)) ∧
      IsMaskinMonotoneOn (condorcetRestrictedSDR (Fin 3) (Fin 3)) := by
  have hdom : (condorcetDomain (Fin 3) (Fin 3)).Nonempty :=
    ⟨topShiftProfile (fun _ ↦ WeakOrderPref.ofLe (Fin 3)) 0 1,
      mem_condorcetDomain_iff.mpr
        (condorcetWinners_topShiftProfile_nonempty _ (by decide))⟩
  have hCC := isCondorcetConsistentOn_condorcetRestrictedSDR (Fin 3) (Fin 3)
  exact ⟨hdom, hCC,
    (isCondorcetConsistentOn_condorcetDomain_iff
      (condorcetRestrictedSDR (Fin 3) (Fin 3))).mp hCC⟩

end CondorcetDomainCharacterization

end Papers.arxiv_2111_14417
