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

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Characterization of Condorcet-Consistent Social Decision Rules on the Unrestricted Domain

This module formalizes Sections 3.2 and 3.3 of Aurelien Mekuko Yonta, Matias Núñez, Issofa
Moyouwou, and Nicolas Gabriel Andjiga, *An axiomatic derivation of Condorcet-consistent social
decision rules* (`arXiv:2111.14417v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_14417.topShiftProfile_subset_pair_of_isTopMonotone_of_isTopRational`:
  under top monotonicity (TM) and top rationality (TR), `C(R^{{x, y}}) ⊆ {x, y}` for all `x ≠ y`
  (Proposition 3).
- `Papers.arxiv_2111_14417.apply_topShiftProfile_eq_of_eqOn_pair`: under TM and TR,
  `C(R^{{x, y}}) = C(Q^{{x, y}})` whenever `R` and `Q` agree on `{x, y}` (Proposition 4).
- `Papers.arxiv_2111_14417.exists_topShift_swap_profile`: two-profile voter-involution and
  pair-swap construction pairing equal-sized voter subsets across `{a, b}`.
- `Papers.arxiv_2111_14417.mem_of_isCondorcetWinner_of_axioms`: under WTC, TM, TS, and TR,
  every Condorcet winner of `R` belongs to `C(R)` (Proposition 5).
- `Papers.arxiv_2111_14417.isCondorcetConsistent_iff`: an unrestricted social decision rule `C`
  is Condorcet-consistent if and only if `C` satisfies TC, TS, TM, and TR (Theorem 1).
- `Papers.arxiv_2111_14417.condorcetFallbackSDR`,
  `Papers.arxiv_2111_14417.isCondorcetConsistent_condorcetFallbackSDR`: canonical
  Condorcet-consistent social decision rule witnessing joint satisfiability of TC, TS, TM, and TR.

## Source correspondence

- Section 3.2 (`001_11_2021_Condorcet_Axiomatic_Derivation.tex` lines 561–618):
  Proposition 3 and Proposition 4.
- Section 3.3 (`001_11_2021_Condorcet_Axiomatic_Derivation.tex` lines 619–875):
  Proposition 5 and Theorem 1.
-/

public section

namespace Papers.arxiv_2111_14417

open GameTheory

/-! ### Section 3.2: Consequences of Top Monotonicity and Top Rationality -/

/-- Helper for Proposition 3 and Proposition 4: if `R` and `Q` agree on `{x, y}` and
`z ∉ {x, y}`, then `bottomShiftProfile R x y ⊳^{x, z} Q^{{x, y}}`. -/
private theorem isAdditionalSupport_bottomShiftProfile_topShiftProfile
    {N A : Type*} [Nonempty N] (R Q : N → WeakOrderPref A) {x y z : A}
    (hz : z ∉ ({x, y} : Set A))
    (hEq : ∀ i : N, ∀ a ∈ ({x, y} : Set A), ∀ b ∈ ({x, y} : Set A),
      R i a b ↔ Q i a b) :
    IsAdditionalSupport (bottomShiftProfile R x y) (topShiftProfile Q x y) x z := by
  rw [isAdditionalSupport_iff]
  have hx : x ∈ ({x, y} : Set A) := by simp
  refine ⟨isMaskinShift_iff.mpr fun i u ↦ ?_, ?_⟩
  · by_cases hu : u ∈ ({x, y} : Set A)
    · have hx_compl : x ∉ ({x, y} : Set A)ᶜ := by simp [hx]
      have hu_compl : u ∉ ({x, y} : Set A)ᶜ := by simp [hu]
      have hH_rel : bottomShiftProfile R x y i x u ↔ R i x u := by
        rw [bottomShiftProfile_apply, bottomShiftPref_def]
        exact lexSplitPref_apply_of_notMem hx_compl hu_compl
      have hH_rev : bottomShiftProfile R x y i u x ↔ R i u x := by
        rw [bottomShiftProfile_apply, bottomShiftPref_def]
        exact lexSplitPref_apply_of_notMem hu_compl hx_compl
      have hQ_rel : topShiftProfile Q x y i x u ↔ Q i x u :=
        topShiftProfile_rel_pair Q x y i hx hu
      have hQ_rev : topShiftProfile Q x y i u x ↔ Q i u x :=
        topShiftProfile_rel_pair Q x y i hu hx
      refine ⟨fun hs ↦ ?_, fun hi ↦ ?_⟩
      · rw [WeakOrderPref.strict_iff] at hs ⊢
        exact ⟨hQ_rel.mpr ((hEq i x hx u hu).mp (hH_rel.mp hs.1)),
          fun h ↦ hs.2 (hH_rev.mpr ((hEq i u hu x hx).mpr (hQ_rev.mp h)))⟩
      · rw [WeakOrderPref.indiff_iff] at hi
        exact hQ_rel.mpr ((hEq i x hx u hu).mp (hH_rel.mp hi.1))
    · have htop := topShiftProfile_strict_of_mem_of_notMem Q x y i hx hu
      exact ⟨fun _ ↦ htop, fun _ ↦ (WeakOrderPref.strict_iff.mp htop).1⟩
  · obtain ⟨i₀⟩ := ‹Nonempty N›
    refine ⟨i₀, ?_, topShiftProfile_strict_of_mem_of_notMem Q x y i₀ hx hz⟩
    rw [bottomShiftProfile_apply, bottomShiftPref_def]
    have hz_compl : z ∈ ({x, y} : Set A)ᶜ := hz
    have hx_compl : x ∉ ({x, y} : Set A)ᶜ := by simp [hx]
    exact (WeakOrderPref.strict_iff.mp
      (strict_lexSplitPref_of_mem_of_notMem (R i₀) (R i₀) hz_compl hx_compl)).1

/-- Under top monotonicity and top rationality, `C(R^{{x, y}}) ⊆ {x, y}` for all distinct
alternatives `x ≠ y`. -/
theorem topShiftProfile_subset_pair_of_isTopMonotone_of_isTopRational
    {N A : Type*} [Nonempty N] {C : SocialDecisionRule N A}
    (hTM : IsTopMonotone C) (hTR : IsTopRational C)
    (R : N → WeakOrderPref A) {x y : A} (hxy : x ≠ y) :
    C (topShiftProfile R x y) ⊆ {x, y} := by
  have hleft : ∀ {u v : A} (huv : u ≠ v), u ∈ C (topShiftProfile R u v) →
      C (topShiftProfile R u v) ⊆ {u, v} := by
    intro u v huv hu z hzC
    by_contra hznot
    have hzu : z ≠ u := fun h ↦ hznot (by simp [h])
    have huQ : u ∈ C (topShiftProfile (bottomShiftProfile R u v) u v) := by
      rwa [topShiftProfile_bottomShiftProfile]
    have hAdd : IsAdditionalSupport (bottomShiftProfile R u v) (topShiftProfile R u v) u z :=
      isAdditionalSupport_bottomShiftProfile_topShiftProfile R R hznot
        (fun _ _ _ _ _ ↦ Iff.rfl)
    have hnot := (isTopMonotone_iff.mp hTM (bottomShiftProfile R u v) (topShiftProfile R u v)
      huv z hzu huQ hAdd).2
    rw [topShiftProfile_idem] at hnot
    exact hnot hzC
  obtain ⟨w, hwC, hwxy⟩ := isTopRational_iff.mp hTR R hxy
  rcases Set.mem_insert_iff.mp hwxy with rfl | hwy
  · exact hleft hxy hwC
  · rw [Set.mem_singleton_iff.mp hwy] at hwC
    rw [topShiftProfile_comm R x y] at hwC ⊢
    rw [Set.pair_comm x y]
    exact hleft hxy.symm hwC

/-- Under top monotonicity and top rationality, `C(R^{{x, y}}) = C(Q^{{x, y}})` whenever every
voter ranks `{x, y}` identically in `R` and `Q`. -/
theorem apply_topShiftProfile_eq_of_eqOn_pair
    {N A : Type*} [Nonempty N] {C : SocialDecisionRule N A}
    (hTM : IsTopMonotone C) (hTR : IsTopRational C)
    (R Q : N → WeakOrderPref A) {x y : A} (hxy : x ≠ y)
    (hEq : ∀ i : N, ∀ a ∈ ({x, y} : Set A), ∀ b ∈ ({x, y} : Set A),
      R i a b ↔ Q i a b) :
    C (topShiftProfile R x y) = C (topShiftProfile Q x y) := by
  by_cases hex : ∃ z : A, z ∉ ({x, y} : Set A)
  · rcases hex with ⟨z, hz⟩
    have hsub : ∀ {R₁ R₂ : N → WeakOrderPref A},
        (∀ i : N, ∀ a ∈ ({x, y} : Set A), ∀ b ∈ ({x, y} : Set A),
          R₁ i a b ↔ R₂ i a b) →
        C (topShiftProfile R₁ x y) ⊆ C (topShiftProfile R₂ x y) := by
      intro R₁ R₂ hEq₁₂ w hw
      have hw_pair :=
        topShiftProfile_subset_pair_of_isTopMonotone_of_isTopRational hTM hTR R₁ hxy hw
      rcases Set.mem_insert_iff.mp hw_pair with rfl | hwy
      · have hzw : z ≠ w := fun h ↦ hz (by simp [h])
        have hwH : w ∈ C (topShiftProfile (bottomShiftProfile R₁ w y) w y) := by
          rwa [topShiftProfile_bottomShiftProfile]
        have hAdd := isAdditionalSupport_bottomShiftProfile_topShiftProfile R₁ R₂ hz hEq₁₂
        have hmem := (isTopMonotone_iff.mp hTM (bottomShiftProfile R₁ w y)
          (topShiftProfile R₂ w y) hxy z hzw hwH hAdd).1
        rwa [topShiftProfile_idem] at hmem
      · rw [Set.mem_singleton_iff.mp hwy] at hw ⊢
        rw [topShiftProfile_comm R₁ x y] at hw
        rw [topShiftProfile_comm R₂ x y]
        have hz' : z ∉ ({y, x} : Set A) := by rwa [Set.pair_comm]
        have hzy : z ≠ y := fun h ↦ hz' (by simp [h])
        have hyH : y ∈ C (topShiftProfile (bottomShiftProfile R₁ y x) y x) := by
          rwa [topShiftProfile_bottomShiftProfile]
        have hEq_yx : ∀ i : N, ∀ a ∈ ({y, x} : Set A), ∀ b ∈ ({y, x} : Set A),
            R₁ i a b ↔ R₂ i a b := by
          intro i a ha b hb
          rw [Set.pair_comm] at ha hb
          exact hEq₁₂ i a ha b hb
        have hAdd := isAdditionalSupport_bottomShiftProfile_topShiftProfile R₁ R₂ hz' hEq_yx
        have hmem := (isTopMonotone_iff.mp hTM (bottomShiftProfile R₁ y x)
          (topShiftProfile R₂ y x) hxy.symm z hzy hyH hAdd).1
        rwa [topShiftProfile_idem] at hmem
    exact Set.Subset.antisymm (hsub hEq)
      (hsub fun i a ha b hb ↦ (hEq i a ha b hb).symm)
  · push Not at hex
    have hRQ : R = Q := by
      funext i
      exact WeakOrderPref.ext_rel_iff.mpr fun a b ↦ hEq i a (hex a) b (hex b)
    rw [hRQ]

/-! ### Section 3.3: Voter-Involution Two-Profile Construction and Unrestricted Characterization -/

private def swapDisjointEquivFun {N : Type*} [DecidableEq N] {S₁ S₂ : Finset N}
    (e : ↥S₁ ≃ ↥S₂) (i : N) : N :=
  if hi₁ : i ∈ S₁ then (e ⟨i, hi₁⟩).1
  else if hi₂ : i ∈ S₂ then (e.symm ⟨i, hi₂⟩).1
  else i

private theorem swapDisjointEquivFun_of_mem_left {N : Type*} [DecidableEq N]
    {S₁ S₂ : Finset N} (e : ↥S₁ ≃ ↥S₂) {i : N} (hi : i ∈ S₁) :
    swapDisjointEquivFun e i = (e ⟨i, hi⟩).1 := by
  simp [swapDisjointEquivFun, hi]

private theorem swapDisjointEquivFun_of_mem_right {N : Type*} [DecidableEq N]
    {S₁ S₂ : Finset N} (hdisj : Disjoint S₁ S₂) (e : ↥S₁ ≃ ↥S₂) {i : N} (hi : i ∈ S₂) :
    swapDisjointEquivFun e i = (e.symm ⟨i, hi⟩).1 := by
  have hinot : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
  simp [swapDisjointEquivFun, hinot, hi]

private theorem swapDisjointEquivFun_of_notMem {N : Type*} [DecidableEq N]
    {S₁ S₂ : Finset N} (e : ↥S₁ ≃ ↥S₂) {i : N} (hi₁ : i ∉ S₁) (hi₂ : i ∉ S₂) :
    swapDisjointEquivFun e i = i := by
  simp [swapDisjointEquivFun, hi₁, hi₂]

private theorem swapDisjointEquivFun_involutive {N : Type*} [DecidableEq N]
    {S₁ S₂ : Finset N} (hdisj : Disjoint S₁ S₂) (e : ↥S₁ ≃ ↥S₂) :
    Function.Involutive (swapDisjointEquivFun e) := by
  intro i
  by_cases hi₁ : i ∈ S₁
  · rw [swapDisjointEquivFun_of_mem_left e hi₁,
      swapDisjointEquivFun_of_mem_right hdisj e (e ⟨i, hi₁⟩).2]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨i, hi₁⟩)
  · by_cases hi₂ : i ∈ S₂
    · rw [swapDisjointEquivFun_of_mem_right hdisj e hi₂,
        swapDisjointEquivFun_of_mem_left e (e.symm ⟨i, hi₂⟩).2]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi₂⟩)
    · rw [swapDisjointEquivFun_of_notMem e hi₁ hi₂, swapDisjointEquivFun_of_notMem e hi₁ hi₂]

/-- Involution on `N` swapping two disjoint finite subsets `S₁, S₂` of equal cardinality and
fixing all voters outside `S₁ ∪ S₂`. -/
private noncomputable def swapDisjointFinsetPerm {N : Type*} [DecidableEq N]
    {S₁ S₂ : Finset N} (hdisj : Disjoint S₁ S₂) (hcard : S₁.card = S₂.card) :
    Equiv.Perm N :=
  let e : ↥S₁ ≃ ↥S₂ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard])
  { toFun := swapDisjointEquivFun e
    invFun := swapDisjointEquivFun e
    left_inv := swapDisjointEquivFun_involutive hdisj e
    right_inv := swapDisjointEquivFun_involutive hdisj e }

private theorem swapDisjointFinsetPerm_involutive {N : Type*} [DecidableEq N]
    {S₁ S₂ : Finset N} (hdisj : Disjoint S₁ S₂) (hcard : S₁.card = S₂.card) (i : N) :
    swapDisjointFinsetPerm hdisj hcard (swapDisjointFinsetPerm hdisj hcard i) = i :=
  swapDisjointEquivFun_involutive hdisj _ i

private theorem swapDisjointFinsetPerm_mem_right {N : Type*} [DecidableEq N]
    {S₁ S₂ : Finset N} (hdisj : Disjoint S₁ S₂) (hcard : S₁.card = S₂.card)
    {i : N} (hi : i ∈ S₁) :
    swapDisjointFinsetPerm hdisj hcard i ∈ S₂ := by
  change swapDisjointEquivFun _ i ∈ S₂
  rw [swapDisjointEquivFun_of_mem_left _ hi]
  exact Subtype.prop _

private theorem swapDisjointFinsetPerm_mem_left {N : Type*} [DecidableEq N]
    {S₁ S₂ : Finset N} (hdisj : Disjoint S₁ S₂) (hcard : S₁.card = S₂.card)
    {i : N} (hi : i ∈ S₂) :
    swapDisjointFinsetPerm hdisj hcard i ∈ S₁ := by
  change swapDisjointEquivFun _ i ∈ S₁
  rw [swapDisjointEquivFun_of_mem_right hdisj _ hi]
  exact Subtype.prop _

private theorem swapDisjointFinsetPerm_of_notMem {N : Type*} [DecidableEq N]
    {S₁ S₂ : Finset N} (hdisj : Disjoint S₁ S₂) (hcard : S₁.card = S₂.card)
    {i : N} (hi₁ : i ∉ S₁) (hi₂ : i ∉ S₂) :
    swapDisjointFinsetPerm hdisj hcard i = i :=
  swapDisjointEquivFun_of_notMem _ hi₁ hi₂

/-- Relabeling `lexSplitPref {a, b} w₁ w₂` by `Equiv.swap a b` swaps `a` and `b` in `w₁` while
leaving `w₂` untouched on `A \ {a, b}`. -/
private theorem relabel_swap_lexSplitPref_pair {A : Type*} [DecidableEq A]
    (w₁ w₂ : WeakOrderPref A) (a b : A) :
    (lexSplitPref ({a, b} : Set A) w₁ w₂).relabel (Equiv.swap a b) =
      lexSplitPref ({a, b} : Set A) (w₁.relabel (Equiv.swap a b)) w₂ := by
  have hmem : ∀ z : A, Equiv.swap a b z ∈ ({a, b} : Set A) ↔ z ∈ ({a, b} : Set A) := by
    intro z
    by_cases hza : z = a
    · subst hza; simp
    · by_cases hzb : z = b
      · subst hzb; simp
      · simp [Equiv.swap_apply_of_ne_of_ne hza hzb]
  ext u v
  simp only [WeakOrderPref.relabel_apply, Equiv.symm_swap, lexSplitPref_apply, hmem]
  by_cases hu : u ∈ ({a, b} : Set A) <;> by_cases hv : v ∈ ({a, b} : Set A)
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]
  · have hua : u ≠ a := fun h ↦ hu (by simp [h])
    have hub : u ≠ b := fun h ↦ hu (by simp [h])
    have hva : v ≠ a := fun h ↦ hv (by simp [h])
    have hvb : v ≠ b := fun h ↦ hv (by simp [h])
    simp [hu, hv, Equiv.swap_apply_of_ne_of_ne hua hub, Equiv.swap_apply_of_ne_of_ne hva hvb]

/-- On `{a, b}`, `w₁.relabel (Equiv.swap a b)` agrees with `w₂` whenever `w₁` and `w₂` have
opposite strict rankings or both have indifference between `a` and `b`. -/
private theorem relabel_swap_rel_iff_of_opposite {A : Type*} [DecidableEq A]
    {w₁ w₂ : WeakOrderPref A} {a b : A}
    (h : (w₁.Strict b a ∧ w₂.Strict a b) ∨ (w₁.Strict a b ∧ w₂.Strict b a) ∨
      (w₁.Indiff a b ∧ w₂.Indiff a b))
    {u v : A} (hu : u ∈ ({a, b} : Set A)) (hv : v ∈ ({a, b} : Set A)) :
    w₁.relabel (Equiv.swap a b) u v ↔ w₂ u v := by
  rw [WeakOrderPref.relabel_apply, Equiv.symm_swap]
  rcases Set.mem_insert_iff.mp hu with hua | hub <;>
    rcases Set.mem_insert_iff.mp hv with hva | hvb
  · subst hua; subst hva; simp
  · subst hua
    rw [Set.mem_singleton_iff.mp hvb, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_true (WeakOrderPref.strict_iff.mp h1).1 (WeakOrderPref.strict_iff.mp h2).1
    · exact iff_of_false (WeakOrderPref.strict_iff.mp h1).2 (WeakOrderPref.strict_iff.mp h2).2
    · exact iff_of_true (WeakOrderPref.indiff_iff.mp h1).2 (WeakOrderPref.indiff_iff.mp h2).1
  · subst hva
    rw [Set.mem_singleton_iff.mp hub, Equiv.swap_apply_right, Equiv.swap_apply_left]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_false (WeakOrderPref.strict_iff.mp h1).2 (WeakOrderPref.strict_iff.mp h2).2
    · exact iff_of_true (WeakOrderPref.strict_iff.mp h1).1 (WeakOrderPref.strict_iff.mp h2).1
    · exact iff_of_true (WeakOrderPref.indiff_iff.mp h1).1 (WeakOrderPref.indiff_iff.mp h2).2
  · rw [Set.mem_singleton_iff.mp hub, Set.mem_singleton_iff.mp hvb]
    simp

/-- Two-profile involution and pair-swap construction from the proofs of Proposition 5 and
Theorem 1: given `a ≠ b` with `n(b, a, R) ≤ n(a, b, R)`, constructs an involution `π : Perm N`
and `2`-profiles `Q` and `U = (σ(Q))_π` (`σ = Equiv.swap a b`) such that `Q` agrees with `R` on
`{a, b}`, `U = R^{{a, b}}` when `n(b, a, R) = n(a, b, R)`, and both
`U ⊳^{a, b} R^{{a, b}}` and `R^{{a, b}} ⊳^{b, a} U` hold when `n(b, a, R) < n(a, b, R)`. -/
theorem exists_topShift_swap_profile
    {N A : Type*} [Finite N] [DecidableEq A]
    (R : N → WeakOrderPref A) {a b : A} (hab : a ≠ b)
    (hle : strictPrefCount R b a ≤ strictPrefCount R a b) :
    ∃ (π : Equiv.Perm N) (Q U : N → WeakOrderPref A),
      Q = topShiftProfile Q a b ∧
      (∀ i : N, ∀ u ∈ ({a, b} : Set A), ∀ v ∈ ({a, b} : Set A),
        R i u v ↔ Q i u v) ∧
      U = permuteProfile π (relabelProfile (Equiv.swap a b) Q) ∧
      U = topShiftProfile U a b ∧
      (strictPrefCount R b a = strictPrefCount R a b →
        U = topShiftProfile R a b) ∧
      (strictPrefCount R b a < strictPrefCount R a b →
        IsAdditionalSupport U (topShiftProfile R a b) a b ∧
          IsAdditionalSupport (topShiftProfile R a b) U b a) := by
  classical
  cases nonempty_fintype N
  let N₁ : Finset N := Finset.univ.filter fun i : N ↦ (R i).Strict a b
  let N₂ : Finset N := Finset.univ.filter fun i : N ↦ (R i).Strict b a
  have hN₁ : strictPrefCount R a b = N₁.card := strictPrefCount_eq_card_filter R a b
  have hN₂ : strictPrefCount R b a = N₂.card := strictPrefCount_eq_card_filter R b a
  have hcard_le : N₂.card ≤ N₁.card := by omega
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hcard_le
  let T₁ : Finset N := N₁ \ S₁
  have hdisj : Disjoint S₁ N₂ := by
    rw [Finset.disjoint_left]
    intro i hiS hiN₂
    have hiN₁ := (Finset.mem_filter.mp (hS₁_sub hiS)).2
    have hiN₂' := (Finset.mem_filter.mp hiN₂).2
    exact WeakOrderPref.strict_asymm hiN₁ hiN₂'
  let π : Equiv.Perm N := swapDisjointFinsetPerm hdisj hS₁_card
  let σ : Equiv.Perm A := Equiv.swap a b
  let Q : N → WeakOrderPref A := fun i ↦ lexSplitPref ({a, b} : Set A) (R i) (R (π i))
  let U : N → WeakOrderPref A := permuteProfile π (relabelProfile σ Q)
  have ha_mem : a ∈ ({a, b} : Set A) := by simp
  have hb_mem : b ∈ ({a, b} : Set A) := by simp
  have hQ_top : Q = topShiftProfile Q a b := by
    refine eq_topShiftProfile_iff.mpr fun z hz i ↦ ?_
    exact ⟨strict_lexSplitPref_of_mem_of_notMem (R i) (R (π i)) ha_mem hz,
      strict_lexSplitPref_of_mem_of_notMem (R i) (R (π i)) hb_mem hz⟩
  have hQ_eqOn : ∀ i : N, ∀ u ∈ ({a, b} : Set A), ∀ v ∈ ({a, b} : Set A),
      R i u v ↔ Q i u v :=
    fun i _ hu _ hv ↦ (lexSplitPref_apply_of_mem hu hv).symm
  have hU_point : ∀ i : N,
      U i = lexSplitPref ({a, b} : Set A) ((R (π i)).relabel σ) (R i) := by
    intro i
    dsimp only [U]
    rw [permuteProfile_apply, relabelProfile_apply]
    dsimp only [Q, σ]
    rw [swapDisjointFinsetPerm_involutive hdisj hS₁_card i, relabel_swap_lexSplitPref_pair]
  have hU_top : U = topShiftProfile U a b := by
    refine eq_topShiftProfile_iff.mpr fun z hz i ↦ ?_
    rw [hU_point i]
    exact ⟨strict_lexSplitPref_of_mem_of_notMem _ _ ha_mem hz,
      strict_lexSplitPref_of_mem_of_notMem _ _ hb_mem hz⟩
  have hU_not_T₁ : ∀ {i : N}, i ∉ T₁ → U i = topShiftProfile R a b i := by
    intro i hiT
    rw [hU_point i, topShiftProfile_apply, topShiftPref_def]
    have hopp : ((R (π i)).Strict b a ∧ (R i).Strict a b) ∨
        ((R (π i)).Strict a b ∧ (R i).Strict b a) ∨
        ((R (π i)).Indiff a b ∧ (R i).Indiff a b) := by
      rcases (R i).trichotomy a b with hs | hind | hba
      · have hiN₁ : i ∈ N₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs⟩
        have hiS₁ : i ∈ S₁ := by
          by_contra hnot
          exact hiT (Finset.mem_sdiff.mpr ⟨hiN₁, hnot⟩)
        have hπN₂ := swapDisjointFinsetPerm_mem_right hdisj hS₁_card hiS₁
        exact Or.inl ⟨(Finset.mem_filter.mp hπN₂).2, hs⟩
      · have hinot₁ : i ∉ S₁ := fun h ↦
          (WeakOrderPref.strict_iff.mp (Finset.mem_filter.mp (hS₁_sub h)).2).2
            (WeakOrderPref.indiff_iff.mp hind).2
        have hinot₂ : i ∉ N₂ := fun h ↦
          (WeakOrderPref.strict_iff.mp (Finset.mem_filter.mp h).2).2
            (WeakOrderPref.indiff_iff.mp hind).1
        rw [swapDisjointFinsetPerm_of_notMem hdisj hS₁_card hinot₁ hinot₂]
        exact Or.inr (Or.inr ⟨hind, hind⟩)
      · have hiN₂ : i ∈ N₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hba⟩
        have hπS₁ := swapDisjointFinsetPerm_mem_left hdisj hS₁_card hiN₂
        exact Or.inr (Or.inl ⟨(Finset.mem_filter.mp (hS₁_sub hπS₁)).2, hba⟩)
    ext u v
    by_cases hu : u ∈ ({a, b} : Set A) <;> by_cases hv : v ∈ ({a, b} : Set A)
    · rw [lexSplitPref_apply_of_mem hu hv, lexSplitPref_apply_of_mem hu hv]
      exact relabel_swap_rel_iff_of_opposite hopp hu hv
    · simp [lexSplitPref_apply, hu, hv]
    · simp [lexSplitPref_apply, hu, hv]
    · simp [lexSplitPref_apply, hu, hv]
  have hU_mem_T₁ : ∀ {i : N}, i ∈ T₁ →
      (U i).Strict b a ∧ (topShiftProfile R a b i).Strict a b := by
    intro i hiT
    obtain ⟨hiN₁, hiS₁⟩ := Finset.mem_sdiff.mp hiT
    have hs : (R i).Strict a b := (Finset.mem_filter.mp hiN₁).2
    have hinot₂ : i ∉ N₂ := fun h ↦
      WeakOrderPref.strict_asymm hs (Finset.mem_filter.mp h).2
    refine ⟨?_, (topShiftProfile_strict_pair R a b i ha_mem hb_mem).mpr hs⟩
    rw [hU_point i, swapDisjointFinsetPerm_of_notMem hdisj hS₁_card hiS₁ hinot₂,
      strict_lexSplitPref_of_mem hb_mem ha_mem]
    dsimp only [σ]
    rw [WeakOrderPref.strict_relabel_iff, Equiv.symm_swap,
      Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact hs
  have hT_sum : T₁.card + S₁.card = N₁.card := Finset.card_sdiff_add_card_eq_card hS₁_sub
  refine ⟨π, Q, U, hQ_top, hQ_eqOn, rfl, hU_top, ?_, ?_⟩
  · intro heq
    have hT_card : T₁.card = 0 := by omega
    have hT_empty : T₁ = ∅ := Finset.card_eq_zero.mp hT_card
    funext i
    exact hU_not_T₁ (by simp [hT_empty])
  · intro hlt
    have hT_pos : 0 < T₁.card := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hT_pos
    constructor
    · refine isAdditionalSupport_iff.mpr ⟨isMaskinShift_iff.mpr fun i z ↦ ?_,
        ⟨i₀, (WeakOrderPref.strict_iff.mp (hU_mem_T₁ hi₀).1).1, (hU_mem_T₁ hi₀).2⟩⟩
      by_cases hiT : i ∈ T₁
      · by_cases hz : z ∈ ({a, b} : Set A)
        · rcases Set.mem_insert_iff.mp hz with rfl | hzb
          · exact ⟨fun h ↦ absurd h (WeakOrderPref.strict_irrefl _ _),
              fun _ ↦ WeakOrderPref.refl _ _⟩
          · rw [Set.mem_singleton_iff.mp hzb]
            have hba_U := (hU_mem_T₁ hiT).1
            exact ⟨fun h ↦ absurd h (WeakOrderPref.strict_asymm hba_U),
              fun h ↦ absurd (WeakOrderPref.indiff_iff.mp h).1
                (WeakOrderPref.strict_iff.mp hba_U).2⟩
        · have htop := topShiftProfile_strict_of_mem_of_notMem R a b i ha_mem hz
          exact ⟨fun _ ↦ htop, fun _ ↦ (WeakOrderPref.strict_iff.mp htop).1⟩
      · rw [hU_not_T₁ hiT]
        exact ⟨id, fun h ↦ (WeakOrderPref.indiff_iff.mp h).1⟩
    · refine isAdditionalSupport_iff.mpr ⟨isMaskinShift_iff.mpr fun i z ↦ ?_,
        ⟨i₀, (WeakOrderPref.strict_iff.mp (hU_mem_T₁ hi₀).2).1, (hU_mem_T₁ hi₀).1⟩⟩
      by_cases hiT : i ∈ T₁
      · by_cases hz : z ∈ ({a, b} : Set A)
        · rcases Set.mem_insert_iff.mp hz with rfl | hzb
          · have hab_R := (hU_mem_T₁ hiT).2
            exact ⟨fun h ↦ absurd h (WeakOrderPref.strict_asymm hab_R),
              fun h ↦ absurd (WeakOrderPref.indiff_iff.mp h).1
                (WeakOrderPref.strict_iff.mp hab_R).2⟩
          · rw [Set.mem_singleton_iff.mp hzb]
            exact ⟨fun h ↦ absurd h (WeakOrderPref.strict_irrefl _ _),
              fun _ ↦ WeakOrderPref.refl _ _⟩
        · have hU_bz : (U i).Strict b z := by
            rw [hU_point i]
            exact strict_lexSplitPref_of_mem_of_notMem _ _ hb_mem hz
          exact ⟨fun _ ↦ hU_bz, fun _ ↦ (WeakOrderPref.strict_iff.mp hU_bz).1⟩
      · rw [← hU_not_T₁ hiT]
        exact ⟨id, fun h ↦ (WeakOrderPref.indiff_iff.mp h).1⟩

/-- Under WTC, TM, TS, and TR, every Condorcet winner of `R` is selected by `C(R)`. -/
theorem mem_of_isCondorcetWinner_of_axioms
    {N A : Type*} [Finite N] [Nonempty N] {C : SocialDecisionRule N A}
    (hWTC : IsWeakTopConsistent C) (hTM : IsTopMonotone C)
    (hTS : IsTopSymmetric C) (hTR : IsTopRational C)
    {R : N → WeakOrderPref A} {x : A} (hx : IsCondorcetWinner R x) :
    x ∈ C R := by
  classical
  by_contra hxnot
  have hxnot_nice : x ∉ niceSet C R := fun h ↦ hxnot (isWeakTopConsistent_iff.mp hWTC R h)
  rw [mem_niceSet_iff] at hxnot_nice
  push Not at hxnot_nice
  obtain ⟨y, hyx, hxnot_top⟩ := hxnot_nice
  have hxy : x ≠ y := hyx.symm
  have hsub := topShiftProfile_subset_pair_of_isTopMonotone_of_isTopRational hTM hTR R hxy
  have hCRxy : C (topShiftProfile R x y) = {y} := by
    obtain ⟨w, hw⟩ := C.apply_nonempty (topShiftProfile R x y)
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
  have hle : strictPrefCount R y x ≤ strictPrefCount R x y :=
    isCondorcetWinner_iff.mp hx y hyx
  obtain ⟨π, Q, U, hQ_top, hQ_eqOn, hU_def, hU_top, hU_eq, hU_lt⟩ :=
    exists_topShift_swap_profile R hxy hle
  have hQ_two : IsTwoProfile Q :=
    isTwoProfile_iff_exists_eq_topShiftProfile.mpr ⟨x, y, hxy, hQ_top⟩
  have hCQ : C Q = {y} := by
    rw [hQ_top, apply_topShiftProfile_eq_of_eqOn_pair hTM hTR Q R hxy
      (fun i a ha b hb ↦ (hQ_eqOn i a ha b hb).symm), hCRxy]
  obtain ⟨hTN, hTA⟩ := isTopSymmetric_iff.mp hTS
  let H : N → WeakOrderPref A := relabelProfile (Equiv.swap x y) Q
  have hCH : C H = {x} := by
    rw [isTopNeutral_iff.mp hTN Q hQ_two (Equiv.swap x y), hCQ, Set.image_singleton,
      Equiv.swap_apply_right]
  have hCU : C U = {x} := by
    rw [hU_def, isTopAnonymous_iff.mp hTA H (hQ_two.relabelProfile (Equiv.swap x y)) π, hCH]
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hAdd := (hU_lt hlt).1
    have hxU : x ∈ C (topShiftProfile U x y) := by
      rw [← hU_top, hCU]
      exact Set.mem_singleton x
    have hxR := (isTopMonotone_iff.mp hTM U (topShiftProfile R x y) hxy y hyx hxU hAdd).1
    rw [topShiftProfile_idem] at hxR
    exact hxnot_top hxR
  · rw [hU_eq heq, hCRxy] at hCU
    have : x ∈ ({y} : Set A) := by rw [hCU]; exact Set.mem_singleton x
    exact hxy (Set.mem_singleton_iff.mp this)

/-- An unrestricted social decision rule `C : SocialDecisionRule N A` is Condorcet-consistent if
and only if `C` satisfies top consistency (TC), top symmetry (TS), top monotonicity (TM), and top
rationality (TR). -/
theorem isCondorcetConsistent_iff
    {N A : Type*} [Finite N] [Nonempty N] (C : SocialDecisionRule N A) :
    IsCondorcetConsistent C ↔
      IsTopConsistent C ∧ IsTopSymmetric C ∧ IsTopMonotone C ∧ IsTopRational C := by
  classical
  constructor
  · intro hC
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine isTopConsistent_iff.mpr fun R hnice ↦ ?_
      have hnice_eq : niceSet C R = condorcetWinners R := by
        ext x
        rw [mem_niceSet_iff, mem_condorcetWinners_iff, isCondorcetWinner_iff]
        refine ⟨fun hx y hyx ↦ ?_, fun hx y hyx ↦ ?_⟩
        · have hx_mem := hx y hyx
          rw [apply_topShiftProfile_eq_condorcetWinners hC R hyx.symm] at hx_mem
          exact (mem_condorcetWinners_topShiftProfile_left_iff R hyx.symm).mp hx_mem
        · rw [apply_topShiftProfile_eq_condorcetWinners hC R hyx.symm]
          exact (mem_condorcetWinners_topShiftProfile_left_iff R hyx.symm).mpr (hx y hyx)
      rw [hnice_eq] at hnice ⊢
      exact GameTheory.isCondorcetConsistent_iff.mp hC R hnice
    · refine isTopSymmetric_iff.mpr ⟨isTopNeutral_iff.mpr ?_, isTopAnonymous_iff.mpr ?_⟩
      · intro R hR σ
        rw [GameTheory.isCondorcetConsistent_iff.mp hC (relabelProfile σ R)
            (hR.relabelProfile σ).condorcetWinners_nonempty,
          condorcetWinners_relabelProfile,
          GameTheory.isCondorcetConsistent_iff.mp hC R hR.condorcetWinners_nonempty]
      · intro R hR π
        rw [GameTheory.isCondorcetConsistent_iff.mp hC (permuteProfile π R)
            (hR.permuteProfile π).condorcetWinners_nonempty,
          condorcetWinners_permuteProfile,
          GameTheory.isCondorcetConsistent_iff.mp hC R hR.condorcetWinners_nonempty]
    · refine isTopMonotone_iff.mpr fun R Q {x y} hxy z hzx hxR hAdd ↦ ?_
      rw [apply_topShiftProfile_eq_condorcetWinners hC R hxy] at hxR
      rw [apply_topShiftProfile_eq_condorcetWinners hC Q hxy]
      have hle_R := (mem_condorcetWinners_topShiftProfile_left_iff R hxy).mp hxR
      have hmono := strictPrefCount_mono_of_isMaskinShift
        (isAdditionalSupport_iff.mp hAdd).1 y
      have hle_Q : strictPrefCount Q y x ≤ strictPrefCount Q x y := by omega
      refine ⟨(mem_condorcetWinners_topShiftProfile_left_iff Q hxy).mpr hle_Q, ?_⟩
      by_cases hzy : z = y
      · subst hzy
        have hlt := (strictPrefCount_lt_of_isAdditionalSupport hAdd).1
        rw [mem_condorcetWinners_topShiftProfile_right_iff Q hxy]
        omega
      · intro hzQ
        have hz_pair := condorcetWinners_topShiftProfile_subset_pair Q hzQ
        rcases Set.mem_insert_iff.mp hz_pair with rfl | hzy'
        · exact hzx rfl
        · exact hzy (Set.mem_singleton_iff.mp hzy')
    · refine isTopRational_iff.mpr fun R {x y} hxy ↦ ?_
      rw [apply_topShiftProfile_eq_condorcetWinners hC R hxy,
        Set.inter_eq_left.mpr (condorcetWinners_topShiftProfile_subset_pair R)]
      exact condorcetWinners_topShiftProfile_nonempty R hxy
  · rintro ⟨hTC, hTS, hTM, hTR⟩
    have hWTC := hTC.isWeakTopConsistent
    refine GameTheory.isCondorcetConsistent_iff.mpr fun R hCW ↦ ?_
    have hCW_sub : condorcetWinners R ⊆ C R := fun z hz ↦
      mem_of_isCondorcetWinner_of_axioms hWTC hTM hTS hTR (mem_condorcetWinners_iff.mp hz)
    obtain ⟨a, ha⟩ := hCW
    have ha_nice : a ∈ niceSet C R := by
      refine mem_niceSet_iff.mpr fun y hy ↦ ?_
      have ha_top : IsCondorcetWinner (topShiftProfile R a y) a :=
        mem_condorcetWinners_iff.mp
          ((mem_condorcetWinners_topShiftProfile_left_iff R hy.symm).mpr
            (isCondorcetWinner_iff.mp (mem_condorcetWinners_iff.mp ha) y hy))
      exact mem_of_isCondorcetWinner_of_axioms hWTC hTM hTS hTR ha_top
    have hCR_nice : C R = niceSet C R := isTopConsistent_iff.mp hTC R ⟨a, ha_nice⟩
    refine Set.Subset.antisymm (fun x hxC ↦ ?_) hCW_sub
    by_contra hxnot
    rw [mem_condorcetWinners_iff, isCondorcetWinner_iff] at hxnot
    push Not at hxnot
    obtain ⟨c, hcx, hlt⟩ := hxnot
    have hc_mem : c ∈ C (topShiftProfile R c x) := by
      have hc_cw : IsCondorcetWinner (topShiftProfile R c x) c :=
        mem_condorcetWinners_iff.mp
          ((mem_condorcetWinners_topShiftProfile_left_iff R hcx).mpr (Nat.le_of_lt hlt))
      exact mem_of_isCondorcetWinner_of_axioms hWTC hTM hTS hTR hc_cw
    have hx_mem : x ∈ C (topShiftProfile R c x) := by
      have hx_nice : x ∈ niceSet C R := hCR_nice ▸ hxC
      rw [topShiftProfile_comm]
      exact mem_niceSet_iff.mp hx_nice c hcx
    have hsub_cx := topShiftProfile_subset_pair_of_isTopMonotone_of_isTopRational hTM hTR R hcx
    have hCRcx : C (topShiftProfile R c x) = {c, x} := by
      refine Set.Subset.antisymm hsub_cx (fun z hz ↦ ?_)
      rcases Set.mem_insert_iff.mp hz with rfl | hzx
      · exact hc_mem
      · rwa [Set.mem_singleton_iff.mp hzx]
    obtain ⟨π, Q, U, hQ_top, hQ_eqOn, hU_def, hU_top, -, hU_lt⟩ :=
      exists_topShift_swap_profile R hcx (Nat.le_of_lt hlt)
    have hQ_two : IsTwoProfile Q :=
      isTwoProfile_iff_exists_eq_topShiftProfile.mpr ⟨c, x, hcx, hQ_top⟩
    have hCQ : C Q = {c, x} := by
      rw [hQ_top, apply_topShiftProfile_eq_of_eqOn_pair hTM hTR Q R hcx
        (fun i u hu v hv ↦ (hQ_eqOn i u hu v hv).symm), hCRcx]
    obtain ⟨hTN, hTA⟩ := isTopSymmetric_iff.mp hTS
    let H : N → WeakOrderPref A := relabelProfile (Equiv.swap c x) Q
    have hCH : C H = {c, x} := by
      rw [isTopNeutral_iff.mp hTN Q hQ_two (Equiv.swap c x), hCQ, Set.image_insert_eq,
        Set.image_singleton, Equiv.swap_apply_left, Equiv.swap_apply_right, Set.pair_comm]
    have hCU : C U = {c, x} := by
      rw [hU_def, isTopAnonymous_iff.mp hTA H (hQ_two.relabelProfile (Equiv.swap c x)) π, hCH]
    have hAdd : IsAdditionalSupport (topShiftProfile R c x) U x c := (hU_lt hlt).2
    have hx_top : x ∈ C (topShiftProfile (topShiftProfile R c x) x c) := by
      rwa [topShiftProfile_comm (topShiftProfile R c x) x c, topShiftProfile_idem]
    have hc_not := (isTopMonotone_iff.mp hTM (topShiftProfile R c x) U hcx.symm c hcx
      hx_top hAdd).2
    rw [topShiftProfile_comm U x c, ← hU_top, hCU] at hc_not
    exact hc_not (by simp)

/-! ### Canonical Condorcet-Consistent Rule and Non-Vacuity Witness -/

/-- Canonical Condorcet-consistent social decision rule returning `condorcetWinners R` whenever
nonempty and `Set.univ` otherwise. -/
def condorcetFallbackSDR (N A : Type*) [Nonempty A] :
    SocialDecisionRule N A where
  toFun R := {a : A | (condorcetWinners R).Nonempty → a ∈ condorcetWinners R}
  nonempty' R := by
    by_cases h : (condorcetWinners R).Nonempty
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun _ ↦ ha⟩
    · obtain ⟨a⟩ := ‹Nonempty A›
      exact ⟨a, fun hne ↦ absurd hne h⟩

@[simp]
theorem mem_condorcetFallbackSDR_iff {N A : Type*} [Nonempty A]
    {R : N → WeakOrderPref A} {a : A} :
    a ∈ condorcetFallbackSDR N A R ↔
      ((condorcetWinners R).Nonempty → a ∈ condorcetWinners R) := by rfl

theorem condorcetFallbackSDR_apply_of_nonempty {N A : Type*} [Nonempty A]
    {R : N → WeakOrderPref A} (h : (condorcetWinners R).Nonempty) :
    condorcetFallbackSDR N A R = condorcetWinners R := by
  ext a
  simp [h]

theorem condorcetFallbackSDR_apply_of_empty {N A : Type*} [Nonempty A]
    {R : N → WeakOrderPref A} (h : condorcetWinners R = ∅) :
    condorcetFallbackSDR N A R = Set.univ := by
  ext a
  simp [h]

/-- `condorcetFallbackSDR N A` is Condorcet-consistent on any nonempty alternative set `A`. -/
theorem isCondorcetConsistent_condorcetFallbackSDR (N A : Type*) [Nonempty A] :
    IsCondorcetConsistent (condorcetFallbackSDR N A) :=
  GameTheory.isCondorcetConsistent_iff.mpr fun _ h ↦ condorcetFallbackSDR_apply_of_nonempty h

/-- Concrete non-vacuity witness on three voters and three alternatives:
`condorcetFallbackSDR (Fin 3) (Fin 3)` is Condorcet-consistent and simultaneously satisfies top
consistency, top symmetry, top monotonicity, and top rationality. -/
theorem condorcetFallbackSDR_finThree_axioms :
    IsCondorcetConsistent (condorcetFallbackSDR (Fin 3) (Fin 3)) ∧
      IsTopConsistent (condorcetFallbackSDR (Fin 3) (Fin 3)) ∧
      IsTopSymmetric (condorcetFallbackSDR (Fin 3) (Fin 3)) ∧
      IsTopMonotone (condorcetFallbackSDR (Fin 3) (Fin 3)) ∧
      IsTopRational (condorcetFallbackSDR (Fin 3) (Fin 3)) := by
  have hCC := isCondorcetConsistent_condorcetFallbackSDR (Fin 3) (Fin 3)
  exact ⟨hCC, (isCondorcetConsistent_iff (condorcetFallbackSDR (Fin 3) (Fin 3))).mp hCC⟩

end Papers.arxiv_2111_14417
