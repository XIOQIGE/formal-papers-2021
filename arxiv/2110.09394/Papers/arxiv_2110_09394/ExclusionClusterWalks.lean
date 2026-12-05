module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09394.ExclusionClusterDefs
public import Papers.arxiv_2110_09394.ExclusionClusterDet
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed Exclusion Walks, Jump Profiles, and Canonical Walks

This module defines closed `g`-exclusion walks and their canonical jump-profile decompositions,
establishing the trace formula `trace_openExclusionMatrix_eq_sum_canonWalks`, the singleton walk
count `card_canonWalks_singleton`, flow conservation (`flow_conservation_lt`,
`flow_conservation_vloop`), and cyclic shift invariance (`canonWalks_shift_invariant`).

All proofs in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_09394

open Finset

/-! ### Closed exclusion walks, jump profiles, and canonical walks -/

/-- A closed walk of length `L` with `+1` up-steps and `-(g - 1)` jump steps. -/
def IsClosedWalk (g L : ℕ) (w : Fin L → ℕ) : Prop :=
  ∀ t : Fin L, w (stepSucc t) = w t + 1 ∨ w t = w (stepSucc t) + (g - 1)

/-- Definitional unfolding of `IsClosedWalk`. -/
theorem IsClosedWalk_def (g L : ℕ) (w : Fin L → ℕ) :
    IsClosedWalk g L w ↔
      ∀ t : Fin L, w (stepSucc t) = w t + 1 ∨ w t = w (stepSucc t) + (g - 1) :=
  Iff.rfl

/-- Decidability of `IsClosedWalk g L`. -/
instance instDecidablePredIsClosedWalk (g L : ℕ) : DecidablePred (IsClosedWalk g L) :=
  fun w ↦ decidable_of_iff
    (∀ t : Fin L, w (stepSucc t) = w t + 1 ∨ w t = w (stepSucc t) + (g - 1))
    (IsClosedWalk_def g L w).symm

/-- The finset of time indices `t` at which `w` takes a downward jump of size `g - 1`. -/
def jumpSteps (g L : ℕ) (w : Fin L → ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun t : Fin L ↦ w t = w (stepSucc t) + (g - 1)

/-- Definitional unfolding of `jumpSteps`. -/
theorem jumpSteps_def (g L : ℕ) (w : Fin L → ℕ) :
    jumpSteps g L w = Finset.univ.filter fun t : Fin L ↦ w t = w (stepSucc t) + (g - 1) := by
  rfl

/-- Membership characterization for `jumpSteps g L w`. -/
@[simp]
theorem mem_jumpSteps_iff {g L : ℕ} {w : Fin L → ℕ} {t : Fin L} :
    t ∈ jumpSteps g L w ↔ w t = w (stepSucc t) + (g - 1) := by
  simp [jumpSteps_def]

/-- Total jump count identity for a closed `g`-exclusion walk of length `L`. -/
theorem jumpSteps_card_mul {g L : ℕ} (hg : 2 ≤ g) {w : Fin L → ℕ}
    (hw : IsClosedWalk g L w) : (jumpSteps g L w).card * g = L := by
  have hw' := (IsClosedWalk_def g L w).mp hw
  have hzero : ∑ t : Fin L, ((w (stepSucc t) : ℤ) - (w t : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ t : Fin L, (w (stepSucc t) : ℤ) = ∑ t : Fin L, (w t : ℤ) :=
      Fintype.sum_bijective stepSucc (stepSucc_bijective L) _ _ fun _ ↦ rfl
    rw [hshift, sub_self]
  have hval : ∑ t : Fin L, ((w (stepSucc t) : ℤ) - (w t : ℤ)) =
      ∑ t : Fin L, (if t ∈ jumpSteps g L w then -(g - 1 : ℤ) else (1 : ℤ)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hj : t ∈ jumpSteps g L w
    · have hj' : w t = w (stepSucc t) + (g - 1) := mem_jumpSteps_iff.mp hj
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
      have hg1 : 1 ≤ g := by omega
      zify [hg1] at hj' ⊢; linarith
    · have hj' : w t ≠ w (stepSucc t) + (g - 1) := fun h ↦ hj (mem_jumpSteps_iff.mpr h)
      have hup : w (stepSucc t) = w t + 1 := (hw' t).resolve_right hj'
      rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
      zify at hup ⊢; linarith
  rw [hval, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hzero
  have hfilt1 : (Finset.univ.filter (fun t : Fin L ↦ t ∈ jumpSteps g L w)).card =
      (jumpSteps g L w).card := by
    congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hfilt2 : (Finset.univ.filter (fun t : Fin L ↦ t ∉ jumpSteps g L w)).card =
      L - (jumpSteps g L w).card := by
    rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, hfilt1, Finset.card_univ,
      Fintype.card_fin]
  rw [hfilt1, hfilt2] at hzero
  have hle : (jumpSteps g L w).card ≤ L := by simpa using Finset.card_le_univ (jumpSteps g L w)
  have h0' : (((jumpSteps g L w).card : ℤ) * -(g - 1 : ℤ)) +
      ((L - (jumpSteps g L w).card : ℕ) : ℤ) = 0 := by
    simpa [mul_comm] using hzero
  zify [hle] at h0'
  have hmul : ((jumpSteps g L w).card : ℤ) * (g : ℤ) = (L : ℤ) := by linarith
  exact_mod_cast hmul

/-- The finset of jump landing sites `w (stepSucc t)` of a walk `w`. -/
def landingSites (g L : ℕ) (w : Fin L → ℕ) : Finset ℕ :=
  (jumpSteps g L w).image fun t ↦ w (stepSucc t)

/-- Definitional unfolding of `landingSites`. -/
theorem landingSites_def (g L : ℕ) (w : Fin L → ℕ) :
    landingSites g L w = (jumpSteps g L w).image fun t ↦ w (stepSucc t) := by
  rfl

/-- Membership characterization for `landingSites g L w`. -/
@[simp]
theorem mem_landingSites_iff {g L : ℕ} {w : Fin L → ℕ} {x : ℕ} :
    x ∈ landingSites g L w ↔
      ∃ t : Fin L, w t = w (stepSucc t) + (g - 1) ∧ w (stepSucc t) = x := by
  simp [landingSites_def, jumpSteps_def]

/-- Nonemptiness of `landingSites` for a closed `g`-exclusion walk of length `g * n` (`n ≥ 1`). -/
theorem landingSites_nonempty {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n)
    {w : Fin (g * n) → ℕ} (hw : IsClosedWalk g (g * n) w) :
    (landingSites g (g * n) w).Nonempty := by
  have hcard := jumpSteps_card_mul hg hw
  have hpos : 0 < (jumpSteps g (g * n) w).card := by nlinarith
  exact (Finset.card_pos.mp hpos).image _

/-- Minimum landing site of a closed walk `w`. -/
def minJumpSite (g n : ℕ) (w : Fin (g * n) → ℕ)
    (hne : (landingSites g (g * n) w).Nonempty) : ℕ :=
  (landingSites g (g * n) w).min' hne

/-- Definitional unfolding of `minJumpSite`. -/
theorem minJumpSite_def (g n : ℕ) (w : Fin (g * n) → ℕ)
    (hne : (landingSites g (g * n) w).Nonempty) :
    minJumpSite g n w hne = (landingSites g (g * n) w).min' hne := by
  rfl

/-- Maximum landing site of a closed walk `w`. -/
def maxJumpSite (g n : ℕ) (w : Fin (g * n) → ℕ)
    (hne : (landingSites g (g * n) w).Nonempty) : ℕ :=
  (landingSites g (g * n) w).max' hne

/-- Definitional unfolding of `maxJumpSite`. -/
theorem maxJumpSite_def (g n : ℕ) (w : Fin (g * n) → ℕ)
    (hne : (landingSites g (g * n) w).Nonempty) :
    maxJumpSite g n w hne = (landingSites g (g * n) w).max' hne := by
  rfl

/-- The jump-multiplicity list of `w` from `minJumpSite` to `maxJumpSite`. -/
def jumpList (g n : ℕ) (w : Fin (g * n) → ℕ)
    (hne : (landingSites g (g * n) w).Nonempty) : List ℕ :=
  let k₀ := minJumpSite g n w hne
  let k₁ := maxJumpSite g n w hne
  List.ofFn fun r : Fin (k₁ - k₀ + 1) ↦
    ((jumpSteps g (g * n) w).filter fun t ↦ w (stepSucc t) = k₀ + r.val).card

/-- Definitional unfolding of `jumpList`. -/
theorem jumpList_def (g n : ℕ) (w : Fin (g * n) → ℕ)
    (hne : (landingSites g (g * n) w).Nonempty) :
    jumpList g n w hne =
      let k₀ := minJumpSite g n w hne
      let k₁ := maxJumpSite g n w hne
      List.ofFn fun r : Fin (k₁ - k₀ + 1) ↦
        ((jumpSteps g (g * n) w).filter fun t ↦ w (stepSucc t) = k₀ + r.val).card := by
  rfl

/-- Length of `jumpList g n w hne`. -/
theorem jumpList_length {g n : ℕ} (w : Fin (g * n) → ℕ)
    (hne : (landingSites g (g * n) w).Nonempty) :
    (jumpList g n w hne).length = maxJumpSite g n w hne - minJumpSite g n w hne + 1 := by
  simp [jumpList_def]

/-- Entrywise formula for `jumpList g n w hne` within its length. -/
theorem jumpList_getD {g n : ℕ} (w : Fin (g * n) → ℕ)
    (hne : (landingSites g (g * n) w).Nonempty) {r : ℕ}
    (hr : r < maxJumpSite g n w hne - minJumpSite g n w hne + 1) :
    (jumpList g n w hne).getD r 0 =
      ((jumpSteps g (g * n) w).filter fun t ↦
        w (stepSucc t) = minJumpSite g n w hne + r).card := by
  rw [jumpList_def, List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_ofFn]

/-- The minimum landing site belongs to `landingSites`. -/
theorem minJumpSite_mem {g n : ℕ} (w : Fin (g * n) → ℕ)
    (hne : (landingSites g (g * n) w).Nonempty) :
    minJumpSite g n w hne ∈ landingSites g (g * n) w :=
  Finset.min'_mem _ hne

/-- The maximum landing site belongs to `landingSites`. -/
theorem maxJumpSite_mem {g n : ℕ} (w : Fin (g * n) → ℕ)
    (hne : (landingSites g (g * n) w).Nonempty) :
    maxJumpSite g n w hne ∈ landingSites g (g * n) w :=
  Finset.max'_mem _ hne

/-- Every landing site is at least `minJumpSite`. -/
theorem minJumpSite_le {g n : ℕ} (w : Fin (g * n) → ℕ)
    (hne : (landingSites g (g * n) w).Nonempty) {x : ℕ}
    (hx : x ∈ landingSites g (g * n) w) : minJumpSite g n w hne ≤ x :=
  Finset.min'_le _ _ hx

/-- Every landing site is at most `maxJumpSite`. -/
theorem le_maxJumpSite {g n : ℕ} (w : Fin (g * n) → ℕ)
    (hne : (landingSites g (g * n) w).Nonempty) {x : ℕ}
    (hx : x ∈ landingSites g (g * n) w) : x ≤ maxJumpSite g n w hne :=
  Finset.le_max' _ _ hx

/-- When `minJumpSite = 0` and `jumpList = l`, the number of jumps landing at `r` equals
`l.getD r 0` for every `r : ℕ`. -/
theorem jumpSteps_filter_card_eq_getD {g n : ℕ} {w : Fin (g * n) → ℕ}
    (hne : (landingSites g (g * n) w).Nonempty)
    (hmin : minJumpSite g n w hne = 0) {l : List ℕ} (hjl : jumpList g n w hne = l)
    (r : ℕ) :
    ((jumpSteps g (g * n) w).filter fun t ↦ w (stepSucc t) = r).card = l.getD r 0 := by
  by_cases hr : r < maxJumpSite g n w hne - minJumpSite g n w hne + 1
  · rw [← hjl, jumpList_getD w hne hr, hmin, zero_add]
  · have hlen : l.length ≤ r := by
      rw [← hjl, jumpList_length, hmin]; omega
    rw [List.getD_eq_default _ _ hlen]
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rw [Finset.mem_filter] at ht
    have hmem : w (stepSucc t) ∈ landingSites g (g * n) w :=
      landingSites_def g (g * n) w ▸ Finset.mem_image.mpr ⟨t, ht.1, rfl⟩
    have hle := le_maxJumpSite w hne hmem
    rw [ht.2] at hle
    rw [hmin] at hr
    omega

/-- Characterizes `minJumpSite = 0` and `jumpList = l` from the jump multiplicities at all
landing sites when `l` is a `g`-composition. -/
theorem exists_minJumpSite_zero_jumpList_eq {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n)
    {w : Fin (g * n) → ℕ} (hw : IsClosedWalk g (g * n) w) {l : List ℕ}
    (hl : IsGComposition g n l)
    (hcnt : ∀ r : ℕ, ((jumpSteps g (g * n) w).filter fun t ↦ w (stepSucc t) = r).card =
      l.getD r 0) :
    ∃ hne : (landingSites g (g * n) w).Nonempty,
      minJumpSite g n w hne = 0 ∧ jumpList g n w hne = l := by
  have hne := landingSites_nonempty hg hn hw
  obtain ⟨hl_ne, hl_hd, hl_last, _, _⟩ := (IsGComposition_def g n l).mp hl
  have hl_len : 1 ≤ l.length := List.length_pos_of_ne_nil hl_ne
  have h0_pos : 0 < l.getD 0 0 := by
    rcases List.exists_cons_of_ne_nil hl_ne with ⟨a, as, rfl⟩
    simp only [List.head?_cons, ne_eq, Option.some.injEq] at hl_hd
    simp; omega
  have hlast_pos : 0 < l.getD (l.length - 1) 0 := by
    rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?]
    cases h : l.getLast? with
    | none => exact (hl_ne (List.getLast?_eq_none_iff.mp h)).elim
    | some x =>
      simp only [Option.getD_some]
      have hx0 : x ≠ 0 := fun hx ↦ hl_last (h.trans (congrArg some hx))
      omega
  have hmem_of_pos : ∀ r : ℕ, 0 < l.getD r 0 → r ∈ landingSites g (g * n) w := by
    intro r hr
    rw [← hcnt r] at hr
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hr
    rw [Finset.mem_filter] at ht
    exact landingSites_def g (g * n) w ▸ Finset.mem_image.mpr ⟨t, ht.1, ht.2⟩
  have hmem0 : 0 ∈ landingSites g (g * n) w := hmem_of_pos 0 h0_pos
  have hmem_last : l.length - 1 ∈ landingSites g (g * n) w :=
    hmem_of_pos (l.length - 1) hlast_pos
  have hmin0 : minJumpSite g n w hne = 0 :=
    Nat.eq_zero_of_le_zero (minJumpSite_le w hne hmem0)
  have hmax_le : maxJumpSite g n w hne ≤ l.length - 1 := by
    have hm := maxJumpSite_mem w hne
    rw [landingSites_def, Finset.mem_image] at hm
    rcases hm with ⟨t, ht, hwt⟩
    have hpos : 0 < ((jumpSteps g (g * n) w).filter
        fun u ↦ w (stepSucc u) = maxJumpSite g n w hne).card :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hwt⟩⟩
    rw [hcnt] at hpos
    by_contra hgt
    have hge : l.length ≤ maxJumpSite g n w hne := by omega
    rw [List.getD_eq_default _ _ hge] at hpos
    omega
  have hmax_eq : maxJumpSite g n w hne = l.length - 1 :=
    le_antisymm hmax_le (le_maxJumpSite w hne hmem_last)
  refine ⟨hne, hmin0, ?_⟩
  apply List.ext_getElem
  · rw [jumpList_length, hmin0, hmax_eq]; omega
  · intro r hr1 hr2
    rw [← List.getD_eq_getElem _ 0 hr1, ← List.getD_eq_getElem _ 0 hr2]
    rw [jumpList_getD w hne (by rw [← jumpList_length w hne]; exact hr1), hmin0, zero_add, hcnt r]

private theorem stepSucc_add_eq {L : ℕ} (hL : 1 ≤ L) (t : Fin L) :
    stepSucc t = t + ⟨1 % L, Nat.mod_lt _ hL⟩ := by
  apply Fin.ext
  change (stepSucc t).val = (t.val + 1 % L) % L
  rw [stepSucc_val, Nat.add_mod t.val 1, Nat.mod_eq_of_lt t.isLt]

/-- For a closed `g`-exclusion walk `w`, `jumpList` is always a `g`-composition of `n`. -/
theorem jumpList_isGComposition {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n)
    {w : Fin (g * n) → ℕ} (hw : IsClosedWalk g (g * n) w) :
    IsGComposition g n (jumpList g n w (landingSites_nonempty hg hn hw)) := by
  have hw' := (IsClosedWalk_def g (g * n) w).mp hw
  have hne := landingSites_nonempty hg hn hw
  have hgn : 1 ≤ g * n := by nlinarith
  let k₀ := minJumpSite g n w hne
  let k₁ := maxJumpSite g n w hne
  have hk₀_mem : k₀ ∈ landingSites g (g * n) w := minJumpSite_mem w hne
  have hk₁_mem : k₁ ∈ landingSites g (g * n) w := maxJumpSite_mem w hne
  have hk₀_le_k₁ : k₀ ≤ k₁ := minJumpSite_le w hne hk₁_mem
  have hcard_n : (jumpSteps g (g * n) w).card = n :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < g)
      ((jumpSteps_card_mul hg hw).trans (mul_comm g n))
  have hget : ∀ r < k₁ - k₀ + 1,
      (jumpList g n w hne).getD r 0 =
        ((jumpSteps g (g * n) w).filter fun t ↦ w (stepSucc t) = k₀ + r).card :=
    fun _ hr ↦ jumpList_getD w hne hr
  have hk₀_pos : 0 < ((jumpSteps g (g * n) w).filter fun t ↦ w (stepSucc t) = k₀).card := by
    rw [landingSites_def] at hk₀_mem
    rcases Finset.mem_image.mp hk₀_mem with ⟨t, ht, hwt⟩
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hwt⟩⟩
  have hk₁_pos : 0 < ((jumpSteps g (g * n) w).filter fun t ↦ w (stepSucc t) = k₁).card := by
    rw [landingSites_def] at hk₁_mem
    rcases Finset.mem_image.mp hk₁_mem with ⟨t, ht, hwt⟩
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hwt⟩⟩
  rw [IsGComposition_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [jumpList_def]; simp
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [jumpList_length]; omega)]
    intro h; injection h with h0
    rw [← List.getD_eq_getElem _ 0 (by rw [jumpList_length]; omega),
      hget 0 (Nat.succ_pos _), add_zero] at h0
    omega
  · rw [List.getLast?_eq_getElem?, jumpList_length,
      List.getElem?_eq_getElem (by rw [jumpList_length]; omega)]
    intro h; injection h with hlast
    have hlast_idx : maxJumpSite g n w hne - minJumpSite g n w hne + 1 - 1 = k₁ - k₀ := by
      change k₁ - k₀ + 1 - 1 = k₁ - k₀; omega
    rw [← List.getD_eq_getElem _ 0 (by rw [jumpList_length]; omega), hlast_idx,
      hget (k₁ - k₀) (by omega), Nat.add_sub_cancel' hk₀_le_k₁] at hlast
    omega
  · rw [jumpList_def, List.sum_ofFn]
    have hpart :
        (∑ r : Fin (k₁ - k₀ + 1),
            ((jumpSteps g (g * n) w).filter fun t ↦ w (stepSucc t) = k₀ + r.val).card) =
          (jumpSteps g (g * n) w).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext t
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        refine ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ ?_⟩
        have hmem : w (stepSucc t) ∈ landingSites g (g * n) w :=
          landingSites_def g (g * n) w ▸ Finset.mem_image.mpr ⟨t, ht, rfl⟩
        have h1 := minJumpSite_le w hne hmem
        have h2 := le_maxJumpSite w hne hmem
        refine ⟨⟨w (stepSucc t) - k₀, by omega⟩,
          ht, by dsimp only; omega⟩
      · intro r₁ _ r₂ _ hne'
        rw [Function.onFun, Finset.disjoint_left]
        intro t ht₁ ht₂; simp only [Finset.mem_filter] at ht₁ ht₂
        exact hne' (Fin.ext (by omega))
    rw [hpart, hcard_n]
  · intro i hi
    have hlen : (jumpList g n w hne).length = k₁ - k₀ + 1 := jumpList_length w hne
    rw [hlen] at hi
    by_contra hnone; push Not at hnone
    have hi1 : 1 ≤ i := by
      by_contra hi0; have hi0' : i = 0 := by omega
      have h0 := hnone 0 (by omega)
      rw [hi0', zero_add, hget 0 (by omega), add_zero] at h0
      omega
    rw [landingSites_def] at hk₀_mem hk₁_mem
    rcases Finset.mem_image.mp hk₀_mem with ⟨t₀, _, ht₀⟩
    rcases Finset.mem_image.mp hk₁_mem with ⟨t₁, ht₁, ht₁_val⟩
    have ht₁_jump : w t₁ = k₁ + (g - 1) := by
      have := mem_jumpSteps_iff.mp ht₁; omega
    let iter : ℕ → Fin (g * n) → Fin (g * n) :=
      fun d u ↦ ⟨(u.val + d) % (g * n), Nat.mod_lt _ hgn⟩
    have hiter0 : ∀ u, iter 0 u = u := fun u ↦
      Fin.ext (by change (u.val + 0) % (g * n) = u.val; rw [add_zero, Nat.mod_eq_of_lt u.isLt])
    have hitersucc : ∀ d u, iter (d + 1) u = stepSucc (iter d u) := fun d u ↦ by
      apply Fin.ext; simp only [stepSucc_val, iter]
      rw [Nat.add_mod ((u.val + d) % (g * n)) 1, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hinv : ∀ d : ℕ, k₀ + i + (g - 1) ≤ w (iter d t₁) := by
      intro d
      induction d with
      | zero => rw [hiter0]; omega
      | succ d ihd =>
        rw [hitersucc]
        set u := iter d t₁
        rcases hw' u with hup | hjump
        · omega
        · have hge : k₀ + i ≤ w (stepSucc u) := by omega
          by_contra hlt
          have hzero := hnone (w (stepSucc u) - (k₀ + i)) (by omega)
          rw [hget _ (by omega)] at hzero
          have hmem : u ∈ (jumpSteps g (g * n) w).filter
              (fun t ↦ w (stepSucc t) = k₀ + (i + (w (stepSucc u) - (k₀ + i)))) :=
            Finset.mem_filter.mpr ⟨mem_jumpSteps_iff.mpr hjump, by omega⟩
          have hpos := Finset.card_pos.mpr ⟨u, hmem⟩
          omega
    let t0s := stepSucc t₀
    let d := (t0s.val + g * n - t₁.val) % (g * n)
    have hreach_idx : iter d t₁ = t0s := by
      apply Fin.ext
      change (t₁.val + ((t0s.val + g * n - t₁.val) % (g * n))) % (g * n) = t0s.val
      rw [Nat.add_mod t₁.val, Nat.mod_mod, ← Nat.add_mod]
      have h1 : t₁.val ≤ t0s.val + g * n := by have := t₁.isLt; omega
      rw [Nat.add_sub_cancel' h1, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod,
        Nat.mod_eq_of_lt t0s.isLt]
    have hreach := hinv d
    rw [hreach_idx] at hreach
    change k₀ + i + (g - 1) ≤ w (stepSucc t₀) at hreach
    rw [ht₀] at hreach; omega

/-- Every vertex height of a closed `g`-exclusion walk lies between `minJumpSite` and
`maxJumpSite + (g - 1)`. -/
theorem walk_vertex_bounds {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n)
    {w : Fin (g * n) → ℕ} (hw : IsClosedWalk g (g * n) w) :
    let hne := landingSites_nonempty hg hn hw
    ∀ t : Fin (g * n),
      minJumpSite g n w hne ≤ w t ∧ w t ≤ maxJumpSite g n w hne + (g - 1) := by
  intro hne t
  have hw' := (IsClosedWalk_def g (g * n) w).mp hw
  have hgn : 0 < g * n := by nlinarith
  have huniv : (Finset.univ : Finset (Fin (g * n))).Nonempty := ⟨⟨0, hgn⟩, Finset.mem_univ _⟩
  obtain ⟨tmin, _, htmin⟩ := Finset.exists_min_image Finset.univ w huniv
  obtain ⟨tmax, _, htmax⟩ := Finset.exists_max_image Finset.univ w huniv
  have : NeZero (g * n) := ⟨by omega⟩
  let oneF : Fin (g * n) := ⟨1 % (g * n), Nat.mod_lt _ hgn⟩
  have hpred : stepSucc (tmin - oneF) = tmin := by rw [stepSucc_add_eq hgn, sub_add_cancel]
  have htmin_jump : tmin - oneF ∈ jumpSteps g (g * n) w := by
    refine mem_jumpSteps_iff.mpr ?_
    rcases hw' (tmin - oneF) with hup | hjump
    · rw [hpred] at hup; have hle := htmin (tmin - oneF) (Finset.mem_univ _); omega
    · exact hjump
  have hmin_le : minJumpSite g n w hne ≤ w tmin := by
    refine minJumpSite_le w hne (landingSites_def g (g * n) w ▸
      Finset.mem_image.mpr ⟨tmin - oneF, htmin_jump, ?_⟩)
    rw [hpred]
  have htmax_jump : tmax ∈ jumpSteps g (g * n) w := by
    refine mem_jumpSteps_iff.mpr ?_
    rcases hw' tmax with hup | hjump
    · have hle := htmax (stepSucc tmax) (Finset.mem_univ _); omega
    · exact hjump
  have hmax_le : w tmax ≤ maxJumpSite g n w hne + (g - 1) := by
    have hj := mem_jumpSteps_iff.mp htmax_jump
    have hle := le_maxJumpSite w hne (landingSites_def g (g * n) w ▸
      Finset.mem_image.mpr ⟨tmax, htmax_jump, rfl⟩)
    omega
  exact ⟨le_trans hmin_le (htmin t (Finset.mem_univ _)),
    le_trans (htmax t (Finset.mem_univ _)) hmax_le⟩

/-- The finset of canonical closed walks of length `g * n` having minimum landing site `0` and
jump profile `l`. -/
def canonWalks (g n : ℕ) (l : List ℕ) :
    Finset (Fin (g * n) → Fin (l.length + g - 1)) :=
  Finset.univ.filter fun w ↦
    IsClosedWalk g (g * n) (fun t ↦ (w t).val) ∧
      ∃ hne : (landingSites g (g * n) (fun t ↦ (w t).val)).Nonempty,
        minJumpSite g n (fun t ↦ (w t).val) hne = 0 ∧
          jumpList g n (fun t ↦ (w t).val) hne = l

/-- Definitional unfolding of `canonWalks`. -/
theorem canonWalks_def (g n : ℕ) (l : List ℕ) :
    canonWalks g n l =
      Finset.univ.filter fun w ↦
        IsClosedWalk g (g * n) (fun t ↦ (w t).val) ∧
          ∃ hne : (landingSites g (g * n) (fun t ↦ (w t).val)).Nonempty,
            minJumpSite g n (fun t ↦ (w t).val) hne = 0 ∧
              jumpList g n (fun t ↦ (w t).val) hne = l := by
  rfl

/-- Membership characterization for `canonWalks g n l`. -/
@[simp]
theorem mem_canonWalks_iff {g n : ℕ} {l : List ℕ}
    {w : Fin (g * n) → Fin (l.length + g - 1)} :
    w ∈ canonWalks g n l ↔
      IsClosedWalk g (g * n) (fun t ↦ (w t).val) ∧
        ∃ hne : (landingSites g (g * n) (fun t ↦ (w t).val)).Nonempty,
          minJumpSite g n (fun t ↦ (w t).val) hne = 0 ∧
            jumpList g n (fun t ↦ (w t).val) hne = l := by
  simp [canonWalks_def]

/-- Vertical translation `w ↦ c + w` shifts `jumpSteps`, `minJumpSite`, `maxJumpSite`, and
preserves `jumpList`. -/
theorem shift_walk_profile {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) (c : ℕ)
    {w₀ : Fin (g * n) → ℕ} (hw₀ : IsClosedWalk g (g * n) w₀) :
    let w : Fin (g * n) → ℕ := fun t ↦ c + w₀ t
    ∃ (_ : IsClosedWalk g (g * n) w)
      (hne₀ : (landingSites g (g * n) w₀).Nonempty)
      (hne : (landingSites g (g * n) w).Nonempty),
      jumpSteps g (g * n) w = jumpSteps g (g * n) w₀ ∧
      minJumpSite g n w hne = c + minJumpSite g n w₀ hne₀ ∧
      maxJumpSite g n w hne = c + maxJumpSite g n w₀ hne₀ ∧
      jumpList g n w hne = jumpList g n w₀ hne₀ := by
  intro w
  have hw₀' := (IsClosedWalk_def g (g * n) w₀).mp hw₀
  have hw : IsClosedWalk g (g * n) w := (IsClosedWalk_def g (g * n) w).mpr fun t ↦ by
    rcases hw₀' t with hup | hjump <;> [left; right] <;> dsimp [w] <;> omega
  have hne₀ := landingSites_nonempty hg hn hw₀
  have hne := landingSites_nonempty hg hn hw
  have hjs : jumpSteps g (g * n) w = jumpSteps g (g * n) w₀ := by
    ext t; simp only [mem_jumpSteps_iff, w]; omega
  have hls : landingSites g (g * n) w = (landingSites g (g * n) w₀).image (c + ·) := by
    ext x; simp only [landingSites_def, hjs, Finset.mem_image]
    exact ⟨fun ⟨t, ht, hx⟩ ↦ ⟨w₀ (stepSucc t), ⟨t, ht, rfl⟩, hx⟩,
      fun ⟨_, ⟨t, ht, rfl⟩, hx⟩ ↦ ⟨t, ht, hx⟩⟩
  have hmin : minJumpSite g n w hne = c + minJumpSite g n w₀ hne₀ := by
    apply le_antisymm
    · rw [minJumpSite_def]; refine Finset.min'_le _ _ ?_
      rw [hls]; exact Finset.mem_image.mpr ⟨_, minJumpSite_mem w₀ hne₀, rfl⟩
    · rw [minJumpSite_def]; refine Finset.le_min' _ hne _ fun x hx ↦ ?_
      rw [hls] at hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      exact Nat.add_le_add_left (minJumpSite_le w₀ hne₀ hy) c
  have hmax : maxJumpSite g n w hne = c + maxJumpSite g n w₀ hne₀ := by
    apply le_antisymm
    · rw [maxJumpSite_def]; refine Finset.max'_le _ hne _ fun x hx ↦ ?_
      rw [hls] at hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      exact Nat.add_le_add_left (le_maxJumpSite w₀ hne₀ hy) c
    · rw [maxJumpSite_def]; refine Finset.le_max' _ _ ?_
      rw [hls]; exact Finset.mem_image.mpr ⟨_, maxJumpSite_mem w₀ hne₀, rfl⟩
  have hjl : jumpList g n w hne = jumpList g n w₀ hne₀ := by
    have hdiff : maxJumpSite g n w hne - minJumpSite g n w hne + 1 =
        maxJumpSite g n w₀ hne₀ - minJumpSite g n w₀ hne₀ + 1 := by omega
    apply List.ext_getElem
    · rw [jumpList_length, jumpList_length, hdiff]
    · intro r hr1 hr2
      rw [← List.getD_eq_getElem _ 0 hr1, ← List.getD_eq_getElem _ 0 hr2]
      rw [jumpList_length] at hr1 hr2
      rw [jumpList_getD w hne hr1, jumpList_getD w₀ hne₀ hr2]
      congr 1; ext t; simp only [Finset.mem_filter]
      exact ⟨fun ⟨ht, heq⟩ ↦ ⟨hjs ▸ ht, by dsimp [w] at heq; rw [hmin] at heq; omega⟩,
        fun ⟨ht, heq⟩ ↦ ⟨hjs ▸ ht, by dsimp [w]; rw [hmin]; omega⟩⟩
  exact ⟨hw, hne₀, hne, hjs, hmin, hmax, hjl⟩

private theorem prod_openExclusionMatrix_eq_zero_of_not_walk {A : Type*} [CommRing A]
    {g q n : ℕ} (s : ℕ → A)
    {w : Fin (g * n) → Fin (q + g - 1)} (hw : ¬IsClosedWalk g (g * n) (fun t ↦ (w t).val)) :
    (∏ t : Fin (g * n), openExclusionMatrix g s q (w t) (w (stepSucc t))) = 0 := by
  rw [IsClosedWalk_def] at hw
  push Not at hw
  obtain ⟨t, ht⟩ := hw
  have hzero : openExclusionMatrix g s q (w t) (w (stepSucc t)) = 0 := by
    rw [openExclusionMatrix_apply]
    have h1 : (w t).val + 1 ≠ (w (stepSucc t)).val := fun h ↦ ht.1 h.symm
    have h2 : ¬(2 ≤ g ∧ (w t).val = (w (stepSucc t)).val + (g - 1)) := fun h ↦ ht.2 h.2
    rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
  exact Finset.prod_eq_zero (Finset.mem_univ t) hzero

private theorem prod_openExclusionMatrix_eq_of_isClosedWalk {A : Type*} [CommRing A]
    {g q n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) (s : ℕ → A)
    {w : Fin (g * n) → Fin (q + g - 1)} (hw : IsClosedWalk g (g * n) (fun t ↦ (w t).val)) :
    let hne := landingSites_nonempty hg hn hw
    let k₀ := minJumpSite g n (fun t ↦ (w t).val) hne
    let l := jumpList g n (fun t ↦ (w t).val) hne
    (∏ t : Fin (g * n), openExclusionMatrix g s q (w t) (w (stepSucc t))) =
      ∏ r ∈ Finset.range l.length, s (k₀ + 1 + r) ^ (l.getD r 0) := by
  intro hne k₀ l
  have hw' := (IsClosedWalk_def g (g * n) (fun t ↦ (w t).val)).mp hw
  set wf : Fin (g * n) → ℕ := fun t ↦ (w t).val
  set k₁ := maxJumpSite g n wf hne
  have hk₀_le_k₁ : k₀ ≤ k₁ := minJumpSite_le wf hne (maxJumpSite_mem wf hne)
  have hlen : l.length = k₁ - k₀ + 1 := jumpList_length wf hne
  have hstep : ∀ t : Fin (g * n),
      openExclusionMatrix g s q (w t) (w (stepSucc t)) =
        if t ∈ jumpSteps g (g * n) wf then s (wf (stepSucc t) + 1) else 1 := by
    intro t; rw [openExclusionMatrix_apply]
    by_cases hj : t ∈ jumpSteps g (g * n) wf
    · have hj' : wf t = wf (stepSucc t) + (g - 1) := mem_jumpSteps_iff.mp hj
      have hnot1 : wf t + 1 ≠ wf (stepSucc t) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨hg, hj'⟩).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
    · have hj' : wf t ≠ wf (stepSucc t) + (g - 1) := fun h ↦ hj (mem_jumpSteps_iff.mpr h)
      have hup : wf t + 1 = wf (stepSucc t) := ((hw' t).resolve_right hj').symm
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hup).elim), ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
  simp_rw [hstep]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hfilt : Finset.univ.filter (fun t : Fin (g * n) ↦ t ∈ jumpSteps g (g * n) wf) =
      jumpSteps g (g * n) wf := by ext t; simp
  rw [hfilt]
  have hpart : jumpSteps g (g * n) wf =
      (Finset.range l.length).biUnion
        fun r ↦ (jumpSteps g (g * n) wf).filter fun t ↦ wf (stepSucc t) = k₀ + r := by
    ext t; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    refine ⟨fun ht ↦ ?_, fun ⟨_, _, ht, _⟩ ↦ ht⟩
    have hmem : wf (stepSucc t) ∈ landingSites g (g * n) wf :=
      landingSites_def g (g * n) wf ▸ Finset.mem_image.mpr ⟨t, ht, rfl⟩
    have hlb : k₀ ≤ wf (stepSucc t) := minJumpSite_le wf hne hmem
    have hub : wf (stepSucc t) ≤ k₁ := le_maxJumpSite wf hne hmem
    exact ⟨wf (stepSucc t) - k₀, by rw [hlen]; omega, ht, by omega⟩
  have hfiber :
      (∏ t ∈ jumpSteps g (g * n) wf, s (wf (stepSucc t) + 1)) =
        ∏ r ∈ Finset.range l.length,
          ∏ _t ∈ (jumpSteps g (g * n) wf).filter (fun t ↦ wf (stepSucc t) = k₀ + r),
            s (k₀ + 1 + r) := by
    conv_lhs => rw [hpart]
    rw [Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun t ht ↦ ?_
      rw [(Finset.mem_filter.mp ht).2, add_assoc, add_comm r 1, ← add_assoc]
    · intro r₁ _ r₂ _ hne'
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂; simp only [Finset.mem_filter] at ht₁ ht₂; exact hne' (by omega)
  rw [hfiber]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range, hlen] at hr
  rw [jumpList_getD wf hne hr, Finset.prod_const]

private theorem minJumpSite_congr {g n : ℕ} {w₁ w₂ : Fin (g * n) → ℕ}
    (h : w₁ = w₂) (hne₁ : (landingSites g (g * n) w₁).Nonempty)
    (hne₂ : (landingSites g (g * n) w₂).Nonempty) :
    minJumpSite g n w₁ hne₁ = minJumpSite g n w₂ hne₂ := by
  subst h; rfl

private theorem jumpList_congr {g n : ℕ} {w₁ w₂ : Fin (g * n) → ℕ}
    (h : w₁ = w₂) (hne₁ : (landingSites g (g * n) w₁).Nonempty)
    (hne₂ : (landingSites g (g * n) w₂).Nonempty) :
    jumpList g n w₁ hne₁ = jumpList g n w₂ hne₂ := by
  subst h; rfl

/-- Trace of `openExclusionMatrix g s q ^ (g * n)` expanded over `g`-compositions and
`canonWalks g n l`. -/
theorem trace_openExclusionMatrix_eq_sum_canonWalks {A : Type*} [CommRing A]
    {g q n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) (s : ℕ → A) :
    (openExclusionMatrix g s q ^ (g * n)).trace =
      ∑ l ∈ gCompositions g n,
        ((canonWalks g n l).card : A) *
          ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
            ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0) := by
  rw [trace_pow_eq_sum_closed (by nlinarith)]
  let W_valid := (Finset.univ : Finset (Fin (g * n) → Fin (q + g - 1))).filter
    fun w ↦ IsClosedWalk g (g * n) (fun t ↦ (w t).val)
  have hW_eq :
      (∑ w : Fin (g * n) → Fin (q + g - 1),
          ∏ t : Fin (g * n), openExclusionMatrix g s q (w t) (w (stepSucc t))) =
        ∑ w ∈ W_valid, ∏ t : Fin (g * n), openExclusionMatrix g s q (w t) (w (stepSucc t)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun w _ hnot ↦ ?_
    exact prod_openExclusionMatrix_eq_zero_of_not_walk s
      fun hw ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
  rw [hW_eq]
  have hrhs :
      (∑ l ∈ gCompositions g n,
          ((canonWalks g n l).card : A) *
            ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
              ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0)) =
        ∑ p ∈ (gCompositions g n).sigma
            (fun l ↦ (Finset.Icc 1 (q + 1 - l.length)).sigma fun _k ↦ canonWalks g n l),
          ∏ r ∈ Finset.range p.1.length, s (p.2.1 + r) ^ (p.1.getD r 0) := by
    symm; rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hrhs]; symm
  refine Finset.sum_bij (fun p hp t ↦ ⟨(p.2.1 - 1) + (p.2.2 t).val, ?_⟩) ?_ ?_ ?_ ?_
  · have hp' := Finset.mem_sigma.mp hp
    have hk := Finset.mem_sigma.mp hp'.2
    have hkIcc := Finset.mem_Icc.mp hk.1
    have hl_mem := (IsGComposition_def _ _ _).mp ((mem_gCompositions_iff hg hn).mp hp'.1)
    have hlen : 1 ≤ p.1.length := List.length_pos_of_ne_nil hl_mem.1
    have hwlt := (p.2.2 t).isLt
    omega
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, mem_canonWalks_iff] at hp
    rcases hp with ⟨_, ⟨_, _⟩, hw₀_closed, _, _, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (shift_walk_profile hg hn (p.2.1 - 1) hw₀_closed).1⟩
  · rintro ⟨l₁, ⟨k₁, w₁⟩⟩ hp₁ ⟨l₂, ⟨k₂, w₂⟩⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, mem_canonWalks_iff] at hp₁ hp₂
    rcases hp₁ with ⟨_, ⟨hk₁, _⟩, hw₁_c, _, hmin₁, hjl₁⟩
    rcases hp₂ with ⟨_, ⟨hk₂, _⟩, hw₂_c, _, hmin₂, hjl₂⟩
    obtain ⟨_, _, hne₁', _, hmin₁', _, hjl₁'⟩ := shift_walk_profile hg hn (k₁ - 1) hw₁_c
    obtain ⟨_, _, hne₂', _, hmin₂', _, hjl₂'⟩ := shift_walk_profile hg hn (k₂ - 1) hw₂_c
    have hval : (fun t ↦ (k₁ - 1) + (w₁ t).val) = (fun t ↦ (k₂ - 1) + (w₂ t).val) :=
      funext fun t ↦ congrArg Fin.val (congrFun heq t)
    have hl : l₁ = l₂ := by
      have h1 : jumpList g n (fun t ↦ (k₁ - 1) + (w₁ t).val) hne₁' = l₁ := hjl₁'.trans hjl₁
      have h2 : jumpList g n (fun t ↦ (k₂ - 1) + (w₂ t).val) hne₂' = l₂ := hjl₂'.trans hjl₂
      exact h1.symm.trans ((jumpList_congr hval hne₁' hne₂').trans h2)
    have hk : k₁ = k₂ := by
      have h1 : minJumpSite g n (fun t ↦ (k₁ - 1) + (w₁ t).val) hne₁' = k₁ - 1 := by
        rw [hmin₁', hmin₁, add_zero]
      have h2 : minJumpSite g n (fun t ↦ (k₂ - 1) + (w₂ t).val) hne₂' = k₂ - 1 := by
        rw [hmin₂', hmin₂, add_zero]
      have heq_min := minJumpSite_congr hval hne₁' hne₂'
      rw [h1, h2] at heq_min; omega
    subst hl; subst hk
    have hw_eq : w₁ = w₂ := funext fun t ↦ Fin.ext (by have := congrFun hval t; omega)
    subst hw_eq; rfl
  · intro w hw
    have hw_c : IsClosedWalk g (g * n) (fun t ↦ (w t).val) := (Finset.mem_filter.mp hw).2
    have hne := landingSites_nonempty hg hn hw_c
    let k₀ := minJumpSite g n (fun t ↦ (w t).val) hne
    let k₁ := maxJumpSite g n (fun t ↦ (w t).val) hne
    let l := jumpList g n (fun t ↦ (w t).val) hne
    have hk₀_le_k₁ : k₀ ≤ k₁ := minJumpSite_le _ hne (maxJumpSite_mem _ hne)
    have hlen : l.length = k₁ - k₀ + 1 := jumpList_length _ hne
    have hmax_lt : k₁ < q := by
      have hmem := maxJumpSite_mem (fun t ↦ (w t).val) hne
      rw [landingSites_def, Finset.mem_image] at hmem
      rcases hmem with ⟨tm, htm, hwtm⟩
      have hjump := mem_jumpSteps_iff.mp htm
      have hlt := (w tm).isLt
      change (w tm).val = (w (stepSucc tm)).val + (g - 1) at hjump
      change (w (stepSucc tm)).val = k₁ at hwtm
      omega
    have hk_mem : k₀ + 1 ∈ Finset.Icc 1 (q + 1 - l.length) := by rw [Finset.mem_Icc]; omega
    have hl_mem : l ∈ gCompositions g n :=
      (mem_gCompositions_iff hg hn).mpr (jumpList_isGComposition hg hn hw_c)
    have hbounds := walk_vertex_bounds hg hn hw_c
    let w₀ : Fin (g * n) → Fin (l.length + g - 1) := fun t ↦
      ⟨(w t).val - k₀, by
        have hb := hbounds t
        change k₀ ≤ (w t).val ∧ (w t).val ≤ k₁ + (g - 1) at hb
        rw [hlen]; omega⟩
    have hw₀_add : (fun t ↦ k₀ + (w₀ t).val) = (fun t ↦ (w t).val) := funext fun t ↦ by
      have hb := (hbounds t).1
      change k₀ + ((w t).val - k₀) = (w t).val; omega
    have hw₀_c : IsClosedWalk g (g * n) (fun t ↦ (w₀ t).val) :=
      (IsClosedWalk_def _ _ _).mpr fun t ↦ by
        rcases (IsClosedWalk_def _ _ _).mp hw_c t with hup | hjump
        · left; have hb := (hbounds t).1; dsimp [w₀]; omega
        · right; have hb := (hbounds (stepSucc t)).1; dsimp [w₀]; omega
    obtain ⟨_, hne₀, hne', _, hmin', _, hjl'⟩ := shift_walk_profile hg hn k₀ hw₀_c
    have hmin₀ : minJumpSite g n (fun t ↦ (w₀ t).val) hne₀ = 0 := by
      have heq_min := minJumpSite_congr hw₀_add hne' hne
      change minJumpSite g n (fun t ↦ k₀ + (w₀ t).val) hne' = k₀ at heq_min
      rw [hmin'] at heq_min; omega
    have hjl₀ : jumpList g n (fun t ↦ (w₀ t).val) hne₀ = l :=
      hjl'.symm.trans (jumpList_congr hw₀_add hne' hne)
    have hw₀_mem : w₀ ∈ canonWalks g n l :=
      mem_canonWalks_iff.mpr ⟨hw₀_c, hne₀, hmin₀, hjl₀⟩
    refine ⟨⟨l, ⟨k₀ + 1, w₀⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma]; exact ⟨hl_mem, hk_mem, hw₀_mem⟩
    · funext t; apply Fin.ext; simpa [Nat.add_sub_cancel] using congrFun hw₀_add t
  · rintro ⟨l, ⟨k, w₀⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, mem_canonWalks_iff] at hp
    rcases hp with ⟨hl_mem_comp, ⟨hk1, hkle⟩, hw₀_c, hne₀, hmin₀, hjl₀⟩
    have hl_len_pos : 1 ≤ l.length := List.length_pos_of_ne_nil
      ((IsGComposition_def _ _ _).mp ((mem_gCompositions_iff hg hn).mp hl_mem_comp)).1
    obtain ⟨hw', _, hne', _, hmin', _, hjl'⟩ := shift_walk_profile hg hn (k - 1) hw₀_c
    let w_shift : Fin (g * n) → Fin (q + g - 1) := fun t ↦
      ⟨(k - 1) + (w₀ t).val, by
        have hlt := (w₀ t).isLt
        omega⟩
    have hprod := prod_openExclusionMatrix_eq_of_isClosedWalk hg hn s (w := w_shift) hw'
    dsimp only at hprod ⊢
    symm
    change (∏ t : Fin (g * n), openExclusionMatrix g s q (w_shift t) (w_shift (stepSucc t))) =
      ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0)
    rw [hprod, hmin', hmin₀, hjl', hjl₀, add_zero, Nat.sub_add_cancel hk1]

/-! ### Base case `l = [n]`, flow conservation, and shift invariance -/

/-- Exact count of canonical walks for the singleton composition `[n]`. -/
theorem card_canonWalks_singleton {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) :
    (canonWalks g n [n]).card = g := by
  have hgn : 1 ≤ g * n := by nlinarith
  let walkOf : Fin g → Fin (g * n) → Fin (([n] : List ℕ).length + g - 1) :=
    fun a t ↦ ⟨(t.val + a.val) % g, by
      have : ([n] : List ℕ).length + g - 1 = g := by simp
      rw [this]; exact Nat.mod_lt _ (by omega)⟩
  have himg : canonWalks g n [n] = Finset.univ.image walkOf := by
    ext w
    simp only [mem_canonWalks_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hw_c, _, _, _⟩
      have hw_c' := (IsClosedWalk_def _ _ _).mp hw_c
      let a : Fin g := ⟨(w ⟨0, hgn⟩).val, by
        have := (w ⟨0, hgn⟩).isLt; simp only [List.length_singleton] at this; omega⟩
      refine ⟨a, ?_⟩
      have hiter : ∀ d : ℕ, (w ⟨d % (g * n), Nat.mod_lt _ hgn⟩).val = (d + a.val) % g := by
        intro d; induction d with
        | zero =>
          simp only [Nat.zero_mod, zero_add, a]
          exact (Nat.mod_eq_of_lt a.isLt).symm
        | succ d ihd =>
          let u : Fin (g * n) := ⟨d % (g * n), Nat.mod_lt _ hgn⟩
          have hsucc : stepSucc u = ⟨(d + 1) % (g * n), Nat.mod_lt _ hgn⟩ := Fin.ext (by
            simp only [stepSucc_val, u]
            rw [Nat.add_mod (d % (g * n)) 1, Nat.mod_mod, ← Nat.add_mod])
          rw [← hsucc]
          have hlt_g : (w (stepSucc u)).val < g := by
            have := (w (stepSucc u)).isLt; simp only [List.length_singleton] at this; omega
          have hlt_u' : (w u).val < g := by
            have := (w u).isLt; simp only [List.length_singleton] at this; omega
          have hihd : (w u).val = (d + a.val) % g := ihd
          rcases hw_c' u with hup | hjump
          · change (w (stepSucc u)).val = (w u).val + 1 at hup
            have hmod : (d + a.val) % g + 1 < g := by rw [← hihd]; omega
            rw [hup, hihd, show d + 1 + a.val = (d + a.val) + 1 by omega,
              Nat.add_mod (d + a.val) 1, Nat.mod_eq_of_lt (by omega : 1 < g), Nat.mod_eq_of_lt hmod]
          · change (w u).val = (w (stepSucc u)).val + (g - 1) at hjump
            have hge_u : (w u).val = g - 1 := by omega
            have hnext : (w (stepSucc u)).val = 0 := by omega
            have hmod : (d + a.val) % g = g - 1 := by rw [← hihd]; exact hge_u
            rw [hnext, show d + 1 + a.val = (d + a.val) + 1 by omega, Nat.add_mod (d + a.val) 1,
              hmod, Nat.mod_eq_of_lt (by omega : 1 < g), Nat.sub_add_cancel (by omega : 1 ≤ g),
              Nat.mod_self]
      funext t; apply Fin.ext
      have hdt := hiter t.val
      have hlen1 : ([n] : List ℕ).length = 1 := rfl
      simpa [Nat.mod_eq_of_lt t.isLt, walkOf, hlen1] using hdt.symm
    · rintro ⟨a, rfl⟩
      have hstep_mod : ∀ t : Fin (g * n),
          ((stepSucc t).val + a.val) % g = (t.val + a.val + 1) % g := by
        intro t; simp only [stepSucc_val]
        rw [Nat.add_mod ((t.val + 1) % (g * n)), Nat.mod_mod_of_dvd _ ⟨n, rfl⟩, ← Nat.add_mod]
        ring_nf
      have hw_c : IsClosedWalk g (g * n) (fun t ↦ (walkOf a t).val) :=
        (IsClosedWalk_def _ _ _).mpr fun t ↦ by
          dsimp only [walkOf]; rw [hstep_mod t]
          by_cases hm : (t.val + a.val) % g = g - 1
          · right
            rw [Nat.add_mod (t.val + a.val) 1, hm, Nat.mod_eq_of_lt (by omega : 1 < g),
              Nat.sub_add_cancel (by omega : 1 ≤ g), Nat.mod_self, zero_add]
          · left
            have hlt := Nat.mod_lt (t.val + a.val) (by omega : 0 < g)
            rw [Nat.add_mod (t.val + a.val) 1, Nat.mod_eq_of_lt (by omega : 1 < g),
              Nat.mod_eq_of_lt (by omega)]
      have hne := landingSites_nonempty hg hn hw_c
      have hland : ∀ t ∈ jumpSteps g (g * n) (fun t ↦ (walkOf a t).val),
          (walkOf a (stepSucc t)).val = 0 := by
        intro t ht
        have hjump := mem_jumpSteps_iff.mp ht
        dsimp only [walkOf] at hjump ⊢; rw [hstep_mod t] at hjump ⊢
        have := Nat.mod_lt (t.val + a.val + 1) (by omega : 0 < g)
        have := Nat.mod_lt (t.val + a.val) (by omega : 0 < g)
        omega
      have hsites : landingSites g (g * n) (fun t ↦ (walkOf a t).val) = {0} := by
        ext x; simp only [landingSites_def, Finset.mem_image, Finset.mem_singleton]
        refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ hland t ht, fun h ↦ ?_⟩
        rcases hne with ⟨y, hy⟩
        rw [landingSites_def, Finset.mem_image] at hy
        rcases hy with ⟨t, ht, _⟩
        exact ⟨t, ht, by rw [hland t ht, h]⟩
      have hmin : minJumpSite g n (fun t ↦ (walkOf a t).val) hne = 0 :=
        Finset.mem_singleton.mp (hsites ▸ minJumpSite_mem _ hne)
      have hmax : maxJumpSite g n (fun t ↦ (walkOf a t).val) hne = 0 :=
        Finset.mem_singleton.mp (hsites ▸ maxJumpSite_mem _ hne)
      have hcard_n : (jumpSteps g (g * n) (fun t ↦ (walkOf a t).val)).card = n :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0 < g)
          ((jumpSteps_card_mul hg hw_c).trans (mul_comm g n))
      have hjl : jumpList g n (fun t ↦ (walkOf a t).val) hne = [n] := by
        apply List.ext_getElem
        · rw [jumpList_length, hmin, hmax]; simp
        · intro r hr _
          rw [jumpList_length, hmin, hmax] at hr
          obtain rfl : r = 0 := by omega
          rw [← List.getD_eq_getElem _ 0 (by rw [jumpList_length, hmin, hmax]; omega),
            jumpList_getD _ hne (by rw [hmin, hmax]; omega), hmin, zero_add]
          have hfilt_eq :
              (jumpSteps g (g * n) (fun t ↦ (walkOf a t).val)).filter
                  (fun t ↦ (walkOf a (stepSucc t)).val = 0) =
                jumpSteps g (g * n) (fun t ↦ (walkOf a t).val) := by
            ext t; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hland t
          rw [hfilt_eq, hcard_n]
          rfl
      exact ⟨hw_c, hne, hmin, hjl⟩
  rw [himg, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a₁ a₂ heq
  have h0 := congrArg Fin.val (congrFun heq ⟨0, hgn⟩)
  dsimp only [walkOf] at h0
  simp only [zero_add] at h0
  rw [Nat.mod_eq_of_lt a₁.isLt, Nat.mod_eq_of_lt a₂.isLt] at h0
  exact Fin.ext h0

private theorem flow_conservation_step {g L : ℕ}
    {w : Fin L → ℕ} (hw : IsClosedWalk g L w) (v : ℕ) (hv : v < g - 1) :
    (Finset.univ.filter fun t : Fin L ↦ w t = v + 1).card =
      (Finset.univ.filter fun t : Fin L ↦ w t = v).card +
        ((jumpSteps g L w).filter fun t ↦ w (stepSucc t) = v + 1).card := by
  have hw' := (IsClosedWalk_def g L w).mp hw
  let e := Equiv.ofBijective stepSucc (stepSucc_bijective L)
  have he : ∀ u, e u = stepSucc u := fun _ ↦ rfl
  have hdisj :
      Disjoint
        ((Finset.univ.filter fun t : Fin L ↦ w t = v).image e)
        (((jumpSteps g L w).filter fun t ↦ w (stepSucc t) = v + 1).image e) := by
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Finset.mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨u₁, hu₁, rfl⟩
    rcases ht₂ with ⟨u₂, hu₂, hu_eq⟩
    have hu : u₁ = u₂ := e.injective hu_eq.symm
    subst hu
    have hv1 : w u₁ = v := (Finset.mem_filter.mp hu₁).2
    have hjump : w u₁ = w (stepSucc u₁) + (g - 1) :=
      mem_jumpSteps_iff.mp (Finset.mem_filter.mp hu₂).1
    have hv2 : w (stepSucc u₁) = v + 1 := (Finset.mem_filter.mp hu₂).2
    omega
  have hunion :
      (Finset.univ.filter fun t : Fin L ↦ w t = v + 1) =
        ((Finset.univ.filter fun t : Fin L ↦ w t = v).image e) ∪
          (((jumpSteps g L w).filter fun t ↦ w (stepSucc t) = v + 1).image e) := by
    ext t; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro ht
      let u := e.symm t; have hsu : stepSucc u = t := e.apply_symm_apply t
      rcases hw' u with hup | hjump
      · left; exact ⟨u, by rw [hsu, ht] at hup; omega, hsu⟩
      · right; exact ⟨u, ⟨mem_jumpSteps_iff.mpr hjump, hsu ▸ ht⟩, hsu⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · rw [he]
        rcases hw' u with hup | hjump
        · omega
        · omega
      · rw [he]; exact hu.2
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ e.injective, Finset.card_image_of_injective _ e.injective]

/-- Flow conservation below `g - 1`: the number of visits to height `v < g - 1` equals the total
number of jumps landing at heights `0, ..., v`. -/
theorem flow_conservation_lt {g L : ℕ} (hg : 2 ≤ g) (hL : 1 ≤ L)
    {w : Fin L → ℕ} (hw : IsClosedWalk g L w) :
    ∀ v < g - 1,
      (Finset.univ.filter fun t : Fin L ↦ w t = v).card =
        ∑ r ∈ Finset.range (v + 1),
          ((jumpSteps g L w).filter fun t ↦ w (stepSucc t) = r).card
  | 0, _ => by
    have hw' := (IsClosedWalk_def g L w).mp hw
    rw [Finset.range_one, Finset.sum_singleton]
    let e := Equiv.ofBijective stepSucc (stepSucc_bijective L)
    refine Finset.card_bij (fun t _ ↦ e.symm t) ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_filter] at ht
      have hsu : stepSucc (e.symm t) = t := e.apply_symm_apply t
      simp only [Finset.mem_filter, mem_jumpSteps_iff, hsu, ht.2, and_true]
      rcases hw' (e.symm t) with hup | hjump
      · rw [hsu, ht.2] at hup; omega
      · rwa [hsu, ht.2] at hjump
    · intro _ _ _ _ h; exact e.symm.injective h
    · intro u hu
      simp only [Finset.mem_filter, mem_jumpSteps_iff] at hu
      exact ⟨stepSucc u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, e.symm_apply_apply u⟩
  | v + 1, hv => by
    rw [flow_conservation_step hw v (by omega), flow_conservation_lt hg hL hw v (by omega),
      Finset.sum_range_succ _ (v + 1)]

/-- Flow conservation for upward transitions `(g - 1) ↦ g`: equals the total number of jumps
landing at heights `1 ≤ r < g`. -/
theorem flow_conservation_vloop {g L : ℕ} (hg : 2 ≤ g) (hL : 1 ≤ L)
    {w : Fin L → ℕ} (hw : IsClosedWalk g L w) :
    (Finset.univ.filter fun t : Fin L ↦ w t = g - 1 ∧ w (stepSucc t) = g).card =
      ∑ r ∈ Finset.Ico 1 g, ((jumpSteps g L w).filter fun t ↦ w (stepSucc t) = r).card := by
  have hw' := (IsClosedWalk_def g L w).mp hw
  have hprev := flow_conservation_lt hg hL hw (g - 2) (by omega)
  have hstep := flow_conservation_step hw (g - 2) (by omega)
  have hgm1 : g - 2 + 1 = g - 1 := by omega
  have hg_succ : g = (g - 1) + 1 := by omega
  rw [hgm1, hprev, hgm1] at hstep
  have hv_total :
      (Finset.univ.filter fun t : Fin L ↦ w t = g - 1).card =
        ∑ r ∈ Finset.range g, ((jumpSteps g L w).filter fun t ↦ w (stepSucc t) = r).card := by
    rw [hstep, hg_succ, Finset.sum_range_succ]; rfl
  have hsplit :
      (Finset.univ.filter fun t : Fin L ↦ w t = g - 1) =
        (Finset.univ.filter fun t : Fin L ↦ w t = g - 1 ∧ w (stepSucc t) = g) ∪
          ((jumpSteps g L w).filter fun t ↦ w (stepSucc t) = 0) := by
    ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_jumpSteps_iff]
    constructor
    · intro ht
      rcases hw' t with hup | hjump
      · left; exact ⟨ht, by omega⟩
      · right; exact ⟨hjump, by omega⟩
    · rintro (⟨ht, _⟩ | ⟨hjump, h0⟩) <;> [exact ht; omega]
  have hdisj2 :
      Disjoint
        (Finset.univ.filter fun t : Fin L ↦ w t = g - 1 ∧ w (stepSucc t) = g)
        ((jumpSteps g L w).filter fun t ↦ w (stepSucc t) = 0) := by
    rw [Finset.disjoint_left]; intro t ht₁ ht₂
    simp only [Finset.mem_filter] at ht₁ ht₂; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj2] at hv_total
  have hrg : Finset.range g = insert 0 (Finset.Ico 1 g) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrg, Finset.sum_insert (by simp)] at hv_total
  omega

/-- Cyclic-shift invariance of canonical closed walks and their jump profiles. -/
theorem canonWalks_shift_invariant {g n m : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) (l : List ℕ)
    (c : Fin (g * n)) (w : Fin (g * n) → Fin m)
    (hw : IsClosedWalk g (g * n) (fun t ↦ (w t).val) ∧
      ∃ hne : (landingSites g (g * n) (fun t ↦ (w t).val)).Nonempty,
        minJumpSite g n (fun t ↦ (w t).val) hne = 0 ∧
          jumpList g n (fun t ↦ (w t).val) hne = l) :
    IsClosedWalk g (g * n) (fun t ↦ (w (shiftIdx c t)).val) ∧
      ∃ hne : (landingSites g (g * n) (fun t ↦ (w (shiftIdx c t)).val)).Nonempty,
        minJumpSite g n (fun t ↦ (w (shiftIdx c t)).val) hne = 0 ∧
          jumpList g n (fun t ↦ (w (shiftIdx c t)).val) hne = l := by
  rcases hw with ⟨hw_c, hne₀, hmin₀, hjl₀⟩
  have hw_c' := (IsClosedWalk_def _ _ _).mp hw_c
  let w' : Fin (g * n) → ℕ := fun t ↦ (w (shiftIdx c t)).val
  have hw' : IsClosedWalk g (g * n) w' := (IsClosedWalk_def _ _ _).mpr fun t ↦ by
    dsimp [w']; rw [← stepSucc_shiftIdx]; exact hw_c' (shiftIdx c t)
  have hne' := landingSites_nonempty hg hn hw'
  have hjs : jumpSteps g (g * n) w' =
      (jumpSteps g (g * n) (fun t ↦ (w t).val)).image (shiftIdx (-c)) := by
    ext t
    simp only [mem_jumpSteps_iff, Finset.mem_image, w']
    refine ⟨fun h ↦ ⟨shiftIdx c t, ?_, shiftIdx_neg c t⟩, fun ⟨u, hu, heq⟩ ↦ ?_⟩
    · rwa [stepSucc_shiftIdx]
    · subst heq; rw [← stepSucc_shiftIdx, shiftIdx_add_neg]; exact hu
  have hls : landingSites g (g * n) w' = landingSites g (g * n) (fun t ↦ (w t).val) := by
    ext x; simp only [landingSites_def, hjs, Finset.mem_image]
    constructor
    · rintro ⟨t, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨u, hu, ?_⟩
      dsimp only [w']; rw [← stepSucc_shiftIdx, shiftIdx_add_neg]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨shiftIdx (-c) u, ⟨u, hu, rfl⟩, ?_⟩
      dsimp only [w']; rw [← stepSucc_shiftIdx, shiftIdx_add_neg]
  have hmin : minJumpSite g n w' hne' = 0 := by
    rw [← hmin₀]; simp only [minJumpSite_def]; congr 1
  have hmax : maxJumpSite g n w' hne' = maxJumpSite g n (fun t ↦ (w t).val) hne₀ := by
    simp only [maxJumpSite_def]; congr 1
  have hjl : jumpList g n w' hne' = l := by
    rw [← hjl₀]
    have hdiff : maxJumpSite g n w' hne' - minJumpSite g n w' hne' + 1 =
        maxJumpSite g n (fun t ↦ (w t).val) hne₀ -
          minJumpSite g n (fun t ↦ (w t).val) hne₀ + 1 := by
      omega
    apply List.ext_getElem
    · rw [jumpList_length, jumpList_length, hdiff]
    · intro r hr1 hr2
      rw [← List.getD_eq_getElem _ 0 hr1, ← List.getD_eq_getElem _ 0 hr2]
      rw [jumpList_length] at hr1 hr2
      rw [jumpList_getD w' hne' hr1, jumpList_getD (fun t ↦ (w t).val) hne₀ hr2,
        hmin, hmin₀]
      simp only [zero_add]
      refine Finset.card_bij (fun t _ ↦ shiftIdx c t) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht
        have htu : shiftIdx c t ∈ jumpSteps g (g * n) (fun t ↦ (w t).val) := by
          have ht' := ht.1; rw [hjs] at ht'
          rcases Finset.mem_image.mp ht' with ⟨u, hu, rfl⟩
          rwa [shiftIdx_add_neg]
        refine Finset.mem_filter.mpr ⟨htu, ?_⟩
        have heq := ht.2
        dsimp only [w'] at heq
        rwa [← stepSucc_shiftIdx] at heq
      · intro _ _ _ _ h; exact (shiftIdx_bijective c).1 h
      · intro u hu
        rw [Finset.mem_filter] at hu
        refine ⟨shiftIdx (-c) u, Finset.mem_filter.mpr ⟨?_, ?_⟩, shiftIdx_add_neg c u⟩
        · rw [hjs]; exact Finset.mem_image.mpr ⟨u, hu.1, rfl⟩
        · dsimp only [w']; rw [← stepSucc_shiftIdx, shiftIdx_add_neg]
          exact hu.2
  exact ⟨hw', hne', hmin, hjl⟩

end Papers.arxiv_2110_09394
