module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minori Okamura, Keiichi Sakai, "Span of the
   Jones polynomials of certain v-adequate virtual links", arXiv:2101.05999,
   https://arxiv.org/abs/2101.05999, DOI: https://doi.org/10.1142/S0218216521500012. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05999.PseudoAdequate

import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Infinite Families of Pseudo-Adequate and v-Pseudo-Adequate Diagrams (`H_n` and `H'_n`)

Formalization of the infinite family `H_n` (`familyH m`, `n = m + 1`) and its ancestor `H'_n`
(`familyHPrime m`, `n = m + 1`, with `m + 2` real crossings) from `3_VAdequate.tex`,
`4-1_spanAdequate.tex` (`\label{ex:v-pseudo-adequate}`, `\label{Example}`), and
`Pseudo-adequate_H.tex`, under standard Lean axioms:

* `Papers.«arxiv-2101.05999».familyH`, `Papers.«arxiv-2101.05999».familyHPrime`: explicit `PDCode`
  constructions matching Figure `\ref{image_Pseudo-adequate}`.
* `Papers.«arxiv-2101.05999».virtualizeCrossing_familyHPrime`: virtualizing the extra crossing
  `Fin.last (m + 1)` of `familyHPrime m` yields `familyH m`.
* `Papers.«arxiv-2101.05999».familyH_stateLoopCount_eq_one`, `isPseudoAdequate_familyH`,
  `not_isAdequate_familyH`, `isVPseudoAdequate_familyH`, `turaevEulerChar_familyH`,
  `kauffmanSpread_familyH`, `kauffmanSpread_familyH_eq_turaevBound_via_vPseudoAdequate`,
  `not_isClassicalLink_familyH`, `not_isClassicalLink_familyH_of_odd`: every `H_n`
  (`n = m + 1 ≥ 1`) is pseudo-adequate and v-pseudo-adequate (not adequate), has Turaev Euler
  characteristic `2 - n` and Kauffman spread `2n` (verified both directly and via Theorem
  `\ref{Atom_SpanVadequate}`), and cannot represent a classical link whenever `n` is odd
  (`Even m`).
* `Papers.«arxiv-2101.05999».familyHPrime_allALoopCount`,
  `Papers.«arxiv-2101.05999».familyHPrime_allBLoopCount`,
  `Papers.«arxiv-2101.05999».isPseudoAdequate_familyHPrime`,
  `Papers.«arxiv-2101.05999».not_isAdequate_familyHPrime`,
  `Papers.«arxiv-2101.05999».familyHPrime_zero_eq_hopfLinkPDCode`,
  `Papers.«arxiv-2101.05999».isPlanar_familyHPrime_zero`,
  `Papers.«arxiv-2101.05999».isAlternating_familyHPrime_zero`,
  `Papers.«arxiv-2101.05999».isReduced_familyHPrime_zero`,
  `Papers.«arxiv-2101.05999».isAdequate_familyHPrime_zero`: every `H'_n` satisfies
  `\sharp H'_n(s_A) = \sharp H'_n(s_B) = 2` and is pseudo-adequate (coinciding at `m = 0` with the
  planar, alternating, reduced, adequate positive Hopf link `hopfLinkPDCode.toPDCode`, and
  non-adequate for `0 < m`).
-/

public section

namespace Papers.arxiv_2101_05999

open Equiv Equiv.Perm Finset TauCeti TauCeti.PDCode

section FamilyHDef

private def familyHEdgeFun (m : ℕ) : Fin (m + 1) × Fin 4 → Fin (m + 1) × Fin 4
  | ⟨i, k⟩ =>
      if k = 0 then
        if h0 : i.val = 0 then (i, 2) else (⟨i.val - 1, by omega⟩, 3)
      else if k = 2 then
        if h0 : i.val = 0 then (i, 0) else (⟨i.val - 1, by omega⟩, 1)
      else if k = 1 then
        if hm : i.val = m then (i, 3) else (⟨i.val + 1, by omega⟩, 2)
      else
        if hm : i.val = m then (i, 1) else (⟨i.val + 1, by omega⟩, 0)

private theorem familyHEdgeFun_involutive (m : ℕ) :
    Function.Involutive (familyHEdgeFun m) := by
  rintro ⟨i, k⟩
  have hi : i.val < m + 1 := i.isLt
  fin_cases k
  · by_cases h0 : i.val = 0
    · simp [familyHEdgeFun, h0]
    · have hm : i.val - 1 ≠ m := by omega
      have h1 : familyHEdgeFun m (i, 0) = (⟨i.val - 1, by omega⟩, 3) := by
        simp [familyHEdgeFun, h0]
      have h2 : familyHEdgeFun m (⟨i.val - 1, by omega⟩, 3) =
          (⟨i.val - 1 + 1, by omega⟩, 0) := by
        simp [familyHEdgeFun, hm]
      dsimp
      rw [h1, h2]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · by_cases hm : i.val = m
    · simp [familyHEdgeFun, hm]
    · simp [familyHEdgeFun, hm]
  · by_cases h0 : i.val = 0
    · simp [familyHEdgeFun, h0]
    · have hm : i.val - 1 ≠ m := by omega
      have h1 : familyHEdgeFun m (i, 2) = (⟨i.val - 1, by omega⟩, 1) := by
        simp [familyHEdgeFun, h0]
      have h2 : familyHEdgeFun m (⟨i.val - 1, by omega⟩, 1) =
          (⟨i.val - 1 + 1, by omega⟩, 2) := by
        simp [familyHEdgeFun, hm]
      dsimp
      rw [h1, h2]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · by_cases hm : i.val = m
    · simp [familyHEdgeFun, hm]
    · simp [familyHEdgeFun, hm]

private theorem familyHEdgeFun_ne (m : ℕ) (x : Fin (m + 1) × Fin 4) :
    familyHEdgeFun m x ≠ x := by
  rcases x with ⟨i, k⟩
  intro hEq
  have h2 := congrArg (fun p : Fin (m + 1) × Fin 4 ↦ p.2.val) hEq
  fin_cases k
  · by_cases h0 : i.val = 0 <;> simp [familyHEdgeFun, h0] at h2
  · by_cases hm : i.val = m <;> simp [familyHEdgeFun, hm] at h2
  · by_cases h0 : i.val = 0 <;> simp [familyHEdgeFun, h0] at h2
  · by_cases hm : i.val = m <;> simp [familyHEdgeFun, hm] at h2

private def familyHEdgePair (m : ℕ) : PerfectMatching (Fin (4 * (m + 1))) :=
  PerfectMatching.congr (crossingSlotEquiv (m + 1))
    (PerfectMatching.ofInvolutive (familyHEdgeFun_involutive m) (familyHEdgeFun_ne m))

/-- The infinite family `H_{m+1}` (`familyH m : PDCode (m + 1)`): a chain of `m + 2` circles
overlapping at `m + 1` real crossings on top and `m + 1` virtual crossings on bottom. -/
def familyH (m : ℕ) : PDCode (m + 1) where
  halfEdge := 1
  edgePair := familyHEdgePair m
  crossinglessComponentCount := 0
  overPair := fun _ ↦ true

@[simp]
theorem familyH_halfEdge (m : ℕ) : (familyH m).halfEdge = 1 :=
  (rfl)

@[simp]
theorem familyH_crossinglessComponentCount (m : ℕ) :
    (familyH m).crossinglessComponentCount = 0 :=
  (rfl)

@[simp]
theorem familyH_overPair (m : ℕ) (i : Fin (m + 1)) : (familyH m).overPair i = true :=
  (rfl)

theorem familyH_crossing (m : ℕ) (i : Fin (m + 1)) (k : Fin 4) :
    (familyH m).crossing i k = crossingSlotEquiv (m + 1) (i, k) := by
  rw [crossing_apply, familyH_halfEdge, Perm.one_apply]

private theorem familyH_edgePair_crossing (m : ℕ) (i : Fin (m + 1)) (k : Fin 4) :
    (familyH m).edgePair.val ((familyH m).crossing i k) =
      crossingSlotEquiv (m + 1) (familyHEdgeFun m (i, k)) := by
  rw [familyH_crossing, familyH, familyHEdgePair, PerfectMatching.congr_val]
  simp

private theorem familyH_edgePair_zero_zero (m : ℕ) :
    (familyH m).edgePair.val ((familyH m).crossing ⟨0, Nat.succ_pos m⟩ 0) =
      (familyH m).crossing ⟨0, Nat.succ_pos m⟩ 2 := by
  rw [familyH_edgePair_crossing, familyH_crossing]
  simp [familyHEdgeFun]

private theorem familyH_edgePair_succ_zero (m : ℕ) (j : ℕ) (hj : j < m) :
    (familyH m).edgePair.val ((familyH m).crossing ⟨j + 1, by omega⟩ 0) =
      (familyH m).crossing ⟨j, by omega⟩ 3 := by
  rw [familyH_edgePair_crossing, familyH_crossing]
  simp [familyHEdgeFun]

private theorem familyH_edgePair_succ_two (m : ℕ) (j : ℕ) (hj : j < m) :
    (familyH m).edgePair.val ((familyH m).crossing ⟨j + 1, by omega⟩ 2) =
      (familyH m).crossing ⟨j, by omega⟩ 1 := by
  rw [familyH_edgePair_crossing, familyH_crossing]
  simp [familyHEdgeFun]

end FamilyHDef

section FamilyHProperties

private theorem mk_crossing_eq_of_zero_eq_two {n : ℕ} (D : PDCode n) (s : Fin n → Bool)
    (i : Fin n) (h02 : (⟦D.crossing i 0⟧ : D.CrossingCircle s) = ⟦D.crossing i 2⟧) :
    ∀ k : Fin 4, (⟦D.crossing i k⟧ : D.CrossingCircle s) = ⟦D.crossing i 0⟧ := by
  have hslot (k : Fin 4) :
      (⟦D.crossing i (slotSmoothing (D.smoothingChoice s i) k)⟧ : D.CrossingCircle s) =
        ⟦D.crossing i k⟧ :=
    CrossingCircle.mk_crossing_slotSmoothing (D := D) (s := s) i k
  cases hch : D.smoothingChoice s i
  · have h30 : (⟦D.crossing i 3⟧ : D.CrossingCircle s) = ⟦D.crossing i 0⟧ := by
      have hs := hslot 0
      rwa [hch, show slotSmoothing false 0 = 3 by rw [slotSmoothing_false]; decide] at hs
    have h12 : (⟦D.crossing i 1⟧ : D.CrossingCircle s) = ⟦D.crossing i 2⟧ := by
      have hs := hslot 2
      rwa [hch, show slotSmoothing false 2 = 1 by rw [slotSmoothing_false]; decide] at hs
    intro k
    fin_cases k
    · rfl
    · exact h12.trans h02.symm
    · exact h02.symm
    · exact h30
  · have h10 : (⟦D.crossing i 1⟧ : D.CrossingCircle s) = ⟦D.crossing i 0⟧ := by
      have hs := hslot 0
      rwa [hch, show slotSmoothing true 0 = 1 by rw [slotSmoothing_true]; decide] at hs
    have h32 : (⟦D.crossing i 3⟧ : D.CrossingCircle s) = ⟦D.crossing i 2⟧ := by
      have hs := hslot 2
      rwa [hch, show slotSmoothing true 2 = 3 by rw [slotSmoothing_true]; decide] at hs
    intro k
    fin_cases k
    · rfl
    · exact h10
    · exact h02.symm
    · exact h32.trans h02.symm

/-- Every smoothing state `s` of `familyH m` yields exactly `1` smoothed circle. -/
theorem familyH_stateLoopCount_eq_one (m : ℕ) (s : Fin (m + 1) → Bool) :
    (familyH m).stateLoopCount s = 1 := by
  set D := familyH m
  let x₀ : Fin (4 * (m + 1)) := D.crossing ⟨0, Nat.succ_pos m⟩ 0
  have hall : ∀ (j : ℕ) (hj : j ≤ m) (k : Fin 4),
      (⟦D.crossing ⟨j, by omega⟩ k⟧ : D.CrossingCircle s) = ⟦x₀⟧ := by
    intro j
    induction j with
    | zero =>
        intro hj k
        have h02 : (⟦D.crossing ⟨0, Nat.succ_pos m⟩ 0⟧ : D.CrossingCircle s) =
            ⟦D.crossing ⟨0, Nat.succ_pos m⟩ 2⟧ := by
          rw [← familyH_edgePair_zero_zero m]
          exact (CrossingCircle.mk_edgePair (D := D) (s := s) _).symm
        exact mk_crossing_eq_of_zero_eq_two D s ⟨0, Nat.succ_pos m⟩ h02 k
    | succ j ih =>
        intro hj k
        have h0 : (⟦D.crossing ⟨j + 1, by omega⟩ 0⟧ : D.CrossingCircle s) = ⟦x₀⟧ := by
          have hep := CrossingCircle.mk_edgePair (D := D) (s := s)
            (D.crossing ⟨j + 1, by omega⟩ 0)
          rw [familyH_edgePair_succ_zero m j (by omega)] at hep
          exact hep.symm.trans (ih (by omega) 3)
        have h2 : (⟦D.crossing ⟨j + 1, by omega⟩ 2⟧ : D.CrossingCircle s) = ⟦x₀⟧ := by
          have hep := CrossingCircle.mk_edgePair (D := D) (s := s)
            (D.crossing ⟨j + 1, by omega⟩ 2)
          rw [familyH_edgePair_succ_two m j (by omega)] at hep
          exact hep.symm.trans (ih (by omega) 1)
        exact (mk_crossing_eq_of_zero_eq_two D s ⟨j + 1, by omega⟩ (h0.trans h2.symm) k).trans h0
  have hsub : ∀ y : Fin (4 * (m + 1)), (⟦y⟧ : D.CrossingCircle s) = ⟦x₀⟧ := by
    intro y
    obtain ⟨z, rfl⟩ := D.halfEdge.surjective y
    obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv (m + 1)).surjective z
    rw [← D.crossing_apply]
    exact hall i.val (Nat.le_of_lt_succ i.isLt) k
  let f : Bool → Quotient (SameCycle.setoid (D.statePerm s)) :=
    fun t ↦ if t then ⟦x₀⟧ else ⟦D.edgePair.val x₀⟧
  have hsurj : Function.Surjective f := by
    intro q
    induction q using Quotient.ind with | _ y
    rcases CrossingCircle.mk_eq_mk_iff.mp (hsub y).symm with hcyc | hcyc
    · exact ⟨true, Quotient.sound hcyc⟩
    · exact ⟨false, Quotient.sound hcyc⟩
  have hle : orbitCount (D.statePerm s) ≤ 2 := by
    have hcard := Finite.card_le_of_surjective' hsurj (fun h0 ↦ by simp at h0)
    rw [orbitCount_def]
    have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    omega
  have hcpos : 0 < D.componentCount := D.componentCount_pos (Nat.succ_ne_zero m)
  have hge := D.one_le_stateLoopCount_of_componentCount_pos hcpos s
  rw [PDCode.stateLoopCount_def, familyH_crossinglessComponentCount, add_zero] at hge ⊢
  omega

/-- Every member of `familyH` is pseudo-adequate. -/
theorem isPseudoAdequate_familyH (m : ℕ) : IsPseudoAdequate (familyH m) := by
  rw [isPseudoAdequate_iff]
  simp [PDCode.allALoopCount_def, PDCode.allBLoopCount_def, familyH_stateLoopCount_eq_one]

/-- No member of `familyH` is adequate (`circlesAt` has only `1` circle at crossing `0`). -/
theorem not_isAdequate_familyH (m : ℕ) : ¬ (familyH m).IsAdequate := by
  intro hAd
  have hc2 : #((familyH m).circlesAt (fun _ ↦ true) ⟨0, Nat.succ_pos m⟩) = 2 :=
    PDCode.isPlusAdequate_iff.mp (PDCode.isAdequate_iff.mp hAd).1 ⟨0, Nat.succ_pos m⟩
  have h02 : ((⟦(familyH m).crossing ⟨0, Nat.succ_pos m⟩ 0⟧ :
      (familyH m).CrossingCircle (fun _ ↦ true))) =
        ⟦(familyH m).crossing ⟨0, Nat.succ_pos m⟩ 2⟧ := by
    rw [← familyH_edgePair_zero_zero m]
    exact (CrossingCircle.mk_edgePair (D := familyH m) (s := fun _ ↦ true) _).symm
  exact (PDCode.card_circlesAt_eq_two_iff _ _ _).mp hc2 h02

/-- The Turaev Euler characteristic of `familyH m` (`m + 1` real crossings) is `1 - m`. -/
theorem turaevEulerChar_familyH (m : ℕ) : turaevEulerChar (familyH m) = 1 - (m : ℤ) := by
  rw [turaevEulerChar_eq, PDCode.allALoopCount_def, PDCode.allBLoopCount_def,
    familyH_stateLoopCount_eq_one, familyH_stateLoopCount_eq_one]
  omega

/-- The Kauffman bracket span of `familyH m` (`n = m + 1` real crossings) is `2 * (m + 1)`. -/
theorem kauffmanSpread_familyH (m : ℕ) : (familyH m).kauffmanSpread = 2 * (m + 1) := by
  have hc : 0 < (familyH m).componentCount := (familyH m).componentCount_pos (Nat.succ_ne_zero m)
  rw [(isPseudoAdequate_familyH m).kauffmanSpread_eq hc, PDCode.allALoopCount_def,
    PDCode.allBLoopCount_def, familyH_stateLoopCount_eq_one, familyH_stateLoopCount_eq_one]
  omega

/-- When `n = m + 1` is odd (`Even m`), `familyH m` cannot represent any classical link. -/
theorem not_isClassicalLink_familyH {m : ℕ} (hm : Even m) : ¬ IsClassicalLink (familyH m) := by
  intro hCl
  have hdvd : 4 ∣ (familyH m).kauffmanSpread := hCl.four_dvd_kauffmanSpread
  rw [kauffmanSpread_familyH] at hdvd
  rcases hm with ⟨k, rfl⟩
  omega

end FamilyHProperties

section FamilyHPrimeDef

private def familyHPrimeEdgeFun (m : ℕ) : Fin (m + 2) × Fin 4 → Fin (m + 2) × Fin 4
  | ⟨i, k⟩ =>
      if h0 : i.val = 0 then
        if k = 0 then (Fin.last (m + 1), 1)
        else if k = 2 then (Fin.last (m + 1), 3)
        else if k = 1 then (Fin.last (m + 1), 0)
        else if hm : m = 0 then (Fin.last (m + 1), 2)
        else (⟨1, by omega⟩, 0)
      else if hp : i.val = m + 1 then
        if k = 0 then (⟨0, by omega⟩, 1)
        else if k = 2 then
          if hm : m = 0 then (⟨0, by omega⟩, 3) else (⟨1, by omega⟩, 2)
        else if k = 1 then (⟨0, by omega⟩, 0)
        else (⟨0, by omega⟩, 2)
      else
        if k = 0 then (⟨i.val - 1, by omega⟩, 3)
        else if k = 2 then
          if h1 : i.val = 1 then (Fin.last (m + 1), 2) else (⟨i.val - 1, by omega⟩, 1)
        else if k = 1 then
          if hm : i.val = m then (i, 3) else (⟨i.val + 1, by omega⟩, 2)
        else
          if hm : i.val = m then (i, 1) else (⟨i.val + 1, by omega⟩, 0)

private theorem familyHPrimeEdgeFun_involutive (m : ℕ) :
    Function.Involutive (familyHPrimeEdgeFun m) := by
  rintro ⟨i, k⟩
  have hi : i.val < m + 2 := i.isLt
  by_cases h0 : i.val = 0
  · obtain rfl : i = 0 := Fin.ext h0
    fin_cases k
    · simp [familyHPrimeEdgeFun]
    · simp [familyHPrimeEdgeFun]
    · simp [familyHPrimeEdgeFun]
    · by_cases hm : m = 0
      · simp [familyHPrimeEdgeFun, hm]
      · have h1 : familyHPrimeEdgeFun m (0, 3) = (⟨1, by omega⟩, 0) := by
          simp [familyHPrimeEdgeFun, hm]
        have h2 : familyHPrimeEdgeFun m (⟨1, by omega⟩, 0) = (⟨1 - 1, by omega⟩, 3) := by
          simp [familyHPrimeEdgeFun, hm]
        dsimp
        rw [h1, h2]
        exact Prod.ext (Fin.ext (by simp)) rfl
  · by_cases hp : i.val = m + 1
    · obtain rfl : i = Fin.last (m + 1) := Fin.ext hp
      fin_cases k
      · simp [familyHPrimeEdgeFun]
      · simp [familyHPrimeEdgeFun]
      · by_cases hm : m = 0
        · simp [familyHPrimeEdgeFun, hm]
        · have h1 : familyHPrimeEdgeFun m (Fin.last (m + 1), 2) = (⟨1, by omega⟩, 2) := by
            simp [familyHPrimeEdgeFun, hm]
          have h2 : familyHPrimeEdgeFun m (⟨1, by omega⟩, 2) = (Fin.last (m + 1), 2) := by
            simp [familyHPrimeEdgeFun, hm]
          dsimp
          rw [h1, h2]
      · simp [familyHPrimeEdgeFun]
    · fin_cases k
      · by_cases hi1 : i.val = 1
        · have hm0 : m ≠ 0 := by omega
          have h1 : familyHPrimeEdgeFun m (i, 0) = (⟨i.val - 1, by omega⟩, 3) := by
            simp [familyHPrimeEdgeFun, h0, hp]
          have h2 : familyHPrimeEdgeFun m (⟨i.val - 1, by omega⟩, 3) = (⟨1, by omega⟩, 0) := by
            simp [familyHPrimeEdgeFun, hi1, hm0]
          dsimp
          rw [h1, h2]
          exact Prod.ext (Fin.ext (by simp; omega)) rfl
        · have hi10 : i.val - 1 ≠ 0 := by omega
          have hi1p : i.val - 1 ≠ m + 1 := by omega
          have hi1m : i.val - 1 ≠ m := by omega
          have h1 : familyHPrimeEdgeFun m (i, 0) = (⟨i.val - 1, by omega⟩, 3) := by
            simp [familyHPrimeEdgeFun, h0, hp]
          have h2 : familyHPrimeEdgeFun m (⟨i.val - 1, by omega⟩, 3) =
              (⟨i.val - 1 + 1, by omega⟩, 0) := by
            simp [familyHPrimeEdgeFun, hi10, hi1p, hi1m]
          dsimp
          rw [h1, h2]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · by_cases hm : i.val = m
        · have hm0 : m ≠ 0 := by omega
          simp [familyHPrimeEdgeFun, hm0, hm]
        · simp [familyHPrimeEdgeFun, h0, hp, hm]
      · by_cases hi1 : i.val = 1
        · have hm0 : m ≠ 0 := by omega
          have h1 : familyHPrimeEdgeFun m (i, 2) = (Fin.last (m + 1), 2) := by
            simp [familyHPrimeEdgeFun, hi1, hm0]
          have h2 : familyHPrimeEdgeFun m (Fin.last (m + 1), 2) = (⟨1, by omega⟩, 2) := by
            simp [familyHPrimeEdgeFun, hm0]
          dsimp
          rw [h1, h2]
          exact Prod.ext (Fin.ext (by simp; omega)) rfl
        · have hi10 : i.val - 1 ≠ 0 := by omega
          have hi1p : i.val - 1 ≠ m + 1 := by omega
          have hi1m : i.val - 1 ≠ m := by omega
          have h1 : familyHPrimeEdgeFun m (i, 2) = (⟨i.val - 1, by omega⟩, 1) := by
            simp [familyHPrimeEdgeFun, h0, hp, hi1]
          have h2 : familyHPrimeEdgeFun m (⟨i.val - 1, by omega⟩, 1) =
              (⟨i.val - 1 + 1, by omega⟩, 2) := by
            simp [familyHPrimeEdgeFun, hi10, hi1p, hi1m]
          dsimp
          rw [h1, h2]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · by_cases hm : i.val = m
        · have hm0 : m ≠ 0 := by omega
          simp [familyHPrimeEdgeFun, hm0, hm]
        · simp [familyHPrimeEdgeFun, h0, hp, hm]

private theorem familyHPrimeEdgeFun_ne (m : ℕ) (x : Fin (m + 2) × Fin 4) :
    familyHPrimeEdgeFun m x ≠ x := by
  rcases x with ⟨i, k⟩
  have hi : i.val < m + 2 := i.isLt
  intro hEq
  have h1 := congrArg (fun p : Fin (m + 2) × Fin 4 ↦ p.1.val) hEq
  have h2 := congrArg (fun p : Fin (m + 2) × Fin 4 ↦ p.2.val) hEq
  by_cases h0 : i.val = 0
  · fin_cases k
    · simp [familyHPrimeEdgeFun, h0] at h1
    · simp [familyHPrimeEdgeFun, h0] at h1
    · simp [familyHPrimeEdgeFun, h0] at h1
    · by_cases hm : m = 0 <;> simp [familyHPrimeEdgeFun, h0, hm] at h1
  · by_cases hp : i.val = m + 1
    · fin_cases k
      · simp [familyHPrimeEdgeFun, hp] at h1
      · simp [familyHPrimeEdgeFun, hp] at h1
      · by_cases hm : m = 0 <;> simp [familyHPrimeEdgeFun, hp, hm] at h1
      · simp [familyHPrimeEdgeFun, hp] at h1
    · fin_cases k
      · simp [familyHPrimeEdgeFun, h0, hp] at h2
      · by_cases hm : i.val = m
        · have hm0 : m ≠ 0 := by omega
          simp [familyHPrimeEdgeFun, hm0, hm] at h2
        · simp [familyHPrimeEdgeFun, h0, hp, hm] at h2
      · by_cases hi1 : i.val = 1
        · have hm0 : m ≠ 0 := by omega
          simp [familyHPrimeEdgeFun, hi1, hm0] at h1
        · simp [familyHPrimeEdgeFun, h0, hp, hi1] at h2
      · by_cases hm : i.val = m
        · have hm0 : m ≠ 0 := by omega
          simp [familyHPrimeEdgeFun, hm0, hm] at h2
        · simp [familyHPrimeEdgeFun, h0, hp, hm] at h2

private def familyHPrimeEdgePair (m : ℕ) : PerfectMatching (Fin (4 * (m + 2))) :=
  PerfectMatching.congr (crossingSlotEquiv (m + 2))
    (PerfectMatching.ofInvolutive (familyHPrimeEdgeFun_involutive m) (familyHPrimeEdgeFun_ne m))

/-- The infinite ancestor family `H'_{m+1}` (`familyHPrime m : PDCode (m + 2)`): obtained from
`H_{m+1}` by promoting the leftmost virtual crossing to the real crossing `Fin.last (m + 1)`. -/
def familyHPrime (m : ℕ) : PDCode (m + 2) where
  halfEdge := 1
  edgePair := familyHPrimeEdgePair m
  crossinglessComponentCount := 0
  overPair := fun _ ↦ true

@[simp]
theorem familyHPrime_halfEdge (m : ℕ) : (familyHPrime m).halfEdge = 1 :=
  (rfl)

@[simp]
theorem familyHPrime_crossinglessComponentCount (m : ℕ) :
    (familyHPrime m).crossinglessComponentCount = 0 :=
  (rfl)

@[simp]
theorem familyHPrime_overPair (m : ℕ) (i : Fin (m + 2)) : (familyHPrime m).overPair i = true :=
  (rfl)

theorem familyHPrime_crossing (m : ℕ) (i : Fin (m + 2)) (k : Fin 4) :
    (familyHPrime m).crossing i k = crossingSlotEquiv (m + 2) (i, k) := by
  rw [crossing_apply, familyHPrime_halfEdge, Perm.one_apply]

private theorem familyHPrime_edgePair_crossing (m : ℕ) (i : Fin (m + 2)) (k : Fin 4) :
    (familyHPrime m).edgePair.val ((familyHPrime m).crossing i k) =
      crossingSlotEquiv (m + 2) (familyHPrimeEdgeFun m (i, k)) := by
  rw [familyHPrime_crossing, familyHPrime, familyHPrimeEdgePair, PerfectMatching.congr_val]
  simp

end FamilyHPrimeDef

section FamilyHPrimeProps

private theorem familyHPrime_edgePair_self_ne (m : ℕ) (k l : Fin 4) :
    (familyHPrime m).edgePair.val ((familyHPrime m).crossing (Fin.last (m + 1)) k) ≠
      (familyHPrime m).crossing (Fin.last (m + 1)) l := by
  rw [familyHPrime_edgePair_crossing, familyHPrime_crossing]
  intro hEq
  have hpair := congrArg (Fin.val ∘ Prod.fst) ((crossingSlotEquiv (m + 2)).injective hEq)
  fin_cases k <;> dsimp [familyHPrimeEdgeFun] at hpair
  · simp at hpair
  · simp at hpair
  · by_cases hm : m = 0 <;> simp [hm] at hpair
  · simp at hpair

/-- Virtualizing the last real crossing `Fin.last (m + 1)` of `familyHPrime m` yields
`familyH m`. -/
theorem virtualizeCrossing_familyHPrime (m : ℕ) :
    virtualizeCrossing (familyHPrime m) (Fin.last (m + 1)) = familyH m := by
  set D' := familyHPrime m
  set p : Fin (m + 2) := Fin.last (m + 1)
  have hdet : virtualDetachedCount D' p = 0 :=
    virtualDetachedCount_eq_zero_of_edgePair_crossing_ne D' p (familyHPrime_edgePair_self_ne m)
  have hep (i : Fin (m + 2)) (k : Fin 4) :
      D'.edgePair.val (D'.crossing i k) =
        crossingSlotEquiv (m + 2) (familyHPrimeEdgeFun m (i, k)) :=
    familyHPrime_edgePair_crossing m i k
  have hcr (i : Fin (m + 2)) (k : Fin 4) :
      D'.crossing i k = crossingSlotEquiv (m + 2) (i, k) :=
    familyHPrime_crossing m i k
  have hopp (k : Fin 4) : oppositeCrossingSlot k = k + 2 := oppositeCrossingSlot_apply k
  have hsa (a : Fin (m + 1)) : (p.succAbove a).val = a.val := by
    simp [p, Fin.succAbove_last]
  have mk_ep (a b : Fin (m + 2)) (ka kb : Fin 4)
      (hf1 : (familyHPrimeEdgeFun m (a, ka)).1.val = b.val)
      (hf2 : (familyHPrimeEdgeFun m (a, ka)).2 = kb) :
      D'.edgePair.val (D'.crossing a ka) = D'.crossing b kb := by
    rw [hep, hcr]
    exact congrArg (crossingSlotEquiv (m + 2)) (Prod.ext (Fin.ext hf1) hf2)
  apply PDCode.ext
  · simp [virtualizeCrossing_halfEdge, familyH_halfEdge]
  · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv (m + 1)).surjective x
    have hi_lt : i.val < m + 1 := i.isLt
    have hsip : i.val ≠ m + 1 := by omega
    change (virtualizeCrossing D' p).edgePair.val (crossingSlotEquiv (m + 1) (i, k)) =
      (familyH m).edgePair.val (crossingSlotEquiv (m + 1) (i, k))
    have hRHS : (familyH m).edgePair.val (crossingSlotEquiv (m + 1) (i, k)) =
        crossingSlotEquiv (m + 1) (familyHEdgeFun m (i, k)) := by
      rw [← familyH_crossing m i k, familyH_edgePair_crossing]
    rw [hRHS]
    fin_cases k
    · by_cases hi0 : i.val = 0
      · simp only [familyHEdgeFun, hi0]
        have h1 := mk_ep (p.succAbove i) p 0 1
          (by simp [familyHPrimeEdgeFun, hi0, p])
          (by simp [familyHPrimeEdgeFun, hsa, hi0])
        have h2 : D'.edgePair.val (D'.crossing p (oppositeCrossingSlot 1)) =
            D'.crossing (p.succAbove i) 2 := by
          rw [hopp, show (1 : Fin 4) + 2 = 3 by decide]
          exact mk_ep p (p.succAbove i) 3 2
            (by simp [familyHPrimeEdgeFun, hi0, p])
            (by simp [familyHPrimeEdgeFun, p])
        exact virtualizeCrossing_edgePair_val_of_edgePair_val_eq_crossing D' p h1 h2
      · simp only [familyHEdgeFun, hi0]
        have h1 := mk_ep (p.succAbove i) (p.succAbove ⟨i.val - 1, by omega⟩) 0 3
          (by simp [familyHPrimeEdgeFun, hsa, hi0, hsip])
          (by simp [familyHPrimeEdgeFun, hsa, hi0, hsip])
        exact virtualizeCrossing_edgePair_val_of_edgePair_val_eq D' p h1
    · by_cases hi0 : i.val = 0
      · have h1 := mk_ep (p.succAbove i) p 1 0
          (by simp [familyHPrimeEdgeFun, hi0, p])
          (by simp [familyHPrimeEdgeFun, hsa, hi0])
        by_cases hm : m = 0
        · have him : i.val = m := by omega
          simp only [familyHEdgeFun, him, ↓reduceDIte]
          have h2 : D'.edgePair.val (D'.crossing p (oppositeCrossingSlot 0)) =
              D'.crossing (p.succAbove i) 3 := by
            rw [hopp, show (0 : Fin 4) + 2 = 2 by decide]
            exact mk_ep p (p.succAbove i) 2 3
              (by simp [familyHPrimeEdgeFun, hi0, hm, p])
              (by simp [familyHPrimeEdgeFun, hm, p])
          exact virtualizeCrossing_edgePair_val_of_edgePair_val_eq_crossing D' p h1 h2
        · have him : i.val ≠ m := by omega
          simp only [familyHEdgeFun, him, ↓reduceDIte]
          have h2 : D'.edgePair.val (D'.crossing p (oppositeCrossingSlot 0)) =
              D'.crossing (p.succAbove ⟨i.val + 1, by omega⟩) 2 := by
            rw [hopp, show (0 : Fin 4) + 2 = 2 by decide]
            exact mk_ep p (p.succAbove ⟨i.val + 1, by omega⟩) 2 2
              (by simp [familyHPrimeEdgeFun, hi0, hm, p])
              (by simp [familyHPrimeEdgeFun, hm, p])
          exact virtualizeCrossing_edgePair_val_of_edgePair_val_eq_crossing D' p h1 h2
      · by_cases him : i.val = m
        · have hm0 : m ≠ 0 := by omega
          simp only [familyHEdgeFun, him, ↓reduceDIte]
          have h1 := mk_ep (p.succAbove i) (p.succAbove i) 1 3
            (by simp [familyHPrimeEdgeFun, hsa, hm0, him])
            (by simp [familyHPrimeEdgeFun, hsa, hm0, him])
          exact virtualizeCrossing_edgePair_val_of_edgePair_val_eq D' p h1
        · simp only [familyHEdgeFun, him, ↓reduceDIte]
          have h1 := mk_ep (p.succAbove i) (p.succAbove ⟨i.val + 1, by omega⟩) 1 2
            (by simp [familyHPrimeEdgeFun, hsa, hi0, hsip, him])
            (by simp [familyHPrimeEdgeFun, hsa, hi0, hsip, him])
          exact virtualizeCrossing_edgePair_val_of_edgePair_val_eq D' p h1
    · by_cases hi0 : i.val = 0
      · simp only [familyHEdgeFun, hi0]
        have h1 := mk_ep (p.succAbove i) p 2 3
          (by simp [familyHPrimeEdgeFun, hi0, p])
          (by simp [familyHPrimeEdgeFun, hsa, hi0])
        have h2 : D'.edgePair.val (D'.crossing p (oppositeCrossingSlot 3)) =
            D'.crossing (p.succAbove i) 0 := by
          rw [hopp, show (3 : Fin 4) + 2 = 1 by decide]
          exact mk_ep p (p.succAbove i) 1 0
            (by simp [familyHPrimeEdgeFun, hi0, p])
            (by simp [familyHPrimeEdgeFun, p])
        exact virtualizeCrossing_edgePair_val_of_edgePair_val_eq_crossing D' p h1 h2
      · simp only [familyHEdgeFun, hi0]
        by_cases hi1 : i.val = 1
        · have hm0 : m ≠ 0 := by omega
          have h1 := mk_ep (p.succAbove i) p 2 2
            (by simp [familyHPrimeEdgeFun, hi1, hm0, p])
            (by simp [familyHPrimeEdgeFun, hsa, hi1, hm0])
          have h2 : D'.edgePair.val (D'.crossing p (oppositeCrossingSlot 2)) =
              D'.crossing (p.succAbove ⟨i.val - 1, by omega⟩) 1 := by
            rw [hopp, show (2 : Fin 4) + 2 = 0 by decide]
            exact mk_ep p (p.succAbove ⟨i.val - 1, by omega⟩) 0 1
              (by simp [familyHPrimeEdgeFun, hi1, p])
              (by simp [familyHPrimeEdgeFun, p])
          exact virtualizeCrossing_edgePair_val_of_edgePair_val_eq_crossing D' p h1 h2
        · have h1 := mk_ep (p.succAbove i) (p.succAbove ⟨i.val - 1, by omega⟩) 2 1
            (by simp [familyHPrimeEdgeFun, hsa, hi0, hsip, hi1])
            (by simp [familyHPrimeEdgeFun, hsa, hi0, hsip, hi1])
          exact virtualizeCrossing_edgePair_val_of_edgePair_val_eq D' p h1
    · by_cases hi0 : i.val = 0
      · by_cases hm : m = 0
        · have him : i.val = m := by omega
          simp only [familyHEdgeFun, him, ↓reduceDIte]
          have h1 := mk_ep (p.succAbove i) p 3 2
            (by simp [familyHPrimeEdgeFun, hi0, hm, p])
            (by simp [familyHPrimeEdgeFun, hsa, hi0, hm])
          have h2 : D'.edgePair.val (D'.crossing p (oppositeCrossingSlot 2)) =
              D'.crossing (p.succAbove i) 1 := by
            rw [hopp, show (2 : Fin 4) + 2 = 0 by decide]
            exact mk_ep p (p.succAbove i) 0 1
              (by simp [familyHPrimeEdgeFun, hi0, p])
              (by simp [familyHPrimeEdgeFun, p])
          exact virtualizeCrossing_edgePair_val_of_edgePair_val_eq_crossing D' p h1 h2
        · have him : i.val ≠ m := by omega
          simp only [familyHEdgeFun, him, ↓reduceDIte]
          have h1 := mk_ep (p.succAbove i) (p.succAbove ⟨i.val + 1, by omega⟩) 3 0
            (by simp [familyHPrimeEdgeFun, hsa, hi0, hm])
            (by simp [familyHPrimeEdgeFun, hsa, hi0, hm])
          exact virtualizeCrossing_edgePair_val_of_edgePair_val_eq D' p h1
      · by_cases him : i.val = m
        · have hm0 : m ≠ 0 := by omega
          simp only [familyHEdgeFun, him, ↓reduceDIte]
          have h1 := mk_ep (p.succAbove i) (p.succAbove i) 3 1
            (by simp [familyHPrimeEdgeFun, hsa, hm0, him])
            (by simp [familyHPrimeEdgeFun, hsa, hm0, him])
          exact virtualizeCrossing_edgePair_val_of_edgePair_val_eq D' p h1
        · simp only [familyHEdgeFun, him, ↓reduceDIte]
          have h1 := mk_ep (p.succAbove i) (p.succAbove ⟨i.val + 1, by omega⟩) 3 0
            (by simp [familyHPrimeEdgeFun, hsa, hi0, hsip, him])
            (by simp [familyHPrimeEdgeFun, hsa, hi0, hsip, him])
          exact virtualizeCrossing_edgePair_val_of_edgePair_val_eq D' p h1
  · dsimp only [D']
    rw [virtualizeCrossing_crossinglessComponentCount, familyHPrime_crossinglessComponentCount,
      hdet, familyH_crossinglessComponentCount]
  · funext i
    dsimp only [D']
    simp

private theorem stateLoopCount_eq_two_of_exists_two_circles {N : ℕ} (D : PDCode N)
    (hc0 : D.crossinglessComponentCount = 0) (s : Fin N → Bool) (x₀ x₁ : Fin (4 * N))
    (hne : (⟦x₀⟧ : D.CrossingCircle s) ≠ ⟦x₁⟧)
    (hcov : ∀ y : Fin (4 * N),
      (⟦y⟧ : D.CrossingCircle s) = ⟦x₀⟧ ∨ (⟦y⟧ : D.CrossingCircle s) = ⟦x₁⟧) :
    D.stateLoopCount s = 2 := by
  let g : Fin 4 → Quotient (SameCycle.setoid (D.statePerm s)) := fun i ↦
    match i with
    | 0 => ⟦x₀⟧
    | 1 => ⟦D.edgePair.val x₀⟧
    | 2 => ⟦x₁⟧
    | 3 => ⟦D.edgePair.val x₁⟧
  have hrev (x : Fin (4 * N)) :
      (⟦D.edgePair.val x⟧ : Quotient (SameCycle.setoid (D.statePerm s))) ≠ ⟦x⟧ := by
    rw [← stateCycleReversal_mk D s x]
    exact (isPerfectMatching_iff.mp (D.isPerfectMatching_stateCycleReversal s)).2 ⟦x⟧
  have hsep {a b : Fin (4 * N)} (ha : (⟦a⟧ : D.CrossingCircle s) = ⟦x₀⟧)
      (hb : (⟦b⟧ : D.CrossingCircle s) = ⟦x₁⟧) :
      (⟦a⟧ : Quotient (SameCycle.setoid (D.statePerm s))) ≠ ⟦b⟧ := by
    intro hEq
    exact hne
      (ha.symm.trans ((CrossingCircle.mk_eq_mk_iff.mpr (.inl (Quotient.exact hEq))).trans hb))
  have hinj : Function.Injective g := by
    intro a b hEq
    fin_cases a <;> fin_cases b <;> dsimp [g] at hEq
    · rfl
    · exact absurd hEq.symm (hrev x₀)
    · exact absurd hEq (hsep rfl rfl)
    · exact absurd hEq (hsep rfl (CrossingCircle.mk_edgePair (D := D) (s := s) x₁))
    · exact absurd hEq (hrev x₀)
    · rfl
    · exact absurd hEq (hsep (CrossingCircle.mk_edgePair (D := D) (s := s) x₀) rfl)
    · exact absurd hEq (hsep (CrossingCircle.mk_edgePair (D := D) (s := s) x₀)
        (CrossingCircle.mk_edgePair (D := D) (s := s) x₁))
    · exact absurd hEq.symm (hsep rfl rfl)
    · exact absurd hEq.symm (hsep (CrossingCircle.mk_edgePair (D := D) (s := s) x₀) rfl)
    · rfl
    · exact absurd hEq.symm (hrev x₁)
    · exact absurd hEq.symm (hsep rfl (CrossingCircle.mk_edgePair (D := D) (s := s) x₁))
    · exact absurd hEq.symm (hsep (CrossingCircle.mk_edgePair (D := D) (s := s) x₀)
        (CrossingCircle.mk_edgePair (D := D) (s := s) x₁))
    · exact absurd hEq (hrev x₁)
    · rfl
  have hsurj : Function.Surjective g := by
    intro q
    induction q using Quotient.ind with | _ y
    rcases hcov y with h0 | h1
    · rcases CrossingCircle.mk_eq_mk_iff.mp h0.symm with hcyc | hcyc
      · exact ⟨0, Quotient.sound hcyc⟩
      · exact ⟨1, Quotient.sound hcyc⟩
    · rcases CrossingCircle.mk_eq_mk_iff.mp h1.symm with hcyc | hcyc
      · exact ⟨2, Quotient.sound hcyc⟩
      · exact ⟨3, Quotient.sound hcyc⟩
  have hcard : Nat.card (Quotient (SameCycle.setoid (D.statePerm s))) = 4 :=
    (Nat.card_eq_of_bijective g ⟨hinj, hsurj⟩).symm.trans (Nat.card_fin 4)
  rw [PDCode.stateLoopCount_def, hc0, add_zero, orbitCount_def, hcard]

private theorem crossingCircle_mk_ne_of_invariant {N : ℕ} {D : PDCode N} {s : Fin N → Bool}
    (P : Fin (4 * N) → Bool)
    (hep : ∀ x, P (D.edgePair.val x) = P x)
    (hsm : ∀ x, P (D.smoothingTurn (D.smoothingChoice s) x) = P x)
    {a b : Fin (4 * N)} (hab : P a ≠ P b) :
    (⟦a⟧ : D.CrossingCircle s) ≠ ⟦b⟧ := by
  have hperm (x : Fin (4 * N)) : P (D.statePerm s x) = P x := by
    rw [statePerm_apply, hsm, hep]
  have hinv (x : Fin (4 * N)) : P ((D.statePerm s)⁻¹ x) = P x := by
    calc
      P ((D.statePerm s)⁻¹ x) = P (D.statePerm s ((D.statePerm s)⁻¹ x)) := (hperm _).symm
      _ = P x := by simp
  have hzpow (x : Fin (4 * N)) (z : ℤ) : P (((D.statePerm s) ^ z) x) = P x := by
    induction z using Int.induction_on with
    | zero => simp
    | succ k ih =>
        rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, hperm, ih]
    | pred k ih =>
        rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply,
          hinv, ih]
  intro hEq
  rcases CrossingCircle.mk_eq_mk_iff.mp hEq with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact hab (by rw [← hz, hzpow])
  · exact hab (by rw [← hz, hzpow, hep])

private theorem familyHPrime_crossing_mid_eq {m : ℕ} {s : Fin (m + 2) → Bool}
    {X : (familyHPrime m).CrossingCircle s}
    (h03 : (⟦(familyHPrime m).crossing ⟨0, Nat.succ_pos _⟩ 3⟧ :
      (familyHPrime m).CrossingCircle s) = X)
    (hp2 : (⟦(familyHPrime m).crossing (Fin.last (m + 1)) 2⟧ :
      (familyHPrime m).CrossingCircle s) = X)
    (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m) (k : Fin 4) :
    (⟦(familyHPrime m).crossing ⟨j, by omega⟩ k⟧ : (familyHPrime m).CrossingCircle s) = X := by
  have step : ∀ t : ℕ, 1 ≤ t → (ht : t ≤ m) → ∀ l : Fin 4,
      (⟦(familyHPrime m).crossing ⟨t, by omega⟩ l⟧ : (familyHPrime m).CrossingCircle s) = X := by
    intro t
    induction t with
    | zero =>
        intro ht1
        exact absurd ht1 (by omega)
    | succ r ih =>
        intro _ hrm l
        by_cases hr0 : r = 0
        · subst hr0
          have hm0 : m ≠ 0 := by omega
          have h0 : (⟦(familyHPrime m).crossing ⟨1, by omega⟩ 0⟧ :
              (familyHPrime m).CrossingCircle s) = X := by
            have hep : (familyHPrime m).edgePair.val ((familyHPrime m).crossing ⟨1, by omega⟩ 0) =
                (familyHPrime m).crossing ⟨0, Nat.succ_pos _⟩ 3 := by
              rw [familyHPrime_edgePair_crossing, familyHPrime_crossing]; congr 1
              simp [familyHPrimeEdgeFun, hm0]
            exact ((CrossingCircle.mk_edgePair (D := familyHPrime m) (s := s) _).symm.trans
              (congrArg _ hep)).trans h03
          have h2 : (⟦(familyHPrime m).crossing ⟨1, by omega⟩ 2⟧ :
              (familyHPrime m).CrossingCircle s) = X := by
            have hep : (familyHPrime m).edgePair.val ((familyHPrime m).crossing ⟨1, by omega⟩ 2) =
                (familyHPrime m).crossing (Fin.last (m + 1)) 2 := by
              rw [familyHPrime_edgePair_crossing, familyHPrime_crossing]; congr 1
              simp [familyHPrimeEdgeFun, hm0]
            exact ((CrossingCircle.mk_edgePair (D := familyHPrime m) (s := s) _).symm.trans
              (congrArg _ hep)).trans hp2
          exact (mk_crossing_eq_of_zero_eq_two (familyHPrime m) s ⟨1, by omega⟩
            (h0.trans h2.symm) l).trans h0
        · have hr1 : 1 ≤ r := by omega
          have hrm' : r ≤ m := by omega
          have hrm_ne : r ≠ m := by omega
          have h0 : (⟦(familyHPrime m).crossing ⟨r + 1, by omega⟩ 0⟧ :
              (familyHPrime m).CrossingCircle s) = X := by
            have hep : (familyHPrime m).edgePair.val
                  ((familyHPrime m).crossing ⟨r + 1, by omega⟩ 0) =
                (familyHPrime m).crossing ⟨r, by omega⟩ 3 := by
              rw [familyHPrime_edgePair_crossing, familyHPrime_crossing]; congr 1
              simp [familyHPrimeEdgeFun, hrm_ne]
            exact ((CrossingCircle.mk_edgePair (D := familyHPrime m) (s := s) _).symm.trans
              (congrArg _ hep)).trans (ih hr1 hrm' 3)
          have h2 : (⟦(familyHPrime m).crossing ⟨r + 1, by omega⟩ 2⟧ :
              (familyHPrime m).CrossingCircle s) = X := by
            have hep : (familyHPrime m).edgePair.val
                  ((familyHPrime m).crossing ⟨r + 1, by omega⟩ 2) =
                (familyHPrime m).crossing ⟨r, by omega⟩ 1 := by
              rw [familyHPrime_edgePair_crossing, familyHPrime_crossing]; congr 1
              simp [familyHPrimeEdgeFun, hr0, hrm_ne]
            exact ((CrossingCircle.mk_edgePair (D := familyHPrime m) (s := s) _).symm.trans
              (congrArg _ hep)).trans (ih hr1 hrm' 1)
          exact (mk_crossing_eq_of_zero_eq_two (familyHPrime m) s ⟨r + 1, by omega⟩
            (h0.trans h2.symm) l).trans h0
  exact step j hj1 hjm k

private def familyHPrimeSmallPred (m : ℕ) (b : Bool) (x : Fin (4 * (m + 2))) : Bool :=
  let ik := (crossingSlotEquiv (m + 2)).symm x
  if b then
    (decide (ik.1.val = 0) || decide (ik.1.val = m + 1)) &&
      (decide (ik.2 = 0) || decide (ik.2 = 1))
  else
    (decide (ik.1.val = 0) && (decide (ik.2 = 1) || decide (ik.2 = 2))) ||
      (decide (ik.1.val = m + 1) && (decide (ik.2 = 0) || decide (ik.2 = 3)))

private theorem familyHPrimeSmallPred_edgePair (m : ℕ) (b : Bool) (x : Fin (4 * (m + 2))) :
    familyHPrimeSmallPred m b ((familyHPrime m).edgePair.val x) =
      familyHPrimeSmallPred m b x := by
  obtain ⟨z, rfl⟩ := (familyHPrime m).halfEdge.surjective x
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv (m + 2)).surjective z
  have hi_lt : i.val < m + 2 := i.isLt
  rw [← (familyHPrime m).crossing_apply, familyHPrime_edgePair_crossing,
    familyHPrime_crossing]
  simp only [familyHPrimeSmallPred, Equiv.symm_apply_apply]
  fin_cases k <;> dsimp [familyHPrimeEdgeFun]
  · by_cases hi0 : i.val = 0
    · cases b <;> simp [hi0]
    · by_cases hip : i.val = m + 1
      · cases b <;> simp [hip]
      · have hip' : i.val - 1 ≠ m + 1 := by omega
        cases b <;> simp [hi0, hip, hip']
  · by_cases hi0 : i.val = 0
    · cases b <;> simp [hi0]
    · by_cases hip : i.val = m + 1
      · cases b <;> simp [hip]
      · by_cases him : i.val = m
        · have hm0 : m ≠ 0 := by omega
          cases b <;> simp [hm0, him]
        · cases b <;> simp [hi0, hip, him]
  · by_cases hi0 : i.val = 0
    · cases b <;> simp [hi0]
    · by_cases hip : i.val = m + 1
      · by_cases hm : m = 0
        · cases b <;> simp [hip, hm]
        · cases b <;> simp [hip, hm]
      · by_cases hi1 : i.val = 1
        · have hm0 : m ≠ 0 := by omega
          cases b <;> simp [hi1, hm0]
        · have hi0' : i.val - 1 ≠ 0 := by omega
          have hip' : i.val - 1 ≠ m + 1 := by omega
          cases b <;> simp [hi0, hip, hi1, hi0', hip']
  · by_cases hi0 : i.val = 0
    · by_cases hm : m = 0
      · cases b <;> simp [hi0, hm]
      · cases b <;> simp [hi0, hm]
    · by_cases hip : i.val = m + 1
      · cases b <;> simp [hip]
      · by_cases him : i.val = m
        · have hm0 : m ≠ 0 := by omega
          cases b <;> simp [hm0, him]
        · cases b <;> simp [hi0, hip, him]

private theorem familyHPrimeSmallPred_smoothingTurn (m : ℕ) (b : Bool) (s : Fin (m + 2) → Bool)
    (hs0 : s ⟨0, Nat.succ_pos _⟩ = b) (hsp : s (Fin.last (m + 1)) = b)
    (x : Fin (4 * (m + 2))) :
    familyHPrimeSmallPred m b
        ((familyHPrime m).smoothingTurn ((familyHPrime m).smoothingChoice s) x) =
      familyHPrimeSmallPred m b x := by
  obtain ⟨z, rfl⟩ := (familyHPrime m).halfEdge.surjective x
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv (m + 2)).surjective z
  rw [← (familyHPrime m).crossing_apply, (familyHPrime m).crossing_apply,
    (familyHPrime m).smoothingTurn_crossing, ← (familyHPrime m).crossing_apply,
    familyHPrime_crossing, familyHPrime_crossing]
  simp only [familyHPrimeSmallPred, Equiv.symm_apply_apply]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext hi0
    have hch : (familyHPrime m).smoothingChoice s i = b := by
      rw [hi_eq]
      cases hb : b
      · rw [smoothingChoice_of_false _ (hs0.trans hb)]; rfl
      · rw [smoothingChoice_of_true _ (hs0.trans hb)]; rfl
    rw [hch]
    cases b <;> fin_cases k <;>
      simp [hi0, slotSmoothing_true, slotSmoothing_false, Equiv.swap_apply_def]
  · by_cases hip : i.val = m + 1
    · have hi_eq : i = Fin.last (m + 1) := Fin.ext hip
      have hch : (familyHPrime m).smoothingChoice s i = b := by
        rw [hi_eq]
        cases hb : b
        · rw [smoothingChoice_of_false _ (hsp.trans hb)]; rfl
        · rw [smoothingChoice_of_true _ (hsp.trans hb)]; rfl
      rw [hch]
      cases b <;> fin_cases k <;>
        simp [hip, slotSmoothing_true, slotSmoothing_false, Equiv.swap_apply_def]
    · cases b <;> simp [hi0, hip]

private theorem familyHPrime_two_circles_of_endpoints (m : ℕ) (b : Bool) (s : Fin (m + 2) → Bool)
    (hs0 : s ⟨0, Nat.succ_pos _⟩ = b) (hsp : s (Fin.last (m + 1)) = b) :
    ((familyHPrime m).stateLoopCount s = 2) ∧
      ((⟦(familyHPrime m).crossing ⟨0, Nat.succ_pos _⟩ 0⟧ :
          (familyHPrime m).CrossingCircle s) ≠
        ⟦(familyHPrime m).crossing ⟨0, Nat.succ_pos _⟩ 2⟧) ∧
      ((⟦(familyHPrime m).crossing (Fin.last (m + 1)) 0⟧ :
          (familyHPrime m).CrossingCircle s) ≠
        ⟦(familyHPrime m).crossing (Fin.last (m + 1)) 2⟧) := by
  let c₀ : Fin (m + 2) := ⟨0, Nat.succ_pos _⟩
  let p : Fin (m + 2) := Fin.last (m + 1)
  have hslot (i : Fin (m + 2)) (k : Fin 4) :
      (⟦(familyHPrime m).crossing i
            (slotSmoothing ((familyHPrime m).smoothingChoice s i) k)⟧ :
          (familyHPrime m).CrossingCircle s) =
        ⟦(familyHPrime m).crossing i k⟧ :=
    CrossingCircle.mk_crossing_slotSmoothing (D := familyHPrime m) (s := s) i k
  have hep_p0 : (⟦(familyHPrime m).crossing p 0⟧ : (familyHPrime m).CrossingCircle s) =
      ⟦(familyHPrime m).crossing c₀ 1⟧ := by
    have heq : (familyHPrime m).edgePair.val ((familyHPrime m).crossing p 0) =
        (familyHPrime m).crossing c₀ 1 := by
      rw [familyHPrime_edgePair_crossing, familyHPrime_crossing]; congr 1
      simp [p, c₀, familyHPrimeEdgeFun]
    exact (CrossingCircle.mk_edgePair (D := familyHPrime m) (s := s) _).symm.trans (congrArg _ heq)
  have hep_p1 : (⟦(familyHPrime m).crossing p 1⟧ : (familyHPrime m).CrossingCircle s) =
      ⟦(familyHPrime m).crossing c₀ 0⟧ := by
    have heq : (familyHPrime m).edgePair.val ((familyHPrime m).crossing p 1) =
        (familyHPrime m).crossing c₀ 0 := by
      rw [familyHPrime_edgePair_crossing, familyHPrime_crossing]; congr 1
      simp [p, c₀, familyHPrimeEdgeFun]
    exact (CrossingCircle.mk_edgePair (D := familyHPrime m) (s := s) _).symm.trans (congrArg _ heq)
  have hep_p3 : (⟦(familyHPrime m).crossing p 3⟧ : (familyHPrime m).CrossingCircle s) =
      ⟦(familyHPrime m).crossing c₀ 2⟧ := by
    have heq : (familyHPrime m).edgePair.val ((familyHPrime m).crossing p 3) =
        (familyHPrime m).crossing c₀ 2 := by
      rw [familyHPrime_edgePair_crossing, familyHPrime_crossing]; congr 1
      simp [p, c₀, familyHPrimeEdgeFun]
    exact (CrossingCircle.mk_edgePair (D := familyHPrime m) (s := s) _).symm.trans (congrArg _ heq)
  have hsep0 : (⟦(familyHPrime m).crossing c₀ 0⟧ : (familyHPrime m).CrossingCircle s) ≠
      ⟦(familyHPrime m).crossing c₀ 2⟧ := by
    refine crossingCircle_mk_ne_of_invariant (familyHPrimeSmallPred m b)
      (familyHPrimeSmallPred_edgePair m b)
      (familyHPrimeSmallPred_smoothingTurn m b s hs0 hsp) ?_
    rw [familyHPrime_crossing, familyHPrime_crossing]
    cases b <;> simp [familyHPrimeSmallPred, c₀]
  have hsep_p : (⟦(familyHPrime m).crossing p 0⟧ : (familyHPrime m).CrossingCircle s) ≠
      ⟦(familyHPrime m).crossing p 2⟧ := by
    refine crossingCircle_mk_ne_of_invariant (familyHPrimeSmallPred m b)
      (familyHPrimeSmallPred_edgePair m b)
      (familyHPrimeSmallPred_smoothingTurn m b s hs0 hsp) ?_
    rw [familyHPrime_crossing, familyHPrime_crossing]
    dsimp only [familyHPrimeSmallPred]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    cases b <;> simp [p]
  have hch0 : (familyHPrime m).smoothingChoice s c₀ = b := by
    cases hb : b
    · rw [smoothingChoice_of_false _ (hs0.trans hb)]; rfl
    · rw [smoothingChoice_of_true _ (hs0.trans hb)]; rfl
  have hchp : (familyHPrime m).smoothingChoice s p = b := by
    cases hb : b
    · rw [smoothingChoice_of_false _ (hsp.trans hb)]; rfl
    · rw [smoothingChoice_of_true _ (hsp.trans hb)]; rfl
  have hcov : ∀ y : Fin (4 * (m + 2)),
      (⟦y⟧ : (familyHPrime m).CrossingCircle s) = ⟦(familyHPrime m).crossing c₀ 0⟧ ∨
        (⟦y⟧ : (familyHPrime m).CrossingCircle s) = ⟦(familyHPrime m).crossing c₀ 2⟧ := by
    intro y
    obtain ⟨z, rfl⟩ := (familyHPrime m).halfEdge.surjective y
    obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv (m + 2)).surjective z
    rw [← (familyHPrime m).crossing_apply]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = c₀ := Fin.ext hi0
      rw [hi_eq]
      cases b
      · have h30 : (⟦(familyHPrime m).crossing c₀ 3⟧ : (familyHPrime m).CrossingCircle s) =
            ⟦(familyHPrime m).crossing c₀ 0⟧ := by
          have hs := hslot c₀ 0
          rwa [hch0, show slotSmoothing false 0 = 3 by rw [slotSmoothing_false]; decide] at hs
        have h12 : (⟦(familyHPrime m).crossing c₀ 1⟧ : (familyHPrime m).CrossingCircle s) =
            ⟦(familyHPrime m).crossing c₀ 2⟧ := by
          have hs := hslot c₀ 2
          rwa [hch0, show slotSmoothing false 2 = 1 by rw [slotSmoothing_false]; decide] at hs
        fin_cases k
        · exact .inl rfl
        · exact .inr h12
        · exact .inr rfl
        · exact .inl h30
      · have h10 : (⟦(familyHPrime m).crossing c₀ 1⟧ : (familyHPrime m).CrossingCircle s) =
            ⟦(familyHPrime m).crossing c₀ 0⟧ := by
          have hs := hslot c₀ 0
          rwa [hch0, show slotSmoothing true 0 = 1 by rw [slotSmoothing_true]; decide] at hs
        have h32 : (⟦(familyHPrime m).crossing c₀ 3⟧ : (familyHPrime m).CrossingCircle s) =
            ⟦(familyHPrime m).crossing c₀ 2⟧ := by
          have hs := hslot c₀ 2
          rwa [hch0, show slotSmoothing true 2 = 3 by rw [slotSmoothing_true]; decide] at hs
        fin_cases k
        · exact .inl rfl
        · exact .inl h10
        · exact .inr rfl
        · exact .inr h32
    · by_cases hip : i.val = m + 1
      · have hi_eq : i = p := Fin.ext hip
        rw [hi_eq]
        cases b
        · have hp21 : (⟦(familyHPrime m).crossing p 2⟧ : (familyHPrime m).CrossingCircle s) =
              ⟦(familyHPrime m).crossing p 1⟧ := by
            have hs := hslot p 1
            rwa [hchp, show slotSmoothing false 1 = 2 by rw [slotSmoothing_false]; decide] at hs
          have hc12 : (⟦(familyHPrime m).crossing c₀ 1⟧ : (familyHPrime m).CrossingCircle s) =
              ⟦(familyHPrime m).crossing c₀ 2⟧ := by
            have hs := hslot c₀ 2
            rwa [hch0, show slotSmoothing false 2 = 1 by rw [slotSmoothing_false]; decide] at hs
          fin_cases k
          · exact .inr (hep_p0.trans hc12)
          · exact .inl hep_p1
          · exact .inl (hp21.trans hep_p1)
          · exact .inr hep_p3
        · have hp23 : (⟦(familyHPrime m).crossing p 2⟧ : (familyHPrime m).CrossingCircle s) =
              ⟦(familyHPrime m).crossing p 3⟧ := by
            have hs := hslot p 3
            rwa [hchp, show slotSmoothing true 3 = 2 by rw [slotSmoothing_true]; decide] at hs
          have hc10 : (⟦(familyHPrime m).crossing c₀ 1⟧ : (familyHPrime m).CrossingCircle s) =
              ⟦(familyHPrime m).crossing c₀ 0⟧ := by
            have hs := hslot c₀ 0
            rwa [hch0, show slotSmoothing true 0 = 1 by rw [slotSmoothing_true]; decide] at hs
          fin_cases k
          · exact .inl (hep_p0.trans hc10)
          · exact .inl hep_p1
          · exact .inr (hp23.trans hep_p3)
          · exact .inr hep_p3
      · have hi1 : 1 ≤ i.val := by omega
        have him : i.val ≤ m := by omega
        cases b
        · have hc03 : (⟦(familyHPrime m).crossing c₀ 3⟧ : (familyHPrime m).CrossingCircle s) =
              ⟦(familyHPrime m).crossing c₀ 0⟧ := by
            have hs := hslot c₀ 0
            rwa [hch0, show slotSmoothing false 0 = 3 by rw [slotSmoothing_false]; decide] at hs
          have hp2 : (⟦(familyHPrime m).crossing p 2⟧ : (familyHPrime m).CrossingCircle s) =
              ⟦(familyHPrime m).crossing c₀ 0⟧ := by
            have hs := hslot p 1
            rw [hchp, show slotSmoothing false 1 = 2 by rw [slotSmoothing_false]; decide] at hs
            exact hs.trans hep_p1
          exact .inl (familyHPrime_crossing_mid_eq hc03 hp2 i.val hi1 him k)
        · have hc03 : (⟦(familyHPrime m).crossing c₀ 3⟧ : (familyHPrime m).CrossingCircle s) =
              ⟦(familyHPrime m).crossing c₀ 2⟧ := by
            have hs := hslot c₀ 2
            rwa [hch0, show slotSmoothing true 2 = 3 by rw [slotSmoothing_true]; decide] at hs
          have hp2 : (⟦(familyHPrime m).crossing p 2⟧ : (familyHPrime m).CrossingCircle s) =
              ⟦(familyHPrime m).crossing c₀ 2⟧ := by
            have hs := hslot p 3
            rw [hchp, show slotSmoothing true 3 = 2 by rw [slotSmoothing_true]; decide] at hs
            exact hs.trans hep_p3
          exact .inr (familyHPrime_crossing_mid_eq hc03 hp2 i.val hi1 him k)
  exact ⟨stateLoopCount_eq_two_of_exists_two_circles (familyHPrime m)
    (familyHPrime_crossinglessComponentCount m) s _ _ hsep0 hcov, hsep0, hsep_p⟩

/-- Every ancestor diagram `familyHPrime m` (`H'_{m+1}`) is pseudo-adequate. -/
theorem isPseudoAdequate_familyHPrime (m : ℕ) : IsPseudoAdequate (familyHPrime m) := by
  let c₀ : Fin (m + 2) := ⟨0, Nat.succ_pos _⟩
  let p : Fin (m + 2) := Fin.last (m + 1)
  have hA := familyHPrime_two_circles_of_endpoints m true (fun _ ↦ true) rfl rfl
  have hB := familyHPrime_two_circles_of_endpoints m false (fun _ ↦ false) rfl rfl
  have hstep (b : Bool)
      (hbase : (familyHPrime m).stateLoopCount (fun _ ↦ b) = 2)
      (hsep0 : (⟦(familyHPrime m).crossing c₀ 0⟧ :
          (familyHPrime m).CrossingCircle (fun _ ↦ b)) ≠
        ⟦(familyHPrime m).crossing c₀ 2⟧)
      (hsep_p : (⟦(familyHPrime m).crossing p 0⟧ :
          (familyHPrime m).CrossingCircle (fun _ ↦ b)) ≠
        ⟦(familyHPrime m).crossing p 2⟧)
      (c : Fin (m + 2)) :
      (familyHPrime m).stateLoopCount (flipCrossingState (fun _ ↦ b) c) ≤
        (familyHPrime m).stateLoopCount (fun _ ↦ b) := by
    by_cases hc0 : c = c₀
    · subst hc0
      have hc2 : #((familyHPrime m).circlesAt (fun _ ↦ b) c₀) = 2 :=
        ((familyHPrime m).card_circlesAt_eq_two_iff (fun _ ↦ b) c₀).mpr hsep0
      have hf1 : #((familyHPrime m).circlesAt (flipCrossingState (fun _ ↦ b) c₀) c₀) = 1 :=
        card_circlesAt_flipCrossingState_eq_one_of_eq_two hc2
      have hbal := stateLoopCount_add_card_circlesAt_flipCrossingState
        (familyHPrime m) (fun _ ↦ b) c₀
      omega
    · by_cases hcp : c = p
      · subst hcp
        have hc2 : #((familyHPrime m).circlesAt (fun _ ↦ b) p) = 2 :=
          ((familyHPrime m).card_circlesAt_eq_two_iff (fun _ ↦ b) p).mpr hsep_p
        have hf1 : #((familyHPrime m).circlesAt (flipCrossingState (fun _ ↦ b) p) p) = 1 :=
          card_circlesAt_flipCrossingState_eq_one_of_eq_two hc2
        have hbal := stateLoopCount_add_card_circlesAt_flipCrossingState
          (familyHPrime m) (fun _ ↦ b) p
        omega
      · have hs0 : flipCrossingState (fun _ ↦ b) c c₀ = b :=
          flipCrossingState_of_ne _ (Ne.symm hc0)
        have hsp : flipCrossingState (fun _ ↦ b) c p = b :=
          flipCrossingState_of_ne _ (Ne.symm hcp)
        have hf2 := (familyHPrime_two_circles_of_endpoints m b _ hs0 hsp).1
        rw [hf2, hbase]
  rw [isPseudoAdequate_iff, PDCode.allALoopCount_def, PDCode.allBLoopCount_def]
  exact ⟨hstep true hA.1 hA.2.1 hA.2.2, hstep false hB.1 hB.2.1 hB.2.2⟩

/-- For `0 < m` (`n ≥ 2`), `familyHPrime m` is pseudo-adequate but not adequate (`circlesAt` has
only `1` circle at crossing `1`). -/
theorem not_isAdequate_familyHPrime {m : ℕ} (hm : 0 < m) : ¬ (familyHPrime m).IsAdequate := by
  let c₁ : Fin (m + 2) := ⟨1, by omega⟩
  have hc0 : c₁ ≠ ⟨0, Nat.succ_pos _⟩ := fun h ↦ by simp [c₁] at h
  have hcp : c₁ ≠ Fin.last (m + 1) := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [c₁] at hv
    omega
  have hbase := (familyHPrime_two_circles_of_endpoints m true (fun _ ↦ true) rfl rfl).1
  have hflip := (familyHPrime_two_circles_of_endpoints m true
    (flipCrossingState (fun _ ↦ true) c₁)
    (flipCrossingState_of_ne _ hc0.symm)
    (flipCrossingState_of_ne _ hcp.symm)).1
  intro hAd
  have hc2 : #((familyHPrime m).circlesAt (fun _ ↦ true) c₁) = 2 :=
    PDCode.isPlusAdequate_iff.mp (PDCode.isAdequate_iff.mp hAd).1 c₁
  have hf1 : #((familyHPrime m).circlesAt (flipCrossingState (fun _ ↦ true) c₁) c₁) = 1 :=
    card_circlesAt_flipCrossingState_eq_one_of_eq_two hc2
  have hbal := stateLoopCount_add_card_circlesAt_flipCrossingState
    (familyHPrime m) (fun _ ↦ true) c₁
  omega

/-- The all-`A` smoothing of `familyHPrime m` (`H'_{m+1}`) has `2` circles (`3_VAdequate.tex`,
Example `\ref{ex:v-pseudo-adequate}`). -/
theorem familyHPrime_allALoopCount (m : ℕ) : (familyHPrime m).allALoopCount = 2 := by
  rw [PDCode.allALoopCount_def]
  exact (familyHPrime_two_circles_of_endpoints m true (fun _ ↦ true) rfl rfl).1

/-- The all-`B` smoothing of `familyHPrime m` (`H'_{m+1}`) has `2` circles (`3_VAdequate.tex`,
Example `\ref{ex:v-pseudo-adequate}`). -/
theorem familyHPrime_allBLoopCount (m : ℕ) : (familyHPrime m).allBLoopCount = 2 := by
  rw [PDCode.allBLoopCount_def]
  exact (familyHPrime_two_circles_of_endpoints m false (fun _ ↦ false) rfl rfl).1

/-- Every member of `familyH` is v-pseudo-adequate (obtained by virtualizing `Fin.last (m + 1)` of
`familyHPrime m`). -/
theorem isVPseudoAdequate_familyH (m : ℕ) : IsVPseudoAdequate (familyH m) := by
  rw [← virtualizeCrossing_familyHPrime m]
  exact isVPseudoAdequate_of_eq_virtualizeCrossing (isPseudoAdequate_familyHPrime m)
    (Fin.last (m + 1))

/-- Exact Kauffman bracket span of `familyH m` via Theorem `\ref{Atom_SpanVadequate}`
(`kauffmanSpread_virtualizeCrossing_eq_turaevBound`) applied to `familyHPrime m`
(`4-1_spanAdequate.tex`, Example `\ref{Example}`). -/
theorem kauffmanSpread_familyH_eq_turaevBound_via_vPseudoAdequate (m : ℕ) :
    ((familyH m).kauffmanSpread : ℤ) =
      4 * ((m + 1 : ℕ) : ℤ) + 2 * (turaevEulerChar (familyH m) - 2) := by
  have hadm := (isPseudoAdequate_iff_forall_isAdmissibleArc (familyH m)).mp
    (isPseudoAdequate_familyH m)
  rw [← virtualizeCrossing_familyHPrime m] at hadm ⊢
  exact kauffmanSpread_virtualizeCrossing_eq_turaevBound
    (isPseudoAdequate_familyHPrime m) (Fin.last (m + 1))
    (fun _ _ c _ ↦ hadm.1 c) (fun _ _ c _ ↦ hadm.2 c)

/-- When `n = m + 1` is odd, `familyH m` cannot represent any classical link
(`4-1_spanAdequate.tex`, Example `\ref{Example}`). -/
theorem not_isClassicalLink_familyH_of_odd {m : ℕ} (hm : Odd (m + 1)) :
    ¬ IsClassicalLink (familyH m) := by
  rcases hm with ⟨k, hk⟩
  exact not_isClassicalLink_familyH ⟨k, by omega⟩

/-- At `m = 0`, `familyHPrime 0` (`H'_1`) coincides on the nose with the planar, reduced,
alternating positive Hopf link diagram `OrientedPDCode.hopfLinkPDCode.toPDCode`. -/
theorem familyHPrime_zero_eq_hopfLinkPDCode :
    familyHPrime 0 = OrientedPDCode.hopfLinkPDCode.toPDCode := by
  apply PDCode.ext
  · rw [familyHPrime_halfEdge, OrientedPDCode.hopfLinkPDCode_def, BraidWord.halfEdge_closure]
  · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv 2).surjective x
    rw [← familyHPrime_crossing 0 i k, familyHPrime_edgePair_crossing, familyHPrime_crossing]
    change crossingSlotEquiv 2 (familyHPrimeEdgeFun 0 (i, k)) =
      OrientedPDCode.hopfLinkPDCode.edgePair.val (crossingSlotEquiv 2 (i, k))
    rw [OrientedPDCode.edgePair_hopfLinkPDCode_apply]
    congr 1
    fin_cases i <;> fin_cases k <;> decide
  · rw [familyHPrime_crossinglessComponentCount,
      OrientedPDCode.crossinglessComponentCount_hopfLinkPDCode]
  · funext i
    rw [familyHPrime_overPair]
    change true = OrientedPDCode.hopfLinkPDCode.overPair i
    rw [OrientedPDCode.hopfLinkPDCode_def, BraidWord.overPair_closure]
    fin_cases i <;> decide

/-- The base diagram `familyHPrime 0` (`H'_1`) is planar. -/
theorem isPlanar_familyHPrime_zero : (familyHPrime 0).IsPlanar := by
  rw [familyHPrime_zero_eq_hopfLinkPDCode]
  exact OrientedPDCode.isPlanar_hopfLinkPDCode

/-- The base diagram `familyHPrime 0` (`H'_1`) is alternating. -/
theorem isAlternating_familyHPrime_zero : (familyHPrime 0).IsAlternating := by
  rw [familyHPrime_zero_eq_hopfLinkPDCode]
  exact OrientedPDCode.isAlternating_hopfLinkPDCode

/-- The base diagram `familyHPrime 0` (`H'_1`) is reduced. -/
theorem isReduced_familyHPrime_zero : (familyHPrime 0).IsReduced := by
  rw [familyHPrime_zero_eq_hopfLinkPDCode]
  exact OrientedPDCode.isReduced_hopfLinkPDCode

/-- The base diagram `familyHPrime 0` (`H'_1`) is adequate. -/
theorem isAdequate_familyHPrime_zero : (familyHPrime 0).IsAdequate := by
  rw [familyHPrime_zero_eq_hopfLinkPDCode]
  exact OrientedPDCode.isAdequate_hopfLinkPDCode

/-- The base diagram `familyHPrime 0` (`H'_1`) has `4` planar faces. -/
theorem faceCount_familyHPrime_zero : (familyHPrime 0).faceCount = 4 := by
  rw [familyHPrime_zero_eq_hopfLinkPDCode]
  exact OrientedPDCode.faceCount_hopfLinkPDCode

end FamilyHPrimeProps

end Papers.arxiv_2101_05999
