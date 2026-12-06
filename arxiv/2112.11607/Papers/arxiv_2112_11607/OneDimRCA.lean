module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import Papers.arxiv_2112_11607.OneDimRCAWave

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Section 5.3: Firing Squad Synchronization (Lemma 15 & Observation 16)

This module proves **Lemma 15 (`lem:firing-squad`)** and **Observation 16 (`obs:noq`)**
of David Eppstein, *The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`),
plus clean periodic firing and computable periodic stepping for Lemma 17 and Theorem 20.
-/

public section

namespace Papers.arxiv_2112_11607

open Turing.MultiTapeTM

/-! ### Part 4: Firing Squad Patterns, Lemma 15, Observation 16, and Periodic Firing -/

/-- Length-`k` non-quiescent firing-squad initial pattern (`k ≥ 1`). -/
@[expose] def fsPatternNQ (k : ℕ) : List (Sig5 × CellNQ × Sig5) :=
  if k ≤ 1 then
    List.replicate k (.dot, .Solo0, .dot)
  else
    (.dot, .Pre0, .dot) ::
      List.replicate (k - 2) (.dot, .S, .dot) ++ [(.dot, .WL .init, .dot)]

/-- Length-`k` quiescent-compatible firing-squad initial pattern (`k ≥ 1`). -/
@[expose] def fsPattern (k : ℕ) : List (Sig5 × Option CellNQ × Sig5) :=
  (fsPatternNQ k).map fun s => (s.1, some s.2.1, s.2.2)

theorem length_fsPatternNQ (k : ℕ) : (fsPatternNQ k).length = k := by
  unfold fsPatternNQ
  split_ifs with h
  · simp
  · simp; omega

theorem length_fsPattern (k : ℕ) : (fsPattern k).length = k := by
  simp [fsPattern, length_fsPatternNQ]

theorem fsPatternNQ_getElem_one {k : ℕ} (hk : k = 1) :
    (fsPatternNQ k)[0]'(by rw [length_fsPatternNQ]; omega) = (.dot, .Solo0, .dot) := by
  subst hk; rfl

theorem fsPatternNQ_getElem_zero {k : ℕ} (hk : 2 ≤ k) :
    (fsPatternNQ k)[0]'(by rw [length_fsPatternNQ]; omega) = (.dot, .Pre0, .dot) := by
  unfold fsPatternNQ
  simp only [show ¬(k ≤ 1) by omega, ↓reduceIte, List.cons_append, List.getElem_cons_zero]

theorem fsPatternNQ_getElem_mid {k j : ℕ} (hk : 2 ≤ k) (hj1 : 0 < j) (hj2 : j < k - 1) :
    (fsPatternNQ k)[j]'(by rw [length_fsPatternNQ]; omega) = (.dot, .S, .dot) := by
  unfold fsPatternNQ
  simp only [show ¬(k ≤ 1) by omega, ↓reduceIte, List.cons_append]
  cases j with
  | zero => omega
  | succ m =>
    simp only [List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp; omega)]
    simp

theorem fsPatternNQ_getElem_last {k : ℕ} (hk : 2 ≤ k) :
    (fsPatternNQ k)[k - 1]'(by rw [length_fsPatternNQ]; omega) = (.dot, .WL .init, .dot) := by
  unfold fsPatternNQ
  simp only [show ¬(k ≤ 1) by omega, ↓reduceIte, List.cons_append]
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ r =>
      simp only [Nat.add_sub_cancel, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp)]
      simp

/-- Unified isolated-segment firing specification for `fsPatternNQ k` (`k ≥ 1`) under arbitrary
external boundary signals `extL, extR`. -/
theorem fsSegment_spec {k : ℕ} (hk : 1 ≤ k) (a : ℤ) (extL extR : ℕ → Sig5)
    (c : ℤ → Sig5 × CellNQ × Sig5)
    (hmatch : ∀ j : ℕ, (hj : j < k) →
      c (a + j) = (fsPatternNQ k)[j]'(by rw [length_fsPatternNQ]; exact hj)) :
    let b : ℤ := a + k - 1
    let S := segRun a b extL extR
    (∀ t < 3 * k, ∀ i : ℤ, a ≤ i → i ≤ b →
      (S t c i).2.1.isFiring = false ∧
      (fsPartialNQ (if i = a then extL t else (S t c (i - 1)).2.2,
                    (S t c i).2.1,
                    if i = b then extR t else (S t c (i + 1)).1)).isSome) ∧
    (∀ t ≤ 3 * k,
      (S t c a).1 = (if t = 0 then .dot else extL (t - 1)) ∧
      (S t c b).2.2 = (if t = 0 then .dot else extR (t - 1))) ∧
    (∀ i : ℤ, a ≤ i → i ≤ b →
      (S (3 * k) c i).2.1.isFiring = true ∧
      (a < i → (S (3 * k) c i).1 = .dot) ∧
      (i < b → (S (3 * k) c i).2.2 = .dot)) := by
  intro b S
  by_cases hk1 : k = 1
  · subst hk1
    have hb : b = a := by dsimp only [b]; omega
    have h0 : c a = (.dot, .Solo0, .dot) := by
      have hm := hmatch 0 (by omega)
      rw [fsPatternNQ_getElem_one rfl] at hm
      simpa using hm
    have h1 : S 1 c a = (extL 0, .Solo1, extR 0) := by
      simp only [S, segRun_zero, segRun_succ, segStep_def, hb, le_refl, and_self, ↓reduceIte, h0]
      exact fsPermNQ_of_some (by rfl)
    have h2 : S 2 c a = (extL 1, .Solo2, extR 1) := by
      change segStep a b (extL 1) (extR 1) (S 1 c) a = _
      simp only [segStep_def, hb, le_refl, and_self, ↓reduceIte, h1]
      exact fsPermNQ_of_some (by rfl)
    have h3 : S 3 c a = (extL 2, .FSolo, extR 2) := by
      change segStep a b (extL 2) (extR 2) (S 2 c) a = _
      simp only [segStep_def, hb, le_refl, and_self, ↓reduceIte, h2]
      exact fsPermNQ_of_some (by rfl)
    refine ⟨fun t ht i hi1 hi2 => ?_, fun t ht => ?_, fun i hi1 hi2 => ?_⟩
    · have hia : i = a := by omega
      subst i
      rcases t with _ | _ | _ | t
      · simp only [S, segRun_zero, h0, hb, ↓reduceIte]; exact ⟨rfl, rfl⟩
      · simp only [h1, hb, ↓reduceIte]; exact ⟨rfl, rfl⟩
      · simp only [h2, hb, ↓reduceIte]; exact ⟨rfl, rfl⟩
      · omega
    · rw [hb]
      rcases t with _ | _ | _ | _ | t
      · simp only [S, segRun_zero, h0, ↓reduceIte, and_self]
      · simp only [h1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, and_self]
      · simp only [h2, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, and_self]
      · simp only [h3, show (3 : ℕ) ≠ 0 by omega, ↓reduceIte, and_self]
      · omega
    · have hia : i = a := by omega
      subst i
      refine ⟨by rw [h3]; rfl, fun h => by omega, fun h => by omega⟩
  · have hk2 : 2 ≤ k := by omega
    set d := k - 1
    have hd1 : 1 ≤ d := by omega
    have hb : b = a + d := by dsimp only [b, d]; omega
    have hc0 : c a = (.dot, .Pre0, .dot) := by
      have hm := hmatch 0 (by omega)
      rw [fsPatternNQ_getElem_zero hk2] at hm
      simpa using hm
    have hcmid : ∀ i : ℤ, a < i → i < b → c i = (.dot, .S, .dot) := by
      intro i hi1 hi2
      have hm := hmatch (i - a).toNat (by omega)
      rw [fsPatternNQ_getElem_mid hk2 (by omega) (by omega)] at hm
      rwa [show a + ((i - a).toNat : ℤ) = i by omega] at hm
    have hcb : c b = (.dot, .WL .init, .dot) := by
      have hm := hmatch (k - 1) (by omega)
      rw [fsPatternNQ_getElem_last hk2] at hm
      rwa [show a + ((k - 1 : ℕ) : ℤ) = b by dsimp only [b]; omega] at hm
    -- Trace steps `t = 0, 1, 2, 3` explicitly!
    have hpre : ∀ t ≤ 3, ∀ i : ℤ, a ≤ i → i ≤ b →
        S t c i =
          if i = a then
            if t = 0 then (.dot, .Pre0, .dot)
            else if t = 1 then (extL 0, .Pre1, .dot)
            else if t = 2 then (extL 1, .Pre2, .dot)
            else (extL 2, .GR1 .init, .fast)
          else if i = b then
            (.dot, .WL .init, if t = 0 then .dot else extR (t - 1))
          else (.dot, .S, .dot) := by
      intro t ht
      induction t with
      | zero =>
        intro i hi1 hi2
        by_cases hia : i = a
        · subst i; simp [S, segRun_zero, hc0]
        · by_cases hib : i = b
          · subst i; simp [S, segRun_zero, hia, hcb]
          · simp [S, segRun_zero, hia, hib, hcmid i (by omega) (by omega)]
      | succ t ih =>
        intro i hi1 hi2
        have hprev := ih (by omega)
        change segStep a b (extL t) (extR t) (S t c) i = _
        simp only [segStep_def, hi1, hi2, and_self, ↓reduceIte]
        by_cases hia : i = a
        · subst i
          have hab : a ≠ b := by omega
          have hr1 : (S t c (a + 1)).1 = .dot := by
            rw [hprev (a + 1) (by omega) (by omega)]
            by_cases h1b : a + 1 = b <;> simp [show a + 1 ≠ a by omega, show b ≠ a by omega, h1b]
          have hca := hprev a (le_refl _) (by omega)
          simp only [↓reduceIte] at hca ⊢
          rcases t with _ | _ | _ | t
          · rw [hca, hr1]; simp only [↓reduceIte, hab]
            exact fsPermNQ_of_some (by rfl)
          · rw [hca, hr1]; simp only [hab, ↓reduceIte]
            exact fsPermNQ_of_some (by rfl)
          · rw [hca, hr1]; simp only [hab, ↓reduceIte]
            exact fsPermNQ_of_some (by rfl)
          · omega
        · by_cases hib : i = b
          · subst i
            have hl1 : (S t c (b - 1)).2.2 = .dot := by
              rw [hprev (b - 1) (by omega) (by omega)]
              by_cases h1a : b - 1 = a
              · simp only [h1a, ↓reduceIte]
                rcases t with _ | _ | _ | t <;> first | rfl | omega
              · simp only [h1a, show b - 1 ≠ b by omega, ↓reduceIte]
            have hcb' := hprev b (by omega) (le_refl _)
            simp only [hia, ↓reduceIte] at hcb' ⊢
            rw [hcb', hl1]
            exact fsPermNQ_of_some (by rfl)
          · have hl1 : (S t c (i - 1)).2.2 = .dot := by
              rw [hprev (i - 1) (by omega) (by omega)]
              by_cases h1a : i - 1 = a
              · simp only [h1a, ↓reduceIte]
                rcases t with _ | _ | _ | t <;> first | rfl | omega
              · simp only [h1a, show i - 1 ≠ b by omega, ↓reduceIte]
            have hr1 : (S t c (i + 1)).1 = .dot := by
              rw [hprev (i + 1) (by omega) (by omega)]
              by_cases h1b : i + 1 = b <;>
                simp [show i + 1 ≠ a by omega, show b ≠ a by omega, h1b]
            have hci := hprev i hi1 hi2
            simp only [hia, hib, ↓reduceIte] at hci ⊢
            rw [hci, hl1, hr1]
            exact fsPermNQ_of_some (by rfl)
    -- At `t = 3`, we have `WaveRInit a d (.singleL .init) (.singleL .init) (S 3 c)`!
    have hwave : WaveRInit a d (.singleL .init) (.singleL .init) (S 3 c) := by
      refine ⟨?_, fun i hi1 hi2 => ?_, ?_⟩
      · have h0 := hpre 3 (le_refl _) a (le_refl _) (by omega)
        simp only [↓reduceIte, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
          show (3 : ℕ) ≠ 2 by omega] at h0
        simp [h0]
      · have h0 := hpre 3 (le_refl _) i (by omega) (by omega)
        simp only [show i ≠ a by omega, show i ≠ b by omega, ↓reduceIte] at h0
        exact h0
      · have h0 := hpre 3 (le_refl _) b (by omega) (le_refl _)
        simp only [show b ≠ a by omega, ↓reduceIte] at h0
        rw [← hb]; simp [h0]
    have hspec := segWaveR_spec d hd1 a (.singleL .init) (.singleL .init)
      (fun r => extL (3 + r)) (fun r => extR (3 + r)) (S 3 c) (3 * d) (le_refl _) hwave
      (fun _ _ => ⟨fun h => False.elim (Bool.false_ne_true h),
                   fun h => False.elim (Bool.false_ne_true h)⟩)
    rw [← hb] at hspec
    refine ⟨fun t ht i hi1 hi2 => ?_, fun t ht => ?_, fun i hi1 hi2 => ?_⟩
    · by_cases ht3 : t < 3
      · have hci := hpre t (le_of_lt ht3) i hi1 hi2
        by_cases hia : i = a
        · subst i
          have hr1 : (S t c (a + 1)).1 = .dot := by
            rw [hpre t (le_of_lt ht3) (a + 1) (by omega) (by omega)]
            by_cases h1b : a + 1 = b <;>
              simp [show a + 1 ≠ a by omega, show b ≠ a by omega, h1b]
          simp only [↓reduceIte, show a ≠ b by omega] at hci ⊢
          rw [hci, hr1]
          rcases t with _ | _ | _ | t <;> exact ⟨rfl, rfl⟩
        · by_cases hib : i = b
          · subst i
            have hl1 : (S t c (b - 1)).2.2 = .dot := by
              rw [hpre t (le_of_lt ht3) (b - 1) (by omega) (by omega)]
              by_cases h1a : b - 1 = a
              · simp only [h1a, ↓reduceIte]
                rcases t with _ | _ | _ | t <;> first | rfl | omega
              · simp only [h1a, show b - 1 ≠ b by omega, ↓reduceIte]
            simp only [hia, ↓reduceIte] at hci ⊢
            rw [hci, hl1]; exact ⟨rfl, rfl⟩
          · have hl1 : (S t c (i - 1)).2.2 = .dot := by
              rw [hpre t (le_of_lt ht3) (i - 1) (by omega) (by omega)]
              by_cases h1a : i - 1 = a
              · simp only [h1a, ↓reduceIte]
                rcases t with _ | _ | _ | t <;> first | rfl | omega
              · simp only [h1a, show i - 1 ≠ b by omega, ↓reduceIte]
            have hr1 : (S t c (i + 1)).1 = .dot := by
              rw [hpre t (le_of_lt ht3) (i + 1) (by omega) (by omega)]
              by_cases h1b : i + 1 = b <;>
                simp [show i + 1 ≠ a by omega, show b ≠ a by omega, h1b]
            simp only [hia, hib, ↓reduceIte] at hci ⊢
            rw [hci, hl1, hr1]; exact ⟨rfl, rfl⟩
      · have hrew : t = 3 + (t - 3) := by omega
        rw [hrew]
        simp only [S, segRun_add]
        have hh := hspec.2.1 (t - 3) (by omega) i hi1 hi2
        exact ⟨hh.1, hh.2.1⟩
    · by_cases ht3 : t ≤ 3
      · constructor
        · rw [hpre t ht3 a (le_refl _) (by omega)]
          simp only [↓reduceIte]
          rcases t with _ | _ | _ | _ | t <;> first | rfl | omega
        · rw [hpre t ht3 b (by omega) (le_refl _)]
          simp only [show b ≠ a by omega, ↓reduceIte]
      · have hrew : t = 3 + (t - 3) := by omega
        rw [hrew]
        simp only [S, segRun_add]
        have hh := hspec.2.2.1 (t - 3) (by omega)
        have h1 := hh.1 (by decide)
        have h2 := hh.2 (by decide)
        simp only [show t - 3 ≠ 0 by omega, show 3 + (t - 3) ≠ 0 by omega, ↓reduceIte] at h1 h2 ⊢
        rw [h1, h2]
        exact ⟨by congr 1; omega, by congr 1; omega⟩
    · have h3k : 3 * k = 3 + 3 * d := by omega
      rw [h3k]
      simp only [S, segRun_add]
      exact hspec.2.2.2 rfl i hi1 hi2

/-- **Lemma 15 (`lem:firing-squad`)**: There exists a 1D reversible cellular automaton (`fsRCA`)
with quiescent states and firing states such that for every `k ≥ 1`, placing the length-`k`
pattern `fsPattern k` surrounded by quiescent cells leaves every exterior cell quiescent forever,
produces no firing cell for `t < 3 * k`, and fires every cell in `[0, k)` simultaneously at
`t = 3 * k`. -/
theorem lem_firing_squad (k : ℕ) (hk : 1 ≤ k) :
    let c₀ : ℤ → Sig5 × Option CellNQ × Sig5 := fun i =>
      if 0 ≤ i ∧ i < k then (fsPattern k).getD i.toNat (.dot, none, .dot)
      else (.dot, none, .dot)
    (∀ t : ℕ, ∀ i : ℤ, i < 0 ∨ k ≤ i → fsClassify (fsRCA.step^[t] c₀ i) = .quiescent) ∧
    (∀ t < 3 * k, ∀ i : ℤ, 0 ≤ i → i < k → fsClassify (fsRCA.step^[t] c₀ i) = .active) ∧
    (∀ i : ℤ, 0 ≤ i → i < k → fsClassify (fsRCA.step^[3 * k] c₀ i) = .firing) := by
  intro c₀
  let c' : ℤ → Sig5 × CellNQ × Sig5 := fun i =>
    if 0 ≤ i ∧ i < k then (fsPatternNQ k).getD i.toNat (.dot, .S, .dot)
    else (.dot, .S, .dot)
  have hinit : ∀ i : ℤ, 0 ≤ i → i ≤ (k : ℤ) - 1 →
      c₀ i = ((c' i).1, some (c' i).2.1, (c' i).2.2) := by
    intro i hi1 hi2
    have hlt : i.toNat < (fsPatternNQ k).length := by rw [length_fsPatternNQ]; omega
    simp only [c₀, c', show 0 ≤ i ∧ i < k by omega, and_self, ↓reduceIte, List.getD,
      fsPattern, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.getD_some]
  have hmatch : ∀ j : ℕ, (hj : j < k) →
      c' (0 + j) = (fsPatternNQ k)[j]'(by rw [length_fsPatternNQ]; exact hj) := by
    intro j hj
    have hlt : j < (fsPatternNQ k).length := by rw [length_fsPatternNQ]; exact hj
    simp only [c', zero_add, show 0 ≤ (j : ℤ) ∧ (j : ℤ) < k by omega, and_self, ↓reduceIte,
      Int.toNat_natCast, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hseg := fsSegment_spec hk 0
    (fun r => (fsRCA.step^[r] c₀ (0 - 1)).2.2)
    (fun r => (fsRCA.step^[r] c₀ ((k : ℤ) - 1 + 1)).1) c' hmatch
  simp only [zero_add] at hseg
  refine ⟨fun t i hi => ?_, fun t ht i hi1 hi2 => ?_, fun i hi1 hi2 => ?_⟩
  · apply fsRCA_quiescent_iter
    simp only [c₀, show ¬(0 ≤ i ∧ i < k) by omega, ↓reduceIte, fsClassify_def]
  · have hrun := segRun_eq_fsRCA 0 ((k : ℤ) - 1) c₀ c' hinit t i hi1 (by omega)
    dsimp only at hrun
    rw [hrun, fsClassify_def]; dsimp only; rw [(hseg.1 t ht i hi1 (by omega)).1]; rfl
  · have hrun := segRun_eq_fsRCA 0 ((k : ℤ) - 1) c₀ c' hinit (3 * k) i hi1 (by omega)
    dsimp only at hrun
    rw [hrun, fsClassify_def]; dsimp only; rw [(hseg.2.2 i hi1 (by omega)).1]; rfl

/-- **Observation 16 (`obs:noq`)**: For the non-quiescent firing-squad automaton `fsRCANQ`, any
configuration `c` agreeing with `fsPatternNQ k` (`k ≥ 1`) on `[a, a + k)` fires every cell in
`[a, a + k)` simultaneously at `t = 3 * k` (and none earlier), independently of all cells outside
`[a, a + k)`. -/
theorem obs_noq {k : ℕ} (hk : 1 ≤ k) (a : ℤ) (c : ℤ → Sig5 × CellNQ × Sig5)
    (hmatch : ∀ j : ℕ, (hj : j < k) →
      c (a + j) = (fsPatternNQ k)[j]'(by rw [length_fsPatternNQ]; exact hj)) :
    (∀ t < 3 * k, ∀ i : ℤ, a ≤ i → i < a + k →
      (fsRCANQ.step^[t] c i).2.1.isFiring = false) ∧
    (∀ i : ℤ, a ≤ i → i < a + k →
      (fsRCANQ.step^[3 * k] c i).2.1.isFiring = true) := by
  have hseg := fsSegment_spec hk a
    (fun r => (fsRCANQ.step^[r] c (a - 1)).2.2)
    (fun r => (fsRCANQ.step^[r] c (a + k - 1 + 1)).1) c hmatch
  refine ⟨fun t ht i hi1 hi2 => ?_, fun i hi1 hi2 => ?_⟩
  · rw [segRun_eq_fsRCANQ a (a + k - 1) c t i hi1 (by omega)]
    exact (hseg.1 t ht i hi1 (by omega)).1
  · rw [segRun_eq_fsRCANQ a (a + k - 1) c (3 * k) i hi1 (by omega)]
    exact (hseg.2.2 i hi1 (by omega)).1

/-- On the spatially repeating period-`k` tape `repeatPat (fsPatternNQ k) (.dot, .S, .dot)`,
every cell `i : ℤ` stays in the computable partial-table domain `fsPartialNQ` and non-firing for
all `t < 3 * k`, and at `t = 3 * k` every cell `i : ℤ` fires with clean signal tracks
`(.dot, firing, .dot)`. -/
theorem fsPeriodic_spec {k : ℕ} (hk : 1 ≤ k) :
    let c₀ := repeatPat (fsPatternNQ k) (.dot, .S, .dot)
    (∀ t < 3 * k, ∀ i : ℤ,
      (fsRCANQ.step^[t] c₀ i).2.1.isFiring = false ∧
      (fsPartialNQ ((fsRCANQ.step^[t] c₀ (i - 1)).2.2,
                    (fsRCANQ.step^[t] c₀ i).2.1,
                    (fsRCANQ.step^[t] c₀ (i + 1)).1)).isSome) ∧
    (∀ i : ℤ,
      (fsRCANQ.step^[3 * k] c₀ i).1 = .dot ∧
      (fsRCANQ.step^[3 * k] c₀ i).2.1.isFiring = true ∧
      (fsRCANQ.step^[3 * k] c₀ i).2.2 = .dot) := by
  intro c₀
  have hper : ∀ t : ℕ, SpatiallyRepeating k (fsRCANQ.step^[t] c₀) := fun t => by
    have h0 : SpatiallyRepeating k c₀ := by
      simpa [length_fsPatternNQ] using repeatPat_spatiallyRepeating (fsPatternNQ k) (.dot, .S, .dot)
    exact fsRCANQ.iterate_spatiallyRepeating h0 t
  have hper_mod : ∀ t : ℕ, ∀ i : ℤ,
      fsRCANQ.step^[t] c₀ i = fsRCANQ.step^[t] c₀ (i % k) := by
    intro t i
    have hdiv : i = i % (k : ℤ) + (i / (k : ℤ)) * (k : ℤ) := by
      linarith [Int.emod_add_mul_ediv i k]
    conv_lhs => rw [hdiv]
    generalize i / (k : ℤ) = m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show i % (k : ℤ) + ((n : ℤ) + 1) * (k : ℤ) =
          (i % (k : ℤ) + (n : ℤ) * (k : ℤ)) + k by ring, hper t, ih]
    | pred n ih =>
      have h1 := hper t (i % (k : ℤ) + (-(n : ℤ) - 1) * (k : ℤ))
      rw [show i % (k : ℤ) + (-(n : ℤ) - 1) * (k : ℤ) + (k : ℤ) =
          i % (k : ℤ) + (-(n : ℤ)) * (k : ℤ) by ring] at h1
      rw [← h1, ih]
  have hmatch : ∀ j : ℕ, (hj : j < k) →
      c₀ (0 + j) = (fsPatternNQ k)[j]'(by rw [length_fsPatternNQ]; exact hj) := by
    intro j hj
    have hlen : (fsPatternNQ k).length = k := length_fsPatternNQ k
    have hlt : j < (fsPatternNQ k).length := by rw [hlen]; exact hj
    simp only [c₀, repeatPat_def, hlen, show k ≠ 0 by omega, ↓reduceIte, zero_add,
      Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ j) (by omega : (j : ℤ) < k), Int.toNat_natCast,
      List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hseg := fsSegment_spec hk 0
    (fun r => (fsRCANQ.step^[r] c₀ (0 - 1)).2.2)
    (fun r => (fsRCANQ.step^[r] c₀ ((k : ℤ) - 1 + 1)).1) c₀ hmatch
  simp only [zero_add] at hseg
  -- Prove boundary signals at `0` and `k - 1` stay `.dot` for all `t ≤ 3 * k` by periodicity!
  have hbnd : ∀ t ≤ 3 * k,
      (fsRCANQ.step^[t] c₀ 0).1 = .dot ∧
      (fsRCANQ.step^[t] c₀ ((k : ℤ) - 1)).2.2 = .dot := by
    intro t ht
    induction t with
    | zero =>
      rw [segRun_eq_fsRCANQ 0 ((k : ℤ) - 1) c₀ 0 0 (le_refl _) (by omega),
          segRun_eq_fsRCANQ 0 ((k : ℤ) - 1) c₀ 0 ((k : ℤ) - 1) (by omega) (le_refl _)]
      exact hseg.2.1 0 (Nat.zero_le _)
    | succ t ih =>
      have hprev := ih (by omega)
      have h0 := (hseg.2.1 (t + 1) ht).1
      have h1 := (hseg.2.1 (t + 1) ht).2
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at h0 h1
      rw [segRun_eq_fsRCANQ 0 ((k : ℤ) - 1) c₀ (t + 1) 0 (le_refl _) (by omega),
          segRun_eq_fsRCANQ 0 ((k : ℤ) - 1) c₀ (t + 1) ((k : ℤ) - 1) (by omega) (le_refl _),
          h0, h1]
      have hm1 : fsRCANQ.step^[t] c₀ (0 - 1) = fsRCANQ.step^[t] c₀ ((k : ℤ) - 1) := by
        have := hper t (0 - 1)
        simpa [show (-1 : ℤ) + k = k - 1 by omega] using this.symm
      have hmk : fsRCANQ.step^[t] c₀ ((k : ℤ) - 1 + 1) = fsRCANQ.step^[t] c₀ 0 := by
        have := hper t 0
        simpa [show (0 : ℤ) + k = (k : ℤ) - 1 + 1 by omega] using this
      rw [hm1, hmk]
      exact ⟨hprev.2, hprev.1⟩
  refine ⟨fun t ht i => ?_, fun i => ?_⟩
  · set r : ℤ := i % k
    have hr1 : 0 ≤ r := Int.emod_nonneg i (by omega)
    have hr2 : r ≤ (k : ℤ) - 1 := by
      have := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < k); omega
    have hdom := hseg.1 t ht r hr1 hr2
    have hre : fsRCANQ.step^[t] c₀ i = fsRCANQ.step^[t] c₀ r := hper_mod t i
    have hlm : fsRCANQ.step^[t] c₀ (i - 1) = fsRCANQ.step^[t] c₀ (r - 1) := by
      rw [hper_mod t (i - 1), hper_mod t (r - 1)]
      have h1 : (i - 1) % (k : ℤ) = (i % (k : ℤ) - 1 % (k : ℤ)) % (k : ℤ) := Int.sub_emod i 1 k
      have h2 : (r - 1) % (k : ℤ) = (r % (k : ℤ) - 1 % (k : ℤ)) % (k : ℤ) := Int.sub_emod r 1 k
      rw [h1, h2, Int.emod_emod]
    have hrm : fsRCANQ.step^[t] c₀ (i + 1) = fsRCANQ.step^[t] c₀ (r + 1) := by
      rw [hper_mod t (i + 1), hper_mod t (r + 1)]
      have h1 : (i + 1) % (k : ℤ) = (i % (k : ℤ) + 1 % (k : ℤ)) % (k : ℤ) := Int.add_emod i 1 k
      have h2 : (r + 1) % (k : ℤ) = (r % (k : ℤ) + 1 % (k : ℤ)) % (k : ℤ) := Int.add_emod r 1 k
      rw [h1, h2, Int.emod_emod]
    rw [hre, hlm, hrm]
    have hinp : ((fsRCANQ.step^[t] c₀ (r - 1)).2.2,
                 (fsRCANQ.step^[t] c₀ r).2.1,
                 (fsRCANQ.step^[t] c₀ (r + 1)).1) =
                (if r = 0 then (fsRCANQ.step^[t] c₀ (0 - 1)).2.2
                  else (segRun 0 ((k : ℤ) - 1)
                    (fun s => (fsRCANQ.step^[s] c₀ (0 - 1)).2.2)
                    (fun s => (fsRCANQ.step^[s] c₀ ((k : ℤ) - 1 + 1)).1) t c₀ (r - 1)).2.2,
                 (segRun 0 ((k : ℤ) - 1)
                    (fun s => (fsRCANQ.step^[s] c₀ (0 - 1)).2.2)
                    (fun s => (fsRCANQ.step^[s] c₀ ((k : ℤ) - 1 + 1)).1) t c₀ r).2.1,
                 if r = (k : ℤ) - 1 then (fsRCANQ.step^[t] c₀ ((k : ℤ) - 1 + 1)).1
                  else (segRun 0 ((k : ℤ) - 1)
                    (fun s => (fsRCANQ.step^[s] c₀ (0 - 1)).2.2)
                    (fun s => (fsRCANQ.step^[s] c₀ ((k : ℤ) - 1 + 1)).1) t c₀ (r + 1)).1) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
      · split_ifs with h
        · rw [h]
        · rw [segRun_eq_fsRCANQ 0 ((k : ℤ) - 1) c₀ t (r - 1) (by omega) (by omega)]
      · rw [segRun_eq_fsRCANQ 0 ((k : ℤ) - 1) c₀ t r hr1 hr2]
      · split_ifs with h
        · rw [h]
        · rw [segRun_eq_fsRCANQ 0 ((k : ℤ) - 1) c₀ t (r + 1) (by omega) (by omega)]
    rw [hinp, segRun_eq_fsRCANQ 0 ((k : ℤ) - 1) c₀ t r hr1 hr2]
    exact hdom
  · set r : ℤ := i % k
    have hr1 : 0 ≤ r := Int.emod_nonneg i (by omega)
    have hr2 : r ≤ (k : ℤ) - 1 := by
      have := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < k); omega
    rw [hper_mod (3 * k) i]
    have hf := hseg.2.2 r hr1 hr2
    rw [← segRun_eq_fsRCANQ 0 ((k : ℤ) - 1) c₀ (3 * k) r hr1 hr2] at hf
    have hb3 := hbnd (3 * k) (le_refl _)
    refine ⟨?_, hf.1, ?_⟩
    · by_cases hr0 : r = 0
      · change (fsRCANQ.step^[3 * k] c₀ r).1 = .dot; rw [hr0]; exact hb3.1
      · exact hf.2.1 (by omega)
    · by_cases hrk : r = (k : ℤ) - 1
      · change (fsRCANQ.step^[3 * k] c₀ r).2.2 = .dot; rw [hrk]; exact hb3.2
      · exact hf.2.2 (by omega)

/-- Computable periodic step on a length-`k` non-quiescent firing-squad tape, using only the
computable partial transition table `fsPartialNQ`. -/
@[expose] def fsStepList (L : List (Sig5 × CellNQ × Sig5)) : List (Sig5 × CellNQ × Sig5) :=
  let k := L.length
  if k = 0 then []
  else (List.range k).map fun j =>
    let l := (L.getD ((j + k - 1) % k) (.dot, .S, .dot)).2.2
    let c := (L.getD j (.dot, .S, .dot)).2.1
    let r := (L.getD ((j + 1) % k) (.dot, .S, .dot)).1
    (fsPartialNQ (l, c, r)).getD (l, c, r)

theorem fsStepList_def (L : List (Sig5 × CellNQ × Sig5)) :
    fsStepList L =
      let k := L.length
      if k = 0 then []
      else (List.range k).map fun j =>
        let l := (L.getD ((j + k - 1) % k) (.dot, .S, .dot)).2.2
        let c := (L.getD j (.dot, .S, .dot)).2.1
        let r := (L.getD ((j + 1) % k) (.dot, .S, .dot)).1
        (fsPartialNQ (l, c, r)).getD (l, c, r) := rfl

theorem length_fsStepList (L : List (Sig5 × CellNQ × Sig5)) :
    (fsStepList L).length = L.length := by
  unfold fsStepList; dsimp only
  split_ifs with h
  · simp [h]
  · simp

/-- For `t ≤ 3 * k`, iterating the computable `fsStepList` on `fsPatternNQ k` matches the
noncomputable `fsRCANQ.step` cell-for-cell on the periodic tape. -/
theorem fsStepList_eq_fsRCANQ {k : ℕ} (hk : 1 ≤ k) :
    ∀ t ≤ 3 * k,
      (fsStepList^[t] (fsPatternNQ k)).length = k ∧
      ∀ j : ℕ, (hj : j < k) →
        (fsStepList^[t] (fsPatternNQ k)).getD j (.dot, .S, .dot) =
          fsRCANQ.step^[t] (repeatPat (fsPatternNQ k) (.dot, .S, .dot)) j := by
  have hper := fsPeriodic_spec hk
  have hper_len : (fsPatternNQ k).length = k := length_fsPatternNQ k
  have hrep : ∀ t : ℕ, SpatiallyRepeating k
      (fsRCANQ.step^[t] (repeatPat (fsPatternNQ k) (.dot, .S, .dot))) := fun t => by
    have h0 : SpatiallyRepeating k (repeatPat (fsPatternNQ k) (.dot, .S, .dot)) := by
      simpa [hper_len] using repeatPat_spatiallyRepeating (fsPatternNQ k) (.dot, .S, .dot)
    exact fsRCANQ.iterate_spatiallyRepeating h0 t
  intro t ht
  induction t with
  | zero =>
    refine ⟨hper_len, fun j hj => ?_⟩
    simp only [Function.iterate_zero_apply, repeatPat_def, hper_len, show k ≠
      0 by omega, ↓reduceIte,
      Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ j) (by omega : (j : ℤ) < k), Int.toNat_natCast]
  | succ t ih =>
    have hprev := ih (by omega)
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [length_fsStepList, hprev.1], fun j hj => ?_⟩
    rw [Function.iterate_succ_apply']
    have hstep1 :
        fsRCANQ.step (fsRCANQ.step^[t] (repeatPat (fsPatternNQ k) (.dot, .S, .dot))) j =
        fsPermNQ
          ((fsRCANQ.step^[t] (repeatPat (fsPatternNQ k) (.dot, .S, .dot)) ((j : ℤ) - 1)).2.2,
           (fsRCANQ.step^[t] (repeatPat (fsPatternNQ k) (.dot, .S, .dot)) j).2.1,
           (fsRCANQ.step^[t] (repeatPat (fsPatternNQ k) (.dot, .S, .dot)) ((j : ℤ) + 1)).1) := by
      have h := segRun_eq_fsRCANQ j j
        (fsRCANQ.step^[t] (repeatPat (fsPatternNQ k) (.dot, .S, .dot))) 1 j (le_refl _) (le_refl _)
      simpa only [Function.iterate_one, Function.iterate_zero_apply, segRun_zero, segRun_succ,
        segStep_def, le_refl,
        and_self, ↓reduceIte] using h
    rw [hstep1]
    set L := fsStepList^[t] (fsPatternNQ k)
    unfold fsStepList; dsimp only
    rw [hprev.1]
    simp only [show k ≠ 0 by omega, ↓reduceIte]
    have hlt_map : j < ((List.range k).map fun j =>
        let l := (L.getD ((j + k - 1) % k) (.dot, .S, .dot)).2.2
        let c := (L.getD j (.dot, .S, .dot)).2.1
        let r := (L.getD ((j + 1) % k) (.dot, .S, .dot)).1
        (fsPartialNQ (l, c, r)).getD (l, c, r)).length := by simp [hj]
    rw [List.getD, List.getElem?_eq_getElem hlt_map, Option.getD_some,
      List.getElem_map, List.getElem_range]
    have hlt1 : (j + k - 1) % k < k := Nat.mod_lt _ (by omega)
    have hlt2 : (j + 1) % k < k := Nat.mod_lt _ (by omega)
    rw [hprev.2 ((j + k - 1) % k) hlt1, hprev.2 j hj, hprev.2 ((j + 1) % k) hlt2]
    have hl_eq : fsRCANQ.step^[t] (repeatPat (fsPatternNQ k) (.dot, .S, .dot)) (((j +
      k - 1) % k : ℕ) : ℤ) =
        fsRCANQ.step^[t] (repeatPat (fsPatternNQ k) (.dot, .S, .dot)) ((j : ℤ) - 1) := by
      by_cases hj0 : j = 0
      · subst hj0
        have hmod : (0 + k - 1) % k = k - 1 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have := hrep t (-1)
        simpa [show (-1 : ℤ) + k = ((k - 1 : ℕ) : ℤ) by omega] using this
      · have hmod : (j + k - 1) % k = j - 1 := by
          rw [show j + k - 1 = (j - 1) + k by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hr_eq : fsRCANQ.step^[t] (repeatPat (fsPatternNQ k) (.dot, .S, .dot)) (((j +
      1) % k : ℕ) : ℤ) =
        fsRCANQ.step^[t] (repeatPat (fsPatternNQ k) (.dot, .S, .dot)) ((j : ℤ) + 1) := by
      by_cases hjk : j + 1 = k
      · rw [hjk, Nat.mod_self]
        have := hrep t 0
        simpa [show (0 : ℤ) + k = (j : ℤ) + 1 by omega] using this.symm
      · have hmod : (j + 1) % k = j + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, Nat.cast_add, Nat.cast_one]
    rw [hl_eq, hr_eq]
    dsimp only
    have hdom := (hper.1 t (by omega) j).2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hdom
    rw [hy, Option.getD_some]
    exact (fsPermNQ_of_some hy).symm

/-- `fsPatternNQ` is computable in polynomial time from unary `k`. -/
theorem computableInPolyTime_fsPatternNQ :
    ComputableInPolyTime fsPatternNQ encUnary (encList (encFinite (Sig5 × CellNQ × Sig5))) := by
  let encS := encFinite (Sig5 × CellNQ × Sig5)
  have hrep_solo : ComputableInPolyTime (fun k : ℕ => List.replicate k (.dot, .Solo0, .dot))
      encUnary (encList encS) :=
    ComputableInPolyTime.replicate ComputableInPolyTime.id'
      (ComputableInPolyTime.const ((.dot, .Solo0, .dot) : Sig5 × CellNQ × Sig5))
  have hrep_s : ComputableInPolyTime
      (fun k : ℕ =>
        (.dot, .Pre0, .dot) ::
          List.replicate (k - 2) (.dot, .S, .dot) ++ [(.dot, .WL .init, .dot)])
      encUnary (encList encS) := by
    have hsub2 : ComputableInPolyTime (fun k : ℕ => k - 2) encUnary encUnary :=
      ComputableInPolyTime.unary_sub.comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2))
    have hmid : ComputableInPolyTime
        (fun k : ℕ => List.replicate (k - 2) (.dot, .S, .dot))
        encUnary (encList encS) :=
      ComputableInPolyTime.replicate hsub2
        (ComputableInPolyTime.const ((.dot, .S, .dot) : Sig5 × CellNQ × Sig5))
    have hcons : ComputableInPolyTime
        (fun k : ℕ => ((.dot, .Pre0, .dot) : Sig5 × CellNQ × Sig5) ::
          List.replicate (k - 2) (.dot, .S, .dot))
        encUnary (encList encS) :=
      (ComputableInPolyTime.cons encS).comp
        ((ComputableInPolyTime.const ((.dot, .Pre0, .dot) : Sig5 × CellNQ × Sig5)).prod hmid)
    exact (ComputableInPolyTime.listAppend encS).comp
      (hcons.prod
        (ComputableInPolyTime.const [((.dot, .WL .init, .dot) : Sig5 × CellNQ × Sig5)]))
  have hcond : ComputableInPolyTime (fun k : ℕ => decide (k ≤ 1)) encUnary encBool :=
    ComputableInPolyTime.unary_le.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))
  exact (ComputableInPolyTime.ite hcond hrep_solo hrep_s).of_enc_eq fun k =>
    congrArg (encList encS) (by
      unfold fsPatternNQ
      by_cases h : k ≤ 1 <;> simp [h])

end Papers.arxiv_2112_11607
