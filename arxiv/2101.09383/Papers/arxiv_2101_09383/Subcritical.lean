module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James T. Campbell, Alexandra Deane, and Anthony Quas, "The Lightning Model", arXiv:2101.09383,
https://arxiv.org/abs/2101.09383. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_09383.Defs
public import Papers.arxiv_2101_09383.WalkSurvival

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# The Lightning Model: Subcritical Weak Percolation Extinction (`arXiv:2101.09383`)

Formalization of Theorem 3.1 (``) and the $\epsilon = 0$ weak-percolation
extinction result of James T. Campbell, Alexandra Deane, and Anthony Quas, *The Lightning Model*
(`Lightning_Model_revise_jtp.tex`, `arXiv:2101.09383`), under
standard Lean axioms.

## Main declarations

- **Subcritical weak percolation extinction (Theorem 3.1)**:
  `lightningMeasure_eps0_weakPercEvent`, `lightningMeasure_weakPercEvent_eq_zero_of_le`,
  `lightningMeasure_real_weakPercEvent_eq_zero_of_le`.
- **Zero-threshold extinction ($\epsilon = 0$)**:
  `lightningMeasure_zero_weakPercEvent`, `lightningMeasure_real_zero_weakPercEvent`.

## Source correspondence

- `Lightning_Model_revise_jtp.tex` (``):
  - Lines 310–313 ($\epsilon = 0$ weak percolation extinction):
    `lightningMeasure_zero_weakPercEvent`, `lightningMeasure_real_zero_weakPercEvent`.
  - Lines 327–330 (Theorem 3.1, $\epsilon \le \epsilon_0 = 0.1481$):
    `lightningMeasure_eps0_weakPercEvent`, `lightningMeasure_weakPercEvent_eq_zero_of_le`,
    `lightningMeasure_real_weakPercEvent_eq_zero_of_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2101_09383

private def noUTurnList : List (Fin 4) → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | d₀ :: d₁ :: d₂ :: rest => d₂ ≠ oppDir d₀ ∧ noUTurnList (d₁ :: d₂ :: rest)

private lemma noUTurnList_append_three :
    ∀ (pre : List (Fin 4)) (a b c : Fin 4),
      noUTurnList (pre ++ [a, b, c]) ↔ noUTurnList (pre ++ [a, b]) ∧ c ≠ oppDir a
  | [], a, b, c => by simp [noUTurnList, and_comm]
  | [_], a, b, c => by simp only [List.singleton_append, noUTurnList, and_true]
  | _ :: y :: [], a, b, c => by
    simp only [List.nil_append, List.cons_append, noUTurnList, and_true]
    exact and_assoc.symm
  | _ :: y :: z :: pre, a, b, c => by
    have ih := noUTurnList_append_three (y :: z :: pre) a b c
    simp only [List.cons_append, noUTurnList] at ih ⊢
    rw [ih, and_assoc]

private lemma append_singleton_inj {α : Type*} {xs ys : List α} {a b : α}
    (h : xs ++ [a] = ys ++ [b]) : xs = ys ∧ a = b := by
  have hlen : xs.length = ys.length := by
    have h' := congrArg List.length h
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at h'
    exact h'
  obtain ⟨rfl, h2⟩ := List.append_inj h hlen
  exact ⟨rfl, (List.cons.inj h2).1⟩

private lemma exists_append_two_of_length_ge_two :
    ∀ (w : List (Fin 4)), 2 ≤ w.length → ∃ (pre : List (Fin 4)) (a b : Fin 4), w = pre ++ [a, b]
  | [], h => by simp at h
  | [_], h => by simp at h
  | [a, b], _ => ⟨[], a, b, rfl⟩
  | x :: y :: z :: rest, _ => by
    obtain ⟨pre, a, b, h⟩ := exists_append_two_of_length_ge_two (y :: z :: rest) (by simp)
    exact ⟨x :: pre, a, b, by simp [h]⟩

private abbrev WalkState := List (Fin 4) × Fin 4 × Fin 4

mutual
private def stateSTrip : ℕ → Finset WalkState
  | 0 => {([0], 0, 0), ([2], 2, 2), ([3], 3, 3)}
  | r + 1 => (stateSTrip r ∪ stateQTrip r).image (fun s ↦ (s.1 ++ [s.2.2], s.2.2, s.2.2))

private def stateQTrip : ℕ → Finset WalkState
  | 0 => ∅
  | r + 1 =>
    ((stateSTrip r).biUnion fun s ↦
      ((Finset.univ.erase s.2.2).erase (oppDir s.2.2)).image
        fun c ↦ (s.1 ++ [c], s.2.2, c)) ∪
    ((stateQTrip r).biUnion fun s ↦
      (((Finset.univ.erase s.2.2).erase (oppDir s.2.2)).erase (oppDir s.2.1)).image
        fun c ↦ (s.1 ++ [c], s.2.2, c))
end

private lemma stateSTrip_and_stateQTrip_props (r : ℕ) :
    (∀ s ∈ stateSTrip r,
      s.1.length = r + 1 ∧ s.2.1 = s.2.2 ∧ s.1.getLast? = some s.2.2 ∧
        noBacktrackFrom 0 s.1 ∧ noUTurnList s.1) ∧
    (∀ s ∈ stateQTrip r,
      s.1.length = r + 1 ∧ s.2.1 ≠ s.2.2 ∧ s.2.2 ≠ oppDir s.2.1 ∧
        s.1.getLast? = some s.2.2 ∧ noBacktrackFrom 0 s.1 ∧ noUTurnList s.1) ∧
    (∀ ds : List (Fin 4), ds.length = r + 1 → noBacktrackFrom 0 ds → noUTurnList ds →
      ∃ a b : Fin 4, (ds, a, b) ∈ stateSTrip r ∪ stateQTrip r) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro s hs
        simp only [stateSTrip, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, ⟨by decide, trivial⟩, trivial⟩
      · intro s hs; simp [stateQTrip] at hs
      · intro ds hlen hnb _
        cases ds with
        | nil => simp at hlen
        | cons d rest =>
          cases rest with
          | nil =>
            have hd : d ≠ oppDir 0 := hnb.1
            fin_cases d
            · exact ⟨0, 0, Finset.mem_union_left _ (by simp [stateSTrip])⟩
            · exact absurd rfl hd
            · exact ⟨2, 2, Finset.mem_union_left _ (by simp [stateSTrip])⟩
            · exact ⟨3, 3, Finset.mem_union_left _ (by simp [stateSTrip])⟩
          | cons _ _ => simp at hlen
    | succ r =>
      obtain ⟨ihS, ihQ, ihAll⟩ := ih r (Nat.lt_succ_self r)
      have hnoU_step : ∀ (w : List (Fin 4)) (a b c : Fin 4),
          w.length = r + 1 →
          (r = 0 ∨ ∃ pre : List (Fin 4), w = pre ++ [a, b]) →
          noUTurnList w → c ≠ oppDir a → noUTurnList (w ++ [c]) := by
        intro w a b c hlen hab hnoU hc
        rcases hab with rfl | ⟨pre, rfl⟩
        · cases w with
          | nil => simp at hlen
          | cons x xs =>
            cases xs with
            | nil => simp [noUTurnList]
            | cons _ _ => simp only [List.length_cons] at hlen; omega
        · simp only [List.append_assoc, List.cons_append, List.nil_append] at hnoU ⊢
          rw [noUTurnList_append_three]
          exact ⟨hnoU, hc⟩
      have hlast2 : ∀ (k : ℕ), k ≤ r → ∀ (s : WalkState),
          (s ∈ stateSTrip k → (k = 0 ∨ ∃ pre : List (Fin 4), s.1 = pre ++ [s.2.1, s.2.2])) ∧
          (s ∈ stateQTrip k → ∃ pre : List (Fin 4), s.1 = pre ++ [s.2.1, s.2.2]) := by
        intro k hk
        cases k with
        | zero => intro s; exact ⟨fun _ ↦ Or.inl rfl, fun hs ↦ by simp [stateQTrip] at hs⟩
        | succ m =>
          have hmlt : m < r + 1 := by omega
          have hdrop_split : ∀ (t : WalkState) (x : Fin 4), t.1.getLast? = some t.2.2 →
              ∃ pre : List (Fin 4), t.1 ++ [x] = pre ++ [t.2.2, x] := by
            intro t x hl
            have hne_t : t.1 ≠ [] := by intro h; simp [h] at hl
            have hgl : t.1.getLast hne_t = t.2.2 := by
              rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hne_t, hl]
            have hdl := List.dropLast_append_getLast hne_t
            refine ⟨t.1.dropLast, ?_⟩
            conv_lhs =>
              rw [← hdl]
              rw [List.append_assoc, List.singleton_append, hgl]
          intro s
          refine ⟨fun hs ↦ Or.inr ?_, fun hs ↦ ?_⟩
          · simp only [stateSTrip, Finset.mem_image, Finset.mem_union] at hs
            obtain ⟨t, ht, rfl⟩ := hs
            rcases ht with htS | htQ
            · exact hdrop_split t t.2.2 ((ih m hmlt).1 t htS).2.2.1
            · exact hdrop_split t t.2.2 ((ih m hmlt).2.1 t htQ).2.2.2.1
          · simp only [stateQTrip, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hs
            rcases hs with ⟨t, htS, c, _, rfl⟩ | ⟨t, htQ, c, _, rfl⟩
            · exact hdrop_split t c ((ih m hmlt).1 t htS).2.2.1
            · exact hdrop_split t c ((ih m hmlt).2.1 t htQ).2.2.2.1
      refine ⟨?_, ?_, ?_⟩
      · intro s hs
        simp only [stateSTrip, Finset.mem_image, Finset.mem_union] at hs
        obtain ⟨t, ht, rfl⟩ := hs
        rcases ht with htS | htQ
        · obtain ⟨hlen, hab, hlast, hnb, hnoU⟩ := ihS t htS
          refine ⟨by simp [hlen], rfl, List.getLast?_concat, ?_, ?_⟩
          · rw [noBacktrackFrom_append_one]
            refine ⟨hnb, fun h ↦ by simp [h] at hlen, fun b hb ↦ ?_⟩
            have : b = t.2.2 := by rw [hlast] at hb; exact Option.some.inj hb.symm
            exact this ▸ (oppDir_ne t.2.2).symm
          · exact hnoU_step t.1 t.2.1 t.2.2 t.2.2 hlen ((hlast2 r le_rfl t).1 htS) hnoU
              (hab ▸ (oppDir_ne t.2.2).symm)
        · obtain ⟨hlen, _, hba_opp, hlast, hnb, hnoU⟩ := ihQ t htQ
          refine ⟨by simp [hlen], rfl, List.getLast?_concat, ?_, ?_⟩
          · rw [noBacktrackFrom_append_one]
            refine ⟨hnb, fun h ↦ by simp [h] at hlen, fun b hb ↦ ?_⟩
            have : b = t.2.2 := by rw [hlast] at hb; exact Option.some.inj hb.symm
            exact this ▸ (oppDir_ne t.2.2).symm
          · obtain ⟨pre, hpre⟩ := (hlast2 r le_rfl t).2 htQ
            simp only [hpre, List.append_assoc, List.cons_append, List.nil_append] at hnoU ⊢
            rw [noUTurnList_append_three]
            exact ⟨hnoU, hba_opp⟩
      · intro s hs
        simp only [stateQTrip, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, and_true] at hs
        rcases hs with ⟨t, htS, c, ⟨hc1, hc2⟩, rfl⟩ | ⟨t, htQ, c, ⟨hc1, hc2, hc3⟩, rfl⟩
        · obtain ⟨hlen, hab, hlast, hnb, hnoU⟩ := ihS t htS
          refine ⟨by simp [hlen], hc2.symm, hc1, List.getLast?_concat, ?_, ?_⟩
          · rw [noBacktrackFrom_append_one]
            refine ⟨hnb, fun h ↦ by simp [h] at hlen, fun b hb ↦ ?_⟩
            have : b = t.2.2 := by rw [hlast] at hb; exact Option.some.inj hb.symm
            exact this ▸ hc1
          · exact hnoU_step t.1 t.2.1 t.2.2 c hlen ((hlast2 r le_rfl t).1 htS) hnoU (hab ▸ hc1)
        · obtain ⟨hlen, _, _, hlast, hnb, hnoU⟩ := ihQ t htQ
          refine ⟨by simp [hlen], hc3.symm, hc2, List.getLast?_concat, ?_, ?_⟩
          · rw [noBacktrackFrom_append_one]
            refine ⟨hnb, fun h ↦ by simp [h] at hlen, fun b hb ↦ ?_⟩
            have : b = t.2.2 := by rw [hlast] at hb; exact Option.some.inj hb.symm
            exact this ▸ hc2
          · exact hnoU_step t.1 t.2.1 t.2.2 c hlen (Or.inr ((hlast2 r le_rfl t).2 htQ)) hnoU hc1
      · intro ds hlen hnb hnoU
        have hne : ds ≠ [] := by intro h; simp [h] at hlen
        let w := ds.dropLast
        let c := ds.getLast hne
        have hds_eq : w ++ [c] = ds := List.dropLast_append_getLast hne
        have hw_len : w.length = r + 1 := by simp [w, hlen]
        rw [← hds_eq, noBacktrackFrom_append_one] at hnb
        have hw_noU : noUTurnList w := by
          rcases Nat.eq_zero_or_pos r with rfl | hr_pos
          · rcases w with _ | ⟨x, _ | ⟨y, ys⟩⟩
            · trivial
            · trivial
            · simp only [List.length_cons] at hw_len; omega
          · obtain ⟨pre, a₀, b₀, hw_eq⟩ := exists_append_two_of_length_ge_two w (by omega)
            have hnoU' := hnoU
            simp only [← hds_eq, hw_eq, List.append_assoc, List.cons_append,
              List.nil_append] at hnoU'
            rw [noUTurnList_append_three] at hnoU'
            rw [hw_eq]; exact hnoU'.1
        obtain ⟨a, b, hab⟩ := ihAll w hw_len hnb.1 hw_noU
        rcases Finset.mem_union.mp hab with hS | hQ
        · have hlast_b : w.getLast? = some b := (ihS (w, a, b) hS).2.2.1
          have hc_opp : c ≠ oppDir b := hnb.2.2 b hlast_b
          by_cases hcb : c = b
          · refine ⟨b, b, Finset.mem_union_left _ ?_⟩
            simp only [stateSTrip, Finset.mem_image, Finset.mem_union]
            exact ⟨(w, a, b), Or.inl hS, Prod.ext (by rw [← hcb]; exact hds_eq) rfl⟩
          · refine ⟨b, c, Finset.mem_union_right _ ?_⟩
            simp only [stateQTrip, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
              Finset.mem_erase, Finset.mem_univ, and_true]
            exact Or.inl ⟨(w, a, b), hS, c, ⟨hc_opp, hcb⟩, Prod.ext hds_eq rfl⟩
        · have hlast_b : w.getLast? = some b := (ihQ (w, a, b) hQ).2.2.2.1
          have hc_opp_b : c ≠ oppDir b := hnb.2.2 b hlast_b
          obtain ⟨pre, hpre⟩ := (hlast2 r le_rfl (w, a, b)).2 hQ
          dsimp only at hpre
          have hc_opp_a : c ≠ oppDir a := by
            have hnoU' := hnoU
            simp only [← hds_eq, hpre, List.append_assoc, List.cons_append,
              List.nil_append] at hnoU'
            rw [noUTurnList_append_three] at hnoU'
            exact hnoU'.2
          by_cases hcb : c = b
          · refine ⟨b, b, Finset.mem_union_left _ ?_⟩
            simp only [stateSTrip, Finset.mem_image, Finset.mem_union]
            exact ⟨(w, a, b), Or.inr hQ, Prod.ext (by rw [← hcb]; exact hds_eq) rfl⟩
          · refine ⟨b, c, Finset.mem_union_right _ ?_⟩
            simp only [stateQTrip, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
              Finset.mem_erase, Finset.mem_univ, and_true]
            exact Or.inr ⟨(w, a, b), hQ, c, ⟨hc_opp_a, hc_opp_b, hcb⟩, Prod.ext hds_eq rfl⟩

private lemma stateQTrip_last_two (r : ℕ) {s : WalkState} (hs : s ∈ stateQTrip r) :
    ∃ pre : List (Fin 4), s.1 = pre ++ [s.2.1, s.2.2] := by
  cases r with
  | zero => simp [stateQTrip] at hs
  | succ m =>
    simp only [stateQTrip, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hs
    rcases hs with ⟨t, htS, c, _, hteq⟩ | ⟨t, htQ, c, _, hteq⟩
    · obtain ⟨hw, hp2⟩ := Prod.mk.inj hteq
      obtain ⟨ha, hb⟩ := Prod.mk.inj hp2
      have hl := ((stateSTrip_and_stateQTrip_props m).1 t htS).2.2.1
      have hne_t : t.1 ≠ [] := by intro h; simp [h] at hl
      have hgl : t.1.getLast hne_t = t.2.2 := by
        rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hne_t, hl]
      have hdl := List.dropLast_append_getLast hne_t
      refine ⟨t.1.dropLast, ?_⟩
      rw [← hw, ← ha, ← hb]
      conv_lhs =>
        rw [← hdl]
        rw [List.append_assoc, List.singleton_append, hgl]
    · obtain ⟨hw, hp2⟩ := Prod.mk.inj hteq
      obtain ⟨ha, hb⟩ := Prod.mk.inj hp2
      have hl := ((stateSTrip_and_stateQTrip_props m).2.1 t htQ).2.2.2.1
      have hne_t : t.1 ≠ [] := by intro h; simp [h] at hl
      have hgl : t.1.getLast hne_t = t.2.2 := by
        rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hne_t, hl]
      have hdl := List.dropLast_append_getLast hne_t
      refine ⟨t.1.dropLast, ?_⟩
      rw [← hw, ← ha, ← hb]
      conv_lhs =>
        rw [← hdl]
        rw [List.append_assoc, List.singleton_append, hgl]

private lemma card_stateSTrip_and_stateQTrip :
    ∀ r : ℕ, (stateSTrip r).card = sSeq r ∧ (stateQTrip r).card = qSeq r
  | 0 => by
    rw [sSeq_zero, qSeq_zero]
    exact ⟨by decide, Finset.card_empty⟩
  | r + 1 => by
    obtain ⟨ihS, ihQ⟩ := card_stateSTrip_and_stateQTrip r
    have hdisj : Disjoint (stateSTrip r) (stateQTrip r) := by
      rw [Finset.disjoint_left]
      intro s hsS hsQ
      exact ((stateSTrip_and_stateQTrip_props r).2.1 s hsQ).2.1
        ((stateSTrip_and_stateQTrip_props r).1 s hsS).2.1
    have h_fst_eq : ∀ s₁ ∈ stateSTrip r ∪ stateQTrip r, ∀ s₂ ∈ stateSTrip r ∪ stateQTrip r,
        s₁.1 = s₂.1 → s₁.2.2 = s₂.2.2 → s₁.2.1 = s₂.2.1 := by
      intro s₁ hs₁ s₂ hs₂ h1' hb
      cases r with
      | zero =>
        simp only [stateQTrip, Finset.union_empty] at hs₁ hs₂
        rw [((stateSTrip_and_stateQTrip_props 0).1 s₁ hs₁).2.1,
          ((stateSTrip_and_stateQTrip_props 0).1 s₂ hs₂).2.1, hb]
      | succ m =>
        have h2 : ∀ s ∈ stateSTrip (m + 1) ∪ stateQTrip (m + 1),
            ∃ pre, s.1 = pre ++ [s.2.1, s.2.2] := by
          intro s hs
          rcases Finset.mem_union.mp hs with hS | hQ
          · simp only [stateSTrip, Finset.mem_image, Finset.mem_union] at hS
            obtain ⟨t, ht, rfl⟩ := hS
            rcases ht with htS | htQ
            · have hl := ((stateSTrip_and_stateQTrip_props m).1 t htS).2.2.1
              have hne : t.1 ≠ [] := by intro h; simp [h] at hl
              have hgl : t.1.getLast hne = t.2.2 := by
                rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hne, hl]
              refine ⟨t.1.dropLast, ?_⟩
              conv_lhs =>
                rw [← List.dropLast_append_getLast hne]
                rw [List.append_assoc, List.singleton_append, hgl]
            · have hl := ((stateSTrip_and_stateQTrip_props m).2.1 t htQ).2.2.2.1
              have hne : t.1 ≠ [] := by intro h; simp [h] at hl
              have hgl : t.1.getLast hne = t.2.2 := by
                rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hne, hl]
              refine ⟨t.1.dropLast, ?_⟩
              conv_lhs =>
                rw [← List.dropLast_append_getLast hne]
                rw [List.append_assoc, List.singleton_append, hgl]
          · exact stateQTrip_last_two (m + 1) hQ
        obtain ⟨p₁, hp₁⟩ := h2 s₁ hs₁
        obtain ⟨p₂, hp₂⟩ := h2 s₂ hs₂
        rw [hp₁, hp₂] at h1'
        have h1'' : (p₁ ++ [s₁.2.1]) ++ [s₁.2.2] = (p₂ ++ [s₂.2.1]) ++ [s₂.2.2] := by
          simpa [List.append_assoc] using h1'
        exact (append_singleton_inj (append_singleton_inj h1'').1).2
    have hinj1 : Set.InjOn (fun s : WalkState ↦ (s.1 ++ [s.2.2], s.2.2, s.2.2))
        (stateSTrip r ∪ stateQTrip r : Finset WalkState) := by
      intro s₁ hs₁ s₂ hs₂ heq
      obtain ⟨h1, hp2⟩ := Prod.mk.inj heq
      obtain ⟨_, hb⟩ := Prod.mk.inj hp2
      obtain ⟨h1', _⟩ := append_singleton_inj h1
      exact Prod.ext h1' (Prod.ext (h_fst_eq s₁ hs₁ s₂ hs₂ h1' hb) hb)
    have hcardS : (stateSTrip (r + 1)).card = sSeq (r + 1) := by
      rw [stateSTrip, Finset.card_image_of_injOn hinj1, Finset.card_union_of_disjoint hdisj,
        ihS, ihQ, sSeq_succ]
    let Q1 := (stateSTrip r).biUnion fun s ↦
      ((Finset.univ.erase s.2.2).erase (oppDir s.2.2)).image fun c ↦ (s.1 ++ [c], s.2.2, c)
    let Q2 := (stateQTrip r).biUnion fun s ↦
      (((Finset.univ.erase s.2.2).erase (oppDir s.2.2)).erase (oppDir s.2.1)).image
        fun c ↦ (s.1 ++ [c], s.2.2, c)
    have hdisjQ : Disjoint Q1 Q2 := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Q1, Q2, Finset.mem_biUnion, Finset.mem_image] at hu1 hu2
      obtain ⟨s₁, hs₁, _, _, rfl⟩ := hu1
      obtain ⟨s₂, hs₂, _, _, heq⟩ := hu2
      obtain ⟨h1, hp2⟩ := Prod.mk.inj heq
      obtain ⟨ha, _⟩ := Prod.mk.inj hp2
      obtain ⟨h1', _⟩ := append_singleton_inj h1
      have hs_eq : s₁ = s₂ := Prod.ext h1'.symm (Prod.ext
        (h_fst_eq s₁ (Finset.mem_union_left _ hs₁) s₂ (Finset.mem_union_right _ hs₂)
          h1'.symm ha.symm)
        ha.symm)
      subst hs_eq
      exact Finset.disjoint_left.mp hdisj hs₁ hs₂
    have hcardQ1 : Q1.card = 2 * sSeq r := by
      rw [Finset.card_biUnion]
      · have hterm : ∀ s ∈ stateSTrip r,
            (((Finset.univ.erase s.2.2).erase (oppDir s.2.2)).image
              fun c ↦ (s.1 ++ [c], s.2.2, c)).card = 2 := fun s _ ↦ by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)]
          have hmem2 : oppDir s.2.2 ∈ Finset.univ.erase s.2.2 :=
            Finset.mem_erase.mpr ⟨oppDir_ne s.2.2, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem (Finset.mem_univ _)]
          decide
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, ihS, smul_eq_mul, mul_comm]
      · intro s₁ hs₁ s₂ hs₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_image] at hu1 hu2
        obtain ⟨_, _, rfl⟩ := hu1
        obtain ⟨_, _, heq⟩ := hu2
        obtain ⟨h1, hp2⟩ := Prod.mk.inj heq
        obtain ⟨_, hb⟩ := Prod.mk.inj hp2
        obtain ⟨h1', _⟩ := append_singleton_inj h1
        have hlast1 := ((stateSTrip_and_stateQTrip_props r).1 s₁ hs₁).2.2.1
        have hlast2 := ((stateSTrip_and_stateQTrip_props r).1 s₂ hs₂).2.2.1
        rw [← h1', hlast2, Option.some_inj] at hlast1
        have hab1 := ((stateSTrip_and_stateQTrip_props r).1 s₁ hs₁).2.1
        have hab2 := ((stateSTrip_and_stateQTrip_props r).1 s₂ hs₂).2.1
        exact hne (Prod.ext h1'.symm (Prod.ext (by rw [hab1, hab2, hlast1]) hlast1.symm))
    have hcardQ2 : Q2.card = qSeq r := by
      rw [Finset.card_biUnion]
      · have hterm : ∀ s ∈ stateQTrip r,
            ((((Finset.univ.erase s.2.2).erase (oppDir s.2.2)).erase (oppDir s.2.1)).image
              fun c ↦ (s.1 ++ [c], s.2.2, c)).card = 1 := fun s hsQ ↦ by
          obtain ⟨_, hab, hba_opp, _, _, _⟩ := (stateSTrip_and_stateQTrip_props r).2.1 s hsQ
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)]
          have hmem2 : oppDir s.2.2 ∈ Finset.univ.erase s.2.2 :=
            Finset.mem_erase.mpr ⟨oppDir_ne s.2.2, Finset.mem_univ _⟩
          have hmem3 : oppDir s.2.1 ∈ (Finset.univ.erase s.2.2).erase (oppDir s.2.2) := by
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
            · intro h; exact hab (by rw [← oppDir_oppDir s.2.1, h, oppDir_oppDir])
            · intro h; exact hba_opp h.symm
          rw [Finset.card_erase_of_mem hmem3, Finset.card_erase_of_mem hmem2,
            Finset.card_erase_of_mem (Finset.mem_univ _)]
          decide
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, ihQ, smul_eq_mul, mul_one]
      · intro s₁ hs₁ s₂ hs₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_image] at hu1 hu2
        obtain ⟨_, _, rfl⟩ := hu1
        obtain ⟨_, _, heq⟩ := hu2
        obtain ⟨h1, hp2⟩ := Prod.mk.inj heq
        obtain ⟨_, hb⟩ := Prod.mk.inj hp2
        obtain ⟨h1', _⟩ := append_singleton_inj h1
        have hlast1 := ((stateSTrip_and_stateQTrip_props r).2.1 s₁ hs₁).2.2.2.1
        have hlast2 := ((stateSTrip_and_stateQTrip_props r).2.1 s₂ hs₂).2.2.2.1
        have hb_eq : s₁.2.2 = s₂.2.2 := by
          rw [← h1', hlast2, Option.some_inj] at hlast1; exact hlast1.symm
        have h1_sym : s₁.1 = s₂.1 := h1'.symm
        obtain ⟨p₁, hp₁⟩ := stateQTrip_last_two r hs₁
        obtain ⟨p₂, hp₂⟩ := stateQTrip_last_two r hs₂
        rw [hp₁, hp₂] at h1_sym
        have h1'' : (p₁ ++ [s₁.2.1]) ++ [s₁.2.2] = (p₂ ++ [s₂.2.1]) ++ [s₂.2.2] := by
          simpa [List.append_assoc] using h1_sym
        have ha_eq : s₁.2.1 = s₂.2.1 := (append_singleton_inj (append_singleton_inj h1'').1).2
        exact hne (Prod.ext h1'.symm (Prod.ext ha_eq hb_eq))
    exact ⟨hcardS, by rw [stateQTrip, Finset.card_union_of_disjoint hdisjQ, hcardQ1, hcardQ2,
      qSeq_succ]⟩

private def splitFirstUTurn :
    List (Fin 4) → Option (ℕ × List (Fin 4) × Fin 4 × Fin 4 × List (Fin 4))
  | [] => none
  | [_] => none
  | [_, _] => none
  | d₀ :: d₁ :: d₂ :: rest =>
    if d₂ = oppDir d₀ then
      some (0, [d₀, d₁], d₀, d₁, rest)
    else
      match splitFirstUTurn (d₁ :: d₂ :: rest) with
      | none => none
      | some (r', w', a, b, suf) => some (r' + 1, d₀ :: w', a, b, suf)

private lemma splitFirstUTurn_none_props (ε : ℝ) :
    ∀ (n : ℕ) (ds : List (Fin 4)), ds.length ≤ n → splitFirstUTurn ds = none →
      noUTurnList ds ∧
        ∀ x : ℝ, sawSurvivalIntegral ε ds x = (lightningOp ε)^[ds.length] (fun _ ↦ 1) x
  | 0, ds, hlen, _ => by
    cases ds with
    | nil => exact ⟨trivial, fun _ ↦ rfl⟩
    | cons _ _ => simp at hlen
  | n + 1, ds, hlen, hnone => by
    cases ds with
    | nil => exact ⟨trivial, fun _ ↦ rfl⟩
    | cons d₀ rest =>
      cases rest with
      | nil => exact ⟨trivial, fun _ ↦ rfl⟩
      | cons d₁ rest₂ =>
        cases rest₂ with
        | nil => exact ⟨trivial, fun _ ↦ rfl⟩
        | cons d₂ rest₃ =>
          simp only [splitFirstUTurn] at hnone
          by_cases hd : d₂ = oppDir d₀
          · simp [hd] at hnone
          · simp only [hd, ↓reduceIte] at hnone
            cases hrec : splitFirstUTurn (d₁ :: d₂ :: rest₃) with
            | some val => simp [hrec] at hnone
            | none =>
              have hlen2 : (d₁ :: d₂ :: rest₃).length ≤ n := by
                simp only [List.length_cons] at hlen ⊢; omega
              obtain ⟨hnoU, hsurv⟩ := splitFirstUTurn_none_props ε n (d₁ :: d₂ :: rest₃) hlen2 hrec
              refine ⟨⟨hd, hnoU⟩, fun x ↦ ?_⟩
              simp only [sawSurvivalIntegral_cons_cons_cons, hd, ↓reduceIte]
              rw [funext hsurv]
              simp only [List.length_cons, Function.iterate_succ_apply']

private lemma noUTurnList_cons_of_prefix :
    ∀ (d₀ d₁ d₂ : Fin 4) (rest w suf : List (Fin 4)),
      2 ≤ w.length → noUTurnList w → d₀ :: d₁ :: d₂ :: rest = d₀ :: w ++ suf →
        d₂ ≠ oppDir d₀ → noUTurnList (d₀ :: w)
  | _, _, _, _, [], _, hlen, _, _, _ => by simp at hlen
  | _, _, _, _, [_], _, hlen, _, _, _ => by simp at hlen
  | d₀, d₁, d₂, rest, u₁ :: u₂ :: us, suf, _, hnoU, heq, hd => by
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨-, rfl, rfl, -⟩ := heq
    exact ⟨hd, hnoU⟩

private lemma splitFirstUTurn_some_props (ε : ℝ) :
    ∀ (n : ℕ) (ds : List (Fin 4)), ds.length ≤ n →
      ∀ (r : ℕ) (w : List (Fin 4)) (a b : Fin 4) (suf : List (Fin 4)),
        splitFirstUTurn ds = some (r, w, a, b, suf) →
          r < ds.length - 2 ∧ w.length = r + 2 ∧ suf.length = ds.length - r - 3 ∧
          ds = w ++ [oppDir a] ++ suf ∧ noUTurnList w ∧ w.getLast? = some b ∧
          (r = 0 ∧ w = [a, b] ∨ ∃ pre : List (Fin 4), w = pre ++ [a, b]) ∧
          ∀ x : ℝ, sawSurvivalIntegral ε ds x =
            (lightningOp ε)^[r] (uturnOp ε (sawSurvivalIntegral ε suf)) x
  | 0, ds, hlen, _, _, _, _, _, hsome => by
    cases ds with
    | nil => simp [splitFirstUTurn] at hsome
    | cons _ _ => simp at hlen
  | n + 1, ds, hlen, r, w, a, b, suf, hsome => by
    cases ds with
    | nil => simp [splitFirstUTurn] at hsome
    | cons d₀ rest =>
      cases rest with
      | nil => simp [splitFirstUTurn] at hsome
      | cons d₁ rest₂ =>
        cases rest₂ with
        | nil => simp [splitFirstUTurn] at hsome
        | cons d₂ rest₃ =>
          simp only [splitFirstUTurn] at hsome
          by_cases hd : d₂ = oppDir d₀
          · simp only [hd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsome
            refine ⟨by simp, rfl, by simp, by simp [hd], trivial, rfl,
              Or.inl ⟨rfl, rfl⟩, fun x ↦ ?_⟩
            simp [hd]
          · simp only [hd, ↓reduceIte] at hsome
            cases hrec : splitFirstUTurn (d₁ :: d₂ :: rest₃) with
            | none => simp [hrec] at hsome
            | some val =>
              rw [hrec] at hsome
              rcases val with ⟨r', w', a', b', suf'⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hsome
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsome
              have hlen2 : (d₁ :: d₂ :: rest₃).length ≤ n := by
                simp only [List.length_cons] at hlen ⊢; omega
              obtain ⟨hr', hw', hsuf', hds', hnoU', hlast', hsplit', hsurv'⟩ :=
                splitFirstUTurn_some_props ε n (d₁ :: d₂ :: rest₃) hlen2 r' w' a' b' suf' hrec
              have hds_full : d₀ :: d₁ :: d₂ :: rest₃ = (d₀ :: w') ++ [oppDir a'] ++ suf' := by
                simp [hds']
              refine ⟨by simp at hr' ⊢; omega, by simp [hw'],
                by simp only [List.length_cons] at hsuf' ⊢; omega,
                hds_full,
                noUTurnList_cons_of_prefix d₀ d₁ d₂ rest₃ w' ([oppDir a'] ++ suf')
                  (by omega) hnoU' (by simpa [List.append_assoc] using hds_full) hd,
                ?_, ?_, fun x ↦ ?_⟩
              · cases hw_eq : w' with
                | nil => simp [hw_eq] at hw'
                | cons _ _ => simpa [hw_eq] using hlast'
              · rcases hsplit' with ⟨rfl, rfl⟩ | ⟨pre, rfl⟩
                · exact Or.inr ⟨[d₀], rfl⟩
                · exact Or.inr ⟨d₀ :: pre, rfl⟩
              · simp only [sawSurvivalIntegral_cons_cons_cons, hd, ↓reduceIte,
                  Function.iterate_succ_apply']
                rw [funext hsurv']

private lemma Z_renewal_ineq {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Z n x ≤ (noUCount n : ℝ) * ((lightningOp eps0)^[n] (fun _ ↦ 1) x) +
      ∑ r ∈ Finset.range (n - 2),
        (uCount r : ℝ) * ((lightningOp eps0)^[r] (uturnOp eps0 (Z (n - r - 3))) x) := by
  classical
  let S_noU := (validSAWs 0 n).filter (fun ds ↦ splitFirstUTurn ds = none)
  let S_U := (validSAWs 0 n).filter (fun ds ↦ splitFirstUTurn ds ≠ none)
  have hZ_split : Z n x =
      (∑ ds ∈ S_noU, sawSurvivalIntegral eps0 ds x) +
        (∑ ds ∈ S_U, sawSurvivalIntegral eps0 ds x) := by
    rw [Z_def,
      ← Finset.sum_filter_add_sum_filter_not (validSAWs 0 n) (fun ds ↦ splitFirstUTurn ds = none)]
  have hnoU_bound : ∑ ds ∈ S_noU, sawSurvivalIntegral eps0 ds x ≤
      (noUCount n : ℝ) * ((lightningOp eps0)^[n] (fun _ ↦ 1) x) := by
    have hsub : S_noU ⊆ (stateSTrip (n - 1) ∪ stateQTrip (n - 1)).image Prod.fst := by
      intro ds hds
      obtain ⟨hmem, hnone⟩ := Finset.mem_filter.mp hds
      obtain ⟨hlen, _, hnb⟩ := (mem_validSAWs_iff 0 n ds).mp hmem
      obtain ⟨hnoU, _⟩ := splitFirstUTurn_none_props eps0 ds.length ds le_rfl hnone
      obtain ⟨a, b, hab⟩ := (stateSTrip_and_stateQTrip_props (n - 1)).2.2 ds (by omega) hnb hnoU
      exact Finset.mem_image.mpr ⟨(ds, a, b), hab, rfl⟩
    have hcard_le : S_noU.card ≤ noUCount n := by
      have h1 : S_noU.card ≤ ((stateSTrip (n - 1) ∪ stateQTrip (n - 1)).image Prod.fst).card :=
        Finset.card_le_card hsub
      have h2 : ((stateSTrip (n - 1) ∪ stateQTrip (n - 1)).image Prod.fst).card ≤
          (stateSTrip (n - 1)).card + (stateQTrip (n - 1)).card :=
        Finset.card_image_le.trans (Finset.card_union_le _ _)
      obtain ⟨hcS, hcQ⟩ := card_stateSTrip_and_stateQTrip (n - 1)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hsub2 : m + 2 - 1 = m + 1 := by omega
      rw [hsub2] at h1 h2 hcS hcQ
      rw [noUCount_add_two]
      omega
    have hterm : ∀ ds ∈ S_noU,
        sawSurvivalIntegral eps0 ds x = (lightningOp eps0)^[n] (fun _ ↦ 1) x := fun ds hds ↦ by
      obtain ⟨hmem, hnone⟩ := Finset.mem_filter.mp hds
      obtain ⟨hlen, _⟩ := (mem_validSAWs_iff 0 n ds).mp hmem
      rw [(splitFirstUTurn_none_props eps0 ds.length ds le_rfl hnone).2 x, hlen]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le)
      (lightningOp_iterate_nonneg eps0_nonneg (fun _ _ ↦ zero_le_one) n x hx)
  let prefixOf (ds : List (Fin 4)) : (_ : ℕ) × WalkState :=
    match splitFirstUTurn ds with
    | none => ⟨0, ([], 0, 0)⟩
    | some (r, w, a, b, _) => ⟨r, (w, a, b)⟩
  have hU_bound : ∑ ds ∈ S_U, sawSurvivalIntegral eps0 ds x ≤
      ∑ r ∈ Finset.range (n - 2),
        (uCount r : ℝ) * ((lightningOp eps0)^[r] (uturnOp eps0 (Z (n - r - 3))) x) := by
    let idxSet := (Finset.range (n - 2)).sigma (fun r ↦ stateQTrip (r + 1))
    have hmaps : ∀ ds ∈ S_U, prefixOf ds ∈ idxSet := by
      intro ds hds
      obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hds
      obtain ⟨hlen, _, hnb⟩ := (mem_validSAWs_iff 0 n ds).mp hmem
      cases hsp : splitFirstUTurn ds with
      | none => exact absurd hsp hne
      | some val =>
        rcases val with ⟨r, w, a, b, suf⟩
        obtain ⟨hr_lt, hw_len, _, hds_eq, hnoU_w, hlast_w, hsplit_w, _⟩ :=
          splitFirstUTurn_some_props eps0 ds.length ds le_rfl r w a b suf hsp
        simp only [prefixOf, hsp, idxSet, Finset.mem_sigma, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hnb_w : noBacktrackFrom 0 (w ++ [oppDir a]) := by
          rw [hds_eq] at hnb
          exact (noBacktrackFrom_append_split 0 (w ++ [oppDir a]) suf hnb).1
        rw [noBacktrackFrom_append_one] at hnb_w
        obtain ⟨a', b', hab'⟩ := (stateSTrip_and_stateQTrip_props (r + 1)).2.2 w
          (by omega) hnb_w.1 hnoU_w
        have hb'_eq : b' = b := by
          rcases Finset.mem_union.mp hab' with hS' | hQ'
          · have hl := ((stateSTrip_and_stateQTrip_props (r + 1)).1 (w, a', b') hS').2.2.1
            rw [hlast_w, Option.some_inj] at hl; exact hl.symm
          · have hl := ((stateSTrip_and_stateQTrip_props (r + 1)).2.1 (w, a', b') hQ').2.2.2.1
            rw [hlast_w, Option.some_inj] at hl; exact hl.symm
        have ha'_eq : a' = a := by
          have hlast2' : ∃ p', w = p' ++ [a', b'] := by
            rcases Finset.mem_union.mp hab' with hS' | hQ'
            · simp only [stateSTrip, Finset.mem_image, Finset.mem_union] at hS'
              obtain ⟨t, ht, hteq⟩ := hS'
              obtain ⟨hw_t, hp2_t⟩ := Prod.mk.inj hteq
              obtain ⟨ha_t, hb_t⟩ := Prod.mk.inj hp2_t
              have hl : t.1.getLast? = some t.2.2 := by
                rcases ht with htS | htQ
                · exact ((stateSTrip_and_stateQTrip_props r).1 t htS).2.2.1
                · exact ((stateSTrip_and_stateQTrip_props r).2.1 t htQ).2.2.2.1
              have hne_t : t.1 ≠ [] := by intro h; simp [h] at hl
              have hgl : t.1.getLast hne_t = t.2.2 := by
                rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hne_t, hl]
              refine ⟨t.1.dropLast, ?_⟩
              rw [← hw_t, ← ha_t, ← hb_t]
              conv_lhs =>
                rw [← List.dropLast_append_getLast hne_t]
                rw [List.append_assoc, List.singleton_append, hgl]
            · exact stateQTrip_last_two (r + 1) hQ'
          obtain ⟨p', hp'⟩ := hlast2'
          rcases hsplit_w with ⟨rfl, rfl⟩ | ⟨p, hp⟩
          · have hp'_nil : p' = [] := by
              have hlen_p := congrArg List.length hp'
              simp only [List.length_cons, List.length_nil, List.length_append,
                Nat.add_right_cancel_iff] at hlen_p
              exact List.length_eq_zero_iff.mp hlen_p.symm
            rw [hp'_nil] at hp'
            simp only [List.nil_append, List.cons.injEq] at hp'
            exact hp'.1.symm
          · rw [hp] at hp'
            have h1' : (p ++ [a]) ++ [b] = (p' ++ [a']) ++ [b'] := by
              simpa [List.append_assoc] using hp'
            exact (append_singleton_inj (append_singleton_inj h1').1).2.symm
        rcases Finset.mem_union.mp hab' with hS' | hQ'
        · exfalso
          have hab_eq := ((stateSTrip_and_stateQTrip_props (r + 1)).1 (w, a', b') hS').2.1
          dsimp only at hab_eq
          have hopp := hnb_w.2.2 b hlast_w
          rw [← hb'_eq, ← hab_eq, ha'_eq] at hopp
          exact hopp rfl
        · exact ha'_eq ▸ hb'_eq ▸ hQ'
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_sigma]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_lt : r < n - 2 := Finset.mem_range.mp hr
    have hfiber_le : ∀ s ∈ stateQTrip (r + 1),
        (∑ ds ∈ S_U.filter (fun ds ↦ prefixOf ds = ⟨r, s⟩), sawSurvivalIntegral eps0 ds x) ≤
          (lightningOp eps0)^[r] (uturnOp eps0 (Z (n - r - 3))) x := by
      intro s _
      rcases s with ⟨w, a, b⟩
      obtain ⟨k_rot, hk_rot⟩ := exists_rotDir_iterate_eq (oppDir a)
      let mapSuf (ds : List (Fin 4)) : List (Fin 4) :=
        (ds.drop (r + 3)).map (rotDir^[k_rot.1])
      have hmaps_suf : ∀ ds ∈ S_U.filter (fun ds ↦ prefixOf ds = ⟨r, (w, a, b)⟩),
          mapSuf ds ∈ validSAWs 0 (n - r - 3) := by
        intro ds hds
        obtain ⟨hdsU, hpref⟩ := Finset.mem_filter.mp hds
        obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hdsU
        obtain ⟨hlen, hnd, hnb⟩ := (mem_validSAWs_iff 0 n ds).mp hmem
        cases hsp : splitFirstUTurn ds with
        | none => exact absurd hsp hne
        | some val =>
          rcases val with ⟨r', w', a', b', suf⟩
          obtain ⟨_, hw'_len, _, hds_eq, _, _, _, _⟩ :=
            splitFirstUTurn_some_props eps0 ds.length ds le_rfl r' w' a' b' suf hsp
          simp only [prefixOf, hsp] at hpref
          injection hpref with hr_eq hprod
          have hw_eq : w' = w := (Prod.mk.inj hprod).1
          have ha_eq : a' = a := (Prod.mk.inj (Prod.mk.inj hprod).2).1
          rw [hr_eq, hw_eq] at hw'_len
          rw [hw_eq, ha_eq] at hds_eq
          have hdrop : ds.drop (r + 3) = suf := by
            rw [hds_eq]
            exact List.drop_left' (l₁ := w ++ [oppDir a]) (l₂ := suf) (i := r + 3)
              (by simp [hw'_len])
          have hnodup_suf : (walkVertices 0 suf).Nodup := by
            rw [hds_eq] at hnd
            obtain ⟨u, hu⟩ := walkVertices_append 0 (w ++ [oppDir a]) suf
            rw [hu, List.nodup_append] at hnd
            have hadd_u : walkVertices u suf = walkVertices (0 + u) suf := by simp
            rw [hadd_u, walkVertices_add, List.nodup_map_iff (add_left_injective u)] at hnd
            exact hnd.2.1
          have hnb_suf : noBacktrackFrom (oppDir a) suf := by
            rw [hds_eq] at hnb
            exact (noBacktrackFrom_append_split 0 (w ++ [oppDir a]) suf hnb).2 (oppDir a)
              List.getLast?_concat
          rw [mem_validSAWs_iff]
          refine ⟨by simp [mapSuf, hlen]; omega, ?_⟩
          have hsaw_rot := (isValidSAW_map_rotDir k_rot.1 (oppDir a) suf).mpr
            ⟨hnodup_suf, hnb_suf⟩
          rw [hk_rot] at hsaw_rot
          dsimp [mapSuf]; rw [hdrop]; exact hsaw_rot
      have hinj_suf : Set.InjOn mapSuf
          (S_U.filter (fun ds ↦ prefixOf ds = ⟨r, (w, a, b)⟩) : Set (List (Fin 4))) := by
        intro ds₁ hds₁ ds₂ hds₂ heq
        have hdrop_eq : ds₁.drop (r + 3) = ds₂.drop (r + 3) :=
          List.map_injective_iff.mpr (rotDir_iterate_bijective k_rot.1).injective heq
        obtain ⟨hdsU₁, hpref₁⟩ := Finset.mem_filter.mp hds₁
        obtain ⟨hdsU₂, hpref₂⟩ := Finset.mem_filter.mp hds₂
        obtain ⟨_, hne₁⟩ := Finset.mem_filter.mp hdsU₁
        obtain ⟨_, hne₂⟩ := Finset.mem_filter.mp hdsU₂
        cases hsp₁ : splitFirstUTurn ds₁ with
        | none => exact absurd hsp₁ hne₁
        | some val₁ =>
          cases hsp₂ : splitFirstUTurn ds₂ with
          | none => exact absurd hsp₂ hne₂
          | some val₂ =>
            rcases val₁ with ⟨r₁, w₁, a₁, b₁, suf₁⟩
            rcases val₂ with ⟨r₂, w₂, a₂, b₂, suf₂⟩
            obtain ⟨_, hw₁_len, _, hds₁_eq, _, _, _, _⟩ :=
              splitFirstUTurn_some_props eps0 ds₁.length ds₁ le_rfl r₁ w₁ a₁ b₁ suf₁ hsp₁
            obtain ⟨_, hw₂_len, _, hds₂_eq, _, _, _, _⟩ :=
              splitFirstUTurn_some_props eps0 ds₂.length ds₂ le_rfl r₂ w₂ a₂ b₂ suf₂ hsp₂
            simp only [prefixOf, hsp₁] at hpref₁
            simp only [prefixOf, hsp₂] at hpref₂
            injection hpref₁ with hr₁ hp₁
            injection hpref₂ with hr₂ hp₂
            have hw₁ : w₁ = w := (Prod.mk.inj hp₁).1
            have ha₁ : a₁ = a := (Prod.mk.inj (Prod.mk.inj hp₁).2).1
            have hw₂ : w₂ = w := (Prod.mk.inj hp₂).1
            have ha₂ : a₂ = a := (Prod.mk.inj (Prod.mk.inj hp₂).2).1
            rw [hr₁, hw₁] at hw₁_len
            rw [hr₂, hw₂] at hw₂_len
            rw [hw₁, ha₁] at hds₁_eq
            rw [hw₂, ha₂] at hds₂_eq
            have hdrop₁ : ds₁.drop (r + 3) = suf₁ := by
              rw [hds₁_eq]
              exact List.drop_left' (l₁ := w ++ [oppDir a]) (l₂ := suf₁) (i := r + 3)
                (by simp [hw₁_len])
            have hdrop₂ : ds₂.drop (r + 3) = suf₂ := by
              rw [hds₂_eq]
              exact List.drop_left' (l₁ := w ++ [oppDir a]) (l₂ := suf₂) (i := r + 3)
                (by simp [hw₂_len])
            rw [hdrop₁, hdrop₂] at hdrop_eq
            rw [hds₁_eq, hds₂_eq, List.append_assoc, List.append_assoc, hdrop_eq]
      have hrot_surv : ∀ (m : ℕ) (suf : List (Fin 4)) (hlen_s : suf.length ≤ m) (y : ℝ),
          sawSurvivalIntegral eps0 (suf.map (rotDir^[k_rot.1])) y =
            sawSurvivalIntegral eps0 suf y := by
        intro m
        induction m with
        | zero => intro suf hlen_s _; cases suf with | nil => rfl | cons _ _ => simp at hlen_s
        | succ m ihm =>
          intro suf hlen_s y
          cases suf with
          | nil => rfl
          | cons d₀ rest =>
            cases rest with
            | nil => rfl
            | cons d₁ rest₂ =>
              cases rest₂ with
              | nil => rfl
              | cons d₂ rest₃ =>
                simp only [List.map_cons, sawSurvivalIntegral_cons_cons_cons,
                  ← rotDir_iterate_oppDir, (rotDir_iterate_bijective k_rot.1).injective.eq_iff]
                by_cases hd : d₂ = oppDir d₀
                · simp only [hd, ↓reduceIte]
                  exact congrArg (fun f ↦ uturnOp eps0 f y)
                    (funext fun t ↦ ihm rest₃ (by simp at hlen_s; omega) t)
                · simp only [hd, ↓reduceIte]
                  exact congrArg (fun f ↦ lightningOp eps0 f y)
                    (funext fun t ↦ ihm (d₁ :: d₂ :: rest₃) (by simp at hlen_s ⊢; omega) t)
      let F := (S_U.filter (fun ds ↦ prefixOf ds = ⟨r, (w, a, b)⟩)).image mapSuf
      have hF_sub : F ⊆ validSAWs 0 (n - r - 3) := Finset.image_subset_iff.mpr hmaps_suf
      have hsum_eq :
          (∑ ds ∈ S_U.filter (fun ds ↦ prefixOf ds = ⟨r, (w, a, b)⟩),
            sawSurvivalIntegral eps0 ds x) =
          ∑ suf' ∈ F, (lightningOp eps0)^[r] (uturnOp eps0 (sawSurvivalIntegral eps0 suf')) x := by
        rw [Finset.sum_image hinj_suf]
        refine Finset.sum_congr rfl fun ds hds ↦ ?_
        obtain ⟨hdsU, hpref⟩ := Finset.mem_filter.mp hds
        obtain ⟨_, hne⟩ := Finset.mem_filter.mp hdsU
        cases hsp : splitFirstUTurn ds with
        | none => exact absurd hsp hne
        | some val =>
          rcases val with ⟨r', w', a', b', suf⟩
          obtain ⟨_, hw'_len, _, hds_eq, _, _, _, hsurv⟩ :=
            splitFirstUTurn_some_props eps0 ds.length ds le_rfl r' w' a' b' suf hsp
          simp only [prefixOf, hsp] at hpref
          injection hpref with hr_eq hprod
          have hw_eq : w' = w := (Prod.mk.inj hprod).1
          have ha_eq : a' = a := (Prod.mk.inj (Prod.mk.inj hprod).2).1
          rw [hr_eq, hw_eq] at hw'_len
          rw [hw_eq, ha_eq] at hds_eq
          rw [hr_eq] at hsurv
          have hdrop : ds.drop (r + 3) = suf := by
            rw [hds_eq]
            exact List.drop_left' (l₁ := w ++ [oppDir a]) (l₂ := suf) (i := r + 3)
              (by simp [hw'_len])
          have hfun : sawSurvivalIntegral eps0 suf = sawSurvivalIntegral eps0 (mapSuf ds) :=
            funext fun u ↦ (hrot_surv suf.length suf le_rfl u).symm.trans (by
              dsimp [mapSuf]; rw [hdrop])
          rw [hsurv x, hfun]
      have hsum_F_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (∑ suf' ∈ F, sawSurvivalIntegral eps0 suf' t) ≤ Z (n - r - 3) t := fun t ht ↦ by
        rw [Z_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun suf' _ _ ↦
          (intervalIntegrable_and_nonneg_sawSurvivalIntegral eps0_nonneg suf').2 t ht
      have hlin :
          (∑ suf' ∈ F, (lightningOp eps0)^[r] (uturnOp eps0 (sawSurvivalIntegral eps0 suf')) x) =
          (lightningOp eps0)^[r]
            (uturnOp eps0 (fun t ↦ ∑ suf' ∈ F, sawSurvivalIntegral eps0 suf' t)) x := by
        induction F using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have hfn0 : (fun _ : ℝ ↦ (0 : ℝ)) = (0 : ℝ → ℝ) := rfl
          rw [hfn0]
          have hut0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, uturnOp eps0 (0 : ℝ → ℝ) t = 0 := fun t ht ↦ by
            rw [uturnOp_def]
            have hc0 : Set.EqOn (cutStepOp eps0 (t + eps0) (0 : ℝ → ℝ)) (0 : ℝ → ℝ) (Set.Icc 0 1) :=
              fun _ _ ↦ by simp [cutStepOp_def]
            have hl0 : Set.EqOn (lightningOp eps0 (cutStepOp eps0 (t + eps0) (0 : ℝ → ℝ)))
                (0 : ℝ → ℝ) (Set.Icc 0 1) := fun s hs ↦ by
              rw [lightningOp_congr_Icc eps0_nonneg hs hc0]
              exact lightningOp_zero eps0 s
            rw [lightningOp_congr_Icc eps0_nonneg ht hl0]
            exact lightningOp_zero eps0 t
          have hiter0 : ∀ m : ℕ, ∀ y ∈ Set.Icc (0 : ℝ) 1,
              (lightningOp eps0)^[m] (uturnOp eps0 (0 : ℝ → ℝ)) y = 0 := by
            intro m; induction m with
            | zero => exact hut0
            | succ m ihm =>
              intro y hy
              rw [Function.iterate_succ_apply', lightningOp_congr_Icc eps0_nonneg hy ihm]
              exact lightningOp_zero eps0 y
          exact (hiter0 r x hx).symm
        | @insert s' F' hs' ihF =>
          rw [Finset.sum_insert hs', ihF]
          simp_rw [Finset.sum_insert hs']
          have hint_s' := (intervalIntegrable_and_nonneg_sawSurvivalIntegral eps0_nonneg s').1
          have hint_F' :
              IntervalIntegrable (fun t ↦ ∑ u ∈ F', sawSurvivalIntegral eps0 u t) volume 0 1 := by
            have h1 := IntervalIntegrable.sum F' fun u _ ↦
              (intervalIntegrable_and_nonneg_sawSurvivalIntegral eps0_nonneg u).1
            rwa [show (∑ u ∈ F', sawSurvivalIntegral eps0 u) =
              (fun t ↦ ∑ u ∈ F', sawSurvivalIntegral eps0 u t) by
                ext t; exact Finset.sum_apply t F' _] at h1
          have hadd_ut : Set.EqOn
              (uturnOp eps0
                (fun t ↦ sawSurvivalIntegral eps0 s' t + ∑ u ∈ F', sawSurvivalIntegral eps0 u t))
              (fun t ↦ uturnOp eps0 (sawSurvivalIntegral eps0 s') t +
                uturnOp eps0 (fun t ↦ ∑ u ∈ F', sawSurvivalIntegral eps0 u t) t) (Set.Icc 0 1) :=
            fun t ht ↦ uturnOp_add eps0_nonneg hint_s' hint_F' ht
          have hcongr_iter : ∀ (m : ℕ) (f g : ℝ → ℝ), Set.EqOn f g (Set.Icc 0 1) →
              ∀ y ∈ Set.Icc (0 : ℝ) 1, (lightningOp eps0)^[m] f y = (lightningOp eps0)^[m] g y := by
            intro m; induction m with
            | zero => exact fun _ _ hfg y hy ↦ hfg hy
            | succ m ihm =>
              intro f g hfg y hy
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              exact lightningOp_congr_Icc eps0_nonneg hy fun z hz ↦ ihm f g hfg z hz
          rw [hcongr_iter r _ _ hadd_ut x hx,
            lightningOp_iterate_add eps0_nonneg
              (intervalIntegrable_uturnOp eps0_nonneg hint_s')
              (intervalIntegrable_uturnOp eps0_nonneg hint_F') r x hx]
      rw [hsum_eq, hlin]
      have hint_F :
          IntervalIntegrable (fun t ↦ ∑ u ∈ F, sawSurvivalIntegral eps0 u t) volume 0 1 := by
        have h1 := IntervalIntegrable.sum F fun u _ ↦
          (intervalIntegrable_and_nonneg_sawSurvivalIntegral eps0_nonneg u).1
        rwa [show (∑ u ∈ F, sawSurvivalIntegral eps0 u) =
          (fun t ↦ ∑ u ∈ F, sawSurvivalIntegral eps0 u t) by
            ext t; exact Finset.sum_apply t F _] at h1
      exact lightningOp_iterate_mono eps0_nonneg
        (intervalIntegrable_uturnOp eps0_nonneg hint_F)
        (intervalIntegrable_uturnOp eps0_nonneg (intervalIntegrable_Z (n - r - 3)))
        (fun t ht ↦
          uturnOp_mono eps0_nonneg hint_F (intervalIntegrable_Z (n - r - 3)) hsum_F_le ht)
        r x hx
    calc ∑ s ∈ stateQTrip (r + 1),
          ∑ ds ∈ S_U.filter (fun ds ↦ prefixOf ds = ⟨r, s⟩), sawSurvivalIntegral eps0 ds x
        ≤ ∑ _ ∈ stateQTrip (r + 1),
            (lightningOp eps0)^[r] (uturnOp eps0 (Z (n - r - 3))) x :=
          Finset.sum_le_sum hfiber_le
      _ = ((stateQTrip (r + 1)).card : ℝ) *
            ((lightningOp eps0)^[r] (uturnOp eps0 (Z (n - r - 3))) x) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (uCount r : ℝ) * ((lightningOp eps0)^[r] (uturnOp eps0 (Z (n - r - 3))) x) := by
          rw [(card_stateSTrip_and_stateQTrip (r + 1)).2, qSeq_succ, uCount_def]
  rw [hZ_split]
  exact add_le_add hnoU_bound hU_bound

private theorem exists_Z_exponential_decay :
    ∃ C > 0, ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, Z n x ≤ C * (997 / 1000 : ℝ) ^ n :=
  renewal_exponential_decay_at_eps0 Z intervalIntegrable_Z
    (fun _ hx ↦ Z_base_bounds hx) (fun _ hn _ hx ↦ Z_renewal_ineq hn hx)

/-! ### 4. Shortest-Path Reduction and Weak Percolation Extinction (Theorem 3.1) -/

private lemma chain_to_walkVertices {ω : EdgeConfig} :
    ∀ {p : List Vertex} {v : Vertex}, p.IsChain (toDigraph ω).Adj → p.head? = some v →
      ∃ ds : List (Fin 4), ds.length + 1 = p.length ∧ walkVertices v ds = p
  | [], _, _, hhead => by simp at hhead
  | [u], v, _, hhead => by
    have huv : u = v := by simpa using hhead
    exact ⟨[], rfl, by simp [huv]⟩
  | u :: w :: rest, v, hchain, hhead => by
    have huv : u = v := by simpa using hhead
    obtain ⟨huw, hrest⟩ := List.isChain_cons_cons.mp hchain
    obtain ⟨d, hd⟩ := (baseGraph_adj_iff_exists_dir u w).mp huw.1
    obtain ⟨ds, hlen, hwalk⟩ := chain_to_walkVertices hrest rfl
    refine ⟨d :: ds, by simp [hlen], ?_⟩
    subst huv
    simp only [walkVertices_cons, ← hd, hwalk]

private lemma isChain_tail {α : Type*} {r : α → α → Prop} :
    ∀ {xs : List α}, xs.IsChain r → xs.tail.IsChain r
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_nil
  | _ :: _ :: _, h => (List.isChain_cons_cons.mp h).2

private lemma isChain_drop {α : Type*} {r : α → α → Prop} :
    ∀ (k : ℕ) {xs : List α}, xs.IsChain r → (xs.drop k).IsChain r
  | 0, _, h => h
  | _ + 1, [], _ => List.isChain_nil
  | k + 1, _ :: _xs, h => isChain_drop k (isChain_tail h)

private lemma getLast?_drop_of_lt {α : Type*} :
    ∀ (p : List α) (k : ℕ), k < p.length → (p.drop k).getLast? = p.getLast?
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => by
    simp only [List.drop_succ_cons]
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      rw [getLast?_drop_of_lt (y :: ys) k (by simp only [List.length_cons] at hk ⊢; omega),
        List.getLast?_cons_cons]

private lemma chain_drop_detour {α : Type*} {r : α → α → Prop} :
    ∀ (p : List α) (i j : ℕ) (hij : i < j) (hj : j < p.length),
      p.IsChain r → r (p[i]'(by omega)) (p[j]'hj) →
        (p.take (i + 1) ++ p.drop j).IsChain r := by
  intro p
  induction p with
  | nil => intro _ _ _ hj; simp at hj
  | cons x xs ih =>
    intro i j hij hj hchain hrel
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ k =>
        simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.singleton_append]
        cases hdrop : xs.drop k with
        | nil => exact List.isChain_singleton x
        | cons y ys =>
          have hy_eq : xs[k]'(by simp at hj; omega) = y := by
            have h : (xs.drop k)[0]'(by rw [hdrop]; simp) = xs[k + 0]'(by simp at hj; omega) :=
              List.getElem_drop
            simp [hdrop] at h; exact h.symm
          rw [List.isChain_cons_cons]
          refine ⟨by simpa [hy_eq] using hrel, ?_⟩
          have hch_drop : (xs.drop k).IsChain r := isChain_drop k (isChain_tail hchain)
          rwa [hdrop] at hch_drop
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        have hih := ih i' j' (by omega) (by simp at hj; omega) (isChain_tail hchain) hrel
        cases htake : xs.take (i' + 1) with
        | nil =>
          have hlen0 : (xs.take (i' + 1)).length = 0 := by rw [htake]; rfl
          simp only [List.length_take] at hlen0; simp at hj; omega
        | cons y ys =>
          have hy_eq : xs[0]'(by simp at hj; omega) = y := by
            have h : (xs.take (i' + 1))[0]'(by rw [htake]; simp) = xs[0]'(by simp at hj; omega) :=
              List.getElem_take
            simp [htake] at h; exact h.symm
          rw [htake] at hih
          rw [List.cons_append, List.isChain_cons]
          refine ⟨?_, hih⟩
          intro z hz
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          subst hz
          cases hxs : xs with
          | nil => simp [hxs] at htake
          | cons w ws =>
            simp only [hxs] at hy_eq hchain
            exact hy_eq ▸ (List.isChain_cons_cons.mp hchain).1

private lemma exists_shorter_chain_of_detour {ω : EdgeConfig} {p : List Vertex} {a b : Vertex}
    (hp_chain : p.IsChain (toDigraph ω).Adj) (hp_head : p.head? = some a)
    (hp_last : p.getLast? = some b) {i j : ℕ} (hij : i + 1 < j) (hj : j < p.length)
    (hrel : (toDigraph ω).Adj (p[i]'(by omega)) (p[j]'hj)) :
    ∃ q : List Vertex, q.length < p.length ∧ q.IsChain (toDigraph ω).Adj ∧
      q.head? = some a ∧ q.getLast? = some b := by
  let q := p.take (i + 1) ++ p.drop j
  have hq_len : q.length < p.length := by
    have hi1 : i + 1 ≤ p.length := by omega
    have hlt : i + 1 + (p.length - j) < p.length := by
      have h1 : i + 1 + (p.length - j) < j + (p.length - j) :=
        Nat.add_lt_add_right hij (p.length - j)
      rwa [Nat.add_comm j (p.length - j), Nat.sub_add_cancel (by omega)] at h1
    simpa [q, List.length_append, List.length_take, List.length_drop, min_eq_left hi1] using hlt
  have hq_head : q.head? = some a := by
    cases p with
    | nil => simp at hp_head
    | cons x xs =>
      simp only [q, List.take_succ_cons, List.cons_append, List.head?_cons] at hp_head ⊢
      exact hp_head
  have hq_last : q.getLast? = some b := by
    have hdrop_ne : p.drop j ≠ [] := by
      intro h; have := List.length_eq_zero_iff.mpr h; simp at this; omega
    rw [List.getLast?_append_of_ne_nil _ hdrop_ne, getLast?_drop_of_lt p j hj]
    exact hp_last
  exact ⟨q, hq_len, chain_drop_detour p i j (by omega) hj hp_chain hrel, hq_head, hq_last⟩

private lemma shortest_path_to_nonShortcutting_saw {ε : ℝ} {φ : VertexConfig} {b : Vertex}
    (hreach : Reaches (edgeMap ε φ) 0 b) {L : ℕ} (hL1 : 1 ≤ L)
    (hLb : (L : ℤ) ≤ ∑ i : Fin 2, |b i|) :
    ∃ (n : ℕ) (k : Fin 4) (ds' : List (Fin 4)),
      L ≤ n ∧ ds' ∈ validSAWs 0 n ∧
        ApproxNonShortcuttingFrom ε (fun v ↦ φ (rotVec^[k.1] v)) 0 ds' := by
  classical
  have hex : ∃ m : ℕ, ∃ p : List Vertex,
      p.length = m ∧ p.IsChain (toDigraph (edgeMap ε φ)).Adj ∧
        p.head? = some 0 ∧ p.getLast? = some b := by
    obtain ⟨p, hp, hhead, hlast⟩ := (reaches_iff_exists_isSimpleDirPath (edgeMap ε φ) 0 b).mp hreach
    exact ⟨p.length, p, rfl, hp.2, hhead, hlast⟩
  obtain ⟨p, hp_len, hp_chain, hp_head, hp_last⟩ := Nat.find_spec hex
  have hp_min : ∀ q : List Vertex, q.IsChain (toDigraph (edgeMap ε φ)).Adj →
      q.head? = some 0 → q.getLast? = some b → p.length ≤ q.length := fun q hqc hqh hql ↦ by
    rw [hp_len]; exact Nat.find_min' hex ⟨q, rfl, hqc, hqh, hql⟩
  have hp_nodup : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exfalso
      have hj1 : j.1 + 1 < p.length := by
        by_contra hge
        have hj_last : j.1 = p.length - 1 := by omega
        have hpne : p ≠ [] := by intro h; simp [h] at hp_head
        have hp_last_val : p[p.length - 1]'(by omega) = b := by
          rw [← List.getLast_eq_getElem hpne, ← Option.some_inj,
            ← List.getLast?_eq_some_getLast hpne, hp_last]
        have hi_eq_b : p[i.1]'i.2 = b := hij.trans (by simp [hj_last, hp_last_val])
        let q := p.take (i.1 + 1)
        have hq_len : q.length < p.length := by
          simp [q, List.length_take]; omega
        have hq_head : q.head? = some 0 := by
          cases p with
          | nil => simp at hp_head
          | cons _ _ =>
            simp only [q, List.take_succ_cons, List.head?_cons] at hp_head ⊢
            exact hp_head
        have hq_last : q.getLast? = some b := by
          rw [show q = p.take i.1 ++ [p[i.1]'i.2] from (List.take_concat_get' p i.1 i.2).symm,
            List.getLast?_concat, hi_eq_b]
        exact Nat.lt_irrefl _ ((hp_min q (hp_chain.take _) hq_head hq_last).trans_lt hq_len)
      have hrel : (toDigraph (edgeMap ε φ)).Adj (p[i.1]'i.2) (p[j.1 + 1]'hj1) := by
        have hij' : p[i.1]'i.2 = p[j.1]'j.2 := hij
        rw [hij']
        exact List.isChain_iff_getElem.mp hp_chain j.1 (by omega)
      obtain ⟨q, hq_len, hqc, hqh, hql⟩ :=
        exists_shorter_chain_of_detour hp_chain hp_head hp_last (by omega) hj1 hrel
      exact Nat.lt_irrefl _ ((hp_min q hqc hqh hql).trans_lt hq_len)
    · exact Fin.ext heq
    · exfalso
      have hi1 : i.1 + 1 < p.length := by
        by_contra hge
        have hi_last : i.1 = p.length - 1 := by omega
        have hpne : p ≠ [] := by intro h; simp [h] at hp_head
        have hp_last_val : p[p.length - 1]'(by omega) = b := by
          rw [← List.getLast_eq_getElem hpne, ← Option.some_inj,
            ← List.getLast?_eq_some_getLast hpne, hp_last]
        have hj_eq_b : p[j.1]'j.2 = b := hij.symm.trans (by simp [hi_last, hp_last_val])
        let q := p.take (j.1 + 1)
        have hq_len : q.length < p.length := by
          simp [q, List.length_take]; omega
        have hq_head : q.head? = some 0 := by
          cases p with
          | nil => simp at hp_head
          | cons _ _ =>
            simp only [q, List.take_succ_cons, List.head?_cons] at hp_head ⊢
            exact hp_head
        have hq_last : q.getLast? = some b := by
          rw [show q = p.take j.1 ++ [p[j.1]'j.2] from (List.take_concat_get' p j.1 j.2).symm,
            List.getLast?_concat, hj_eq_b]
        exact Nat.lt_irrefl _ ((hp_min q (hp_chain.take _) hq_head hq_last).trans_lt hq_len)
      have hrel : (toDigraph (edgeMap ε φ)).Adj (p[j.1]'j.2) (p[i.1 + 1]'hi1) := by
        have hij' : p[j.1]'j.2 = p[i.1]'i.2 := hij.symm
        rw [hij']
        exact List.isChain_iff_getElem.mp hp_chain i.1 (by omega)
      obtain ⟨q, hq_len, hqc, hqh, hql⟩ :=
        exists_shorter_chain_of_detour hp_chain hp_head hp_last (by omega) hi1 hrel
      exact Nat.lt_irrefl _ ((hp_min q hqc hqh hql).trans_lt hq_len)
  obtain ⟨ds, hds_len, hwalk⟩ := chain_to_walkVertices hp_chain hp_head
  have hwalk_chain : (walkVertices 0 ds).IsChain (toDigraph (edgeMap ε φ)).Adj := by
    rwa [hwalk]
  have hL_le_ds : L ≤ ds.length := by
    have hpne : p ≠ [] := by intro h; simp [h] at hp_head
    have hgl : p.getLast hpne = b := by
      rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hpne, hp_last]
    have hnorm := walkVertices_getLast_l1Norm_le 0 ds
    have hwalk_gl : (walkVertices 0 ds).getLast
        (by intro h; cases ds <;> simp at h) = p.getLast hpne := by
      simp only [hwalk]
    rw [hwalk_gl, hgl] at hnorm
    have h0 : ∑ i : Fin 2, |(0 : Vertex) i| = 0 := by simp
    rw [h0, zero_add] at hnorm
    exact Int.ofNat_le.mp (hLb.trans hnorm)
  have hns : IsNonShortcuttingFrom ε φ 0 ds := by
    have haux : ∀ (m : ℕ) (v : Vertex) (qs : List (Fin 4)), qs.length ≤ m →
        (walkVertices v qs).IsChain (toDigraph (edgeMap ε φ)).Adj →
        (∀ r (hr : r + 2 < qs.length), qs[r + 2] = oppDir qs[r] →
          (φ ((walkVertices v qs)[r]'(by simp; omega)) : ℝ) + ε ≤
            (φ ((walkVertices v qs)[r + 3]'(by simp; omega)) : ℝ)) →
        IsNonShortcuttingFrom ε φ v qs := by
      intro m
      induction m with
      | zero =>
        intro v qs hlen _ _
        cases qs with
        | nil => trivial
        | cons _ _ => simp at hlen
      | succ m ihm =>
        intro v qs hlen hch hut
        cases qs with
        | nil => trivial
        | cons d₀ rest =>
          have hstep0 : (φ (v + stepVec d₀) : ℝ) < (φ v : ℝ) + ε := by
            have hadj : (toDigraph (edgeMap ε φ)).Adj v (v + stepVec d₀) := by
              cases rest with
              | nil => exact (List.isChain_cons_cons.mp hch).1
              | cons d₁ rest₂ => exact (List.isChain_cons_cons.mp hch).1
            exact (edgeMap_apply_eq_true ε φ _).mp hadj.2
          refine ⟨hstep0, ?_, ?_⟩
          · cases rest with
            | nil => trivial
            | cons d₁ rest₂ =>
              cases rest₂ with
              | nil => trivial
              | cons d₂ rest₃ =>
                by_cases hd : d₂ = oppDir d₀
                · simp only [hd, ↓reduceIte]
                  have h0 := hut 0 (by simp) (by simp [hd])
                  simp only [walkVertices_cons, List.getElem_cons_zero,
                    List.getElem_cons_succ] at h0
                  have h0_zero :
                      (walkVertices (v + stepVec d₀ + stepVec d₁ + stepVec d₂) rest₃)[0]'(by simp) =
                        v + stepVec d₀ + stepVec d₁ + stepVec d₂ := by
                    cases rest₃ <;> rfl
                  rw [h0_zero] at h0
                  exact hd ▸ h0
                · simp only [hd, ↓reduceIte]
          · exact ihm (v + stepVec d₀) rest (by simp at hlen; omega) (isChain_tail hch)
              fun r hr heq ↦ hut (r + 1) (by simp at hr ⊢; omega) (by simpa using heq)
    refine haux ds.length 0 ds le_rfl hwalk_chain fun r hr heq ↦ ?_
    by_contra hlt_short
    push Not at hlt_short
    let vr := (walkVertices 0 ds)[r]'(by simp; omega)
    let vr3 := (walkVertices 0 ds)[r + 3]'(by simp; omega)
    have hadj_base : baseGraph.Adj vr vr3 := by
      have hstep1 := walkVertices_getElem_step 0 ds r (by omega)
      have hstep2 := walkVertices_getElem_step 0 ds (r + 1) (by omega)
      have hstep3 := walkVertices_getElem_step 0 ds (r + 2) hr
      have hvr3_eq : vr3 = vr + stepVec (ds[r + 1]'(by omega)) := by
        dsimp [vr, vr3]; rw [hstep3, hstep2, hstep1, heq, stepVec_oppDir]; abel
      rw [hvr3_eq]
      exact adj_add_stepVec vr (ds[r + 1]'(by omega))
    have hadj_open : (toDigraph (edgeMap ε φ)).Adj vr vr3 :=
      ⟨hadj_base, (edgeMap_apply_eq_true ε φ ⟨(vr, vr3), hadj_base⟩).mpr hlt_short⟩
    have hadj_p : (toDigraph (edgeMap ε φ)).Adj (p[r]'(by omega)) (p[r + 3]'(by omega)) := by
      simpa [vr, vr3, hwalk] using hadj_open
    obtain ⟨q, hq_len, hqc, hqh, hql⟩ :=
      exists_shorter_chain_of_detour hp_chain hp_head hp_last (by omega) (by omega) hadj_p
    exact Nat.lt_irrefl _ ((hp_min q hqc hqh hql).trans_lt hq_len)
  cases ds with
  | nil => simp at hL_le_ds; omega
  | cons d₀ rest =>
    obtain ⟨k0, hk0⟩ := exists_rotDir_iterate_eq d₀
    let ds' := (d₀ :: rest).map (rotDir^[k0.1])
    let kInv : Fin 4 := ⟨(4 - k0.1) % 4, Nat.mod_lt _ (by decide)⟩
    have hds'_saw : ds' ∈ validSAWs 0 (d₀ :: rest).length := by
      rw [mem_validSAWs_iff]
      refine ⟨by simp [ds'], ?_⟩
      have hnd0 : (walkVertices 0 (d₀ :: rest)).Nodup := by rwa [hwalk]
      have hsaw0 : IsValidSAW d₀ (d₀ :: rest) :=
        ⟨hnd0, noBacktrackFrom_of_nodup hnd0⟩
      have hsaw' := (isValidSAW_map_rotDir k0.1 d₀ (d₀ :: rest)).mpr hsaw0
      rw [hk0] at hsaw'
      exact hsaw'
    have happrox0 : ApproxNonShortcuttingFrom ε φ 0 (d₀ :: rest) :=
      approxNonShortcuttingFrom_of_isNonShortcuttingFrom ε φ hns
    have happrox' : ApproxNonShortcuttingFrom ε (fun v ↦ φ (rotVec^[kInv.1] v)) 0 ds' := by
      rw [approxNonShortcuttingFrom_rotVec ε φ kInv.1 0 ds',
        rotVec_iterate_zero, List.map_map]
      have hmap_id : ((rotDir^[kInv.1]) ∘ (rotDir^[k0.1])) = id := by
        funext d
        simp only [Function.comp_apply, id_eq, ← Function.iterate_add_apply]
        dsimp [kInv]; fin_cases k0 <;> simp [rotDir_iterate_four]
      have hφ_id : (fun u ↦ φ (rotVec^[kInv.1] (rotVec^[k0.1] u))) = φ := by
        funext u
        simp only [← Function.iterate_add_apply]
        dsimp [kInv]; fin_cases k0 <;> simp [rotVec_iterate_four]
      rw [hmap_id, List.map_id]
      exact happrox0
    exact ⟨(d₀ :: rest).length, kInv, ds', hL_le_ds, hds'_saw, happrox'⟩

private lemma weakPercEvent_subset_union_approxNonShortcutting {L : ℕ} (hL1 : 1 ≤ L) :
    (edgeMap eps0) ⁻¹' weakPercEvent 0 ⊆
      ⋃ (m : ℕ) (k : Fin 4) (ds' ∈ validSAWs 0 (L + m)),
        {φ : VertexConfig |
          ApproxNonShortcuttingFrom eps0 (fun v ↦ φ (rotVec^[k.1] v)) 0 ds'} := by
  intro φ hφ
  rw [Set.mem_preimage, mem_weakPercEvent] at hφ
  let coordRange : Finset ℤ :=
    (Finset.range (2 * L + 1)).image (fun k : ℕ ↦ (k : ℤ) - (L : ℤ))
  let ball : Finset Vertex :=
    (coordRange ×ˢ coordRange).image (fun p ↦ ![p.1, p.2])
  have hex_b : ∃ b ∈ outSet (edgeMap eps0 φ) 0, (L : ℤ) ≤ ∑ i : Fin 2, |b i| := by
    by_contra! hall
    have hmem_range : ∀ z : ℤ, |z| < (L : ℤ) → z ∈ coordRange := by
      intro z hz
      rw [Finset.mem_image]
      have h0 : 0 ≤ |z| := abs_nonneg z
      rcases abs_cases z with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
      · refine ⟨(z + (L : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩; omega
      · refine ⟨(z + (L : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩; omega
    have hsub : outSet (edgeMap eps0 φ) 0 ⊆ (ball : Set Vertex) := by
      intro b hb
      have hlt := hall b hb
      rw [Fin.sum_univ_two] at hlt
      have h0 : 0 ≤ |b 0| := abs_nonneg _
      have h1 : 0 ≤ |b 1| := abs_nonneg _
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨(b 0, b 1), Finset.mem_product.mpr
        ⟨hmem_range (b 0) (by omega), hmem_range (b 1) (by omega)⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    exact hφ (ball.finite_toSet.subset hsub)
  obtain ⟨b, hb_out, hLb⟩ := hex_b
  obtain ⟨n, k, ds', hLn, hds', happrox⟩ :=
    shortest_path_to_nonShortcutting_saw hb_out hL1 hLb
  obtain ⟨m, rfl⟩ : ∃ m, n = L + m := ⟨n - L, by omega⟩
  exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨k,
    Set.mem_iUnion₂.mpr ⟨ds', hds', happrox⟩⟩⟩

/-- **Theorem 3.1 (critical threshold bound)**: at $\epsilon_0 = 1481 / 10000$, weak percolation
from the origin occurs with probability zero. -/
theorem lightningMeasure_eps0_weakPercEvent :
    lightningMeasure eps0 (weakPercEvent 0) = 0 := by
  obtain ⟨C, hC_pos, hZ_dec⟩ := exists_Z_exponential_decay
  let r : ℝ := 997 / 1000
  have hr_nonneg : 0 ≤ r := by norm_num [r]
  have hr_lt_one : r < 1 := by norm_num [r]
  have hbound_L : ∀ L : ℕ, 1 ≤ L →
      lightningMeasure eps0 (weakPercEvent 0) ≤
        ENNReal.ofReal (4 * C * r ^ L / (1 - r)) := by
    intro L hL1
    rw [lightningMeasure_def, Measure.map_apply (measurable_edgeMap eps0)
      (measurableSet_weakPercEvent 0)]
    refine (measure_mono (weakPercEvent_subset_union_approxNonShortcutting hL1)).trans ?_
    calc vertexMeasure (⋃ (m : ℕ) (k : Fin 4) (ds' ∈ validSAWs 0 (L + m)),
            {φ : VertexConfig |
              ApproxNonShortcuttingFrom eps0 (fun v ↦ φ (rotVec^[k.1] v)) 0 ds'})
        ≤ ∑' (m : ℕ), vertexMeasure (⋃ (k : Fin 4) (ds' ∈ validSAWs 0 (L + m)),
            {φ : VertexConfig |
              ApproxNonShortcuttingFrom eps0 (fun v ↦ φ (rotVec^[k.1] v)) 0 ds'}) :=
          measure_iUnion_le _
      _ ≤ ∑' (m : ℕ), ENNReal.ofReal (4 * C * r ^ (L + m)) := by
          refine tsum_le_tsum fun m ↦ ?_
          calc vertexMeasure (⋃ (k : Fin 4) (ds' ∈ validSAWs 0 (L + m)),
                {φ : VertexConfig |
                  ApproxNonShortcuttingFrom eps0 (fun v ↦ φ (rotVec^[k.1] v)) 0 ds'})
              ≤ ∑ k : Fin 4, vertexMeasure (⋃ ds' ∈ validSAWs 0 (L + m),
                  {φ : VertexConfig |
                    ApproxNonShortcuttingFrom eps0 (fun v ↦ φ (rotVec^[k.1] v)) 0 ds'}) :=
                measure_iUnion_fintype_le (μ := vertexMeasure) _
            _ ≤ ∑ k : Fin 4, ∑ ds' ∈ validSAWs 0 (L + m),
                  vertexMeasure {φ : VertexConfig |
                    ApproxNonShortcuttingFrom eps0 (fun v ↦ φ (rotVec^[k.1] v)) 0 ds'} :=
                Finset.sum_le_sum fun _ _ ↦ measure_biUnion_finset_le _ _
            _ ≤ ∑ _ : Fin 4, ∑ ds' ∈ validSAWs 0 (L + m),
                  ENNReal.ofReal (∫ x₀ in (0 : ℝ)..1, sawSurvivalIntegral eps0 ds' x₀) :=
                Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun ds' hds' ↦
                  vertexMeasure_approxNonShortcutting_rot_le eps0_nonneg
                    ((mem_validSAWs_iff 0 (L + m) ds').mp hds').2.1 k.1
            _ = ∑ _ : Fin 4, ENNReal.ofReal (∫ x₀ in (0 : ℝ)..1, Z (L + m) x₀) := by
                refine Finset.sum_congr rfl fun _ _ ↦ ?_
                have hnonneg : ∀ ds' ∈ validSAWs 0 (L + m),
                    0 ≤ ∫ x₀ in (0 : ℝ)..1, sawSurvivalIntegral eps0 ds' x₀ := fun ds' _ ↦
                  intervalIntegral.integral_nonneg zero_le_one fun x₀ hx₀ ↦
                    (intervalIntegrable_and_nonneg_sawSurvivalIntegral eps0_nonneg ds').2 x₀ hx₀
                rw [← ENNReal.ofReal_sum_of_nonneg hnonneg,
                  ← intervalIntegral.integral_finsetSum fun ds' _ ↦
                    (intervalIntegrable_and_nonneg_sawSurvivalIntegral eps0_nonneg ds').1]
                rfl
            _ ≤ ∑ _ : Fin 4, ENNReal.ofReal (C * r ^ (L + m)) := by
                refine Finset.sum_le_sum fun _ _ ↦ ENNReal.ofReal_le_ofReal ?_
                calc ∫ x₀ in (0 : ℝ)..1, Z (L + m) x₀
                    ≤ ∫ _ in (0 : ℝ)..1, C * r ^ (L + m) :=
                      intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_Z _)
                        intervalIntegrable_const fun x₀ hx₀ ↦ hZ_dec (L + m) x₀ hx₀
                  _ = C * r ^ (L + m) := by simp
            _ = ENNReal.ofReal (4 * C * r ^ (L + m)) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                  ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
                ring_nf
      _ = ENNReal.ofReal (4 * C * r ^ L / (1 - r)) := by
          have hsummable : Summable (fun m : ℕ ↦ 4 * C * r ^ (L + m)) := by
            have h1 : (fun m : ℕ ↦ 4 * C * r ^ (L + m)) = fun m ↦ (4 * C * r ^ L) * r ^ m := by
              ext m; rw [pow_add]; ring
            rw [h1]
            exact (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsummable]
          congr 1
          have h1 : (fun m : ℕ ↦ 4 * C * r ^ (L + m)) = fun m ↦ (4 * C * r ^ L) * r ^ m := by
            ext m; rw [pow_add]; ring
          rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one, div_eq_mul_inv]
  have htend : Filter.Tendsto (fun L : ℕ ↦ ENNReal.ofReal (4 * C * r ^ L / (1 - r)))
      Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.continuous_ofReal.tendsto 0 |>.comp ?_
    have h0 : (0 : ℝ) = 4 * C * 0 / (1 - r) := by ring
    rw [h0]
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).const_mul
      (4 * C)).div_const _
  have hle0 : lightningMeasure eps0 (weakPercEvent 0) ≤ 0 :=
    ge_of_tendsto' htend fun L ↦ by
      rcases eq_or_ne L 0 with rfl | hL0
      · have h0 : lightningMeasure eps0 (weakPercEvent 0) ≤
            ENNReal.ofReal (4 * C * r ^ 1 / (1 - r)) := hbound_L 1 le_rfl
        refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
        have h1mr : 0 < 1 - r := by linarith
        refine div_le_div_of_nonneg_right ?_ h1mr.le
        have hr1 : r ^ 1 ≤ r ^ 0 := pow_le_pow_of_le_one hr_nonneg hr_lt_one.le (by omega)
        nlinarith
      · exact hbound_L L (Nat.one_le_iff_ne_zero.mpr hL0)
  exact le_antisymm hle0 bot_le

/-- **Theorem 3.1**: for every $\epsilon \le 1481 / 10000$, the weak percolation event
$\{0 \to \infty\}$ has `lightningMeasure ε` probability zero. -/
theorem lightningMeasure_weakPercEvent_eq_zero_of_le {ε : ℝ} (hε : ε ≤ 1481 / 10000) :
    lightningMeasure ε (weakPercEvent 0) = 0 :=
  le_antisymm ((weakPercProb_mono (by rwa [← eps0_def] at hε)).trans_eq
    lightningMeasure_eps0_weakPercEvent) bot_le

/-- **Theorem 3.1 (real-valued probability)**: for every $\epsilon \le 1481 / 10000$,
`(lightningMeasure ε).real (weakPercEvent 0) = 0`. -/
theorem lightningMeasure_real_weakPercEvent_eq_zero_of_le {ε : ℝ} (hε : ε ≤ 1481 / 10000) :
    (lightningMeasure ε).real (weakPercEvent 0) = 0 := by
  simp [Measure.real, lightningMeasure_weakPercEvent_eq_zero_of_le hε]

/-- **Zero-threshold extinction ($\epsilon = 0$)**: when $\epsilon = 0$, weak percolation from the
origin occurs with probability zero. -/
theorem lightningMeasure_zero_weakPercEvent :
    lightningMeasure 0 (weakPercEvent 0) = 0 :=
  lightningMeasure_weakPercEvent_eq_zero_of_le (by norm_num)

/-- **Zero-threshold extinction ($\epsilon = 0$, real-valued)**: when $\epsilon = 0$,
`(lightningMeasure 0).real (weakPercEvent 0) = 0`. -/
theorem lightningMeasure_real_zero_weakPercEvent :
    (lightningMeasure 0).real (weakPercEvent 0) = 0 :=
  lightningMeasure_real_weakPercEvent_eq_zero_of_le (by norm_num)

end Papers.arxiv_2101_09383
