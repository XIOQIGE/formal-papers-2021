module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. V. Yashina, A. G. Tatashev, M. J. Fomina, "Discrete two-countour system with one-directional
motion", arXiv:2104.09464, https://arxiv.org/abs/2104.09464. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2104_09464.Model

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Ring

/-!
# Discrete Two-Contour System: Fundamental Lemmas 1–4 and Checkpoint Reduction

This module formalizes Section 3 (`Lemmas 1–4`, lines 100–123) of M. V. Yashina, A. G. Tatashev,
and M. J. Fomina, *Discrete two-countour system with one-directional motion* (`arXiv:2104.09464`,
`archiv-OM-27_11_20.tex`), together with the exact free-motion
existence criterion and checkpoint reduction used throughout the regime classification.

## Main declarations

- `Papers.arxiv_2104_09464.checkpoint1`, `Papers.arxiv_2104_09464.checkpoint2`,
  `Papers.arxiv_2104_09464.checkpoint3`, `Papers.arxiv_2104_09464.checkpoint4`,
  `Papers.arxiv_2104_09464.IsCheckpoint`: the four canonical post-delay states
  $(l_1 + d, 0)$, $(0, l_2 + d)$, $(l_1, d)$, and $(d, l_2)$ in `ZMod n × ZMod n` (covering
  also $(l_1 + d - n, 0)$ and $(0, l_2 + d - n)$), with exact acceptability criteria
  (`isAcceptable_checkpoint1_iff`–`isAcceptable_checkpoint4_iff`).
- `Papers.arxiv_2104_09464.lemma1_not_isFreeMotion_of_add_gt`: **Lemma 1** — if $l_1 + l_2 > n$,
  no state is in free motion (nor enters free motion).
- `Papers.arxiv_2104_09464.exists_isFreeMotion_iff`: exact characterization showing an
  acceptable free-motion state exists if and only if $l_1 + l_2 \le n - 2d$ or $l_1 + l_2 \le 2d$.
- `Papers.arxiv_2104_09464.lemma2_speed_nonzero_or_collapse`: **Lemma 2** — on every limit
  cycle, either both average cluster speeds are nonzero or the system is in a state of collapse.
- `Papers.arxiv_2104_09464.lemma3_periodic_orbit_checkpoint`: **Lemma 3** — every limit cycle
  that is neither in free motion nor in collapse contains at least one checkpoint state.
- `Papers.arxiv_2104_09464.lemma4_exists_collapse_iff`: **Lemma 4** — an acceptable collapse
  state exists if and only if $l_1 > d$ and $l_2 > d$.
- `Papers.arxiv_2104_09464.classify_by_checkpoints`: reduction principle classifying every
  acceptable initial state via free motion, collapse, and the four checkpoint states.

## Source correspondence

- Lemma 1 (line 104): `lemma1_not_isFreeMotion_of_add_gt`, `lemma1_not_entersFreeMotion_of_add_gt`.
- Lemma 2 (line 108): `lemma2_totalMove_pos_of_not_isCollapse`, `lemma2_speed_nonzero_or_collapse`.
- Lemma 3 (line 113): `lemma3_periodic_orbit_checkpoint`, `lemma3_source_six_states`.
- Lemma 4 (line 117): `lemma4_exists_collapse_iff`, `isCollapse_dd`, `isCollapse_zero_zero`.

## Formalization Notes

None for Lemmas 1–4.
-/

public section

namespace Papers.arxiv_2104_09464

open Function

section Helpers

private lemma step_fst_of_delay' {n d l₁ l₂ : ℕ} {s : ZMod n × ZMod n} (h : Delay1 n d l₂ s) :
    (step n d l₁ l₂ s).1 = s.1 := by
  rw [step_fst]; split_ifs; rfl

private lemma step_fst_of_not_delay' {n d l₁ l₂ : ℕ} {s : ZMod n × ZMod n}
    (h : ¬Delay1 n d l₂ s) :
    (step n d l₁ l₂ s).1 = s.1 + 1 := by
  rw [step_fst]; split_ifs; rfl

private lemma step_snd_of_delay' {n d l₁ l₂ : ℕ} {s : ZMod n × ZMod n} (h : Delay2 n d l₁ s) :
    (step n d l₁ l₂ s).2 = s.2 := by
  rw [step_snd]; split_ifs; rfl

private lemma step_snd_of_not_delay' {n d l₁ l₂ : ℕ} {s : ZMod n × ZMod n}
    (h : ¬Delay2 n d l₁ s) :
    (step n d l₁ l₂ s).2 = s.2 + 1 := by
  rw [step_snd]; split_ifs; rfl

lemma limitTime_eq_zero_of_mem_periodicPts {n d l₁ l₂ : ℕ} [NeZero n] {s : ZMod n × ZMod n}
    (hs : s ∈ periodicPts (step n d l₁ l₂)) :
    limitTime n d l₁ l₂ s = 0 :=
  Nat.le_zero.mp (limitTime_min (by simpa using hs))

lemma limitPoint_eq_self_of_mem_periodicPts {n d l₁ l₂ : ℕ} [NeZero n] {s : ZMod n × ZMod n}
    (hs : s ∈ periodicPts (step n d l₁ l₂)) :
    limitPoint n d l₁ l₂ s = s := by
  rw [limitPoint_def, limitTime_eq_zero_of_mem_periodicPts hs, iterate_zero_apply]

lemma limitPeriod_eq_minimalPeriod_of_mem_periodicPts {n d l₁ l₂ : ℕ} [NeZero n]
    {s : ZMod n × ZMod n} (hs : s ∈ periodicPts (step n d l₁ l₂)) :
    limitPeriod n d l₁ l₂ s = minimalPeriod (step n d l₁ l₂) s := by
  rw [limitPeriod_def, limitPoint_eq_self_of_mem_periodicPts hs]

private lemma zmod_add_natCast_eq_zero_iff {n a j : ℕ} (hn : 0 < n) (ha : a < n) (hj : j < n) :
    ((a : ZMod n) + (j : ZMod n) = 0) ↔ a + j = n ∨ (a = 0 ∧ j = 0) := by
  have : NeZero n := ⟨by omega⟩
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · right; omega
    · have hk1 : k = 1 := by
        by_contra hne
        have hk2 : 2 ≤ k := by omega
        have hmul : 2 * n ≤ n * k := by
          rw [mul_comm n k]
          exact Nat.mul_le_mul_right n hk2
        have h2n : 2 * n ≤ a + j := hk ▸ hmul
        omega
      left; rw [hk1, mul_one] at hk; exact hk
  · rintro (hsum | ⟨rfl, rfl⟩)
    · exact ⟨1, by omega⟩
    · exact ⟨0, by simp⟩

private lemma zmod_add_natCast_eq_natCast_iff {n a d j : ℕ} (hn : 0 < n) (ha : a < n) (hd : d < n)
    (hj : j < n) :
    ((a : ZMod n) + (j : ZMod n) = (d : ZMod n)) ↔ a + j = d ∨ a + j = n + d := by
  have : NeZero n := ⟨by omega⟩
  rw [← Nat.cast_add]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hd] at hv
    rcases Nat.lt_or_ge (a + j) n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hv; exact Or.inl hv
    · have hsub : a + j - n < n := by omega
      have hmod : (a + j) % n = a + j - n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
      rw [hmod] at hv; exact Or.inr (by omega)
  · rintro (rfl | hsum)
    · rfl
    · rw [hsum, Nat.cast_add, ZMod.natCast_self, zero_add]

end Helpers

section Checkpoints

/-- Checkpoint state `(l₁ + d, 0)` on `ZMod n × ZMod n` (also representing `(l₁ + d - n, 0)` when
`l₁ + d ≥ n`). -/
@[expose] def checkpoint1 (n d l₁ : ℕ) : ZMod n × ZMod n :=
  (((l₁ + d : ℕ) : ZMod n), 0)

/-- Definitional unfolding of `checkpoint1`. -/
lemma checkpoint1_def (n d l₁ : ℕ) :
    checkpoint1 n d l₁ = (((l₁ + d : ℕ) : ZMod n), 0) :=
  rfl

/-- Checkpoint state `(0, l₂ + d)` on `ZMod n × ZMod n` (also representing `(0, l₂ + d - n)` when
`l₂ + d ≥ n`). -/
@[expose] def checkpoint2 (n d l₂ : ℕ) : ZMod n × ZMod n :=
  (0, ((l₂ + d : ℕ) : ZMod n))

/-- Definitional unfolding of `checkpoint2`. -/
lemma checkpoint2_def (n d l₂ : ℕ) :
    checkpoint2 n d l₂ = (0, ((l₂ + d : ℕ) : ZMod n)) :=
  rfl

/-- Checkpoint state `(l₁, d)` on `ZMod n × ZMod n`. -/
@[expose] def checkpoint3 (n d l₁ : ℕ) : ZMod n × ZMod n :=
  ((l₁ : ZMod n), (d : ZMod n))

/-- Definitional unfolding of `checkpoint3`. -/
lemma checkpoint3_def (n d l₁ : ℕ) :
    checkpoint3 n d l₁ = ((l₁ : ZMod n), (d : ZMod n)) :=
  rfl

/-- Checkpoint state `(d, l₂)` on `ZMod n × ZMod n`. -/
@[expose] def checkpoint4 (n d l₂ : ℕ) : ZMod n × ZMod n :=
  ((d : ZMod n), (l₂ : ZMod n))

/-- Definitional unfolding of `checkpoint4`. -/
lemma checkpoint4_def (n d l₂ : ℕ) :
    checkpoint4 n d l₂ = ((d : ZMod n), (l₂ : ZMod n)) :=
  rfl

/-- Predicate asserting that `s` is one of the four canonical post-delay checkpoint states. -/
def IsCheckpoint (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) : Prop :=
  s = checkpoint1 n d l₁ ∨ s = checkpoint2 n d l₂ ∨
    s = checkpoint3 n d l₁ ∨ s = checkpoint4 n d l₂

/-- Definitional unfolding of `IsCheckpoint`. -/
lemma isCheckpoint_def (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    IsCheckpoint n d l₁ l₂ s =
      (s = checkpoint1 n d l₁ ∨ s = checkpoint2 n d l₂ ∨
        s = checkpoint3 n d l₁ ∨ s = checkpoint4 n d l₂) := by
  rfl

/-- Simp characterization of `IsCheckpoint`. -/
@[simp, grind =]
lemma isCheckpoint_iff (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    IsCheckpoint n d l₁ l₂ s ↔
      s = checkpoint1 n d l₁ ∨ s = checkpoint2 n d l₂ ∨
        s = checkpoint3 n d l₁ ∨ s = checkpoint4 n d l₂ := by
  rfl

private lemma not_occupiesNode_self_of_lt {n b l : ℕ} (hl : l < n) :
    ¬occupiesNode n (b : ZMod n) l (b : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  rw [occupiesNode_iff_val_sub hl, sub_self, ZMod.val_zero]
  omega

private lemma val_natCast_add_of_lt {n d l : ℕ} (hd : d < n) (hl : l < n) :
    (((l + d : ℕ) : ZMod n)).val = if l + d < n then l + d else l + d - n := by
  have : NeZero n := ⟨by omega⟩
  rw [ZMod.val_natCast]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hge : n ≤ l + d := by omega
    have hsub : l + d - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]

private lemma val_zero_sub_natCast {n d : ℕ} (hd0 : 0 < d) (hd : d < n) :
    ((0 : ZMod n) - (d : ZMod n)).val = n - d := by
  rw [← Nat.cast_zero]
  exact val_sub_natCast_of_lt hd0 (by omega)

/-- Exact characterization of acceptability for `checkpoint1 = (l₁ + d, 0)`. -/
lemma isAcceptable_checkpoint1_iff {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁ : l₁ < n)
    (hl₂ : l₂ < n) :
    IsAcceptable n d l₁ l₂ (checkpoint1 n d l₁) ↔ l₁ + d ≤ n ∨ l₂ + d ≤ n := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  rw [isAcceptable_iff, checkpoint1]
  have h1 : occupiesNode n (((l₁ + d : ℕ) : ZMod n)) l₁ 0 ↔ n < l₁ + d := by
    rw [occupiesNode_iff_val_sub hl₁, sub_zero, val_natCast_add_of_lt hdn hl₁]
    split_ifs <;> omega
  have h2 : occupiesNode n 0 l₂ (d : ZMod n) ↔ n < l₂ + d := by
    rw [occupiesNode_iff_val_sub hl₂, val_zero_sub_natCast hd0 hdn]
    omega
  have h4 : ¬occupiesNode n 0 l₂ 0 := by
    rw [← Nat.cast_zero]
    exact not_occupiesNode_self_of_lt hl₂
  simp only [h1, h2, h4, and_false, not_false_eq_true, and_true]
  omega

/-- Checkpoint `(l₁ + d, 0)` is acceptable whenever `l₁ + d ≤ n` and `l₁, l₂ < n`. -/
lemma isAcceptable_checkpoint1 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁d : l₁ + d ≤ n) (hl₁ : l₁ < n) (hl₂ : l₂ < n) :
    IsAcceptable n d l₁ l₂ (checkpoint1 n d l₁) :=
  (isAcceptable_checkpoint1_iff hd0 hd hl₁ hl₂).mpr (Or.inl hl₁d)

/-- Checkpoint `(l₁ + d, 0)` is unacceptable whenever `n < l₁ + d` and `n < l₂ + d`. -/
lemma not_isAcceptable_checkpoint1 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁d : n < l₁ + d) (hl₂d : n < l₂ + d) (hl₁ : l₁ < n) (hl₂ : l₂ < n) :
    ¬IsAcceptable n d l₁ l₂ (checkpoint1 n d l₁) := by
  rw [isAcceptable_checkpoint1_iff hd0 hd hl₁ hl₂]
  omega

/-- Exact characterization of acceptability for `checkpoint2 = (0, l₂ + d)`. -/
lemma isAcceptable_checkpoint2_iff {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁ : l₁ < n)
    (hl₂ : l₂ < n) :
    IsAcceptable n d l₁ l₂ (checkpoint2 n d l₂) ↔ l₁ + d ≤ n ∨ l₂ + d ≤ n := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  rw [isAcceptable_iff, checkpoint2]
  have h1 : ¬occupiesNode n 0 l₁ 0 := by
    rw [← Nat.cast_zero]
    exact not_occupiesNode_self_of_lt hl₁
  have h3 : occupiesNode n 0 l₁ (d : ZMod n) ↔ n < l₁ + d := by
    rw [occupiesNode_iff_val_sub hl₁, val_zero_sub_natCast hd0 hdn]
    omega
  have h4 : occupiesNode n (((l₂ + d : ℕ) : ZMod n)) l₂ 0 ↔ n < l₂ + d := by
    rw [occupiesNode_iff_val_sub hl₂, sub_zero, val_natCast_add_of_lt hdn hl₂]
    split_ifs <;> omega
  simp only [h1, false_and, not_false_eq_true, true_and, h3, h4]
  omega

/-- Checkpoint `(0, l₂ + d)` is acceptable whenever `l₁ + d ≤ n` and `l₁, l₂ < n`. -/
lemma isAcceptable_checkpoint2 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁d : l₁ + d ≤ n) (hl₁ : l₁ < n) (hl₂ : l₂ < n) :
    IsAcceptable n d l₁ l₂ (checkpoint2 n d l₂) :=
  (isAcceptable_checkpoint2_iff hd0 hd hl₁ hl₂).mpr (Or.inl hl₁d)

/-- Checkpoint `(0, l₂ + d)` is unacceptable whenever `n < l₁ + d` and `n < l₂ + d`. -/
lemma not_isAcceptable_checkpoint2 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁d : n < l₁ + d) (hl₂d : n < l₂ + d) (hl₁ : l₁ < n) (hl₂ : l₂ < n) :
    ¬IsAcceptable n d l₁ l₂ (checkpoint2 n d l₂) := by
  rw [isAcceptable_checkpoint2_iff hd0 hd hl₁ hl₂]
  omega

/-- Exact characterization of acceptability for `checkpoint3 = (l₁, d)`. -/
lemma isAcceptable_checkpoint3_iff {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁ : l₁ < n)
    (hl₂ : l₂ < n) :
    IsAcceptable n d l₁ l₂ (checkpoint3 n d l₁) ↔ l₁ ≤ d ∨ l₂ ≤ d := by
  have : NeZero n := ⟨by omega⟩
  rw [isAcceptable_iff, checkpoint3]
  have h2 : ¬occupiesNode n (d : ZMod n) l₂ (d : ZMod n) := not_occupiesNode_self_of_lt hl₂
  have h3 : occupiesNode n (l₁ : ZMod n) l₁ (d : ZMod n) ↔ d < l₁ := by
    rw [occupiesNode_iff_val_sub hl₁]
    rcases le_or_gt l₁ d with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [sub_self, ZMod.val_zero]; omega
      · rw [val_sub_natCast_of_lt hlt (by omega)]; omega
    · rw [val_sub_natCast_of_le hgt.le (by omega)]; omega
  have h4 : occupiesNode n (d : ZMod n) l₂ 0 ↔ d < l₂ := by
    rw [occupiesNode_iff_val_sub hl₂, sub_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [h2, and_false, not_false_eq_true, true_and, h3, h4]
  omega

/-- Checkpoint `(l₁, d)` is acceptable whenever `l₁ ≤ d ∨ l₂ ≤ d`. -/
lemma isAcceptable_checkpoint3 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hd_le : l₁ ≤ d ∨ l₂ ≤ d) (hl₁ : l₁ < n) (hl₂ : l₂ < n) :
    IsAcceptable n d l₁ l₂ (checkpoint3 n d l₁) :=
  (isAcceptable_checkpoint3_iff hd0 hd hl₁ hl₂).mpr hd_le

/-- Checkpoint `(l₁, d)` is unacceptable whenever `d < l₁ ∧ d < l₂`. -/
lemma not_isAcceptable_checkpoint3 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁d : d < l₁) (hl₂d : d < l₂) (hl₁ : l₁ < n) (hl₂ : l₂ < n) :
    ¬IsAcceptable n d l₁ l₂ (checkpoint3 n d l₁) := by
  rw [isAcceptable_checkpoint3_iff hd0 hd hl₁ hl₂]
  omega

/-- Exact characterization of acceptability for `checkpoint4 = (d, l₂)`. -/
lemma isAcceptable_checkpoint4_iff {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁ : l₁ < n)
    (hl₂ : l₂ < n) :
    IsAcceptable n d l₁ l₂ (checkpoint4 n d l₂) ↔ l₁ ≤ d ∨ l₂ ≤ d := by
  have : NeZero n := ⟨by omega⟩
  rw [isAcceptable_iff, checkpoint4]
  have h1 : occupiesNode n (d : ZMod n) l₁ 0 ↔ d < l₁ := by
    rw [occupiesNode_iff_val_sub hl₁, sub_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  have h2 : occupiesNode n (l₂ : ZMod n) l₂ (d : ZMod n) ↔ d < l₂ := by
    rw [occupiesNode_iff_val_sub hl₂]
    rcases le_or_gt l₂ d with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [sub_self, ZMod.val_zero]; omega
      · rw [val_sub_natCast_of_lt hlt (by omega)]; omega
    · rw [val_sub_natCast_of_le hgt.le (by omega)]; omega
  have h3 : ¬occupiesNode n (d : ZMod n) l₁ (d : ZMod n) := not_occupiesNode_self_of_lt hl₁
  simp only [h3, false_and, not_false_eq_true, and_true, h1, h2]
  omega

/-- Checkpoint `(d, l₂)` is acceptable whenever `l₁ ≤ d ∨ l₂ ≤ d`. -/
lemma isAcceptable_checkpoint4 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hd_le : l₁ ≤ d ∨ l₂ ≤ d) (hl₁ : l₁ < n) (hl₂ : l₂ < n) :
    IsAcceptable n d l₁ l₂ (checkpoint4 n d l₂) :=
  (isAcceptable_checkpoint4_iff hd0 hd hl₁ hl₂).mpr hd_le

/-- Checkpoint `(d, l₂)` is unacceptable whenever `d < l₁ ∧ d < l₂`. -/
lemma not_isAcceptable_checkpoint4 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁d : d < l₁) (hl₂d : d < l₂) (hl₁ : l₁ < n) (hl₂ : l₂ < n) :
    ¬IsAcceptable n d l₁ l₂ (checkpoint4 n d l₂) := by
  rw [isAcceptable_checkpoint4_iff hd0 hd hl₁ hl₂]
  omega

end Checkpoints

section FreeMotionAndLemma1

/-- If `n - 2 * d < l₁ + l₂` and `2 * d < l₁ + l₂`, then no state `s` is in free motion. -/
theorem not_isFreeMotion_of_gt {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n)
    (h1 : n - 2 * d < l₁ + l₂) (h2 : 2 * d < l₁ + l₂) (s : ZMod n × ZMod n) :
    ¬IsFreeMotion n d l₁ l₂ s := by
  have : NeZero n := ⟨by omega⟩
  intro hs
  rw [isFreeMotion_def] at hs
  have hstep : ∀ t : ℕ,
      (step n d l₁ l₂)^[t] s = (s.1 + (t : ZMod n), s.2 + (t : ZMod n)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [iterate_succ_apply']
      have hdt := hs t
      refine Prod.ext ?_ ?_
      · rw [step_fst_of_not_delay' hdt.1, ih]; push_cast; ring
      · rw [step_snd_of_not_delay' hdt.2, ih]; push_cast; ring
  set δ : ZMod n := s.2 - s.1
  set k : ℕ := δ.val
  have hk_lt : k < n := ZMod.val_lt δ
  have hk_cast : (k : ZMod n) = δ := ZMod.natCast_zmod_val δ
  let t₁ : ℕ := (-s.1).val
  have ht₁ : (step n d l₁ l₂)^[t₁] s = (0, δ) := by
    rw [hstep t₁]
    have ht₁c : (t₁ : ZMod n) = -s.1 := ZMod.natCast_zmod_val (-s.1)
    rw [ht₁c, add_neg_cancel, show s.2 + -s.1 = δ by simp [δ]; ring]
  have hd₁ : ¬Delay1 n d l₂ (0, δ) := ht₁ ▸ (hs t₁).1
  rw [delay1_zero_iff hd0 hd hl₂0 hl₂] at hd₁
  let t₂ : ℕ := (-s.2).val
  have ht₂ : (step n d l₁ l₂)^[t₂] s = (-δ, 0) := by
    rw [hstep t₂]
    have ht₂c : (t₂ : ZMod n) = -s.2 := ZMod.natCast_zmod_val (-s.2)
    rw [ht₂c, add_neg_cancel, show s.1 + -s.2 = -δ by simp [δ]; ring]
  have hd₂ : ¬Delay2 n d l₁ (-δ, 0) := ht₂ ▸ (hs t₂).2
  rw [delay2_zero_iff hd0 hd hl₁0 hl₁] at hd₂
  let t₃ : ℕ := ((d : ZMod n) - s.1).val
  have ht₃ : (step n d l₁ l₂)^[t₃] s = ((d : ZMod n), (d : ZMod n) + δ) := by
    rw [hstep t₃]
    have ht₃c : (t₃ : ZMod n) = (d : ZMod n) - s.1 := ZMod.natCast_zmod_val _
    rw [ht₃c, show s.1 + ((d : ZMod n) - s.1) = (d : ZMod n) by ring,
      show s.2 + ((d : ZMod n) - s.1) = (d : ZMod n) + δ by simp [δ]; ring]
  have hd₃ : ¬Delay1 n d l₂ ((d : ZMod n), (d : ZMod n) + δ) := ht₃ ▸ (hs t₃).1
  rw [delay1_d_iff hd0 hd hl₂] at hd₃
  let t₄ : ℕ := ((d : ZMod n) - s.2).val
  have ht₄ : (step n d l₁ l₂)^[t₄] s = ((d : ZMod n) - δ, (d : ZMod n)) := by
    rw [hstep t₄]
    have ht₄c : (t₄ : ZMod n) = (d : ZMod n) - s.2 := ZMod.natCast_zmod_val _
    rw [ht₄c, show s.2 + ((d : ZMod n) - s.2) = (d : ZMod n) by ring,
      show s.1 + ((d : ZMod n) - s.2) = (d : ZMod n) - δ by simp [δ]; ring]
  have hd₄ : ¬Delay2 n d l₁ ((d : ZMod n) - δ, (d : ZMod n)) := ht₄ ▸ (hs t₄).2
  rw [delay2_d_iff hd0 hd hl₁] at hd₄
  have hval_sub : (δ - (d : ZMod n)).val = if d ≤ k then k - d else n + k - d := by
    rw [← hk_cast]
    split_ifs with hdk
    · exact val_sub_natCast_of_le hdk (by omega)
    · exact val_sub_natCast_of_lt (by omega) (by omega)
  have hval_nsub : (-δ - (d : ZMod n)).val =
      if k + d ≤ n then n - (k + d) else 2 * n - (k + d) := by
    rw [← hk_cast]
    split_ifs with hkd
    · have hcast : -(k : ZMod n) - (d : ZMod n) = ((n - (k + d) : ℕ) : ZMod n) := by
        rw [Nat.cast_sub hkd, ZMod.natCast_self, zero_sub, Nat.cast_add]; ring
      rcases eq_or_lt_of_le hkd with heq | hlt
      · rw [hcast, heq, Nat.sub_self, Nat.cast_zero, ZMod.val_zero]
      · rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · have hcast : -(k : ZMod n) - (d : ZMod n) = ((2 * n - (k + d) : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self,
          mul_zero, zero_sub, Nat.cast_add]; ring
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hval_dadd : ((d : ZMod n) + δ).val = if d + k < n then d + k else d + k - n := by
    rw [← hk_cast, ← Nat.cast_add, ZMod.val_natCast]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hge : n ≤ d + k := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  have hval_dsub : ((d : ZMod n) - δ).val = if k ≤ d then d - k else n + d - k := by
    rw [← hk_cast]
    split_ifs with hkd
    · exact val_sub_natCast_of_le hkd (by omega)
    · exact val_sub_natCast_of_lt (by omega) (by omega)
  rw [hval_sub] at hd₁
  rw [hval_nsub] at hd₂
  rw [hval_dadd] at hd₃
  rw [hval_dsub] at hd₄
  split_ifs at hd₁ <;> split_ifs at hd₂ <;> split_ifs at hd₃ <;> split_ifs at hd₄ <;> omega

/-- No initial state enters free motion when `n - 2 * d < l₁ + l₂` and `2 * d < l₁ + l₂`. -/
theorem not_entersFreeMotion_of_gt {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n)
    (h1 : n - 2 * d < l₁ + l₂) (h2 : 2 * d < l₁ + l₂) (s : ZMod n × ZMod n) :
    ¬EntersFreeMotion n d l₁ l₂ s := by
  rw [entersFreeMotion_def]
  rintro ⟨t₀, ht₀⟩
  exact not_isFreeMotion_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ h1 h2 _ ht₀

/-- **Lemma 1** (`archiv-OM-27_11_20.tex`, line 104): if `l₁ + l₂ > n`, no state is in free
motion. -/
theorem lemma1_not_isFreeMotion_of_add_gt {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n)
    (hsum : n < l₁ + l₂) (s : ZMod n × ZMod n) :
    ¬IsFreeMotion n d l₁ l₂ s :=
  not_isFreeMotion_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) (by omega) s

/-- **Lemma 1** (entry form): if `l₁ + l₂ > n`, no state enters free motion. -/
theorem lemma1_not_entersFreeMotion_of_add_gt {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n)
    (hsum : n < l₁ + l₂) (s : ZMod n × ZMod n) :
    ¬EntersFreeMotion n d l₁ l₂ s :=
  not_entersFreeMotion_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) (by omega) s

/-- When `l₁ + l₂ ≤ n - 2 * d`, `checkpoint1 = (l₁ + d, 0)` is acceptable and in free motion. -/
lemma isFreeMotion_checkpoint1_of_le_sub {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₂0 : 0 < l₂) (hle : l₁ + l₂ ≤ n - 2 * d) :
    IsAcceptable n d l₁ l₂ (checkpoint1 n d l₁) ∧
      IsFreeMotion n d l₁ l₂ (checkpoint1 n d l₁) := by
  have : NeZero n := ⟨by omega⟩
  have hl₁ : l₁ < n := by omega
  have hl₂ : l₂ < n := by omega
  have hacc : IsAcceptable n d l₁ l₂ (checkpoint1 n d l₁) :=
    isAcceptable_checkpoint1 hd0 hd (by omega) hl₁ hl₂
  have hstep : ∀ j : ℕ, j < n →
      ¬Delay1 n d l₂ (((l₁ + d : ℕ) : ZMod n) + (j : ZMod n), (0 : ZMod n) + (j : ZMod n)) ∧
      ¬Delay2 n d l₁ (((l₁ + d : ℕ) : ZMod n) + (j : ZMod n), (0 : ZMod n) + (j : ZMod n)) := by
    intro j hj
    have hl₁d_lt : l₁ + d < n := by omega
    rw [zero_add]
    constructor
    · by_cases hx0 : ((l₁ + d : ℕ) : ZMod n) + (j : ZMod n) = 0
      · have hj_eq : l₁ + d + j = n := by
          rcases (zmod_add_natCast_eq_zero_iff (by omega) hl₁d_lt hj).mp hx0 with heq | ⟨h0, _⟩
          · exact heq
          · omega
        rw [hx0, delay1_zero_iff hd0 hd hl₂0 hl₂,
          val_sub_natCast_of_le (show d ≤ j by omega) (by omega)]
        omega
      · by_cases hxd : ((l₁ + d : ℕ) : ZMod n) + (j : ZMod n) = (d : ZMod n)
        · have hj_eq : l₁ + d + j = n + d := by
            rcases (zmod_add_natCast_eq_natCast_iff (by omega) hl₁d_lt (by omega) hj).mp hxd with
              h | h
            · omega
            · exact h
          rw [hxd, delay1_d_iff hd0 hd hl₂, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
          omega
        · exact not_delay1_of_ne hx0 hxd
    · by_cases hy0 : (j : ZMod n) = 0
      · have hj0 : j = 0 := by
          have hv := congrArg ZMod.val hy0
          rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hj, ZMod.val_zero] at hv
        subst hj0
        rw [Nat.cast_zero, add_zero, delay2_zero_iff hd0 hd hl₁0 hl₁,
          show ((l₁ + d : ℕ) : ZMod n) - (d : ZMod n) = (l₁ : ZMod n) by push_cast; ring,
          ZMod.val_natCast, Nat.mod_eq_of_lt hl₁]
        omega
      · by_cases hyd : (j : ZMod n) = (d : ZMod n)
        · have hjd : j = d := (natCast_eq_natCast_iff_of_lt hj (by omega)).mp hyd
          subst hjd
          rw [hyd, delay2_d_iff hd0 hd hl₁, ← Nat.cast_add, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega)]
          omega
        · exact not_delay2_of_ne hy0 hyd
  have hseg := iterate_step_free (((l₁ + d : ℕ) : ZMod n)) 0 n hstep
  have hper : IsPeriodicPt (step n d l₁ l₂) n (checkpoint1 n d l₁) := by
    rw [IsPeriodicPt, IsFixedPt, checkpoint1, hseg.1, ZMod.natCast_self, add_zero, add_zero]
  exact ⟨hacc, isFreeMotion_of_isPeriodicPt_of_totalMove (by omega) hper hseg.2.1 hseg.2.2⟩

/-- When `l₁ ≤ d` and `l₁ + l₂ ≤ 2 * d`, `checkpoint3 = (l₁, d)` is acceptable and in free
motion. -/
lemma isFreeMotion_checkpoint3_of_add_le {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d)
    (hle : l₁ + l₂ ≤ 2 * d) :
    IsAcceptable n d l₁ l₂ (checkpoint3 n d l₁) ∧
      IsFreeMotion n d l₁ l₂ (checkpoint3 n d l₁) := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  have hacc : IsAcceptable n d l₁ l₂ (checkpoint3 n d l₁) :=
    isAcceptable_checkpoint3 hd0 hd (Or.inl hl₁d) hl₁ hl₂
  have hstep : ∀ j : ℕ, j < n →
      ¬Delay1 n d l₂ ((l₁ : ZMod n) + (j : ZMod n), (d : ZMod n) + (j : ZMod n)) ∧
      ¬Delay2 n d l₁ ((l₁ : ZMod n) + (j : ZMod n), (d : ZMod n) + (j : ZMod n)) := by
    intro j hj
    constructor
    · by_cases hx0 : (l₁ : ZMod n) + (j : ZMod n) = 0
      · have hj_eq : l₁ + j = n := by
          rcases (zmod_add_natCast_eq_zero_iff (by omega) hl₁ hj).mp hx0 with heq | ⟨h0, _⟩
          · exact heq
          · omega
        have hcast : (d : ZMod n) + (j : ZMod n) = ((d - l₁ : ℕ) : ZMod n) := by
          rw [Nat.cast_sub hl₁d, show j = n - l₁ by omega, Nat.cast_sub hl₁.le,
            ZMod.natCast_self]
          ring
        rw [hx0, hcast, delay1_zero_iff hd0 hd hl₂0 hl₂,
          val_sub_natCast_of_lt (show d - l₁ < d by omega) (by omega)]
        omega
      · by_cases hxd : (l₁ : ZMod n) + (j : ZMod n) = (d : ZMod n)
        · have hj_eq : l₁ + j = d := by
            rcases (zmod_add_natCast_eq_natCast_iff (by omega) hl₁ hdn hj).mp hxd with heq | hge
            · exact heq
            · omega
          have hcast : (d : ZMod n) + (j : ZMod n) = ((2 * d - l₁ : ℕ) : ZMod n) := by
            rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
              show j = d - l₁ by omega, Nat.cast_sub hl₁d]
            ring
          rw [hxd, hcast, delay1_d_iff hd0 hd hl₂, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega)]
          omega
        · exact not_delay1_of_ne hx0 hxd
    · by_cases hy0 : (d : ZMod n) + (j : ZMod n) = 0
      · have hj_eq : d + j = n := by
          rcases (zmod_add_natCast_eq_zero_iff (by omega) hdn hj).mp hy0 with heq | ⟨h0, _⟩
          · exact heq
          · omega
        have hsub : (l₁ : ZMod n) + (j : ZMod n) - (d : ZMod n) =
            ((n - 2 * d + l₁ : ℕ) : ZMod n) := by
          rw [Nat.cast_add, Nat.cast_sub hd, ZMod.natCast_self, Nat.cast_mul, Nat.cast_ofNat,
            show j = n - d by omega, Nat.cast_sub hdn.le, ZMod.natCast_self]
          ring
        rw [hy0, delay2_zero_iff hd0 hd hl₁0 hl₁, hsub, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · by_cases hyd : (d : ZMod n) + (j : ZMod n) = (d : ZMod n)
        · have hj0 : j = 0 := by
            have h0 : (j : ZMod n) = 0 := add_eq_left.mp hyd
            have hv := congrArg ZMod.val h0
            rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hj, ZMod.val_zero] at hv
          subst hj0
          rw [hyd, Nat.cast_zero, add_zero, delay2_d_iff hd0 hd hl₁, ZMod.val_natCast,
            Nat.mod_eq_of_lt hl₁]
          omega
        · exact not_delay2_of_ne hy0 hyd
  have hseg := iterate_step_free (l₁ : ZMod n) (d : ZMod n) n hstep
  have hper : IsPeriodicPt (step n d l₁ l₂) n (checkpoint3 n d l₁) := by
    rw [IsPeriodicPt, IsFixedPt, checkpoint3, hseg.1, ZMod.natCast_self, add_zero, add_zero]
  exact ⟨hacc, isFreeMotion_of_isPeriodicPt_of_totalMove (by omega) hper hseg.2.1 hseg.2.2⟩

/-- When `l₂ ≤ d` and `l₁ + l₂ ≤ 2 * d`, `checkpoint4 = (d, l₂)` is acceptable and in free
motion. -/
lemma isFreeMotion_checkpoint4_of_add_le {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₂d : l₂ ≤ d)
    (hle : l₁ + l₂ ≤ 2 * d) :
    IsAcceptable n d l₁ l₂ (checkpoint4 n d l₂) ∧
      IsFreeMotion n d l₁ l₂ (checkpoint4 n d l₂) := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  have hacc : IsAcceptable n d l₁ l₂ (checkpoint4 n d l₂) :=
    isAcceptable_checkpoint4 hd0 hd (Or.inr hl₂d) hl₁ hl₂
  have hstep : ∀ j : ℕ, j < n →
      ¬Delay1 n d l₂ ((d : ZMod n) + (j : ZMod n), (l₂ : ZMod n) + (j : ZMod n)) ∧
      ¬Delay2 n d l₁ ((d : ZMod n) + (j : ZMod n), (l₂ : ZMod n) + (j : ZMod n)) := by
    intro j hj
    constructor
    · by_cases hx0 : (d : ZMod n) + (j : ZMod n) = 0
      · have hj_eq : d + j = n := by
          rcases (zmod_add_natCast_eq_zero_iff (by omega) hdn hj).mp hx0 with heq | ⟨h0, _⟩
          · exact heq
          · omega
        have hsub : (l₂ : ZMod n) + (j : ZMod n) - (d : ZMod n) =
            ((n - 2 * d + l₂ : ℕ) : ZMod n) := by
          rw [Nat.cast_add, Nat.cast_sub hd, ZMod.natCast_self, Nat.cast_mul, Nat.cast_ofNat,
            show j = n - d by omega, Nat.cast_sub hdn.le, ZMod.natCast_self]
          ring
        rw [hx0, delay1_zero_iff hd0 hd hl₂0 hl₂, hsub, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · by_cases hxd : (d : ZMod n) + (j : ZMod n) = (d : ZMod n)
        · have hj0 : j = 0 := by
            have h0 : (j : ZMod n) = 0 := add_eq_left.mp hxd
            have hv := congrArg ZMod.val h0
            rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hj, ZMod.val_zero] at hv
          subst hj0
          rw [hxd, Nat.cast_zero, add_zero, delay1_d_iff hd0 hd hl₂, ZMod.val_natCast,
            Nat.mod_eq_of_lt hl₂]
          omega
        · exact not_delay1_of_ne hx0 hxd
    · by_cases hy0 : (l₂ : ZMod n) + (j : ZMod n) = 0
      · have hj_eq : l₂ + j = n := by
          rcases (zmod_add_natCast_eq_zero_iff (by omega) hl₂ hj).mp hy0 with heq | ⟨h0, _⟩
          · exact heq
          · omega
        have hcast : (d : ZMod n) + (j : ZMod n) = ((d - l₂ : ℕ) : ZMod n) := by
          rw [Nat.cast_sub hl₂d, show j = n - l₂ by omega, Nat.cast_sub hl₂.le,
            ZMod.natCast_self]
          ring
        rw [hy0, hcast, delay2_zero_iff hd0 hd hl₁0 hl₁,
          val_sub_natCast_of_lt (show d - l₂ < d by omega) (by omega)]
        omega
      · by_cases hyd : (l₂ : ZMod n) + (j : ZMod n) = (d : ZMod n)
        · have hj_eq : l₂ + j = d := by
            rcases (zmod_add_natCast_eq_natCast_iff (by omega) hl₂ hdn hj).mp hyd with heq | hge
            · exact heq
            · omega
          have hcast : (d : ZMod n) + (j : ZMod n) = ((2 * d - l₂ : ℕ) : ZMod n) := by
            rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
              show j = d - l₂ by omega, Nat.cast_sub hl₂d]
            ring
          rw [hyd, hcast, delay2_d_iff hd0 hd hl₁, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega)]
          omega
        · exact not_delay2_of_ne hy0 hyd
  have hseg := iterate_step_free (d : ZMod n) (l₂ : ZMod n) n hstep
  have hper : IsPeriodicPt (step n d l₁ l₂) n (checkpoint4 n d l₂) := by
    rw [IsPeriodicPt, IsFixedPt, checkpoint4, hseg.1, ZMod.natCast_self, add_zero, add_zero]
  exact ⟨hacc, isFreeMotion_of_isPeriodicPt_of_totalMove (by omega) hper hseg.2.1 hseg.2.2⟩

/-- Exact free-motion existence theorem: an acceptable state in free motion exists if and only if
`l₁ + l₂ ≤ n - 2 * d` or `l₁ + l₂ ≤ 2 * d`. -/
theorem exists_isFreeMotion_iff {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) :
    (∃ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s ∧ IsFreeMotion n d l₁ l₂ s) ↔
      l₁ + l₂ ≤ n - 2 * d ∨ l₁ + l₂ ≤ 2 * d := by
  constructor
  · rintro ⟨s, _, hfree⟩
    by_contra hnot
    push Not at hnot
    exact not_isFreeMotion_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ hnot.1 hnot.2 s hfree
  · rintro (hle1 | hle2)
    · exact ⟨checkpoint1 n d l₁, isFreeMotion_checkpoint1_of_le_sub hd0 hd hl₁0 hl₂0 hle1⟩
    · rcases le_or_gt l₁ d with hl₁d | hl₁d
      · exact ⟨checkpoint3 n d l₁,
          isFreeMotion_checkpoint3_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hle2⟩
      · exact ⟨checkpoint4 n d l₂,
          isFreeMotion_checkpoint4_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) hle2⟩

end FreeMotionAndLemma1

section Lemma2And3And4

private lemma exists_totalMove1_eq_of_le {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n} {m : ℕ}
    (hm : m ≤ totalMove1 n d l₁ l₂ T p) :
    ∃ t : ℕ, t ≤ T ∧ totalMove1 n d l₁ l₂ t p = m := by
  have hex : ∃ t : ℕ, m ≤ totalMove1 n d l₁ l₂ t p := ⟨T, hm⟩
  classical
  let t₀ := Nat.find hex
  have ht₀_spec : m ≤ totalMove1 n d l₁ l₂ t₀ p := Nat.find_spec hex
  have ht₀_le : t₀ ≤ T := Nat.find_min' hex hm
  rcases Nat.eq_zero_or_pos t₀ with ht0 | htpos
  · refine ⟨0, Nat.zero_le T, ?_⟩
    rw [ht0, totalMove1_zero] at ht₀_spec
    simp [show m = 0 by omega]
  · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
    have hlt : totalMove1 n d l₁ l₂ k p < m := by
      simpa using Nat.find_min hex (show k < t₀ by omega)
    have hstep : totalMove1 n d l₁ l₂ (k + 1) p ≤ totalMove1 n d l₁ l₂ k p + 1 := by
      rw [totalMove1_add, totalMove1_one, moveCount1_def]
      split_ifs <;> omega
    refine ⟨k + 1, by omega, ?_⟩
    have ht_eq : t₀ = k + 1 := hk_eq
    rw [ht_eq] at ht₀_spec
    omega

private lemma exists_totalMove2_eq_of_le {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n} {m : ℕ}
    (hm : m ≤ totalMove2 n d l₁ l₂ T p) :
    ∃ t : ℕ, t ≤ T ∧ totalMove2 n d l₁ l₂ t p = m := by
  have hex : ∃ t : ℕ, m ≤ totalMove2 n d l₁ l₂ t p := ⟨T, hm⟩
  classical
  let t₀ := Nat.find hex
  have ht₀_spec : m ≤ totalMove2 n d l₁ l₂ t₀ p := Nat.find_spec hex
  have ht₀_le : t₀ ≤ T := Nat.find_min' hex hm
  rcases Nat.eq_zero_or_pos t₀ with ht0 | htpos
  · refine ⟨0, Nat.zero_le T, ?_⟩
    rw [ht0, totalMove2_zero] at ht₀_spec
    simp [show m = 0 by omega]
  · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
    have hlt : totalMove2 n d l₁ l₂ k p < m := by
      simpa using Nat.find_min hex (show k < t₀ by omega)
    have hstep : totalMove2 n d l₁ l₂ (k + 1) p ≤ totalMove2 n d l₁ l₂ k p + 1 := by
      rw [totalMove2_add, totalMove2_one, moveCount2_def]
      split_ifs <;> omega
    refine ⟨k + 1, by omega, ?_⟩
    have ht_eq : t₀ = k + 1 := hk_eq
    rw [ht_eq] at ht₀_spec
    omega

private lemma delay1_forall_of_totalMove1_eq_zero {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hT : 0 < T) (hp : IsPeriodicPt (step n d l₁ l₂) T p)
    (hm : totalMove1 n d l₁ l₂ T p = 0) (t : ℕ) :
    Delay1 n d l₂ ((step n d l₁ l₂)^[t] p) := by
  have hall : ∀ j ∈ Finset.range T, Delay1 n d l₂ ((step n d l₁ l₂)^[j] p) := by
    intro j hj
    by_contra hnd
    have h1 : moveCount1 n d l₂ ((step n d l₁ l₂)^[j] p) = 1 := moveCount1_of_not_delay hnd
    have hle : moveCount1 n d l₂ ((step n d l₁ l₂)^[j] p) ≤ totalMove1 n d l₁ l₂ T p := by
      rw [totalMove1_def]
      exact Finset.single_le_sum (f := fun t ↦ moveCount1 n d l₂ ((step n d l₁ l₂)^[t] p))
        (fun _ _ ↦ Nat.zero_le _) hj
    omega
  rw [← hp.iterate_mod_apply t]
  exact hall (t % T) (Finset.mem_range.mpr (Nat.mod_lt t hT))

private lemma delay2_forall_of_totalMove2_eq_zero {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hT : 0 < T) (hp : IsPeriodicPt (step n d l₁ l₂) T p)
    (hm : totalMove2 n d l₁ l₂ T p = 0) (t : ℕ) :
    Delay2 n d l₁ ((step n d l₁ l₂)^[t] p) := by
  have hall : ∀ j ∈ Finset.range T, Delay2 n d l₁ ((step n d l₁ l₂)^[j] p) := by
    intro j hj
    by_contra hnd
    have h1 : moveCount2 n d l₁ ((step n d l₁ l₂)^[j] p) = 1 := moveCount2_of_not_delay hnd
    have hle : moveCount2 n d l₁ ((step n d l₁ l₂)^[j] p) ≤ totalMove2 n d l₁ l₂ T p := by
      rw [totalMove2_def]
      exact Finset.single_le_sum (f := fun t ↦ moveCount2 n d l₁ ((step n d l₁ l₂)^[t] p))
        (fun _ _ ↦ Nat.zero_le _) hj
    omega
  rw [← hp.iterate_mod_apply t]
  exact hall (t % T) (Finset.mem_range.mpr (Nat.mod_lt t hT))

private lemma iterate_fst_eq_of_delay1_forall {n d l₁ l₂ : ℕ} {p : ZMod n × ZMod n}
    (h : ∀ t : ℕ, Delay1 n d l₂ ((step n d l₁ l₂)^[t] p)) (t : ℕ) :
    ((step n d l₁ l₂)^[t] p).1 = p.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', step_fst, ← ih]
    split_ifs with hd
    · rfl
    · exact absurd (h t) hd

private lemma iterate_snd_eq_of_delay2_forall {n d l₁ l₂ : ℕ} {p : ZMod n × ZMod n}
    (h : ∀ t : ℕ, Delay2 n d l₁ ((step n d l₁ l₂)^[t] p)) (t : ℕ) :
    ((step n d l₁ l₂)^[t] p).2 = p.2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', step_snd, ← ih]
    split_ifs with hd
    · rfl
    · exact absurd (h t) hd

/-- **Lemma 2** (movement count form): on any non-collapse periodic orbit, both clusters move
a positive number of steps during the cycle. -/
theorem lemma2_totalMove_pos_of_not_isCollapse {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂)
    (hl₂ : l₂ < n) (hT : 0 < T) (hp : IsPeriodicPt (step n d l₁ l₂) T p)
    (hnc : ¬IsCollapse n d l₁ l₂ p) :
    0 < totalMove1 n d l₁ l₂ T p ∧ 0 < totalMove2 n d l₁ l₂ T p := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · by_contra h0
    have hz1 : totalMove1 n d l₁ l₂ T p = 0 := by omega
    have hdl1 : ∀ t : ℕ, Delay1 n d l₂ ((step n d l₁ l₂)^[t] p) :=
      delay1_forall_of_totalMove1_eq_zero hT hp hz1
    by_cases h2 : totalMove2 n d l₁ l₂ T p = 0
    · have hdl2 := delay2_forall_of_totalMove2_eq_zero hT hp h2
      rw [isCollapse_def] at hnc
      exact hnc (fun t ↦ ⟨hdl1 t, hdl2 t⟩)
    · have hdvd : n ∣ totalMove2 n d l₁ l₂ T p := dvd_totalMove2_of_isPeriodicPt hp
      have hle_n : n ≤ totalMove2 n d l₁ l₂ T p := Nat.le_of_dvd (by omega) hdvd
      have hfst : ∀ t : ℕ, ((step n d l₁ l₂)^[t] p).1 = p.1 :=
        iterate_fst_eq_of_delay1_forall hdl1
      have h0d : p.1 = 0 ∨ p.1 = (d : ZMod n) := by
        rcases (delay1_iff n d l₂ p).mp (hdl1 0) with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      rcases h0d with hp0 | hpd
      · let target : ZMod n := ((d + l₂ : ℕ) : ZMod n)
        let m : ℕ := (target - p.2).val
        have hm_lt : m < n := ZMod.val_lt _
        obtain ⟨t, _, htm⟩ := exists_totalMove2_eq_of_le (le_trans hm_lt.le hle_n)
        have hpos : (step n d l₁ l₂)^[t] p = (0, target) := by
          refine Prod.ext (by rw [hfst t, hp0]) ?_
          rw [iterate_step_snd_eq, htm]
          change p.2 + (((target - p.2).val : ℕ) : ZMod n) = target
          rw [ZMod.natCast_zmod_val, add_sub_cancel]
        have hd_t : Delay1 n d l₂ (0, target) := hpos ▸ hdl1 t
        rw [delay1_zero_iff hd0 hd hl₂0 hl₂] at hd_t
        have hsub : target - (d : ZMod n) = (l₂ : ZMod n) := by
          dsimp [target]; push_cast; ring
        rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt hl₂] at hd_t
        omega
      · let target : ZMod n := (l₂ : ZMod n)
        let m : ℕ := (target - p.2).val
        have hm_lt : m < n := ZMod.val_lt _
        obtain ⟨t, _, htm⟩ := exists_totalMove2_eq_of_le (le_trans hm_lt.le hle_n)
        have hpos : (step n d l₁ l₂)^[t] p = ((d : ZMod n), target) := by
          refine Prod.ext (by rw [hfst t, hpd]) ?_
          rw [iterate_step_snd_eq, htm]
          change p.2 + (((target - p.2).val : ℕ) : ZMod n) = target
          rw [ZMod.natCast_zmod_val, add_sub_cancel]
        have hd_t : Delay1 n d l₂ ((d : ZMod n), target) := hpos ▸ hdl1 t
        rw [delay1_d_iff hd0 hd hl₂] at hd_t
        have hval : target.val = l₂ := by
          dsimp [target]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hl₂]
        rw [hval] at hd_t
        omega
  · by_contra h0
    have hz2 : totalMove2 n d l₁ l₂ T p = 0 := by omega
    have hdl2 : ∀ t : ℕ, Delay2 n d l₁ ((step n d l₁ l₂)^[t] p) :=
      delay2_forall_of_totalMove2_eq_zero hT hp hz2
    by_cases h1 : totalMove1 n d l₁ l₂ T p = 0
    · have hdl1 := delay1_forall_of_totalMove1_eq_zero hT hp h1
      rw [isCollapse_def] at hnc
      exact hnc (fun t ↦ ⟨hdl1 t, hdl2 t⟩)
    · have hdvd : n ∣ totalMove1 n d l₁ l₂ T p := dvd_totalMove1_of_isPeriodicPt hp
      have hle_n : n ≤ totalMove1 n d l₁ l₂ T p := Nat.le_of_dvd (by omega) hdvd
      have hsnd : ∀ t : ℕ, ((step n d l₁ l₂)^[t] p).2 = p.2 :=
        iterate_snd_eq_of_delay2_forall hdl2
      have h0d : p.2 = (d : ZMod n) ∨ p.2 = 0 := by
        rcases (delay2_iff n d l₁ p).mp (hdl2 0) with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      rcases h0d with hpd | hp0
      · let target : ZMod n := (l₁ : ZMod n)
        let m : ℕ := (target - p.1).val
        have hm_lt : m < n := ZMod.val_lt _
        obtain ⟨t, _, htm⟩ := exists_totalMove1_eq_of_le (le_trans hm_lt.le hle_n)
        have hpos : (step n d l₁ l₂)^[t] p = (target, (d : ZMod n)) := by
          refine Prod.ext ?_ (by rw [hsnd t, hpd])
          rw [iterate_step_fst_eq, htm]
          change p.1 + (((target - p.1).val : ℕ) : ZMod n) = target
          rw [ZMod.natCast_zmod_val, add_sub_cancel]
        have hd_t : Delay2 n d l₁ (target, (d : ZMod n)) := hpos ▸ hdl2 t
        rw [delay2_d_iff hd0 hd hl₁] at hd_t
        have hval : target.val = l₁ := by
          dsimp [target]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hl₁]
        rw [hval] at hd_t
        omega
      · let target : ZMod n := ((d + l₁ : ℕ) : ZMod n)
        let m : ℕ := (target - p.1).val
        have hm_lt : m < n := ZMod.val_lt _
        obtain ⟨t, _, htm⟩ := exists_totalMove1_eq_of_le (le_trans hm_lt.le hle_n)
        have hpos : (step n d l₁ l₂)^[t] p = (target, 0) := by
          refine Prod.ext ?_ (by rw [hsnd t, hp0])
          rw [iterate_step_fst_eq, htm]
          change p.1 + (((target - p.1).val : ℕ) : ZMod n) = target
          rw [ZMod.natCast_zmod_val, add_sub_cancel]
        have hd_t : Delay2 n d l₁ (target, 0) := hpos ▸ hdl2 t
        rw [delay2_zero_iff hd0 hd hl₁0 hl₁] at hd_t
        have hsub : target - (d : ZMod n) = (l₁ : ZMod n) := by
          dsimp [target]; push_cast; ring
        rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt hl₁] at hd_t
        omega

/-- **Lemma 2** (`archiv-OM-27_11_20.tex`, line 108): for any initial state, either both average
cluster velocities on the reached limit cycle are nonzero, or the system enters collapse. -/
theorem lemma2_speed_nonzero_or_collapse {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n)
    (s : ZMod n × ZMod n) :
    (avgSpeed1 n d l₁ l₂ s ≠ 0 ∧ avgSpeed2 n d l₁ l₂ s ≠ 0) ∨ EntersCollapse n d l₁ l₂ s := by
  set p := limitPoint n d l₁ l₂ s
  by_cases hcol : IsCollapse n d l₁ l₂ p
  · right
    rw [entersCollapse_def]
    exact ⟨limitTime n d l₁ l₂ s, by rwa [← limitPoint_def]⟩
  · left
    set T := limitPeriod n d l₁ l₂ s
    have hT : 0 < T := limitPeriod_pos n d l₁ l₂ s
    have hp : IsPeriodicPt (step n d l₁ l₂) T p := by
      dsimp [T, p]
      rw [limitPeriod_def]
      exact isPeriodicPt_minimalPeriod (step n d l₁ l₂) _
    have hm := lemma2_totalMove_pos_of_not_isCollapse hd0 hd hl₁0 hl₁ hl₂0 hl₂ hT hp hcol
    rw [avgSpeed1_def, avgSpeed2_def]
    have hTq : (T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    have hm1q : (totalMove1 n d l₁ l₂ T p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.1.ne'
    have hm2q : (totalMove2 n d l₁ l₂ T p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.2.ne'
    exact ⟨div_ne_zero hm1q hTq, div_ne_zero hm2q hTq⟩

private lemma exists_not_delay1_after {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hT : 0 < T) (hp : IsPeriodicPt (step n d l₁ l₂) T p)
    (hm : 0 < totalMove1 n d l₁ l₂ T p) (t₁ : ℕ) :
    ∃ k : ℕ, ¬Delay1 n d l₂ ((step n d l₁ l₂)^[t₁ + k] p) := by
  have hex : ∃ j ∈ Finset.range T, ¬Delay1 n d l₂ ((step n d l₁ l₂)^[j] p) := by
    by_contra hall
    push Not at hall
    have hz : totalMove1 n d l₁ l₂ T p = 0 := by
      rw [totalMove1_def]
      exact Finset.sum_eq_zero fun j hj ↦ moveCount1_of_delay (hall j hj)
    omega
  rcases hex with ⟨j, _, hj⟩
  let r := t₁ / T + 1
  have hle : t₁ ≤ r * T + j := by
    have hlt := Nat.lt_div_mul_add hT (a := t₁)
    have hmul : r * T = t₁ / T * T + T := by dsimp [r]; ring
    omega
  refine ⟨r * T + j - t₁, ?_⟩
  rw [Nat.add_sub_cancel' hle, add_comm (r * T) j, iterate_add_apply, (hp.const_mul r).eq]
  exact hj

private lemma exists_not_delay2_after {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hT : 0 < T) (hp : IsPeriodicPt (step n d l₁ l₂) T p)
    (hm : 0 < totalMove2 n d l₁ l₂ T p) (t₁ : ℕ) :
    ∃ k : ℕ, ¬Delay2 n d l₁ ((step n d l₁ l₂)^[t₁ + k] p) := by
  have hex : ∃ j ∈ Finset.range T, ¬Delay2 n d l₁ ((step n d l₁ l₂)^[j] p) := by
    by_contra hall
    push Not at hall
    have hz : totalMove2 n d l₁ l₂ T p = 0 := by
      rw [totalMove2_def]
      exact Finset.sum_eq_zero fun j hj ↦ moveCount2_of_delay (hall j hj)
    omega
  rcases hex with ⟨j, _, hj⟩
  let r := t₁ / T + 1
  have hle : t₁ ≤ r * T + j := by
    have hlt := Nat.lt_div_mul_add hT (a := t₁)
    have hmul : r * T = t₁ / T * T + T := by dsimp [r]; ring
    omega
  refine ⟨r * T + j - t₁, ?_⟩
  rw [Nat.add_sub_cancel' hle, add_comm (r * T) j, iterate_add_apply, (hp.const_mul r).eq]
  exact hj

private lemma zmod_add_one_sub_eq_natCast {n : ℕ} [NeZero n] {z : ZMod n} {l : ℕ}
    (hz : z.val < l) (hl : l < n) :
    z + 1 = ((z.val + 1 : ℕ) : ZMod n) ∧ (z + 1).val = z.val + 1 := by
  have hcast : z + 1 = ((z.val + 1 : ℕ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  refine ⟨hcast, ?_⟩
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- **Lemma 3** (`archiv-OM-27_11_20.tex`, line 113): any periodic orbit that is neither in free
motion nor in collapse visits at least one of the four checkpoint states within one period. -/
theorem lemma3_periodic_orbit_checkpoint {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂)
    (hl₂ : l₂ < n) (hT : 0 < T) (hp : IsPeriodicPt (step n d l₁ l₂) T p)
    (hnf : ¬IsFreeMotion n d l₁ l₂ p) (hnc : ¬IsCollapse n d l₁ l₂ p) :
    ∃ t₀ : ℕ, t₀ < T ∧ IsCheckpoint n d l₁ l₂ ((step n d l₁ l₂)^[t₀] p) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hm1, hm2⟩ := lemma2_totalMove_pos_of_not_isCollapse hd0 hd hl₁0 hl₁ hl₂0 hl₂ hT hp hnc
  have hex_delay : ∃ t₁ : ℕ,
      Delay1 n d l₂ ((step n d l₁ l₂)^[t₁] p) ∨ Delay2 n d l₁ ((step n d l₁ l₂)^[t₁] p) := by
    by_contra hall
    push Not at hall
    rw [isFreeMotion_def] at hnf
    exact hnf hall
  rcases hex_delay with ⟨t₁, hd_t₁ | hd_t₁⟩
  · have hex_nd := exists_not_delay1_after hT hp hm1 t₁
    classical
    let k₀ := Nat.find hex_nd
    have hk₀_spec : ¬Delay1 n d l₂ ((step n d l₁ l₂)^[t₁ + k₀] p) := Nat.find_spec hex_nd
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hz : k₀ = 0 := by omega
      rw [hz, add_zero] at hk₀_spec
      exact hk₀_spec hd_t₁
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos.ne'
    let q := (step n d l₁ l₂)^[t₁ + m] p
    have hq_d1 : Delay1 n d l₂ q := by
      have hm_lt : m < k₀ := by omega
      have hmin := Nat.find_min hex_nd hm_lt
      push Not at hmin
      exact hmin
    have hsq_eq : step n d l₁ l₂ q = (step n d l₁ l₂)^[t₁ + k₀] p := by
      dsimp [q]
      rw [show t₁ + k₀ = (t₁ + m) + 1 by omega, iterate_succ_apply']
    have hsq_nd1 : ¬Delay1 n d l₂ (step n d l₁ l₂ q) := hsq_eq ▸ hk₀_spec
    have hq_nd2 : ¬Delay2 n d l₁ q := by
      intro hd2
      have hfix : step n d l₁ l₂ q = q :=
        Prod.ext (step_fst_of_delay' hq_d1) (step_snd_of_delay' hd2)
      have h1 : Delay1 n d l₂ (step n d l₁ l₂ q) := by
        rw [hfix]
        exact hq_d1
      exact hsq_nd1 h1
    have hsq_fst : (step n d l₁ l₂ q).1 = q.1 := step_fst_of_delay' hq_d1
    have hsq_snd : (step n d l₁ l₂ q).2 = q.2 + 1 := step_snd_of_not_delay' hq_nd2
    have hchk : IsCheckpoint n d l₁ l₂ (step n d l₁ l₂ q) := by
      rcases (delay1_iff n d l₂ q).mp hq_d1 with ⟨hq0, _⟩ | ⟨hqd, _⟩
      · have hsq_prod : step n d l₁ l₂ q = (0, q.2 + 1) := Prod.ext (hsq_fst.trans hq0) hsq_snd
        have hlt1 : (q.2 - (d : ZMod n)).val < l₂ := by
          have hq1 : Delay1 n d l₂ (0, q.2) := hq0 ▸ hq_d1
          rwa [delay1_zero_iff hd0 hd hl₂0 hl₂] at hq1
        have hge2 : l₂ ≤ (q.2 + 1 - (d : ZMod n)).val := by
          have hnd : ¬Delay1 n d l₂ (0, q.2 + 1) := hsq_prod ▸ hsq_nd1
          rw [delay1_zero_iff hd0 hd hl₂0 hl₂] at hnd
          omega
        have hval := zmod_add_one_sub_eq_natCast (z := q.2 - (d : ZMod n)) hlt1 hl₂
        have hadd : q.2 + 1 - (d : ZMod n) = (q.2 - (d : ZMod n)) + 1 := by ring
        rw [hadd, hval.2] at hge2
        have hveq : (q.2 - (d : ZMod n)).val + 1 = l₂ := by omega
        have hq2 : q.2 + 1 = ((l₂ + d : ℕ) : ZMod n) := by
          have h1 : q.2 + 1 - (d : ZMod n) = (l₂ : ZMod n) := by
            rw [hadd, hval.1, hveq]
          calc q.2 + 1 = (q.2 + 1 - (d : ZMod n)) + (d : ZMod n) := by ring
            _ = ((l₂ + d : ℕ) : ZMod n) := by rw [h1]; push_cast; rfl
        rw [isCheckpoint_iff]
        right; left
        rw [hsq_prod, hq2, checkpoint2]
      · have hsq_prod : step n d l₁ l₂ q = ((d : ZMod n), q.2 + 1) :=
          Prod.ext (hsq_fst.trans hqd) hsq_snd
        have hlt1 : 1 ≤ q.2.val ∧ q.2.val < l₂ := by
          have hq1 : Delay1 n d l₂ ((d : ZMod n), q.2) := hqd ▸ hq_d1
          rwa [delay1_d_iff hd0 hd hl₂] at hq1
        have hge2 : ¬(1 ≤ (q.2 + 1).val ∧ (q.2 + 1).val < l₂) := by
          have hnd : ¬Delay1 n d l₂ ((d : ZMod n), q.2 + 1) := hsq_prod ▸ hsq_nd1
          rwa [delay1_d_iff hd0 hd hl₂] at hnd
        have hval := zmod_add_one_sub_eq_natCast (z := q.2) hlt1.2 hl₂
        rw [hval.2] at hge2
        have hveq : q.2.val + 1 = l₂ := by omega
        have hq2 : q.2 + 1 = (l₂ : ZMod n) := by rw [hval.1, hveq]
        rw [isCheckpoint_iff]
        right; right; right
        rw [hsq_prod, hq2, checkpoint4]
    refine ⟨(t₁ + k₀) % T, Nat.mod_lt _ hT, ?_⟩
    rw [hp.iterate_mod_apply (t₁ + k₀), ← hsq_eq]
    exact hchk
  · have hex_nd := exists_not_delay2_after hT hp hm2 t₁
    classical
    let k₀ := Nat.find hex_nd
    have hk₀_spec : ¬Delay2 n d l₁ ((step n d l₁ l₂)^[t₁ + k₀] p) := Nat.find_spec hex_nd
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hz : k₀ = 0 := by omega
      rw [hz, add_zero] at hk₀_spec
      exact hk₀_spec hd_t₁
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos.ne'
    let q := (step n d l₁ l₂)^[t₁ + m] p
    have hq_d2 : Delay2 n d l₁ q := by
      have hm_lt : m < k₀ := by omega
      have hmin := Nat.find_min hex_nd hm_lt
      push Not at hmin
      exact hmin
    have hsq_eq : step n d l₁ l₂ q = (step n d l₁ l₂)^[t₁ + k₀] p := by
      dsimp [q]
      rw [show t₁ + k₀ = (t₁ + m) + 1 by omega, iterate_succ_apply']
    have hsq_nd2 : ¬Delay2 n d l₁ (step n d l₁ l₂ q) := hsq_eq ▸ hk₀_spec
    have hq_nd1 : ¬Delay1 n d l₂ q := by
      intro hd1
      have hfix : step n d l₁ l₂ q = q :=
        Prod.ext (step_fst_of_delay' hd1) (step_snd_of_delay' hq_d2)
      have h2 : Delay2 n d l₁ (step n d l₁ l₂ q) := by
        rw [hfix]
        exact hq_d2
      exact hsq_nd2 h2
    have hsq_fst : (step n d l₁ l₂ q).1 = q.1 + 1 := step_fst_of_not_delay' hq_nd1
    have hsq_snd : (step n d l₁ l₂ q).2 = q.2 := step_snd_of_delay' hq_d2
    have hchk : IsCheckpoint n d l₁ l₂ (step n d l₁ l₂ q) := by
      rcases (delay2_iff n d l₁ q).mp hq_d2 with ⟨hqd, _⟩ | ⟨hq0, _⟩
      · have hsq_prod : step n d l₁ l₂ q = (q.1 + 1, (d : ZMod n)) :=
          Prod.ext hsq_fst (hsq_snd.trans hqd)
        have hlt1 : 1 ≤ q.1.val ∧ q.1.val < l₁ := by
          have hq1 : Delay2 n d l₁ (q.1, (d : ZMod n)) := hqd ▸ hq_d2
          rwa [delay2_d_iff hd0 hd hl₁] at hq1
        have hge2 : ¬(1 ≤ (q.1 + 1).val ∧ (q.1 + 1).val < l₁) := by
          have hnd : ¬Delay2 n d l₁ (q.1 + 1, (d : ZMod n)) := hsq_prod ▸ hsq_nd2
          rwa [delay2_d_iff hd0 hd hl₁] at hnd
        have hval := zmod_add_one_sub_eq_natCast (z := q.1) hlt1.2 hl₁
        rw [hval.2] at hge2
        have hveq : q.1.val + 1 = l₁ := by omega
        have hq1 : q.1 + 1 = (l₁ : ZMod n) := by rw [hval.1, hveq]
        rw [isCheckpoint_iff]
        right; right; left
        rw [hsq_prod, hq1, checkpoint3]
      · have hsq_prod : step n d l₁ l₂ q = (q.1 + 1, 0) :=
          Prod.ext hsq_fst (hsq_snd.trans hq0)
        have hlt1 : (q.1 - (d : ZMod n)).val < l₁ := by
          have hq1 : Delay2 n d l₁ (q.1, 0) := hq0 ▸ hq_d2
          rwa [delay2_zero_iff hd0 hd hl₁0 hl₁] at hq1
        have hge2 : l₁ ≤ (q.1 + 1 - (d : ZMod n)).val := by
          have hnd : ¬Delay2 n d l₁ (q.1 + 1, 0) := hsq_prod ▸ hsq_nd2
          rw [delay2_zero_iff hd0 hd hl₁0 hl₁] at hnd
          omega
        have hval := zmod_add_one_sub_eq_natCast (z := q.1 - (d : ZMod n)) hlt1 hl₁
        have hadd : q.1 + 1 - (d : ZMod n) = (q.1 - (d : ZMod n)) + 1 := by ring
        rw [hadd, hval.2] at hge2
        have hveq : (q.1 - (d : ZMod n)).val + 1 = l₁ := by omega
        have hq1 : q.1 + 1 = ((l₁ + d : ℕ) : ZMod n) := by
          have h1 : q.1 + 1 - (d : ZMod n) = (l₁ : ZMod n) := by
            rw [hadd, hval.1, hveq]
          calc q.1 + 1 = (q.1 + 1 - (d : ZMod n)) + (d : ZMod n) := by ring
            _ = ((l₁ + d : ℕ) : ZMod n) := by rw [h1]; push_cast; rfl
        rw [isCheckpoint_iff]
        left
        rw [hsq_prod, hq1, checkpoint1]
    refine ⟨(t₁ + k₀) % T, Nat.mod_lt _ hT, ?_⟩
    rw [hp.iterate_mod_apply (t₁ + k₀), ← hsq_eq]
    exact hchk

/-- **Lemma 3** (`archiv-OM-27_11_20.tex`, line 113, explicit six-state form): any periodic orbit
that is neither in free motion nor in collapse visits one of `(l₁+d, 0)`, `(0, l₂+d)`,
`(l₁+d-n, 0)`, `(0, l₂+d-n)`, `(l₁, d)`, or `(d, l₂)`. -/
theorem lemma3_source_six_states {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂)
    (hl₂ : l₂ < n) (hT : 0 < T) (hp : IsPeriodicPt (step n d l₁ l₂) T p)
    (hnf : ¬IsFreeMotion n d l₁ l₂ p) (hnc : ¬IsCollapse n d l₁ l₂ p) :
    ∃ t₀ : ℕ, t₀ < T ∧
      let q := (step n d l₁ l₂)^[t₀] p
      (l₁ + d < n ∧ q = (((l₁ + d : ℕ) : ZMod n), 0)) ∨
        (n ≤ l₁ + d ∧ q = (((l₁ + d - n : ℕ) : ZMod n), 0)) ∨
        (l₂ + d < n ∧ q = (0, ((l₂ + d : ℕ) : ZMod n))) ∨
        (n ≤ l₂ + d ∧ q = (0, ((l₂ + d - n : ℕ) : ZMod n))) ∨
        q = ((l₁ : ZMod n), (d : ZMod n)) ∨
        q = ((d : ZMod n), (l₂ : ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨t₀, ht₀, hchk⟩ :=
    lemma3_periodic_orbit_checkpoint hd0 hd hl₁0 hl₁ hl₂0 hl₂ hT hp hnf hnc
  refine ⟨t₀, ht₀, ?_⟩
  rcases (isCheckpoint_iff n d l₁ l₂ _).mp hchk with h1 | h2 | h3 | h4
  · rcases lt_or_ge (l₁ + d) n with hlt | hge
    · left; exact ⟨hlt, h1⟩
    · right; left
      refine ⟨hge, ?_⟩
      rw [h1, checkpoint1]
      have hcast : ((l₁ + d : ℕ) : ZMod n) = ((l₁ + d - n : ℕ) : ZMod n) := by
        rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_self]
        ring
      rw [hcast]
  · rcases lt_or_ge (l₂ + d) n with hlt | hge
    · right; right; left; exact ⟨hlt, h2⟩
    · right; right; right; left
      refine ⟨hge, ?_⟩
      rw [h2, checkpoint2]
      have hcast : ((l₂ + d : ℕ) : ZMod n) = ((l₂ + d - n : ℕ) : ZMod n) := by
        rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_self]
        ring
      rw [hcast]
  · right; right; right; right; left; exact h3
  · right; right; right; right; right; exact h4

/-- State `(d, d)` is always acceptable when `l₁, l₂ < n`. -/
lemma isAcceptable_dd {n d l₁ l₂ : ℕ} (hl₁ : l₁ < n) (hl₂ : l₂ < n) :
    IsAcceptable n d l₁ l₂ ((d : ZMod n), (d : ZMod n)) := by
  rw [isAcceptable_iff]
  exact ⟨fun ⟨_, h⟩ ↦ not_occupiesNode_self_of_lt hl₂ h,
    fun ⟨h, _⟩ ↦ not_occupiesNode_self_of_lt hl₁ h⟩

/-- State `(d, d)` is a collapse state if and only if `d < l₁` and `d < l₂`. -/
lemma isCollapse_dd_iff {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁ : l₁ < n)
    (hl₂ : l₂ < n) :
    IsCollapse n d l₁ l₂ ((d : ZMod n), (d : ZMod n)) ↔ d < l₁ ∧ d < l₂ := by
  have : NeZero n := ⟨by omega⟩
  rw [isCollapse_iff_delay, delay1_d_iff hd0 hd hl₂, delay2_d_iff hd0 hd hl₁,
    ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

/-- When `d < l₁` and `d < l₂`, `(d, d)` is an acceptable collapse state. -/
lemma isCollapse_dd {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁d : d < l₁)
    (hl₁ : l₁ < n) (hl₂d : d < l₂) (hl₂ : l₂ < n) :
    IsAcceptable n d l₁ l₂ ((d : ZMod n), (d : ZMod n)) ∧
      IsCollapse n d l₁ l₂ ((d : ZMod n), (d : ZMod n)) :=
  ⟨isAcceptable_dd hl₁ hl₂, (isCollapse_dd_iff hd0 hd hl₁ hl₂).mpr ⟨hl₁d, hl₂d⟩⟩

/-- State `(0, 0)` is always acceptable when `l₁, l₂ < n`. -/
lemma isAcceptable_zero_zero {n d l₁ l₂ : ℕ} (hl₁ : l₁ < n) (hl₂ : l₂ < n) :
    IsAcceptable n d l₁ l₂ (0, 0) := by
  rw [isAcceptable_iff]
  refine ⟨fun ⟨h, _⟩ ↦ ?_, fun ⟨_, h⟩ ↦ ?_⟩
  · rw [← Nat.cast_zero] at h; exact not_occupiesNode_self_of_lt hl₁ h
  · rw [← Nat.cast_zero] at h; exact not_occupiesNode_self_of_lt hl₂ h

/-- When `n - d < l₁` and `n - d < l₂`, `(0, 0)` is an acceptable collapse state. -/
lemma isCollapse_zero_zero {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₁d : n - d < l₁) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₂d : n - d < l₂) :
    IsAcceptable n d l₁ l₂ (0, 0) ∧ IsCollapse n d l₁ l₂ (0, 0) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨isAcceptable_zero_zero hl₁ hl₂, ?_⟩
  rw [isCollapse_iff_delay, delay1_zero_iff hd0 hd hl₂0 hl₂, delay2_zero_iff hd0 hd hl₁0 hl₁,
    val_zero_sub_natCast hd0 (by omega)]
  exact ⟨hl₂d, hl₁d⟩

/-- No state can be a collapse state when `l₁ ≤ d` or `l₂ ≤ d`. -/
lemma not_isCollapse_of_le {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hle : l₁ ≤ d ∨ l₂ ≤ d)
    (s : ZMod n × ZMod n) :
    ¬IsCollapse n d l₁ l₂ s := by
  have : NeZero n := ⟨by omega⟩
  rcases s with ⟨x, y⟩
  rw [isCollapse_iff_delay]
  rintro ⟨hd1, hd2⟩
  rcases (delay1_iff n d l₂ (x, y)).mp hd1 with ⟨hs1, _⟩ | ⟨hs1, _⟩ <;>
    rcases (delay2_iff n d l₁ (x, y)).mp hd2 with ⟨hs2, _⟩ | ⟨hs2, _⟩
  · subst hs1 hs2
    rw [delay2_d_iff hd0 hd hl₁, ZMod.val_zero] at hd2
    omega
  · subst hs1 hs2
    rw [delay1_zero_iff hd0 hd hl₂0 hl₂, val_zero_sub_natCast hd0 (by omega)] at hd1
    rw [delay2_zero_iff hd0 hd hl₁0 hl₁, val_zero_sub_natCast hd0 (by omega)] at hd2
    omega
  · subst hs1 hs2
    rw [delay1_d_iff hd0 hd hl₂, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hd1
    rw [delay2_d_iff hd0 hd hl₁, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hd2
    omega
  · subst hs1 hs2
    rw [delay1_d_iff hd0 hd hl₂, ZMod.val_zero] at hd1
    omega

/-- No initial state enters collapse when `l₁ ≤ d` or `l₂ ≤ d`. -/
lemma not_entersCollapse_of_le {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hle : l₁ ≤ d ∨ l₂ ≤ d)
    (s : ZMod n × ZMod n) :
    ¬EntersCollapse n d l₁ l₂ s := by
  rw [entersCollapse_def]
  rintro ⟨t₀, ht₀⟩
  exact not_isCollapse_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ hle _ ht₀

/-- **Lemma 4** (`archiv-OM-27_11_20.tex`, line 117): an acceptable collapse state exists if and
only if `l₁ > d` and `l₂ > d`. -/
theorem lemma4_exists_collapse_iff {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) :
    (∃ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s ∧ IsCollapse n d l₁ l₂ s) ↔
      d < l₁ ∧ d < l₂ := by
  constructor
  · rintro ⟨s, _, hcol⟩
    by_contra hnot
    have hle : l₁ ≤ d ∨ l₂ ≤ d := by omega
    exact not_isCollapse_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ hle s hcol
  · rintro ⟨hl₁d, hl₂d⟩
    exact ⟨((d : ZMod n), (d : ZMod n)), isCollapse_dd hd0 hd hl₁d hl₁ hl₂d hl₂⟩

/-- Checkpoint reduction theorem: every acceptable initial state either enters free motion, enters
collapse, or reaches an acceptable periodic checkpoint lying on the same limit cycle (with equal
average speeds and minimal period). -/
theorem classify_by_checkpoints {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n)
    {s : ZMod n × ZMod n} (hs : IsAcceptable n d l₁ l₂ s) :
    EntersFreeMotion n d l₁ l₂ s ∨ EntersCollapse n d l₁ l₂ s ∨
      ∃ c : ZMod n × ZMod n, IsCheckpoint n d l₁ l₂ c ∧ IsAcceptable n d l₁ l₂ c ∧
        c ∈ periodicPts (step n d l₁ l₂) ∧
        (∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = c) ∧
        avgSpeed1 n d l₁ l₂ s = avgSpeed1 n d l₁ l₂ c ∧
        avgSpeed2 n d l₁ l₂ s = avgSpeed2 n d l₁ l₂ c ∧
        limitPeriod n d l₁ l₂ s = limitPeriod n d l₁ l₂ c := by
  set p := limitPoint n d l₁ l₂ s
  by_cases hfree : IsFreeMotion n d l₁ l₂ p
  · left
    rw [entersFreeMotion_def]
    exact ⟨limitTime n d l₁ l₂ s, by rwa [← limitPoint_def]⟩
  · by_cases hcol : IsCollapse n d l₁ l₂ p
    · right; left
      rw [entersCollapse_def]
      exact ⟨limitTime n d l₁ l₂ s, by rwa [← limitPoint_def]⟩
    · right; right
      set T := limitPeriod n d l₁ l₂ s
      have hT : 0 < T := limitPeriod_pos n d l₁ l₂ s
      have hp_per : IsPeriodicPt (step n d l₁ l₂) T p := by
        dsimp [T, p]
        rw [limitPeriod_def]
        exact isPeriodicPt_minimalPeriod (step n d l₁ l₂) _
      obtain ⟨t₀, _, hchk⟩ :=
        lemma3_periodic_orbit_checkpoint hd0 hd hl₁0 hl₁ hl₂0 hl₂ hT hp_per hfree hcol
      set c := (step n d l₁ l₂)^[t₀] p
      have hc_reach : (step n d l₁ l₂)^[t₀ + limitTime n d l₁ l₂ s] s = c := by
        rw [iterate_add_apply, ← limitPoint_def]
      have hc_acc : IsAcceptable n d l₁ l₂ c :=
        hc_reach ▸ isAcceptable_iterate_step hl₁ hl₂ hs _
      have hp_mem : p ∈ periodicPts (step n d l₁ l₂) := limitPoint_mem_periodicPts n d l₁ l₂ s
      have hc_mem : c ∈ periodicPts (step n d l₁ l₂) := by
        rw [mem_periodicPts]
        exact ⟨T, hT, hp_per.apply_iterate t₀⟩
      have hmin_c : minimalPeriod (step n d l₁ l₂) c = T := by
        dsimp [c, T]
        rw [minimalPeriod_apply_iterate hp_mem, limitPeriod_def]
      have hper_c : IsPeriodicPt (step n d l₁ l₂) T c := by
        rw [← hmin_c]
        exact isPeriodicPt_minimalPeriod _ _
      have havg_s := avgSpeed_eq_of_reach_isPeriodicPt hT hc_reach hper_c
      have havg_c := avgSpeed_eq_of_reach_isPeriodicPt hT (rfl : (step n d l₁ l₂)^[0] c = c) hper_c
      have hlp_c : limitPeriod n d l₁ l₂ c = T := by
        rw [limitPeriod_eq_minimalPeriod_of_mem_periodicPts hc_mem, hmin_c]
      exact ⟨c, hchk, hc_acc, hc_mem, ⟨t₀ + limitTime n d l₁ l₂ s, hc_reach⟩,
        havg_s.1.trans havg_c.1.symm, havg_s.2.trans havg_c.2.symm, hlp_c.symm⟩

end Lemma2And3And4

end Papers.arxiv_2104_09464
