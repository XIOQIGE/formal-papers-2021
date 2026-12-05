module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. V. Yashina, A. G. Tatashev, M. J. Fomina, "Discrete two-countour system with one-directional
motion", arXiv:2104.09464, https://arxiv.org/abs/2104.09464. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2104_09464.Lemmas

import Mathlib.Tactic.Ring

/-!
# Discrete Two-Contour System: Swap Symmetry and Checkpoint Transition Arcs

This module establishes the coordinate-swap symmetry $(\alpha_1, \alpha_2) \leftrightarrow
(\alpha_2, \alpha_1)$, $l_1 \leftrightarrow l_2$ and proves the elementary
checkpoint-to-checkpoint and checkpoint-to-collapse transition arcs used across Section 4
(`Theorems 1–25`) of M. V. Yashina, A. G. Tatashev, and M. J. Fomina, *Discrete two-countour
system with one-directional motion* (`arXiv:2104.09464`,
`archiv-OM-27_11_20.tex`).

## Main declarations

- `Papers.arxiv_2104_09464.step_swap`, `Papers.arxiv_2104_09464.iterate_step_swap`,
  `Papers.arxiv_2104_09464.totalMove1_swap`, `Papers.arxiv_2104_09464.totalMove2_swap`,
  `Papers.arxiv_2104_09464.isFreeMotion_swap`,
  `Papers.arxiv_2104_09464.entersFreeMotion_swap`, `Papers.arxiv_2104_09464.isCollapse_swap`,
  `Papers.arxiv_2104_09464.entersCollapse_swap`: symmetry between contours `1` and `2`.
- `Papers.arxiv_2104_09464.c1_to_c2_of_le`, `Papers.arxiv_2104_09464.c1_to_c2_of_gt`,
  `Papers.arxiv_2104_09464.c1_to_c3`, `Papers.arxiv_2104_09464.c1_to_dd`: transitions out of
  `checkpoint1 = (l₁ + d, 0)`.
- `Papers.arxiv_2104_09464.c2_to_c1_of_le`, `Papers.arxiv_2104_09464.c2_to_c1_of_gt`,
  `Papers.arxiv_2104_09464.c2_to_c4_of_le`, `Papers.arxiv_2104_09464.c2_to_c4_of_gt`,
  `Papers.arxiv_2104_09464.c2_to_c3_of_gt`, `Papers.arxiv_2104_09464.c2_to_dd_of_le`,
  `Papers.arxiv_2104_09464.c2_to_dd_of_gt`: transitions out of `checkpoint2 = (0, l₂ + d)`.
- `Papers.arxiv_2104_09464.c3_to_c4`, `Papers.arxiv_2104_09464.c4_to_c3_of_le`: transitions
  between `checkpoint3 = (l₁, d)` and `checkpoint4 = (d, l₂)`.
- `Papers.arxiv_2104_09464.c4_to_c1`, `Papers.arxiv_2104_09464.c4_to_c2`,
  `Papers.arxiv_2104_09464.c4_to_c3`, `Papers.arxiv_2104_09464.c4_free_of_lt_2d`: transitions
  out of `checkpoint4 = (d, l₂)` when $l_1 \le d < l_2$.

## Source correspondence

- Section 2 symmetry (line 82): `step_swap`, `iterate_step_swap`.
- Section 4 proof segment transitions (lines 142–1432): `c1_to_c2_of_le`–`c4_free_of_lt_2d`.

## Formalization Notes

None (provides exact transition arcs verifying both valid and repaired Section 4 regimes).
-/

public section

namespace Papers.arxiv_2104_09464

open Function

section SegmentHelpers

private lemma seg_comp {n d l₁ l₂ m₁ m₂ a₁ a₂ b₁ b₂ : ℕ}
    {s₀ s₁ s₂ : ZMod n × ZMod n}
    (h1 : (step n d l₁ l₂)^[m₁] s₀ = s₁ ∧
      totalMove1 n d l₁ l₂ m₁ s₀ = a₁ ∧ totalMove2 n d l₁ l₂ m₁ s₀ = b₁)
    (h2 : (step n d l₁ l₂)^[m₂] s₁ = s₂ ∧
      totalMove1 n d l₁ l₂ m₂ s₁ = a₂ ∧ totalMove2 n d l₁ l₂ m₂ s₁ = b₂) :
    (step n d l₁ l₂)^[m₁ + m₂] s₀ = s₂ ∧
      totalMove1 n d l₁ l₂ (m₁ + m₂) s₀ = a₁ + a₂ ∧
      totalMove2 n d l₁ l₂ (m₁ + m₂) s₀ = b₁ + b₂ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm m₁ m₂, iterate_add_apply, h1.1, h2.1]
  · rw [totalMove1_add, h1.1, h1.2.1, h2.2.1]
  · rw [totalMove2_add, h1.1, h1.2.2, h2.2.2]

private lemma natCast_ne_zero_and_ne_d {n d a : ℕ} (ha0 : 0 < a) (han : a < n) (hdn : d < n)
    (had : a ≠ d) :
    (a : ZMod n) ≠ 0 ∧ (a : ZMod n) ≠ (d : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨?_, ?_⟩
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt han, ZMod.val_zero] at hv
    omega
  · intro h
    exact had ((natCast_eq_natCast_iff_of_lt han hdn).mp h)

private lemma not_delay1_natCast {n d l₂ a : ℕ} (y : ZMod n) (ha0 : 0 < a) (han : a < n)
    (hdn : d < n) (had : a ≠ d) :
    ¬Delay1 n d l₂ ((a : ZMod n), y) :=
  have h := natCast_ne_zero_and_ne_d ha0 han hdn had
  not_delay1_of_ne h.1 h.2

private lemma not_delay2_natCast {n d l₁ a : ℕ} (x : ZMod n) (ha0 : 0 < a) (han : a < n)
    (hdn : d < n) (had : a ≠ d) :
    ¬Delay2 n d l₁ (x, (a : ZMod n)) :=
  have h := natCast_ne_zero_and_ne_d ha0 han hdn had
  not_delay2_of_ne h.1 h.2

private lemma open_step_ne {n d a₁ a₂ j : ℕ} (hdn : d < n)
    (h10 : 0 < a₁ + j) (h1n : a₁ + j < n) (h1d : a₁ + j ≠ d)
    (h20 : 0 < a₂ + j) (h2n : a₂ + j < n) (h2d : a₂ + j ≠ d) :
    (a₁ : ZMod n) + (j : ZMod n) ≠ 0 ∧ (a₁ : ZMod n) + (j : ZMod n) ≠ (d : ZMod n) ∧
      (a₂ : ZMod n) + (j : ZMod n) ≠ 0 ∧ (a₂ : ZMod n) + (j : ZMod n) ≠ (d : ZMod n) := by
  have c1 := natCast_ne_zero_and_ne_d h10 h1n hdn h1d
  have c2 := natCast_ne_zero_and_ne_d h20 h2n hdn h2d
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact ⟨c1.1, c1.2, c2.1, c2.2⟩

private lemma open_step_zero_ne {n d a₂ j : ℕ} (hdn : d < n)
    (hj0 : 0 < j) (hjn : j < n) (hjd : j ≠ d)
    (h20 : 0 < a₂ + j) (h2n : a₂ + j < n) (h2d : a₂ + j ≠ d) :
    (0 : ZMod n) + (j : ZMod n) ≠ 0 ∧ (0 : ZMod n) + (j : ZMod n) ≠ (d : ZMod n) ∧
      (a₂ : ZMod n) + (j : ZMod n) ≠ 0 ∧ (a₂ : ZMod n) + (j : ZMod n) ≠ (d : ZMod n) := by
  have c1 := natCast_ne_zero_and_ne_d hj0 hjn hdn hjd
  have c2 := natCast_ne_zero_and_ne_d h20 h2n hdn h2d
  rw [zero_add, ← Nat.cast_add]
  exact ⟨c1.1, c1.2, c2.1, c2.2⟩

private lemma not_delay2_zero_of_add_le {n d l₁ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₁d : l₁ + d ≤ n) (y : ZMod n) :
    ¬Delay2 n d l₁ (0, y) := by
  have : NeZero n := ⟨by omega⟩
  by_cases hy0 : y = 0
  · subst hy0
    rw [delay2_zero_iff hd0 hd hl₁0 hl₁, ← Nat.cast_zero, val_sub_natCast_of_lt hd0 (by omega)]
    omega
  · by_cases hyd : y = (d : ZMod n)
    · subst hyd
      rw [delay2_d_iff hd0 hd hl₁, ZMod.val_zero]
      omega
    · exact not_delay2_of_ne hy0 hyd

private lemma wait1_zero_of_ge_d (n d l₁ l₂ y₀ m : ℕ) (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₁d : l₁ + d ≤ n)
    (hdy : d ≤ y₀) (hle : y₀ + m ≤ l₂ + d) :
    (step n d l₁ l₂)^[m] (0, (y₀ : ZMod n)) = (0, ((y₀ + m : ℕ) : ZMod n)) ∧
      totalMove1 n d l₁ l₂ m (0, (y₀ : ZMod n)) = 0 ∧
      totalMove2 n d l₁ l₂ m (0, (y₀ : ZMod n)) = m := by
  have : NeZero n := ⟨by omega⟩
  have hseg := iterate_step_wait1 (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      0 (y₀ : ZMod n) m fun j hj ↦ by
    refine ⟨?_, not_delay2_zero_of_add_le hd0 hd hl₁0 hl₁ hl₁d _⟩
    rw [delay1_zero_iff hd0 hd hl₂0 hl₂, ← Nat.cast_add,
      val_sub_natCast_of_le (by omega) (by omega)]
    omega
  simpa only [Nat.cast_add] using hseg

private lemma wait1_zero_of_lt_d (n d l₁ l₂ y₀ m : ℕ) (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₁d : l₁ + d ≤ n)
    (hym : y₀ + m ≤ d) (hle : n + y₀ + m - d ≤ l₂) :
    (step n d l₁ l₂)^[m] (0, (y₀ : ZMod n)) = (0, ((y₀ + m : ℕ) : ZMod n)) ∧
      totalMove1 n d l₁ l₂ m (0, (y₀ : ZMod n)) = 0 ∧
      totalMove2 n d l₁ l₂ m (0, (y₀ : ZMod n)) = m := by
  have : NeZero n := ⟨by omega⟩
  have hseg := iterate_step_wait1 (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      0 (y₀ : ZMod n) m fun j hj ↦ by
    refine ⟨?_, not_delay2_zero_of_add_le hd0 hd hl₁0 hl₁ hl₁d _⟩
    rw [delay1_zero_iff hd0 hd hl₂0 hl₂, ← Nat.cast_add,
      val_sub_natCast_of_lt (by omega) (by omega)]
    omega
  simpa only [Nat.cast_add] using hseg

private lemma wait1_d_of_lt (n d l₁ l₂ y₀ m : ℕ) (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁ : l₁ < n) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hy0 : 1 ≤ y₀) (hle : y₀ + m ≤ l₂) :
    (step n d l₁ l₂)^[m] ((d : ZMod n), (y₀ : ZMod n)) =
      ((d : ZMod n), ((y₀ + m : ℕ) : ZMod n)) ∧
      totalMove1 n d l₁ l₂ m ((d : ZMod n), (y₀ : ZMod n)) = 0 ∧
      totalMove2 n d l₁ l₂ m ((d : ZMod n), (y₀ : ZMod n)) = m := by
  have : NeZero n := ⟨by omega⟩
  have hseg := iterate_step_wait1 (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      (d : ZMod n) (y₀ : ZMod n) m fun j hj ↦ by
    refine ⟨?_, ?_⟩
    · rw [delay1_d_iff hd0 hd hl₂, ← Nat.cast_add, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · by_cases hyd : y₀ + j = d
      · rw [← Nat.cast_add, hyd, delay2_d_iff hd0 hd hl₁, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [← Nat.cast_add]
        exact not_delay2_natCast (d : ZMod n) (by omega) (by omega) (by omega) hyd
  simpa only [Nat.cast_add] using hseg

private lemma wait2_d_of_lt (n d l₁ l₂ x₀ m : ℕ) (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁ : l₁ < n) (hx0 : 1 ≤ x₀) (hle : x₀ + m ≤ l₁) (hdx : x₀ + m ≤ d) :
    (step n d l₁ l₂)^[m] ((x₀ : ZMod n), (d : ZMod n)) =
      (((x₀ + m : ℕ) : ZMod n), (d : ZMod n)) ∧
      totalMove1 n d l₁ l₂ m ((x₀ : ZMod n), (d : ZMod n)) = m ∧
      totalMove2 n d l₁ l₂ m ((x₀ : ZMod n), (d : ZMod n)) = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hseg := iterate_step_wait2 (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      (x₀ : ZMod n) (d : ZMod n) m fun j hj ↦ by
    refine ⟨?_, ?_⟩
    · rw [← Nat.cast_add]
      exact not_delay1_natCast (d : ZMod n) (by omega) (by omega) (by omega) (by omega)
    · rw [delay2_d_iff hd0 hd hl₁, ← Nat.cast_add, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
      omega
  simpa only [Nat.cast_add] using hseg

end SegmentHelpers

section SwapSymmetry

lemma delay1_swap (n d l₁ : ℕ) (s : ZMod n × ZMod n) :
    Delay1 n d l₁ (Prod.swap s) ↔ Delay2 n d l₁ s := by
  rw [delay1_iff, delay2_iff, Prod.fst_swap, Prod.snd_swap, or_comm]

lemma delay2_swap (n d l₂ : ℕ) (s : ZMod n × ZMod n) :
    Delay2 n d l₂ (Prod.swap s) ↔ Delay1 n d l₂ s := by
  rw [delay2_iff, delay1_iff, Prod.fst_swap, Prod.snd_swap, or_comm]

lemma step_swap (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    Prod.swap (step n d l₁ l₂ s) = step n d l₂ l₁ (Prod.swap s) := by
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_swap, step_snd, step_fst, delay1_swap]
  · simp only [Prod.snd_swap, step_fst, step_snd, delay2_swap]

lemma iterate_step_swap (n d l₁ l₂ t : ℕ) (s : ZMod n × ZMod n) :
    Prod.swap ((step n d l₁ l₂)^[t] s) = (step n d l₂ l₁)^[t] (Prod.swap s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', step_swap, ih, iterate_succ_apply']

lemma moveCount1_swap (n d l₁ : ℕ) (s : ZMod n × ZMod n) :
    moveCount1 n d l₁ (Prod.swap s) = moveCount2 n d l₁ s := by
  rw [moveCount1_def, moveCount2_def]
  simp only [delay1_swap]

lemma moveCount2_swap (n d l₂ : ℕ) (s : ZMod n × ZMod n) :
    moveCount2 n d l₂ (Prod.swap s) = moveCount1 n d l₂ s := by
  rw [moveCount2_def, moveCount1_def]
  simp only [delay2_swap]

lemma totalMove1_swap (n d l₁ l₂ T : ℕ) (s : ZMod n × ZMod n) :
    totalMove1 n d l₂ l₁ T (Prod.swap s) = totalMove2 n d l₁ l₂ T s := by
  simp only [totalMove1_def, totalMove2_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← iterate_step_swap, moveCount1_swap]

lemma totalMove2_swap (n d l₁ l₂ T : ℕ) (s : ZMod n × ZMod n) :
    totalMove2 n d l₂ l₁ T (Prod.swap s) = totalMove1 n d l₁ l₂ T s := by
  simp only [totalMove1_def, totalMove2_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← iterate_step_swap, moveCount2_swap]

lemma isFreeMotion_swap (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    IsFreeMotion n d l₂ l₁ (Prod.swap s) ↔ IsFreeMotion n d l₁ l₂ s := by
  simp only [isFreeMotion_def, ← iterate_step_swap, delay1_swap, delay2_swap, and_comm]

lemma entersFreeMotion_swap (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    EntersFreeMotion n d l₂ l₁ (Prod.swap s) ↔ EntersFreeMotion n d l₁ l₂ s := by
  simp only [entersFreeMotion_def, ← iterate_step_swap, isFreeMotion_swap]

lemma isCollapse_swap (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    IsCollapse n d l₂ l₁ (Prod.swap s) ↔ IsCollapse n d l₁ l₂ s := by
  simp only [isCollapse_iff_delay, delay1_swap, delay2_swap, and_comm]

lemma entersCollapse_swap (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    EntersCollapse n d l₂ l₁ (Prod.swap s) ↔ EntersCollapse n d l₁ l₂ s := by
  simp only [entersCollapse_def, ← iterate_step_swap, isCollapse_swap]

@[simp]
lemma swap_checkpoint1 (n d l₁ : ℕ) :
    Prod.swap (checkpoint1 n d l₁) = checkpoint2 n d l₁ :=
  rfl

@[simp]
lemma swap_checkpoint2 (n d l₂ : ℕ) :
    Prod.swap (checkpoint2 n d l₂) = checkpoint1 n d l₂ :=
  rfl

@[simp]
lemma swap_checkpoint3 (n d l₁ : ℕ) :
    Prod.swap (checkpoint3 n d l₁) = checkpoint4 n d l₁ :=
  rfl

@[simp]
lemma swap_checkpoint4 (n d l₂ : ℕ) :
    Prod.swap (checkpoint4 n d l₂) = checkpoint3 n d l₂ :=
  rfl

private lemma swap_dd (n d : ℕ) :
    Prod.swap ((d : ZMod n), (d : ZMod n)) = ((d : ZMod n), (d : ZMod n)) :=
  rfl

end SwapSymmetry

section Checkpoint1Arcs

private lemma c1_to_entry1 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₁d : l₁ + d ≤ n) :
    (step n d l₁ l₂)^[n - l₁ - d] (checkpoint1 n d l₁) =
      (0, ((n - l₁ - d : ℕ) : ZMod n)) ∧
      totalMove1 n d l₁ l₂ (n - l₁ - d) (checkpoint1 n d l₁) = n - l₁ - d ∧
      totalMove2 n d l₁ l₂ (n - l₁ - d) (checkpoint1 n d l₁) = n - l₁ - d := by
  have : NeZero n := ⟨by omega⟩
  rw [checkpoint1_def]
  have hseg := iterate_step_free (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      (((l₁ + d : ℕ) : ZMod n)) 0 (n - l₁ - d) fun j hj ↦ by
    have hlt1 : l₁ + d + j < n := by omega
    rw [zero_add]
    constructor
    · rw [← Nat.cast_add]
      exact not_delay1_natCast (j : ZMod n) (by omega) hlt1 (by omega) (by omega)
    · by_cases hj0 : j = 0
      · subst hj0
        rw [Nat.cast_zero, add_zero, delay2_zero_iff hd0 hd hl₁0 hl₁,
          show ((l₁ + d : ℕ) : ZMod n) - (d : ZMod n) = (l₁ : ZMod n) by push_cast; ring,
          ZMod.val_natCast, Nat.mod_eq_of_lt hl₁]
        omega
      · by_cases hjd : j = d
        · subst hjd
          rw [delay2_d_iff hd0 hd hl₁, ← Nat.cast_add, ZMod.val_natCast,
            Nat.mod_eq_of_lt hlt1]
          omega
        · exact not_delay2_natCast _ (by omega) (by omega) (by omega) hjd
  have hfst : ((l₁ + d : ℕ) : ZMod n) + ((n - l₁ - d : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, show l₁ + d + (n - l₁ - d) = n by omega, ZMod.natCast_self]
  rw [hfst, zero_add] at hseg
  exact hseg

/-- From `checkpoint1 = (l₁ + d, 0)`, when `l₁ + d ≤ n` and cluster `1` meets cluster `2`'s tail at
node `1` after passing `(0, n - l₁ - d)` (reaching `checkpoint2` on the first turn of cluster `2`),
`step^[l₂ + d] c1 = c2`. -/
lemma c1_to_c2_of_le {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₁d : l₁ + d ≤ n)
    (hcond : (l₂ + d ≤ n ∧ ((l₁ ≤ n - 2 * d ∧ n - 2 * d < l₁ + l₂) ∨
        (n - 2 * d < l₁ ∧ 2 * (n - d) < l₁ + l₂))) ∨
      (n < l₂ + d ∧ l₁ ≤ n - 2 * d)) :
    (step n d l₁ l₂)^[l₂ + d] (checkpoint1 n d l₁) = checkpoint2 n d l₂ ∧
      totalMove1 n d l₁ l₂ (l₂ + d) (checkpoint1 n d l₁) = n - l₁ - d ∧
      totalMove2 n d l₁ l₂ (l₂ + d) (checkpoint1 n d l₁) = l₂ + d := by
  have hl₁_sub : l₁ ≤ n - 2 * d := by omega
  have hsum : n - 2 * d < l₁ + l₂ := by
    rcases hcond with ⟨_, ⟨_, h⟩ | ⟨_, _⟩⟩ | ⟨_, _⟩ <;> [exact h; omega; omega]
  have h1 := c1_to_entry1 (l₂ := l₂) hd0 hd hl₁0 hl₁ hl₁d
  have h2 := wait1_zero_of_ge_d n d l₁ l₂ (n - l₁ - d) (l₁ + l₂ + 2 * d - n)
    hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d (by omega) (by omega)
  have hcomp := seg_comp h1 h2
  have heq1 : n - l₁ - d + (l₁ + l₂ + 2 * d - n) = l₂ + d := by omega
  have heq2 : n - l₁ - d + 0 = n - l₁ - d := by omega
  rw [heq1, heq2] at hcomp
  exact hcomp

/-- From `checkpoint1 = (l₁ + d, 0)`, when `l₁ + d ≤ n`, `n < l₂ + d`, and
`2 * (n - d) < l₁ + l₂`, `step^[l₂ + d - n] c1 = c2`. -/
lemma c1_to_c2_of_gt {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₁d : l₁ + d ≤ n)
    (hl₂d : n < l₂ + d) (hsum : 2 * (n - d) < l₁ + l₂) :
    (step n d l₁ l₂)^[l₂ + d - n] (checkpoint1 n d l₁) = checkpoint2 n d l₂ ∧
      totalMove1 n d l₁ l₂ (l₂ + d - n) (checkpoint1 n d l₁) = n - l₁ - d ∧
      totalMove2 n d l₁ l₂ (l₂ + d - n) (checkpoint1 n d l₁) = l₂ + d - n := by
  have : NeZero n := ⟨by omega⟩
  have h1 := c1_to_entry1 (l₂ := l₂) hd0 hd hl₁0 hl₁ hl₁d
  have h2 := wait1_zero_of_lt_d n d l₁ l₂ (n - l₁ - d) (l₁ + l₂ + 2 * d - 2 * n)
    hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d (by omega) (by omega)
  have hcomp := seg_comp h1 h2
  have hcast : ((n - l₁ - d + (l₁ + l₂ + 2 * d - 2 * n) : ℕ) : ZMod n) =
      ((l₂ + d : ℕ) : ZMod n) := by
    have heq : n - l₁ - d + (l₁ + l₂ + 2 * d - 2 * n) = l₂ + d - n := by omega
    rw [heq, Nat.cast_sub hl₂d.le, Nat.cast_add, ZMod.natCast_self]
    ring
  have heq1 : n - l₁ - d + (l₁ + l₂ + 2 * d - 2 * n) = l₂ + d - n := by omega
  have heq2 : n - l₁ - d + 0 = n - l₁ - d := by omega
  rw [hcast, heq1, heq2] at hcomp
  exact hcomp

private lemma c1_entry1_to_mid {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n)
    (hl₁gt : n - 2 * d < l₁) (hl₁_le : l₁ + d ≤ n) (hle : l₁ + l₂ ≤ 2 * (n - d)) :
    (step n d l₁ l₂)^[l₁ + 2 * d - n] (0, ((n - l₁ - d : ℕ) : ZMod n)) =
      (((l₁ + 2 * d - n : ℕ) : ZMod n), (d : ZMod n)) ∧
      totalMove1 n d l₁ l₂ (l₁ + 2 * d - n) (0, ((n - l₁ - d : ℕ) : ZMod n)) = l₁ + 2 * d - n ∧
      totalMove2 n d l₁ l₂ (l₁ + 2 * d - n) (0, ((n - l₁ - d : ℕ) : ZMod n)) =
        l₁ + 2 * d - n := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  have hlt_d : n - l₁ - d < d := by omega
  have hsum_d : n - l₁ - d + (l₁ + 2 * d - n) = d := by omega
  have hseg := iterate_step_free_open (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      0 ((n - l₁ - d : ℕ) : ZMod n) (l₁ + 2 * d - n)
    (fun _ ↦ by
      refine ⟨?_, not_delay2_zero_of_add_le hd0 hd hl₁0 hl₁ hl₁_le _⟩
      rw [delay1_zero_iff hd0 hd hl₂0 hl₂,
        val_sub_natCast_of_lt (a := n - l₁ - d) (b := d) hlt_d (by omega)]
      omega)
    (fun j hj0 hj ↦ by
      have h10 : 0 < j := by omega
      have h1n : j < n := by omega
      have h1d : j ≠ d := by omega
      have h20 : 0 < n - l₁ - d + j := by omega
      have h2n : n - l₁ - d + j < n := by omega
      have h2d : n - l₁ - d + j ≠ d := by omega
      exact open_step_zero_ne hdn h10 h1n h1d h20 h2n h2d)
  simpa only [zero_add, ← Nat.cast_add, hsum_d] using hseg

/-- From `checkpoint1 = (l₁ + d, 0)`, when `n - 2 * d < l₁ ≤ d` and `l₁ + l₂ ≤ 2 * (n - d)`,
`step^[n - d] c1 = c3`. -/
lemma c1_to_c3 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₁gt : n - 2 * d < l₁)
    (hl₁d : l₁ ≤ d) (hle : l₁ + l₂ ≤ 2 * (n - d)) :
    (step n d l₁ l₂)^[n - d] (checkpoint1 n d l₁) = checkpoint3 n d l₁ ∧
      totalMove1 n d l₁ l₂ (n - d) (checkpoint1 n d l₁) = n - d ∧
      totalMove2 n d l₁ l₂ (n - d) (checkpoint1 n d l₁) = d := by
  have : NeZero n := ⟨by omega⟩
  have h1 := c1_to_entry1 (l₂ := l₂) hd0 hd hl₁0 hl₁ (by omega)
  have h2 := c1_entry1_to_mid hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁gt (by omega) hle
  have h3 := wait2_d_of_lt n d l₁ l₂ (l₁ + 2 * d - n) (n - 2 * d)
    hd0 hd hl₁ (by omega) (by omega) (by omega)
  have hcomp := seg_comp (seg_comp h1 h2) h3
  have heq1 : n - l₁ - d + (l₁ + 2 * d - n) + (n - 2 * d) = n - d := by omega
  have heq2 : n - l₁ - d + (l₁ + 2 * d - n) + 0 = d := by omega
  have heq3 : l₁ + 2 * d - n + (n - 2 * d) = l₁ := by omega
  rw [heq1, heq2, heq3] at hcomp
  exact hcomp

/-- From `checkpoint1 = (l₁ + d, 0)`, when `n - 2 * d < l₁`, `d < l₁`, `l₁ + d ≤ n`, and
`l₁ + l₂ ≤ 2 * (n - d)`, `step^[n - l₁] c1 = (d, d)`. -/
lemma c1_to_dd {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₁gt : n - 2 * d < l₁)
    (hl₁d : d < l₁) (hl₁_le : l₁ + d ≤ n) (hle : l₁ + l₂ ≤ 2 * (n - d)) :
    (step n d l₁ l₂)^[n - l₁] (checkpoint1 n d l₁) = ((d : ZMod n), (d : ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  have h1 := c1_to_entry1 (l₂ := l₂) hd0 hd hl₁0 hl₁ hl₁_le
  have h2 := c1_entry1_to_mid hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁gt hl₁_le hle
  have h3 := wait2_d_of_lt n d l₁ l₂ (l₁ + 2 * d - n) (n - l₁ - d)
    hd0 hd hl₁ (by omega) (by omega) (by omega)
  have hcomp := seg_comp (seg_comp h1 h2) h3
  have heq1 : n - l₁ - d + (l₁ + 2 * d - n) + (n - l₁ - d) = n - l₁ := by omega
  have heq2 : l₁ + 2 * d - n + (n - l₁ - d) = d := by omega
  rw [heq1, heq2] at hcomp
  exact hcomp.1

/-- From `checkpoint1 = (l₁ + d, 0)`, when `n - 2 * d < l₁`, `l₁ + d ≤ n`, and `l₂ ≤ d`,
`step^[n - d] c1 = c3`. -/
lemma c1_to_c3_of_l2_le {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₁gt : n - 2 * d < l₁)
    (hl₁_le : l₁ + d ≤ n) (hl₂d : l₂ ≤ d) :
    (step n d l₁ l₂)^[n - d] (checkpoint1 n d l₁) = checkpoint3 n d l₁ ∧
      totalMove1 n d l₁ l₂ (n - d) (checkpoint1 n d l₁) = n - d ∧
      totalMove2 n d l₁ l₂ (n - d) (checkpoint1 n d l₁) = d := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  have h1 := c1_to_entry1 (l₂ := l₂) hd0 hd hl₁0 hl₁ hl₁_le
  have h2 := c1_entry1_to_mid hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁gt hl₁_le (by omega)
  have h3 := iterate_step_wait2 (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      ((l₁ + 2 * d - n : ℕ) : ZMod n) (d : ZMod n) (n - 2 * d) fun j hj ↦ by
    have hx_pos : 0 < l₁ + 2 * d - n + j := by omega
    have hx_lt : l₁ + 2 * d - n + j < n := by omega
    refine ⟨?_, ?_⟩
    · by_cases hxd : l₁ + 2 * d - n + j = d
      · rw [← Nat.cast_add, hxd, delay1_d_iff hd0 hd hl₂, ZMod.val_natCast,
          Nat.mod_eq_of_lt hdn]
        omega
      · rw [← Nat.cast_add]
        exact not_delay1_natCast (d : ZMod n) hx_pos hx_lt hdn hxd
    · rw [delay2_d_iff hd0 hd hl₁, ← Nat.cast_add, ZMod.val_natCast,
        Nat.mod_eq_of_lt hx_lt]
      omega
  have heq3 : ((l₁ + 2 * d - n : ℕ) : ZMod n) + ((n - 2 * d : ℕ) : ZMod n) = (l₁ : ZMod n) := by
    rw [← Nat.cast_add, show l₁ + 2 * d - n + (n - 2 * d) = l₁ by omega]
  rw [heq3] at h3
  have hcomp := seg_comp (seg_comp h1 h2) h3
  have heq1 : n - l₁ - d + (l₁ + 2 * d - n) + (n - 2 * d) = n - d := by omega
  have heq2 : n - l₁ - d + (l₁ + 2 * d - n) + 0 = d := by omega
  rw [heq1, heq2, ← checkpoint3_def] at hcomp
  exact hcomp

end Checkpoint1Arcs

section Checkpoint2Arcs

/-- Swap dual of `c1_to_c2_of_le`: `step^[l₁ + d] c2 = c1`. -/
lemma c2_to_c1_of_le {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₂d : l₂ + d ≤ n)
    (hcond : (l₁ + d ≤ n ∧ ((l₂ ≤ n - 2 * d ∧ n - 2 * d < l₁ + l₂) ∨
        (n - 2 * d < l₂ ∧ 2 * (n - d) < l₁ + l₂))) ∨
      (n < l₁ + d ∧ l₂ ≤ n - 2 * d)) :
    (step n d l₁ l₂)^[l₁ + d] (checkpoint2 n d l₂) = checkpoint1 n d l₁ ∧
      totalMove1 n d l₁ l₂ (l₁ + d) (checkpoint2 n d l₂) = l₁ + d ∧
      totalMove2 n d l₁ l₂ (l₁ + d) (checkpoint2 n d l₂) = n - l₂ - d := by
  have hcond' : (l₁ + d ≤ n ∧ ((l₂ ≤ n - 2 * d ∧ n - 2 * d < l₂ + l₁) ∨
      (n - 2 * d < l₂ ∧ 2 * (n - d) < l₂ + l₁))) ∨ (n < l₁ + d ∧ l₂ ≤ n - 2 * d) := by
    omega
  have hsw := c1_to_c2_of_le hd0 hd hl₂0 hl₂ hl₁0 hl₁ hl₂d hcond'
  refine ⟨Prod.swap_injective ?_, ?_, ?_⟩
  · rw [iterate_step_swap, swap_checkpoint2, hsw.1, swap_checkpoint1]
  · rw [← totalMove2_swap, swap_checkpoint2]
    exact hsw.2.2
  · rw [← totalMove1_swap, swap_checkpoint2]
    exact hsw.2.1

/-- Swap dual of `c1_to_c2_of_gt`: `step^[l₁ + d - n] c2 = c1`. -/
lemma c2_to_c1_of_gt {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₂d : l₂ + d ≤ n)
    (hl₁d : n < l₁ + d) (hsum : 2 * (n - d) < l₁ + l₂) :
    (step n d l₁ l₂)^[l₁ + d - n] (checkpoint2 n d l₂) = checkpoint1 n d l₁ ∧
      totalMove1 n d l₁ l₂ (l₁ + d - n) (checkpoint2 n d l₂) = l₁ + d - n ∧
      totalMove2 n d l₁ l₂ (l₁ + d - n) (checkpoint2 n d l₂) = n - l₂ - d := by
  have hsw := c1_to_c2_of_gt hd0 hd hl₂0 hl₂ hl₁0 hl₁ hl₂d hl₁d (by omega)
  refine ⟨Prod.swap_injective ?_, ?_, ?_⟩
  · rw [iterate_step_swap, swap_checkpoint2, hsw.1, swap_checkpoint1]
  · rw [← totalMove2_swap, swap_checkpoint2]
    exact hsw.2.2
  · rw [← totalMove1_swap, swap_checkpoint2]
    exact hsw.2.1

/-- Swap dual of `c1_to_c3`: when `n - 2 * d < l₂ ≤ d` and `l₁ + l₂ ≤ 2 * (n - d)`,
`step^[n - d] c2 = c4`. -/
lemma c2_to_c4_of_le {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₂gt : n - 2 * d < l₂)
    (hl₂d : l₂ ≤ d) (hle : l₁ + l₂ ≤ 2 * (n - d)) :
    (step n d l₁ l₂)^[n - d] (checkpoint2 n d l₂) = checkpoint4 n d l₂ ∧
      totalMove1 n d l₁ l₂ (n - d) (checkpoint2 n d l₂) = d ∧
      totalMove2 n d l₁ l₂ (n - d) (checkpoint2 n d l₂) = n - d := by
  have hsw := c1_to_c3 hd0 hd hl₂0 hl₂ hl₁0 hl₁ hl₂gt hl₂d (by omega)
  refine ⟨Prod.swap_injective ?_, ?_, ?_⟩
  · rw [iterate_step_swap, swap_checkpoint2, hsw.1, swap_checkpoint4]
  · rw [← totalMove2_swap, swap_checkpoint2]
    exact hsw.2.2
  · rw [← totalMove1_swap, swap_checkpoint2]
    exact hsw.2.1

/-- Swap dual of `c1_to_dd`: when `n - 2 * d < l₂`, `d < l₂`, `l₂ + d ≤ n`, and
`l₁ + l₂ ≤ 2 * (n - d)`, `step^[n - l₂] c2 = (d, d)`. -/
lemma c2_to_dd_of_le {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₂gt : n - 2 * d < l₂)
    (hl₂d : d < l₂) (hl₂_le : l₂ + d ≤ n) (hle : l₁ + l₂ ≤ 2 * (n - d)) :
    (step n d l₁ l₂)^[n - l₂] (checkpoint2 n d l₂) = ((d : ZMod n), (d : ZMod n)) := by
  have hsw := c1_to_dd hd0 hd hl₂0 hl₂ hl₁0 hl₁ hl₂gt hl₂d hl₂_le (by omega)
  exact Prod.swap_injective (by rw [iterate_step_swap, swap_checkpoint2, hsw, swap_dd])

private lemma c2_to_entry_gt {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₂d : n < l₂ + d) :
    (step n d l₁ l₂)^[n - l₂] (checkpoint2 n d l₂) =
      (((n - l₂ : ℕ) : ZMod n), (d : ZMod n)) ∧
      totalMove1 n d l₁ l₂ (n - l₂) (checkpoint2 n d l₂) = n - l₂ ∧
      totalMove2 n d l₁ l₂ (n - l₂) (checkpoint2 n d l₂) = n - l₂ := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  rw [checkpoint2_def]
  have hcast : ((l₂ + d : ℕ) : ZMod n) = ((l₂ + d - n : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hl₂d.le, Nat.cast_add, ZMod.natCast_self]; ring
  rw [hcast]
  have hsum_d : l₂ + d - n + (n - l₂) = d := by omega
  have hseg := iterate_step_free_open (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      0 ((l₂ + d - n : ℕ) : ZMod n) (n - l₂)
    (fun _ ↦ by
      refine ⟨?_, not_delay2_natCast 0 (by omega) (by omega) hdn (by omega)⟩
      rw [delay1_zero_iff hd0 hd hl₂0 hl₂,
        show ((l₂ + d - n : ℕ) : ZMod n) - (d : ZMod n) = (l₂ : ZMod n) by
          rw [Nat.cast_sub hl₂d.le, Nat.cast_add, ZMod.natCast_self]; ring,
        ZMod.val_natCast, Nat.mod_eq_of_lt hl₂]
      omega)
    (fun j hj0 hj ↦ by
      have h10 : 0 < j := by omega
      have h1n : j < n := by omega
      have h1d : j ≠ d := by omega
      have h20 : 0 < l₂ + d - n + j := by omega
      have h2n : l₂ + d - n + j < n := by omega
      have h2d : l₂ + d - n + j ≠ d := by omega
      exact open_step_zero_ne hdn h10 h1n h1d h20 h2n h2d)
  simpa only [zero_add, ← Nat.cast_add, hsum_d] using hseg

/-- From `checkpoint2 = (0, l₂ + d)`, when `n < l₂ + d` and `l₁ + l₂ ≤ n`, `step^[n - d] c2 = c4`.
-/
lemma c2_to_c4_of_gt {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₂d : n < l₂ + d) (hsum : l₁ + l₂ ≤ n) :
    (step n d l₁ l₂)^[n - d] (checkpoint2 n d l₂) = checkpoint4 n d l₂ ∧
      totalMove1 n d l₁ l₂ (n - d) (checkpoint2 n d l₂) = d ∧
      totalMove2 n d l₁ l₂ (n - d) (checkpoint2 n d l₂) = n - d := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  have hl₁d : l₁ ≤ d := by omega
  have h1 := c2_to_entry_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂d
  have h2 := iterate_step_free_open (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      ((n - l₂ : ℕ) : ZMod n) (d : ZMod n) (l₂ + d - n)
    (fun _ ↦ by
      refine ⟨not_delay1_natCast (d : ZMod n) (by omega) (by omega) hdn (by omega), ?_⟩
      rw [delay2_d_iff hd0 hd hl₁, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega)
    (fun j hj0 hj ↦ by
      have h10 : 0 < n - l₂ + j := by omega
      have h1n : n - l₂ + j < n := by omega
      have h1d : n - l₂ + j ≠ d := by omega
      have h20 : 0 < d + j := by omega
      have h2n : d + j < n := by omega
      have h2d : d + j ≠ d := by omega
      exact open_step_ne hdn h10 h1n h1d h20 h2n h2d)
  have heq1 : n - l₂ + (l₂ + d - n) = d := by omega
  have heq2 : d + (l₂ + d - n) = l₂ + 2 * d - n := by omega
  have h2' : (step n d l₁ l₂)^[l₂ + d - n] (((n - l₂ : ℕ) : ZMod n), (d : ZMod n)) =
      ((d : ZMod n), ((l₂ + 2 * d - n : ℕ) : ZMod n)) ∧
      totalMove1 n d l₁ l₂ (l₂ + d - n) (((n - l₂ : ℕ) : ZMod n), (d : ZMod n)) = l₂ + d - n ∧
      totalMove2 n d l₁ l₂ (l₂ + d - n) (((n - l₂ : ℕ) : ZMod n), (d : ZMod n)) =
        l₂ + d - n := by
    simpa only [← Nat.cast_add, heq1, heq2] using h2
  have h3 := wait1_d_of_lt n d l₁ l₂ (l₂ + 2 * d - n) (n - 2 * d)
    hd0 hd hl₁ hl₂ hl₁d (by omega) (by omega)
  have hcomp := seg_comp (seg_comp h1 h2') h3
  have hf1 : n - l₂ + (l₂ + d - n) + (n - 2 * d) = n - d := by omega
  have hf2 : n - l₂ + (l₂ + d - n) + 0 = d := by omega
  have hf3 : l₂ + 2 * d - n + (n - 2 * d) = l₂ := by omega
  rw [hf1, hf2, hf3] at hcomp
  exact hcomp

/-- Swap dual of `c1_to_c3_of_l2_le`: when `n - 2 * d < l₂`, `l₂ + d ≤ n`, and `l₁ ≤ d`,
`step^[n - d] c2 = c4`. -/
lemma c2_to_c4_of_mid {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₂gt : n - 2 * d < l₂)
    (hl₂_le : l₂ + d ≤ n) (hl₁d : l₁ ≤ d) :
    (step n d l₁ l₂)^[n - d] (checkpoint2 n d l₂) = checkpoint4 n d l₂ ∧
      totalMove1 n d l₁ l₂ (n - d) (checkpoint2 n d l₂) = d ∧
      totalMove2 n d l₁ l₂ (n - d) (checkpoint2 n d l₂) = n - d := by
  have hsw := c1_to_c3_of_l2_le hd0 hd hl₂0 hl₂ hl₁0 hl₁ hl₂gt hl₂_le hl₁d
  refine ⟨Prod.swap_injective ?_, ?_, ?_⟩
  · rw [iterate_step_swap, swap_checkpoint2, hsw.1, swap_checkpoint4]
  · rw [← totalMove2_swap, swap_checkpoint2]
    exact hsw.2.2
  · rw [← totalMove1_swap, swap_checkpoint2]
    exact hsw.2.1

/-- Unified transition from `checkpoint2 = (0, l₂ + d)` to `checkpoint4 = (d, l₂)` whenever
`n - 2 * d < l₂`, `l₁ ≤ d`, and `l₁ + l₂ ≤ n`. -/
lemma c2_to_c4 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₂gt : n - 2 * d < l₂)
    (hl₁d : l₁ ≤ d) (hle : l₁ + l₂ ≤ n) :
    (step n d l₁ l₂)^[n - d] (checkpoint2 n d l₂) = checkpoint4 n d l₂ ∧
      totalMove1 n d l₁ l₂ (n - d) (checkpoint2 n d l₂) = d ∧
      totalMove2 n d l₁ l₂ (n - d) (checkpoint2 n d l₂) = n - d := by
  rcases le_or_gt (l₂ + d) n with hl₂_le | hl₂_gt
  · exact c2_to_c4_of_mid hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂gt hl₂_le hl₁d
  · exact c2_to_c4_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂_gt hle

/-- From `checkpoint2 = (0, l₂ + d)`, when `n < l₂ + d`, `n < l₁ + l₂`, and `l₁ ≤ d`,
`step^[l₁] c2 = c3`. -/
lemma c2_to_c3_of_gt {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₂d : n < l₂ + d) (hsum : n < l₁ + l₂)
    (hl₁d : l₁ ≤ d) :
    (step n d l₁ l₂)^[l₁] (checkpoint2 n d l₂) = checkpoint3 n d l₁ ∧
      totalMove1 n d l₁ l₂ l₁ (checkpoint2 n d l₂) = l₁ ∧
      totalMove2 n d l₁ l₂ l₁ (checkpoint2 n d l₂) = n - l₂ := by
  have h1 := c2_to_entry_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂d
  have h2 := wait2_d_of_lt n d l₁ l₂ (n - l₂) (l₁ + l₂ - n)
    hd0 hd hl₁ (by omega) (by omega) (by omega)
  have hcomp := seg_comp h1 h2
  have heq1 : n - l₂ + (l₁ + l₂ - n) = l₁ := by omega
  have heq2 : n - l₂ + 0 = n - l₂ := by omega
  rw [heq1, heq2] at hcomp
  exact hcomp

/-- From `checkpoint2 = (0, l₂ + d)`, when `n < l₂ + d` and `d < l₁`,
`step^[d] c2 = (d, d)`. -/
lemma c2_to_dd_of_gt {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₂d : n < l₂ + d) (hl₁d : d < l₁) :
    (step n d l₁ l₂)^[d] (checkpoint2 n d l₂) = ((d : ZMod n), (d : ZMod n)) := by
  have h1 := c2_to_entry_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂d
  have h2 := wait2_d_of_lt n d l₁ l₂ (n - l₂) (d + l₂ - n)
    hd0 hd hl₁ (by omega) (by omega) (by omega)
  have hcomp := seg_comp h1 h2
  have heq1 : n - l₂ + (d + l₂ - n) = d := by omega
  rw [heq1] at hcomp
  exact hcomp.1

end Checkpoint2Arcs

section Checkpoint3And4Arcs

/-- From `checkpoint3 = (l₁, d)`, when `l₁ ≤ d` and `2 * d < l₁ + l₂`, `step^[l₂ - d] c3 = c4`. -/
lemma c3_to_c4 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁) (hl₁ : l₁ < n)
    (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hsum : 2 * d < l₁ + l₂) :
    (step n d l₁ l₂)^[l₂ - d] (checkpoint3 n d l₁) = checkpoint4 n d l₂ ∧
      totalMove1 n d l₁ l₂ (l₂ - d) (checkpoint3 n d l₁) = d - l₁ ∧
      totalMove2 n d l₁ l₂ (l₂ - d) (checkpoint3 n d l₁) = l₂ - d := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  rw [checkpoint3_def]
  have h1 := iterate_step_free_open (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      (l₁ : ZMod n) (d : ZMod n) (d - l₁)
    (fun hpos ↦ by
      refine ⟨not_delay1_natCast (d : ZMod n) hl₁0 hl₁ hdn (by omega), ?_⟩
      rw [delay2_d_iff hd0 hd hl₁, ZMod.val_natCast, Nat.mod_eq_of_lt hl₁]
      omega)
    (fun j hj0 hj ↦ by
      have h10 : 0 < l₁ + j := by omega
      have h1n : l₁ + j < n := by omega
      have h1d : l₁ + j ≠ d := by omega
      have h20 : 0 < d + j := by omega
      have h2n : d + j < n := by omega
      have h2d : d + j ≠ d := by omega
      exact open_step_ne hdn h10 h1n h1d h20 h2n h2d)
  have heq1 : l₁ + (d - l₁) = d := by omega
  have heq2 : d + (d - l₁) = 2 * d - l₁ := by omega
  have h1' : (step n d l₁ l₂)^[d - l₁] ((l₁ : ZMod n), (d : ZMod n)) =
      ((d : ZMod n), ((2 * d - l₁ : ℕ) : ZMod n)) ∧
      totalMove1 n d l₁ l₂ (d - l₁) ((l₁ : ZMod n), (d : ZMod n)) = d - l₁ ∧
      totalMove2 n d l₁ l₂ (d - l₁) ((l₁ : ZMod n), (d : ZMod n)) = d - l₁ := by
    simpa only [← Nat.cast_add, heq1, heq2] using h1
  have h2 := wait1_d_of_lt n d l₁ l₂ (2 * d - l₁) (l₁ + l₂ - 2 * d)
    hd0 hd hl₁ hl₂ hl₁d (by omega) (by omega)
  have hcomp := seg_comp h1' h2
  have hf1 : d - l₁ + (l₁ + l₂ - 2 * d) = l₂ - d := by omega
  have hf2 : d - l₁ + 0 = d - l₁ := by omega
  have hf3 : 2 * d - l₁ + (l₁ + l₂ - 2 * d) = l₂ := by omega
  rw [hf1, hf2, hf3] at hcomp
  exact hcomp

/-- Swap dual of `c3_to_c4`: when `l₂ ≤ d` and `2 * d < l₁ + l₂`, `step^[l₁ - d] c4 = c3`. -/
lemma c4_to_c3_of_le {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁ : l₁ < n)
    (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₂d : l₂ ≤ d) (hsum : 2 * d < l₁ + l₂) :
    (step n d l₁ l₂)^[l₁ - d] (checkpoint4 n d l₂) = checkpoint3 n d l₁ ∧
      totalMove1 n d l₁ l₂ (l₁ - d) (checkpoint4 n d l₂) = l₁ - d ∧
      totalMove2 n d l₁ l₂ (l₁ - d) (checkpoint4 n d l₂) = d - l₂ := by
  have hsw := c3_to_c4 hd0 hd hl₂0 hl₂ hl₁ hl₂d (by omega)
  refine ⟨Prod.swap_injective ?_, ?_, ?_⟩
  · rw [iterate_step_swap, swap_checkpoint4, hsw.1, swap_checkpoint3]
  · rw [← totalMove2_swap, swap_checkpoint4]
    exact hsw.2.2
  · rw [← totalMove1_swap, swap_checkpoint4]
    exact hsw.2.1

private lemma c4_to_entry {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁ : l₁ < n) (hl₂ : l₂ < n) (hl₂d : d < l₂) :
    (step n d l₁ l₂)^[n - l₂] (checkpoint4 n d l₂) = (((d + n - l₂ : ℕ) : ZMod n), 0) ∧
      totalMove1 n d l₁ l₂ (n - l₂) (checkpoint4 n d l₂) = n - l₂ ∧
      totalMove2 n d l₁ l₂ (n - l₂) (checkpoint4 n d l₂) = n - l₂ := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  rw [checkpoint4_def]
  have hseg := iterate_step_free_open (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      (d : ZMod n) (l₂ : ZMod n) (n - l₂)
    (fun _ ↦ by
      refine ⟨?_, not_delay2_natCast (d : ZMod n) (by omega) hl₂ hdn (by omega)⟩
      rw [delay1_d_iff hd0 hd hl₂, ZMod.val_natCast, Nat.mod_eq_of_lt hl₂]
      omega)
    (fun j hj0 hj ↦ by
      have h10 : 0 < d + j := by omega
      have h1n : d + j < n := by omega
      have h1d : d + j ≠ d := by omega
      have h20 : 0 < l₂ + j := by omega
      have h2n : l₂ + j < n := by omega
      have h2d : l₂ + j ≠ d := by omega
      exact open_step_ne hdn h10 h1n h1d h20 h2n h2d)
  have heq1 : d + (n - l₂) = d + n - l₂ := by omega
  have heq2 : l₂ + (n - l₂) = n := by omega
  simpa only [← Nat.cast_add, heq1, heq2, ZMod.natCast_self] using hseg

/-- From `checkpoint4 = (d, l₂)`, when `l₁ ≤ d < l₂` and `n < l₁ + l₂`, `step^[l₁] c4 = c1`. -/
lemma c4_to_c1 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁) (hl₁ : l₁ < n)
    (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂d : d < l₂) (hsum : n < l₁ + l₂) :
    (step n d l₁ l₂)^[l₁] (checkpoint4 n d l₂) = checkpoint1 n d l₁ ∧
      totalMove1 n d l₁ l₂ l₁ (checkpoint4 n d l₂) = l₁ ∧
      totalMove2 n d l₁ l₂ l₁ (checkpoint4 n d l₂) = n - l₂ := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  have h1 := c4_to_entry (l₁ := l₁) hd0 hd hl₁ hl₂ hl₂d
  have h2 := iterate_step_wait2 (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      ((d + n - l₂ : ℕ) : ZMod n) 0 (l₁ + l₂ - n) fun j hj ↦ by
    have hx_lt : d + n - l₂ + j < n := by omega
    refine ⟨?_, ?_⟩
    · rw [← Nat.cast_add]
      exact not_delay1_natCast 0 (by omega) hx_lt hdn (by omega)
    · rw [delay2_zero_iff hd0 hd hl₁0 hl₁, ← Nat.cast_add,
        val_sub_natCast_of_le (show d ≤ d + n - l₂ + j by omega) (by omega)]
      omega
  have heq1 : d + n - l₂ + (l₁ + l₂ - n) = l₁ + d := by omega
  have h2' : (step n d l₁ l₂)^[l₁ + l₂ - n] (((d + n - l₂ : ℕ) : ZMod n), 0) =
      checkpoint1 n d l₁ ∧
      totalMove1 n d l₁ l₂ (l₁ + l₂ - n) (((d + n - l₂ : ℕ) : ZMod n), 0) = l₁ + l₂ - n ∧
      totalMove2 n d l₁ l₂ (l₁ + l₂ - n) (((d + n - l₂ : ℕ) : ZMod n), 0) = 0 := by
    simpa only [← Nat.cast_add, heq1, checkpoint1_def] using h2
  have hcomp := seg_comp h1 h2'
  have hf1 : n - l₂ + (l₁ + l₂ - n) = l₁ := by omega
  have hf2 : n - l₂ + 0 = n - l₂ := by omega
  rw [hf1, hf2] at hcomp
  exact hcomp

private lemma c4_to_entry2 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂d : d < l₂) (hle : l₁ + l₂ ≤ n) :
    (step n d l₁ l₂)^[n - d] (checkpoint4 n d l₂) = (0, ((l₂ - d : ℕ) : ZMod n)) ∧
      totalMove1 n d l₁ l₂ (n - d) (checkpoint4 n d l₂) = n - d ∧
      totalMove2 n d l₁ l₂ (n - d) (checkpoint4 n d l₂) = n - d := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  have h1 := c4_to_entry (l₁ := l₁) hd0 hd hl₁ hl₂ hl₂d
  have hsum_bd : d + n - l₂ + (l₂ - d) = n := by omega
  have h2 := iterate_step_free (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      ((d + n - l₂ : ℕ) : ZMod n) 0 (l₂ - d) fun j hj ↦ by
    have hx_lt : d + n - l₂ + j < n := by omega
    rw [zero_add]
    constructor
    · rw [← Nat.cast_add]
      exact not_delay1_natCast (j : ZMod n) (by omega) hx_lt hdn (by omega)
    · by_cases hj0 : j = 0
      · subst hj0
        rw [Nat.cast_zero, add_zero, delay2_zero_iff hd0 hd hl₁0 hl₁,
          val_sub_natCast_of_le (a := d + n - l₂) (b := d) (by omega) (by omega)]
        omega
      · by_cases hjd : j = d
        · subst hjd
          rw [delay2_d_iff hd0 hd hl₁, ← Nat.cast_add, ZMod.val_natCast,
            Nat.mod_eq_of_lt hx_lt]
          omega
        · exact not_delay2_natCast _ (by omega) (by omega) hdn hjd
  have hfst : ((d + n - l₂ : ℕ) : ZMod n) + ((l₂ - d : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, hsum_bd, ZMod.natCast_self]
  rw [hfst, zero_add] at h2
  have hcomp := seg_comp h1 h2
  have heq : n - l₂ + (l₂ - d) = n - d := by omega
  rw [heq] at hcomp
  exact hcomp

/-- From `checkpoint4 = (d, l₂)`, when `l₁ ≤ d`, `2 * d ≤ l₂`, and `l₁ + l₂ ≤ n`,
`step^[n + d] c4 = c2`. -/
lemma c4_to_c2 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁) (hl₁ : l₁ < n)
    (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂ge : 2 * d ≤ l₂) (hle : l₁ + l₂ ≤ n) :
    (step n d l₁ l₂)^[n + d] (checkpoint4 n d l₂) = checkpoint2 n d l₂ ∧
      totalMove1 n d l₁ l₂ (n + d) (checkpoint4 n d l₂) = n - d ∧
      totalMove2 n d l₁ l₂ (n + d) (checkpoint4 n d l₂) = n + d := by
  have h1 := c4_to_entry2 hd0 hd hl₁0 hl₁ hl₂ hl₁d (by omega) hle
  have h2 := wait1_zero_of_ge_d n d l₁ l₂ (l₂ - d) (2 * d)
    hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) (by omega) (by omega)
  have hcomp := seg_comp h1 h2
  have heq1 : n - d + 2 * d = n + d := by omega
  have heq2 : n - d + 0 = n - d := by omega
  have heq3 : l₂ - d + 2 * d = l₂ + d := by omega
  rw [heq1, heq2, heq3] at hcomp
  exact hcomp

private lemma c4_to_mid3 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂d : d < l₂)
    (hl₂lt : l₂ < 2 * d) (hle : l₁ + l₂ ≤ n) :
    (step n d l₁ l₂)^[n + d - l₂] (checkpoint4 n d l₂) =
      (((2 * d - l₂ : ℕ) : ZMod n), (d : ZMod n)) ∧
      totalMove1 n d l₁ l₂ (n + d - l₂) (checkpoint4 n d l₂) = n + d - l₂ ∧
      totalMove2 n d l₁ l₂ (n + d - l₂) (checkpoint4 n d l₂) = n + d - l₂ := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  have h1 := c4_to_entry2 hd0 hd hl₁0 hl₁ hl₂ hl₁d hl₂d hle
  have hlt_d : l₂ - d < d := by omega
  have h2 := iterate_step_free_open (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      0 ((l₂ - d : ℕ) : ZMod n) (2 * d - l₂)
    (fun _ ↦ by
      refine ⟨?_, not_delay2_zero_of_add_le hd0 hd hl₁0 hl₁ (by omega) _⟩
      rw [delay1_zero_iff hd0 hd hl₂0 hl₂,
        val_sub_natCast_of_lt (a := l₂ - d) (b := d) hlt_d (by omega)]
      omega)
    (fun j hj0 hj ↦ by
      have h10 : 0 < j := by omega
      have h1n : j < n := by omega
      have h1d : j ≠ d := by omega
      have h20 : 0 < l₂ - d + j := by omega
      have h2n : l₂ - d + j < n := by omega
      have h2d : l₂ - d + j ≠ d := by omega
      exact open_step_zero_ne hdn h10 h1n h1d h20 h2n h2d)
  have heq_d : l₂ - d + (2 * d - l₂) = d := by omega
  have h2' : (step n d l₁ l₂)^[2 * d - l₂] (0, ((l₂ - d : ℕ) : ZMod n)) =
      (((2 * d - l₂ : ℕ) : ZMod n), (d : ZMod n)) ∧
      totalMove1 n d l₁ l₂ (2 * d - l₂) (0, ((l₂ - d : ℕ) : ZMod n)) = 2 * d - l₂ ∧
      totalMove2 n d l₁ l₂ (2 * d - l₂) (0, ((l₂ - d : ℕ) : ZMod n)) = 2 * d - l₂ := by
    simpa only [zero_add, ← Nat.cast_add, heq_d] using h2
  have hcomp := seg_comp h1 h2'
  have heq_tot : n - d + (2 * d - l₂) = n + d - l₂ := by omega
  rw [heq_tot] at hcomp
  exact hcomp

/-- From `checkpoint4 = (d, l₂)`, when `l₁ ≤ d < l₂ < 2 * d`, `2 * d < l₁ + l₂`, and
`l₁ + l₂ ≤ n`, `step^[n - d + l₁] c4 = c3`. -/
lemma c4_to_c3 {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁) (hl₁ : l₁ < n)
    (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂d : d < l₂) (hl₂lt : l₂ < 2 * d)
    (hgt : 2 * d < l₁ + l₂) (hle : l₁ + l₂ ≤ n) :
    (step n d l₁ l₂)^[n - d + l₁] (checkpoint4 n d l₂) = checkpoint3 n d l₁ ∧
      totalMove1 n d l₁ l₂ (n - d + l₁) (checkpoint4 n d l₂) = n - d + l₁ ∧
      totalMove2 n d l₁ l₂ (n - d + l₁) (checkpoint4 n d l₂) = n + d - l₂ := by
  have h1 := c4_to_mid3 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂d hl₂lt hle
  have h2 := wait2_d_of_lt n d l₁ l₂ (2 * d - l₂) (l₁ + l₂ - 2 * d)
    hd0 hd hl₁ (by omega) (by omega) (by omega)
  have hcomp := seg_comp h1 h2
  have hm_eq1 : n + d - l₂ + (l₁ + l₂ - 2 * d) = n - d + l₁ := by omega
  have hm_eq2 : 2 * d - l₂ + (l₁ + l₂ - 2 * d) = l₁ := by omega
  have hm_eq3 : n + d - l₂ + 0 = n + d - l₂ := by omega
  rw [hm_eq1, hm_eq2, hm_eq3] at hcomp
  exact hcomp

/-- When `l₁ ≤ d < l₂ < 2 * d` and `l₁ + l₂ ≤ 2 * d`, `checkpoint4 = (d, l₂)` is in free motion.
-/
lemma c4_free_of_lt_2d {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂d : d < l₂)
    (hl₂lt : l₂ < 2 * d) (hle : l₁ + l₂ ≤ 2 * d) :
    IsFreeMotion n d l₁ l₂ (checkpoint4 n d l₂) := by
  have : NeZero n := ⟨by omega⟩
  have hdn : d < n := by omega
  have h1 := c4_to_mid3 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂d hl₂lt (by omega)
  have h2 := iterate_step_free_open (n := n) (d := d) (l₁ := l₁) (l₂ := l₂)
      ((2 * d - l₂ : ℕ) : ZMod n) (d : ZMod n) (l₂ - d)
    (fun _ ↦ by
      refine ⟨not_delay1_natCast (d : ZMod n) (by omega) (by omega) hdn (by omega), ?_⟩
      rw [delay2_d_iff hd0 hd hl₁, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega)
    (fun j hj0 hj ↦ by
      have h10 : 0 < 2 * d - l₂ + j := by omega
      have h1n : 2 * d - l₂ + j < n := by omega
      have h1d : 2 * d - l₂ + j ≠ d := by omega
      have h20 : 0 < d + j := by omega
      have h2n : d + j < n := by omega
      have h2d : d + j ≠ d := by omega
      exact open_step_ne hdn h10 h1n h1d h20 h2n h2d)
  have heq1 : 2 * d - l₂ + (l₂ - d) = d := by omega
  have heq2 : d + (l₂ - d) = l₂ := by omega
  have h2' : (step n d l₁ l₂)^[l₂ - d] (((2 * d - l₂ : ℕ) : ZMod n), (d : ZMod n)) =
      checkpoint4 n d l₂ ∧
      totalMove1 n d l₁ l₂ (l₂ - d) (((2 * d - l₂ : ℕ) : ZMod n), (d : ZMod n)) = l₂ - d ∧
      totalMove2 n d l₁ l₂ (l₂ - d) (((2 * d - l₂ : ℕ) : ZMod n), (d : ZMod n)) = l₂ - d := by
    simpa only [← Nat.cast_add, heq1, heq2, checkpoint4_def] using h2
  have hcomp := seg_comp h1 h2'
  have heqn : n + d - l₂ + (l₂ - d) = n := by omega
  rw [heqn] at hcomp
  exact isFreeMotion_of_isPeriodicPt_of_totalMove (by omega) hcomp.1 hcomp.2.1 hcomp.2.2

end Checkpoint3And4Arcs

end Papers.arxiv_2104_09464
