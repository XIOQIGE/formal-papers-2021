module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. V. Yashina, A. G. Tatashev, M. J. Fomina, "Discrete two-countour system with one-directional
motion", arXiv:2104.09464, https://arxiv.org/abs/2104.09464. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2104_09464.RegimesPart1
public import Papers.arxiv_2104_09464.RegimesPart2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrete Two-Contour System: Regime Classification Part 3 (Theorems 17–25 and Section 5)

This module formalizes Subsections 4.17–4.25 (`Theorems 17–25`, lines 972–1444) and the global
scenario classification of Section 5 (lines 1449–1511) of M. V. Yashina, A. G. Tatashev, and
M. J. Fomina, *Discrete two-countour system with one-directional motion* (`arXiv:2104.09464`,
`archiv-OM-27_11_20.tex`).

## Main declarations

- `Papers.arxiv_2104_09464.theorem17`: **Theorem 17** (§4.17, generalized without
  redundant upper bounds $l_1, l_2 < 2d$) — free motion or collapse when $d < l_1$, $d < l_2$,
  and $l_1 + l_2 \le n - 2d$ (both realized).
- `Papers.arxiv_2104_09464.theorem18`: **Theorem 18** (§4.18, repaired $d < l_1$, generalized
  without $l_1 < 2d$) — free motion or collapse when $d < l_1$, $l_2 \ge 2d$, and
  $l_1 + l_2 \le n - 2d$ (both realized).
- `Papers.arxiv_2104_09464.theorem19_disj`, `Papers.arxiv_2104_09464.theorem19`:
  **Theorem 19** (§4.19) — free motion or collapse when $l_2 \ge 2d$ and
  $l_1 + l_2 \le n - 2d$, with both outcomes realized under the §4.19 heading $l_1 \ge 2d$.
- `Papers.arxiv_2104_09464.theorem20_21_sharp`, `Papers.arxiv_2104_09464.theorem20`,
  `Papers.arxiv_2104_09464.theorem21`: **Theorems 20–21** (§4.20–4.21, with `theorem20`
  generalized without $l_1 + l_2 \le n$) — collapse or $v = n / (l_1 + l_2 + 2d)$ when
  $l_1 \ge 2d$ (and sharply for $l_1 > d$), $l_2 \le n - 2d$, and $l_1 + l_2 > n - 2d$
  (both realized).
- `Papers.arxiv_2104_09464.theorem22_sharp`, `Papers.arxiv_2104_09464.theorem22`:
  **Theorem 22** (§4.22) — universal collapse when $l_1 \ge 2d$ (and sharply for $l_1 > d$),
  $l_1 \le n - 2d$, and $n - 2d < l_2 \le n - d$.
- `Papers.arxiv_2104_09464.theorem23`: **Theorem 23** (§4.23, repaired with $l_1 > d$) —
  universal collapse when $l_1 > d$ and $n - 2d < l_1 \le l_2 \le n - d$.
- `Papers.arxiv_2104_09464.theorem24`: **Theorem 24** (§4.24, repaired with $l_1 > d$) —
  universal collapse when $l_1 > d$, $n - 2d < l_1 \le n - d$, and $l_2 > n - d$.
- `Papers.arxiv_2104_09464.theorem25`: **Theorem 25** (§4.25) — universal collapse when
  $l_1 > n - d$ and $l_2 > n - d$.
- `Papers.arxiv_2104_09464.section5_classification`: complete partition of the standing
  parameter space $0 < d \le n / 2$, $0 < l_1 \le l_2 < n$ into the global asymptotic behavior
  scenarios.

## Source correspondence

- Theorems 17–25 (lines 977–1404): `theorem17`–`theorem25`.
- Section 5 Conclusion (lines 1479–1510): `section5_classification`.

## Formalization Notes

See `README.md#formalization-notes` (with compiling counterexamples in
`ErrataCounterexamples.lean`) for Theorems 18, 19, 23, 24, and Section 5 Scenario 6.
-/

public section

namespace Papers.arxiv_2104_09464

open Function

section Helpers

private lemma free_c2_of_le_sub' {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₂0 : 0 < l₂) (hle : l₁ + l₂ ≤ n - 2 * d) :
    IsAcceptable n d l₁ l₂ (checkpoint2 n d l₂) ∧
      IsFreeMotion n d l₁ l₂ (checkpoint2 n d l₂) := by
  have hsw := isFreeMotion_checkpoint1_of_le_sub (n := n) (d := d) (l₁ := l₂) (l₂ := l₁)
    hd0 hd hl₂0 hl₁0 (by omega)
  refine ⟨isAcceptable_checkpoint2 hd0 hd (by omega) (by omega) (by omega), ?_⟩
  rw [← swap_checkpoint1, isFreeMotion_swap]
  exact hsw.2

private lemma free_or_collapse_of_gt {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n)
    (hl₁d : d < l₁) (hl₂d : d < l₂) (hle : l₁ + l₂ ≤ n - 2 * d) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∨ EntersCollapse n d l₁ l₂ s) ∧
      (∃ s₁ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₁ ∧ EntersFreeMotion n d l₁ l₂ s₁) ∧
      (∃ s₂ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₂ ∧ EntersCollapse n d l₁ l₂ s₂) := by
  have hc1 := isFreeMotion_checkpoint1_of_le_sub hd0 hd hl₁0 hl₂0 hle
  have hc2 := free_c2_of_le_sub' hd0 hd hl₁0 hl₂0 hle
  have hdd := isCollapse_dd hd0 hd hl₁d hl₁ hl₂d hl₂
  refine ⟨?_, ⟨checkpoint1 n d l₁, hc1.1, (entersFreeMotion_def ..).mpr ⟨0, hc1.2⟩⟩,
    ⟨((d : ZMod n), (d : ZMod n)), hdd.1, (entersCollapse_def ..).mpr ⟨0, hdd.2⟩⟩⟩
  intro s hs
  rcases classify_by_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ hs with
    hfree | hcol | ⟨c, hchk, hc_acc, _, ⟨t₀, ht₀⟩, _, _, _⟩
  · exact Or.inl hfree
  · exact Or.inr hcol
  · rcases (isCheckpoint_iff n d l₁ l₂ c).mp hchk with rfl | rfl | rfl | rfl
    · exact Or.inl ((entersFreeMotion_def ..).mpr ⟨t₀, ht₀ ▸ hc1.2⟩)
    · exact Or.inl ((entersFreeMotion_def ..).mpr ⟨t₀, ht₀ ▸ hc2.2⟩)
    · exact absurd hc_acc (not_isAcceptable_checkpoint3 hd0 hd hl₁d hl₂d hl₁ hl₂)
    · exact absurd hc_acc (not_isAcceptable_checkpoint4 hd0 hd hl₁d hl₂d hl₁ hl₂)

private lemma universal_collapse_of_checkpoints {n d l₁ l₂ : ℕ} [NeZero n]
    (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n)
    (hsub : n - 2 * d < l₁ + l₂) (h2d : 2 * d < l₁ + l₂)
    (hl₁d : d < l₁) (hl₂d : d < l₂)
    (hc1 : IsAcceptable n d l₁ l₂ (checkpoint1 n d l₁) →
      ∃ t₁, IsCollapse n d l₁ l₂ ((step n d l₁ l₂)^[t₁] (checkpoint1 n d l₁)))
    (hc2 : IsAcceptable n d l₁ l₂ (checkpoint2 n d l₂) →
      ∃ t₂, IsCollapse n d l₁ l₂ ((step n d l₁ l₂)^[t₂] (checkpoint2 n d l₂))) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersCollapse n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 0 ∧ avgSpeed2 n d l₁ l₂ s = 0 := by
  intro s hs
  have hcol : EntersCollapse n d l₁ l₂ s := by
    rcases classify_by_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ hs with
      hfree | hcol | ⟨c, hchk, hc_acc, _, ⟨t₀, ht₀⟩, _, _, _⟩
    · exact absurd hfree (not_entersFreeMotion_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ hsub h2d s)
    · exact hcol
    · rcases (isCheckpoint_iff n d l₁ l₂ c).mp hchk with rfl | rfl | rfl | rfl
      · obtain ⟨t₁, ht₁⟩ := hc1 hc_acc
        exact (entersCollapse_def ..).mpr ⟨t₁ + t₀, by rw [iterate_add_apply, ht₀]; exact ht₁⟩
      · obtain ⟨t₂, ht₂⟩ := hc2 hc_acc
        exact (entersCollapse_def ..).mpr ⟨t₂ + t₀, by rw [iterate_add_apply, ht₀]; exact ht₂⟩
      · exact absurd hc_acc (not_isAcceptable_checkpoint3 hd0 hd hl₁d hl₂d hl₁ hl₂)
      · exact absurd hc_acc (not_isAcceptable_checkpoint4 hd0 hd hl₁d hl₂d hl₁ hl₂)
  exact ⟨hcol, avgSpeed_eq_zero_of_entersCollapse hcol⟩

private lemma two_cycle_data' {n d l₁ l₂ t₁ t₂ a₁ a₂ b₁ b₂ T A₁ A₂ : ℕ}
    {p q : ZMod n × ZMod n}
    (h1 : (step n d l₁ l₂)^[t₁] p = q ∧
      totalMove1 n d l₁ l₂ t₁ p = a₁ ∧ totalMove2 n d l₁ l₂ t₁ p = b₁)
    (h2 : (step n d l₁ l₂)^[t₂] q = p ∧
      totalMove1 n d l₁ l₂ t₂ q = a₂ ∧ totalMove2 n d l₁ l₂ t₂ q = b₂)
    (hT : t₁ + t₂ = T) (ha : a₁ + a₂ = A₁) (hb : b₁ + b₂ = A₂) :
    (IsPeriodicPt (step n d l₁ l₂) T p ∧
        totalMove1 n d l₁ l₂ T p = A₁ ∧ totalMove2 n d l₁ l₂ T p = A₂) ∧
      (IsPeriodicPt (step n d l₁ l₂) T q ∧
        totalMove1 n d l₁ l₂ T q = A₁ ∧ totalMove2 n d l₁ l₂ T q = A₂) := by
  subst hT ha hb
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [IsPeriodicPt, IsFixedPt, add_comm t₁ t₂, iterate_add_apply, h1.1, h2.1]
  · rw [totalMove1_add, h1.1, h1.2.1, h2.2.1]
  · rw [totalMove2_add, h1.1, h1.2.2, h2.2.2]
  · rw [IsPeriodicPt, IsFixedPt, iterate_add_apply, h2.1, h1.1]
  · rw [add_comm t₁ t₂, totalMove1_add, h2.1, h2.2.1, h1.2.1, add_comm]
  · rw [add_comm t₁ t₂, totalMove2_add, h2.1, h2.2.2, h1.2.2, add_comm]

private lemma speed_of_reach_cycle' {n d l₁ l₂ T A₁ A₂ : ℕ} [NeZero n]
    {s p : ZMod n × ZMod n} (hT : 0 < T) (hreach : ∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = p)
    (hper : IsPeriodicPt (step n d l₁ l₂) T p) (hm1 : totalMove1 n d l₁ l₂ T p = A₁)
    (hm2 : totalMove2 n d l₁ l₂ T p = A₂) :
    avgSpeed1 n d l₁ l₂ s = (A₁ : ℚ) / T ∧ avgSpeed2 n d l₁ l₂ s = (A₂ : ℚ) / T := by
  rcases hreach with ⟨t₀, ht₀⟩
  have havg := avgSpeed_eq_of_reach_isPeriodicPt hT ht₀ hper
  rwa [hm1, hm2] at havg

end Helpers

section Theorems17To25

/-- **Theorem 17** (`archiv-OM-27_11_20.tex`, §4.17, lines 977–980, generalized): when `d < l₁`,
`d < l₂`, and `l₁ + l₂ ≤ n - 2 * d` (without needing `l₁ < 2 * d` or `l₂ < 2 * d`), every
acceptable state enters either free motion or collapse, and both outcomes occur. -/
theorem theorem17 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₂ : l₂ < n) (hl₁_gt : d < l₁) (hl₂_gt : d < l₂) (hle : l₁ + l₂ ≤ n - 2 * d) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∨ EntersCollapse n d l₁ l₂ s) ∧
      (∃ s₁ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₁ ∧ EntersFreeMotion n d l₁ l₂ s₁) ∧
      (∃ s₂ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₂ ∧ EntersCollapse n d l₁ l₂ s₂) :=
  free_or_collapse_of_gt hd0 hd hl₁0 (by omega) (by omega) hl₂ hl₁_gt hl₂_gt hle

/-- **Theorem 18** (`archiv-OM-27_11_20.tex`, §4.18, lines 1025–1028, repaired `d < l₁` and
generalized without `l₁ < 2 * d`): when `d < l₁`, `l₂ ≥ 2 * d`, and `l₁ + l₂ ≤ n - 2 * d`, every
acceptable state enters either free motion or collapse, and both outcomes occur. -/
theorem theorem18 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₂ : l₂ < n) (hl₁_gt : d < l₁) (hl₂_ge : 2 * d ≤ l₂) (hle : l₁ + l₂ ≤ n - 2 * d) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∨ EntersCollapse n d l₁ l₂ s) ∧
      (∃ s₁ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₁ ∧ EntersFreeMotion n d l₁ l₂ s₁) ∧
      (∃ s₂ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₂ ∧ EntersCollapse n d l₁ l₂ s₂) :=
  free_or_collapse_of_gt hd0 hd hl₁0 (by omega) (by omega) hl₂ hl₁_gt (by omega) hle

/-- **Theorem 19** (disjunction form, `archiv-OM-27_11_20.tex`, §4.19, lines 1081–1084): when
`l₂ ≥ 2 * d` and `l₁ + l₂ ≤ n - 2 * d`, every acceptable state enters either free motion or
collapse (note collapse occurs if and only if `l₁ > d`, matching the §4.19 heading `l₁ ≥ 2 * d`).
-/
theorem theorem19_disj {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₂ : l₂ < n) (hl₂_ge : 2 * d ≤ l₂) (hle : l₁ + l₂ ≤ n - 2 * d) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∨ EntersCollapse n d l₁ l₂ s := by
  rcases le_or_gt l₁ d with hl₁d | hl₁_gt
  · intro s hs
    exact Or.inl (theorem7 hd0 hd hl₁0 (by omega) hl₂ hl₁d hl₂_ge hle s hs).1
  · exact (free_or_collapse_of_gt hd0 hd hl₁0 (by omega) (by omega) hl₂
      hl₁_gt (by omega) hle).1

/-- **Theorem 19** (§4.19 heading `l₁ ≥ 2 * d`, lines 1076, 1081–1084): when `l₁ ≥ 2 * d`,
`l₂ ≥ 2 * d`, and `l₁ + l₂ ≤ n - 2 * d`, every acceptable state enters free motion or collapse, and
both outcomes occur. -/
theorem theorem19 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₂ : l₂ < n) (hl₁_ge : 2 * d ≤ l₁) (hl₂_ge : 2 * d ≤ l₂) (hle : l₁ + l₂ ≤ n - 2 * d) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∨ EntersCollapse n d l₁ l₂ s) ∧
      (∃ s₁ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₁ ∧ EntersFreeMotion n d l₁ l₂ s₁) ∧
      (∃ s₂ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₂ ∧ EntersCollapse n d l₁ l₂ s₂) :=
  free_or_collapse_of_gt hd0 hd hl₁0 (by omega) (by omega) hl₂ (by omega) (by omega) hle

/-- Sharp extension of Theorems 20–21: for all `l₁ > d`, `l₁ ≤ l₂ ≤ n - 2 * d`, and
`l₁ + l₂ > n - 2 * d`, every acceptable state either enters collapse or reaches the
`(l₁ + l₂ + 2 * d)`-cycle of speed `n / (l₁ + l₂ + 2 * d)`, and both outcomes occur. -/
theorem theorem20_21_sharp {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁_gt : d < l₁)
    (hl₂_le : l₂ ≤ n - 2 * d) (hsub : n - 2 * d < l₁ + l₂) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersCollapse n d l₁ l₂ s ∨
        (avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ))) ∧
      (∃ s₁ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₁ ∧ EntersCollapse n d l₁ l₂ s₁) ∧
      (∃ s₂ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₂ ∧
        avgSpeed1 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
        avgSpeed2 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ)) := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hl₂_gt : d < l₂ := by omega
  have hl₁_le : l₁ ≤ n - 2 * d := by omega
  have h2d : 2 * d < l₁ + l₂ := by omega
  have hT_eq : l₂ + d + (l₁ + d) = l₁ + l₂ + 2 * d := by omega
  have hT_pos : 0 < l₁ + l₂ + 2 * d := by omega
  have hm1_eq : n - l₁ - d + (l₁ + d) = n := by omega
  have hm2_eq : l₂ + d + (n - l₂ - d) = n := by omega
  have hacc1 := isAcceptable_checkpoint1 hd0 hd (show l₁ + d ≤ n by omega) hl₁ hl₂
  have hdd := isCollapse_dd hd0 hd hl₁_gt hl₁ hl₂_gt hl₂
  have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨hl₁_le, hsub⟩⟩)
  have hc21 := c2_to_c1_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨hl₂_le, hsub⟩⟩)
  have hcyc := two_cycle_data' hc12 hc21 hT_eq hm1_eq hm2_eq
  refine ⟨?_, ⟨((d : ZMod n), (d : ZMod n)), hdd.1, (entersCollapse_def ..).mpr ⟨0, hdd.2⟩⟩,
    ⟨checkpoint1 n d l₁, hacc1,
      speed_of_reach_cycle' hT_pos ⟨0, rfl⟩ hcyc.1.1 hcyc.1.2.1 hcyc.1.2.2⟩⟩
  intro s hs
  rcases classify_by_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ hs with
    hfree | hcol | ⟨c, hchk, hc_acc, _, ⟨t₀, ht₀⟩, _, _, _⟩
  · exact absurd hfree (not_entersFreeMotion_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ hsub h2d s)
  · exact Or.inl hcol
  · rcases (isCheckpoint_iff n d l₁ l₂ c).mp hchk with rfl | rfl | rfl | rfl
    · exact Or.inr (speed_of_reach_cycle' hT_pos ⟨t₀, ht₀⟩ hcyc.1.1 hcyc.1.2.1 hcyc.1.2.2)
    · exact Or.inr (speed_of_reach_cycle' hT_pos ⟨t₀, ht₀⟩ hcyc.2.1 hcyc.2.2.1 hcyc.2.2.2)
    · exact absurd hc_acc (not_isAcceptable_checkpoint3 hd0 hd hl₁_gt hl₂_gt hl₁ hl₂)
    · exact absurd hc_acc (not_isAcceptable_checkpoint4 hd0 hd hl₁_gt hl₂_gt hl₁ hl₂)

/-- **Theorem 20** (`archiv-OM-27_11_20.tex`, §4.20, lines 1150–1153, generalized without
`l₁ + l₂ ≤ n`): when `l₁ ≥ 2 * d`, `l₂ ≤ n - 2 * d`, and `l₁ + l₂ > n - 2 * d`, every acceptable
state enters collapse or reaches the `(l₁ + l₂ + 2 * d)`-cycle of speed `n / (l₁ + l₂ + 2 * d)`,
and both occur. -/
theorem theorem20 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁_ge : 2 * d ≤ l₁) (hl₂_le : l₂ ≤ n - 2 * d)
    (hsub : n - 2 * d < l₁ + l₂) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersCollapse n d l₁ l₂ s ∨
        (avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ))) ∧
      (∃ s₁ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₁ ∧ EntersCollapse n d l₁ l₂ s₁) ∧
      (∃ s₂ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₂ ∧
        avgSpeed1 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
        avgSpeed2 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ)) :=
  theorem20_21_sharp hd0 hd hl₁0 hl₁₂ hl₂ (by omega) hl₂_le hsub

/-- **Theorem 21** (`archiv-OM-27_11_20.tex`, §4.21, lines 1197–1199): when `l₁ ≥ 2 * d`,
`l₂ ≤ n - 2 * d`, and `l₁ + l₂ > n`, every acceptable state enters collapse or reaches the
`(l₁ + l₂ + 2 * d)`-cycle of speed `n / (l₁ + l₂ + 2 * d)`, and both occur. -/
theorem theorem21 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁_ge : 2 * d ≤ l₁) (hl₂_le : l₂ ≤ n - 2 * d)
    (hgt : n < l₁ + l₂) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersCollapse n d l₁ l₂ s ∨
        (avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ))) ∧
      (∃ s₁ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₁ ∧ EntersCollapse n d l₁ l₂ s₁) ∧
      (∃ s₂ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₂ ∧
        avgSpeed1 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
        avgSpeed2 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ)) :=
  theorem20_21_sharp hd0 hd hl₁0 hl₁₂ hl₂ (by omega) hl₂_le (by omega)

/-- Sharp extension of Theorem 22: for all `d < l₁ ≤ n - 2 * d` and `n - 2 * d < l₂ ≤ n - d`,
every acceptable state enters collapse. -/
theorem theorem22_sharp {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₂ : l₂ < n) (hl₁_gt : d < l₁) (hl₁_le : l₁ ≤ n - 2 * d)
    (hl₂_gt : n - 2 * d < l₂) (hl₂_le : l₂ ≤ n - d) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersCollapse n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 0 ∧ avgSpeed2 n d l₁ l₂ s = 0 := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hl₂_gt_d : d < l₂ := by omega
  have hdd := (isCollapse_dd hd0 hd hl₁_gt hl₁ hl₂_gt_d hl₂).2
  have hc2_dd := c2_to_dd_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂_gt hl₂_gt_d (by omega) (by omega)
  have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨hl₁_le, by omega⟩⟩)
  refine universal_collapse_of_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂
    (by omega) (by omega) hl₁_gt hl₂_gt_d ?_ ?_
  · intro _; exact ⟨(n - l₂) + (l₂ + d),
      by rw [iterate_add_apply, hc12.1, hc2_dd]; exact hdd⟩
  · intro _; exact ⟨n - l₂, by rw [hc2_dd]; exact hdd⟩

/-- **Theorem 22** (`archiv-OM-27_11_20.tex`, §4.22, lines 1242–1244): when `l₁ ≥ 2 * d`,
`l₁ ≤ n - 2 * d`, and `n - 2 * d < l₂ ≤ n - d`, every acceptable state enters collapse. -/
theorem theorem22 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₂ : l₂ < n) (hl₁_ge : 2 * d ≤ l₁) (hl₁_le : l₁ ≤ n - 2 * d)
    (hl₂_gt : n - 2 * d < l₂) (hl₂_le : l₂ ≤ n - d) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersCollapse n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 0 ∧ avgSpeed2 n d l₁ l₂ s = 0 :=
  theorem22_sharp hd0 hd hl₁0 hl₂ (by omega) hl₁_le hl₂_gt hl₂_le

/-- **Theorem 23** (`archiv-OM-27_11_20.tex`, §4.23, lines 1291–1293, repaired with `d < l₁`):
when `d < l₁`, `n - 2 * d < l₁ ≤ l₂ ≤ n - d`, every acceptable state enters collapse. -/
theorem theorem23 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁_gt_d : d < l₁) (hl₁_gt : n - 2 * d < l₁)
    (hl₂_le : l₂ ≤ n - d) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersCollapse n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 0 ∧ avgSpeed2 n d l₁ l₂ s = 0 := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hl₂_gt_d : d < l₂ := by omega
  have hdd := (isCollapse_dd hd0 hd hl₁_gt_d hl₁ hl₂_gt_d hl₂).2
  have hc1_dd := c1_to_dd hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁_gt hl₁_gt_d (by omega) (by omega)
  have hc2_dd := c2_to_dd_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) hl₂_gt_d (by omega) (by omega)
  refine universal_collapse_of_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂
    (by omega) (by omega) hl₁_gt_d hl₂_gt_d ?_ ?_
  · intro _; exact ⟨n - l₁, by rw [hc1_dd]; exact hdd⟩
  · intro _; exact ⟨n - l₂, by rw [hc2_dd]; exact hdd⟩

/-- **Theorem 24** (`archiv-OM-27_11_20.tex`, §4.24, lines 1342–1344, repaired with `d < l₁`):
when `d < l₁`, `n - 2 * d < l₁ ≤ n - d`, and `l₂ > n - d`, every acceptable state enters collapse.
-/
theorem theorem24 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₂ : l₂ < n) (hl₁_gt_d : d < l₁) (hl₁_gt : n - 2 * d < l₁) (hl₁_le : l₁ ≤ n - d)
    (hl₂_nd : n - d < l₂) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersCollapse n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 0 ∧ avgSpeed2 n d l₁ l₂ s = 0 := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hl₂_gt_d : d < l₂ := by omega
  have hdd := (isCollapse_dd hd0 hd hl₁_gt_d hl₁ hl₂_gt_d hl₂).2
  have hc2_dd := c2_to_dd_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) hl₁_gt_d
  refine universal_collapse_of_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂
    (by omega) (by omega) hl₁_gt_d hl₂_gt_d ?_ ?_
  · intro _
    rcases le_or_gt (l₁ + l₂) (2 * (n - d)) with hle | hgt
    · have hc1_dd := c1_to_dd hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁_gt hl₁_gt_d (by omega) hle
      exact ⟨n - l₁, by rw [hc1_dd]; exact hdd⟩
    · have hc12 := c1_to_c2_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) (by omega) hgt
      exact ⟨d + (l₂ + d - n), by rw [iterate_add_apply, hc12.1, hc2_dd]; exact hdd⟩
  · intro _; exact ⟨d, by rw [hc2_dd]; exact hdd⟩

/-- **Theorem 25** (`archiv-OM-27_11_20.tex`, §4.25, lines 1402–1404): when `l₁ > n - d` and
`l₂ > n - d`, every acceptable state enters collapse. -/
theorem theorem25 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁ : l₁ < n)
    (hl₂ : l₂ < n) (hl₁_nd : n - d < l₁) (hl₂_nd : n - d < l₂) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersCollapse n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 0 ∧ avgSpeed2 n d l₁ l₂ s = 0 := by
  have hl₁0 : 0 < l₁ := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hl₁_gt_d : d < l₁ := by omega
  have hl₂_gt_d : d < l₂ := by omega
  refine universal_collapse_of_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂
    (by omega) (by omega) hl₁_gt_d hl₂_gt_d ?_ ?_
  · intro hacc
    exact absurd hacc (not_isAcceptable_checkpoint1 hd0 hd (by omega) (by omega) hl₁ hl₂)
  · intro hacc
    exact absurd hacc (not_isAcceptable_checkpoint2 hd0 hd (by omega) (by omega) hl₁ hl₂)

end Theorems17To25

section Section5Classification

private lemma overlap_scenario2 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂_gt : d < l₂)
    (hl₂_lt : l₂ < 2 * d) (hl₂_le : l₂ ≤ n - 2 * d) (hsub : n - 2 * d < l₁ + l₂)
    (h2d : l₁ + l₂ ≤ 2 * d) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∨
        (avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ))) ∧
      (∃ s₁ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₁ ∧ EntersFreeMotion n d l₁ l₂ s₁) ∧
      (∃ s₂ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₂ ∧
        avgSpeed1 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
        avgSpeed2 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ)) := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hl₁_le : l₁ ≤ n - 2 * d := by omega
  have hT_eq : l₂ + d + (l₁ + d) = l₁ + l₂ + 2 * d := by omega
  have hT_pos : 0 < l₁ + l₂ + 2 * d := by omega
  have hm1_eq : n - l₁ - d + (l₁ + d) = n := by omega
  have hm2_eq : l₂ + d + (n - l₂ - d) = n := by omega
  have hacc1 := isAcceptable_checkpoint1 hd0 hd (show l₁ + d ≤ n by omega) hl₁ hl₂
  have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨hl₁_le, hsub⟩⟩)
  have hc21 := c2_to_c1_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨hl₂_le, hsub⟩⟩)
  have hcyc := two_cycle_data' hc12 hc21 hT_eq hm1_eq hm2_eq
  have hc3 := isFreeMotion_checkpoint3_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d h2d
  have hc4_free := c4_free_of_lt_2d hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂_gt hl₂_lt h2d
  refine ⟨?_, ⟨checkpoint3 n d l₁, hc3.1, (entersFreeMotion_def ..).mpr ⟨0, hc3.2⟩⟩,
    ⟨checkpoint1 n d l₁, hacc1,
      speed_of_reach_cycle' hT_pos ⟨0, rfl⟩ hcyc.1.1 hcyc.1.2.1 hcyc.1.2.2⟩⟩
  intro s hs
  rcases classify_by_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ hs with
    hfree | hcol | ⟨c, hchk, _, _, ⟨t₀, ht₀⟩, _, _, _⟩
  · exact Or.inl hfree
  · exact absurd hcol (not_entersCollapse_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inl hl₁d) s)
  · rcases (isCheckpoint_iff n d l₁ l₂ c).mp hchk with rfl | rfl | rfl | rfl
    · exact Or.inr (speed_of_reach_cycle' hT_pos ⟨t₀, ht₀⟩ hcyc.1.1 hcyc.1.2.1 hcyc.1.2.2)
    · exact Or.inr (speed_of_reach_cycle' hT_pos ⟨t₀, ht₀⟩ hcyc.2.1 hcyc.2.2.1 hcyc.2.2.2)
    · exact Or.inl ((entersFreeMotion_def ..).mpr ⟨t₀, ht₀ ▸ hc3.2⟩)
    · exact Or.inl ((entersFreeMotion_def ..).mpr ⟨t₀, ht₀ ▸ hc4_free⟩)

private lemma overlap_scenario5 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₁_gt : n - 2 * d < l₁)
    (hl₂_gt : n - 2 * d < l₂) (hl₂_d : d < l₂) (hl₂_lt : l₂ < 2 * d)
    (h2d : 2 * d < l₁ + l₂) (hle : l₁ + l₂ ≤ n) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ) ∧
        avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ) := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hT_eq : (n - d + l₁) + (l₂ - d) = l₁ + l₂ + n - 2 * d := by omega
  have hT_pos : 0 < l₁ + l₂ + n - 2 * d := by omega
  have hm1_eq : (n - d + l₁) + (d - l₁) = n := by omega
  have hm2_eq : (n + d - l₂) + (l₂ - d) = n := by omega
  have hc43 := c4_to_c3 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂_d hl₂_lt h2d hle
  have hc34 := c3_to_c4 hd0 hd hl₁0 hl₁ hl₂ hl₁d h2d
  have hcyc := two_cycle_data' hc43 hc34 hT_eq hm1_eq hm2_eq
  have hc24 := c2_to_c4 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂_gt hl₁d hle
  have hc13 := c1_to_c3 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁_gt hl₁d (by omega)
  intro s hs
  rcases classify_by_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ hs with
    hfree | hcol | ⟨c, hchk, _, _, ⟨t₀, ht₀⟩, _, _, _⟩
  · exact absurd hfree (not_entersFreeMotion_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) h2d s)
  · exact absurd hcol (not_entersCollapse_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inl hl₁d) s)
  · rcases (isCheckpoint_iff n d l₁ l₂ c).mp hchk with rfl | rfl | rfl | rfl
    · exact speed_of_reach_cycle' hT_pos ⟨(l₂ - d) + (n - d) + t₀,
        by rw [iterate_add_apply, ht₀, iterate_add_apply, hc13.1, hc34.1]⟩
        hcyc.1.1 hcyc.1.2.1 hcyc.1.2.2
    · exact speed_of_reach_cycle' hT_pos ⟨(n - d) + t₀,
        by rw [iterate_add_apply, ht₀, hc24.1]⟩ hcyc.1.1 hcyc.1.2.1 hcyc.1.2.2
    · exact speed_of_reach_cycle' hT_pos ⟨t₀, ht₀⟩ hcyc.2.1 hcyc.2.2.1 hcyc.2.2.2
    · exact speed_of_reach_cycle' hT_pos ⟨t₀, ht₀⟩ hcyc.1.1 hcyc.1.2.1 hcyc.1.2.2

private lemma overlap_scenario7 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₁_gt : n - 2 * d < l₁)
    (hl₂_gt : n - 2 * d < l₂) (hl₂_ge : 2 * d ≤ l₂) (hle : l₁ + l₂ ≤ n) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      avgSpeed1 n d l₁ l₂ s = 1 / 2 ∧ avgSpeed2 n d l₁ l₂ s = 1 := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hT_eq : (n - d) + (n + d) = 2 * n := by omega
  have hT_pos : 0 < 2 * n := by omega
  have hm1_eq : d + (n - d) = n := by omega
  have hm2_eq : (n - d) + (n + d) = 2 * n := by omega
  have hc24 := c2_to_c4 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂_gt hl₁d hle
  have hc42 := c4_to_c2 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂_ge hle
  have hcyc := two_cycle_data' hc24 hc42 hT_eq hm1_eq hm2_eq
  have hc34 := c3_to_c4 hd0 hd hl₁0 hl₁ hl₂ hl₁d (by omega)
  have hc13 := c1_to_c3 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁_gt hl₁d (by omega)
  intro s hs
  have hsp : ∀ q, (∃ t, (step n d l₁ l₂)^[t] s = q) →
      q = checkpoint2 n d l₂ →
      avgSpeed1 n d l₁ l₂ s = 1 / 2 ∧ avgSpeed2 n d l₁ l₂ s = 1 := by
    rintro q ⟨t, ht⟩ rfl
    have havg := speed_of_reach_cycle' hT_pos ⟨t, ht⟩ hcyc.1.1 hcyc.1.2.1 hcyc.1.2.2
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    constructor
    · rw [havg.1]; push_cast; field_simp
    · rw [havg.2]; push_cast; field_simp
  rcases classify_by_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ hs with
    hfree | hcol | ⟨c, hchk, _, _, ⟨t₀, ht₀⟩, _, _, _⟩
  · exact absurd hfree (not_entersFreeMotion_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) (by omega) s)
  · exact absurd hcol (not_entersCollapse_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inl hl₁d) s)
  · rcases (isCheckpoint_iff n d l₁ l₂ c).mp hchk with rfl | rfl | rfl | rfl
    · exact hsp _ ⟨(n + d) + (l₂ - d) + (n - d) + t₀,
        by rw [iterate_add_apply, ht₀, iterate_add_apply, iterate_add_apply,
          hc13.1, hc34.1, hc42.1]⟩ rfl
    · exact hsp _ ⟨t₀, ht₀⟩ rfl
    · exact hsp _ ⟨(n + d) + (l₂ - d) + t₀,
        by rw [iterate_add_apply, ht₀, iterate_add_apply, hc34.1, hc42.1]⟩ rfl
    · exact hsp _ ⟨(n + d) + t₀, by rw [iterate_add_apply, ht₀, hc42.1]⟩ rfl

private lemma collapse_of_le_sub_gt_nd {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₂ : l₂ < n) (hl₁_gt : d < l₁) (hl₁_le : l₁ ≤ n - 2 * d)
    (hl₂_nd : n - d < l₂) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersCollapse n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 0 ∧ avgSpeed2 n d l₁ l₂ s = 0 := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hl₂_gt_d : d < l₂ := by omega
  have hdd := (isCollapse_dd hd0 hd hl₁_gt hl₁ hl₂_gt_d hl₂).2
  have hc2_dd := c2_to_dd_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) hl₁_gt
  have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) (Or.inr ⟨by omega, hl₁_le⟩)
  refine universal_collapse_of_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂
    (by omega) (by omega) hl₁_gt hl₂_gt_d ?_ ?_
  · intro _; exact ⟨d + (l₂ + d), by rw [iterate_add_apply, hc12.1, hc2_dd]; exact hdd⟩
  · intro _; exact ⟨d, by rw [hc2_dd]; exact hdd⟩

private lemma free_or_speed_to_avg {n d l₁ l₂ : ℕ} [NeZero n] {v : ℚ}
    (h : (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
        EntersFreeMotion n d l₁ l₂ s ∨
          (avgSpeed1 n d l₁ l₂ s = v ∧ avgSpeed2 n d l₁ l₂ s = v)) ∧
      (∃ s₁ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₁ ∧ EntersFreeMotion n d l₁ l₂ s₁) ∧
      (∃ s₂ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₂ ∧
        avgSpeed1 n d l₁ l₂ s₂ = v ∧ avgSpeed2 n d l₁ l₂ s₂ = v)) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
        (avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1) ∨
        (avgSpeed1 n d l₁ l₂ s = v ∧ avgSpeed2 n d l₁ l₂ s = v)) ∧
      (∃ s₁ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₁ ∧
        avgSpeed1 n d l₁ l₂ s₁ = 1 ∧ avgSpeed2 n d l₁ l₂ s₁ = 1) ∧
      (∃ s₂ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₂ ∧
        avgSpeed1 n d l₁ l₂ s₂ = v ∧ avgSpeed2 n d l₁ l₂ s₂ = v) := by
  refine ⟨fun s hs ↦ ?_, ?_, h.2.2⟩
  · rcases h.1 s hs with hf | hv
    · exact Or.inl (avgSpeed_eq_one_of_entersFreeMotion hf)
    · exact Or.inr hv
  · obtain ⟨s₁, ha₁, hf₁⟩ := h.2.1
    exact ⟨s₁, ha₁, avgSpeed_eq_one_of_entersFreeMotion hf₁⟩

/-- **Section 5 Complete Classification** (`archiv-OM-27_11_20.tex`, §5, lines 1478–1510):
for every valid parameter tuple `(n, d, l₁, l₂)` with `0 < d`, `2 * d ≤ n`, `0 < l₁ ≤ l₂ < n`,
the behavior of every acceptable initial state falls into one of the exact asymptotic regimes
(Scenarios 1–10 and the repaired piecewise regimes of Theorems 6 and 15). -/
theorem section5_classification {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
        avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1) ∨
      ((∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
          (avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1) ∨
          (avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
            avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ))) ∧
        (∃ s₁, IsAcceptable n d l₁ l₂ s₁ ∧ avgSpeed1 n d l₁ l₂ s₁ = 1 ∧
          avgSpeed2 n d l₁ l₂ s₁ = 1) ∧
        (∃ s₂, IsAcceptable n d l₁ l₂ s₂ ∧
          avgSpeed1 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ))) ∨
      ((∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
          (avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1) ∨
          (avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (n - 2 * d + l₁ + l₂ : ℕ) ∧
            avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (n - 2 * d + l₁ + l₂ : ℕ))) ∧
        (∃ s₁, IsAcceptable n d l₁ l₂ s₁ ∧ avgSpeed1 n d l₁ l₂ s₁ = 1 ∧
          avgSpeed2 n d l₁ l₂ s₁ = 1) ∧
        (∃ s₂, IsAcceptable n d l₁ l₂ s₂ ∧
          avgSpeed1 n d l₁ l₂ s₂ = (n : ℚ) / (n - 2 * d + l₁ + l₂ : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s₂ = (n : ℚ) / (n - 2 * d + l₁ + l₂ : ℕ))) ∨
      ((∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
          (avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
            avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ)) ∨
          (avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ) ∧
            avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ))) ∧
        (∃ s₁, IsAcceptable n d l₁ l₂ s₁ ∧
          avgSpeed1 n d l₁ l₂ s₁ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s₁ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ)) ∧
        (∃ s₂, IsAcceptable n d l₁ l₂ s₂ ∧
          avgSpeed1 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ))) ∨
      (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
        avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ)) ∨
      (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
        avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ)) ∨
      (n < l₁ + l₂ ∧ ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
        avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (2 * (l₁ + l₂) - n : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (2 * (l₁ + l₂) - n : ℕ)) ∨
      (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
        avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (2 * (l₁ + l₂) : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ : ℕ)) ∨
      (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
        avgSpeed1 n d l₁ l₂ s = 1 / 2 ∧ avgSpeed2 n d l₁ l₂ s = 1) ∨
      ((∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
          (avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1) ∨
          (avgSpeed1 n d l₁ l₂ s = 0 ∧ avgSpeed2 n d l₁ l₂ s = 0)) ∧
        (∃ s₁, IsAcceptable n d l₁ l₂ s₁ ∧ avgSpeed1 n d l₁ l₂ s₁ = 1 ∧
          avgSpeed2 n d l₁ l₂ s₁ = 1) ∧
        (∃ s₂, IsAcceptable n d l₁ l₂ s₂ ∧ avgSpeed1 n d l₁ l₂ s₂ = 0 ∧
          avgSpeed2 n d l₁ l₂ s₂ = 0)) ∨
      ((∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
          (avgSpeed1 n d l₁ l₂ s = 0 ∧ avgSpeed2 n d l₁ l₂ s = 0) ∨
          (avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
            avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ))) ∧
        (∃ s₁, IsAcceptable n d l₁ l₂ s₁ ∧ avgSpeed1 n d l₁ l₂ s₁ = 0 ∧
          avgSpeed2 n d l₁ l₂ s₁ = 0) ∧
        (∃ s₂, IsAcceptable n d l₁ l₂ s₂ ∧
          avgSpeed1 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ))) ∨
      (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
        avgSpeed1 n d l₁ l₂ s = 0 ∧ avgSpeed2 n d l₁ l₂ s = 0) := by
  have hl₁ : l₁ < n := by omega
  rcases lt_or_ge d l₁ with hl₁_gt_d | hl₁d
  · rcases le_or_gt (l₁ + l₂) (n - 2 * d) with hle | hgt
    · have hfc := free_or_collapse_of_gt hd0 hd hl₁0 hl₁ (by omega) hl₂
        hl₁_gt_d (by omega) hle
      right; right; right; right; right; right; right; right; right; left
      refine ⟨fun s hs ↦ ?_, ?_, ?_⟩
      · rcases hfc.1 s hs with hf | hc
        · exact Or.inl (avgSpeed_eq_one_of_entersFreeMotion hf)
        · exact Or.inr (avgSpeed_eq_zero_of_entersCollapse hc)
      · obtain ⟨s₁, ha₁, hf₁⟩ := hfc.2.1
        exact ⟨s₁, ha₁, avgSpeed_eq_one_of_entersFreeMotion hf₁⟩
      · obtain ⟨s₂, ha₂, hc₂⟩ := hfc.2.2
        exact ⟨s₂, ha₂, avgSpeed_eq_zero_of_entersCollapse hc₂⟩
    · rcases le_or_gt l₂ (n - 2 * d) with hl₂_le | hl₂_gt
      · have hfc := theorem20_21_sharp hd0 hd hl₁0 hl₁₂ hl₂ hl₁_gt_d hl₂_le hgt
        right; right; right; right; right; right; right; right; right; right; left
        refine ⟨fun s hs ↦ ?_, ?_, hfc.2.2⟩
        · rcases hfc.1 s hs with hc | hv
          · exact Or.inl (avgSpeed_eq_zero_of_entersCollapse hc)
          · exact Or.inr hv
        · obtain ⟨s₁, ha₁, hc₁⟩ := hfc.2.1
          exact ⟨s₁, ha₁, avgSpeed_eq_zero_of_entersCollapse hc₁⟩
      · right; right; right; right; right; right; right; right; right; right; right
        rcases le_or_gt l₁ (n - 2 * d) with hl₁_le | hl₁_gt
        · rcases le_or_gt l₂ (n - d) with hl₂_le_nd | hl₂_gt_nd
          · exact (theorem22_sharp hd0 hd hl₁0 hl₂ hl₁_gt_d hl₁_le hl₂_gt hl₂_le_nd · · |>.2)
          · exact (collapse_of_le_sub_gt_nd hd0 hd hl₁0 hl₂ hl₁_gt_d hl₁_le hl₂_gt_nd · · |>.2)
        · rcases le_or_gt l₂ (n - d) with hl₂_le_nd | hl₂_gt_nd
          · exact (theorem23 hd0 hd hl₁0 hl₁₂ hl₂ hl₁_gt_d hl₁_gt hl₂_le_nd · · |>.2)
          · rcases le_or_gt l₁ (n - d) with hl₁_le_nd | hl₁_gt_nd
            · exact (theorem24 hd0 hd hl₁0 hl₂ hl₁_gt_d hl₁_gt hl₁_le_nd hl₂_gt_nd · · |>.2)
            · exact (theorem25 hd0 hd hl₁ hl₂ hl₁_gt_nd hl₂_gt_nd · · |>.2)
  · rcases le_or_gt l₂ (n - 2 * d) with hl₂_le | hl₂_gt
    · rcases le_or_gt (l₁ + l₂) (n - 2 * d) with hle | hsub
      · rcases le_or_gt l₂ d with hl₂d | hl₂_gt_d
        · left; exact fun s hs ↦ (theorem1 hd0 hd hl₁0 hl₁₂ hl₂ hl₂d hle s hs).2
        · rcases le_or_gt (l₁ + l₂) (2 * d) with h2d | h2d_gt
          · left; exact fun s hs ↦ (theorem5 hd0 hd hl₁0 hl₁₂ hl₂ hl₁d hl₂_gt_d h2d hle s hs).2
          · rcases lt_or_ge l₂ (2 * d) with hl₂_lt | hl₂_ge
            · right; right; left
              exact free_or_speed_to_avg
                (theorem6 hd0 hd hl₁0 hl₁₂ hl₂ hl₁d hl₂_gt_d hl₂_lt h2d_gt hle)
            · left; exact fun s hs ↦ (theorem7 hd0 hd hl₁0 hl₁₂ hl₂ hl₁d hl₂_ge hle s hs).2
      · rcases le_or_gt l₂ d with hl₂d | hl₂_gt_d
        · right; left
          exact free_or_speed_to_avg (theorem2 hd0 hd hl₁0 hl₁₂ hl₂ hl₂d hl₂_le hsub)
        · rcases lt_or_ge l₂ (2 * d) with hl₂_lt | hl₂_ge
          · rcases le_or_gt (l₁ + l₂) (2 * d) with h2d | h2d_gt
            · right; left
              exact free_or_speed_to_avg
                (overlap_scenario2 hd0 hd hl₁0 hl₁₂ hl₂ hl₁d hl₂_gt_d hl₂_lt hl₂_le hsub h2d)
            · right; right; right; left
              exact theorem8 hd0 hd hl₁0 hl₁₂ hl₂ hl₁d hl₂_gt_d hl₂_lt hl₂_le hsub h2d_gt
          · right; right; right; right; left
            exact fun s hs ↦ (theorem9 hd0 hd hl₁0 hl₁₂ hl₂ hl₁d hl₂_ge hl₂_le hsub).1 s hs |>.2
    · rcases le_or_gt (l₁ + l₂) n with hle | hgt
      · rcases le_or_gt (l₁ + l₂) (2 * d) with h2d | h2d_gt
        · left
          rcases le_or_gt l₂ d with hl₂d | hl₂_gt_d
          · rcases le_or_gt l₁ (n - 2 * d) with hl₁_le | hl₁_gt
            · exact fun s hs ↦ (theorem3 hd0 hd hl₁0 hl₁₂ hl₂ hl₂d hl₁_le hl₂_gt s hs).2
            · exact fun s hs ↦ (theorem4 hd0 hd hl₁0 hl₁₂ hl₂ hl₂d hl₁_gt s hs).2
          · exact fun s hs ↦ (theorem5_sharp hd0 hd hl₁0 hl₁₂ hl₂ hl₁d hl₂_gt_d h2d
              (Or.inr hl₂_gt) s hs).2
        · rcases lt_or_ge l₂ (2 * d) with hl₂_lt | hl₂_ge
          · right; right; right; right; right; left
            rcases le_or_gt l₁ (n - 2 * d) with hl₁_le | hl₁_gt
            · rcases le_or_gt l₂ (n - d) with hl₂_nd | hl₂_gt_nd
              · exact fun s hs ↦ (theorem11 hd0 hd hl₁0 hl₁₂ hl₂ hl₁d hl₁_le (by omega)
                  hl₂_lt hl₂_gt hl₂_nd h2d_gt).1 s hs |>.2
              · exact fun s hs ↦ (theorem13 hd0 hd hl₁0 hl₁₂ hl₂ hl₁d hl₁_le hl₂_gt_nd
                  (by omega) hl₂_lt h2d_gt hle).1 s hs |>.2
            · exact overlap_scenario5 hd0 hd hl₁0 hl₂ hl₁d hl₁_gt hl₂_gt (by omega)
                hl₂_lt h2d_gt hle
          · right; right; right; right; right; right; right; right; left
            rcases le_or_gt l₁ (n - 2 * d) with hl₁_le | hl₁_gt
            · exact fun s hs ↦ (theorem16 hd0 hd hl₁0 hl₁₂ hl₂ hl₁d hl₁_le hl₂_gt hl₂_ge hle).1
                s hs |>.2
            · exact overlap_scenario7 hd0 hd hl₁0 hl₂ hl₁d hl₁_gt hl₂_gt hl₂_ge hle
      · rcases le_or_gt l₁ (n - 2 * d) with hl₁_le | hl₁_gt
        · right; right; right; right; right; right; right; left
          exact fun s hs ↦ (theorem14 hd0 hd hl₁0 hl₂ hl₁d hl₁_le (by omega) hgt).1 s hs |>.2
        · rcases le_or_gt (l₁ + l₂) (2 * (n - d)) with hle2 | hgt2
          · right; right; right; right; right; left
            have hmax : max (n - 2 * d + l₁ + l₂) (2 * (l₁ + l₂) - n) = l₁ + l₂ + n - 2 * d := by
              rw [Nat.max_eq_left (by omega)]
              omega
            intro s hs
            have hv := (theorem15 hd0 hd hl₁0 hl₂ hl₁d hl₁_gt (by omega) (by omega) hgt).1 s hs |>.2
            rwa [hmax] at hv
          · right; right; right; right; right; right; left
            refine ⟨hgt, fun s hs ↦ ?_⟩
            have hmax : max (n - 2 * d + l₁ + l₂) (2 * (l₁ + l₂) - n) = 2 * (l₁ + l₂) - n :=
              Nat.max_eq_right (by omega)
            have hv := (theorem15 hd0 hd hl₁0 hl₂ hl₁d hl₁_gt (by omega) (by omega) hgt).1 s hs |>.2
            rwa [hmax] at hv

end Section5Classification

end Papers.arxiv_2104_09464
