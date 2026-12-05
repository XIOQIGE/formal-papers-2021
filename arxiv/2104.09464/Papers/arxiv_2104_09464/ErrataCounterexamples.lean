module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. V. Yashina, A. G. Tatashev, M. J. Fomina, "Discrete two-countour system with one-directional
motion", arXiv:2104.09464, https://arxiv.org/abs/2104.09464. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2104_09464.RegimesPart3

import Mathlib.Tactic.NormNum

/-!
# Discrete Two-Contour System: Counterexamples to Printed Errata in `arXiv:2104.09464`

This module provides compiling counterexamples (on genuine `ZMod n × ZMod n` carriers satisfying
all standing assumptions $0 < d \le n / 2$, $0 < l_1 \le l_2 < n$, and acceptability) and
vacuity proofs for every mathematical statement discrepancy recorded in
`README.md#formalization-notes` for M. V. Yashina, A. G. Tatashev, and M. J. Fomina,
*Discrete two-countour system with one-directional motion* (`arXiv:2104.09464`,
`archiv-OM-27_11_20.tex`).

## Main declarations

- `Papers.arxiv_2104_09464.theorem5_counterexample`: $(n=7, d=2, l_1=1, l_2=3)$ from $(3, 0)$
  refutes Theorem 5 without $l_1 + l_2 \le n - 2d$ ($v = 7/8 \ne 1$).
- `Papers.arxiv_2104_09464.theorem6_printed_hyp_counterexample`,
  `Papers.arxiv_2104_09464.theorem6_formula_counterexample`: refutes Theorem 6's printed
  inequality $l_1 + l_2 \le 2d$ via $(7, 2, 1, 3)$ and printed denominator $n - d + l_1 + l_2$ via
  the paper's own worked example $(14, 3, 2, 5)$ ($v = 14/15 \ne 14/18$).
- `Papers.arxiv_2104_09464.theorem7_printed_hyp_empty`,
  `Papers.arxiv_2104_09464.theorem7_example`: shows Theorem 7's printed conditions $l_2 \ge 2d$
  and $l_1 + l_2 \le 2d$ are mutually inconsistent for $l_1 > 0$, while $(12, 2, 1, 5)$ satisfies
  the repaired condition.
- `Papers.arxiv_2104_09464.theorem8_counterexample`: $(10, 3, 1, 4)$ from $(1, 3)$ enters free
  motion ($v = 1$), refuting Theorem 8 without $l_1 + l_2 > 2d$.
- `Papers.arxiv_2104_09464.theorem9_counterexample`: $(5, 1, 1, 4)$ from $(0, 0)$ yields
  $(v_1, v_2) = (1/2, 1) \ne (5/7, 5/7)$, refuting the printed typo $l_2 \le 2n - d$.
- `Papers.arxiv_2104_09464.theorem13_counterexample`,
  `Papers.arxiv_2104_09464.theorem13_paper_example_counterexample`,
  `Papers.arxiv_2104_09464.theorem13_no_free_motion`: $(10, 4, 2, 7)$ ($v = 10/11$) and the
  paper's worked example $(20, 8, 3, 14)$ ($v = 20/21$) refute Theorem 13's free-motion claim,
  and `theorem13_no_free_motion` proves that no state enters free motion under Theorem 13's
  hypotheses.
- `Papers.arxiv_2104_09464.theorem15_counterexample`: $(7, 3, 3, 6)$ from $(6, 0)$ yields
  $v = 7/11 \ne 7/10$, refuting Theorem 15 when $l_1 + l_2 > 2(n - d)$.
- `Papers.arxiv_2104_09464.theorem18_printed_hyp_empty`,
  `Papers.arxiv_2104_09464.theorem18_example`: shows $d < l_1 \le d$ is empty while
  $(12, 2, 3, 4)$ satisfies $d < l_1 < 2d$.
- `Papers.arxiv_2104_09464.theorem19_no_collapse_counterexample`,
  `Papers.arxiv_2104_09464.theorem19_paper_example_counterexample`: $(12, 2, 1, 5)$ satisfies
  Theorem 19 without collapse, and the worked example $(12, 2, 6, 7)$ violates
  $l_1 + l_2 \le n - 2d$ ($v = 12/17$).
- `Papers.arxiv_2104_09464.theorem23_counterexample`: $(5, 2, 2, 3)$ from $(2, 2)$ yields
  $v = 5/6 \ne 0$, refuting Theorem 23 without $l_1 > d$.
- `Papers.arxiv_2104_09464.theorem24_counterexample`: $(5, 2, 2, 4)$ from $(2, 2)$ yields
  $v = 5/7 \ne 0$, refuting Theorem 24 without $l_1 > d$.
- `Papers.arxiv_2104_09464.section5_scenario6_counterexample`: $(12, 3, 2, 11)$ from $(5, 0)$
  yields $v_2 = 12/13 \ne 2/13$, refuting the typo $v_2 = 2 / (l_1 + l_2)$ in Section 5 item 6.

## Source correspondence

- `archiv-OM-27_11_20.tex` lines 315–317 (Thm 5), 364–369 & 399 (Thm 6), 422–424 & 455 (Thm 7),
  476–482 (Thm 8), 553–555 (Thm 9), 815–818 & 841–856 (Thm 13), 900–904 (Thm 15), 1025–1028 &
  1057 (Thm 18), 1081–1084 & 1127 (Thm 19), 1291–1293 (Thm 23), 1342–1344 (Thm 24),
  1498 (Section 5 item 6).

## Formalization Notes

All items here correspond one-to-one with `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2104_09464

open Function

section Helpers

private lemma cycle_speed_witness {n d l₁ l₂ T A₁ A₂ : ℕ} [NeZero n]
    {p : ZMod n × ZMod n} (hT : 0 < T) (hper : (step n d l₁ l₂)^[T] p = p)
    (hm1 : totalMove1 n d l₁ l₂ T p = A₁) (hm2 : totalMove2 n d l₁ l₂ T p = A₂) :
    avgSpeed1 n d l₁ l₂ p = (A₁ : ℚ) / T ∧ avgSpeed2 n d l₁ l₂ p = (A₂ : ℚ) / T := by
  have hper' : IsPeriodicPt (step n d l₁ l₂) T p := hper
  have havg := avgSpeed_eq_of_reach_isPeriodicPt hT (rfl : (step n d l₁ l₂)^[0] p = p) hper'
  rwa [iterate_zero_apply, hm1, hm2] at havg

end Helpers

section ErrataWitnesses

/-- **Erratum 1 (Theorem 5, lines 315–317)**: `(n=7, d=2, l₁=1, l₂=3)` from acceptable state
`(3, 0)` satisfies `l₁ ≤ d < l₂` and `l₁ + l₂ ≤ 2 * d`, yet fails free motion with
`v₁ = v₂ = 7 / 8 ≠ 1`. -/
theorem theorem5_counterexample :
    IsAcceptable 7 2 1 3 (3, 0) ∧
      ¬EntersFreeMotion 7 2 1 3 (3, 0) ∧
      avgSpeed1 7 2 1 3 (3, 0) = 7 / 8 ∧ avgSpeed2 7 2 1 3 (3, 0) = 7 / 8 := by
  have hacc : IsAcceptable 7 2 1 3 (3, 0) :=
    isAcceptable_checkpoint1 (n := 7) (d := 2) (l₁ := 1) (l₂ := 3)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hper : (step 7 2 1 3)^[8] (3, 0) = (3, 0) := by decide
  have hm1 : totalMove1 7 2 1 3 8 (3, 0) = 7 := by decide
  have hm2 : totalMove2 7 2 1 3 8 (3, 0) = 7 := by decide
  have hv := cycle_speed_witness (by omega) hper hm1 hm2
  have hnf : ¬EntersFreeMotion 7 2 1 3 (3, 0) := by
    intro hf
    have h1 := (avgSpeed_eq_one_of_entersFreeMotion hf).1
    rw [hv.1] at h1
    norm_num at h1
  exact ⟨hacc, hnf, by simpa using hv.1, by simpa using hv.2⟩

/-- **Erratum 2a (Theorem 6, lines 364–369)**: `(n=7, d=2, l₁=1, l₂=3)` from `(3, 0)` satisfies
the printed conditions `l₁ ≤ d < l₂ < 2 * d` and `l₁ + l₂ ≤ 2 * d`, yet its speed `7 / 8` differs
from both `1` and the printed formula `n / (n - d + l₁ + l₂) = 7 / 9`. -/
theorem theorem6_printed_hyp_counterexample :
    IsAcceptable 7 2 1 3 (3, 0) ∧
      avgSpeed1 7 2 1 3 (3, 0) = 7 / 8 ∧
      avgSpeed1 7 2 1 3 (3, 0) ≠ 1 ∧
      avgSpeed1 7 2 1 3 (3, 0) ≠ (7 : ℚ) / (7 - 2 + 1 + 3 : ℕ) := by
  have hv := theorem5_counterexample
  refine ⟨hv.1, hv.2.2.1, ?_, ?_⟩
  · rw [hv.2.2.1]; norm_num
  · rw [hv.2.2.1]; norm_num

/-- **Erratum 2b (Theorem 6 formula (2), lines 368–369, worked example line 399)**: on the
paper's own example `(n=14, d=3, l₁=2, l₂=5)` from `(2, 3)` (`checkpoint3`), both speeds equal
`14 / 15`, refuting the printed denominator `n - d + l₁ + l₂ = 18` (`7 / 9`). -/
theorem theorem6_formula_counterexample :
    IsAcceptable 14 3 2 5 (2, 3) ∧
      avgSpeed1 14 3 2 5 (2, 3) = 14 / 15 ∧
      avgSpeed2 14 3 2 5 (2, 3) = 14 / 15 ∧
      avgSpeed1 14 3 2 5 (2, 3) ≠ 1 ∧
      avgSpeed1 14 3 2 5 (2, 3) ≠ (14 : ℚ) / (14 - 3 + 2 + 5 : ℕ) := by
  have hacc : IsAcceptable 14 3 2 5 (2, 3) :=
    isAcceptable_checkpoint3 (n := 14) (d := 3) (l₁ := 2) (l₂ := 5)
      (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)
  have hper : (step 14 3 2 5)^[15] (2, 3) = (2, 3) := by decide
  have hm1 : totalMove1 14 3 2 5 15 (2, 3) = 14 := by decide
  have hm2 : totalMove2 14 3 2 5 15 (2, 3) = 14 := by decide
  have hv := cycle_speed_witness (by omega) hper hm1 hm2
  refine ⟨hacc, by simpa using hv.1, by simpa using hv.2, ?_, ?_⟩
  · rw [hv.1]; norm_num
  · rw [hv.1]; norm_num

/-- **Erratum 3 (Theorem 7, lines 422–424)**: the printed hypotheses `l₂ ≥ 2 * d` and
`l₁ + l₂ ≤ 2 * d` are mutually inconsistent for any nonempty cluster (`0 < l₁`). -/
theorem theorem7_printed_hyp_empty :
    ¬∃ d l₁ l₂ : ℕ, 0 < l₁ ∧ 2 * d ≤ l₂ ∧ l₁ + l₂ ≤ 2 * d := by
  rintro ⟨_, _, _, h1, h2, h3⟩
  omega

/-- The paper's Theorem 7 example `(n=12, d=2, l₁=1, l₂=5)` satisfies the repaired hypothesis
`l₁ + l₂ ≤ n - 2 * d` and self-organizes. -/
theorem theorem7_example :
    ∀ s : ZMod 12 × ZMod 12, IsAcceptable 12 2 1 5 s →
      EntersFreeMotion 12 2 1 5 s ∧ avgSpeed1 12 2 1 5 s = 1 ∧ avgSpeed2 12 2 1 5 s = 1 :=
  theorem7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **Erratum 4 (Theorem 8, lines 476–482)**: `(n=10, d=3, l₁=1, l₂=4)` from `(1, 3)`
(`checkpoint3`) satisfies all printed hypotheses of Theorem 8, yet enters free motion with speed
`1`, differing from both `10 / (1 + 4 + 6) = 10 / 11` and `10 / (1 + 4 + 10 - 6) = 10 / 9`. -/
theorem theorem8_counterexample :
    IsAcceptable 10 3 1 4 (1, 3) ∧
      EntersFreeMotion 10 3 1 4 (1, 3) ∧
      avgSpeed1 10 3 1 4 (1, 3) = 1 ∧
      avgSpeed1 10 3 1 4 (1, 3) ≠ (10 : ℚ) / (1 + 4 + 2 * 3 : ℕ) ∧
      avgSpeed1 10 3 1 4 (1, 3) ≠ (10 : ℚ) / (1 + 4 + 10 - 2 * 3 : ℕ) := by
  have hc := isFreeMotion_checkpoint3_of_add_le (n := 10) (d := 3) (l₁ := 1) (l₂ := 4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hf : EntersFreeMotion 10 3 1 4 (1, 3) := (entersFreeMotion_def ..).mpr ⟨0, hc.2⟩
  have h1 := (avgSpeed_eq_one_of_entersFreeMotion hf).1
  refine ⟨hc.1, hf, h1, ?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h1]; norm_num

/-- **Erratum 5 (Theorem 9, lines 553–555)**: `(n=5, d=1, l₁=1, l₂=4)` from `(0, 0)` satisfies
all standing assumptions and printed Theorem 9 conditions (with typo `l₂ ≤ 2n - d = 9`), yet
yields `(v₁, v₂) = (1 / 2, 1)` rather than `5 / (1 + 4 + 2) = 5 / 7`. -/
theorem theorem9_counterexample :
    IsAcceptable 5 1 1 4 (0, 0) ∧
      avgSpeed1 5 1 1 4 (0, 0) = 1 / 2 ∧
      avgSpeed2 5 1 1 4 (0, 0) = 1 ∧
      avgSpeed1 5 1 1 4 (0, 0) ≠ (5 : ℚ) / (1 + 4 + 2 * 1 : ℕ) ∧
      avgSpeed2 5 1 1 4 (0, 0) ≠ (5 : ℚ) / (1 + 4 + 2 * 1 : ℕ) := by
  have hacc : IsAcceptable 5 1 1 4 (0, 0) :=
    isAcceptable_zero_zero (n := 5) (d := 1) (l₁ := 1) (l₂ := 4) (by omega) (by omega)
  have hv := (theorem16 (n := 5) (d := 1) (l₁ := 1) (l₂ := 4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).1 (0, 0) hacc
  refine ⟨hacc, hv.2.1, hv.2.2, ?_, ?_⟩
  · rw [hv.2.1]; norm_num
  · rw [hv.2.2]; norm_num

/-- **Erratum 6a (Theorem 13, lines 815–818)**: `(n=10, d=4, l₁=2, l₂=7)` from `(6, 0)`
(`checkpoint1`) satisfies all printed hypotheses (and `l₁ + l₂ ≤ n`), yet fails free motion with
`v₁ = v₂ = 10 / 11 ≠ 1`. -/
theorem theorem13_counterexample :
    IsAcceptable 10 4 2 7 (6, 0) ∧
      ¬EntersFreeMotion 10 4 2 7 (6, 0) ∧
      avgSpeed1 10 4 2 7 (6, 0) = 10 / 11 ∧
      avgSpeed2 10 4 2 7 (6, 0) = 10 / 11 := by
  have hacc : IsAcceptable 10 4 2 7 (6, 0) :=
    isAcceptable_checkpoint1 (n := 10) (d := 4) (l₁ := 2) (l₂ := 7)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hv := (theorem13 (n := 10) (d := 4) (l₁ := 2) (l₂ := 7)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)).1 (6, 0) hacc
  have hnf : ¬EntersFreeMotion 10 4 2 7 (6, 0) :=
    not_entersFreeMotion_of_gt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (6, 0)
  have hv1 : avgSpeed1 10 4 2 7 (6, 0) = 10 / 11 := by rw [hv.2.1]; norm_num
  have hv2 : avgSpeed2 10 4 2 7 (6, 0) = 10 / 11 := by rw [hv.2.2]; norm_num
  exact ⟨hacc, hnf, hv1, hv2⟩

/-- **Erratum 6b (Theorem 13 worked example, lines 841–856)**: on the paper's own example
`(n=20, d=8, l₁=3, l₂=14)` from `(11, 0)`, every orbit enters a 21-cycle with speed
`20 / 21 ≠ 1`. -/
theorem theorem13_paper_example_counterexample :
    IsAcceptable 20 8 3 14 (11, 0) ∧
      ¬EntersFreeMotion 20 8 3 14 (11, 0) ∧
      avgSpeed1 20 8 3 14 (11, 0) = 20 / 21 ∧
      avgSpeed2 20 8 3 14 (11, 0) = 20 / 21 := by
  have hacc : IsAcceptable 20 8 3 14 (11, 0) :=
    isAcceptable_checkpoint1 (n := 20) (d := 8) (l₁ := 3) (l₂ := 14)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hv := (theorem13 (n := 20) (d := 8) (l₁ := 3) (l₂ := 14)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)).1 (11, 0) hacc
  have hnf : ¬EntersFreeMotion 20 8 3 14 (11, 0) :=
    not_entersFreeMotion_of_gt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (11, 0)
  have hv1 : avgSpeed1 20 8 3 14 (11, 0) = 20 / 21 := by rw [hv.2.1]; norm_num
  have hv2 : avgSpeed2 20 8 3 14 (11, 0) = 20 / 21 := by rw [hv.2.2]; norm_num
  exact ⟨hacc, hnf, hv1, hv2⟩

/-- **Erratum 6c (Theorem 13 universal disproof, lines 815–818)**: under the standing
assumptions and printed Theorem 13 hypotheses (`l₁ ≤ d`, `l₁ ≤ n - 2 * d`, `l₂ > n - d`,
`d < l₂ < 2 * d`, `l₁ + l₂ > 2 * d`), no state ever enters free motion. -/
theorem theorem13_no_free_motion {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₁_le : l₁ ≤ n - 2 * d)
    (hl₂_nd : n - d < l₂) (hl₂_gt : d < l₂) (hl₂_lt : l₂ < 2 * d) (h2d : 2 * d < l₁ + l₂)
    (s : ZMod n × ZMod n) :
    ¬EntersFreeMotion n d l₁ l₂ s := by
  have hl₁ : l₁ < n := lt_of_le_of_lt hl₁₂ hl₂
  have hl₂0 : 0 < l₂ := lt_trans hd0 hl₂_gt
  have hl₂' : l₂ < n := lt_of_lt_of_le hl₂_lt hd
  have hsub : n - 2 * d < l₁ + l₂ := by
    have : l₁ ≤ d := hl₁d
    have : l₁ ≤ n - d := le_trans hl₁_le (by omega)
    omega
  exact not_entersFreeMotion_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂' hsub h2d s

/-- **Erratum 7 (Theorem 15, lines 900–904)**: `(n=7, d=3, l₁=3, l₂=6)` from `(6, 0)`
(`checkpoint1`) satisfies all strict hypotheses of Theorem 15, yet `v₁ = v₂ = 7 / 11` rather
than `7 / (7 - 6 + 3 + 6) = 7 / 10`. -/
theorem theorem15_counterexample :
    IsAcceptable 7 3 3 6 (6, 0) ∧
      avgSpeed1 7 3 3 6 (6, 0) = 7 / 11 ∧
      avgSpeed2 7 3 3 6 (6, 0) = 7 / 11 ∧
      avgSpeed1 7 3 3 6 (6, 0) ≠ (7 : ℚ) / (7 - 2 * 3 + 3 + 6 : ℕ) := by
  have hacc : IsAcceptable 7 3 3 6 (6, 0) :=
    isAcceptable_checkpoint1 (n := 7) (d := 3) (l₁ := 3) (l₂ := 6)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hv := (theorem15 (n := 7) (d := 3) (l₁ := 3) (l₂ := 6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).1 (6, 0) hacc
  have hv1 : avgSpeed1 7 3 3 6 (6, 0) = 7 / 11 := by rw [hv.2.1]; norm_num
  have hv2 : avgSpeed2 7 3 3 6 (6, 0) = 7 / 11 := by rw [hv.2.2]; norm_num
  refine ⟨hacc, hv1, hv2, ?_⟩
  rw [hv1]
  norm_num

/-- **Erratum 8 (Theorem 18, lines 1025–1028)**: the printed condition `d < l₁ ≤ d` is empty. -/
theorem theorem18_printed_hyp_empty :
    ¬∃ d l₁ : ℕ, d < l₁ ∧ l₁ ≤ d := by
  rintro ⟨_, _, h1, h2⟩
  omega

/-- The paper's Theorem 18 example `(n=12, d=2, l₁=3, l₂=4)` satisfies the repaired condition
`d < l₁ < 2 * d` and realizes both free motion and collapse. -/
theorem theorem18_example :
    (∀ s : ZMod 12 × ZMod 12, IsAcceptable 12 2 3 4 s →
      EntersFreeMotion 12 2 3 4 s ∨ EntersCollapse 12 2 3 4 s) ∧
      (∃ s₁, IsAcceptable 12 2 3 4 s₁ ∧ EntersFreeMotion 12 2 3 4 s₁) ∧
      (∃ s₂, IsAcceptable 12 2 3 4 s₂ ∧ EntersCollapse 12 2 3 4 s₂) :=
  theorem18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **Erratum 9a (Theorem 19, lines 1081–1084)**: `(n=12, d=2, l₁=1, l₂=5)` satisfies Theorem 19's
printed hypotheses `l₂ ≥ 2 * d` and `l₁ + l₂ ≤ n - 2 * d` without `l₁ ≥ 2 * d`, yet has no
acceptable collapse state (every state enters free motion). -/
theorem theorem19_no_collapse_counterexample :
    ¬∃ s : ZMod 12 × ZMod 12, IsAcceptable 12 2 1 5 s ∧ EntersCollapse 12 2 1 5 s := by
  rintro ⟨s, _, hc⟩
  exact not_entersCollapse_of_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega : 1 ≤ 2)) s hc

/-- **Erratum 9b (Theorem 19 worked example, line 1127)**: the paper's example
`(n=12, d=2, l₁=6, l₂=7)` fails `l₁ + l₂ ≤ n - 2 * d` (`13 > 8`), and starting from `(8, 0)`
(`checkpoint1`) reaches a 17-cycle with speed `12 / 17 ∉ {0, 1}`. -/
theorem theorem19_paper_example_counterexample :
    IsAcceptable 12 2 6 7 (8, 0) ∧
      ¬EntersFreeMotion 12 2 6 7 (8, 0) ∧
      ¬EntersCollapse 12 2 6 7 (8, 0) ∧
      avgSpeed1 12 2 6 7 (8, 0) = 12 / 17 ∧
      avgSpeed2 12 2 6 7 (8, 0) = 12 / 17 := by
  have hacc : IsAcceptable 12 2 6 7 (8, 0) :=
    isAcceptable_checkpoint1 (n := 12) (d := 2) (l₁ := 6) (l₂ := 7)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hper : (step 12 2 6 7)^[17] (8, 0) = (8, 0) := by decide
  have hm1 : totalMove1 12 2 6 7 17 (8, 0) = 12 := by decide
  have hm2 : totalMove2 12 2 6 7 17 (8, 0) = 12 := by decide
  have hv := cycle_speed_witness (by omega) hper hm1 hm2
  have hnf : ¬EntersFreeMotion 12 2 6 7 (8, 0) := by
    intro hf
    have h1 := (avgSpeed_eq_one_of_entersFreeMotion hf).1
    rw [hv.1] at h1
    norm_num at h1
  have hnc : ¬EntersCollapse 12 2 6 7 (8, 0) := by
    intro hc
    have h0 := (avgSpeed_eq_zero_of_entersCollapse hc).1
    rw [hv.1] at h0
    norm_num at h0
  exact ⟨hacc, hnf, hnc, by simpa using hv.1, by simpa using hv.2⟩

/-- **Erratum 10 (Theorem 23, lines 1291–1293)**: `(n=5, d=2, l₁=2, l₂=3)` from `(2, 2)`
satisfies `n - 2 * d < l₁ ≤ l₂ ≤ n - d` (`1 < 2 ≤ 3 ≤ 3`), yet fails collapse with
`v₁ = v₂ = 5 / 6 ≠ 0`. -/
theorem theorem23_counterexample :
    IsAcceptable 5 2 2 3 (2, 2) ∧
      ¬EntersCollapse 5 2 2 3 (2, 2) ∧
      avgSpeed1 5 2 2 3 (2, 2) = 5 / 6 ∧
      avgSpeed2 5 2 2 3 (2, 2) = 5 / 6 := by
  have hacc : IsAcceptable 5 2 2 3 (2, 2) :=
    isAcceptable_dd (n := 5) (d := 2) (l₁ := 2) (l₂ := 3) (by omega) (by omega)
  have hper : (step 5 2 2 3)^[6] (2, 2) = (2, 2) := by decide
  have hm1 : totalMove1 5 2 2 3 6 (2, 2) = 5 := by decide
  have hm2 : totalMove2 5 2 2 3 6 (2, 2) = 5 := by decide
  have hv := cycle_speed_witness (by omega) hper hm1 hm2
  have hnc : ¬EntersCollapse 5 2 2 3 (2, 2) :=
    not_entersCollapse_of_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega : 2 ≤ 2)) (2, 2)
  exact ⟨hacc, hnc, by simpa using hv.1, by simpa using hv.2⟩

/-- **Erratum 11 (Theorem 24, lines 1342–1344)**: `(n=5, d=2, l₁=2, l₂=4)` from `(2, 2)`
satisfies `n - 2 * d < l₁ ≤ n - d` and `l₂ > n - d`, yet fails collapse with
`v₁ = v₂ = 5 / 7 ≠ 0`. -/
theorem theorem24_counterexample :
    IsAcceptable 5 2 2 4 (2, 2) ∧
      ¬EntersCollapse 5 2 2 4 (2, 2) ∧
      avgSpeed1 5 2 2 4 (2, 2) = 5 / 7 ∧
      avgSpeed2 5 2 2 4 (2, 2) = 5 / 7 := by
  have hacc : IsAcceptable 5 2 2 4 (2, 2) :=
    isAcceptable_dd (n := 5) (d := 2) (l₁ := 2) (l₂ := 4) (by omega) (by omega)
  have hper : (step 5 2 2 4)^[7] (2, 2) = (2, 2) := by decide
  have hm1 : totalMove1 5 2 2 4 7 (2, 2) = 5 := by decide
  have hm2 : totalMove2 5 2 2 4 7 (2, 2) = 5 := by decide
  have hv := cycle_speed_witness (by omega) hper hm1 hm2
  have hnc : ¬EntersCollapse 5 2 2 4 (2, 2) :=
    not_entersCollapse_of_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega : 2 ≤ 2)) (2, 2)
  exact ⟨hacc, hnc, by simpa using hv.1, by simpa using hv.2⟩

/-- **Erratum 12 (Section 5 Scenario 6, line 1498)**: on the Theorem 14 parameters
`(n=12, d=3, l₁=2, l₂=11)` from `(5, 0)`, `v₂ = 12 / 13 ≠ 2 / (2 + 11)` (typo `2` for `n`). -/
theorem section5_scenario6_counterexample :
    IsAcceptable 12 3 2 11 (5, 0) ∧
      avgSpeed2 12 3 2 11 (5, 0) = 12 / 13 ∧
      avgSpeed2 12 3 2 11 (5, 0) ≠ (2 : ℚ) / (2 + 11 : ℕ) := by
  have hacc : IsAcceptable 12 3 2 11 (5, 0) :=
    isAcceptable_checkpoint1 (n := 12) (d := 3) (l₁ := 2) (l₂ := 11)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hv := (theorem14 (n := 12) (d := 3) (l₁ := 2) (l₂ := 11)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).1 (5, 0) hacc
  have hv2 : avgSpeed2 12 3 2 11 (5, 0) = 12 / 13 := by rw [hv.2.2]; norm_num
  refine ⟨hacc, hv2, ?_⟩
  rw [hv2]; norm_num

end ErrataWitnesses

end Papers.arxiv_2104_09464
