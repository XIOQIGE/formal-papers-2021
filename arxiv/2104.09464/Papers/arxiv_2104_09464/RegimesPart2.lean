module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. V. Yashina, A. G. Tatashev, M. J. Fomina, "Discrete two-countour system with one-directional
motion", arXiv:2104.09464, https://arxiv.org/abs/2104.09464. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2104_09464.Checkpoints

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrete Two-Contour System: Regime Classification Part 2 (Theorems 9–16)

This module formalizes Subsections 4.9–4.16 (`Theorems 9–16`, lines 546–969) of M. V. Yashina,
A. G. Tatashev, and M. J. Fomina, *Discrete two-countour system with one-directional motion*
(`arXiv:2104.09464`, `archiv-OM-27_11_20.tex`).

## Main declarations

- `Papers.arxiv_2104_09464.theorem9`: **Theorem 9** (§4.9, repaired `l₂ ≤ n - 2d`) — single
  limit cycle with $v_1 = v_2 = n / (l_1 + l_2 + 2d)$.
- `Papers.arxiv_2104_09464.theorem10`: **Theorem 10** (§4.10) — self-organization when
  $l_1 \le d$, $l_1 \le n - 2d$, $n - 2d < l_2 \le n - d$, and $l_1 + l_2 \le 2d$.
- `Papers.arxiv_2104_09464.theorem11`: **Theorem 11** (§4.11) — single limit cycle with
  $v_1 = v_2 = n / (l_1 + l_2 + n - 2d)$.
- `Papers.arxiv_2104_09464.theorem12`: **Theorem 12** (§4.12) — self-organization when
  $l_1 \le d$, $l_1 \le n - 2d$, $n - d < l_2$, $d < l_2 < 2d$, and $l_1 + l_2 \le 2d$.
- `Papers.arxiv_2104_09464.theorem13`: **Theorem 13** (§4.13, repaired `l₁ + l₂ ≤ n` and
  corrected limit cycle) — single limit cycle with $v_1 = v_2 = n / (l_1 + l_2 + n - 2d)$.
- `Papers.arxiv_2104_09464.theorem14`: **Theorem 14** (§4.14) — single limit cycle with
  $v_1 = n / (2(l_1 + l_2))$ and $v_2 = n / (l_1 + l_2)$.
- `Papers.arxiv_2104_09464.theorem15`: **Theorem 15** (§4.15, repaired piecewise period) —
  single limit cycle with $v_1 = v_2 = n / \max(n - 2d + l_1 + l_2, 2(l_1 + l_2) - n)$.
- `Papers.arxiv_2104_09464.theorem16`, `Papers.arxiv_2104_09464.theorem16_source`:
  **Theorem 16** (§4.16, unified over $l_2 > n - 2d$) — single limit cycle with $v_1 = 1/2$ and
  $v_2 = 1$.

## Source correspondence

- Theorem 9 (lines 553–555): `theorem9`.
- Theorem 10 (lines 624–626): `theorem10`.
- Theorem 11 (lines 673–676): `theorem11`.
- Theorem 12 (lines 758–761): `theorem12`.
- Theorem 13 (lines 815–818): `theorem13`.
- Theorem 14 (lines 864–869): `theorem14`.
- Theorem 15 (lines 900–904): `theorem15`.
- Theorem 16 (lines 931–934, §4.16 heading line 927): `theorem16`, `theorem16_source`.

## Formalization Notes

See `README.md#formalization-notes` (with compiling counterexamples in
`ErrataCounterexamples.lean`) for Theorems 9, 13, and 15.
-/

public section

namespace Papers.arxiv_2104_09464

open Function

section Helpers

private lemma free_of_reach_free {n d l₁ l₂ : ℕ} [NeZero n] {s c : ZMod n × ZMod n}
    (hreach : ∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = c)
    (hc : IsFreeMotion n d l₁ l₂ c) :
    EntersFreeMotion n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1 := by
  rcases hreach with ⟨t₀, ht₀⟩
  have hfree : EntersFreeMotion n d l₁ l₂ s := by
    rw [entersFreeMotion_def]
    exact ⟨t₀, ht₀ ▸ hc⟩
  exact ⟨hfree, avgSpeed_eq_one_of_entersFreeMotion hfree⟩

private lemma self_org_of_checkpoints {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁ : l₁ < n) (hl₂0 : 0 < l₂) (hl₂ : l₂ < n)
    (hncol : l₁ ≤ d ∨ l₂ ≤ d)
    (hc1 : IsAcceptable n d l₁ l₂ (checkpoint1 n d l₁) →
      ∃ t₁, IsFreeMotion n d l₁ l₂ ((step n d l₁ l₂)^[t₁] (checkpoint1 n d l₁)))
    (hc2 : IsAcceptable n d l₁ l₂ (checkpoint2 n d l₂) →
      ∃ t₂, IsFreeMotion n d l₁ l₂ ((step n d l₁ l₂)^[t₂] (checkpoint2 n d l₂)))
    (hc3 : IsAcceptable n d l₁ l₂ (checkpoint3 n d l₁) →
      ∃ t₃, IsFreeMotion n d l₁ l₂ ((step n d l₁ l₂)^[t₃] (checkpoint3 n d l₁)))
    (hc4 : IsAcceptable n d l₁ l₂ (checkpoint4 n d l₂) →
      ∃ t₄, IsFreeMotion n d l₁ l₂ ((step n d l₁ l₂)^[t₄] (checkpoint4 n d l₂))) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1 := by
  intro s hs
  rcases classify_by_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ hs with
    hfree | hcol | ⟨c, hchk, hc_acc, _, ⟨t₀, ht₀⟩, _, _, _⟩
  · exact ⟨hfree, avgSpeed_eq_one_of_entersFreeMotion hfree⟩
  · exact absurd hcol (not_entersCollapse_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ hncol s)
  · rcases (isCheckpoint_iff n d l₁ l₂ c).mp hchk with rfl | rfl | rfl | rfl
    · obtain ⟨t₁, ht₁⟩ := hc1 hc_acc
      exact free_of_reach_free ⟨t₁ + t₀, by rw [iterate_add_apply, ht₀]⟩ ht₁
    · obtain ⟨t₂, ht₂⟩ := hc2 hc_acc
      exact free_of_reach_free ⟨t₂ + t₀, by rw [iterate_add_apply, ht₀]⟩ ht₂
    · obtain ⟨t₃, ht₃⟩ := hc3 hc_acc
      exact free_of_reach_free ⟨t₃ + t₀, by rw [iterate_add_apply, ht₀]⟩ ht₃
    · obtain ⟨t₄, ht₄⟩ := hc4 hc_acc
      exact free_of_reach_free ⟨t₄ + t₀, by rw [iterate_add_apply, ht₀]⟩ ht₄

private lemma two_cycle_sink_data {n d l₁ l₂ t₁ t₂ a₁ a₂ b₁ b₂ T A₁ A₂ : ℕ}
    {p q : ZMod n × ZMod n}
    (h1 : (step n d l₁ l₂)^[t₁] p = q ∧
      totalMove1 n d l₁ l₂ t₁ p = a₁ ∧ totalMove2 n d l₁ l₂ t₁ p = b₁)
    (h2 : (step n d l₁ l₂)^[t₂] q = p ∧
      totalMove1 n d l₁ l₂ t₂ q = a₂ ∧ totalMove2 n d l₁ l₂ t₂ q = b₂)
    (hT : t₁ + t₂ = T) (ha : a₁ + a₂ = A₁) (hb : b₁ + b₂ = A₂) :
    IsPeriodicPt (step n d l₁ l₂) T p ∧
      totalMove1 n d l₁ l₂ T p = A₁ ∧ totalMove2 n d l₁ l₂ T p = A₂ := by
  subst hT ha hb
  refine ⟨?_, ?_, ?_⟩
  · rw [IsPeriodicPt, IsFixedPt, add_comm t₁ t₂, iterate_add_apply, h1.1, h2.1]
  · rw [totalMove1_add, h1.1, h1.2.1, h2.2.1]
  · rw [totalMove2_add, h1.1, h1.2.2, h2.2.2]

private lemma unique_cycle_of_sink {n d l₁ l₂ T A₁ A₂ : ℕ} [NeZero n]
    (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁) (hl₁ : l₁ < n)
    (hl₂0 : 0 < l₂) (hl₂ : l₂ < n)
    (hsub : n - 2 * d < l₁ + l₂) (h2d : 2 * d < l₁ + l₂) (hncol : l₁ ≤ d ∨ l₂ ≤ d)
    (q : ZMod n × ZMod n) (hT : 0 < T)
    (hper : IsPeriodicPt (step n d l₁ l₂) T q)
    (hm1 : totalMove1 n d l₁ l₂ T q = A₁) (hm2 : totalMove2 n d l₁ l₂ T q = A₂)
    (hc1 : IsAcceptable n d l₁ l₂ (checkpoint1 n d l₁) →
      ∃ t₁ : ℕ, (step n d l₁ l₂)^[t₁] (checkpoint1 n d l₁) = q)
    (hc2 : IsAcceptable n d l₁ l₂ (checkpoint2 n d l₂) →
      ∃ t₂ : ℕ, (step n d l₁ l₂)^[t₂] (checkpoint2 n d l₂) = q)
    (hc3 : IsAcceptable n d l₁ l₂ (checkpoint3 n d l₁) →
      ∃ t₃ : ℕ, (step n d l₁ l₂)^[t₃] (checkpoint3 n d l₁) = q)
    (hc4 : IsAcceptable n d l₁ l₂ (checkpoint4 n d l₂) →
      ∃ t₄ : ℕ, (step n d l₁ l₂)^[t₄] (checkpoint4 n d l₂) = q) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      (∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = q) ∧
        avgSpeed1 n d l₁ l₂ s = (A₁ : ℚ) / T ∧
        avgSpeed2 n d l₁ l₂ s = (A₂ : ℚ) / T) ∧
      (∀ p : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ p →
        p ∈ periodicPts (step n d l₁ l₂) →
        (∃ k : ℕ, (step n d l₁ l₂)^[k] q = p) ∧
          minimalPeriod (step n d l₁ l₂) p = minimalPeriod (step n d l₁ l₂) q) := by
  have hmain : ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      (∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = q) ∧
        avgSpeed1 n d l₁ l₂ s = (A₁ : ℚ) / T ∧
        avgSpeed2 n d l₁ l₂ s = (A₂ : ℚ) / T := by
    intro s hs
    have hreach : ∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = q := by
      rcases classify_by_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ hs with
        hfree | hcol | ⟨c, hchk, hc_acc, _, ⟨t₀, ht₀⟩, _, _, _⟩
      · exact absurd hfree (not_entersFreeMotion_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ hsub h2d s)
      · exact absurd hcol (not_entersCollapse_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ hncol s)
      · rcases (isCheckpoint_iff n d l₁ l₂ c).mp hchk with rfl | rfl | rfl | rfl
        · obtain ⟨t₁, ht₁⟩ := hc1 hc_acc
          exact ⟨t₁ + t₀, by rw [iterate_add_apply, ht₀, ht₁]⟩
        · obtain ⟨t₂, ht₂⟩ := hc2 hc_acc
          exact ⟨t₂ + t₀, by rw [iterate_add_apply, ht₀, ht₂]⟩
        · obtain ⟨t₃, ht₃⟩ := hc3 hc_acc
          exact ⟨t₃ + t₀, by rw [iterate_add_apply, ht₀, ht₃]⟩
        · obtain ⟨t₄, ht₄⟩ := hc4 hc_acc
          exact ⟨t₄ + t₀, by rw [iterate_add_apply, ht₀, ht₄]⟩
    rcases hreach with ⟨t₀, ht₀⟩
    have havg := avgSpeed_eq_of_reach_isPeriodicPt hT ht₀ hper
    rw [hm1, hm2] at havg
    exact ⟨⟨t₀, ht₀⟩, havg⟩
  refine ⟨hmain, single_limitCycle_of_sink q fun p hp _ ↦ (hmain p hp).1⟩

end Helpers

section Theorems9To16

/-- **Theorem 9** (`archiv-OM-27_11_20.tex`, §4.9, lines 553–555, repaired with
`l₂ ≤ n - 2 * d`): when `l₁ ≤ d`, `2 * d ≤ l₂ ≤ n - 2 * d`, and `l₁ + l₂ > n - 2 * d`, there
is a single limit cycle and every acceptable state achieves `v₁ = v₂ = n / (l₁ + l₂ + 2 * d)`.
-/
theorem theorem9 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂_ge : 2 * d ≤ l₂)
    (hl₂_le : l₂ ≤ n - 2 * d) (hsub : n - 2 * d < l₁ + l₂) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      (∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = checkpoint1 n d l₁) ∧
        avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
        avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ)) ∧
      (∀ p : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ p →
        p ∈ periodicPts (step n d l₁ l₂) →
        (∃ k : ℕ, (step n d l₁ l₂)^[k] (checkpoint1 n d l₁) = p) ∧
          minimalPeriod (step n d l₁ l₂) p =
            minimalPeriod (step n d l₁ l₂) (checkpoint1 n d l₁)) := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have h2d : 2 * d < l₁ + l₂ := by omega
  have hl₁_le : l₁ ≤ n - 2 * d := by omega
  have hT_eq : l₂ + d + (l₁ + d) = l₁ + l₂ + 2 * d := by omega
  have hm1_eq : n - l₁ - d + (l₁ + d) = n := by omega
  have hm2_eq : l₂ + d + (n - l₂ - d) = n := by omega
  have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨hl₁_le, hsub⟩⟩)
  have hc21 := c2_to_c1_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨hl₂_le, hsub⟩⟩)
  have hcyc := two_cycle_sink_data hc12 hc21 hT_eq hm1_eq hm2_eq
  have hc34 := c3_to_c4 hd0 hd hl₁0 hl₁ hl₂ hl₁d h2d
  have hc42 := c4_to_c2 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂_ge (by omega)
  refine unique_cycle_of_sink hd0 hd hl₁0 hl₁ hl₂0 hl₂ hsub h2d (Or.inl hl₁d)
    (checkpoint1 n d l₁) (by omega) hcyc.1 hcyc.2.1 hcyc.2.2 ?_ ?_ ?_ ?_
  · intro _; exact ⟨0, rfl⟩
  · intro _; exact ⟨l₁ + d, hc21.1⟩
  · intro _; exact ⟨(l₁ + d) + (n + d) + (l₂ - d),
      by rw [iterate_add_apply, iterate_add_apply, hc34.1, hc42.1, hc21.1]⟩
  · intro _; exact ⟨(l₁ + d) + (n + d),
      by rw [iterate_add_apply, hc42.1, hc21.1]⟩

/-- **Theorem 10** (`archiv-OM-27_11_20.tex`, §4.10, lines 624–626): when `l₁ ≤ d`,
`l₁ ≤ n - 2 * d`, `n - 2 * d < l₂ ≤ n - d`, and `l₁ + l₂ ≤ 2 * d`, every acceptable state enters
free motion. -/
theorem theorem10 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₁_le : l₁ ≤ n - 2 * d)
    (hl₂_gt : n - 2 * d < l₂) (hl₂_le : l₂ ≤ n - d) (h2d : l₁ + l₂ ≤ 2 * d) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1 := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hc3_free := (isFreeMotion_checkpoint3_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d h2d).2
  have hc4_free : IsFreeMotion n d l₁ l₂ (checkpoint4 n d l₂) := by
    rcases le_or_gt l₂ d with hl₂d | hl₂d
    · exact (isFreeMotion_checkpoint4_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂d h2d).2
    · exact c4_free_of_lt_2d hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂d (by omega) h2d
  have hc24 := c2_to_c4 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂_gt hl₁d (by omega)
  have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨hl₁_le, by omega⟩⟩)
  refine self_org_of_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inl hl₁d) ?_ ?_ ?_ ?_
  · intro _
    exact ⟨(l₂ + d) + (n - d),
      by rw [add_comm, iterate_add_apply, hc12.1, hc24.1]; exact hc4_free⟩
  · intro _; exact ⟨n - d, by rw [hc24.1]; exact hc4_free⟩
  · intro _; exact ⟨0, hc3_free⟩
  · intro _; exact ⟨0, hc4_free⟩

/-- **Theorem 11** (`archiv-OM-27_11_20.tex`, §4.11, lines 673–676): when `l₁ ≤ d`,
`l₁ ≤ n - 2 * d`, `d < l₂ < 2 * d`, `n - 2 * d < l₂ ≤ n - d`, and `l₁ + l₂ > 2 * d`, there is a
single limit cycle and every acceptable state achieves `v₁ = v₂ = n / (l₁ + l₂ + n - 2 * d)`. -/
theorem theorem11 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₁_le : l₁ ≤ n - 2 * d)
    (hl₂_gt : d < l₂) (hl₂_lt : l₂ < 2 * d) (hl₂_sub : n - 2 * d < l₂)
    (hl₂_le : l₂ ≤ n - d) (h2d : 2 * d < l₁ + l₂) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      (∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = checkpoint4 n d l₂) ∧
        avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ) ∧
        avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ)) ∧
      (∀ p : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ p →
        p ∈ periodicPts (step n d l₁ l₂) →
        (∃ k : ℕ, (step n d l₁ l₂)^[k] (checkpoint4 n d l₂) = p) ∧
          minimalPeriod (step n d l₁ l₂) p =
            minimalPeriod (step n d l₁ l₂) (checkpoint4 n d l₂)) := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hsub : n - 2 * d < l₁ + l₂ := by omega
  have hT_eq : (n - d + l₁) + (l₂ - d) = l₁ + l₂ + n - 2 * d := by omega
  have hm1_eq : (n - d + l₁) + (d - l₁) = n := by omega
  have hm2_eq : (n + d - l₂) + (l₂ - d) = n := by omega
  have hc43 := c4_to_c3 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂_gt hl₂_lt h2d (by omega)
  have hc34 := c3_to_c4 hd0 hd hl₁0 hl₁ hl₂ hl₁d h2d
  have hcyc := two_cycle_sink_data hc43 hc34 hT_eq hm1_eq hm2_eq
  have hc24 := c2_to_c4 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂_sub hl₁d (by omega)
  have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨hl₁_le, hsub⟩⟩)
  refine unique_cycle_of_sink hd0 hd hl₁0 hl₁ hl₂0 hl₂ hsub h2d (Or.inl hl₁d)
    (checkpoint4 n d l₂) (by omega) hcyc.1 hcyc.2.1 hcyc.2.2 ?_ ?_ ?_ ?_
  · intro _; exact ⟨(n - d) + (l₂ + d), by rw [iterate_add_apply, hc12.1, hc24.1]⟩
  · intro _; exact ⟨n - d, hc24.1⟩
  · intro _; exact ⟨l₂ - d, hc34.1⟩
  · intro _; exact ⟨0, rfl⟩

/-- **Theorem 12** (`archiv-OM-27_11_20.tex`, §4.12, lines 758–761): when `l₁ ≤ d`,
`l₁ ≤ n - 2 * d`, `l₂ > n - d`, `d < l₂ < 2 * d`, and `l₁ + l₂ ≤ 2 * d`, every acceptable state
enters free motion. -/
theorem theorem12 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₁_le : l₁ ≤ n - 2 * d)
    (hl₂_nd : n - d < l₂) (hl₂_gt : d < l₂) (hl₂_lt : l₂ < 2 * d)
    (h2d : l₁ + l₂ ≤ 2 * d) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1 := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hc3_free := (isFreeMotion_checkpoint3_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d h2d).2
  have hc4_free := c4_free_of_lt_2d hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂_gt hl₂_lt h2d
  have hc24 := c2_to_c4_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) (by omega)
  have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inr ⟨by omega, hl₁_le⟩)
  refine self_org_of_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inl hl₁d) ?_ ?_ ?_ ?_
  · intro _
    exact ⟨(l₂ + d) + (n - d),
      by rw [add_comm, iterate_add_apply, hc12.1, hc24.1]; exact hc4_free⟩
  · intro _; exact ⟨n - d, by rw [hc24.1]; exact hc4_free⟩
  · intro _; exact ⟨0, hc3_free⟩
  · intro _; exact ⟨0, hc4_free⟩

/-- **Theorem 13** (`archiv-OM-27_11_20.tex`, §4.13, lines 815–818, repaired with `l₁ + l₂ ≤ n`
and corrected limit cycle): when `l₁ ≤ d`, `l₁ ≤ n - 2 * d`, `l₂ > n - d`, `d < l₂ < 2 * d`,
and `2 * d < l₁ + l₂ ≤ n`, there is a single limit cycle and every acceptable state achieves
`v₁ = v₂ = n / (l₁ + l₂ + n - 2 * d)`. -/
theorem theorem13 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₁_le : l₁ ≤ n - 2 * d)
    (hl₂_nd : n - d < l₂) (hl₂_gt : d < l₂) (hl₂_lt : l₂ < 2 * d) (h2d : 2 * d < l₁ + l₂)
    (hle : l₁ + l₂ ≤ n) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      (∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = checkpoint4 n d l₂) ∧
        avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ) ∧
        avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ)) ∧
      (∀ p : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ p →
        p ∈ periodicPts (step n d l₁ l₂) →
        (∃ k : ℕ, (step n d l₁ l₂)^[k] (checkpoint4 n d l₂) = p) ∧
          minimalPeriod (step n d l₁ l₂) p =
            minimalPeriod (step n d l₁ l₂) (checkpoint4 n d l₂)) := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hsub : n - 2 * d < l₁ + l₂ := by omega
  have hT_eq : (n - d + l₁) + (l₂ - d) = l₁ + l₂ + n - 2 * d := by omega
  have hm1_eq : (n - d + l₁) + (d - l₁) = n := by omega
  have hm2_eq : (n + d - l₂) + (l₂ - d) = n := by omega
  have hc43 := c4_to_c3 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂_gt hl₂_lt h2d hle
  have hc34 := c3_to_c4 hd0 hd hl₁0 hl₁ hl₂ hl₁d h2d
  have hcyc := two_cycle_sink_data hc43 hc34 hT_eq hm1_eq hm2_eq
  have hc24 := c2_to_c4_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) hle
  have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inr ⟨by omega, hl₁_le⟩)
  refine unique_cycle_of_sink hd0 hd hl₁0 hl₁ hl₂0 hl₂ hsub h2d (Or.inl hl₁d)
    (checkpoint4 n d l₂) (by omega) hcyc.1 hcyc.2.1 hcyc.2.2 ?_ ?_ ?_ ?_
  · intro _; exact ⟨(n - d) + (l₂ + d), by rw [iterate_add_apply, hc12.1, hc24.1]⟩
  · intro _; exact ⟨n - d, hc24.1⟩
  · intro _; exact ⟨l₂ - d, hc34.1⟩
  · intro _; exact ⟨0, rfl⟩

/-- **Theorem 14** (`archiv-OM-27_11_20.tex`, §4.14, lines 864–869): when `l₁ ≤ d`,
`l₁ ≤ n - 2 * d`, `l₂ > n - d`, and `l₁ + l₂ > n`, there is a single limit cycle and every
acceptable state achieves `v₁ = n / (2 * (l₁ + l₂))` and `v₂ = n / (l₁ + l₂)`. -/
theorem theorem14 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₁_le : l₁ ≤ n - 2 * d)
    (hl₂_nd : n - d < l₂) (hgt : n < l₁ + l₂) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      (∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = checkpoint1 n d l₁) ∧
        avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (2 * (l₁ + l₂) : ℕ) ∧
        avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ : ℕ)) ∧
      (∀ p : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ p →
        p ∈ periodicPts (step n d l₁ l₂) →
        (∃ k : ℕ, (step n d l₁ l₂)^[k] (checkpoint1 n d l₁) = p) ∧
          minimalPeriod (step n d l₁ l₂) p =
            minimalPeriod (step n d l₁ l₂) (checkpoint1 n d l₁)) := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hl₂_gt : d < l₂ := by omega
  have hsub : n - 2 * d < l₁ + l₂ := by omega
  have h2d : 2 * d < l₁ + l₂ := by omega
  have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inr ⟨by omega, hl₁_le⟩)
  have hc23 := c2_to_c3_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) hgt hl₁d
  have hc34 := c3_to_c4 hd0 hd hl₁0 hl₁ hl₂ hl₁d h2d
  have hc41 := c4_to_c1 hd0 hd hl₁0 hl₁ hl₂ hl₁d hl₂_gt hgt
  have hT_eq : (l₂ + d + l₁) + ((l₂ - d) + l₁) = 2 * (l₁ + l₂) := by omega
  have hm1_eq : (n - l₁ - d + l₁) + ((d - l₁) + l₁) = n := by omega
  have hm2_eq : (l₂ + d + (n - l₂)) + ((l₂ - d) + (n - l₂)) = 2 * n := by omega
  have h13 : (step n d l₁ l₂)^[l₂ + d + l₁] (checkpoint1 n d l₁) = checkpoint3 n d l₁ ∧
      totalMove1 n d l₁ l₂ (l₂ + d + l₁) (checkpoint1 n d l₁) = n - l₁ - d + l₁ ∧
      totalMove2 n d l₁ l₂ (l₂ + d + l₁) (checkpoint1 n d l₁) = l₂ + d + (n - l₂) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [add_comm (l₂ + d) l₁, iterate_add_apply, hc12.1, hc23.1]
    · rw [totalMove1_add, hc12.1, hc12.2.1, hc23.2.1]
    · rw [totalMove2_add, hc12.1, hc12.2.2, hc23.2.2]
  have h31 : (step n d l₁ l₂)^[(l₂ - d) + l₁] (checkpoint3 n d l₁) = checkpoint1 n d l₁ ∧
      totalMove1 n d l₁ l₂ ((l₂ - d) + l₁) (checkpoint3 n d l₁) = (d - l₁) + l₁ ∧
      totalMove2 n d l₁ l₂ ((l₂ - d) + l₁) (checkpoint3 n d l₁) = (l₂ - d) + (n - l₂) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [add_comm (l₂ - d) l₁, iterate_add_apply, hc34.1, hc41.1]
    · rw [totalMove1_add, hc34.1, hc34.2.1, hc41.2.1]
    · rw [totalMove2_add, hc34.1, hc34.2.2, hc41.2.2]
  have hcyc := two_cycle_sink_data h13 h31 hT_eq hm1_eq hm2_eq
  have hres := unique_cycle_of_sink hd0 hd hl₁0 hl₁ hl₂0 hl₂ hsub h2d (Or.inl hl₁d)
    (checkpoint1 n d l₁) (by omega) hcyc.1 hcyc.2.1 hcyc.2.2 ?_ ?_ ?_ ?_
  · refine ⟨fun s hs ↦ ?_, hres.2⟩
    obtain ⟨hr, hv1, hv2⟩ := hres.1 s hs
    refine ⟨hr, hv1, ?_⟩
    rw [hv2]
    have hsumq : ((l₁ + l₂ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
  · intro _; exact ⟨0, rfl⟩
  · intro _; exact ⟨((l₂ - d) + l₁) + l₁,
      by rw [iterate_add_apply, hc23.1, h31.1]⟩
  · intro _; exact ⟨(l₂ - d) + l₁, h31.1⟩
  · intro _; exact ⟨l₁, hc41.1⟩

/-- **Theorem 15** (`archiv-OM-27_11_20.tex`, §4.15, lines 900–904, repaired with piecewise period):
when `l₁ ≤ d`, `n - 2 * d < l₁ ≤ n - d`, `l₂ > n - d`, and `l₁ + l₂ > n`, there is a single limit
cycle and every acceptable state achieves
`v₁ = v₂ = n / max (n - 2 * d + l₁ + l₂) (2 * (l₁ + l₂) - n)`. -/
theorem theorem15 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₁_gt : n - 2 * d < l₁)
    (hl₁_le : l₁ ≤ n - d) (hl₂_nd : n - d < l₂) (hgt : n < l₁ + l₂) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      (∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = checkpoint1 n d l₁) ∧
        avgSpeed1 n d l₁ l₂ s =
          (n : ℚ) / (max (n - 2 * d + l₁ + l₂) (2 * (l₁ + l₂) - n) : ℕ) ∧
        avgSpeed2 n d l₁ l₂ s =
          (n : ℚ) / (max (n - 2 * d + l₁ + l₂) (2 * (l₁ + l₂) - n) : ℕ)) ∧
      (∀ p : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ p →
        p ∈ periodicPts (step n d l₁ l₂) →
        (∃ k : ℕ, (step n d l₁ l₂)^[k] (checkpoint1 n d l₁) = p) ∧
          minimalPeriod (step n d l₁ l₂) p =
            minimalPeriod (step n d l₁ l₂) (checkpoint1 n d l₁)) := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hl₂_gt : d < l₂ := by omega
  have hsub : n - 2 * d < l₁ + l₂ := by omega
  have h2d : 2 * d < l₁ + l₂ := by omega
  have hc23 := c2_to_c3_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) hgt hl₁d
  have hc34 := c3_to_c4 hd0 hd hl₁0 hl₁ hl₂ hl₁d h2d
  have hc41 := c4_to_c1 hd0 hd hl₁0 hl₁ hl₂ hl₁d hl₂_gt hgt
  have h31 : (step n d l₁ l₂)^[(l₂ - d) + l₁] (checkpoint3 n d l₁) = checkpoint1 n d l₁ ∧
      totalMove1 n d l₁ l₂ ((l₂ - d) + l₁) (checkpoint3 n d l₁) = (d - l₁) + l₁ ∧
      totalMove2 n d l₁ l₂ ((l₂ - d) + l₁) (checkpoint3 n d l₁) = (l₂ - d) + (n - l₂) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [add_comm (l₂ - d) l₁, iterate_add_apply, hc34.1, hc41.1]
    · rw [totalMove1_add, hc34.1, hc34.2.1, hc41.2.1]
    · rw [totalMove2_add, hc34.1, hc34.2.2, hc41.2.2]
  by_cases hle : l₁ + l₂ ≤ 2 * (n - d)
  · have hmax : max (n - 2 * d + l₁ + l₂) (2 * (l₁ + l₂) - n) = n - 2 * d + l₁ + l₂ :=
      Nat.max_eq_left (by omega)
    have hT_eq : (n - d) + ((l₂ - d) + l₁) = n - 2 * d + l₁ + l₂ := by omega
    have hm1_eq : (n - d) + ((d - l₁) + l₁) = n := by omega
    have hm2_eq : d + ((l₂ - d) + (n - l₂)) = n := by omega
    have hc13 := c1_to_c3 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁_gt hl₁d hle
    have hcyc := two_cycle_sink_data hc13 h31 hT_eq hm1_eq hm2_eq
    have hres := unique_cycle_of_sink hd0 hd hl₁0 hl₁ hl₂0 hl₂ hsub h2d (Or.inl hl₁d)
      (checkpoint1 n d l₁) (by omega) hcyc.1 hcyc.2.1 hcyc.2.2 ?_ ?_ ?_ ?_
    · rw [← hmax] at hres; exact hres
    · intro _; exact ⟨0, rfl⟩
    · intro _; exact ⟨((l₂ - d) + l₁) + l₁, by rw [iterate_add_apply, hc23.1, h31.1]⟩
    · intro _; exact ⟨(l₂ - d) + l₁, h31.1⟩
    · intro _; exact ⟨l₁, hc41.1⟩
  · have hgt2 : 2 * (n - d) < l₁ + l₂ := by omega
    have hmax : max (n - 2 * d + l₁ + l₂) (2 * (l₁ + l₂) - n) = 2 * (l₁ + l₂) - n :=
      Nat.max_eq_right (by omega)
    have hT_eq : (l₂ + d - n + l₁) + ((l₂ - d) + l₁) = 2 * (l₁ + l₂) - n := by omega
    have hm1_eq : (n - l₁ - d + l₁) + ((d - l₁) + l₁) = n := by omega
    have hm2_eq : (l₂ + d - n + (n - l₂)) + ((l₂ - d) + (n - l₂)) = n := by omega
    have hc12 := c1_to_c2_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) (by omega) hgt2
    have h13 : (step n d l₁ l₂)^[l₂ + d - n + l₁] (checkpoint1 n d l₁) = checkpoint3 n d l₁ ∧
        totalMove1 n d l₁ l₂ (l₂ + d - n + l₁) (checkpoint1 n d l₁) = n - l₁ - d + l₁ ∧
        totalMove2 n d l₁ l₂ (l₂ + d - n + l₁) (checkpoint1 n d l₁) = l₂ + d - n + (n - l₂) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [add_comm (l₂ + d - n) l₁, iterate_add_apply, hc12.1, hc23.1]
      · rw [totalMove1_add, hc12.1, hc12.2.1, hc23.2.1]
      · rw [totalMove2_add, hc12.1, hc12.2.2, hc23.2.2]
    have hcyc := two_cycle_sink_data h13 h31 hT_eq hm1_eq hm2_eq
    have hres := unique_cycle_of_sink hd0 hd hl₁0 hl₁ hl₂0 hl₂ hsub h2d (Or.inl hl₁d)
      (checkpoint1 n d l₁) (by omega) hcyc.1 hcyc.2.1 hcyc.2.2 ?_ ?_ ?_ ?_
    · rw [← hmax] at hres; exact hres
    · intro _; exact ⟨0, rfl⟩
    · intro _; exact ⟨((l₂ - d) + l₁) + l₁, by rw [iterate_add_apply, hc23.1, h31.1]⟩
    · intro _; exact ⟨(l₂ - d) + l₁, h31.1⟩
    · intro _; exact ⟨l₁, hc41.1⟩

/-- **Theorem 16** (`archiv-OM-27_11_20.tex`, §4.16, lines 927, 931–934, unified over
`l₂ > n - 2d`): when `l₁ ≤ d`, `l₁ ≤ n - 2 * d`, `n - 2 * d < l₂`, `l₂ ≥ 2 * d`, and
`l₁ + l₂ ≤ n`, there is a single limit cycle and every acceptable state achieves `v₁ = 1 / 2` and
`v₂ = 1`. -/
theorem theorem16 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₁_le : l₁ ≤ n - 2 * d)
    (hl₂_gt : n - 2 * d < l₂) (hl₂_ge : 2 * d ≤ l₂) (hle : l₁ + l₂ ≤ n) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      (∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = checkpoint2 n d l₂) ∧
        avgSpeed1 n d l₁ l₂ s = 1 / 2 ∧ avgSpeed2 n d l₁ l₂ s = 1) ∧
      (∀ p : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ p →
        p ∈ periodicPts (step n d l₁ l₂) →
        (∃ k : ℕ, (step n d l₁ l₂)^[k] (checkpoint2 n d l₂) = p) ∧
          minimalPeriod (step n d l₁ l₂) p =
            minimalPeriod (step n d l₁ l₂) (checkpoint2 n d l₂)) := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hsub : n - 2 * d < l₁ + l₂ := by omega
  have h2d : 2 * d < l₁ + l₂ := by omega
  have hT_eq : (n - d) + (n + d) = 2 * n := by omega
  have hm1_eq : d + (n - d) = n := by omega
  have hm2_eq : (n - d) + (n + d) = 2 * n := by omega
  have hc24 := c2_to_c4 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂_gt hl₁d hle
  have hc42 := c4_to_c2 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂_ge hle
  have hcyc := two_cycle_sink_data hc24 hc42 hT_eq hm1_eq hm2_eq
  have hc34 := c3_to_c4 hd0 hd hl₁0 hl₁ hl₂ hl₁d h2d
  have hc12 : (step n d l₁ l₂)^[l₂ + d] (checkpoint1 n d l₁) = checkpoint2 n d l₂ ∧
      totalMove1 n d l₁ l₂ (l₂ + d) (checkpoint1 n d l₁) = n - l₁ - d ∧
      totalMove2 n d l₁ l₂ (l₂ + d) (checkpoint1 n d l₁) = l₂ + d := by
    rcases le_or_gt (l₂ + d) n with hl₂_n | hl₂_n
    · exact c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
        (Or.inl ⟨hl₂_n, Or.inl ⟨hl₁_le, hsub⟩⟩)
    · exact c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
        (Or.inr ⟨hl₂_n, hl₁_le⟩)
  have hres := unique_cycle_of_sink hd0 hd hl₁0 hl₁ hl₂0 hl₂ hsub h2d (Or.inl hl₁d)
    (checkpoint2 n d l₂) (by omega) hcyc.1 hcyc.2.1 hcyc.2.2 ?_ ?_ ?_ ?_
  · refine ⟨fun s hs ↦ ?_, hres.2⟩
    obtain ⟨hr, hv1, hv2⟩ := hres.1 s hs
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    refine ⟨hr, ?_, ?_⟩
    · rw [hv1]; push_cast; field_simp
    · rw [hv2]; push_cast; field_simp
  · intro _; exact ⟨l₂ + d, hc12.1⟩
  · intro _; exact ⟨0, rfl⟩
  · intro _; exact ⟨(n + d) + (l₂ - d), by rw [iterate_add_apply, hc34.1, hc42.1]⟩
  · intro _; exact ⟨n + d, hc42.1⟩

/-- Theorem 16 specialization to the printed hypothesis `l₂ > n - d` (lines 931–934). -/
theorem theorem16_source {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₁_le : l₁ ≤ n - 2 * d)
    (hl₂_nd : n - d < l₂) (hl₂_ge : 2 * d ≤ l₂) (hle : l₁ + l₂ ≤ n) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      (∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = checkpoint2 n d l₂) ∧
        avgSpeed1 n d l₁ l₂ s = 1 / 2 ∧ avgSpeed2 n d l₁ l₂ s = 1) ∧
      (∀ p : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ p →
        p ∈ periodicPts (step n d l₁ l₂) →
        (∃ k : ℕ, (step n d l₁ l₂)^[k] (checkpoint2 n d l₂) = p) ∧
          minimalPeriod (step n d l₁ l₂) p =
            minimalPeriod (step n d l₁ l₂) (checkpoint2 n d l₂)) :=
  theorem16 hd0 hd hl₁0 hl₁₂ hl₂ hl₁d hl₁_le (by omega) hl₂_ge hle

end Theorems9To16

end Papers.arxiv_2104_09464
