module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. V. Yashina, A. G. Tatashev, M. J. Fomina, "Discrete two-countour system with one-directional
motion", arXiv:2104.09464, https://arxiv.org/abs/2104.09464. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2104_09464.Checkpoints

import Mathlib.Tactic.Ring

/-!
# Discrete Two-Contour System: Regime Classification Part 1 (Theorems 1–8)

This module formalizes Subsections 4.1–4.8 (`Theorems 1–8`, lines 128–543) of M. V. Yashina,
A. G. Tatashev, and M. J. Fomina, *Discrete two-countour system with one-directional motion*
(`arXiv:2104.09464`, `archiv-OM-27_11_20.tex`).

## Main declarations

- `Papers.arxiv_2104_09464.theorem1`: **Theorem 1** (§4.1) — self-organization when
  $l_2 \le d$ and $l_1 + l_2 \le n - 2d$.
- `Papers.arxiv_2104_09464.theorem2`: **Theorem 2** (§4.2) — $v = 1$ or
  $v = n / (l_1 + l_2 + 2d)$ when $l_2 \le d$, $l_2 \le n - 2d$, and $l_1 + l_2 > n - 2d$
  (both realized).
- `Papers.arxiv_2104_09464.theorem3`: **Theorem 3** (§4.3) — self-organization when $l_2 \le d$,
  $l_1 \le n - 2d$, and $l_2 > n - 2d$.
- `Papers.arxiv_2104_09464.theorem4`: **Theorem 4** (§4.4) — self-organization when
  $l_2 \le d$ and $l_1 > n - 2d$.
- `Papers.arxiv_2104_09464.theorem5`, `Papers.arxiv_2104_09464.theorem5_sharp`,
  `Papers.arxiv_2104_09464.theorem5_sharp_iff`: **Theorem 5** (§4.5, repaired) —
  self-organization under $l_1 \le d < l_2$, $l_1 + l_2 \le 2d$, and $l_1 + l_2 \le n - 2d$
  (plus sharp sufficient condition and $\leftrightarrow$ characterization
  $l_1 + l_2 \le n - 2d \lor l_2 > n - 2d$).
- `Papers.arxiv_2104_09464.theorem6`: **Theorem 6** (§4.6, repaired) — $v = 1$ or
  $v = n / (n - 2d + l_1 + l_2)$ when $l_1 \le d < l_2 < 2d$ and $2d < l_1 + l_2 \le n - 2d$
  (both realized).
- `Papers.arxiv_2104_09464.theorem7`: **Theorem 7** (§4.7, repaired) — self-organization when
  $l_1 \le d$, $l_2 \ge 2d$, and $l_1 + l_2 \le n - 2d$.
- `Papers.arxiv_2104_09464.theorem8`: **Theorem 8** (§4.8, repaired) —
  $v = n / (l_1 + l_2 + 2d)$ or $v = n / (l_1 + l_2 + n - 2d)$ when $l_1 \le d < l_2 < 2d$,
  $l_2 \le n - 2d$, $l_1 + l_2 > n - 2d$, and $l_1 + l_2 > 2d$ (both cycles realized).

## Source correspondence

- Theorem 1 (lines 133–136): `theorem1`.
- Theorem 2 (lines 176–179): `theorem2`.
- Theorem 3 (lines 215–217): `theorem3`.
- Theorem 4 (lines 266–269): `theorem4`.
- Theorem 5 (lines 315–317): `theorem5`, `theorem5_sharp`, `theorem5_sharp_iff`.
- Theorem 6 (lines 364–369): `theorem6`.
- Theorem 7 (lines 422–424): `theorem7`.
- Theorem 8 (lines 476–482): `theorem8`.

## Formalization Notes

See `README.md#formalization-notes` (with compiling counterexamples in
`ErrataCounterexamples.lean`) for Theorems 5, 6, 7, and 8.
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

private lemma free_c2_of_le_sub {n d l₁ l₂ : ℕ} (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₂0 : 0 < l₂) (hle : l₁ + l₂ ≤ n - 2 * d) :
    IsAcceptable n d l₁ l₂ (checkpoint2 n d l₂) ∧
      IsFreeMotion n d l₁ l₂ (checkpoint2 n d l₂) := by
  have hsw := isFreeMotion_checkpoint1_of_le_sub (n := n) (d := d) (l₁ := l₂) (l₂ := l₁)
    hd0 hd hl₂0 hl₁0 (by omega)
  refine ⟨?_, ?_⟩
  · exact isAcceptable_checkpoint2 hd0 hd (by omega) (by omega) (by omega)
  · rw [← swap_checkpoint1, isFreeMotion_swap]
    exact hsw.2

private lemma two_cycle_data {n d l₁ l₂ t₁ t₂ a₁ a₂ b₁ b₂ T A₁ A₂ : ℕ}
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

private lemma speed_of_reach_cycle {n d l₁ l₂ T A₁ A₂ : ℕ} [NeZero n]
    {s p : ZMod n × ZMod n} (hT : 0 < T) (hreach : ∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s = p)
    (hper : IsPeriodicPt (step n d l₁ l₂) T p) (hm1 : totalMove1 n d l₁ l₂ T p = A₁)
    (hm2 : totalMove2 n d l₁ l₂ T p = A₂) :
    avgSpeed1 n d l₁ l₂ s = (A₁ : ℚ) / T ∧ avgSpeed2 n d l₁ l₂ s = (A₂ : ℚ) / T := by
  rcases hreach with ⟨t₀, ht₀⟩
  have havg := avgSpeed_eq_of_reach_isPeriodicPt hT ht₀ hper
  rwa [hm1, hm2] at havg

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

end Helpers

section Theorems1To8

/-- **Theorem 1** (`archiv-OM-27_11_20.tex`, §4.1, lines 133–136): when `l₂ ≤ d` and
`l₁ + l₂ ≤ n - 2 * d`, every acceptable initial state enters free motion with `v₁ = v₂ = 1`. -/
theorem theorem1 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₂d : l₂ ≤ d) (hle : l₁ + l₂ ≤ n - 2 * d) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1 := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  refine self_org_of_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inr hl₂d) ?_ ?_ ?_ ?_
  · intro _; exact ⟨0, (isFreeMotion_checkpoint1_of_le_sub hd0 hd hl₁0 hl₂0 hle).2⟩
  · intro _; exact ⟨0, (free_c2_of_le_sub hd0 hd hl₁0 hl₂0 hle).2⟩
  · intro _; exact ⟨0, (isFreeMotion_checkpoint3_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂
      (by omega) (by omega)).2⟩
  · intro _; exact ⟨0, (isFreeMotion_checkpoint4_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂
      hl₂d (by omega)).2⟩

/-- **Theorem 2** (`archiv-OM-27_11_20.tex`, §4.2, lines 176–179): when `l₂ ≤ d`, `l₂ ≤ n - 2 * d`,
and `l₁ + l₂ > n - 2 * d`, every acceptable state either enters free motion or reaches the
`(l₁ + l₂ + 2 * d)`-cycle of speed `n / (l₁ + l₂ + 2 * d)`, and both regimes occur. -/
theorem theorem2 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₂d : l₂ ≤ d) (hl₂_le : l₂ ≤ n - 2 * d)
    (hgt : n - 2 * d < l₁ + l₂) :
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
  have hT_eq : l₂ + d + (l₁ + d) = l₁ + l₂ + 2 * d := by omega
  have hm1_eq : n - l₁ - d + (l₁ + d) = n := by omega
  have hm2_eq : l₂ + d + (n - l₂ - d) = n := by omega
  have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨by omega, hgt⟩⟩)
  have hc21 := c2_to_c1_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨by omega, hgt⟩⟩)
  have hcyc := two_cycle_data hc12 hc21 hT_eq hm1_eq hm2_eq
  have hc3_free := isFreeMotion_checkpoint3_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂
    (by omega) (by omega)
  have hc4_free := isFreeMotion_checkpoint4_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂
    hl₂d (by omega)
  refine ⟨?_, ⟨checkpoint3 n d l₁, hc3_free.1, by rw [entersFreeMotion_def]; exact ⟨0, hc3_free.2⟩⟩,
    ⟨checkpoint1 n d l₁, isAcceptable_checkpoint1 hd0 hd (by omega) hl₁ hl₂,
      speed_of_reach_cycle (by omega) ⟨0, rfl⟩ hcyc.1.1 hcyc.1.2.1 hcyc.1.2.2⟩⟩
  intro s hs
  rcases classify_by_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ hs with
    hfree | hcol | ⟨c, hchk, _, _, ⟨t₀, ht₀⟩, _, _, _⟩
  · exact Or.inl hfree
  · exact absurd hcol (not_entersCollapse_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inr hl₂d) s)
  · rcases (isCheckpoint_iff n d l₁ l₂ c).mp hchk with rfl | rfl | rfl | rfl
    · exact Or.inr (speed_of_reach_cycle (by omega) ⟨t₀, ht₀⟩ hcyc.1.1 hcyc.1.2.1 hcyc.1.2.2)
    · exact Or.inr (speed_of_reach_cycle (by omega) ⟨t₀, ht₀⟩ hcyc.2.1 hcyc.2.2.1 hcyc.2.2.2)
    · exact Or.inl (by rw [entersFreeMotion_def]; exact ⟨t₀, ht₀ ▸ hc3_free.2⟩)
    · exact Or.inl (by rw [entersFreeMotion_def]; exact ⟨t₀, ht₀ ▸ hc4_free.2⟩)

/-- **Theorem 3** (`archiv-OM-27_11_20.tex`, §4.3, lines 215–217): when `l₂ ≤ d`,
`l₁ ≤ n - 2 * d`, and `l₂ > n - 2 * d`, every acceptable state enters free motion. -/
theorem theorem3 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₂d : l₂ ≤ d) (hl₁_le : l₁ ≤ n - 2 * d)
    (hl₂_gt : n - 2 * d < l₂) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1 := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hc4_free := (isFreeMotion_checkpoint4_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂
    hl₂d (by omega)).2
  have hc3_free := (isFreeMotion_checkpoint3_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂
    (by omega) (by omega)).2
  have hc24 := c2_to_c4_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂_gt hl₂d (by omega)
  have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨hl₁_le, by omega⟩⟩)
  refine self_org_of_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inr hl₂d) ?_ ?_ ?_ ?_
  · intro _
    exact ⟨(l₂ + d) + (n - d),
      by rw [add_comm, iterate_add_apply, hc12.1, hc24.1]; exact hc4_free⟩
  · intro _; exact ⟨n - d, by rw [hc24.1]; exact hc4_free⟩
  · intro _; exact ⟨0, hc3_free⟩
  · intro _; exact ⟨0, hc4_free⟩

/-- **Theorem 4** (`archiv-OM-27_11_20.tex`, §4.4, lines 266–269): when `l₂ ≤ d` and
`l₁ > n - 2 * d`, every acceptable state enters free motion. -/
theorem theorem4 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₂d : l₂ ≤ d) (hl₁_gt : n - 2 * d < l₁) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1 := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hc3_free := (isFreeMotion_checkpoint3_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂
    (by omega) (by omega)).2
  have hc4_free := (isFreeMotion_checkpoint4_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂
    hl₂d (by omega)).2
  have hc13 := c1_to_c3 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁_gt (by omega) (by omega)
  have hc24 := c2_to_c4_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega) hl₂d (by omega)
  refine self_org_of_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inr hl₂d) ?_ ?_ ?_ ?_
  · intro _; exact ⟨n - d, by rw [hc13.1]; exact hc3_free⟩
  · intro _; exact ⟨n - d, by rw [hc24.1]; exact hc4_free⟩
  · intro _; exact ⟨0, hc3_free⟩
  · intro _; exact ⟨0, hc4_free⟩

/-- **Theorem 5** (`archiv-OM-27_11_20.tex`, §4.5, lines 315–317, repaired with
`l₁ + l₂ ≤ n - 2 * d`): when `l₁ ≤ d < l₂`, `l₁ + l₂ ≤ 2 * d`, and `l₁ + l₂ ≤ n - 2 * d`,
every acceptable state enters free motion. -/
theorem theorem5 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂d : d < l₂)
    (h2d : l₁ + l₂ ≤ 2 * d) (hle : l₁ + l₂ ≤ n - 2 * d) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1 := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hl₂_lt : l₂ < 2 * d := by omega
  refine self_org_of_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inl hl₁d) ?_ ?_ ?_ ?_
  · intro _; exact ⟨0, (isFreeMotion_checkpoint1_of_le_sub hd0 hd hl₁0 hl₂0 hle).2⟩
  · intro _; exact ⟨0, (free_c2_of_le_sub hd0 hd hl₁0 hl₂0 hle).2⟩
  · intro _; exact ⟨0, (isFreeMotion_checkpoint3_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d h2d).2⟩
  · intro _; exact ⟨0, c4_free_of_lt_2d hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂d hl₂_lt h2d⟩

/-- Sharp sufficient condition for Theorem 5: when `l₁ ≤ d < l₂`, `l₁ + l₂ ≤ 2 * d`, and
`l₁ + l₂ ≤ n - 2 * d ∨ n - 2 * d < l₂`, every acceptable state enters free motion with
`v₁ = v₂ = 1`. -/
theorem theorem5_sharp {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂d : d < l₂)
    (h2d : l₁ + l₂ ≤ 2 * d) (hsharp : l₁ + l₂ ≤ n - 2 * d ∨ n - 2 * d < l₂) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1 := by
  rcases hsharp with hle | hl₂_gt
  · exact theorem5 hd0 hd hl₁0 hl₁₂ hl₂ hl₁d hl₂d h2d hle
  · have hl₁ : l₁ < n := by omega
    have hl₂0 : 0 < l₂ := by omega
    have hl₂_lt : l₂ < 2 * d := by omega
    have hc3_free := (isFreeMotion_checkpoint3_of_add_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d h2d).2
    have hc4_free := c4_free_of_lt_2d hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂d hl₂_lt h2d
    have hc24 := c2_to_c4 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₂_gt hl₁d (by omega)
    refine self_org_of_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inl hl₁d) ?_ ?_ ?_ ?_
    · intro _
      rcases le_or_gt l₁ (n - 2 * d) with hl₁_le | hl₁_gt
      · rcases le_or_gt (l₂ + d) n with hl₂_le | hl₂_n
        · have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
            (Or.inl ⟨hl₂_le, Or.inl ⟨hl₁_le, by omega⟩⟩)
          exact ⟨(l₂ + d) + (n - d),
            by rw [add_comm, iterate_add_apply, hc12.1, hc24.1]; exact hc4_free⟩
        · have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
            (Or.inr ⟨hl₂_n, hl₁_le⟩)
          exact ⟨(l₂ + d) + (n - d),
            by rw [add_comm, iterate_add_apply, hc12.1, hc24.1]; exact hc4_free⟩
      · have hc13 := c1_to_c3 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁_gt hl₁d (by omega)
        exact ⟨n - d, by rw [hc13.1]; exact hc3_free⟩
    · intro _; exact ⟨n - d, by rw [hc24.1]; exact hc4_free⟩
    · intro _; exact ⟨0, hc3_free⟩
    · intro _; exact ⟨0, hc4_free⟩

/-- Sharp characterization of self-organization in Theorem 5: under `l₁ ≤ d < l₂` and
`l₁ + l₂ ≤ 2 * d`, every acceptable state enters free motion if and only if
`l₁ + l₂ ≤ n - 2 * d ∨ n - 2 * d < l₂`. -/
theorem theorem5_sharp_iff {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n)
    (hl₁0 : 0 < l₁) (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂d : d < l₂)
    (h2d : l₁ + l₂ ≤ 2 * d) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s → EntersFreeMotion n d l₁ l₂ s) ↔
      l₁ + l₂ ≤ n - 2 * d ∨ n - 2 * d < l₂ := by
  constructor
  · intro hfree_all
    by_contra hnot
    rw [not_or, not_le, not_lt] at hnot
    rcases hnot with ⟨hgt, hl₂_le⟩
    have hl₁ : l₁ < n := by omega
    have hl₂0 : 0 < l₂ := by omega
    have hacc1 := isAcceptable_checkpoint1 hd0 hd (by omega) hl₁ hl₂
    have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
      (Or.inl ⟨by omega, Or.inl ⟨by omega, hgt⟩⟩)
    have hc21 := c2_to_c1_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
      (Or.inl ⟨by omega, Or.inl ⟨hl₂_le, hgt⟩⟩)
    have hT_eq : l₂ + d + (l₁ + d) = l₁ + l₂ + 2 * d := by omega
    have hm1_eq : n - l₁ - d + (l₁ + d) = n := by omega
    have hm2_eq : l₂ + d + (n - l₂ - d) = n := by omega
    have hcyc := two_cycle_data hc12 hc21 hT_eq hm1_eq hm2_eq
    have havg_cyc :=
      (speed_of_reach_cycle (by omega) ⟨0, rfl⟩ hcyc.1.1 hcyc.1.2.1 hcyc.1.2.2).1
    have havg_one := (avgSpeed_eq_one_of_entersFreeMotion (hfree_all _ hacc1)).1
    have hq : (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) = 1 := havg_cyc.symm.trans havg_one
    have hT_ne : ((l₁ + l₂ + 2 * d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnat : n = l₁ + l₂ + 2 * d := by
      exact_mod_cast (div_eq_one_iff_eq hT_ne).mp hq
    omega
  · intro hsharp s hs
    exact (theorem5_sharp hd0 hd hl₁0 hl₁₂ hl₂ hl₁d hl₂d h2d hsharp s hs).1

/-- **Theorem 6** (`archiv-OM-27_11_20.tex`, §4.6, lines 364–369, repaired): when
`l₁ ≤ d < l₂ < 2 * d`, `2 * d < l₁ + l₂`, and `l₁ + l₂ ≤ n - 2 * d`, every acceptable state
either enters free motion or reaches the `(n - 2 * d + l₁ + l₂)`-cycle with speed
`n / (n - 2 * d + l₁ + l₂)`, and both outcomes occur. -/
theorem theorem6 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂_gt : d < l₂)
    (hl₂_lt : l₂ < 2 * d) (h2d : 2 * d < l₁ + l₂) (hle : l₁ + l₂ ≤ n - 2 * d) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∨
        (avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (n - 2 * d + l₁ + l₂ : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (n - 2 * d + l₁ + l₂ : ℕ))) ∧
      (∃ s₁ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₁ ∧ EntersFreeMotion n d l₁ l₂ s₁) ∧
      (∃ s₂ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₂ ∧
        avgSpeed1 n d l₁ l₂ s₂ = (n : ℚ) / (n - 2 * d + l₁ + l₂ : ℕ) ∧
        avgSpeed2 n d l₁ l₂ s₂ = (n : ℚ) / (n - 2 * d + l₁ + l₂ : ℕ)) := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hT_eq : l₂ - d + (n - d + l₁) = n - 2 * d + l₁ + l₂ := by omega
  have hm1_eq : d - l₁ + (n - d + l₁) = n := by omega
  have hm2_eq : l₂ - d + (n + d - l₂) = n := by omega
  have hc1_free := isFreeMotion_checkpoint1_of_le_sub hd0 hd hl₁0 hl₂0 hle
  have hc2_free := free_c2_of_le_sub hd0 hd hl₁0 hl₂0 hle
  have hc34 := c3_to_c4 hd0 hd hl₁0 hl₁ hl₂ hl₁d h2d
  have hc43 := c4_to_c3 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂_gt hl₂_lt h2d (by omega)
  have hcyc := two_cycle_data hc34 hc43 hT_eq hm1_eq hm2_eq
  refine ⟨?_, ⟨checkpoint1 n d l₁, hc1_free.1, by rw [entersFreeMotion_def]; exact ⟨0, hc1_free.2⟩⟩,
    ⟨checkpoint3 n d l₁, isAcceptable_checkpoint3 hd0 hd (Or.inl hl₁d) hl₁ hl₂,
      speed_of_reach_cycle (by omega) ⟨0, rfl⟩ hcyc.1.1 hcyc.1.2.1 hcyc.1.2.2⟩⟩
  intro s hs
  rcases classify_by_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ hs with
    hfree | hcol | ⟨c, hchk, _, _, ⟨t₀, ht₀⟩, _, _, _⟩
  · exact Or.inl hfree
  · exact absurd hcol (not_entersCollapse_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inl hl₁d) s)
  · rcases (isCheckpoint_iff n d l₁ l₂ c).mp hchk with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [entersFreeMotion_def]; exact ⟨t₀, ht₀ ▸ hc1_free.2⟩)
    · exact Or.inl (by rw [entersFreeMotion_def]; exact ⟨t₀, ht₀ ▸ hc2_free.2⟩)
    · exact Or.inr (speed_of_reach_cycle (by omega) ⟨t₀, ht₀⟩ hcyc.1.1 hcyc.1.2.1 hcyc.1.2.2)
    · exact Or.inr (speed_of_reach_cycle (by omega) ⟨t₀, ht₀⟩ hcyc.2.1 hcyc.2.2.1 hcyc.2.2.2)

/-- **Theorem 7** (`archiv-OM-27_11_20.tex`, §4.7, lines 422–424, repaired with
`l₁ + l₂ ≤ n - 2 * d`): when `l₁ ≤ d`, `l₂ ≥ 2 * d`, and `l₁ + l₂ ≤ n - 2 * d`, every
acceptable state enters free motion. -/
theorem theorem7 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂_ge : 2 * d ≤ l₂)
    (hle : l₁ + l₂ ≤ n - 2 * d) :
    ∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      EntersFreeMotion n d l₁ l₂ s ∧ avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1 := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hc1_free := (isFreeMotion_checkpoint1_of_le_sub hd0 hd hl₁0 hl₂0 hle).2
  have hc2_free := (free_c2_of_le_sub hd0 hd hl₁0 hl₂0 hle).2
  have hc34 := c3_to_c4 hd0 hd hl₁0 hl₁ hl₂ hl₁d (by omega)
  have hc42 := c4_to_c2 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂_ge (by omega)
  refine self_org_of_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inl hl₁d) ?_ ?_ ?_ ?_
  · intro _; exact ⟨0, hc1_free⟩
  · intro _; exact ⟨0, hc2_free⟩
  · intro _; exact ⟨(l₂ - d) + (n + d),
      by rw [add_comm, iterate_add_apply, hc34.1, hc42.1]; exact hc2_free⟩
  · intro _; exact ⟨n + d, by rw [hc42.1]; exact hc2_free⟩

/-- **Theorem 8** (`archiv-OM-27_11_20.tex`, §4.8, lines 476–482, repaired with
`2 * d < l₁ + l₂`): when `l₁ ≤ d < l₂ < 2 * d`, `l₂ ≤ n - 2 * d`, `l₁ + l₂ > n - 2 * d`, and
`l₁ + l₂ > 2 * d`, every acceptable state reaches either the `(l₁ + l₂ + 2 * d)`-cycle with speed
`n / (l₁ + l₂ + 2 * d)` or the `(l₁ + l₂ + n - 2 * d)`-cycle with speed
`n / (l₁ + l₂ + n - 2 * d)`, and both limit cycles occur. -/
theorem theorem8 {n d l₁ l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ < n) (hl₁d : l₁ ≤ d) (hl₂_gt : d < l₂)
    (hl₂_lt : l₂ < 2 * d) (hl₂_le : l₂ ≤ n - 2 * d) (hsub : n - 2 * d < l₁ + l₂)
    (h2d : 2 * d < l₁ + l₂) :
    (∀ s : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s →
      (avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ)) ∨
        (avgSpeed1 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ) ∧
          avgSpeed2 n d l₁ l₂ s = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ))) ∧
      (∃ s₁ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₁ ∧
        avgSpeed1 n d l₁ l₂ s₁ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ) ∧
        avgSpeed2 n d l₁ l₂ s₁ = (n : ℚ) / (l₁ + l₂ + 2 * d : ℕ)) ∧
      (∃ s₂ : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ s₂ ∧
        avgSpeed1 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ) ∧
        avgSpeed2 n d l₁ l₂ s₂ = (n : ℚ) / (l₁ + l₂ + n - 2 * d : ℕ)) := by
  have hl₁ : l₁ < n := by omega
  have hl₂0 : 0 < l₂ := by omega
  have hl₁_le : l₁ ≤ n - 2 * d := by omega
  have hT1 : l₂ + d + (l₁ + d) = l₁ + l₂ + 2 * d := by omega
  have hT1_pos : 0 < l₁ + l₂ + 2 * d := by omega
  have hm1_1 : n - l₁ - d + (l₁ + d) = n := by omega
  have hm2_1 : l₂ + d + (n - l₂ - d) = n := by omega
  have hT2 : l₂ - d + (n - d + l₁) = l₁ + l₂ + n - 2 * d := by omega
  have hT2_pos : 0 < l₁ + l₂ + n - 2 * d := by omega
  have hm1_2 : d - l₁ + (n - d + l₁) = n := by omega
  have hm2_2 : l₂ - d + (n + d - l₂) = n := by omega
  have hacc1 := isAcceptable_checkpoint1 hd0 hd (show l₁ + d ≤ n by omega) hl₁ hl₂
  have hacc3 := isAcceptable_checkpoint3 hd0 hd (Or.inl hl₁d) hl₁ hl₂
  have hc12 := c1_to_c2_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨hl₁_le, hsub⟩⟩)
  have hc21 := c2_to_c1_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (by omega)
    (Or.inl ⟨by omega, Or.inl ⟨hl₂_le, hsub⟩⟩)
  have hcyc1 := two_cycle_data hc12 hc21 hT1 hm1_1 hm2_1
  have hc34 := c3_to_c4 hd0 hd hl₁0 hl₁ hl₂ hl₁d h2d
  have hc43 := c4_to_c3 hd0 hd hl₁0 hl₁ hl₂0 hl₂ hl₁d hl₂_gt hl₂_lt h2d (by omega)
  have hcyc2 := two_cycle_data hc34 hc43 hT2 hm1_2 hm2_2
  refine ⟨?_, ⟨checkpoint1 n d l₁, hacc1,
      speed_of_reach_cycle hT1_pos ⟨0, rfl⟩ hcyc1.1.1 hcyc1.1.2.1 hcyc1.1.2.2⟩,
    ⟨checkpoint3 n d l₁, hacc3,
      speed_of_reach_cycle hT2_pos ⟨0, rfl⟩ hcyc2.1.1 hcyc2.1.2.1 hcyc2.1.2.2⟩⟩
  intro s hs
  rcases classify_by_checkpoints hd0 hd hl₁0 hl₁ hl₂0 hl₂ hs with
    hfree | hcol | ⟨c, hchk, _, _, ⟨t₀, ht₀⟩, _, _, _⟩
  · exact absurd hfree (not_entersFreeMotion_of_gt hd0 hd hl₁0 hl₁ hl₂0 hl₂ hsub h2d s)
  · exact absurd hcol (not_entersCollapse_of_le hd0 hd hl₁0 hl₁ hl₂0 hl₂ (Or.inl hl₁d) s)
  · rcases (isCheckpoint_iff n d l₁ l₂ c).mp hchk with rfl | rfl | rfl | rfl
    · exact Or.inl (speed_of_reach_cycle hT1_pos ⟨t₀, ht₀⟩ hcyc1.1.1 hcyc1.1.2.1 hcyc1.1.2.2)
    · exact Or.inl (speed_of_reach_cycle hT1_pos ⟨t₀, ht₀⟩ hcyc1.2.1 hcyc1.2.2.1 hcyc1.2.2.2)
    · exact Or.inr (speed_of_reach_cycle hT2_pos ⟨t₀, ht₀⟩ hcyc2.1.1 hcyc2.1.2.1 hcyc2.1.2.2)
    · exact Or.inr (speed_of_reach_cycle hT2_pos ⟨t₀, ht₀⟩ hcyc2.2.1 hcyc2.2.2.1 hcyc2.2.2.2)

end Theorems1To8

end Papers.arxiv_2104_09464
