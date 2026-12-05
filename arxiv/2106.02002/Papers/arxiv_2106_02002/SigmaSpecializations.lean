module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "Factorials and powers, a
   minimality result", arXiv:2106.02002, https://arxiv.org/abs/2106.02002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02002.GammaRoot
public import Papers.arxiv_2106_02002.RobbinsFunctions
public import Papers.arxiv_2106_02002.SelfRootDifferences
public import Papers.arxiv_2106_02002.SigmaSequence

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2106_02002.AsymptoticCoefficients

/-!
# Specializations of the $\sigma$-Sequence to $n \sqrt[n]{n}$ and $e \sqrt[n]{n!}$

This module specializes the general $\sigma$-sequence theory from `SigmaSequence` to the two
concrete sequences $T_n = n \sqrt[n]{n}$ (`selfRootSeq`) and $T_n = e \sqrt[n]{n!}$
(`scaledFactorialRoot`), under standard Lean axioms.

For both sequences we verify the standing step hypotheses `(s.1)` and `(s.2)`, compute explicit
initial plateaus of $\sigma_n$, prove that the segment $\sigma_{n - m}, \dots, \sigma_n$
($m = \sigma_n$, $n \ge 3$) takes at most two values (in fact one or two), establish
unboundedness and divergence of $\sigma_n$, and prove exponential lower bounds on the jump-index
sequence $n_i = \mathrm{sigmaLastIndex}\; T\; i$.

## Main declarations

* `Papers.arxiv_2106_02002.selfRootSeq`:
  the discrete sequence $T_n = n \cdot n^{1 / n}$, with `selfRootSeq_def`, `selfRootSeq_one`,
  `selfRootSeq_step_bounds`, and `selfRootSeq_step_lt_one_add_inv`.
* `Papers.arxiv_2106_02002.sigmaSeq_selfRootSeq_one`,
  `Papers.arxiv_2106_02002.sigmaSeq_selfRootSeq_two`,
  `Papers.arxiv_2106_02002.sigmaSeq_selfRootSeq_of_three_le_le_five`,
  `Papers.arxiv_2106_02002.sigmaSeq_selfRootSeq_of_six_le_le_fifteen`,
  `Papers.arxiv_2106_02002.sigmaSeq_selfRootSeq_sixteen`,
  `Papers.arxiv_2106_02002.sigmaSeq_selfRootSeq_bounds_of_three_le`:
  initial plateaus and global range $2 \le \sigma_n < n$ ($n \ge 3$) for $n \sqrt[n]{n}$.
* `Papers.arxiv_2106_02002.card_image_sigmaSeq_selfRootSeq_le_two`,
  `Papers.arxiv_2106_02002.card_image_sigmaSeq_selfRootSeq_eq_one_or_two`,
  `Papers.arxiv_2106_02002.not_bddAbove_range_sigmaSeq_selfRootSeq`,
  `Papers.arxiv_2106_02002.tendsto_sigmaSeq_selfRootSeq_atTop`,
  `Papers.arxiv_2106_02002.sigmaLastIndex_selfRootSeq_one_two_three`,
  `Papers.arxiv_2106_02002.two_mul_le_sigmaLastIndex_selfRootSeq_succ`,
  `Papers.arxiv_2106_02002.two_pow_le_sigmaLastIndex_selfRootSeq`:
  one-or-two-values segment theorem, divergence, and jump-index growth for $n \sqrt[n]{n}$.
* `Papers.arxiv_2106_02002.one_le_scaledFactorialRoot_one`,
  `Papers.arxiv_2106_02002.scaledFactorialRoot_step_bounds`,
  `Papers.arxiv_2106_02002.scaledFactorialRoot_step_lt_one_add_three_halves`,
  `Papers.arxiv_2106_02002.robbinsUpperFactor_lt_one_add_inv`:
  standing hypotheses for $e \sqrt[n]{n!}$ and $R(n) < 1 + 1 / n$.
* `Papers.arxiv_2106_02002.sigmaSeq_scaledFactorialRoot_of_one_le_le_three`,
  `Papers.arxiv_2106_02002.sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour`,
  `Papers.arxiv_2106_02002.sigmaSeq_scaledFactorialRoot_fiftyfive`,
  `Papers.arxiv_2106_02002.sigmaSeq_scaledFactorialRoot_bounds_of_three_le`:
  initial plateaus and global range $2 \le \sigma_n < n$ ($n \ge 3$) for $e \sqrt[n]{n!}$.
* `Papers.arxiv_2106_02002.card_image_sigmaSeq_scaledFactorialRoot_le_two`,
  `Papers.arxiv_2106_02002.card_image_sigmaSeq_scaledFactorialRoot_eq_one_or_two`,
  `Papers.arxiv_2106_02002.not_bddAbove_range_sigmaSeq_scaledFactorialRoot`,
  `Papers.arxiv_2106_02002.tendsto_sigmaSeq_scaledFactorialRoot_atTop`,
  `Papers.arxiv_2106_02002.sigmaLastIndex_scaledFactorialRoot_one_two`,
  `Papers.arxiv_2106_02002.sigmaLastIndex_scaledFactorialRoot_step`,
  `Papers.arxiv_2106_02002.sigmaLastIndex_scaledFactorialRoot_ge`:
  one-or-two-values segment theorem, divergence, and jump-index growth for $e \sqrt[n]{n!}$.

## Source correspondence

* `main.tex` (`arXiv:2106.02002`), Section 5
  (``, lines 400, 492–500, 518–530):
  - Line 400 (hypothesis verification): `selfRootSeq`, `selfRootSeq_one`,
    `selfRootSeq_step_bounds`, `one_le_scaledFactorialRoot_one`,
    `scaledFactorialRoot_step_bounds`.
  - Line 492 & `` (lines 493–495): `selfRootSeq_step_lt_one_add_inv`,
    `sigmaSeq_selfRootSeq_one`, `sigmaSeq_selfRootSeq_two`,
    `sigmaSeq_selfRootSeq_of_three_le_le_five`, `sigmaSeq_selfRootSeq_of_six_le_le_fifteen`,
    `sigmaSeq_selfRootSeq_sixteen`, `sigmaSeq_selfRootSeq_bounds_of_three_le`,
    `card_image_sigmaSeq_selfRootSeq_le_two`, `card_image_sigmaSeq_selfRootSeq_eq_one_or_two`.
  - Lines 498–500 (unboundedness and jump growth for $n \sqrt[n]{n}$):
    `exists_lt_sigmaSeq_selfRootSeq`, `not_bddAbove_range_sigmaSeq_selfRootSeq`,
    `tendsto_sigmaSeq_selfRootSeq_atTop`, `sigmaLastIndex_selfRootSeq_one_two_three`,
    `two_mul_le_sigmaLastIndex_selfRootSeq_succ`, `two_pow_le_sigmaLastIndex_selfRootSeq`.
  - Lines 518–524 & ``: `robbinsUpperFactor_lt_one_add_inv`,
    `scaledFactorialRoot_step_lt_one_add_three_halves`,
    `sigmaSeq_scaledFactorialRoot_of_one_le_le_three`,
    `sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour`,
    `sigmaSeq_scaledFactorialRoot_fiftyfive`, `sigmaSeq_scaledFactorialRoot_bounds_of_three_le`,
    `card_image_sigmaSeq_scaledFactorialRoot_le_two`,
    `card_image_sigmaSeq_scaledFactorialRoot_eq_one_or_two`.
  - Lines 527–529 (unboundedness and jump growth for $e \sqrt[n]{n!}$):
    `exists_lt_sigmaSeq_scaledFactorialRoot`, `not_bddAbove_range_sigmaSeq_scaledFactorialRoot`,
    `tendsto_sigmaSeq_scaledFactorialRoot_atTop`, `sigmaLastIndex_scaledFactorialRoot_one_two`,
    `sigmaLastIndex_scaledFactorialRoot_step`, `sigmaLastIndex_scaledFactorialRoot_ge`.

## Formalization Notes

None in the statements of Section 5 lines 400, 492–500, and 518–530 (the specialization to
$T_n = n \sqrt[n]{n}$ uses the unconditional discrete bound $s_n < 1 + 1 / n$ from
`selfRootDiff_lt_one_add_inv` rather than the erroneous ``).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2106_02002

/-! ### Private shared helpers -/

private theorem sigmaSeq_mono_of_step {T : ℕ → ℝ} (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : sigmaSeq T a ≤ sigmaSeq T b :=
  monotoneOn_sigmaSeq hT1 hs1 (mem_Ici.mpr ha) (mem_Ici.mpr (ha.trans hab)) hab

private theorem rpow_one_div_pow_nat {x : ℝ} {k : ℕ} (hx : 0 ≤ x) (hk : k ≠ 0) :
    (x ^ (1 / (k : ℝ))) ^ k = x := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hkR, Real.rpow_one]

private theorem sigmaLastIndex_eq_of_jump {T : ℕ → ℝ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k)
    (hseq : sigmaSeq T k = sigmaSeq T 1 + (i - 1))
    (hjump : sigmaSeq T (k + 1) = sigmaSeq T k + 1) :
    sigmaLastIndex T i = k := by
  let S : Set ℕ := {u : ℕ | 1 ≤ u ∧ sigmaSeq T u = sigmaSeq T 1 + (i - 1)}
  have hmem : k ∈ S := ⟨hk, hseq⟩
  have hle_all : ∀ u ∈ S, u ≤ k := by
    rintro u ⟨hu1, hu2⟩
    by_contra hgt
    have hmono := sigmaSeq_mono_of_step hT1 hs1 (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ u)
    omega
  rw [sigmaLastIndex_of_pos T hi]
  exact le_antisymm (csSup_le ⟨k, hmem⟩ hle_all) (le_csSup ⟨k, hle_all⟩ hmem)

private theorem card_image_sigmaSeq_eq_one_or_two_of_le (T : ℕ → ℝ) (n m : ℕ)
    (hle : ((Finset.Icc (n - m) n).image (sigmaSeq T)).card ≤ 2) :
    ((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 1 ∨
      ((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 2 := by
  have hne : ((Finset.Icc (n - m) n).image (sigmaSeq T)).Nonempty :=
    ⟨sigmaSeq T n, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨Nat.sub_le n m, le_rfl⟩)⟩
  have hpos : 0 < ((Finset.Icc (n - m) n).image (sigmaSeq T)).card := Finset.card_pos.mpr hne
  omega

private theorem tendsto_atTop_of_monotoneOn_Ici_of_exists_lt {f : ℕ → ℕ}
    (hmono : MonotoneOn f (Ici 1)) (hub : ∀ M : ℕ, ∃ n ≥ 1, M < f n) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN1, hNb⟩ := hub b
  exact ⟨N, fun n hn ↦ hNb.le.trans (hmono (mem_Ici.mpr hN1) (mem_Ici.mpr (hN1.trans hn)) hn)⟩

/-! ### Specialization to $T_n = n \sqrt[n]{n}$ -/

/-- The discrete self-root sequence $T_n = n \cdot n^{1 / n}$. -/
noncomputable def selfRootSeq (n : ℕ) : ℝ :=
  scaledSelfRoot (n : ℝ)

/-- Definitional unfolding of `selfRootSeq`. -/
theorem selfRootSeq_def (n : ℕ) : selfRootSeq n = scaledSelfRoot (n : ℝ) := by
  rfl

/-- Base value $T_1 = 1$. -/
@[simp, grind =]
theorem selfRootSeq_one : selfRootSeq 1 = 1 := by
  simp [selfRootSeq_def]

private theorem selfRootSeq_succ_sub (n : ℕ) :
    selfRootSeq (n + 1) - selfRootSeq n = selfRootDiff n := by
  rw [selfRootSeq_def, selfRootSeq_def, selfRootDiff_def]
  push_cast
  rfl

/-- Standing step bounds $1 \le T_{n + 1} - T_n < 2$ for $T_n = n \sqrt[n]{n}$ and $n \ge 1$. -/
theorem selfRootSeq_step_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ selfRootSeq (n + 1) - selfRootSeq n ∧ selfRootSeq (n + 1) - selfRootSeq n < 2 := by
  rw [selfRootSeq_succ_sub]
  refine ⟨(one_lt_selfRootDiff hn).le, ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact selfRootDiff_one_lt_two
  · exact (strictAntiOn_selfRootDiff (mem_Ici.mpr le_rfl) (mem_Ici.mpr hn) hgt).trans
      selfRootDiff_one_lt_two

/-- Decaying-excess bound $T_{n + 1} - T_n < 1 + 1 / n$ for $T_n = n \sqrt[n]{n}$ and
$n \ge 1$. -/
theorem selfRootSeq_step_lt_one_add_inv {n : ℕ} (hn : 1 ≤ n) :
    selfRootSeq (n + 1) - selfRootSeq n < 1 + 1 / (n : ℝ) := by
  rw [selfRootSeq_succ_sub]
  exact selfRootDiff_lt_one_add_inv hn

private theorem sigmaSeq_selfRootSeq_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    sigmaSeq selfRootSeq a ≤ sigmaSeq selfRootSeq b :=
  sigmaSeq_mono_of_step (by simp) (fun _ hk ↦ selfRootSeq_step_bounds hk) ha hab

private theorem selfRootSeq_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    selfRootSeq n ^ n = (n : ℝ) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [selfRootSeq_def, scaledSelfRoot_def, selfRoot_def, mul_pow,
    rpow_one_div_pow_nat hn_pos.le (by omega), pow_succ]

private theorem le_selfRootSeq_of_pow_le {n : ℕ} {b : ℝ} (hn : 1 ≤ n)
    (h : b ^ n ≤ (n : ℝ) ^ (n + 1)) : b ≤ selfRootSeq n := by
  have hpos : 0 < selfRootSeq n := by
    rw [selfRootSeq_def]
    exact scaledSelfRoot_pos (by exact_mod_cast hn)
  rw [← selfRootSeq_pow_eq hn] at h
  exact le_of_pow_le_pow_left₀ (by omega : n ≠ 0) hpos.le h

private theorem selfRootSeq_lt_of_pow_lt {n : ℕ} {b : ℝ} (hn : 1 ≤ n) (hb : 0 ≤ b)
    (h : (n : ℝ) ^ (n + 1) < b ^ n) : selfRootSeq n < b := by
  rw [← selfRootSeq_pow_eq hn] at h
  exact lt_of_pow_lt_pow_left₀ n hb h

private theorem sigmaSeq_selfRootSeq_eq_of_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hlo : ((n + m - 1 : ℕ) : ℝ) ^ n ≤ (n : ℝ) ^ (n + 1))
    (hhi : (n : ℝ) ^ (n + 1) < ((n + m : ℕ) : ℝ) ^ n) :
    sigmaSeq selfRootSeq n = m := by
  have hTn : (n : ℝ) ≤ selfRootSeq n :=
    natCast_le_of_step_bounds (by simp) (fun _ hk ↦ selfRootSeq_step_bounds hk) hn
  rw [sigmaSeq_eq_iff hTn]
  have h1 : ((n + m - 1 : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n + m), Nat.cast_add, Nat.cast_one]
  have h2 : ((n + m : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) := by push_cast; rfl
  exact ⟨hm, h1 ▸ le_selfRootSeq_of_pow_le hn hlo,
    h2 ▸ selfRootSeq_lt_of_pow_lt hn (by positivity) hhi⟩

/-- Initial value $\sigma_1 = 1$ for $T_n = n \sqrt[n]{n}$. -/
theorem sigmaSeq_selfRootSeq_one : sigmaSeq selfRootSeq 1 = 1 :=
  (sigmaSeq_one_eq_one_and_lt_self selfRootSeq_one (fun _ hk ↦ selfRootSeq_step_bounds hk)).1

/-- Initial value $\sigma_2 = 1$ for $T_n = n \sqrt[n]{n}$. -/
theorem sigmaSeq_selfRootSeq_two : sigmaSeq selfRootSeq 2 = 1 :=
  (sigmaSeq_one_eq_one_and_lt_self selfRootSeq_one (fun _ hk ↦ selfRootSeq_step_bounds hk)).2.1

/-- Second plateau: $\sigma_n = 2$ for $3 \le n \le 5$ when $T_n = n \sqrt[n]{n}$. -/
theorem sigmaSeq_selfRootSeq_of_three_le_le_five {n : ℕ} (h3 : 3 ≤ n) (h5 : n ≤ 5) :
    sigmaSeq selfRootSeq n = 2 := by
  have hs3 : sigmaSeq selfRootSeq 3 = 2 :=
    sigmaSeq_selfRootSeq_eq_of_pow (by decide) (by decide) (by norm_num) (by norm_num)
  have hs5 : sigmaSeq selfRootSeq 5 = 2 :=
    sigmaSeq_selfRootSeq_eq_of_pow (by decide) (by decide) (by norm_num) (by norm_num)
  have hle1 : 2 ≤ sigmaSeq selfRootSeq n := hs3 ▸ sigmaSeq_selfRootSeq_mono (by decide) h3
  have hle2 : sigmaSeq selfRootSeq n ≤ 2 := hs5 ▸ sigmaSeq_selfRootSeq_mono (by omega) h5
  omega

/-- Third plateau: $\sigma_n = 3$ for $6 \le n \le 15$ when $T_n = n \sqrt[n]{n}$. -/
theorem sigmaSeq_selfRootSeq_of_six_le_le_fifteen {n : ℕ} (h6 : 6 ≤ n) (h15 : n ≤ 15) :
    sigmaSeq selfRootSeq n = 3 := by
  have hs6 : sigmaSeq selfRootSeq 6 = 3 :=
    sigmaSeq_selfRootSeq_eq_of_pow (by decide) (by decide) (by norm_num) (by norm_num)
  have hs15 : sigmaSeq selfRootSeq 15 = 3 :=
    sigmaSeq_selfRootSeq_eq_of_pow (by decide) (by decide) (by norm_num) (by norm_num)
  have hle1 : 3 ≤ sigmaSeq selfRootSeq n := hs6 ▸ sigmaSeq_selfRootSeq_mono (by decide) h6
  have hle2 : sigmaSeq selfRootSeq n ≤ 3 := hs15 ▸ sigmaSeq_selfRootSeq_mono (by omega) h15
  omega

/-- First index with value $4$: $\sigma_{16} = 4$ for $T_n = n \sqrt[n]{n}$. -/
theorem sigmaSeq_selfRootSeq_sixteen : sigmaSeq selfRootSeq 16 = 4 :=
  sigmaSeq_selfRootSeq_eq_of_pow (by decide) (by decide) (by norm_num) (by norm_num)

/-- Global range $2 \le \sigma_n < n$ for all $n \ge 3$ when $T_n = n \sqrt[n]{n}$. -/
theorem sigmaSeq_selfRootSeq_bounds_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ sigmaSeq selfRootSeq n ∧ sigmaSeq selfRootSeq n < n := by
  have hs3 : sigmaSeq selfRootSeq 3 = 2 :=
    sigmaSeq_selfRootSeq_of_three_le_le_five le_rfl (by decide)
  have hge2 : 2 ≤ sigmaSeq selfRootSeq n := hs3 ▸ sigmaSeq_selfRootSeq_mono (by decide) hn
  have hlt : sigmaSeq selfRootSeq n < n :=
    (sigmaSeq_one_eq_one_and_lt_self selfRootSeq_one
      (fun _ hk ↦ selfRootSeq_step_bounds hk)).2.2 n (by omega)
  exact ⟨hge2, hlt⟩

private theorem two_mul_lt_two_pow_sub_two_add_three {m : ℕ} (hm : 5 ≤ m) :
    2 * m < 2 ^ (m - 2) + 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpow : 2 ^ (5 + (k + 1) - 2) = 2 * 2 ^ (5 + k - 2) := by
      have hsub : 5 + (k + 1) - 2 = (5 + k - 2) + 1 := by omega
      rw [hsub, pow_succ']
    have hge2 : 2 ≤ 2 ^ (5 + k - 2) := by
      have h1 : 1 ≤ 5 + k - 2 := by omega
      exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1)
    omega

/-- For $T_n = n \sqrt[n]{n}$ and every $n \ge 3$, letting $m = \sigma_n$, we have
$2 \le m < n$ and the segment $\sigma_{n - m}, \dots, \sigma_n$ takes at most two values. -/
theorem card_image_sigmaSeq_selfRootSeq_le_two {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ sigmaSeq selfRootSeq n ∧ sigmaSeq selfRootSeq n < n ∧
      ((Finset.Icc (n - sigmaSeq selfRootSeq n) n).image (sigmaSeq selfRootSeq)).card ≤ 2 := by
  set m := sigmaSeq selfRootSeq n with hm_def
  obtain ⟨hm2, hmn⟩ := sigmaSeq_selfRootSeq_bounds_of_three_le hn
  refine ⟨hm2, hmn, ?_⟩
  by_contra hnot
  have hcard : 2 < ((Finset.Icc (n - m) n).image (sigmaSeq selfRootSeq)).card := by omega
  have hs1_eq := sigmaSeq_selfRootSeq_one
  have hs2_eq := sigmaSeq_selfRootSeq_two
  have hs3_eq : sigmaSeq selfRootSeq 3 = 2 :=
    sigmaSeq_selfRootSeq_of_three_le_le_five le_rfl (by decide)
  have hbd := bounds_of_two_lt_card_image_sigmaSeq (T := selfRootSeq) (a := 1) (n₁ := 2)
    (by simp) (fun _ hk ↦ selfRootSeq_step_bounds hk) zero_lt_one
    (fun _ hk ↦ selfRootSeq_step_lt_one_add_inv hk) (by decide)
    (by rw [hs1_eq, hs2_eq]) (by rw [hs1_eq]; exact hs3_eq) hm2 hm_def hmn hcard
  rw [hs1_eq] at hbd
  have hlow_nat : 2 ^ (m - 2) + 1 < n := by
    have h1 : ((2 ^ (m - 2) + 1 : ℕ) : ℝ) < (n : ℝ) := by
      have hrew : ((2 ^ (m - 2) + 1 : ℕ) : ℝ) =
          (1 + 1 / (1 : ℝ)) ^ (m - 1 - 1) * ((2 : ℝ) - 1) + 1 := by
        have hsub : m - 1 - 1 = m - 2 := by omega
        rw [hsub]
        norm_num
      linarith [hbd.1]
    exact_mod_cast h1
  have hhi_nat : n < 2 * m := by
    have h2 : (n : ℝ) < ((2 * m : ℕ) : ℝ) := by
      push_cast
      linarith [hbd.2]
    exact_mod_cast h2
  have hm4 : m ≤ 4 := by
    by_contra hm5
    have h := two_mul_lt_two_pow_sub_two_add_three (by omega : 5 ≤ m)
    omega
  have hn7 : n ≤ 7 := by omega
  have hs7 : sigmaSeq selfRootSeq 7 = 3 :=
    sigmaSeq_selfRootSeq_of_six_le_le_fifteen (by decide) (by decide)
  have hm3 : m ≤ 3 := by
    have := sigmaSeq_selfRootSeq_mono (by omega : 1 ≤ n) hn7
    omega
  have hn5 : n ≤ 5 := by omega
  have hs5 : sigmaSeq selfRootSeq 5 = 2 :=
    sigmaSeq_selfRootSeq_of_three_le_le_five (by decide) le_rfl
  have hsub : (Finset.Icc (n - m) n).image (sigmaSeq selfRootSeq) ⊆ {1, 2} := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := by omega
    have hlo1 : 1 ≤ sigmaSeq selfRootSeq k := one_le_sigmaSeq selfRootSeq k
    have hhi2 : sigmaSeq selfRootSeq k ≤ 2 :=
      hs5 ▸ sigmaSeq_selfRootSeq_mono hk1 (by omega : k ≤ 5)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hle2 : ((Finset.Icc (n - m) n).image (sigmaSeq selfRootSeq)).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (by decide)
  omega

/-- Dichotomy form: for $T_n = n \sqrt[n]{n}$ and $n \ge 3$, the segment
$\sigma_{n - m}, \dots, \sigma_n$ ($m = \sigma_n$) takes either one or two values. -/
theorem card_image_sigmaSeq_selfRootSeq_eq_one_or_two {n : ℕ} (hn : 3 ≤ n) :
    ((Finset.Icc (n - sigmaSeq selfRootSeq n) n).image (sigmaSeq selfRootSeq)).card = 1 ∨
      ((Finset.Icc (n - sigmaSeq selfRootSeq n) n).image (sigmaSeq selfRootSeq)).card = 2 :=
  card_image_sigmaSeq_eq_one_or_two_of_le selfRootSeq n (sigmaSeq selfRootSeq n)
    (card_image_sigmaSeq_selfRootSeq_le_two hn).2.2

/-- Unboundedness witness: for every $M \in \mathbb{N}$, there exists $n \ge 1$ with
$M < \sigma_n$ for $T_n = n \sqrt[n]{n}$. -/
theorem exists_lt_sigmaSeq_selfRootSeq (M : ℕ) :
    ∃ n ≥ 1, M < sigmaSeq selfRootSeq n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, (M : ℝ) < Real.log (n : ℝ) :=
    hlog.eventually (eventually_gt_atTop (M : ℝ))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let n : ℕ := max N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  have hn1 : 1 ≤ n := by omega
  have hlog_lt : (M : ℝ) < Real.log (n : ℝ) := hN n (le_max_left N 2)
  have hap := (asympCoeff_selfRoot_bounds (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)).1
  have hTn : (n : ℝ) ≤ selfRootSeq n :=
    natCast_le_of_step_bounds (by simp) (fun _ hk ↦ selfRootSeq_step_bounds hk) hn1
  have hbd := (sigmaSeq_bounds hTn).2
  have hap_eq : asympCoeff selfRoot (n : ℝ) = selfRootSeq n - (n : ℝ) := by
    rw [asympCoeff_def, selfRootSeq_def, scaledSelfRoot_def]
    ring
  have hltR : (M : ℝ) < (sigmaSeq selfRootSeq n : ℝ) := by linarith
  exact ⟨n, hn1, by exact_mod_cast hltR⟩

/-- The range of $\sigma_n$ for $T_n = n \sqrt[n]{n}$ is not bounded above. -/
theorem not_bddAbove_range_sigmaSeq_selfRootSeq :
    ¬ BddAbove (range (sigmaSeq selfRootSeq)) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, _, hn⟩ := exists_lt_sigmaSeq_selfRootSeq M
  have hle : sigmaSeq selfRootSeq n ≤ M := hM ⟨n, rfl⟩
  omega

/-- Divergence $\lim_{n \to \infty} \sigma_n = \infty$ for $T_n = n \sqrt[n]{n}$. -/
theorem tendsto_sigmaSeq_selfRootSeq_atTop :
    Tendsto (sigmaSeq selfRootSeq) atTop atTop :=
  tendsto_atTop_of_monotoneOn_Ici_of_exists_lt
    (monotoneOn_sigmaSeq (by simp) (fun _ hk ↦ selfRootSeq_step_bounds hk))
    exists_lt_sigmaSeq_selfRootSeq

/-- First three jump indices for $T_n = n \sqrt[n]{n}$: $n_1 = 2$, $n_2 = 5$, and $n_3 = 15$. -/
theorem sigmaLastIndex_selfRootSeq_one_two_three :
    sigmaLastIndex selfRootSeq 1 = 2 ∧
      sigmaLastIndex selfRootSeq 2 = 5 ∧
      sigmaLastIndex selfRootSeq 3 = 15 := by
  have hs1 := sigmaSeq_selfRootSeq_one
  have hs2 := sigmaSeq_selfRootSeq_two
  have hs3 : sigmaSeq selfRootSeq 3 = 2 :=
    sigmaSeq_selfRootSeq_of_three_le_le_five le_rfl (by decide)
  have hs5 : sigmaSeq selfRootSeq 5 = 2 :=
    sigmaSeq_selfRootSeq_of_three_le_le_five (by decide) le_rfl
  have hs6 : sigmaSeq selfRootSeq 6 = 3 :=
    sigmaSeq_selfRootSeq_of_six_le_le_fifteen le_rfl (by decide)
  have hs15 : sigmaSeq selfRootSeq 15 = 3 :=
    sigmaSeq_selfRootSeq_of_six_le_le_fifteen (by decide) le_rfl
  have hs16 := sigmaSeq_selfRootSeq_sixteen
  have hn1 : sigmaLastIndex selfRootSeq 1 = 2 :=
    sigmaLastIndex_eq_of_jump (by simp) (fun _ hk ↦ selfRootSeq_step_bounds hk)
      le_rfl (by decide) (by omega) (by simp only [Nat.reduceAdd]; omega)
  have hn2 : sigmaLastIndex selfRootSeq 2 = 5 :=
    sigmaLastIndex_eq_of_jump (by simp) (fun _ hk ↦ selfRootSeq_step_bounds hk)
      (by decide) (by decide) (by omega) (by simp only [Nat.reduceAdd]; omega)
  have hn3 : sigmaLastIndex selfRootSeq 3 = 15 :=
    sigmaLastIndex_eq_of_jump (by simp) (fun _ hk ↦ selfRootSeq_step_bounds hk)
      (by decide) (by decide) (by omega) (by simp only [Nat.reduceAdd]; omega)
  exact ⟨hn1, hn2, hn3⟩

/-- Doubling recurrence $2 n_i \le n_{i + 1}$ for all $i \ge 1$ when $T_n = n \sqrt[n]{n}$. -/
theorem two_mul_le_sigmaLastIndex_selfRootSeq_succ {i : ℕ} (hi : 1 ≤ i) :
    2 * sigmaLastIndex selfRootSeq i ≤ sigmaLastIndex selfRootSeq (i + 1) := by
  have hub : ∀ M, ∃ u, 1 ≤ u ∧ M ≤ sigmaSeq selfRootSeq u := fun M ↦ by
    obtain ⟨u, hu1, huM⟩ := exists_lt_sigmaSeq_selfRootSeq M
    exact ⟨u, hu1, huM.le⟩
  have hlt := sigmaLastIndex_mul_lt_succ (T := selfRootSeq) (a := 1) (by simp)
    (fun _ hk ↦ selfRootSeq_step_bounds hk) hub zero_lt_one
    (fun _ hk ↦ selfRootSeq_step_lt_one_add_inv hk) hi
  have hlt_nat : 2 * sigmaLastIndex selfRootSeq i < sigmaLastIndex selfRootSeq (i + 1) + 1 := by
    have hR : ((2 * sigmaLastIndex selfRootSeq i : ℕ) : ℝ) <
        ((sigmaLastIndex selfRootSeq (i + 1) + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  omega

/-- Exponential lower bound $2^i \le n_i$ for all $i \ge 1$ when $T_n = n \sqrt[n]{n}$. -/
theorem two_pow_le_sigmaLastIndex_selfRootSeq {i : ℕ} (hi : 1 ≤ i) :
    2 ^ i ≤ sigmaLastIndex selfRootSeq i := by
  induction i with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hi with hk0 | hk1
    · have : k = 0 := by omega
      subst this
      rw [sigmaLastIndex_selfRootSeq_one_two_three.1]
      norm_num
    · have hk : 1 ≤ k := by omega
      have hih := ih hk
      have hstep := two_mul_le_sigmaLastIndex_selfRootSeq_succ hk
      rw [pow_succ']
      omega

/-! ### Specialization to $T_n = e \sqrt[n]{n!}$ -/

/-- Base lower bound $1 \le e \sqrt[1]{1!}$. -/
theorem one_le_scaledFactorialRoot_one : 1 ≤ scaledFactorialRoot 1 := by
  rw [scaledFactorialRoot_one]
  linarith [Real.exp_one_gt_two]

/-- Standing step bounds $1 \le S_n < 2$ for $T_n = e \sqrt[n]{n!}$ and $n \ge 1$. -/
theorem scaledFactorialRoot_step_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ scaledFactorialRoot (n + 1) - scaledFactorialRoot n ∧
      scaledFactorialRoot (n + 1) - scaledFactorialRoot n < 2 := by
  rw [← factorialRootDiff_def]
  refine ⟨(one_lt_factorialRootDiff hn).le, ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hgt
  · linarith [factorialRootDiff_one_lt]
  · have hlt := strictAntiOn_factorialRootDiff (mem_Ici.mpr le_rfl) (mem_Ici.mpr hn) hgt
    linarith [factorialRootDiff_one_lt]

/-- Decaying-excess bound $S_n < 1 + (3 / 2) / n$ for $T_n = e \sqrt[n]{n!}$ and $n \ge 1$. -/
theorem scaledFactorialRoot_step_lt_one_add_three_halves {n : ℕ} (hn : 1 ≤ n) :
    scaledFactorialRoot (n + 1) - scaledFactorialRoot n < 1 + (3 / 2 : ℝ) / (n : ℝ) := by
  rw [← factorialRootDiff_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := factorialRootDiff_lt_one_add_div hn
  have hdiv : (1.1 : ℝ) / (n : ℝ) < (3 / 2 : ℝ) / (n : ℝ) :=
    div_lt_div_of_pos_right (by norm_num) hn_pos
  linarith

/-- Explicit Robbins upper-factor bound $R(n) < 1 + 1 / n$ for all integers $n \ge 1$. -/
theorem robbinsUpperFactor_lt_one_add_inv {n : ℕ} (hn : 1 ≤ n) :
    robbinsUpperFactor (n : ℝ) < 1 + 1 / (n : ℝ) := by
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have h1 := robbinsUpperFactor_lt_of_one_le hn_ge
  have hdiv : (0.9265 : ℝ) / (n : ℝ) < 1 / (n : ℝ) :=
    div_lt_div_of_pos_right (by norm_num) hn_pos
  linarith

private theorem half_pi_rpow_exp_mul_scaledSelfRoot_eq {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    (1 / 2 : ℝ) * (Real.pi ^ (1 / (2 * (n : ℝ))) * Real.exp c) * scaledSelfRoot (2 * (n : ℝ)) =
      (n : ℝ) * Real.exp (Real.log (2 * (n : ℝ) * Real.pi) / (2 * (n : ℝ)) + c) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  rw [scaledSelfRoot_def, selfRoot_def, Real.rpow_def_of_pos Real.pi_pos,
    Real.rpow_def_of_pos h2n_pos, Real.log_mul h2n_pos.ne' Real.pi_pos.ne']
  have hrew : (1 / 2 : ℝ) * (Real.exp (Real.log Real.pi * (1 / (2 * (n : ℝ)))) * Real.exp c) *
      (2 * (n : ℝ) * Real.exp (Real.log (2 * (n : ℝ)) * (1 / (2 * (n : ℝ))))) =
      (n : ℝ) * (Real.exp (Real.log Real.pi * (1 / (2 * (n : ℝ)))) *
        Real.exp (Real.log (2 * (n : ℝ)) * (1 / (2 * (n : ℝ)))) * Real.exp c) := by ring
  rw [hrew, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private theorem scaledFactorialRoot_three_lt_five : scaledFactorialRoot 3 < 5 := by
  have hpow : scaledFactorialRoot 3 ^ (3 : ℕ) < 5 ^ (3 : ℕ) := by
    rw [scaledFactorialRoot_def, factorialRoot_def, mul_pow,
      rpow_one_div_pow_nat (by positivity) (by decide)]
    have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac]
    have he : Real.exp 1 < 11 / 4 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp 1 ^ (3 : ℕ) < (11 / 4 : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
    norm_num at he3 ⊢
    linarith
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow

private theorem six_le_scaledFactorialRoot_four : 6 ≤ scaledFactorialRoot 4 := by
  have hpos : 0 ≤ scaledFactorialRoot 4 := by
    rw [scaledFactorialRoot_def, factorialRoot_def]
    positivity
  have hpow : (6 : ℝ) ^ (4 : ℕ) ≤ scaledFactorialRoot 4 ^ (4 : ℕ) := by
    rw [scaledFactorialRoot_def, factorialRoot_def, mul_pow,
      rpow_one_div_pow_nat (by positivity) (by decide)]
    have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac]
    have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (2718 / 1000 : ℝ) ^ (4 : ℕ) < Real.exp 1 ^ (4 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by decide)
    norm_num at he4 ⊢
    linarith
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hpos hpow

private theorem scaledFactorialRoot_fiftyfour_lt_fiftyseven :
    scaledFactorialRoot 54 < 57 := by
  have hrob := exp_mul_factorial_rpow_lt_half_robbinsUpperFactor_mul (n := 54) (by decide)
  rw [← factorialRoot_def, ← scaledFactorialRoot_def, robbinsUpperFactor_def,
    half_pi_rpow_exp_mul_scaledSelfRoot_eq (n := 54) (by decide)] at hrob
  have hlog108 : Real.log (2 * (54 : ℝ) * Real.pi) =
      2 * Real.log 2 + 3 * Real.log 3 + Real.log Real.pi := by
    rw [show 2 * (54 : ℝ) * Real.pi = (2 ^ (2 : ℕ) * 3 ^ (3 : ℕ)) * Real.pi by norm_num,
      Real.log_mul (by norm_num) Real.pi_pos.ne',
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have harg : Real.log (2 * (54 : ℝ) * Real.pi) / (2 * (54 : ℝ)) + 1 / (12 * (54 : ℝ) ^ 2) <
      27 / 500 := by
    rw [hlog108]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, log_pi_div_two_bounds.2]
  have hexp : Real.exp (27 / 500 : ℝ) ≤ 1 + 27 / 500 + (27 / 500) ^ 2 / 2 +
      (27 / 500) ^ 3 * (2 / 9) := by
    have hb := Real.exp_bound (x := 27 / 500) (by norm_num) (n := 3) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hb
    obtain ⟨_, h2⟩ := abs_le.mp hb
    norm_num at h2 ⊢
    linarith
  have hmul : (54 : ℝ) * Real.exp (Real.log (2 * (54 : ℝ) * Real.pi) / (2 * (54 : ℝ)) +
      1 / (12 * (54 : ℝ) ^ 2)) < 57 := by
    have hlt := (Real.exp_lt_exp.mpr harg).trans_le hexp
    norm_num at hlt ⊢
    linarith
  norm_num at hrob ⊢
  linarith

private theorem fiftyeight_le_scaledFactorialRoot_fiftyfive :
    58 ≤ scaledFactorialRoot 55 := by
  have hrob := half_robbinsLowerFactor_mul_lt_exp_mul_factorial_rpow (n := 55) (by decide)
  rw [← factorialRoot_def, ← scaledFactorialRoot_def, robbinsLowerFactor_def,
    half_pi_rpow_exp_mul_scaledSelfRoot_eq (n := 55) (by decide)] at hrob
  have hlog110 : 2 * Real.log (2 * (55 : ℝ)) =
      5 * Real.log 2 + Real.log 3 + 3 * Real.log 5 + Real.log (121 / 120) := by
    have hsq : (110 : ℝ) ^ (2 : ℕ) = 2 ^ (5 : ℕ) * 3 * 5 ^ (3 : ℕ) * (121 / 120) := by norm_num
    have h1 := congrArg Real.log hsq
    rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow] at h1
    rw [show 2 * (55 : ℝ) = 110 by norm_num]
    norm_num at h1 ⊢
    linarith
  have hlog_frac : (1 / 121 : ℝ) ≤ Real.log (121 / 120) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 121 / 120)
    norm_num at h
    exact h
  have hlog110pi : Real.log (2 * (55 : ℝ) * Real.pi) =
      Real.log (2 * (55 : ℝ)) + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_pos.ne'
  have harg : (1329 / 25000 : ℝ) <
      Real.log (2 * (55 : ℝ) * Real.pi) / (2 * (55 : ℝ)) +
        1 / ((12 * (55 : ℝ) + 1) * (55 : ℝ)) := by
    rw [hlog110pi]
    linarith [hlog110, hlog_frac, Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9,
      log_pi_div_two_bounds.1]
  have hexp : 1 + (1329 / 25000 : ℝ) + (1329 / 25000) ^ 2 / 2 ≤ Real.exp (1329 / 25000) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1329 / 25000) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at h
    norm_num at h ⊢
    linarith
  have hmul : (58 : ℝ) < (55 : ℝ) *
      Real.exp (Real.log (2 * (55 : ℝ) * Real.pi) / (2 * (55 : ℝ)) +
        1 / ((12 * (55 : ℝ) + 1) * (55 : ℝ))) := by
    have hgt := hexp.trans_lt (Real.exp_lt_exp.mpr harg)
    norm_num at hgt ⊢
    linarith
  norm_num at hrob ⊢
  linarith

private theorem sigmaSeq_scaledFactorialRoot_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    sigmaSeq scaledFactorialRoot a ≤ sigmaSeq scaledFactorialRoot b :=
  sigmaSeq_mono_of_step one_le_scaledFactorialRoot_one
    (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) ha hab

private theorem sigmaSeq_scaledFactorialRoot_lt_of_lt {n m : ℕ} (hn : 1 ≤ n)
    (h : scaledFactorialRoot n < (n : ℝ) + (m : ℝ) - 1) :
    sigmaSeq scaledFactorialRoot n < m := by
  have hTn : (n : ℝ) ≤ scaledFactorialRoot n :=
    natCast_le_of_step_bounds one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) hn
  have hbd := (sigmaSeq_bounds hTn).1
  exact_mod_cast (by linarith : (sigmaSeq scaledFactorialRoot n : ℝ) < (m : ℝ))

private theorem lt_sigmaSeq_scaledFactorialRoot_of_le {n m : ℕ} (hn : 1 ≤ n)
    (h : (n : ℝ) + (m : ℝ) ≤ scaledFactorialRoot n) :
    m < sigmaSeq scaledFactorialRoot n := by
  have hTn : (n : ℝ) ≤ scaledFactorialRoot n :=
    natCast_le_of_step_bounds one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) hn
  have hbd := (sigmaSeq_bounds hTn).2
  exact_mod_cast (by linarith : (m : ℝ) < (sigmaSeq scaledFactorialRoot n : ℝ))

/-- First plateau: $\sigma_n = 2$ for $1 \le n \le 3$ when $T_n = e \sqrt[n]{n!}$. -/
theorem sigmaSeq_scaledFactorialRoot_of_one_le_le_three {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) :
    sigmaSeq scaledFactorialRoot n = 2 := by
  have hs1 : sigmaSeq scaledFactorialRoot 1 = 2 := by
    rw [sigmaSeq_eq_iff (by simp), scaledFactorialRoot_one]
    norm_num
    exact ⟨Real.exp_one_gt_two.le, Real.exp_one_lt_three⟩
  have hs3 : sigmaSeq scaledFactorialRoot 3 = 2 := by
    have hge2 : 2 ≤ sigmaSeq scaledFactorialRoot 3 :=
      hs1 ▸ sigmaSeq_scaledFactorialRoot_mono le_rfl (by decide)
    have hlt3 : sigmaSeq scaledFactorialRoot 3 < 3 :=
      sigmaSeq_scaledFactorialRoot_lt_of_lt (by decide)
        (by norm_num; linarith [scaledFactorialRoot_three_lt_five])
    omega
  have hle1 : 2 ≤ sigmaSeq scaledFactorialRoot n :=
    hs1 ▸ sigmaSeq_scaledFactorialRoot_mono le_rfl h1
  have hle2 : sigmaSeq scaledFactorialRoot n ≤ 2 :=
    hs3 ▸ sigmaSeq_scaledFactorialRoot_mono h1 h3
  omega

/-- Second plateau: $\sigma_n = 3$ for $4 \le n \le 54$ when $T_n = e \sqrt[n]{n!}$. -/
theorem sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour {n : ℕ} (h4 : 4 ≤ n) (h54 : n ≤ 54) :
    sigmaSeq scaledFactorialRoot n = 3 := by
  have hs3 : sigmaSeq scaledFactorialRoot 3 = 2 :=
    sigmaSeq_scaledFactorialRoot_of_one_le_le_three (by decide) le_rfl
  have hs4 : sigmaSeq scaledFactorialRoot 4 = 3 := by
    have hgt2 : 2 < sigmaSeq scaledFactorialRoot 4 :=
      lt_sigmaSeq_scaledFactorialRoot_of_le (by decide)
        (by norm_num; linarith [six_le_scaledFactorialRoot_four])
    rcases sigmaSeq_succ_eq_or_eq_add_one one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) (n := 3) (by decide) with h | h <;>
      (simp only [Nat.reduceAdd] at h; omega)
  have hs54 : sigmaSeq scaledFactorialRoot 54 = 3 := by
    have hge3 : 3 ≤ sigmaSeq scaledFactorialRoot 54 :=
      hs4 ▸ sigmaSeq_scaledFactorialRoot_mono (by decide) (by decide)
    have hlt4 : sigmaSeq scaledFactorialRoot 54 < 4 :=
      sigmaSeq_scaledFactorialRoot_lt_of_lt (by decide)
        (by norm_num; linarith [scaledFactorialRoot_fiftyfour_lt_fiftyseven])
    omega
  have hle1 : 3 ≤ sigmaSeq scaledFactorialRoot n :=
    hs4 ▸ sigmaSeq_scaledFactorialRoot_mono (by decide) h4
  have hle2 : sigmaSeq scaledFactorialRoot n ≤ 3 :=
    hs54 ▸ sigmaSeq_scaledFactorialRoot_mono (by omega) h54
  omega

/-- First index with value $4$: $\sigma_{55} = 4$ for $T_n = e \sqrt[n]{n!}$. -/
theorem sigmaSeq_scaledFactorialRoot_fiftyfive :
    sigmaSeq scaledFactorialRoot 55 = 4 := by
  have hs54 : sigmaSeq scaledFactorialRoot 54 = 3 :=
    sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour (by decide) le_rfl
  have hgt3 : 3 < sigmaSeq scaledFactorialRoot 55 :=
    lt_sigmaSeq_scaledFactorialRoot_of_le (by decide)
      (by norm_num; linarith [fiftyeight_le_scaledFactorialRoot_fiftyfive])
  rcases sigmaSeq_succ_eq_or_eq_add_one one_le_scaledFactorialRoot_one
    (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) (n := 54) (by decide) with h | h <;>
    (simp only [Nat.reduceAdd] at h; omega)

/-- Global range $2 \le \sigma_n < n$ for all $n \ge 3$ when $T_n = e \sqrt[n]{n!}$. -/
theorem sigmaSeq_scaledFactorialRoot_bounds_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ sigmaSeq scaledFactorialRoot n ∧ sigmaSeq scaledFactorialRoot n < n := by
  have hs3 : sigmaSeq scaledFactorialRoot 3 = 2 :=
    sigmaSeq_scaledFactorialRoot_of_one_le_le_three (by decide) le_rfl
  have hge2 : 2 ≤ sigmaSeq scaledFactorialRoot n :=
    hs3 ▸ sigmaSeq_scaledFactorialRoot_mono (by decide) hn
  have hlt : sigmaSeq scaledFactorialRoot n < n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction k with
    | zero => rw [add_zero, hs3]; decide
    | succ k ih =>
      rcases sigmaSeq_succ_eq_or_eq_add_one one_le_scaledFactorialRoot_one
        (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) (n := 3 + k) (by omega) with h | h <;>
        (rw [show 3 + (k + 1) = 3 + k + 1 by omega]; omega)
  exact ⟨hge2, hlt⟩

private theorem nat_le_five_thirds_pow_sub_four {m : ℕ} (hm : 9 ≤ m) :
    (m : ℝ) ≤ (5 / 3 : ℝ) ^ (m - 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hsub : 9 + (k + 1) - 4 = (9 + k - 4) + 1 := by omega
    rw [hsub, pow_succ']
    have hstep : (5 / 3 : ℝ) * ((9 + k : ℕ) : ℝ) ≤ (5 / 3 : ℝ) * (5 / 3 : ℝ) ^ (9 + k - 4) :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    push_cast at hstep ⊢
    linarith

/-- For $T_n = e \sqrt[n]{n!}$ and every $n \ge 3$, letting $m = \sigma_n$, we have
$2 \le m < n$ and the segment $\sigma_{n - m}, \dots, \sigma_n$ takes at most two values. -/
theorem card_image_sigmaSeq_scaledFactorialRoot_le_two {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ sigmaSeq scaledFactorialRoot n ∧ sigmaSeq scaledFactorialRoot n < n ∧
      ((Finset.Icc (n - sigmaSeq scaledFactorialRoot n) n).image
        (sigmaSeq scaledFactorialRoot)).card ≤ 2 := by
  set m := sigmaSeq scaledFactorialRoot n with hm_def
  obtain ⟨hm2, hmn⟩ := sigmaSeq_scaledFactorialRoot_bounds_of_three_le hn
  refine ⟨hm2, hmn, ?_⟩
  by_contra hnot
  have hcard : 2 < ((Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot)).card := by omega
  have hs1 : sigmaSeq scaledFactorialRoot 1 = 2 :=
    sigmaSeq_scaledFactorialRoot_of_one_le_le_three le_rfl (by decide)
  have hs3 : sigmaSeq scaledFactorialRoot 3 = 2 :=
    sigmaSeq_scaledFactorialRoot_of_one_le_le_three (by decide) le_rfl
  have hs4 : sigmaSeq scaledFactorialRoot 4 = 3 :=
    sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour le_rfl (by decide)
  have hbd := bounds_of_two_lt_card_image_sigmaSeq (T := scaledFactorialRoot) (a := 3 / 2)
    (n₁ := 3) one_le_scaledFactorialRoot_one (fun _ hk ↦ scaledFactorialRoot_step_bounds hk)
    (by norm_num) (fun _ hk ↦ scaledFactorialRoot_step_lt_one_add_three_halves hk) (by decide)
    (by rw [hs1, hs3]) (by rw [hs1]; exact hs4) hm2 hm_def hmn hcard
  rw [hs1] at hbd
  have hlow : (5 / 3 : ℝ) ^ (m - 3) * (3 / 2) < (m : ℝ) * (5 / 2) := by
    have h1 : (1 + 1 / (3 / 2 : ℝ)) ^ (m - 2 - 1) * ((3 : ℝ) - 3 / 2) + 3 / 2 <
        (m : ℝ) * (1 + 3 / 2) := hbd.1.trans hbd.2
    have hsub : m - 2 - 1 = m - 3 := by omega
    rw [hsub] at h1
    norm_num at h1 ⊢
    linarith
  have hm8 : m ≤ 8 := by
    by_contra hm9
    have hm4 : m - 3 = (m - 4) + 1 := by omega
    rw [hm4, pow_succ'] at hlow
    have hpow_lt : (5 / 3 : ℝ) ^ (m - 4) < (m : ℝ) := by linarith
    linarith [nat_le_five_thirds_pow_sub_four (by omega : 9 ≤ m)]
  have hn20 : n ≤ 20 := by
    have hlt : (n : ℝ) < (20 : ℝ) := by
      have hm8R : (m : ℝ) ≤ 8 := by exact_mod_cast hm8
      linarith [hbd.2]
    have hlt_nat : n < 20 := by exact_mod_cast hlt
    omega
  have hs20 : sigmaSeq scaledFactorialRoot 20 = 3 :=
    sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour (by decide) (by decide)
  have hsub : (Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot) ⊆ {2, 3} := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := by omega
    have hlo2 : 2 ≤ sigmaSeq scaledFactorialRoot k :=
      hs1 ▸ sigmaSeq_scaledFactorialRoot_mono le_rfl hk1
    have hhi3 : sigmaSeq scaledFactorialRoot k ≤ 3 :=
      hs20 ▸ sigmaSeq_scaledFactorialRoot_mono hk1 (by omega : k ≤ 20)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hle2 : ((Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot)).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (by decide)
  omega

/-- Dichotomy form: for $T_n = e \sqrt[n]{n!}$ and $n \ge 3$, the segment
$\sigma_{n - m}, \dots, \sigma_n$ ($m = \sigma_n$) takes either one or two values. -/
theorem card_image_sigmaSeq_scaledFactorialRoot_eq_one_or_two {n : ℕ} (hn : 3 ≤ n) :
    ((Finset.Icc (n - sigmaSeq scaledFactorialRoot n) n).image
        (sigmaSeq scaledFactorialRoot)).card = 1 ∨
      ((Finset.Icc (n - sigmaSeq scaledFactorialRoot n) n).image
        (sigmaSeq scaledFactorialRoot)).card = 2 :=
  card_image_sigmaSeq_eq_one_or_two_of_le scaledFactorialRoot n (sigmaSeq scaledFactorialRoot n)
    (card_image_sigmaSeq_scaledFactorialRoot_le_two hn).2.2

/-- Unboundedness witness: for every $M \in \mathbb{N}$, there exists $n \ge 1$ with
$M < \sigma_n$ for $T_n = e \sqrt[n]{n!}$. -/
theorem exists_lt_sigmaSeq_scaledFactorialRoot (M : ℕ) :
    ∃ n ≥ 1, M < sigmaSeq scaledFactorialRoot n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  have hev : ∀ᶠ n : ℕ in atTop, (2 * (M : ℝ)) < Real.log (2 * (n : ℝ)) :=
    hlog.eventually (eventually_gt_atTop (2 * (M : ℝ)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hlog_lt : 2 * (M : ℝ) < Real.log (2 * (n : ℝ)) := hN n (le_max_left N 1)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := by linarith
  have h2n_gt1 : (1 : ℝ) < 2 * (n : ℝ) := by linarith
  have hap := (asympCoeff_selfRoot_bounds h2n_gt1).1
  have hrob := half_robbinsLowerFactor_mul_lt_exp_mul_factorial_rpow hn1
  rw [← factorialRoot_def, ← scaledFactorialRoot_def] at hrob
  have hL : 1 < robbinsLowerFactor (n : ℝ) := one_lt_robbinsLowerFactor hn_pos
  have hT_pos : 0 < scaledSelfRoot (2 * (n : ℝ)) := scaledSelfRoot_pos (by positivity)
  have hhalf_lt : (1 / 2 : ℝ) * scaledSelfRoot (2 * (n : ℝ)) < scaledFactorialRoot n := by
    have hmul := mul_lt_mul_of_pos_right hL hT_pos
    linarith
  have hap_eq : asympCoeff selfRoot (2 * (n : ℝ)) =
      scaledSelfRoot (2 * (n : ℝ)) - 2 * (n : ℝ) := by
    rw [asympCoeff_def, scaledSelfRoot_def]
    ring
  exact ⟨n, hn1, lt_sigmaSeq_scaledFactorialRoot_of_le hn1 (by linarith)⟩

/-- The range of $\sigma_n$ for $T_n = e \sqrt[n]{n!}$ is not bounded above. -/
theorem not_bddAbove_range_sigmaSeq_scaledFactorialRoot :
    ¬ BddAbove (range (sigmaSeq scaledFactorialRoot)) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, _, hn⟩ := exists_lt_sigmaSeq_scaledFactorialRoot M
  have hle : sigmaSeq scaledFactorialRoot n ≤ M := hM ⟨n, rfl⟩
  omega

/-- Divergence $\lim_{n \to \infty} \sigma_n = \infty$ for $T_n = e \sqrt[n]{n!}$. -/
theorem tendsto_sigmaSeq_scaledFactorialRoot_atTop :
    Tendsto (sigmaSeq scaledFactorialRoot) atTop atTop :=
  tendsto_atTop_of_monotoneOn_Ici_of_exists_lt
    (monotoneOn_sigmaSeq one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk))
    exists_lt_sigmaSeq_scaledFactorialRoot

/-- First two jump indices for $T_n = e \sqrt[n]{n!}$: $n_1 = 3$ and $n_2 = 54$. -/
theorem sigmaLastIndex_scaledFactorialRoot_one_two :
    sigmaLastIndex scaledFactorialRoot 1 = 3 ∧
      sigmaLastIndex scaledFactorialRoot 2 = 54 := by
  have hs1 : sigmaSeq scaledFactorialRoot 1 = 2 :=
    sigmaSeq_scaledFactorialRoot_of_one_le_le_three le_rfl (by decide)
  have hs3 : sigmaSeq scaledFactorialRoot 3 = 2 :=
    sigmaSeq_scaledFactorialRoot_of_one_le_le_three (by decide) le_rfl
  have hs4 : sigmaSeq scaledFactorialRoot 4 = 3 :=
    sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour le_rfl (by decide)
  have hs54 : sigmaSeq scaledFactorialRoot 54 = 3 :=
    sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour (by decide) le_rfl
  have hs55 := sigmaSeq_scaledFactorialRoot_fiftyfive
  have hn1 : sigmaLastIndex scaledFactorialRoot 1 = 3 :=
    sigmaLastIndex_eq_of_jump one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) le_rfl (by decide) (by omega)
      (by simp only [Nat.reduceAdd]; omega)
  have hn2 : sigmaLastIndex scaledFactorialRoot 2 = 54 :=
    sigmaLastIndex_eq_of_jump one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) (by decide) (by decide) (by omega)
      (by simp only [Nat.reduceAdd]; omega)
  exact ⟨hn1, hn2⟩

/-- Growth step for jump indices of $T_n = e \sqrt[n]{n!}$: for all $i \ge 1$,
$(5 / 3) n_i - 1 < n_{i + 1}$, $5 n_i \le 3 n_{i + 1} + 2$, and
$(5 / 3) n_i - 2 / 3 \le n_{i + 1}$. -/
theorem sigmaLastIndex_scaledFactorialRoot_step {i : ℕ} (hi : 1 ≤ i) :
    (5 / 3 : ℝ) * (sigmaLastIndex scaledFactorialRoot i : ℝ) - 1 <
        (sigmaLastIndex scaledFactorialRoot (i + 1) : ℝ) ∧
      5 * sigmaLastIndex scaledFactorialRoot i ≤
        3 * sigmaLastIndex scaledFactorialRoot (i + 1) + 2 ∧
      (5 / 3 : ℝ) * (sigmaLastIndex scaledFactorialRoot i : ℝ) - 2 / 3 ≤
        (sigmaLastIndex scaledFactorialRoot (i + 1) : ℝ) := by
  have hub : ∀ M, ∃ u, 1 ≤ u ∧ M ≤ sigmaSeq scaledFactorialRoot u := fun M ↦ by
    obtain ⟨u, hu1, huM⟩ := exists_lt_sigmaSeq_scaledFactorialRoot M
    exact ⟨u, hu1, huM.le⟩
  have hlt := sigmaLastIndex_mul_lt_succ (T := scaledFactorialRoot) (a := 3 / 2)
    one_le_scaledFactorialRoot_one (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) hub
    (by norm_num) (fun _ hk ↦ scaledFactorialRoot_step_lt_one_add_three_halves hk) hi
  have h1 : (5 / 3 : ℝ) * (sigmaLastIndex scaledFactorialRoot i : ℝ) - 1 <
      (sigmaLastIndex scaledFactorialRoot (i + 1) : ℝ) := by
    norm_num at hlt
    linarith
  have h2 : 5 * sigmaLastIndex scaledFactorialRoot i ≤
      3 * sigmaLastIndex scaledFactorialRoot (i + 1) + 2 := by
    have hlt_nat : 5 * sigmaLastIndex scaledFactorialRoot i <
        3 * sigmaLastIndex scaledFactorialRoot (i + 1) + 3 := by
      have hR : ((5 * sigmaLastIndex scaledFactorialRoot i : ℕ) : ℝ) <
          ((3 * sigmaLastIndex scaledFactorialRoot (i + 1) + 3 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hR
    omega
  have h3 : (5 / 3 : ℝ) * (sigmaLastIndex scaledFactorialRoot i : ℝ) - 2 / 3 ≤
      (sigmaLastIndex scaledFactorialRoot (i + 1) : ℝ) := by
    have h2R : (5 : ℝ) * (sigmaLastIndex scaledFactorialRoot i : ℝ) ≤
        3 * (sigmaLastIndex scaledFactorialRoot (i + 1) : ℝ) + 2 := by
      exact_mod_cast h2
    linarith
  exact ⟨h1, h2, h3⟩

/-- Exponential lower bound $2 (5 / 3)^{i - 1} + 1 \le n_i$ for all $i \ge 1$ when
$T_n = e \sqrt[n]{n!}$. -/
theorem sigmaLastIndex_scaledFactorialRoot_ge {i : ℕ} (hi : 1 ≤ i) :
    2 * (5 / 3 : ℝ) ^ (i - 1) + 1 ≤ (sigmaLastIndex scaledFactorialRoot i : ℝ) := by
  induction i with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hi with hk0 | hk1
    · have : k = 0 := by omega
      subst this
      rw [sigmaLastIndex_scaledFactorialRoot_one_two.1]
      norm_num
    · have hk : 1 ≤ k := by omega
      have hih := ih hk
      have hstep := (sigmaLastIndex_scaledFactorialRoot_step hk).2.2
      have hsub : k + 1 - 1 = k := by omega
      have hpow : (5 / 3 : ℝ) ^ k = (5 / 3 : ℝ) * (5 / 3 : ℝ) ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ k' => simp [pow_succ']
      rw [hsub, hpow]
      linarith

end Papers.arxiv_2106_02002
