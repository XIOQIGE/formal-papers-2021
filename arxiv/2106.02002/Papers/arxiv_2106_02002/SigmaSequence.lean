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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General $\sigma$-Sequence Theory for Slowly Growing Real Sequences

This module formalizes the general integer-offset sequence $\sigma_n$, the companion sequence
$\nu_n = n + \sigma_n$, and the fractional-part sequence $d_n = T_n - (n + \sigma_n - 1)$
associated with a real sequence $(T_n)_{n \ge 1}$ satisfying $T_1 \ge 1$, step bounds
$1 \le T_{n+1} - T_n < 2$, and optional decaying-excess bounds $T_{n+1} - T_n < 1 + a / n$
($a > 0$), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_02002.sigmaSeq`, `Papers.arxiv_2106_02002.nuSeq`,
  `Papers.arxiv_2106_02002.sigmaFract`, `Papers.arxiv_2106_02002.sigmaLastIndex`:
  the integer-offset sequence $\sigma_n$, shifted sequence $\nu_n = n + \sigma_n$, fractional part
  $d_n = T_n - (n + \sigma_n - 1)$, and last-index jump sequence $n_i$, with `*_def` theorems.
* `Papers.arxiv_2106_02002.sigmaSeq_bounds`,
  `Papers.arxiv_2106_02002.isGreatest_int_sigmaSeq`,
  `Papers.arxiv_2106_02002.isLeast_int_sigmaSeq`,
  `Papers.arxiv_2106_02002.sigmaSeq_eq_iff`,
  `Papers.arxiv_2106_02002.intCast_sigmaSeq_eq_iff`,
  `Papers.arxiv_2106_02002.sigmaFract_nonneg`,
  `Papers.arxiv_2106_02002.sigmaFract_lt_one`,
  `Papers.arxiv_2106_02002.nuSeq_bounds`:
  characterizing bounds and extremal integer descriptions.
* `Papers.arxiv_2106_02002.natCast_le_of_step_bounds`,
  `Papers.arxiv_2106_02002.lt_add_two_mul_sub_one_of_step_bounds`,
  `Papers.arxiv_2106_02002.shift_one_eq_one_and_step_eq`:
  global linear bounds on $T_n$ and the shifted normalization $T'_k = T_k - (T_1 - 1)$.
* `Papers.arxiv_2106_02002.sigmaSeq_le_succ`,
  `Papers.arxiv_2106_02002.monotoneOn_sigmaSeq`,
  `Papers.arxiv_2106_02002.sigmaSeq_succ_eq_or_eq_add_one`,
  `Papers.arxiv_2106_02002.sigmaSeq_succ_lt_add_one`,
  `Papers.arxiv_2106_02002.sigmaSeq_one_eq_one_and_lt_self`,
  `Papers.arxiv_2106_02002.nuSeq_add`,
  `Papers.arxiv_2106_02002.bounds_of_sigmaSeq_const_on_segment`,
  `Papers.arxiv_2106_02002.bounds_of_card_image_sigmaSeq_eq_one`:
  monotonicity, unit-step increments, growth below $n$ when $T_1 = 1$, and value-interval bounds
  on constant segments $\sigma_{n-m} = \dots = \sigma_n$.
* `Papers.arxiv_2106_02002.tendsto_step_one_of_step_bounds`,
  `Papers.arxiv_2106_02002.div_lt_add_one_of_two_sigmaSeq_jumps`,
  `Papers.arxiv_2106_02002.sigmaSeq_jump_dichotomy_and_gap_bound`,
  `Papers.arxiv_2106_02002.one_add_inv_pow_mul_lt_of_first_sigmaSeq_jump`,
  `Papers.arxiv_2106_02002.strictMono_sigmaLastIndex`,
  `Papers.arxiv_2106_02002.bounds_of_two_lt_card_image_sigmaSeq`,
  `Papers.arxiv_2106_02002.exists_bounds_of_two_lt_card_image_sigmaSeq`:
  step convergence, jump-gap lower bounds, exponential jump growth, unbounded jump-index API, and
  two-sided bounds when a segment takes more than two values.
* `Papers.arxiv_2106_02002.existsUnique_jump_of_card_image_sigmaSeq_eq_two`,
  `Papers.arxiv_2106_02002.jump_mem_segment_iff`,
  `Papers.arxiv_2106_02002.bounds_of_card_image_sigmaSeq_eq_two`:
  exact jump-index classification and interval bounds when $\sigma_{n-m}, \dots, \sigma_n$ takes
  exactly two values (without requiring the decaying-excess hypothesis).

## Source correspondence

* `main.tex`, Section 5 (``, lines 387–516):
  - `` (lines 395–398): `natCast_le_of_step_bounds`,
    `lt_add_two_mul_sub_one_of_step_bounds`, `shift_one_eq_one_and_step_eq`.
  - Definitions of $\sigma_n$, $\nu_n$, and $d_n$ (lines 402, 430, 454):
    `sigmaSeq`, `nuSeq`, `sigmaFract` and their characterizing APIs.
  - `` (lines 407–409): `sigmaSeq_le_succ`, `monotoneOn_sigmaSeq`.
  - `` (lines 415–418): `sigmaSeq_succ_eq_or_eq_add_one`,
    `sigmaSeq_succ_lt_add_one`.
  - `` (lines 421–427): `sigmaSeq_one_eq_one_and_lt_self`.
  - `` (lines 430–435): `nuSeq_add`, `intCast_nuSeq_add`, `nuSeq_bounds`,
    `nuSeq_bounds_of_step_bounds`.
  - `` (lines 436–443): `card_image_sigmaSeq_eq_one_iff`,
    `bounds_of_sigmaSeq_const_on_segment`, `bounds_of_card_image_sigmaSeq_eq_one`.
  - Step limit (line 452): `tendsto_step_one_of_step_bounds`.
  - Fractional-part inequalities (lines 454–464): `sigmaFract_succ_sub_eq`,
    `sigmaFract_succ_sub_lt_sub`, `sigmaFract_succ_sub_lt`,
    `one_sub_div_lt_sigmaFract_of_succ_eq`, `sigmaFract_succ_lt_div_of_succ_eq`.
  - `` (lines 465–467): `div_lt_add_one_of_two_sigmaSeq_jumps`,
    `sigmaSeq_jump_dichotomy`, `sigmaSeq_jump_dichotomy_and_gap_bound`.
  - `` (lines 470–477): `one_add_inv_pow_mul_lt_of_first_sigmaSeq_jump`.
  - Jump-index sequence $n_i$ (lines 470, 500, 529): `sigmaLastIndex`, `one_le_sigmaLastIndex`,
    `sigmaSeq_sigmaLastIndex`, `sigmaSeq_sigmaLastIndex_add_one`, `strictMono_sigmaLastIndex`,
    `sigmaLastIndex_mul_lt_succ`.
  - `` (lines 480–490): `lt_mul_one_add_of_two_lt_card_image_sigmaSeq`,
    `bounds_of_two_lt_card_image_sigmaSeq`, `exists_bounds_of_two_lt_card_image_sigmaSeq`.
  - `` (lines 501–515):
    `existsUnique_jump_of_card_image_sigmaSeq_eq_two`, `jump_mem_segment_iff`,
    `lower_bound_of_card_image_sigmaSeq_eq_two`,
    `bounds_of_card_image_sigmaSeq_eq_two_of_jump_eq_sub`,
    `bounds_of_card_image_sigmaSeq_eq_two_of_jump_eq_sub_add_one`,
    `bounds_of_card_image_sigmaSeq_eq_two_of_jump_eq_sub_add_two`,
    `bounds_of_card_image_sigmaSeq_eq_two_of_sub_add_three_le_jump`,
    `bounds_of_card_image_sigmaSeq_eq_two`.

## Formalization Notes

All named displays, lemmas, propositions, and corollaries in Section 5 (`main.tex:387–516`) hold
as stated. Three intermediate strict inequalities in proof steps (`n + \sigma_{n+1} < T_{n+1}` on
line 410, `< a/n` on line 458, and `< ra/n` on line 464) admit equality when
$T_{n+1} \in \mathbb{Z}$, $\sigma_{n+1} = \sigma_n$, or $r = 1$ respectively, while the weaker
`≤` step suffices for the ensuing strict conclusions; line 430 contains a typographical slip
`\nu_\ell` for `\nu_n`; and `` lists hypothesis `(s.2)` without using
it (omitted from our formalized signatures).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2106_02002

/-! ### Core definitions and characterizing APIs -/

/-- The positive-integer offset sequence $\sigma_n = \lfloor T_n - n \rfloor + 1$ attached to a
real sequence $T$. When $n \le T_n$, $\sigma_n$ is the unique positive integer satisfying
$n + \sigma_n - 1 \le T_n < n + \sigma_n$. -/
noncomputable def sigmaSeq (T : ℕ → ℝ) (n : ℕ) : ℕ :=
  Nat.floor (T n - (n : ℝ)) + 1

/-- Definitional unfolding of `sigmaSeq`. -/
theorem sigmaSeq_def (T : ℕ → ℝ) (n : ℕ) :
    sigmaSeq T n = Nat.floor (T n - (n : ℝ)) + 1 := by
  rfl

/-- The companion sequence $\nu_n = n + \sigma_n$. -/
noncomputable def nuSeq (T : ℕ → ℝ) (n : ℕ) : ℕ :=
  n + sigmaSeq T n

/-- Definitional unfolding of `nuSeq`. -/
theorem nuSeq_def (T : ℕ → ℝ) (n : ℕ) :
    nuSeq T n = n + sigmaSeq T n := by
  rfl

/-- The fractional part $d_n = T_n - (n + \sigma_n - 1)$ relative to $\sigma_n$. -/
noncomputable def sigmaFract (T : ℕ → ℝ) (n : ℕ) : ℝ :=
  T n - ((n : ℝ) + (sigmaSeq T n : ℝ) - 1)

/-- Definitional unfolding of `sigmaFract`. -/
theorem sigmaFract_def (T : ℕ → ℝ) (n : ℕ) :
    sigmaFract T n = T n - ((n : ℝ) + (sigmaSeq T n : ℝ) - 1) := by
  rfl

/-- The last index $n_i$ where $\sigma_u = \sigma_1 + (i - 1)$ for $i \ge 1$ (and $n_0 = 0$). -/
noncomputable def sigmaLastIndex (T : ℕ → ℝ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else sSup {u : ℕ | 1 ≤ u ∧ sigmaSeq T u = sigmaSeq T 1 + (i - 1)}

/-- Definitional unfolding of `sigmaLastIndex`. -/
theorem sigmaLastIndex_def (T : ℕ → ℝ) (i : ℕ) :
    sigmaLastIndex T i =
      if i = 0 then 0 else sSup {u : ℕ | 1 ≤ u ∧ sigmaSeq T u = sigmaSeq T 1 + (i - 1)} := by
  rfl

/-- At index `0`, `sigmaLastIndex` equals `0`. -/
@[simp, grind =]
theorem sigmaLastIndex_zero (T : ℕ → ℝ) : sigmaLastIndex T 0 = 0 := by
  simp [sigmaLastIndex_def]

/-- For `0 < i`, `sigmaLastIndex T i` is the supremum of indices `u ≥ 1` with
`sigmaSeq T u = sigmaSeq T 1 + (i - 1)`. -/
theorem sigmaLastIndex_of_pos (T : ℕ → ℝ) {i : ℕ} (hi : 0 < i) :
    sigmaLastIndex T i = sSup {u : ℕ | 1 ≤ u ∧ sigmaSeq T u = sigmaSeq T 1 + (i - 1)} := by
  simp [sigmaLastIndex_def, hi.ne']

/-- Every term of `sigmaSeq` is at least `1`. -/
theorem one_le_sigmaSeq (T : ℕ → ℝ) (n : ℕ) : 1 ≤ sigmaSeq T n := by
  rw [sigmaSeq_def]
  omega

/-- When `(n : ℝ) ≤ T n`, `T n` lies in `[n + sigmaSeq T n - 1, n + sigmaSeq T n)`. -/
theorem sigmaSeq_bounds {T : ℕ → ℝ} {n : ℕ} (hTn : (n : ℝ) ≤ T n) :
    (n : ℝ) + (sigmaSeq T n : ℝ) - 1 ≤ T n ∧ T n < (n : ℝ) + (sigmaSeq T n : ℝ) := by
  rw [sigmaSeq_def]
  have h0 : 0 ≤ T n - (n : ℝ) := sub_nonneg.mpr hTn
  have hle : (Nat.floor (T n - (n : ℝ)) : ℝ) ≤ T n - (n : ℝ) := Nat.floor_le h0
  have hlt : T n - (n : ℝ) < (Nat.floor (T n - (n : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
  push_cast
  constructor <;> linarith

/-- When `(n : ℝ) ≤ T n`, `(sigmaSeq T n : ℤ)` is the greatest integer `ℓ` such that
`(n : ℝ) + ((ℓ : ℝ) - 1) ≤ T n`. -/
theorem isGreatest_int_sigmaSeq {T : ℕ → ℝ} {n : ℕ} (hTn : (n : ℝ) ≤ T n) :
    IsGreatest {ℓ : ℤ | (n : ℝ) + ((ℓ : ℝ) - 1) ≤ T n} (sigmaSeq T n : ℤ) := by
  obtain ⟨hle, hlt⟩ := sigmaSeq_bounds hTn
  refine ⟨?_, ?_⟩
  · change (n : ℝ) + (((sigmaSeq T n : ℤ) : ℝ) - 1) ≤ T n
    push_cast
    linarith
  · intro ℓ hℓ
    change (n : ℝ) + ((ℓ : ℝ) - 1) ≤ T n at hℓ
    have hlt' : (ℓ : ℝ) < (((sigmaSeq T n : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hltZ : ℓ < (sigmaSeq T n : ℤ) + 1 := Int.cast_lt.mp hlt'
    omega

/-- When `(n : ℝ) ≤ T n`, `(sigmaSeq T n : ℤ)` is the least integer `ℓ` such that
`T n < (n : ℝ) + (ℓ : ℝ)`. -/
theorem isLeast_int_sigmaSeq {T : ℕ → ℝ} {n : ℕ} (hTn : (n : ℝ) ≤ T n) :
    IsLeast {ℓ : ℤ | T n < (n : ℝ) + (ℓ : ℝ)} (sigmaSeq T n : ℤ) := by
  obtain ⟨hle, hlt⟩ := sigmaSeq_bounds hTn
  refine ⟨?_, ?_⟩
  · change T n < (n : ℝ) + ((sigmaSeq T n : ℤ) : ℝ)
    simpa using hlt
  · intro ℓ hℓ
    change T n < (n : ℝ) + (ℓ : ℝ) at hℓ
    have hlt' : (((sigmaSeq T n : ℤ) - 1 : ℤ) : ℝ) < (ℓ : ℝ) := by
      push_cast
      linarith
    have hltZ : (sigmaSeq T n : ℤ) - 1 < ℓ := Int.cast_lt.mp hlt'
    omega

/-- Characterization of `sigmaSeq T n = m` in `ℕ` when `(n : ℝ) ≤ T n`. -/
theorem sigmaSeq_eq_iff {T : ℕ → ℝ} {n m : ℕ} (hTn : (n : ℝ) ≤ T n) :
    sigmaSeq T n = m ↔
      1 ≤ m ∧ (n : ℝ) + (m : ℝ) - 1 ≤ T n ∧ T n < (n : ℝ) + (m : ℝ) := by
  constructor
  · rintro rfl
    exact ⟨one_le_sigmaSeq T n, sigmaSeq_bounds hTn⟩
  · rintro ⟨_, hle, hlt⟩
    obtain ⟨hsle, hslt⟩ := sigmaSeq_bounds hTn
    have h1 : (sigmaSeq T n : ℝ) < (m : ℝ) + 1 := by linarith
    have h2 : (m : ℝ) < (sigmaSeq T n : ℝ) + 1 := by linarith
    have h1n : sigmaSeq T n < m + 1 := by exact_mod_cast h1
    have h2n : m < sigmaSeq T n + 1 := by exact_mod_cast h2
    omega

/-- Characterization of `(sigmaSeq T n : ℤ) = m` in `ℤ` when `(n : ℝ) ≤ T n`. -/
theorem intCast_sigmaSeq_eq_iff {T : ℕ → ℝ} {n : ℕ} {m : ℤ} (hTn : (n : ℝ) ≤ T n) :
    (sigmaSeq T n : ℤ) = m ↔ (n : ℝ) + (m : ℝ) - 1 ≤ T n ∧ T n < (n : ℝ) + (m : ℝ) := by
  constructor
  · rintro rfl
    obtain ⟨hle, hlt⟩ := sigmaSeq_bounds hTn
    exact ⟨by simpa using hle, by simpa using hlt⟩
  · rintro ⟨hle, hlt⟩
    obtain ⟨hsle, hslt⟩ := sigmaSeq_bounds hTn
    have h1 : ((sigmaSeq T n : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h2 : (m : ℝ) < (((sigmaSeq T n : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h1Z : (sigmaSeq T n : ℤ) < m + 1 := Int.cast_lt.mp h1
    have h2Z : m < (sigmaSeq T n : ℤ) + 1 := Int.cast_lt.mp h2
    omega

/-- When `(n : ℝ) ≤ T n`, `sigmaFract T n` is non-negative. -/
theorem sigmaFract_nonneg {T : ℕ → ℝ} {n : ℕ} (hTn : (n : ℝ) ≤ T n) :
    0 ≤ sigmaFract T n := by
  rw [sigmaFract_def]
  linarith [(sigmaSeq_bounds hTn).1]

/-- When `(n : ℝ) ≤ T n`, `sigmaFract T n` is strictly less than `1`. -/
theorem sigmaFract_lt_one {T : ℕ → ℝ} {n : ℕ} (hTn : (n : ℝ) ≤ T n) :
    sigmaFract T n < 1 := by
  rw [sigmaFract_def]
  linarith [(sigmaSeq_bounds hTn).2]

/-- When `(n : ℝ) ≤ T n`, `T n` lies in `[(nuSeq T n : ℝ) - 1, (nuSeq T n : ℝ))`. -/
theorem nuSeq_bounds {T : ℕ → ℝ} {n : ℕ} (hTn : (n : ℝ) ≤ T n) :
    (nuSeq T n : ℝ) - 1 ≤ T n ∧ T n < (nuSeq T n : ℝ) := by
  rw [nuSeq_def]
  push_cast
  obtain ⟨hle, hlt⟩ := sigmaSeq_bounds hTn
  exact ⟨by linarith, by linarith⟩

/-! ### Linear bounds, monotonicity, and constant segments -/

/-- Lower linear bound $n \le T_n$ for all $n \ge 1$ under $T_1 \ge 1$ and $1 \le T_{k+1} - T_k$. -/
theorem natCast_le_of_step_bounds {T : ℕ → ℝ} (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ≤ T n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h1 | hm
    · have hm0 : m = 0 := by omega
      subst hm0
      simpa using hT1
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hstep := (hs1 m hm1).1
      push_cast
      linarith

/-- Upper linear bound $T_n < T_1 + 2(n - 1)$ for all $n > 1$ under $T_{k+1} - T_k < 2$. -/
theorem lt_add_two_mul_sub_one_of_step_bounds {T : ℕ → ℝ}
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {n : ℕ} (hn : 1 < n) : T n < T 1 + 2 * ((n : ℝ) - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_trichotomy m 1 with hm | rfl | hm
    · omega
    · have hstep := (hs1 1 le_rfl).2
      norm_num
      linarith
    · have hih := ih hm
      have hstep := (hs1 m (by omega)).2
      push_cast
      linarith

/-- Shifting $T$ by $T_1 - 1$ yields a normalized sequence with initial term $1$ and unchanged
step differences. -/
theorem shift_one_eq_one_and_step_eq (T : ℕ → ℝ) :
    (fun k ↦ T k - (T 1 - 1)) 1 = 1 ∧
      ∀ n, (fun k ↦ T k - (T 1 - 1)) (n + 1) - (fun k ↦ T k - (T 1 - 1)) n =
        T (n + 1) - T n :=
  ⟨by ring, fun _ ↦ by ring⟩

/-- Monotonicity step $\sigma_n \le \sigma_{n+1}$ for $n \ge 1$. -/
theorem sigmaSeq_le_succ {T : ℕ → ℝ} (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {n : ℕ} (hn : 1 ≤ n) : sigmaSeq T n ≤ sigmaSeq T (n + 1) := by
  have h1 : (n : ℝ) + (sigmaSeq T n : ℝ) - 1 ≤ T n :=
    (sigmaSeq_bounds (natCast_le_of_step_bounds hT1 hs1 hn)).1
  have h2 : T (n + 1) < ((n + 1 : ℕ) : ℝ) + (sigmaSeq T (n + 1) : ℝ) :=
    (sigmaSeq_bounds (natCast_le_of_step_bounds hT1 hs1 (by omega))).2
  have hstep : 1 ≤ T (n + 1) - T n := (hs1 n hn).1
  have hlt : (sigmaSeq T n : ℝ) < (sigmaSeq T (n + 1) : ℝ) + 1 := by
    push_cast at h2
    linarith
  have hltn : sigmaSeq T n < sigmaSeq T (n + 1) + 1 := by exact_mod_cast hlt
  omega

/-- `sigmaSeq T` is monotone on `Set.Ici 1`. -/
theorem monotoneOn_sigmaSeq {T : ℕ → ℝ} (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2) :
    MonotoneOn (sigmaSeq T) (Set.Ici 1) := by
  intro a ha b _ hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : 1 ≤ a + m := by change 1 ≤ a at ha; omega
    exact (ih hm (by omega)).trans
      (by simpa [Nat.add_assoc] using sigmaSeq_le_succ hT1 hs1 hm)

private theorem sigmaSeq_mono {T : ℕ → ℝ} (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : sigmaSeq T a ≤ sigmaSeq T b :=
  monotoneOn_sigmaSeq hT1 hs1 ha (le_trans ha hab) hab

/-- Unit-step dichotomy $\sigma_{n+1} = \sigma_n$ or $\sigma_{n+1} = \sigma_n + 1$ for $n \ge 1$. -/
theorem sigmaSeq_succ_eq_or_eq_add_one {T : ℕ → ℝ} (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {n : ℕ} (hn : 1 ≤ n) :
    sigmaSeq T (n + 1) = sigmaSeq T n ∨ sigmaSeq T (n + 1) = sigmaSeq T n + 1 := by
  have hle := sigmaSeq_le_succ hT1 hs1 hn
  have h1 : T n < (n : ℝ) + (sigmaSeq T n : ℝ) :=
    (sigmaSeq_bounds (natCast_le_of_step_bounds hT1 hs1 hn)).2
  have h2 : ((n + 1 : ℕ) : ℝ) + (sigmaSeq T (n + 1) : ℝ) - 1 ≤ T (n + 1) :=
    (sigmaSeq_bounds (natCast_le_of_step_bounds hT1 hs1 (by omega))).1
  have hstep : T (n + 1) - T n < 2 := (hs1 n hn).2
  have hlt : (sigmaSeq T (n + 1) : ℝ) < (sigmaSeq T n : ℝ) + 2 := by
    push_cast at h2
    linarith
  have hltn : sigmaSeq T (n + 1) < sigmaSeq T n + 2 := by exact_mod_cast hlt
  omega

/-- Real-threshold step bound: if $\sigma_n < a$, then $\sigma_{n+1} < a + 1$. -/
theorem sigmaSeq_succ_lt_add_one {T : ℕ → ℝ} (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : (sigmaSeq T n : ℝ) < a) :
    (sigmaSeq T (n + 1) : ℝ) < a + 1 := by
  rcases sigmaSeq_succ_eq_or_eq_add_one hT1 hs1 hn with h | h <;> rw [h]
  · linarith
  · push_cast
    linarith

/-- If $T_1 = 1$ and $1 \le T_{k+1} - T_k < 2$, then $\sigma_1 = 1$, $\sigma_2 = 1$, and
$\sigma_n < n$ for all $n > 1$. -/
theorem sigmaSeq_one_eq_one_and_lt_self {T : ℕ → ℝ} (hT1 : T 1 = 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2) :
    sigmaSeq T 1 = 1 ∧ sigmaSeq T 2 = 1 ∧ ∀ n, 1 < n → sigmaSeq T n < n := by
  have hs1_eq : sigmaSeq T 1 = 1 := by
    rw [sigmaSeq_def, hT1]
    simp
  have hT2_le : (2 : ℝ) ≤ T 2 := by
    simpa using natCast_le_of_step_bounds (by linarith) hs1 (n := 2) (by decide)
  have hT2_lt : T 2 < 3 := by
    have h := lt_add_two_mul_sub_one_of_step_bounds hs1 (n := 2) (by decide)
    rw [hT1] at h
    norm_num at h
    exact h
  have hs2 : sigmaSeq T 2 = 1 := by
    rw [sigmaSeq_eq_iff hT2_le]
    norm_num
    exact ⟨hT2_le, hT2_lt⟩
  refine ⟨hs1_eq, hs2, ?_⟩
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_trichotomy m 1 with hm | rfl | hm
    · omega
    · simp [hs2]
    · have hih : (sigmaSeq T m : ℝ) < (m : ℝ) := by exact_mod_cast ih hm
      have hstep := sigmaSeq_succ_lt_add_one (by linarith) hs1 (by omega) hih
      exact_mod_cast hstep

/-- Additive increment formula for `nuSeq` in `ℕ`. -/
theorem nuSeq_add {T : ℕ → ℝ} (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    nuSeq T (n + ℓ) = nuSeq T n + ℓ + (sigmaSeq T (n + ℓ) - sigmaSeq T n) := by
  have hmono := sigmaSeq_mono hT1 hs1 hn (Nat.le_add_right n ℓ)
  rw [nuSeq_def, nuSeq_def]
  omega

/-- Additive increment formula for `nuSeq` cast to `ℤ`. -/
theorem intCast_nuSeq_add (T : ℕ → ℝ) (n ℓ : ℕ) :
    (nuSeq T (n + ℓ) : ℤ) =
      (nuSeq T n : ℤ) + (ℓ : ℤ) + ((sigmaSeq T (n + ℓ) : ℤ) - (sigmaSeq T n : ℤ)) := by
  rw [nuSeq_def, nuSeq_def]
  omega

/-- Bounds `(nuSeq T n : ℝ) - 1 ≤ T n ∧ T n < (nuSeq T n : ℝ)` for `1 ≤ n` under `hT1` and
`hs1`. -/
theorem nuSeq_bounds_of_step_bounds {T : ℕ → ℝ} (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {n : ℕ} (hn : 1 ≤ n) :
    (nuSeq T n : ℝ) - 1 ≤ T n ∧ T n < (nuSeq T n : ℝ) :=
  nuSeq_bounds (natCast_le_of_step_bounds hT1 hs1 hn)

/-- The image of `Finset.Icc (n - m) n` under `sigmaSeq T` has cardinality `1` iff `sigmaSeq T`
takes the constant value `sigmaSeq T n` on the segment. -/
theorem card_image_sigmaSeq_eq_one_iff (T : ℕ → ℝ) (n m : ℕ) :
    ((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 1 ↔
      ∀ k ∈ Finset.Icc (n - m) n, sigmaSeq T k = sigmaSeq T n := by
  have hmem : n ∈ Finset.Icc (n - m) n := Finset.mem_Icc.mpr ⟨Nat.sub_le n m, le_rfl⟩
  constructor
  · intro hcard k hk
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
    have hcn : sigmaSeq T n = c := by
      have : sigmaSeq T n ∈ (Finset.Icc (n - m) n).image (sigmaSeq T) :=
        Finset.mem_image_of_mem _ hmem
      rwa [hc, Finset.mem_singleton] at this
    have hck : sigmaSeq T k = c := by
      have : sigmaSeq T k ∈ (Finset.Icc (n - m) n).image (sigmaSeq T) :=
        Finset.mem_image_of_mem _ hk
      rwa [hc, Finset.mem_singleton] at this
    exact hck.trans hcn.symm
  · intro hconst
    have himg : (Finset.Icc (n - m) n).image (sigmaSeq T) = {sigmaSeq T n} := by
      ext y
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hconst k hk
      · rintro rfl; exact ⟨n, hmem, rfl⟩
    rw [himg, Finset.card_singleton]

private theorem sigmaSeq_bounds_sub_add {T : ℕ → ℝ} (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {n m j : ℕ} (hmn : m ≤ n) (hj : 1 ≤ n - m + j) :
    (n : ℝ) - (m : ℝ) + (j : ℝ) + (sigmaSeq T (n - m + j) : ℝ) - 1 ≤ T (n - m + j) ∧
      T (n - m + j) < (n : ℝ) - (m : ℝ) + (j : ℝ) + (sigmaSeq T (n - m + j) : ℝ) := by
  have hb := sigmaSeq_bounds (natCast_le_of_step_bounds hT1 hs1 hj)
  have hcast : ((n - m + j : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) + (j : ℝ) := by
    push_cast [Nat.cast_sub hmn]
    ring
  rwa [hcast] at hb

/-- When $2 \le m = \sigma_n < n$ and $\sigma$ is constant on $[n - m, n]$, the first three
terms $T_{n-m}, T_{n-m+1}, T_{n-m+2}$ satisfy $n - 1 \le T_{n-m} < n \le T_{n-m+1} < n + 1 \le
T_{n-m+2} < n + 2$. -/
theorem bounds_of_sigmaSeq_const_on_segment {T : ℕ → ℝ} {n m : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hm2 : 2 ≤ m) (hm : m = sigmaSeq T n) (hmn : m < n)
    (hconst : ∀ k ∈ Finset.Icc (n - m) n, sigmaSeq T k = sigmaSeq T n) :
    (n : ℝ) - 1 ≤ T (n - m) ∧ T (n - m) < (n : ℝ) ∧
      (n : ℝ) ≤ T (n - m + 1) ∧ T (n - m + 1) < (n : ℝ) + 1 ∧
      (n : ℝ) + 1 ≤ T (n - m + 2) ∧ T (n - m + 2) < (n : ℝ) + 2 := by
  have hs0 : sigmaSeq T (n - m) = m :=
    (hconst _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le n m⟩)).trans hm.symm
  have hs1_eq : sigmaSeq T (n - m + 1) = m :=
    (hconst _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans hm.symm
  have hs2_eq : sigmaSeq T (n - m + 2) = m :=
    (hconst _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans hm.symm
  have hb0 := sigmaSeq_bounds_sub_add hT1 hs1 (j := 0) hmn.le (by omega)
  have hb1 := sigmaSeq_bounds_sub_add hT1 hs1 (j := 1) hmn.le (by omega)
  have hb2 := sigmaSeq_bounds_sub_add hT1 hs1 (j := 2) hmn.le (by omega)
  simp only [Nat.cast_zero, add_zero] at hb0
  rw [hs0] at hb0
  rw [hs1_eq] at hb1
  rw [hs2_eq] at hb2
  push_cast at hb1 hb2
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Cardinality form of `bounds_of_sigmaSeq_const_on_segment`: when
`((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 1`, the same bounds hold. -/
theorem bounds_of_card_image_sigmaSeq_eq_one {T : ℕ → ℝ} {n m : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hm2 : 2 ≤ m) (hm : m = sigmaSeq T n) (hmn : m < n)
    (hcard : ((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 1) :
    (n : ℝ) - 1 ≤ T (n - m) ∧ T (n - m) < (n : ℝ) ∧
      (n : ℝ) ≤ T (n - m + 1) ∧ T (n - m + 1) < (n : ℝ) + 1 ∧
      (n : ℝ) + 1 ≤ T (n - m + 2) ∧ T (n - m + 2) < (n : ℝ) + 2 :=
  bounds_of_sigmaSeq_const_on_segment hT1 hs1 hm2 hm hmn
    ((card_image_sigmaSeq_eq_one_iff T n m).mp hcard)

/-! ### Step convergence, jump gaps, and exponential jump growth -/

/-- Under $1 \le T_{k+1} - T_k$ and $T_{k+1} - T_k < 1 + a / k$, the step differences converge to
$1$. -/
theorem tendsto_step_one_of_step_bounds {T : ℕ → ℝ} {a : ℝ}
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hs2 : ∀ k, 1 ≤ k → T (k + 1) - T k < 1 + a / (k : ℝ)) :
    Tendsto (fun n ↦ T (n + 1) - T n) atTop (𝓝 1) := by
  have htend : Tendsto (fun n : ℕ ↦ 1 + a / (n : ℝ)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ a / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hs1 n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hs2 n hn).le

/-- Exact identity for the difference `sigmaFract T (n + 1) - sigmaFract T n`. -/
theorem sigmaFract_succ_sub_eq (T : ℕ → ℝ) (n : ℕ) :
    sigmaFract T (n + 1) - sigmaFract T n =
      T (n + 1) - T n - 1 - ((sigmaSeq T (n + 1) : ℝ) - (sigmaSeq T n : ℝ)) := by
  rw [sigmaFract_def, sigmaFract_def]
  push_cast
  ring

/-- Fractional-part step upper bound including the `sigmaSeq` jump. -/
theorem sigmaFract_succ_sub_lt_sub {T : ℕ → ℝ} {a : ℝ}
    (hs2 : ∀ k, 1 ≤ k → T (k + 1) - T k < 1 + a / (k : ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    sigmaFract T (n + 1) - sigmaFract T n <
      a / (n : ℝ) - ((sigmaSeq T (n + 1) : ℝ) - (sigmaSeq T n : ℝ)) := by
  rw [sigmaFract_succ_sub_eq]
  linarith [hs2 n hn]

/-- Fractional-part step upper bound `sigmaFract T (n + 1) - sigmaFract T n < a / n`. -/
theorem sigmaFract_succ_sub_lt {T : ℕ → ℝ} {a : ℝ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hs2 : ∀ k, 1 ≤ k → T (k + 1) - T k < 1 + a / (k : ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    sigmaFract T (n + 1) - sigmaFract T n < a / (n : ℝ) := by
  have hle : (sigmaSeq T n : ℝ) ≤ (sigmaSeq T (n + 1) : ℝ) := by
    exact_mod_cast sigmaSeq_le_succ hT1 hs1 hn
  linarith [sigmaFract_succ_sub_lt_sub hs2 hn]

/-- At a jump $\sigma_{n+1} = \sigma_n + 1$, the preceding fractional part satisfies
$1 - a / n < d_n$. -/
theorem one_sub_div_lt_sigmaFract_of_succ_eq {T : ℕ → ℝ} {a : ℝ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hs2 : ∀ k, 1 ≤ k → T (k + 1) - T k < 1 + a / (k : ℝ))
    {n : ℕ} (hn : 1 ≤ n) (hjump : sigmaSeq T (n + 1) = sigmaSeq T n + 1) :
    1 - a / (n : ℝ) < sigmaFract T n := by
  have h0 : 0 ≤ sigmaFract T (n + 1) :=
    sigmaFract_nonneg (natCast_le_of_step_bounds hT1 hs1 (by omega))
  have hlt := sigmaFract_succ_sub_lt_sub hs2 hn
  rw [hjump] at hlt
  push_cast at hlt
  linarith

/-- At a jump $\sigma_{n+1} = \sigma_n + 1$, the new fractional part satisfies $d_{n+1} < a / n$. -/
theorem sigmaFract_succ_lt_div_of_succ_eq {T : ℕ → ℝ} {a : ℝ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hs2 : ∀ k, 1 ≤ k → T (k + 1) - T k < 1 + a / (k : ℝ))
    {n : ℕ} (hn : 1 ≤ n) (hjump : sigmaSeq T (n + 1) = sigmaSeq T n + 1) :
    sigmaFract T (n + 1) < a / (n : ℝ) := by
  have h1 : sigmaFract T n < 1 := sigmaFract_lt_one (natCast_le_of_step_bounds hT1 hs1 hn)
  have hlt := sigmaFract_succ_sub_lt_sub hs2 hn
  rw [hjump] at hlt
  push_cast at hlt
  linarith

/-- Gap lower bound between any two jumps of `sigmaSeq`: if $\sigma_{n+1} = \sigma_n + 1$ and
$\sigma_{n+r+1} = \sigma_{n+r} + 1$ ($r \ge 1$), then $n / a < r + 1$. -/
theorem div_lt_add_one_of_two_sigmaSeq_jumps {T : ℕ → ℝ} {a : ℝ} {n r : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (ha : 0 < a)
    (hs2 : ∀ k, 1 ≤ k → T (k + 1) - T k < 1 + a / (k : ℝ))
    (hn : 1 ≤ n) (hjump : sigmaSeq T (n + 1) = sigmaSeq T n + 1)
    (hr : 1 ≤ r) (hjump2 : sigmaSeq T (n + r + 1) = sigmaSeq T (n + r) + 1) :
    (n : ℝ) / a < (r : ℝ) + 1 := by
  have hdn1 : sigmaFract T (n + 1) < a / (n : ℝ) :=
    sigmaFract_succ_lt_div_of_succ_eq hT1 hs1 hs2 hn hjump
  have hdnr : ∀ m, 1 ≤ m → sigmaFract T (n + m) < (m : ℝ) * a / (n : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hm with hk0 | hk1
      · have : k = 0 := by omega
        subst this
        simpa using hdn1
      · have hk : 1 ≤ k := by omega
        have hih := ih hk
        have hstep : sigmaFract T (n + k + 1) - sigmaFract T (n + k) <
            a / ((n + k : ℕ) : ℝ) :=
          sigmaFract_succ_sub_lt hT1 hs1 hs2 (by omega)
        have hle_div : a / ((n + k : ℕ) : ℝ) ≤ a / (n : ℝ) := by
          apply div_le_div_of_nonneg_left ha.le (by positivity)
          exact_mod_cast Nat.le_add_right n k
        have h_eq_div : ((k + 1 : ℕ) : ℝ) * a / (n : ℝ) = (k : ℝ) * a / (n : ℝ) + a / (n : ℝ) := by
          push_cast
          ring
        have heq : n + (k + 1) = n + k + 1 := by omega
        rw [heq, h_eq_div]
        linarith
  have h_upper := hdnr r hr
  have h_lower := one_sub_div_lt_sigmaFract_of_succ_eq hT1 hs1 hs2 (by omega) hjump2
  have h_comb : 1 - a / ((n : ℝ) + (r : ℝ)) < (r : ℝ) * a / (n : ℝ) := by
    push_cast at h_lower
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnr_pos : (0 : ℝ) < (n : ℝ) + (r : ℝ) := by positivity
  have h_clear : ((n : ℝ) + (r : ℝ)) * ((n : ℝ) - (r : ℝ) * a) < a * (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right h_comb (mul_pos hn_pos hnr_pos)
    have hL : (1 - a / ((n : ℝ) + (r : ℝ))) * ((n : ℝ) * ((n : ℝ) + (r : ℝ))) =
        ((n : ℝ) + (r : ℝ)) * (n : ℝ) - a * (n : ℝ) := by field_simp
    have hR : (r : ℝ) * a / (n : ℝ) * ((n : ℝ) * ((n : ℝ) + (r : ℝ))) =
        ((n : ℝ) + (r : ℝ)) * ((r : ℝ) * a) := by field_simp
    rw [hL, hR] at hmul
    linarith
  by_contra hnot
  have ha_le : a ≤ (n : ℝ) - (r : ℝ) * a := by
    have hmul := (le_div_iff₀ ha).mp (le_of_not_gt hnot)
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have h1 : a * (n : ℝ) < ((n : ℝ) + (r : ℝ)) * a := by nlinarith
  have h2 : ((n : ℝ) + (r : ℝ)) * a ≤ ((n : ℝ) + (r : ℝ)) * ((n : ℝ) - (r : ℝ) * a) :=
    mul_le_mul_of_nonneg_left ha_le hnr_pos.le
  linarith

/-- Either `sigmaSeq` stays constant from `n + 1` onwards or hits a jump after a finite
plateau. -/
theorem sigmaSeq_jump_dichotomy {T : ℕ → ℝ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {n : ℕ} :
    (∀ r, 1 ≤ r → sigmaSeq T (n + 1) = sigmaSeq T (n + r)) ∨
      (∃ r, 1 ≤ r ∧ (∀ j, 1 ≤ j → j ≤ r → sigmaSeq T (n + j) = sigmaSeq T (n + 1)) ∧
        sigmaSeq T (n + r + 1) = sigmaSeq T (n + r) + 1) := by
  classical
  by_cases hconst : ∀ r, 1 ≤ r → sigmaSeq T (n + 1) = sigmaSeq T (n + r)
  · exact Or.inl hconst
  · right
    push Not at hconst
    let P : ℕ → Prop := fun r ↦ 1 ≤ r ∧ sigmaSeq T (n + 1) ≠ sigmaSeq T (n + r)
    have hEx : ∃ r, P r := hconst
    let r₀ : ℕ := Nat.find hEx
    have hr₀ : P r₀ := Nat.find_spec hEx
    have hr₀_gt1 : 1 < r₀ := by
      rcases eq_or_lt_of_le hr₀.1 with h1 | hlt
      · exfalso; exact hr₀.2 (by rw [← h1])
      · exact hlt
    refine ⟨r₀ - 1, by omega, ?_, ?_⟩
    · intro j hj1 hjr
      have hnot := Nat.find_min hEx (Nat.lt_of_le_of_lt hjr (Nat.sub_lt (by omega) Nat.one_pos))
      by_contra hne
      exact hnot ⟨hj1, Ne.symm hne⟩
    · have hprev : sigmaSeq T (n + (r₀ - 1)) = sigmaSeq T (n + 1) := by
        have hnot := Nat.find_min hEx (Nat.sub_lt (by omega) Nat.one_pos)
        by_contra hne
        exact hnot ⟨by omega, Ne.symm hne⟩
      have heq_idx : n + (r₀ - 1) + 1 = n + r₀ := by omega
      rcases sigmaSeq_succ_eq_or_eq_add_one hT1 hs1 (n := n + (r₀ - 1)) (by omega) with h_eq | h_add
      · exfalso; exact hr₀.2 (by rw [← heq_idx, h_eq, hprev])
      · exact h_add

/-- Combined dichotomy and gap bound after a jump $\sigma_{n+1} = \sigma_n + 1$. -/
theorem sigmaSeq_jump_dichotomy_and_gap_bound {T : ℕ → ℝ} {a : ℝ} {n : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (ha : 0 < a)
    (hs2 : ∀ k, 1 ≤ k → T (k + 1) - T k < 1 + a / (k : ℝ))
    (hn : 1 ≤ n) (hjump : sigmaSeq T (n + 1) = sigmaSeq T n + 1) :
    ((∀ r, 1 ≤ r → sigmaSeq T (n + 1) = sigmaSeq T (n + r)) ∨
      (∃ r, 1 ≤ r ∧ (∀ j, 1 ≤ j → j ≤ r → sigmaSeq T (n + j) = sigmaSeq T (n + 1)) ∧
        sigmaSeq T (n + r + 1) = sigmaSeq T (n + r) + 1)) ∧
      (∀ r, 1 ≤ r → sigmaSeq T (n + r + 1) = sigmaSeq T (n + r) + 1 →
        (n : ℝ) / a < (r : ℝ) + 1) :=
  ⟨sigmaSeq_jump_dichotomy hT1 hs1,
    fun _ hr hjump2 ↦ div_lt_add_one_of_two_sigmaSeq_jumps hT1 hs1 ha hs2 hn hjump hr hjump2⟩

private theorem exists_sigmaSeq_eq_of_le {T : ℕ → ℝ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {a₀ b₀ v : ℕ} (ha₀ : 1 ≤ a₀) (hab : a₀ ≤ b₀)
    (hva : sigmaSeq T a₀ ≤ v) (hvb : v ≤ sigmaSeq T b₀) :
    ∃ u, a₀ ≤ u ∧ u ≤ b₀ ∧ sigmaSeq T u = v := by
  induction b₀ with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hvb with rfl | hlt
    · exact ⟨b + 1, hab, le_rfl, rfl⟩
    · have hab' : a₀ ≤ b := by
        rcases eq_or_lt_of_le hab with h | h
        · subst h; omega
        · omega
      have hstep := sigmaSeq_succ_eq_or_eq_add_one hT1 hs1 (le_trans ha₀ hab')
      have hvb' : v ≤ sigmaSeq T b := by rcases hstep with h | h <;> omega
      obtain ⟨u, hua, hub, hu⟩ := ih hab' hvb'
      exact ⟨u, hua, by omega, hu⟩

private theorem sigmaLastIndex_spec_of_le {T : ℕ → ℝ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {i w : ℕ} (hi : 1 ≤ i) (hw : 1 ≤ w) (hwi : sigmaSeq T 1 + i ≤ sigmaSeq T w) :
    1 ≤ sigmaLastIndex T i ∧
      sigmaLastIndex T i < w ∧
      sigmaSeq T (sigmaLastIndex T i) = sigmaSeq T 1 + (i - 1) ∧
      sigmaSeq T (sigmaLastIndex T i + 1) = sigmaSeq T (sigmaLastIndex T i) + 1 := by
  let S : Set ℕ := {u : ℕ | 1 ≤ u ∧ sigmaSeq T u = sigmaSeq T 1 + (i - 1)}
  have hne : S.Nonempty := by
    obtain ⟨u, hu1, _, hu⟩ := exists_sigmaSeq_eq_of_le (v := sigmaSeq T 1 + (i - 1)) hT1 hs1
      le_rfl hw (Nat.le_add_right _ _) (by omega)
    exact ⟨u, hu1, hu⟩
  have hbdd : BddAbove S := by
    refine ⟨w, fun u hu ↦ ?_⟩
    rcases hu with ⟨hu1, hu2⟩
    by_contra hgt
    have hmono := sigmaSeq_mono hT1 hs1 hw (Nat.le_of_not_le hgt)
    omega
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  rcases hmem with ⟨hm1, hm2⟩
  have hltw : sSup S < w := by
    by_contra hnot
    have hmono := sigmaSeq_mono hT1 hs1 hw (not_lt.mp hnot)
    omega
  have hnext_ne : sigmaSeq T (sSup S + 1) ≠ sigmaSeq T (sSup S) := by
    intro heq
    have hmem1 : sSup S + 1 ∈ S := ⟨by omega, by dsimp only [S]; rw [heq, hm2]⟩
    have hle : sSup S + 1 ≤ sSup S := le_csSup hbdd hmem1
    omega
  have hjump : sigmaSeq T (sSup S + 1) = sigmaSeq T (sSup S) + 1 := by
    rcases sigmaSeq_succ_eq_or_eq_add_one hT1 hs1 hm1 with h | h
    · exact absurd h hnext_ne
    · exact h
  rw [sigmaLastIndex_of_pos T hi]
  exact ⟨hm1, hltw, hm2, hjump⟩

private theorem sigmaLastIndex_one_eq_of_jump {T : ℕ → ℝ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    {n₁ : ℕ} (hn1 : 1 ≤ n₁) (hsig1 : sigmaSeq T n₁ = sigmaSeq T 1)
    (hjump1 : sigmaSeq T (n₁ + 1) = sigmaSeq T 1 + 1) :
    sigmaLastIndex T 1 = n₁ := by
  let S : Set ℕ := {u : ℕ | 1 ≤ u ∧ sigmaSeq T u = sigmaSeq T 1 + (1 - 1)}
  have hmem : n₁ ∈ S := ⟨hn1, by simpa using hsig1⟩
  have hbdd : BddAbove S := by
    refine ⟨n₁, fun u ⟨hu1, hu2⟩ ↦ ?_⟩
    by_contra hgt
    have hle : n₁ + 1 ≤ u := Nat.succ_le_of_lt (not_le.mp hgt)
    have hmono := sigmaSeq_mono hT1 hs1 (by omega : 1 ≤ n₁ + 1) hle
    omega
  rw [sigmaLastIndex_of_pos T Nat.one_pos]
  exact le_antisymm (csSup_le ⟨n₁, hmem⟩ fun u ⟨hu1, hu2⟩ ↦ by
    by_contra hgt
    have hle : n₁ + 1 ≤ u := Nat.succ_le_of_lt (not_le.mp hgt)
    have hmono := sigmaSeq_mono hT1 hs1 (by omega : 1 ≤ n₁ + 1) hle
    omega) (le_csSup hbdd hmem)

/-- Exponential lower bound on $n$ in terms of $\sigma_n - \sigma_1$ after the first jump
$\sigma_{n_1} = \sigma_1$, $\sigma_{n_1+1} = \sigma_1 + 1$. -/
theorem one_add_inv_pow_mul_lt_of_first_sigmaSeq_jump {T : ℕ → ℝ} {a : ℝ} {n₁ n : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (ha : 0 < a)
    (hs2 : ∀ k, 1 ≤ k → T (k + 1) - T k < 1 + a / (k : ℝ))
    (hn1 : 1 ≤ n₁) (hsig1 : sigmaSeq T n₁ = sigmaSeq T 1)
    (hjump1 : sigmaSeq T (n₁ + 1) = sigmaSeq T 1 + 1) (hn : n₁ < n) :
    (1 + 1 / a) ^ (sigmaSeq T n - sigmaSeq T 1 - 1) * ((n₁ : ℝ) - a) + a < (n : ℝ) := by
  have hn_ge1 : 1 ≤ n := by omega
  have hmono_next := sigmaSeq_mono hT1 hs1 (by omega : 1 ≤ n₁ + 1) hn
  let ℓ : ℕ := sigmaSeq T n - sigmaSeq T 1
  have hℓ1 : 1 ≤ ℓ := by dsimp [ℓ]; rw [hjump1] at hmono_next; omega
  have h_ind : ∀ i, 1 ≤ i → i ≤ ℓ →
      (1 + 1 / a) ^ (i - 1) * ((n₁ : ℝ) - a) + a ≤ (sigmaLastIndex T i : ℝ) := by
    intro i hi hiℓ
    induction i with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hi with hk0 | hk1
      · have : k = 0 := by omega
        subst this
        rw [sigmaLastIndex_one_eq_of_jump hT1 hs1 hn1 hsig1 hjump1]
        simp
      · have hk : 1 ≤ k := by omega
        have hih := ih hk (by omega)
        have hwi : sigmaSeq T 1 + k ≤ sigmaSeq T n := by dsimp [ℓ] at hiℓ; omega
        have hwi1 : sigmaSeq T 1 + (k + 1) ≤ sigmaSeq T n := by dsimp [ℓ] at hiℓ; omega
        have hk_spec := sigmaLastIndex_spec_of_le hT1 hs1 hk hn_ge1 hwi
        have hsucc_spec := sigmaLastIndex_spec_of_le hT1 hs1 hi hn_ge1 hwi1
        have hle_idx : sigmaLastIndex T k + 1 ≤ sigmaLastIndex T (k + 1) := by
          let Snext : Set ℕ := {u : ℕ | 1 ≤ u ∧ sigmaSeq T u = sigmaSeq T 1 + (k + 1 - 1)}
          have hmem : sigmaLastIndex T k + 1 ∈ Snext :=
            ⟨by omega, by rw [hk_spec.2.2.2, hk_spec.2.2.1]; omega⟩
          have hbdd : BddAbove Snext := by
            refine ⟨n, fun u ⟨hu1, hu2⟩ ↦ ?_⟩
            by_contra hgt
            have hmono := sigmaSeq_mono hT1 hs1 hn_ge1 (Nat.le_of_not_le hgt)
            omega
          rw [sigmaLastIndex_of_pos T hi]
          exact le_csSup hbdd hmem
        let r : ℕ := sigmaLastIndex T (k + 1) - sigmaLastIndex T k
        have hr_eq : sigmaLastIndex T k + r = sigmaLastIndex T (k + 1) := by omega
        have hgap := div_lt_add_one_of_two_sigmaSeq_jumps hT1 hs1 ha hs2 hk_spec.1 hk_spec.2.2.2
          (by omega : 1 ≤ r) (by simpa [hr_eq] using hsucc_spec.2.2.2)
        have hgap' : (sigmaLastIndex T k : ℝ) * (1 + 1 / a) - 1 <
            (sigmaLastIndex T (k + 1) : ℝ) := by
          have hr_cast : (r : ℝ) = (sigmaLastIndex T (k + 1) : ℝ) - (sigmaLastIndex T k : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          rw [hr_cast] at hgap
          have hmul : (sigmaLastIndex T k : ℝ) / a = (sigmaLastIndex T k : ℝ) * (1 / a) := by ring
          linarith
        have hstep_pos : 0 < 1 + 1 / a := by positivity
        have h_eq_alg : (1 + 1 / a) * ((sigmaLastIndex T k : ℝ) - a) + a =
            (sigmaLastIndex T k : ℝ) * (1 + 1 / a) - 1 := by
          field_simp
          ring
        have hpow : (1 + 1 / a) ^ k = (1 + 1 / a) * (1 + 1 / a) ^ (k - 1) := by
          cases k with
          | zero => omega
          | succ k' => simp [pow_succ']
        have h_mono_step : (1 + 1 / a) ^ k * ((n₁ : ℝ) - a) + a ≤
            (1 + 1 / a) * ((sigmaLastIndex T k : ℝ) - a) + a := by
          have hmul := mul_le_mul_of_nonneg_left (by linarith :
            (1 + 1 / a) ^ (k - 1) * ((n₁ : ℝ) - a) ≤ (sigmaLastIndex T k : ℝ) - a) hstep_pos.le
          rw [hpow, mul_assoc]
          linarith
        have hk_sub : k + 1 - 1 = k := by omega
        rw [hk_sub]
        linarith
  have hwi_ell : sigmaSeq T 1 + ℓ ≤ sigmaSeq T n := by dsimp [ℓ]; omega
  have hℓ_spec := sigmaLastIndex_spec_of_le hT1 hs1 hℓ1 hn_ge1 hwi_ell
  have h_le := h_ind ℓ hℓ1 le_rfl
  have h_lt : (sigmaLastIndex T ℓ : ℝ) < (n : ℝ) := by exact_mod_cast hℓ_spec.2.1
  change (1 + 1 / a) ^ (ℓ - 1) * ((n₁ : ℝ) - a) + a < (n : ℝ)
  linarith

/-- Under unboundedness of `sigmaSeq T`, `1 ≤ sigmaLastIndex T i` for all `i ≥ 1`. -/
theorem one_le_sigmaLastIndex {T : ℕ → ℝ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hub : ∀ M, ∃ u, 1 ≤ u ∧ M ≤ sigmaSeq T u)
    {i : ℕ} (hi : 1 ≤ i) : 1 ≤ sigmaLastIndex T i := by
  obtain ⟨w, hw, hwi⟩ := hub (sigmaSeq T 1 + i)
  exact (sigmaLastIndex_spec_of_le hT1 hs1 hi hw hwi).1

/-- Under unboundedness of `sigmaSeq T`, `sigmaSeq T (sigmaLastIndex T i) = sigmaSeq T 1 + (i - 1)`
for all `i ≥ 1`. -/
theorem sigmaSeq_sigmaLastIndex {T : ℕ → ℝ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hub : ∀ M, ∃ u, 1 ≤ u ∧ M ≤ sigmaSeq T u)
    {i : ℕ} (hi : 1 ≤ i) :
    sigmaSeq T (sigmaLastIndex T i) = sigmaSeq T 1 + (i - 1) := by
  obtain ⟨w, hw, hwi⟩ := hub (sigmaSeq T 1 + i)
  exact (sigmaLastIndex_spec_of_le hT1 hs1 hi hw hwi).2.2.1

/-- Under unboundedness of `sigmaSeq T`, every `sigmaLastIndex T i` (`i ≥ 1`) is a jump point:
`sigmaSeq T (sigmaLastIndex T i + 1) = sigmaSeq T (sigmaLastIndex T i) + 1`. -/
theorem sigmaSeq_sigmaLastIndex_add_one {T : ℕ → ℝ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hub : ∀ M, ∃ u, 1 ≤ u ∧ M ≤ sigmaSeq T u)
    {i : ℕ} (hi : 1 ≤ i) :
    sigmaSeq T (sigmaLastIndex T i + 1) = sigmaSeq T (sigmaLastIndex T i) + 1 := by
  obtain ⟨w, hw, hwi⟩ := hub (sigmaSeq T 1 + i)
  exact (sigmaLastIndex_spec_of_le hT1 hs1 hi hw hwi).2.2.2

/-- Under unboundedness of `sigmaSeq T`, `sigmaLastIndex T` is strictly increasing on `ℕ`. -/
theorem strictMono_sigmaLastIndex {T : ℕ → ℝ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hub : ∀ M, ∃ u, 1 ≤ u ∧ M ≤ sigmaSeq T u) :
    StrictMono (sigmaLastIndex T) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  cases k with
  | zero =>
    rw [sigmaLastIndex_zero]
    exact one_le_sigmaLastIndex hT1 hs1 hub le_rfl
  | succ m =>
    have hm : 1 ≤ m + 1 := by omega
    have h1 := one_le_sigmaLastIndex hT1 hs1 hub hm
    have hs := sigmaSeq_sigmaLastIndex hT1 hs1 hub hm
    have hj := sigmaSeq_sigmaLastIndex_add_one hT1 hs1 hub hm
    obtain ⟨w, hw, hwi⟩ := hub (sigmaSeq T 1 + (m + 2))
    let Snext : Set ℕ := {u : ℕ | 1 ≤ u ∧ sigmaSeq T u = sigmaSeq T 1 + (m + 2 - 1)}
    have hmem : sigmaLastIndex T (m + 1) + 1 ∈ Snext :=
      ⟨by omega, by rw [hj, hs]; omega⟩
    have hbdd : BddAbove Snext := by
      refine ⟨w, fun u ⟨hu1, hu2⟩ ↦ ?_⟩
      by_contra hgt
      have hmono := sigmaSeq_mono hT1 hs1 hw (Nat.le_of_not_le hgt)
      omega
    rw [sigmaLastIndex_of_pos T (by omega : 0 < m + 2)]
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub]
    have hle : sigmaLastIndex T (m + 1) + 1 ≤ sSup Snext := le_csSup hbdd hmem
    dsimp [Snext] at hle
    omega

/-- Under `(s.2)` and unboundedness, `(sigmaLastIndex T i : ℝ) * (1 + 1 / a) - 1 <
(sigmaLastIndex T (i + 1) : ℝ)` for every `i ≥ 1`. -/
theorem sigmaLastIndex_mul_lt_succ {T : ℕ → ℝ} {a : ℝ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hub : ∀ M, ∃ u, 1 ≤ u ∧ M ≤ sigmaSeq T u)
    (ha : 0 < a)
    (hs2 : ∀ k, 1 ≤ k → T (k + 1) - T k < 1 + a / (k : ℝ))
    {i : ℕ} (hi : 1 ≤ i) :
    (sigmaLastIndex T i : ℝ) * (1 + 1 / a) - 1 < (sigmaLastIndex T (i + 1) : ℝ) := by
  have h1 := one_le_sigmaLastIndex hT1 hs1 hub hi
  have hj1 := sigmaSeq_sigmaLastIndex_add_one hT1 hs1 hub hi
  have hj2 := sigmaSeq_sigmaLastIndex_add_one hT1 hs1 hub (by omega : 1 ≤ i + 1)
  have hlt := strictMono_sigmaLastIndex hT1 hs1 hub (by omega : i < i + 1)
  let r : ℕ := sigmaLastIndex T (i + 1) - sigmaLastIndex T i
  have hr_eq : sigmaLastIndex T i + r = sigmaLastIndex T (i + 1) := by omega
  have hgap := div_lt_add_one_of_two_sigmaSeq_jumps hT1 hs1 ha hs2 h1 hj1 (by omega : 1 ≤ r)
    (by simpa [hr_eq] using hj2)
  have hr_cast : (r : ℝ) = (sigmaLastIndex T (i + 1) : ℝ) - (sigmaLastIndex T i : ℝ) := by
    rw [Nat.cast_sub hlt.le]
  rw [hr_cast] at hgap
  have hmul : (sigmaLastIndex T i : ℝ) / a = (sigmaLastIndex T i : ℝ) * (1 / a) := by ring
  linarith

private theorem two_add_le_of_two_lt_card_image {T : ℕ → ℝ} {n m : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hmn : m < n) (hcard : 2 < ((Finset.Icc (n - m) n).image (sigmaSeq T)).card) :
    sigmaSeq T (n - m) + 2 ≤ sigmaSeq T n := by
  have hnm1 : 1 ≤ n - m := by omega
  have himg_sub : (Finset.Icc (n - m) n).image (sigmaSeq T) ⊆
      Finset.Icc (sigmaSeq T (n - m)) (sigmaSeq T n) := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk ⊢
    exact ⟨sigmaSeq_mono hT1 hs1 hnm1 hk.1, sigmaSeq_mono hT1 hs1 (le_trans hnm1 hk.1) hk.2⟩
  have hcard_le := Finset.card_le_card himg_sub
  rw [Nat.card_Icc] at hcard_le
  have hmono := sigmaSeq_mono hT1 hs1 hnm1 (Nat.sub_le n m)
  omega

/-- Upper bound `n < m * (1 + a)` when the segment `sigmaSeq T (n - m), ..., sigmaSeq T n` takes
more than two values. -/
theorem lt_mul_one_add_of_two_lt_card_image_sigmaSeq {T : ℕ → ℝ} {a : ℝ} {n m : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (ha : 0 < a)
    (hs2 : ∀ k, 1 ≤ k → T (k + 1) - T k < 1 + a / (k : ℝ))
    (hmn : m < n)
    (hcard : 2 < ((Finset.Icc (n - m) n).image (sigmaSeq T)).card) :
    (n : ℝ) < (m : ℝ) * (1 + a) := by
  have hnm1 : 1 ≤ n - m := by omega
  have hdiff2 := two_add_le_of_two_lt_card_image hT1 hs1 hmn hcard
  let P1 : ℕ → Prop := fun k ↦ n - m ≤ k ∧ k ≤ n ∧ sigmaSeq T (n - m) + 1 ≤ sigmaSeq T k
  have hEx1 : ∃ k, P1 k := ⟨n, Nat.sub_le n m, le_rfl, by omega⟩
  let k1 : ℕ := Nat.find hEx1
  have hk1 : P1 k1 := Nat.find_spec hEx1
  have hk1_gt : n - m < k1 := by
    rcases eq_or_lt_of_le hk1.1 with h | h
    · exfalso; have := hk1.2.2; rw [← h] at this; omega
    · exact h
  let m1 : ℕ := k1 - 1
  have hm1_ge : n - m ≤ m1 := by omega
  have hm1_lt : m1 < n := by omega
  have hm1_lt_k1 : m1 < k1 := Nat.sub_lt (by omega) Nat.one_pos
  have hm1_eq : sigmaSeq T m1 = sigmaSeq T (n - m) := by
    have hnot := Nat.find_min hEx1 hm1_lt_k1
    have hle := sigmaSeq_mono hT1 hs1 hnm1 hm1_ge
    by_contra hne; exact hnot ⟨hm1_ge, hm1_lt.le, by omega⟩
  have hm1_jump : sigmaSeq T (m1 + 1) = sigmaSeq T m1 + 1 := by
    have heq : m1 + 1 = k1 := by omega
    rcases sigmaSeq_succ_eq_or_eq_add_one hT1 hs1 (n := m1) (by omega) with h | h
    · exfalso; have := hk1.2.2; rw [← heq, h, hm1_eq] at this; omega
    · exact h
  let P2 : ℕ → Prop := fun k ↦ m1 + 1 ≤ k ∧ k ≤ n ∧ sigmaSeq T (n - m) + 2 ≤ sigmaSeq T k
  have hEx2 : ∃ k, P2 k := ⟨n, by omega, le_rfl, hdiff2⟩
  let k2 : ℕ := Nat.find hEx2
  have hk2 : P2 k2 := Nat.find_spec hEx2
  have hk2_gt : m1 + 1 < k2 := by
    rcases eq_or_lt_of_le hk2.1 with h | h
    · exfalso; have := hk2.2.2; rw [← h, hm1_jump, hm1_eq] at this; omega
    · exact h
  let m2 : ℕ := k2 - 1
  have hm2_ge : m1 + 1 ≤ m2 := by omega
  have hm2_lt : m2 < n := by omega
  have hm2_lt_k2 : m2 < k2 := Nat.sub_lt (by omega) Nat.one_pos
  have hm2_eq : sigmaSeq T m2 = sigmaSeq T (n - m) + 1 := by
    have hnot := Nat.find_min hEx2 hm2_lt_k2
    have hle := sigmaSeq_mono hT1 hs1 (by omega : 1 ≤ m1 + 1) hm2_ge
    rw [hm1_jump, hm1_eq] at hle
    by_contra hne; exact hnot ⟨hm2_ge, hm2_lt.le, by omega⟩
  have hm2_jump : sigmaSeq T (m2 + 1) = sigmaSeq T m2 + 1 := by
    have heq : m2 + 1 = k2 := by omega
    rcases sigmaSeq_succ_eq_or_eq_add_one hT1 hs1 (n := m2) (by omega) with h | h
    · exfalso; have := hk2.2.2; rw [← heq, h, hm2_eq] at this; omega
    · exact h
  let r : ℕ := m2 - m1
  have hr_eq : m1 + r = m2 := by omega
  have hgap := div_lt_add_one_of_two_sigmaSeq_jumps hT1 hs1 ha hs2 (n := m1) (r := r) (by omega)
    hm1_jump (by omega : 1 ≤ r) (by simpa [hr_eq] using hm2_jump)
  have hr_cast : (r : ℝ) = (m2 : ℝ) - (m1 : ℝ) := by rw [Nat.cast_sub (by omega)]
  rw [hr_cast] at hgap
  have hm1_le_cast : ((n : ℝ) - (m : ℝ)) ≤ (m1 : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hm1_ge
    rwa [Nat.cast_sub hmn.le] at this
  have hm2_le_cast : (m2 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm2_lt
  have hpos_step : 0 < 1 + 1 / a := by positivity
  have hlt1 : (m1 : ℝ) * (1 + 1 / a) < (m2 : ℝ) + 1 := by
    have hmul : (m1 : ℝ) / a = (m1 : ℝ) * (1 / a) := by ring
    linarith
  have hlt2 : ((n : ℝ) - (m : ℝ)) * (1 + 1 / a) < (n : ℝ) := by
    have hle1 := mul_le_mul_of_nonneg_right hm1_le_cast hpos_step.le
    linarith
  have hmul_a := mul_lt_mul_of_pos_right hlt2 ha
  have hL : ((n : ℝ) - (m : ℝ)) * (1 + 1 / a) * a = ((n : ℝ) - (m : ℝ)) * (a + 1) := by
    field_simp
  rw [hL] at hmul_a
  linarith

/-- Two-sided bounds on `n` when the segment `sigmaSeq T (n - m), ..., sigmaSeq T n` takes more
than two values, given a first jump index `n₁`. -/
theorem bounds_of_two_lt_card_image_sigmaSeq {T : ℕ → ℝ} {a : ℝ} {n₁ n m : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (ha : 0 < a)
    (hs2 : ∀ k, 1 ≤ k → T (k + 1) - T k < 1 + a / (k : ℝ))
    (hn1 : 1 ≤ n₁) (hsig1 : sigmaSeq T n₁ = sigmaSeq T 1)
    (hjump1 : sigmaSeq T (n₁ + 1) = sigmaSeq T 1 + 1)
    (hm2 : 2 ≤ m) (hm : m = sigmaSeq T n) (hmn : m < n)
    (hcard : 2 < ((Finset.Icc (n - m) n).image (sigmaSeq T)).card) :
    (1 + 1 / a) ^ (m - sigmaSeq T 1 - 1) * ((n₁ : ℝ) - a) + a < (n : ℝ) ∧
      (n : ℝ) < (m : ℝ) * (1 + a) := by
  have hn_ge1 : 1 ≤ n := Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 2) hm2) hmn.le
  have hnm1 : 1 ≤ n - m := by omega
  have hdiff2 := two_add_le_of_two_lt_card_image hT1 hs1 hmn hcard
  have hmono_start := sigmaSeq_mono hT1 hs1 le_rfl hnm1
  have hn1_lt : n₁ < n := by
    by_contra hnot
    have hle : n ≤ n₁ + 1 := by omega
    have hmono := sigmaSeq_mono hT1 hs1 hn_ge1 hle
    omega
  have hlow := one_add_inv_pow_mul_lt_of_first_sigmaSeq_jump hT1 hs1 ha hs2 hn1 hsig1 hjump1 hn1_lt
  rw [← hm] at hlow
  exact ⟨hlow, lt_mul_one_add_of_two_lt_card_image_sigmaSeq hT1 hs1 ha hs2 hmn hcard⟩

/-- Self-contained version of `bounds_of_two_lt_card_image_sigmaSeq` constructing the first jump
index `n₁` internally. -/
theorem exists_bounds_of_two_lt_card_image_sigmaSeq {T : ℕ → ℝ} {a : ℝ} {n m : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (ha : 0 < a)
    (hs2 : ∀ k, 1 ≤ k → T (k + 1) - T k < 1 + a / (k : ℝ))
    (hm2 : 2 ≤ m) (hm : m = sigmaSeq T n) (hmn : m < n)
    (hcard : 2 < ((Finset.Icc (n - m) n).image (sigmaSeq T)).card) :
    ∃ n₁, 1 ≤ n₁ ∧ sigmaSeq T n₁ = sigmaSeq T 1 ∧
      sigmaSeq T (n₁ + 1) = sigmaSeq T 1 + 1 ∧ n₁ < n ∧
      (1 + 1 / a) ^ (m - sigmaSeq T 1 - 1) * ((n₁ : ℝ) - a) + a < (n : ℝ) ∧
      (n : ℝ) < (m : ℝ) * (1 + a) := by
  have hn_ge1 : 1 ≤ n := Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 2) hm2) hmn.le
  have hnm1 : 1 ≤ n - m := by omega
  have hdiff2 := two_add_le_of_two_lt_card_image hT1 hs1 hmn hcard
  have hmono_start := sigmaSeq_mono hT1 hs1 le_rfl hnm1
  have hspec := sigmaLastIndex_spec_of_le hT1 hs1 le_rfl hn_ge1
    (by omega : sigmaSeq T 1 + 1 ≤ sigmaSeq T n)
  have hsig1 : sigmaSeq T (sigmaLastIndex T 1) = sigmaSeq T 1 := by simpa using hspec.2.2.1
  have hjump1 : sigmaSeq T (sigmaLastIndex T 1 + 1) = sigmaSeq T 1 + 1 := by
    have h1 := hspec.2.2.2
    omega
  exact ⟨sigmaLastIndex T 1, hspec.1, hsig1, hjump1, hspec.2.1,
    bounds_of_two_lt_card_image_sigmaSeq hT1 hs1 ha hs2 hspec.1 hsig1 hjump1 hm2 hm hmn hcard⟩

/-! ### Segments with two values -/

/-- When $2 \le m = \sigma_n < n$ and $\sigma_{n-m}, \dots, \sigma_n$ takes exactly two values,
there is a unique jump index $\ell \in [n - m, n)$ separating the $(m - 1)$-plateau from the
$m$-plateau. -/
theorem existsUnique_jump_of_card_image_sigmaSeq_eq_two {T : ℕ → ℝ} {n m : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hm2 : 2 ≤ m) (hm : m = sigmaSeq T n) (hmn : m < n)
    (hcard : ((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 2) :
    ∃! ℓ : ℕ, n - m ≤ ℓ ∧ ℓ < n ∧
      (∀ k ∈ Finset.Icc (n - m) ℓ, sigmaSeq T k = m - 1) ∧
      (∀ k ∈ Finset.Icc (ℓ + 1) n, sigmaSeq T k = m) := by
  have hnm1 : 1 ≤ n - m := by omega
  have hmono_end := sigmaSeq_mono hT1 hs1 hnm1 (Nat.sub_le n m)
  have hne_const : ¬ ∀ k ∈ Finset.Icc (n - m) n, sigmaSeq T k = sigmaSeq T n := by
    intro hconst
    have h1 := (card_image_sigmaSeq_eq_one_iff T n m).mpr hconst
    omega
  have hlt_end : sigmaSeq T (n - m) < m := by
    by_contra hnot
    apply hne_const
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 := sigmaSeq_mono hT1 hs1 hnm1 hk.1
    have h2 := sigmaSeq_mono hT1 hs1 (le_trans hnm1 hk.1) hk.2
    omega
  have h_not_two : ¬ sigmaSeq T (n - m) + 2 ≤ m := by
    intro hle2
    obtain ⟨u1, hu1_ge, hu1_le, hu1_eq⟩ :=
      exists_sigmaSeq_eq_of_le hT1 hs1 hnm1 (Nat.sub_le n m) (by omega) (by omega :
        sigmaSeq T (n - m) + 1 ≤ sigmaSeq T n)
    have hsub : {sigmaSeq T (n - m), sigmaSeq T (n - m) + 1, m} ⊆
        (Finset.Icc (n - m) n).image (sigmaSeq T) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_image]
      rcases hy with rfl | rfl | hy
      · exact ⟨n - m, Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le n m⟩, rfl⟩
      · exact ⟨u1, Finset.mem_Icc.mpr ⟨hu1_ge, hu1_le⟩, hu1_eq⟩
      · exact ⟨n, Finset.mem_Icc.mpr ⟨Nat.sub_le n m, le_rfl⟩, hm.symm.trans hy.symm⟩
    have hcard3 : ({sigmaSeq T (n - m), sigmaSeq T (n - m) + 1, m} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hle := Finset.card_le_card hsub
    omega
  have hstart : sigmaSeq T (n - m) = m - 1 := by omega
  let P : ℕ → Prop := fun k ↦ n - m ≤ k ∧ k ≤ n ∧ sigmaSeq T k = m
  have hEx : ∃ k, P k := ⟨n, Nat.sub_le n m, le_rfl, hm.symm⟩
  let k₀ : ℕ := Nat.find hEx
  have hk₀ : P k₀ := Nat.find_spec hEx
  have hk₀_gt : n - m < k₀ := by
    rcases eq_or_lt_of_le hk₀.1 with h | h
    · exfalso; have := hk₀.2.2; rw [← h, hstart] at this; omega
    · exact h
  let ℓ₀ : ℕ := k₀ - 1
  have hℓ₀_ge : n - m ≤ ℓ₀ := by omega
  have hℓ₀_lt : ℓ₀ < n := by omega
  have hℓ₀_k₀ : ℓ₀ + 1 = k₀ := by omega
  have hℓ₀_left : ∀ k ∈ Finset.Icc (n - m) ℓ₀, sigmaSeq T k = m - 1 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_lt_k₀ : k < k₀ := by omega
    have hnot := Nat.find_min hEx hk_lt_k₀
    have h1 := sigmaSeq_mono hT1 hs1 hnm1 hk.1
    have h2 := sigmaSeq_mono hT1 hs1 (le_trans hnm1 hk.1) (by omega : k ≤ n)
    have hne : sigmaSeq T k ≠ m := fun heq ↦ hnot ⟨hk.1, by omega, heq⟩
    omega
  have hℓ₀_right : ∀ k ∈ Finset.Icc (ℓ₀ + 1) n, sigmaSeq T k = m := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk₀_le : k₀ ≤ k := by omega
    have h1 := sigmaSeq_mono hT1 hs1 (by omega : 1 ≤ k₀) hk₀_le
    have h2 := sigmaSeq_mono hT1 hs1 (by omega : 1 ≤ k) hk.2
    rw [hk₀.2.2] at h1
    rw [← hm] at h2
    omega
  refine ⟨ℓ₀, ⟨hℓ₀_ge, hℓ₀_lt, hℓ₀_left, hℓ₀_right⟩, ?_⟩
  rintro ℓ' ⟨hℓ'1, hℓ'2, hℓ'L, hℓ'R⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm_eq := hℓ₀_left (ℓ' + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hm_eq' := hℓ'R (ℓ' + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    omega
  · have hm_eq := hℓ'L (ℓ₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hm_eq' := hℓ₀_right (ℓ₀ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    omega

/-- When `((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 2`, an index `ℓ ∈ [n - m, n)`
separates the `(m - 1)`-plateau and `m`-plateau iff `sigmaSeq T (ℓ + 1) = sigmaSeq T ℓ + 1`. -/
theorem jump_mem_segment_iff {T : ℕ → ℝ} {n m ℓ : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hm2 : 2 ≤ m) (hm : m = sigmaSeq T n) (hmn : m < n)
    (hcard : ((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 2)
    (hl1 : n - m ≤ ℓ) (hl2 : ℓ < n) :
    ((∀ k ∈ Finset.Icc (n - m) ℓ, sigmaSeq T k = m - 1) ∧
      (∀ k ∈ Finset.Icc (ℓ + 1) n, sigmaSeq T k = m)) ↔
      sigmaSeq T (ℓ + 1) = sigmaSeq T ℓ + 1 := by
  constructor
  · rintro ⟨hL, hR⟩
    have hs_l := hL ℓ (Finset.mem_Icc.mpr ⟨hl1, le_rfl⟩)
    have hs_l1 := hR (ℓ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    omega
  · intro hjump
    obtain ⟨ℓ₀, ⟨hℓ₀1, hℓ₀2, hL₀, hR₀⟩, _⟩ :=
      existsUnique_jump_of_card_image_sigmaSeq_eq_two hT1 hs1 hm2 hm hmn hcard
    have h_eq : ℓ = ℓ₀ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hL₀ ℓ (Finset.mem_Icc.mpr ⟨hl1, hlt.le⟩)
        have h2 := hL₀ (ℓ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        omega
      · have h1 := hR₀ ℓ (Finset.mem_Icc.mpr ⟨by omega, hl2.le⟩)
        have h2 := hR₀ (ℓ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        omega
    subst h_eq
    exact ⟨hL₀, hR₀⟩

/-- Initial-term interval bound on a two-valued segment: $n - 2 \le T_{n-m} < n - 1$. -/
theorem lower_bound_of_card_image_sigmaSeq_eq_two {T : ℕ → ℝ} {n m : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hm2 : 2 ≤ m) (hm : m = sigmaSeq T n) (hmn : m < n)
    (hcard : ((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 2) :
    (n : ℝ) - 2 ≤ T (n - m) ∧ T (n - m) < (n : ℝ) - 1 := by
  obtain ⟨ℓ, ⟨hl1, _, hL, _⟩, _⟩ :=
    existsUnique_jump_of_card_image_sigmaSeq_eq_two hT1 hs1 hm2 hm hmn hcard
  have hs0 : sigmaSeq T (n - m) = m - 1 := hL (n - m) (Finset.mem_Icc.mpr ⟨le_rfl, hl1⟩)
  have hb := sigmaSeq_bounds_sub_add hT1 hs1 (j := 0) hmn.le (by omega)
  simp only [Nat.cast_zero, add_zero] at hb
  rw [hs0] at hb
  have hcastm : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    rfl
  rw [hcastm] at hb
  exact ⟨by linarith, by linarith⟩

/-- Interval bounds on a two-valued segment when the jump occurs at $\ell = n - m$:
$n \le T_{n-m+1} < n + 1 \le T_{n-m+2} < n + 2$. -/
theorem bounds_of_card_image_sigmaSeq_eq_two_of_jump_eq_sub {T : ℕ → ℝ} {n m ℓ : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hm2 : 2 ≤ m) (hm : m = sigmaSeq T n) (hmn : m < n)
    (hcard : ((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 2)
    (hl1 : n - m ≤ ℓ) (hl2 : ℓ < n) (hjump : sigmaSeq T (ℓ + 1) = sigmaSeq T ℓ + 1)
    (hle : ℓ = n - m) :
    (n : ℝ) ≤ T (n - m + 1) ∧ T (n - m + 1) < (n : ℝ) + 1 ∧
      (n : ℝ) + 1 ≤ T (n - m + 2) ∧ T (n - m + 2) < (n : ℝ) + 2 := by
  have ⟨_, hR⟩ := (jump_mem_segment_iff hT1 hs1 hm2 hm hmn hcard hl1 hl2).mpr hjump
  have hs_1 := hR (n - m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hs_2 := hR (n - m + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hb1 := sigmaSeq_bounds_sub_add hT1 hs1 (j := 1) hmn.le (by omega)
  have hb2 := sigmaSeq_bounds_sub_add hT1 hs1 (j := 2) hmn.le (by omega)
  rw [hs_1] at hb1
  rw [hs_2] at hb2
  push_cast at hb1 hb2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Interval bounds on a two-valued segment when the jump occurs at $\ell = n - m + 1$:
$n - 1 \le T_{n-m+1} < n$ and $n + 1 \le T_{n-m+2} < n + 2$. -/
theorem bounds_of_card_image_sigmaSeq_eq_two_of_jump_eq_sub_add_one {T : ℕ → ℝ} {n m ℓ : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hm2 : 2 ≤ m) (hm : m = sigmaSeq T n) (hmn : m < n)
    (hcard : ((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 2)
    (hl1 : n - m ≤ ℓ) (hl2 : ℓ < n) (hjump : sigmaSeq T (ℓ + 1) = sigmaSeq T ℓ + 1)
    (hle : ℓ = n - m + 1) :
    ((n : ℝ) - 1 ≤ T (n - m + 1) ∧ T (n - m + 1) < (n : ℝ)) ∧
      ((n : ℝ) + 1 ≤ T (n - m + 2) ∧ T (n - m + 2) < (n : ℝ) + 2) := by
  have ⟨hL, hR⟩ := (jump_mem_segment_iff hT1 hs1 hm2 hm hmn hcard hl1 hl2).mpr hjump
  have hs_1 := hL (n - m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hs_2 := hR (n - m + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hb1 := sigmaSeq_bounds_sub_add hT1 hs1 (j := 1) hmn.le (by omega)
  have hb2 := sigmaSeq_bounds_sub_add hT1 hs1 (j := 2) hmn.le (by omega)
  rw [hs_1] at hb1
  rw [hs_2] at hb2
  have hcastm : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    rfl
  rw [hcastm] at hb1
  push_cast at hb1 hb2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Interval bounds on a two-valued segment when the jump occurs at $\ell = n - m + 2$:
$n - 1 \le T_{n-m+1} < n \le T_{n-m+2} < n + 1$ and $n + 2 \le T_{n-m+3} < n + 3$. -/
theorem bounds_of_card_image_sigmaSeq_eq_two_of_jump_eq_sub_add_two {T : ℕ → ℝ} {n m ℓ : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hm2 : 2 ≤ m) (hm : m = sigmaSeq T n) (hmn : m < n)
    (hcard : ((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 2)
    (hl1 : n - m ≤ ℓ) (hl2 : ℓ < n) (hjump : sigmaSeq T (ℓ + 1) = sigmaSeq T ℓ + 1)
    (hle : ℓ = n - m + 2) :
    ((n : ℝ) - 1 ≤ T (n - m + 1) ∧ T (n - m + 1) < (n : ℝ) ∧
      (n : ℝ) ≤ T (n - m + 2) ∧ T (n - m + 2) < (n : ℝ) + 1) ∧
      ((n : ℝ) + 2 ≤ T (n - m + 3) ∧ T (n - m + 3) < (n : ℝ) + 3) := by
  have ⟨hL, hR⟩ := (jump_mem_segment_iff hT1 hs1 hm2 hm hmn hcard hl1 hl2).mpr hjump
  have hs_1 := hL (n - m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hs_2 := hL (n - m + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hs_3 := hR (n - m + 3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hb1 := sigmaSeq_bounds_sub_add hT1 hs1 (j := 1) hmn.le (by omega)
  have hb2 := sigmaSeq_bounds_sub_add hT1 hs1 (j := 2) hmn.le (by omega)
  have hb3 := sigmaSeq_bounds_sub_add hT1 hs1 (j := 3) hmn.le (by omega)
  rw [hs_1] at hb1
  rw [hs_2] at hb2
  rw [hs_3] at hb3
  have hcastm : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    rfl
  rw [hcastm] at hb1 hb2
  push_cast at hb1 hb2 hb3
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Interval bounds on a two-valued segment when $n - m + 3 \le \ell$:
$n - 1 \le T_{n-m+1} < n \le T_{n-m+2} < n + 1 \le T_{n-m+3} < n + 2$. -/
theorem bounds_of_card_image_sigmaSeq_eq_two_of_sub_add_three_le_jump {T : ℕ → ℝ} {n m ℓ : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hm2 : 2 ≤ m) (hm : m = sigmaSeq T n) (hmn : m < n)
    (hcard : ((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 2)
    (hl1 : n - m ≤ ℓ) (hl2 : ℓ < n) (hjump : sigmaSeq T (ℓ + 1) = sigmaSeq T ℓ + 1)
    (hle : n - m + 3 ≤ ℓ) :
    (n : ℝ) - 1 ≤ T (n - m + 1) ∧ T (n - m + 1) < (n : ℝ) ∧
      (n : ℝ) ≤ T (n - m + 2) ∧ T (n - m + 2) < (n : ℝ) + 1 ∧
      (n : ℝ) + 1 ≤ T (n - m + 3) ∧ T (n - m + 3) < (n : ℝ) + 2 := by
  have ⟨hL, _⟩ := (jump_mem_segment_iff hT1 hs1 hm2 hm hmn hcard hl1 hl2).mpr hjump
  have hs_1 := hL (n - m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hs_2 := hL (n - m + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hs_3 := hL (n - m + 3) (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
  have hb1 := sigmaSeq_bounds_sub_add hT1 hs1 (j := 1) hmn.le (by omega)
  have hb2 := sigmaSeq_bounds_sub_add hT1 hs1 (j := 2) hmn.le (by omega)
  have hb3 := sigmaSeq_bounds_sub_add hT1 hs1 (j := 3) hmn.le (by omega)
  rw [hs_1] at hb1
  rw [hs_2] at hb2
  rw [hs_3] at hb3
  have hcastm : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    rfl
  rw [hcastm] at hb1 hb2 hb3
  push_cast at hb1 hb2 hb3
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Bundled jump classification and interval bounds for a two-valued segment. -/
theorem bounds_of_card_image_sigmaSeq_eq_two {T : ℕ → ℝ} {n m : ℕ}
    (hT1 : 1 ≤ T 1)
    (hs1 : ∀ k, 1 ≤ k → 1 ≤ T (k + 1) - T k ∧ T (k + 1) - T k < 2)
    (hm2 : 2 ≤ m) (hm : m = sigmaSeq T n) (hmn : m < n)
    (hcard : ((Finset.Icc (n - m) n).image (sigmaSeq T)).card = 2) :
    (∃! ℓ : ℕ, n - m ≤ ℓ ∧ ℓ < n ∧
      (∀ k ∈ Finset.Icc (n - m) ℓ, sigmaSeq T k = m - 1) ∧
      (∀ k ∈ Finset.Icc (ℓ + 1) n, sigmaSeq T k = m)) ∧
      ((n : ℝ) - 2 ≤ T (n - m) ∧ T (n - m) < (n : ℝ) - 1) ∧
      (∀ ℓ, n - m ≤ ℓ → ℓ < n → sigmaSeq T (ℓ + 1) = sigmaSeq T ℓ + 1 →
        (ℓ = n - m →
          (n : ℝ) ≤ T (n - m + 1) ∧ T (n - m + 1) < (n : ℝ) + 1 ∧
          (n : ℝ) + 1 ≤ T (n - m + 2) ∧ T (n - m + 2) < (n : ℝ) + 2) ∧
        (ℓ = n - m + 1 →
          ((n : ℝ) - 1 ≤ T (n - m + 1) ∧ T (n - m + 1) < (n : ℝ)) ∧
          ((n : ℝ) + 1 ≤ T (n - m + 2) ∧ T (n - m + 2) < (n : ℝ) + 2)) ∧
        (ℓ = n - m + 2 →
          ((n : ℝ) - 1 ≤ T (n - m + 1) ∧ T (n - m + 1) < (n : ℝ) ∧
            (n : ℝ) ≤ T (n - m + 2) ∧ T (n - m + 2) < (n : ℝ) + 1) ∧
          ((n : ℝ) + 2 ≤ T (n - m + 3) ∧ T (n - m + 3) < (n : ℝ) + 3)) ∧
        (n - m + 3 ≤ ℓ →
          (n : ℝ) - 1 ≤ T (n - m + 1) ∧ T (n - m + 1) < (n : ℝ) ∧
          (n : ℝ) ≤ T (n - m + 2) ∧ T (n - m + 2) < (n : ℝ) + 1 ∧
          (n : ℝ) + 1 ≤ T (n - m + 3) ∧ T (n - m + 3) < (n : ℝ) + 2)) := by
  refine ⟨existsUnique_jump_of_card_image_sigmaSeq_eq_two hT1 hs1 hm2 hm hmn hcard,
    lower_bound_of_card_image_sigmaSeq_eq_two hT1 hs1 hm2 hm hmn hcard, ?_⟩
  intro ℓ hl1 hl2 hjump
  refine ⟨bounds_of_card_image_sigmaSeq_eq_two_of_jump_eq_sub hT1 hs1 hm2 hm hmn hcard hl1 hl2
      hjump,
    bounds_of_card_image_sigmaSeq_eq_two_of_jump_eq_sub_add_one hT1 hs1 hm2 hm hmn hcard hl1 hl2
      hjump,
    bounds_of_card_image_sigmaSeq_eq_two_of_jump_eq_sub_add_two hT1 hs1 hm2 hm hmn hcard hl1 hl2
      hjump,
    bounds_of_card_image_sigmaSeq_eq_two_of_sub_add_three_le_jump hT1 hs1 hm2 hm hmn hcard hl1 hl2
      hjump⟩

end Papers.arxiv_2106_02002
