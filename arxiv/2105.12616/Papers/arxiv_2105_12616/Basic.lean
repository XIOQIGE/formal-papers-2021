module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Computations regarding
   certain graphs associated to finite polar spaces", arXiv:2105.12616,
   https://arxiv.org/abs/2105.12616. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Incidence.PolarSpace.Counting
public import PaperLib.Geometry.Incidence.PolarSpace.ClassicalModels
public import PaperLib.Geometry.Incidence.PolarSpace.WeylSubspaceGraphs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations for Pasini's Polar Space Graph Computations

This module sets up the shared arithmetic functions, classical finite polar space order
hypotheses ($t \in \{1, s^{1/2}, s, s^{3/2}, s^2\}$), unimodal maximizer index $i_{\mathrm{max}}$,
subspace count $\delta_{n,s,t}(i) = |\Delta_i|$, and closed-form regularity degrees $\kappa_i$,
$\lambda_i$, $\chi_i$, $\xi_i$, $\mu_i$, and $\nu_i$ from Antonio Pasini, *"Computations
regarding certain graphs associated to finite polar spaces"*, `arXiv:2105.12616v1`.
-/

public section

namespace Papers.arxiv_2105_12616

open PolarSpace PolarSpace.SingularSubspace Configuration

section ClassicalOrder

/-- The classical finite polar space order condition $t \in \{1, s^{1/2}, s, s^{3/2}, s^2\}$,
expressed over $\mathbb{N}$ via squares as `t = 1 ∨ t ^ 2 = s ∨ t = s ∨ t ^ 2 = s ^ 3 ∨ t = s ^ 2`.
-/
def HasClassicalOrderRatio (s t : ℕ) : Prop :=
  t = 1 ∨ t ^ 2 = s ∨ t = s ∨ t ^ 2 = s ^ 3 ∨ t = s ^ 2

/-- Definitional unfolding of `HasClassicalOrderRatio`. -/
theorem hasClassicalOrderRatio_def (s t : ℕ) :
    HasClassicalOrderRatio s t ↔
      t = 1 ∨ t ^ 2 = s ∨ t = s ∨ t ^ 2 = s ^ 3 ∨ t = s ^ 2 := by
  rw [HasClassicalOrderRatio]

/-- `HasClassicalOrderRatio s 1` holds for all `s`. -/
@[simp] theorem hasClassicalOrderRatio_one (s : ℕ) : HasClassicalOrderRatio s 1 := by
  rw [hasClassicalOrderRatio_def]; exact Or.inl rfl

/-- `HasClassicalOrderRatio s s` holds for all `s`. -/
@[simp] theorem hasClassicalOrderRatio_self (s : ℕ) : HasClassicalOrderRatio s s := by
  rw [hasClassicalOrderRatio_def]; exact Or.inr (Or.inr (Or.inl rfl))

/-- `HasClassicalOrderRatio s (s ^ 2)` holds for all `s`. -/
@[simp] theorem hasClassicalOrderRatio_sq (s : ℕ) : HasClassicalOrderRatio s (s ^ 2) := by
  rw [hasClassicalOrderRatio_def]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Any classical order `(s, t)` with `2 ≤ s` satisfies `1 ≤ t`. -/
theorem one_le_of_hasClassicalOrderRatio {s t : ℕ} (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) : 1 ≤ t := by
  rw [hasClassicalOrderRatio_def] at h
  have hs3 : 0 < s ^ 3 := pow_pos (by omega) 3
  rcases h with rfl | h1 | rfl | h3 | rfl
  · omega
  · by_contra ht0
    have : t = 0 := by omega
    subst this; simp at h1; omega
  · omega
  · by_contra ht0
    have : t = 0 := by omega
    subst this; simp at h3; omega
  · nlinarith

/-- Any classical order `(s, t)` with `2 ≤ s` satisfies `t ≤ s ^ 2`. -/
theorem le_sq_of_hasClassicalOrderRatio {s t : ℕ} (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) : t ≤ s ^ 2 := by
  rw [hasClassicalOrderRatio_def] at h
  rcases h with rfl | h1 | rfl | h3 | rfl
  · nlinarith
  · have hss : s ≤ s ^ 2 := by nlinarith
    have htt : t ≤ t ^ 2 := Nat.le_self_pow (by omega) t
    omega
  · nlinarith
  · have hlt : s ^ 3 < (s ^ 2) ^ 2 := by
      rw [show (s ^ 2) ^ 2 = s ^ 4 by ring]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    nlinarith
  · exact le_rfl

/-- Equivalence between `HasClassicalOrderRatio s t` and $t = s^{e/2}$ in $\mathbb{R}$ for
$e \in \{0, 1, 2, 3, 4\}$. -/
theorem hasClassicalOrderRatio_iff_real {s t : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) :
    HasClassicalOrderRatio s t ↔
      ∃ e : Fin 5, (t : ℝ) = (s : ℝ) ^ ((e : ℝ) / 2) := by
  have hs0 : (0 : ℝ) < s := by positivity
  have ht0 : (0 : ℝ) ≤ t := by positivity
  rw [hasClassicalOrderRatio_def]
  constructor
  · intro h
    have check_sq (e : Fin 5) (he : (t : ℝ) ^ 2 = (s : ℝ) ^ (e : ℕ)) :
        (t : ℝ) = (s : ℝ) ^ ((e : ℝ) / 2) := by
      have hr : 0 ≤ (s : ℝ) ^ ((e : ℝ) / 2) := by positivity
      refine (sq_eq_sq₀ ht0 hr).mp ?_
      rw [he, ← Real.rpow_natCast (s : ℝ) e, ← Real.rpow_two ((s : ℝ) ^ ((e : ℝ) / 2)),
        ← Real.rpow_mul hs0.le]
      congr 1; ring
    rcases h with rfl | h1 | rfl | h3 | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, check_sq 1 (by simpa using (by exact_mod_cast h1 : (t : ℝ) ^ 2 = (s : ℝ)))⟩
    · exact ⟨2, check_sq 2 (by simp [sq])⟩
    · exact ⟨3, check_sq 3 (by simpa using (by exact_mod_cast h3 : (t : ℝ) ^ 2 = (s : ℝ) ^ 3))⟩
    · exact ⟨4, check_sq 4 (by simp; ring)⟩
  · rintro ⟨e, hrt⟩
    have hsq : ((t ^ 2 : ℕ) : ℝ) = ((s ^ (e : ℕ) : ℕ) : ℝ) := by
      push_cast; rw [hrt, ← Real.rpow_two, ← Real.rpow_mul hs0.le]
      have : ((e : ℕ) : ℝ) / 2 * 2 = (e : ℕ) := by ring
      rw [this, Real.rpow_natCast]
    have hnat : t ^ 2 = s ^ (e : ℕ) := by exact_mod_cast hsq
    fin_cases e
    · change t ^ 2 = s ^ 0 at hnat; rw [pow_zero] at hnat; exact Or.inl (by nlinarith)
    · change t ^ 2 = s ^ 1 at hnat; rw [pow_one] at hnat; exact Or.inr (Or.inl hnat)
    · change t ^ 2 = s ^ 2 at hnat; exact Or.inr (Or.inr (Or.inl (by nlinarith)))
    · change t ^ 2 = s ^ 3 at hnat; exact Or.inr (Or.inr (Or.inr (Or.inl hnat)))
    · change t ^ 2 = s ^ 4 at hnat
      exact Or.inr (Or.inr (Or.inr (Or.inr (by nlinarith [show s ^ 4 = (s ^ 2) ^ 2 by ring]))))

/-- The integer index $2 \log_s t \in \{0, 1, 2, 3, 4\}$ associated with a classical order pair
`(s, t)`. -/
def logHalfIndex (s t : ℕ) : ℕ :=
  if t = 1 then 0
  else if t ^ 2 = s then 1
  else if t = s then 2
  else if t ^ 2 = s ^ 3 then 3
  else 4

/-- Definitional unfolding of `logHalfIndex`. -/
theorem logHalfIndex_def (s t : ℕ) :
    logHalfIndex s t =
      if t = 1 then 0
      else if t ^ 2 = s then 1
      else if t = s then 2
      else if t ^ 2 = s ^ 3 then 3
      else 4 := by
  rw [logHalfIndex]

/-- `logHalfIndex s t ≤ 4`. -/
theorem logHalfIndex_le_four (s t : ℕ) : logHalfIndex s t ≤ 4 := by
  rw [logHalfIndex_def]
  split_ifs <;> omega

/-- When `2 ≤ s` and `HasClassicalOrderRatio s t`, `t ^ 2 = s ^ logHalfIndex s t`. -/
theorem pow_logHalfIndex_eq {s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t) :
    t ^ 2 = s ^ logHalfIndex s t := by
  rw [hasClassicalOrderRatio_def] at h
  rw [logHalfIndex_def]
  have hs3 : 8 ≤ s ^ 3 := by simpa using Nat.pow_le_pow_left hs 3
  have h13 : s < s ^ 3 := by simpa using Nat.pow_lt_pow_right (by omega : 1 < s) (by omega : 1 < 3)
  have h23 : s ^ 2 < s ^ 3 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h14 : s < s ^ 4 := by simpa using Nat.pow_lt_pow_right (by omega : 1 < s) (by omega : 1 < 4)
  have h34 : s ^ 3 < s ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h4eq : (s ^ 2) ^ 2 = s ^ 4 := by ring
  rcases h with rfl | h1 | rfl | h3 | rfl
  · simp
  · split_ifs with h0
    · rw [h0] at h1; norm_num at h1; omega
    · simpa using h1
  · split_ifs with h0 h1 h2
    · omega
    · nlinarith
    · simp
    · exact absurd rfl h2
    · exact absurd rfl h2
  · split_ifs with h0 h1 h2
    · rw [h0] at h3; norm_num at h3; omega
    · omega
    · rw [h2] at h3; omega
    · exact h3
  · split_ifs with h0 h1 h2 h3
    · have : 4 ≤ s ^ 2 := by nlinarith
      omega
    · rw [h4eq] at h1; omega
    · nlinarith
    · rw [h4eq] at h3; omega
    · ring

/-- Exact logarithm identity `Real.logb s t = (logHalfIndex s t : ℝ) / 2`. -/
theorem logb_eq_logHalfIndex_div_two {s t : ℕ} (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) :
    Real.logb (s : ℝ) (t : ℝ) = (logHalfIndex s t : ℝ) / 2 := by
  have hs1 : (1 : ℝ) < s := by exact_mod_cast (by omega : 1 < s)
  have ht2 : (t : ℝ) ^ 2 = (s : ℝ) ^ logHalfIndex s t := by
    exact_mod_cast pow_logHalfIndex_eq hs h
  have hlog : 2 * Real.logb (s : ℝ) (t : ℝ) = (logHalfIndex s t : ℝ) := by
    calc
      2 * Real.logb (s : ℝ) (t : ℝ) = Real.logb (s : ℝ) ((t : ℝ) ^ 2) := by
        rw [Real.logb_pow]; norm_num
      _ = Real.logb (s : ℝ) ((s : ℝ) ^ logHalfIndex s t) := by rw [ht2]
      _ = (logHalfIndex s t : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one hs1, mul_one]
  linarith

/-- Scaled logarithm identity `2 * Real.logb s t = logHalfIndex s t`. -/
theorem two_mul_logb_eq_logHalfIndex {s t : ℕ} (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) :
    2 * Real.logb (s : ℝ) (t : ℝ) = (logHalfIndex s t : ℝ) := by
  rw [logb_eq_logHalfIndex_div_two hs h]; ring

/-- Characterization of `logHalfIndex s t = 0`. -/
theorem logHalfIndex_eq_zero_iff {s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t) :
    logHalfIndex s t = 0 ↔ t = 1 := by
  constructor
  · intro h0; have hp := pow_logHalfIndex_eq hs h; rw [h0, pow_zero] at hp; nlinarith
  · intro ht; subst ht; simp [logHalfIndex_def]

/-- Characterization of `logHalfIndex s t = 1`. -/
theorem logHalfIndex_eq_one_iff {s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t) :
    logHalfIndex s t = 1 ↔ t ^ 2 = s := by
  constructor
  · intro h1; have hp := pow_logHalfIndex_eq hs h; rwa [h1, pow_one] at hp
  · intro ht; rw [logHalfIndex_def]; split_ifs with h0
    · rw [h0] at ht; norm_num at ht; omega
    · rfl

/-- Characterization of `logHalfIndex s t = 2`. -/
theorem logHalfIndex_eq_two_iff {s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t) :
    logHalfIndex s t = 2 ↔ t = s := by
  constructor
  · intro h2; have hp := pow_logHalfIndex_eq hs h; rw [h2] at hp; nlinarith
  · intro ht; subst ht; rw [logHalfIndex_def]
    split_ifs with h0 h1 h2 <;> [omega; nlinarith; rfl; exact absurd rfl h2; exact absurd rfl h2]

/-- Characterization of `logHalfIndex s t = 3`. -/
theorem logHalfIndex_eq_three_iff {s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t) :
    logHalfIndex s t = 3 ↔ t ^ 2 = s ^ 3 := by
  have hs3 : 8 ≤ s ^ 3 := by simpa using Nat.pow_le_pow_left hs 3
  have h13 : s < s ^ 3 := by simpa using Nat.pow_lt_pow_right (by omega : 1 < s) (by omega : 1 < 3)
  have h23 : s ^ 2 < s ^ 3 := Nat.pow_lt_pow_right (by omega) (by omega)
  constructor
  · intro h3; have hp := pow_logHalfIndex_eq hs h; rwa [h3] at hp
  · intro ht; rw [logHalfIndex_def]
    split_ifs with h0 h1 h2
    · rw [h0] at ht; norm_num at ht; omega
    · omega
    · rw [h2] at ht; omega
    · rfl

/-- Characterization of `logHalfIndex s t = 4`. -/
theorem logHalfIndex_eq_four_iff {s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t) :
    logHalfIndex s t = 4 ↔ t = s ^ 2 := by
  have h14 : s < s ^ 4 := by simpa using Nat.pow_lt_pow_right (by omega : 1 < s) (by omega : 1 < 4)
  have h34 : s ^ 3 < s ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
  constructor
  · intro h4; have hp := pow_logHalfIndex_eq hs h; rw [h4] at hp
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    nlinarith
  · intro ht; subst ht; rw [logHalfIndex_def]
    have h4eq : (s ^ 2) ^ 2 = s ^ 4 := by ring
    split_ifs with h0 h1 h2 h3
    · have : 4 ≤ s ^ 2 := by nlinarith
      omega
    · omega
    · nlinarith
    · omega
    · rfl

/-- Characterization of `t ≤ s` via `logHalfIndex s t ≤ 2`. -/
theorem t_le_s_iff_logHalfIndex {s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t) :
    t ≤ s ↔ logHalfIndex s t ≤ 2 := by
  have hp := pow_logHalfIndex_eq hs h
  have hle := logHalfIndex_le_four s t
  have h23 : s ^ 2 < s ^ 3 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h24 : s ^ 2 < s ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
  constructor
  · intro hts
    by_contra hgt
    have : logHalfIndex s t = 3 ∨ logHalfIndex s t = 4 := by omega
    rcases this with h3 | h4
    · rw [h3] at hp; nlinarith
    · rw [h4] at hp; nlinarith
  · intro hle2
    have : s ^ logHalfIndex s t ≤ s ^ 2 := Nat.pow_le_pow_right (by omega) hle2
    nlinarith

/-- Characterization of `s < t` via `2 < logHalfIndex s t`. -/
theorem s_lt_t_iff_logHalfIndex {s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t) :
    s < t ↔ 2 < logHalfIndex s t := by
  rw [← not_le, t_le_s_iff_logHalfIndex hs h, not_le]

/-- When `t ^ 2 = s` and `2 ≤ s`, necessarily `4 ≤ s`. -/
theorem four_le_s_of_sq_eq {s t : ℕ} (hs : 2 ≤ s) (h : t ^ 2 = s) : 4 ≤ s := by
  by_contra hlt
  have h0 : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
  rcases h0 with rfl | rfl | ht2 <;> nlinarith

/-- When `t ^ 2 = s ^ 3` and `2 ≤ s`, necessarily `4 ≤ s`. -/
theorem four_le_s_of_sq_eq_cube {s t : ℕ} (hs : 2 ≤ s) (h : t ^ 2 = s ^ 3) : 4 ≤ s := by
  by_contra hlt
  have hs_cases : s = 2 ∨ s = 3 := by omega
  rcases hs_cases with rfl | rfl
  · have : t ≤ 3 := by nlinarith
    interval_cases t <;> omega
  · have : t ≤ 5 := by nlinarith
    interval_cases t <;> omega

end ClassicalOrder

section DeltaFunction

/-- Pasini's cardinality function $\delta_{n,s,t}(i) = |\Delta_i|$ for the number of
$i$-dimensional (rank `i + 1`) singular subspaces in a finite polar space of rank `n` and order
`(s, ..., s, t)`. -/
def delta (n s t i : ℕ) : ℕ :=
  polarSubspaceCount n s t (i + 1)

/-- Definitional unfolding of `delta`. -/
theorem delta_def (n s t i : ℕ) :
    delta n s t i = polarSubspaceCount n s t (i + 1) := by
  rw [delta]

/-- Connection to `PolarSpace.RankSubspace`: `Nat.card (RankSubspace P L i) = delta n s t i` for
`i < n`. -/
theorem delta_eq_natCard_rankSubspace {P L : Type*} [Membership P L] {n s t : ℕ}
    [IsFinitePolarSpace P L n s t] {i : ℕ} (hi : i < n) :
    Nat.card (RankSubspace P L i) = delta n s t i := by
  rw [delta_def]
  exact natCard_singularSubspace_rank (P := P) (L := L) (by omega)

/-- Strict positivity of `delta n s t i` for `2 ≤ s` and `i < n`. -/
theorem delta_pos {n s t i : ℕ} (hs : 2 ≤ s) (hi : i < n) : 0 < delta n s t i := by
  rw [delta_def]
  exact polarSubspaceCount_pos hs (by omega)

/-- Base formula for `i = 0` (`\delta_{n,s,t}(0)`). -/
theorem delta_zero_eq {n : ℕ} (hn : 1 ≤ n) (s t : ℕ) :
    delta n s t 0 = (s ^ (n - 1) * t + 1) * qBinom s n 1 := by
  have _ := hn
  rw [delta_def, Nat.zero_add, polarSubspaceCount_one]

/-- Real-valued formula `\delta_{n,s,t}(0) = (s^{n-1} t + 1)(s^n - 1)/(s - 1)`. -/
theorem delta_zero_real_eq {n s t : ℕ} (hs : 2 ≤ s) (hn : 1 ≤ n) :
    (delta n s t 0 : ℝ) = ((s : ℝ) ^ (n - 1) * t + 1) * ((s : ℝ) ^ n - 1) / ((s : ℝ) - 1) := by
  have hs1 : (s : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < s := by exact_mod_cast (by omega : 1 < s)
    linarith
  have h1 : 1 ≤ s ^ n := Nat.one_le_pow n s (by omega)
  have hq : ((qBinom s n 1 : ℕ) : ℝ) * ((s : ℝ) - 1) = (s : ℝ) ^ n - 1 := by
    have hnat := qBinom_one_right_mul_sub_one s n
    have hcas : ((qBinom s n 1 * (s - 1) : ℕ) : ℝ) = ((s ^ n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub h1] at hcas
    exact hcas
  rw [delta_zero_eq hn, Nat.cast_mul]
  field_simp [hs1]
  rw [mul_assoc, hq]
  push_cast
  ring

/-- Cleared step identity for `delta` using `qBinom`. -/
theorem delta_step_mul {n s t i : ℕ} (hs : 2 ≤ s) (hi : i + 1 < n) :
    delta n s t (i + 1) * qBinom s (i + 2) 1 =
      delta n s t i * ((s ^ (n - 2 - i) * t + 1) * qBinom s (n - 1 - i) 1) := by
  rw [delta_def, delta_def, show n - 2 - i = n - 1 - (i + 1) by omega,
    show n - 1 - i = n - (i + 1) by omega]
  exact polarSubspaceCount_step hs hi

/-- Cleared step identity for `delta` matching equation (1) (`\eqref{2 old}`). -/
theorem delta_step_mul_sub_one {n s t i : ℕ} (hs : 2 ≤ s) (hi : i + 1 < n) :
    delta n s t (i + 1) * (s ^ (i + 2) - 1) =
      delta n s t i * ((s ^ (n - 2 - i) * t + 1) * (s ^ (n - 1 - i) - 1)) := by
  have hm := congrArg (· * (s - 1)) (delta_step_mul (t := t) hs hi)
  change delta n s t (i + 1) * qBinom s (i + 2) 1 * (s - 1) =
    delta n s t i * ((s ^ (n - 2 - i) * t + 1) * qBinom s (n - 1 - i) 1) * (s - 1) at hm
  rwa [mul_assoc (delta n s t (i + 1)), qBinom_one_right_mul_sub_one, mul_assoc (delta n s t i),
    mul_assoc (s ^ (n - 2 - i) * t + 1), qBinom_one_right_mul_sub_one] at hm

/-- Equation `\eqref{2 old}` in $\mathbb{R}$: ratio $\delta_{n,s,t}(i+1) / \delta_{n,s,t}(i)$. -/
theorem delta_ratio_eq {n s t i : ℕ} (hs : 2 ≤ s) (hi : i + 1 < n) :
    (delta n s t (i + 1) : ℝ) / (delta n s t i : ℝ) =
      ((s : ℝ) ^ (n - (i + 1) - 1) * t + 1) * ((s : ℝ) ^ (n - (i + 1)) - 1) /
        ((s : ℝ) ^ (i + 2) - 1) := by
  have hdi : (0 : ℝ) < delta n s t i := by exact_mod_cast delta_pos hs (by omega)
  have hs2 : 1 ≤ s ^ (i + 2) := Nat.one_le_pow (i + 2) s (by omega)
  have hsn : 1 ≤ s ^ (n - 1 - i) := Nat.one_le_pow _ s (by omega)
  have hden : (s : ℝ) ^ (i + 2) - 1 ≠ 0 := by
    have : (1 : ℝ) < (s : ℝ) ^ (i + 2) :=
      one_lt_pow₀ (by exact_mod_cast (by omega : 1 < s)) (by omega)
    linarith
  have hm : ((delta n s t (i + 1) * (s ^ (i + 2) - 1) : ℕ) : ℝ) =
      ((delta n s t i * ((s ^ (n - 2 - i) * t + 1) * (s ^ (n - 1 - i) - 1)) : ℕ) : ℝ) := by
    exact_mod_cast delta_step_mul_sub_one hs hi
  push_cast [Nat.cast_sub hs2, Nat.cast_sub hsn] at hm
  rw [show n - (i + 1) - 1 = n - 2 - i by omega, show n - (i + 1) = n - 1 - i by omega]
  field_simp [hdi.ne', hden]
  linarith [hm]

/-- Cleared product formula `\eqref{1 old}` in $\mathbb{N}$. -/
theorem delta_prod_mul_eq {n s t i : ℕ} (hs : 2 ≤ s) (hi : i < n) :
    delta n s t i * (∏ u ∈ Finset.range (i + 1), (s ^ (u + 1) - 1)) =
      (∏ u ∈ Finset.range (i + 1), (s ^ (n - u - 1) * t + 1)) *
        (∏ u ∈ Finset.range (i + 1), (s ^ (n - u) - 1)) := by
  rw [delta_def, polarSubspaceCount_mul_prod_eq hs (by omega)]
  congr 1
  exact Finset.prod_congr rfl fun u _ ↦ by rw [Nat.sub_right_comm]

/-- Real product formula `\eqref{1 old}` for $\delta_{n,s,t}(i)$. -/
theorem delta_prod_real_eq {n s t i : ℕ} (hs : 2 ≤ s) (hi : i < n) :
    (delta n s t i : ℝ) =
      ((∏ u ∈ Finset.range (i + 1), ((s : ℝ) ^ (n - u - 1) * t + 1)) *
          (∏ u ∈ Finset.range (i + 1), ((s : ℝ) ^ (n - u) - 1))) /
        ∏ u ∈ Finset.range (i + 1), ((s : ℝ) ^ (u + 1) - 1) := by
  have hm : ((delta n s t i * ∏ u ∈ Finset.range (i + 1), (s ^ (u + 1) - 1) : ℕ) : ℝ) =
      (((∏ u ∈ Finset.range (i + 1), (s ^ (n - u - 1) * t + 1)) *
          (∏ u ∈ Finset.range (i + 1), (s ^ (n - u) - 1)) : ℕ) : ℝ) := by
    exact_mod_cast delta_prod_mul_eq (t := t) hs hi
  have hcast1 (m : ℕ) (f : ℕ → ℕ) (hf : ∀ u ∈ Finset.range m, 1 ≤ s ^ f u) :
      ((∏ u ∈ Finset.range m, (s ^ f u - 1) : ℕ) : ℝ) =
        ∏ u ∈ Finset.range m, ((s : ℝ) ^ f u - 1) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun u hu ↦ by
      rw [Nat.cast_sub (hf u hu)]; push_cast; rfl
  have hden_pos : (0 : ℝ) < ∏ u ∈ Finset.range (i + 1), ((s : ℝ) ^ (u + 1) - 1) :=
    Finset.prod_pos fun u _ ↦ by
      have : (1 : ℝ) < (s : ℝ) ^ (u + 1) :=
        one_lt_pow₀ (by exact_mod_cast (by omega : 1 < s)) (by omega)
      linarith
  rw [Nat.cast_mul, hcast1 (i + 1) (· + 1) (fun u _ ↦ Nat.one_le_pow _ s (by omega)),
    Nat.cast_mul, hcast1 (i + 1) (n - ·) (fun u _ ↦ Nat.one_le_pow _ s (by omega))] at hm
  rw [eq_div_iff hden_pos.ne']
  convert hm using 2
  rw [Nat.cast_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl

private lemma delta_prod_split {n s t i j : ℕ} (hs : 2 ≤ s) (hij : i ≤ j) (hj : j < n) :
    delta n s t j * (∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1)) =
      delta n s t i *
        ∏ u ∈ Finset.Icc (i + 1) j, ((s ^ (n - u - 1) * t + 1) * (s ^ (n - u) - 1)) := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one,
      Finset.prod_empty, mul_one]
  | succ k hk ih =>
    have hk_lt : k < n := by omega
    have ih' := ih hk_lt
    have hsplit : Finset.Icc (i + 1) (k + 1) =
        insert (k + 1) (Finset.Icc (i + 1) k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc (i + 1) k := by simp
    rw [hsplit, Finset.prod_insert hnot, Finset.prod_insert hnot]
    have hstep := delta_step_mul_sub_one (t := t) hs (by omega : k + 1 < n)
    calc
      delta n s t (k + 1) * ((s ^ (k + 2) - 1) * ∏ u ∈ Finset.Icc (i + 1) k, (s ^ (u + 1) - 1))
          = (delta n s t (k + 1) * (s ^ (k + 2) - 1)) *
              ∏ u ∈ Finset.Icc (i + 1) k, (s ^ (u + 1) - 1) := by ring
      _ = (delta n s t k * ((s ^ (n - 2 - k) * t + 1) * (s ^ (n - 1 - k) - 1))) *
            ∏ u ∈ Finset.Icc (i + 1) k, (s ^ (u + 1) - 1) := by rw [hstep]
      _ = ((s ^ (n - (k + 1) - 1) * t + 1) * (s ^ (n - (k + 1)) - 1)) *
            (delta n s t k * ∏ u ∈ Finset.Icc (i + 1) k, (s ^ (u + 1) - 1)) := by
            rw [show n - (k + 1) - 1 = n - 2 - k by omega,
              show n - (k + 1) = n - 1 - k by omega]
            ring
      _ = delta n s t i *
            (((s ^ (n - (k + 1) - 1) * t + 1) * (s ^ (n - (k + 1)) - 1)) *
              ∏ u ∈ Finset.Icc (i + 1) k, ((s ^ (n - u - 1) * t + 1) * (s ^ (n - u) - 1))) := by
            rw [ih']; ring

private lemma prod_Icc_sub_one_pos {s a b : ℕ} (hs : 2 ≤ s) :
    0 < ∏ u ∈ Finset.Icc a b, (s ^ (u + 1) - 1) :=
  Finset.prod_pos fun u _ ↦
    Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (by omega))

/-- Comparison characterization for `\eqref{1 new}` (`|Δ_i| ≥ |Δ_j|`) in product form. -/
theorem delta_ge_iff_prod_le {n s t i j : ℕ} (hs : 2 ≤ s) (hij : i ≤ j) (hj : j < n) :
    delta n s t j ≤ delta n s t i ↔
      ∏ u ∈ Finset.Icc (i + 1) j, ((s ^ (n - u - 1) * t + 1) * (s ^ (n - u) - 1)) ≤
        ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) := by
  have hden := prod_Icc_sub_one_pos (a := i + 1) (b := j) hs
  have hdi : 0 < delta n s t i := delta_pos hs (by omega)
  have hsp := delta_prod_split (t := t) hs hij hj
  constructor
  · intro hle
    have h1 : delta n s t j * ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) ≤
        delta n s t i * ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) :=
      Nat.mul_le_mul_right _ hle
    rw [hsp] at h1
    exact Nat.le_of_mul_le_mul_left h1 hdi
  · intro hle
    have h1 : delta n s t j * ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) ≤
        delta n s t i * ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) := by
      rw [hsp]; exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right h1 hden

/-- Comparison characterization for `\eqref{2 new}` (`|Δ_i| ≤ |Δ_j|`) in product form. -/
theorem delta_le_iff_prod_ge {n s t i j : ℕ} (hs : 2 ≤ s) (hij : i ≤ j) (hj : j < n) :
    delta n s t i ≤ delta n s t j ↔
      ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) ≤
        ∏ u ∈ Finset.Icc (i + 1) j, ((s ^ (n - u - 1) * t + 1) * (s ^ (n - u) - 1)) := by
  have hden := prod_Icc_sub_one_pos (a := i + 1) (b := j) hs
  have hdi : 0 < delta n s t i := delta_pos hs (by omega)
  have hsp := delta_prod_split (t := t) hs hij hj
  constructor
  · intro hle
    have h1 : delta n s t i * ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) ≤
        delta n s t j * ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) :=
      Nat.mul_le_mul_right _ hle
    rw [hsp] at h1
    exact Nat.le_of_mul_le_mul_left h1 hdi
  · intro hle
    have h1 : delta n s t i * ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) ≤
        delta n s t j * ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) := by
      rw [hsp]; exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right h1 hden

/-- Strict comparison characterization (`|Δ_j| < |Δ_i|`) in product form. -/
theorem delta_lt_iff_prod_lt {n s t i j : ℕ} (hs : 2 ≤ s) (hij : i ≤ j) (hj : j < n) :
    delta n s t j < delta n s t i ↔
      ∏ u ∈ Finset.Icc (i + 1) j, ((s ^ (n - u - 1) * t + 1) * (s ^ (n - u) - 1)) <
        ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) := by
  rw [← not_le, ← not_le, delta_le_iff_prod_ge hs hij hj]

/-- Reverse-indexed product identity `\eqref{1 new prel ter}` for `∏ u ∈ Icc (i+1) j`. -/
theorem prod_Icc_reflect_eq {n s t i j : ℕ} (hj : j < n) :
    ∏ u ∈ Finset.Icc (i + 1) j, ((s ^ (n - u - 1) * t + 1) * (s ^ (n - u) - 1)) =
      ∏ v ∈ Finset.Icc (n - j) (n - i - 1), ((s ^ (v - 1) * t + 1) * (s ^ v - 1)) := by
  by_cases h : i < j
  · refine Finset.prod_bij (fun u _ ↦ n - u) ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
    · intro u₁ hu₁ u₂ hu₂ hEq; simp only [Finset.mem_Icc] at hu₁ hu₂; omega
    · intro v hv; simp only [Finset.mem_Icc] at hv
      refine ⟨n - v, ?_, by omega⟩
      simp only [Finset.mem_Icc]; omega
    · intro u _; rfl
  · have h1 : Finset.Icc (i + 1) j = ∅ := Finset.Icc_eq_empty (by omega)
    have h2 : Finset.Icc (n - j) (n - i - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h1, h2, Finset.prod_empty, Finset.prod_empty]

end DeltaFunction

section IMaxDefinition

/-- Pasini's unimodal maximizer index $i_{\mathrm{max}}$ of $\delta_{n,s,t}$ (Section 2.1):
$\lfloor (2n - 2 + \log_s t)/3 \rfloor$ if $t \le s$, and
$\lceil (2n - 2 + \log_s t)/3 \rceil - 1$ if $s < t$. -/
noncomputable def iMax (n s t : ℕ) : ℕ :=
  if t ≤ s then
    Nat.floor ((2 * (n : ℝ) - 2 + Real.logb (s : ℝ) (t : ℝ)) / 3)
  else
    (Int.ceil ((2 * (n : ℝ) - 2 + Real.logb (s : ℝ) (t : ℝ)) / 3) - 1).toNat

/-- Definitional unfolding of `iMax`. -/
theorem iMax_def (n s t : ℕ) :
    iMax n s t =
      if t ≤ s then
        Nat.floor ((2 * (n : ℝ) - 2 + Real.logb (s : ℝ) (t : ℝ)) / 3)
      else
        (Int.ceil ((2 * (n : ℝ) - 2 + Real.logb (s : ℝ) (t : ℝ)) / 3) - 1).toNat := by
  rw [iMax]

/-- Exact natural-number division formula for `iMax n s t` in all five classical order cases. -/
theorem iMax_eq_div {n s t : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) :
    iMax n s t =
      if logHalfIndex s t = 0 then (2 * n - 2) / 3
      else if logHalfIndex s t = 1 then (4 * n - 3) / 6
      else (2 * n - 1) / 3 := by
  have hlog := logb_eq_logHalfIndex_div_two hs h
  have hle := logHalfIndex_le_four s t
  have hts_iff := t_le_s_iff_logHalfIndex hs h
  have hfloor (q a : ℕ) (h1 : 6 * a ≤ q) (h2 : q < 6 * (a + 1)) :
      Nat.floor ((q : ℝ) / 6) = a := by
    rw [Nat.floor_eq_iff (by positivity)]
    have h1' : (6 : ℝ) * a ≤ q := by exact_mod_cast h1
    have h2' : (q : ℝ) < 6 * ((a : ℝ) + 1) := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩
  have hceil (q a : ℕ) (h1 : 6 * a < q) (h2 : q ≤ 6 * (a + 1)) :
      (Int.ceil ((q : ℝ) / 6) - 1).toNat = a := by
    have hc : Int.ceil ((q : ℝ) / 6) = ((a + 1 : ℕ) : ℤ) := by
      rw [Int.ceil_eq_iff]
      have h1' : (6 : ℝ) * a < q := by exact_mod_cast h1
      have h2' : (q : ℝ) ≤ 6 * ((a : ℝ) + 1) := by exact_mod_cast h2
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [hc]
    omega
  have hcast : ∀ e : ℕ,
      (2 * (n : ℝ) - 2 + (e : ℝ) / 2) / 3 = ((4 * n - 4 + e : ℕ) : ℝ) / 6 := fun e ↦ by
    have h4 : 4 ≤ 4 * n := by omega
    rw [Nat.cast_add, Nat.cast_sub h4]
    push_cast
    ring
  rw [iMax_def, hlog, hcast]
  simp only [hts_iff]
  rcases Nat.lt_or_ge (logHalfIndex s t) 5 with h5 | h5
  · interval_cases he : logHalfIndex s t <;>
      simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, ite_true, ite_false]
    · exact hfloor _ _ (by omega) (by omega)
    · exact hfloor _ _ (by omega) (by omega)
    · exact hfloor _ _ (by omega) (by omega)
    · exact hceil _ _ (by omega) (by omega)
    · exact hceil _ _ (by omega) (by omega)
  · omega

/-- For `3 ≤ n`, `2 ≤ s`, and classical orders, `iMax n s t ≤ n - 2`. -/
theorem iMax_le_sub_two {n s t : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) :
    iMax n s t ≤ n - 2 := by
  rw [iMax_eq_div (by omega) hs h]
  split_ifs <;> omega

end IMaxDefinition

end Papers.arxiv_2105_12616
