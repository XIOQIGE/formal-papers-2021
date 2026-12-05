module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Yashina, A. G. Tatashev, M. J.
   Fomina, "Discrete two-contour system with co-directional movement", arXiv:2104.09544,
   https://arxiv.org/abs/2104.09544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_09544.CollapseCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intermediate-Load Limit Cycle and Average Velocity (Theorem 2 & Section 8)

This module formalizes Section 6 (Theorem 2) and Section 8 (Conclusion) of Yashina, Tatashev,
and Fomina (`arXiv:2104.09544`): when `n < l₁ + l₂` and `l₂ ≤ n - d`, from every admissible
initial state `x₀` the system enters a unique limit cycle of period `T = l₁ + l₂` containing
`(l₁, 0)` and `(0, l₂)`, on which both clusters travel `n` cells per period and have asymptotic
average velocities `v₁ = v₂ = n / (l₁ + l₂)`.

## Main declarations

- `Papers.«arxiv-2104.09544».theorem2_intermediate_cycle`: Theorem 2 on the intermediate-load
  regime `n < l₁ + l₂` and `l₂ ≤ n - d`, establishing convergence from any admissible `x₀` to
  the canonical `(l₁ + l₂)`-cycle and proving Equations `(5)` (`T = l₁ + l₂`) and `(6)`
  (`v₁ = v₂ = n / (l₁ + l₂)`).
- `Papers.«arxiv-2104.09544».theorem2_minimal_period`: Minimality of the period `T = l₁ + l₂`.
- `Papers.«arxiv-2104.09544».theorem2_minimalPeriod_eq`: Equality
  `Function.minimalPeriod (step d l₁ l₂) ((l₁ : ZMod n), 0) = l₁ + l₂`.
- `Papers.«arxiv-2104.09544».theorem2_same_periodicOrbit`: Uniqueness of the limit cycle across
  admissible initial states, showing both trajectories enter `((l₁ : ZMod n), 0)` and have equal
  `Function.periodicOrbit`.
- `Papers.«arxiv-2104.09544».conclusion_velocity_modes_three_regimes`: Section 8 synthesis across
  the three parameter regimes covered by Theorems 1–3 (`1`, `n / (l₁ + l₂)`, and `0`).

## Source correspondence

- Section 6, Theorem 2 (`archiv-2-CM.tex:173-210`): intermediate limit cycle of period
  `T = l₁ + l₂` and average velocity `v₁ = v₂ = n / (l₁ + l₂)`.
- Section 8, Conclusion (`archiv-2-CM.tex:235-240`): equality of cluster average velocities
  `v₁ = v₂`, independence from initial state `x₀`, and the three velocity values `0`,
  `n / (l₁ + l₂)`, and `1` (see `Papers/arxiv-2104.09544/VelocitySpectrum.lean` for the
  unconditional four-regime theorem across all `ValidParams`).

## Formalization notes

- In `archiv-2-CM.tex:174`, Theorem 2 states its hypothesis as `l₁ ≤ n - d` and `l₁ + l₂ > n`.
  Because `l₁ ≤ l₂`, when `l₂ > n - d` there are two subregimes:
  1. If `d < l₁ ≤ n - d < l₂` (Case 3 of `archiv-2-CM.tex:200`), `(d - 1, -1)` is an admissible
     collapse state (`lemma3_exists_isCollapseState_iff`), so every admissible trajectory collapses
     with `v₁ = v₂ = 0` (`theorem3_collapse_criterion`).
  2. If `l₁ ≤ d` and `l₂ > n - d` with `l₁ + l₂ > n` (subcase of Case 1 in
     `archiv-2-CM.tex:184`), the period can differ from `l₁ + l₂` (for example,
     `(n, d, l₁, l₂) = (4, 2, 2, 3)` has period `T = 6 ≠ 5` and velocity `2 / 3 ≠ 4 / 5`; see
     `README.md` (`## Formalization Notes`) and
     `Papers/arxiv-2104.09544/ErrataCounterexamples.lean`).
  Accordingly, `theorem2_intermediate_cycle` states the exact hypothesis `n < l₁ + l₂` and
  `l₂ ≤ n - d` under which Equations `(5)` and `(6)` hold universally.
-/

namespace Papers.arxiv_2104_09544

open Filter Topology

public section

/-! ### Cumulative distance identities along trajectory segments -/

private lemma both_advance_segment_dist {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (k : ℕ)
    (hfree : ∀ j < k, ¬delayed1 d l₂ (x₀.1 + (j : ZMod n), x₀.2 + (j : ZMod n)) ∧
      ¬delayed2 d l₁ (x₀.1 + (j : ZMod n), x₀.2 + (j : ZMod n))) :
    dist1 d l₁ l₂ x₀ k = k ∧ dist2 d l₁ l₂ x₀ k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hd1_k, hd2_k⟩ := ih (fun j hj ↦ hfree j (Nat.lt_succ_of_lt hj))
    have hcur := both_advance_segment d l₁ l₂ x₀ k (fun j hj ↦ hfree j (Nat.lt_succ_of_lt hj))
    obtain ⟨hnd1, hnd2⟩ := hfree k (Nat.lt_succ_self k)
    rw [dist1_succ, dist2_succ, hcur, ite_eq_right (fun h ↦ False.elim (hnd1 h)),
      ite_eq_right (fun h ↦ False.elim (hnd2 h))]
    omega

private lemma fst_hold_snd_advance_dist {n : ℕ} (d l₁ l₂ : ℕ) (a y₀ : ZMod n) (k : ℕ)
    (hseg : ∀ j < k, delayed1 d l₂ (a, y₀ + (j : ZMod n)) ∧
      ¬delayed2 d l₁ (a, y₀ + (j : ZMod n))) :
    dist1 d l₁ l₂ (a, y₀) k = 0 ∧ dist2 d l₁ l₂ (a, y₀) k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hd1_k, hd2_k⟩ := ih (fun j hj ↦ hseg j (Nat.lt_succ_of_lt hj))
    have hcur := fst_hold_snd_advance d l₁ l₂ a y₀ k (fun j hj ↦ hseg j (Nat.lt_succ_of_lt hj))
    obtain ⟨hd1, hnd2⟩ := hseg k (Nat.lt_succ_self k)
    rw [dist1_succ, dist2_succ, hcur, ite_eq_right (fun h ↦ False.elim (hnd2 h))]
    simp only [hd1, ↓reduceIte]
    omega

private lemma fst_advance_snd_hold_dist {n : ℕ} (d l₁ l₂ : ℕ) (x₀ b : ZMod n) (k : ℕ)
    (hseg : ∀ j < k, ¬delayed1 d l₂ (x₀ + (j : ZMod n), b) ∧
      delayed2 d l₁ (x₀ + (j : ZMod n), b)) :
    dist1 d l₁ l₂ (x₀, b) k = k ∧ dist2 d l₁ l₂ (x₀, b) k = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hd1_k, hd2_k⟩ := ih (fun j hj ↦ hseg j (Nat.lt_succ_of_lt hj))
    have hcur := fst_advance_snd_hold d l₁ l₂ x₀ b k (fun j hj ↦ hseg j (Nat.lt_succ_of_lt hj))
    obtain ⟨hnd1, hd2⟩ := hseg k (Nat.lt_succ_self k)
    rw [dist1_succ, dist2_succ, hcur, ite_eq_right (fun h ↦ False.elim (hnd1 h))]
    simp only [hd2, ↓reduceIte]
    omega

private lemma zmod_natCast_val_lt_aux {n k : ℕ} (hk : k < n) : ((k : ZMod n)).val = k := by
  have : NeZero n := ⟨by omega⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

private lemma zmod_natCast_ne_neg_one_aux {n k : ℕ} (hn : 2 ≤ n) (hk : k + 1 < n) :
    ((k : ZMod n)) ≠ -1 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  rw [zmod_eq_neg_one_iff hn, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at h
  omega

private lemma zmod_natCast_ne_d_sub_one_aux {n d k : ℕ} (hd1 : 0 < d) (hd2 : d < n) (hk : k < n)
    (hne : k + 1 ≠ d) : ((k : ZMod n)) ≠ (d : ZMod n) - 1 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk, zmod_val_d_sub_one hd1 hd2] at hval
  omega

private lemma not_delayed1_natCast_aux {n d l₂ k : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n)
    (hk : k + 1 < n) (hne : k + 1 ≠ d) (y : ZMod n) :
    ¬delayed1 d l₂ ((k : ZMod n), y) := by
  simp only [delayed1_iff, atNode1_iff, atNode2_iff]
  rintro (⟨h1, _⟩ | ⟨h2, _⟩)
  · exact zmod_natCast_ne_neg_one_aux hn hk h1
  · exact zmod_natCast_ne_d_sub_one_aux hd1 hd2 (by omega) hne h2

private lemma not_delayed2_natCast_aux {n d l₁ k : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n)
    (hk : k + 1 < n) (hne : k + 1 ≠ d) (x : ZMod n) :
    ¬delayed2 d l₁ (x, (k : ZMod n)) := by
  simp only [delayed2_iff, atNode1_iff, atNode2_iff]
  rintro (⟨h1, _⟩ | ⟨h2, _⟩)
  · exact zmod_natCast_ne_neg_one_aux hn hk h1
  · exact zmod_natCast_ne_d_sub_one_aux hd1 hd2 (by omega) hne h2

/-! ### Cycle segments between `(l₁, 0)`, `(0, l₂)`, and canonical post-delay states -/

private lemma not_delayed2_l₁_add_j_j {n d l₁ j : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n)
    (hjn : j + 1 < n) (hl₁_j_n : l₁ + j < n) (hd_lt_l₁ : d < l₁) :
    ¬delayed2 d l₁ (((l₁ + j : ℕ) : ZMod n), (j : ZMod n)) := by
  by_cases hjd : j + 1 = d
  · simp only [delayed2_iff, atNode1_iff, atNode2_iff]
    rintro (⟨ha1, _⟩ | ⟨_, ho2 | ha2⟩)
    · exact zmod_natCast_ne_neg_one_aux hn hjn ha1
    · rw [occupiesNode2_iff] at ho2
      have hsub : (((l₁ + j : ℕ) : ZMod n)) - (d : ZMod n) =
          (((l₁ + j - d : ℕ) : ZMod n)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      rw [hsub, zmod_natCast_val_lt_aux (by omega)] at ho2
      omega
    · exact zmod_natCast_ne_d_sub_one_aux hd1 hd2 hl₁_j_n (by omega) ha2
  · exact not_delayed2_natCast_aux hn hd1 hd2 hjn hjd _

private lemma not_delayed1_j_l₂_add_j {n d l₂ j : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n)
    (hl₂ : l₂ < n) (hjn : j + 1 < n) (hd_lt_l₂ : d < l₂) :
    ¬delayed1 d l₂ ((j : ZMod n), ((l₂ + j : ℕ) : ZMod n)) := by
  by_cases hjd : j + 1 = d
  · simp only [delayed1_iff, atNode1_iff, atNode2_iff]
    rintro (⟨ha1, _⟩ | ⟨_, ho2⟩)
    · exact zmod_natCast_ne_neg_one_aux hn hjn ha1
    · rw [occupiesNode2_iff] at ho2
      have hsub : (((l₂ + j : ℕ) : ZMod n)) - (d : ZMod n) =
          (((l₂ + j - d : ℕ) : ZMod n)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      rw [hsub, zmod_natCast_val_lt_aux (by omega)] at ho2
      omega
  · exact not_delayed1_natCast_aux hn hd1 hd2 hjn hjd _

private lemma validParams_bounds {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂) :
    2 ≤ n ∧ 0 < d ∧ d < n ∧ d ≤ n ∧ 0 < l₁ ∧ l₁ ≤ l₂ ∧ l₁ < n ∧ l₂ < n :=
  ⟨hp.two_le_n, hp.d_pos, hp.d_lt_n, le_of_lt hp.d_lt_n, hp.l₁_pos, hp.l₁_le_l₂,
    lt_of_le_of_lt hp.l₁_le_l₂ hp.l₂_lt_n, hp.l₂_lt_n⟩

/-- When `n < l₁ + l₂` and `l₂ ≤ n - d`, the trajectory from `(l₁, 0)` reaches `(0, l₂)` in `l₂`
steps, with cluster 1 advancing `n - l₁` cells and cluster 2 advancing `l₂` cells. -/
private lemma cycle_l₁_zero_to_zero_l₂ {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hgt : n < l₁ + l₂) (hle_nd : l₂ ≤ n - d) :
    traj d l₁ l₂ ((l₁ : ZMod n), 0) l₂ = (0, (l₂ : ZMod n)) ∧
      dist1 d l₁ l₂ ((l₁ : ZMod n), 0) l₂ = n - l₁ ∧
      dist2 d l₁ l₂ ((l₁ : ZMod n), 0) l₂ = l₂ := by
  obtain ⟨hn, hd1, hd2, hd_le_n, hl₁_pos, hl₁_le_l₂, _, hl₂⟩ := validParams_bounds hp
  have h2d := hp.two_d_le
  have hseg1 : ∀ j < n - 1 - l₁,
      ¬delayed1 d l₂ (((l₁ : ZMod n), (0 : ZMod n)).1 + (j : ZMod n),
        ((l₁ : ZMod n), (0 : ZMod n)).2 + (j : ZMod n)) ∧
      ¬delayed2 d l₁ (((l₁ : ZMod n), (0 : ZMod n)).1 + (j : ZMod n),
        ((l₁ : ZMod n), (0 : ZMod n)).2 + (j : ZMod n)) := by
    intro j hj
    dsimp only
    have hcast : (l₁ : ZMod n) + (j : ZMod n) = (((l₁ + j : ℕ) : ZMod n)) := by
      push_cast
      ring
    rw [hcast, zero_add]
    exact ⟨not_delayed1_natCast_aux hn hd1 hd2 (by omega) (by omega) _,
      not_delayed2_l₁_add_j_j hn hd1 hd2 (by omega) (by omega) (by omega)⟩
  have h1 := both_advance_segment d l₁ l₂ ((l₁ : ZMod n), (0 : ZMod n)) (n - 1 - l₁) hseg1
  obtain ⟨hd1_1, hd2_1⟩ :=
    both_advance_segment_dist d l₁ l₂ ((l₁ : ZMod n), (0 : ZMod n)) (n - 1 - l₁) hseg1
  have hstate1 :
      traj d l₁ l₂ ((l₁ : ZMod n), 0) (n - 1 - l₁) =
        (-1, (((n - 1 - l₁ : ℕ) : ZMod n))) := by
    rw [h1]
    ext
    · dsimp only
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
      ring
    · simp
  have hseg2 : ∀ j < l₁ + l₂ - n,
      delayed1 d l₂ (-1, (((n - 1 - l₁ : ℕ) : ZMod n)) + (j : ZMod n)) ∧
      ¬delayed2 d l₁ (-1, (((n - 1 - l₁ : ℕ) : ZMod n)) + (j : ZMod n)) := by
    intro j hj
    have hcast :
        (((n - 1 - l₁ : ℕ) : ZMod n)) + (j : ZMod n) =
          (((n - 1 - l₁ + j : ℕ) : ZMod n)) := by
      push_cast
      ring
    rw [hcast]
    refine ⟨?_, ?_⟩
    · simp only [delayed1_iff, atNode1_iff]
      refine Or.inl ⟨trivial, ?_⟩
      rw [occupiesNode1_iff, zmod_natCast_val_lt_aux (by omega)]
      omega
    · simp only [delayed2_iff, atNode1_iff, atNode2_iff]
      rintro (⟨ha1, _⟩ | ⟨ha2, ho2 | ha2'⟩)
      · exact zmod_natCast_ne_neg_one_aux hn (by omega) ha1
      · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
        omega
      · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
          ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2'⟩
  have h2 := fst_hold_snd_advance d l₁ l₂ (-1)
    (((n - 1 - l₁ : ℕ) : ZMod n)) (l₁ + l₂ - n) hseg2
  obtain ⟨hd1_2, hd2_2⟩ := fst_hold_snd_advance_dist d l₁ l₂ (-1)
    (((n - 1 - l₁ : ℕ) : ZMod n)) (l₁ + l₂ - n) hseg2
  have hstate2 :
      traj d l₁ l₂ ((l₁ : ZMod n), 0) (n - 1 - l₁ + (l₁ + l₂ - n)) =
        (-1, (l₂ : ZMod n) - 1) := by
    rw [traj_add, hstate1, h2]
    ext
    · rfl
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_add, Nat.cast_one]
      ring
  have hnd1_3 : ¬delayed1 d l₂ (-1, (l₂ : ZMod n) - 1) := by
    simp only [delayed1_iff, atNode1_iff, atNode2_iff]
    rintro (⟨_, ho2⟩ | ⟨ha2, _⟩)
    · rw [occupiesNode1_iff, zmod_val_d_sub_one (by omega) hl₂] at ho2
      omega
    · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
        ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2⟩
  have hnd2_3 : ¬delayed2 d l₁ (-1, (l₂ : ZMod n) - 1) := by
    simp only [delayed2_iff, atNode1_iff, atNode2_iff]
    rintro (⟨ha1, _⟩ | ⟨ha2, ho2 | ha2'⟩)
    · have h0 : (l₂ : ZMod n) = 0 := by
        calc
          (l₂ : ZMod n) = ((l₂ : ZMod n) - 1) + 1 := by ring
          _ = (-1) + 1 := by rw [ha1]
          _ = 0 := by ring
      have hval := congrArg ZMod.val h0
      rw [zmod_natCast_val_lt_aux hl₂, ZMod.val_zero] at hval
      omega
    · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
      omega
    · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
        ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2'⟩
  have hsteps : n - 1 - l₁ + (l₁ + l₂ - n) + 1 = l₂ := by omega
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => arg 5; rw [← hsteps]
    rw [traj_succ, hstate2]
    ext
    · rw [step_fst_of_not_delayed1 hnd1_3]
      ring
    · rw [step_snd_of_not_delayed2 hnd2_3]
      ring
  · conv_lhs => arg 5; rw [← hsteps]
    rw [dist1_succ, hstate2, ite_eq_right (fun h ↦ False.elim (hnd1_3 h)), dist1_add, hstate1,
      hd1_1, hd1_2]
    omega
  · conv_lhs => arg 5; rw [← hsteps]
    rw [dist2_succ, hstate2, ite_eq_right (fun h ↦ False.elim (hnd2_3 h)), dist2_add, hstate1,
      hd2_1, hd2_2]
    omega

private lemma validParams_cycle_unpack {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hgt : n < l₁ + l₂) (hle_nd : l₂ ≤ n - d) :
    2 ≤ n ∧ 0 < d ∧ d < n ∧ d ≤ n ∧ d ≤ n - d ∧ (n - d) + d = n ∧
      0 < l₁ ∧ l₁ ≤ l₂ ∧ l₂ < n ∧ d < l₁ := by
  have hd_le_n : d ≤ n := le_of_lt hp.d_lt_n
  have hd_add : (n - d) + d = n := Nat.sub_add_cancel hd_le_n
  have hl₁_le_l₂ : l₁ ≤ l₂ := hp.l₁_le_l₂
  exact ⟨hp.two_le_n, hp.d_pos, hp.d_lt_n, hd_le_n, hp.d_le_n_sub_d, hd_add,
    hp.l₁_pos, hl₁_le_l₂, hp.l₂_lt_n, by omega⟩

/-- When `n < l₁ + l₂` and `l₂ ≤ n - d`, the trajectory from `(0, l₂)` reaches `(l₁, 0)` in `l₁`
steps, with cluster 1 advancing `l₁` cells and cluster 2 advancing `n - l₂` cells. -/
private lemma cycle_zero_l₂_to_l₁_zero {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hgt : n < l₁ + l₂) (hle_nd : l₂ ≤ n - d) :
    traj d l₁ l₂ (0, (l₂ : ZMod n)) l₁ = ((l₁ : ZMod n), 0) ∧
      dist1 d l₁ l₂ (0, (l₂ : ZMod n)) l₁ = l₁ ∧
      dist2 d l₁ l₂ (0, (l₂ : ZMod n)) l₁ = n - l₂ := by
  obtain ⟨hn, hd1, hd2, hd_le_n, _, hd_add, hl₁_pos, hl₁_le_l₂, hl₂, hd_lt_l₁⟩ :=
    validParams_cycle_unpack hp hgt hle_nd
  have hseg1 : ∀ j < n - 1 - l₂,
      ¬delayed1 d l₂ (((0 : ZMod n), (l₂ : ZMod n)).1 + (j : ZMod n),
        ((0 : ZMod n), (l₂ : ZMod n)).2 + (j : ZMod n)) ∧
      ¬delayed2 d l₁ (((0 : ZMod n), (l₂ : ZMod n)).1 + (j : ZMod n),
        ((0 : ZMod n), (l₂ : ZMod n)).2 + (j : ZMod n)) := by
    intro j hj
    dsimp only
    have hcast : (l₂ : ZMod n) + (j : ZMod n) = (((l₂ + j : ℕ) : ZMod n)) := by
      push_cast
      ring
    rw [zero_add, hcast]
    exact ⟨not_delayed1_j_l₂_add_j hn hd1 hd2 (by omega) (by omega) (by omega),
      not_delayed2_natCast_aux hn hd1 hd2 (by omega) (by omega) _⟩
  have h1 := both_advance_segment d l₁ l₂ ((0 : ZMod n), (l₂ : ZMod n)) (n - 1 - l₂) hseg1
  obtain ⟨hd1_1, hd2_1⟩ :=
    both_advance_segment_dist d l₁ l₂ ((0 : ZMod n), (l₂ : ZMod n)) (n - 1 - l₂) hseg1
  have hstate1 :
      traj d l₁ l₂ (0, (l₂ : ZMod n)) (n - 1 - l₂) =
        ((((n - 1 - l₂ : ℕ) : ZMod n)), -1) := by
    rw [h1]
    ext
    · simp
    · dsimp only
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
      ring
  have hseg2 : ∀ j < l₁ + l₂ - n,
      ¬delayed1 d l₂ ((((n - 1 - l₂ : ℕ) : ZMod n)) + (j : ZMod n), -1) ∧
      delayed2 d l₁ ((((n - 1 - l₂ : ℕ) : ZMod n)) + (j : ZMod n), -1) := by
    intro j hj
    have hcast :
        (((n - 1 - l₂ : ℕ) : ZMod n)) + (j : ZMod n) =
          (((n - 1 - l₂ + j : ℕ) : ZMod n)) := by
      push_cast
      ring
    rw [hcast]
    have hl₂_le_sub : l₂ ≤ n - 1 := by omega
    have hlt_l₁ : n - 1 - l₂ + j + 1 < l₁ := by omega
    have hlt_n : n - 1 - l₂ + j + 1 < n := by omega
    refine ⟨?_, ?_⟩
    · by_cases hjd : n - 1 - l₂ + j + 1 = d
      · simp only [delayed1_iff, atNode1_iff, atNode2_iff]
        rintro (⟨ha1, _⟩ | ⟨_, ho2⟩)
        · exact zmod_natCast_ne_neg_one_aux hn hlt_n ha1
        · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
          omega
      · exact not_delayed1_natCast_aux hn hd1 hd2 hlt_n hjd _
    · simp only [delayed2_iff, atNode1_iff]
      refine Or.inl ⟨trivial, Or.inl ?_⟩
      rw [occupiesNode1_iff, zmod_natCast_val_lt_aux (by omega)]
      exact hlt_l₁
  have h2 := fst_advance_snd_hold d l₁ l₂
    (((n - 1 - l₂ : ℕ) : ZMod n)) (-1) (l₁ + l₂ - n) hseg2
  obtain ⟨hd1_2, hd2_2⟩ := fst_advance_snd_hold_dist d l₁ l₂
    (((n - 1 - l₂ : ℕ) : ZMod n)) (-1) (l₁ + l₂ - n) hseg2
  have hstate2 :
      traj d l₁ l₂ (0, (l₂ : ZMod n)) (n - 1 - l₂ + (l₁ + l₂ - n)) =
        ((l₁ : ZMod n) - 1, -1) := by
    rw [traj_add, hstate1, h2]
    ext
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_add, Nat.cast_one]
      ring
    · rfl
  have hnd1_3 : ¬delayed1 d l₂ ((l₁ : ZMod n) - 1, -1) := by
    simp only [delayed1_iff, atNode1_iff, atNode2_iff]
    rintro (⟨ha1, _⟩ | ⟨_, ho2⟩)
    · have h0 : (l₁ : ZMod n) = 0 := by
        calc
          (l₁ : ZMod n) = ((l₁ : ZMod n) - 1) + 1 := by ring
          _ = (-1) + 1 := by rw [ha1]
          _ = 0 := by ring
      have hval := congrArg ZMod.val h0
      rw [zmod_natCast_val_lt_aux (by omega), ZMod.val_zero] at hval
      omega
    · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
      omega
  have hnd2_3 : ¬delayed2 d l₁ ((l₁ : ZMod n) - 1, -1) := by
    simp only [delayed2_iff, atNode1_iff, atNode2_iff]
    rintro (⟨_, ho1 | ha1⟩ | ⟨ha2, _⟩)
    · rw [occupiesNode1_iff, zmod_val_d_sub_one hl₁_pos (by omega)] at ho1
      omega
    · have h0 : (l₁ : ZMod n) = 0 := by
        calc
          (l₁ : ZMod n) = ((l₁ : ZMod n) - 1) + 1 := by ring
          _ = (-1) + 1 := by rw [ha1]
          _ = 0 := by ring
      have hval := congrArg ZMod.val h0
      rw [zmod_natCast_val_lt_aux (by omega), ZMod.val_zero] at hval
      omega
    · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
        ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2⟩
  have hsteps : n - 1 - l₂ + (l₁ + l₂ - n) + 1 = l₁ := by omega
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => arg 5; rw [← hsteps]
    rw [traj_succ, hstate2]
    ext
    · rw [step_fst_of_not_delayed1 hnd1_3]
      ring
    · rw [step_snd_of_not_delayed2 hnd2_3]
      ring
  · conv_lhs => arg 5; rw [← hsteps]
    rw [dist1_succ, hstate2, ite_eq_right (fun h ↦ False.elim (hnd1_3 h)), dist1_add, hstate1,
      hd1_1, hd1_2]
    omega
  · conv_lhs => arg 5; rw [← hsteps]
    rw [dist2_succ, hstate2, ite_eq_right (fun h ↦ False.elim (hnd2_3 h)), dist2_add, hstate1,
      hd2_1, hd2_2]
    omega

/-- From `(d + l₁, d)`, when `n < l₁ + l₂` and `l₂ ≤ n - d`, the trajectory reaches `(0, l₂)`. -/
private lemma cycle_d_add_l₁_to_zero_l₂ {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hgt : n < l₁ + l₂) (hle_nd : l₂ ≤ n - d) :
    ∃ k, traj d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) k = (0, (l₂ : ZMod n)) := by
  obtain ⟨hn, hd1, hd2, hd_le_n, h2d, hd_add, hl₁_pos, hl₁_le_l₂, hl₂, hd_lt_l₁⟩ :=
    validParams_cycle_unpack hp hgt hle_nd
  obtain ⟨hstep_12, _, _⟩ := cycle_l₁_zero_to_zero_l₂ hp hgt hle_nd
  by_cases hlt_nd : l₁ < n - d
  · have hseg := both_advance_segment d l₁ l₂ ((l₁ : ZMod n), (0 : ZMod n)) d (by
      intro j hj
      dsimp only
      have hcast : (l₁ : ZMod n) + (j : ZMod n) = (((l₁ + j : ℕ) : ZMod n)) := by
        push_cast
        ring
      rw [hcast, zero_add]
      have hlt_n : l₁ + j + 1 < n := by omega
      have hne_d : l₁ + j + 1 ≠ d := by omega
      exact ⟨not_delayed1_natCast_aux hn hd1 hd2 hlt_n hne_d _,
        not_delayed2_l₁_add_j_j hn hd1 hd2 (by omega) (by omega) (by omega)⟩)
    have hstate_d :
        traj d l₁ l₂ ((l₁ : ZMod n), 0) d = ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) := by
      rw [hseg]
      ext <;> (dsimp only; ring)
    refine ⟨l₂ - d, ?_⟩
    rw [← hstate_d, ← traj_add, Nat.add_sub_of_le (by omega), hstep_12]
  · have hl₁_eq : l₁ = n - d := by omega
    have hl₂_eq : l₂ = n - d := by omega
    have h2d_lt : 2 * d < n := by omega
    have h2d_add : (n - 2 * d) + 2 * d = n := by omega
    have hd_l₁_zero : (d : ZMod n) + (l₁ : ZMod n) = 0 := by
      calc
        (d : ZMod n) + (l₁ : ZMod n) = (((d + l₁ : ℕ) : ZMod n)) := by push_cast; ring
        _ = (n : ZMod n) := by congr 1; omega
        _ = 0 := ZMod.natCast_self n
    have hseg1 := both_advance_segment d l₁ l₂ ((0 : ZMod n), (d : ZMod n)) (d - 1) (by
      intro j hj
      dsimp only
      have hcast : (d : ZMod n) + (j : ZMod n) = (((d + j : ℕ) : ZMod n)) := by
        push_cast
        ring
      rw [zero_add, hcast]
      exact ⟨not_delayed1_natCast_aux hn hd1 hd2 (by omega) (by omega) _,
        not_delayed2_natCast_aux hn hd1 hd2 (by omega) (by omega) _⟩)
    have hstate1 :
        traj d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) (d - 1) =
          ((d : ZMod n) - 1, (((2 * d - 1 : ℕ) : ZMod n))) := by
      rw [hd_l₁_zero, hseg1]
      ext
      · dsimp only
        rw [Nat.cast_sub (by omega), Nat.cast_one, zero_add]
      · dsimp only
        rw [← Nat.cast_add]
        congr 1
        omega
    have hseg2 := fst_hold_snd_advance d l₁ l₂ ((d : ZMod n) - 1)
      (((2 * d - 1 : ℕ) : ZMod n)) (n - 2 * d) (by
        intro j hj
        have hcast :
            (((2 * d - 1 : ℕ) : ZMod n)) + (j : ZMod n) =
              (((2 * d - 1 + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        rw [hcast]
        refine ⟨?_, ?_⟩
        · simp only [delayed1_iff, atNode2_iff]
          refine Or.inr ⟨trivial, ?_⟩
          rw [occupiesNode2_iff]
          have hsub : (((2 * d - 1 + j : ℕ) : ZMod n)) - (d : ZMod n) =
              (((d - 1 + j : ℕ) : ZMod n)) := by
            have hnat : 2 * d - 1 + j = (d - 1 + j) + d := by omega
            rw [hnat, Nat.cast_add]
            ring
          rw [hsub, zmod_natCast_val_lt_aux (by omega)]
          omega
        · exact not_delayed2_natCast_aux hn hd1 hd2 (by omega) (by omega) _)
    have hstate2 :
        traj d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) (d - 1 + (n - 2 * d)) =
          ((d : ZMod n) - 1, -1) := by
      rw [traj_add, hstate1, hseg2]
      ext
      · rfl
      · dsimp only
        have hnat : 2 * d - 1 + (n - 2 * d) = n - 1 := by omega
        rw [← Nat.cast_add, hnat, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
        ring
    have hseg3 := fst_advance_snd_hold d l₁ l₂ ((d : ZMod n) - 1) (-1) (n - 2 * d) (by
      intro j hj
      have hcast : ((d : ZMod n) - 1) + (j : ZMod n) = (((d - 1 + j : ℕ) : ZMod n)) := by
        have hnat : (d - 1 + j) + 1 = d + j := by omega
        calc
          (d : ZMod n) - 1 + (j : ZMod n) = (d : ZMod n) + (j : ZMod n) - 1 := by ring
          _ = (((d + j : ℕ) : ZMod n)) - 1 := by push_cast; ring
          _ = (((d - 1 + j : ℕ) : ZMod n)) := by
            rw [← hnat, Nat.cast_add, Nat.cast_one]
            ring
      rw [hcast]
      refine ⟨?_, ?_⟩
      · by_cases hj0 : j = 0
        · subst hj0
          simp only [delayed1_iff, atNode1_iff, atNode2_iff]
          rintro (⟨ha1, _⟩ | ⟨_, ho2⟩)
          · have ha1' : (d : ZMod n) - 1 = -1 := by
              rw [Nat.add_zero, Nat.cast_sub (by omega), Nat.cast_one] at ha1
              exact ha1
            exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
              ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha1'.symm⟩
          · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
            omega
        · exact not_delayed1_natCast_aux hn hd1 hd2 (by omega) (by omega) _
      · simp only [delayed2_iff, atNode1_iff]
        refine Or.inl ⟨trivial, Or.inl ?_⟩
        rw [occupiesNode1_iff, zmod_natCast_val_lt_aux (by omega)]
        omega)
    have hstate3 :
        traj d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n))
          (d - 1 + (n - 2 * d) + (n - 2 * d)) = ((l₁ : ZMod n) - 1, -1) := by
      rw [traj_add, hstate2, hseg3]
      ext
      · dsimp only
        have hnat : d + (n - 2 * d) = l₁ := by omega
        calc
          (d : ZMod n) - 1 + ((n - 2 * d : ℕ) : ZMod n) =
              ((d : ZMod n) + ((n - 2 * d : ℕ) : ZMod n)) - 1 := by ring
          _ = (((d + (n - 2 * d) : ℕ) : ZMod n)) - 1 := by push_cast; ring
          _ = (l₁ : ZMod n) - 1 := by rw [hnat]
      · rfl
    have hnd1_4 : ¬delayed1 d l₂ ((l₁ : ZMod n) - 1, -1) := by
      simp only [delayed1_iff, atNode1_iff, atNode2_iff]
      rintro (⟨ha1, _⟩ | ⟨_, ho2⟩)
      · have h0 : (l₁ : ZMod n) = 0 := by
          calc
            (l₁ : ZMod n) = ((l₁ : ZMod n) - 1) + 1 := by ring
            _ = (-1) + 1 := by rw [ha1]
            _ = 0 := by ring
        have hval := congrArg ZMod.val h0
        rw [zmod_natCast_val_lt_aux (by omega), ZMod.val_zero] at hval
        omega
      · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
        omega
    have hnd2_4 : ¬delayed2 d l₁ ((l₁ : ZMod n) - 1, -1) := by
      simp only [delayed2_iff, atNode1_iff, atNode2_iff]
      rintro (⟨_, ho1 | ha1⟩ | ⟨ha2, _⟩)
      · rw [occupiesNode1_iff, zmod_val_d_sub_one hl₁_pos (by omega)] at ho1
        omega
      · have h0 : (l₁ : ZMod n) = 0 := by
          calc
            (l₁ : ZMod n) = ((l₁ : ZMod n) - 1) + 1 := by ring
            _ = (-1) + 1 := by rw [ha1]
            _ = 0 := by ring
        have hval := congrArg ZMod.val h0
        rw [zmod_natCast_val_lt_aux (by omega), ZMod.val_zero] at hval
        omega
      · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
          ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2⟩
    have hstate4 :
        traj d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n))
          (d - 1 + (n - 2 * d) + (n - 2 * d) + 1) = ((l₁ : ZMod n), 0) := by
      rw [traj_succ, hstate3]
      ext
      · rw [step_fst_of_not_delayed1 hnd1_4]
        ring
      · rw [step_snd_of_not_delayed2 hnd2_4]
        ring
    refine ⟨d - 1 + (n - 2 * d) + (n - 2 * d) + 1 + l₂, ?_⟩
    rw [traj_add, hstate4, hstep_12]

/-- From `(d, d + l₂)`, when `n < l₁ + l₂` and `l₂ ≤ n - d`, the trajectory reaches `(l₁, 0)`. -/
private lemma cycle_d_add_l₂_to_l₁_zero {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hgt : n < l₁ + l₂) (hle_nd : l₂ ≤ n - d) :
    ∃ k, traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) k = ((l₁ : ZMod n), 0) := by
  obtain ⟨hn, hd1, hd2, hd_le_n, h2d, hd_add, hl₁_pos, hl₁_le_l₂, hl₂, hd_lt_l₁⟩ :=
    validParams_cycle_unpack hp hgt hle_nd
  have hd_le_l₁ : d ≤ l₁ := le_of_lt hd_lt_l₁
  obtain ⟨hstep_21, _, _⟩ := cycle_zero_l₂_to_l₁_zero hp hgt hle_nd
  by_cases hlt_nd : l₂ < n - d
  · have hseg := both_advance_segment d l₁ l₂ ((0 : ZMod n), (l₂ : ZMod n)) d (by
      intro j hj
      dsimp only
      have hcast : (l₂ : ZMod n) + (j : ZMod n) = (((l₂ + j : ℕ) : ZMod n)) := by
        push_cast
        ring
      rw [zero_add, hcast]
      have hlt_n : l₂ + j + 1 < n := by omega
      have hne_d : l₂ + j + 1 ≠ d := by omega
      exact ⟨not_delayed1_j_l₂_add_j (d := d) hn hd1 hd2 (by omega) (by omega) (by omega),
        not_delayed2_natCast_aux hn hd1 hd2 hlt_n hne_d _⟩)
    have hstate_d :
        traj d l₁ l₂ ((0 : ZMod n), (l₂ : ZMod n)) d =
          ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) := by
      rw [hseg]
      ext <;> (dsimp only; ring)
    refine ⟨l₁ - d, ?_⟩
    rw [← hstate_d, ← traj_add, Nat.add_sub_of_le hd_le_l₁, hstep_21]
  · have hl₂_eq : l₂ = n - d := by omega
    have h2d_lt : 2 * d < n := by omega
    have h2d_add : (n - 2 * d) + 2 * d = n := by omega
    have hd_l₂_zero : (d : ZMod n) + (l₂ : ZMod n) = 0 := by
      calc
        (d : ZMod n) + (l₂ : ZMod n) = (((d + l₂ : ℕ) : ZMod n)) := by push_cast; ring
        _ = (n : ZMod n) := by congr 1; omega
        _ = 0 := ZMod.natCast_self n
    have hseg1 := both_advance_segment d l₁ l₂ ((d : ZMod n), (0 : ZMod n)) (d - 1) (by
      intro j hj
      dsimp only
      have hcast : (d : ZMod n) + (j : ZMod n) = (((d + j : ℕ) : ZMod n)) := by
        push_cast
        ring
      rw [hcast, zero_add]
      exact ⟨not_delayed1_natCast_aux hn hd1 hd2 (by omega) (by omega) _,
        not_delayed2_natCast_aux hn hd1 hd2 (by omega) (by omega) _⟩)
    have hstate1 :
        traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) (d - 1) =
          ((((2 * d - 1 : ℕ) : ZMod n)), (d : ZMod n) - 1) := by
      rw [hd_l₂_zero, hseg1]
      ext
      · dsimp only
        rw [← Nat.cast_add]
        congr 1
        omega
      · dsimp only
        rw [Nat.cast_sub (by omega), Nat.cast_one, zero_add]
    have hseg2 := fst_advance_snd_hold d l₁ l₂ (((2 * d - 1 : ℕ) : ZMod n))
      ((d : ZMod n) - 1) (l₁ - d) (by
        intro j hj
        have hcast :
            (((2 * d - 1 : ℕ) : ZMod n)) + (j : ZMod n) =
              (((2 * d - 1 + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        rw [hcast]
        refine ⟨not_delayed1_natCast_aux hn hd1 hd2 (by omega) (by omega) _, ?_⟩
        simp only [delayed2_iff, atNode2_iff]
        refine Or.inr ⟨trivial, Or.inl ?_⟩
        rw [occupiesNode2_iff]
        have hsub : (((2 * d - 1 + j : ℕ) : ZMod n)) - (d : ZMod n) =
            (((d - 1 + j : ℕ) : ZMod n)) := by
          have hnat : 2 * d - 1 + j = (d - 1 + j) + d := by omega
          rw [hnat, Nat.cast_add]
          ring
        have hd_sub1 : (d - 1) + 1 = d := Nat.sub_add_cancel hd1
        have hlt_nj : d - 1 + j < n := by omega
        rw [hsub, zmod_natCast_val_lt_aux hlt_nj]
        omega)
    have hstate2 :
        traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) (d - 1 + (l₁ - d)) =
          ((((l₁ + d - 1 : ℕ) : ZMod n)), (d : ZMod n) - 1) := by
      rw [traj_add, hstate1, hseg2]
      ext
      · dsimp only
        rw [← Nat.cast_add]
        congr 1
        omega
      · rfl
    have hseg3 := both_advance_segment d l₁ l₂
      ((((l₁ + d - 1 : ℕ) : ZMod n)), (d : ZMod n) - 1) (n - l₁ - d) (by
        intro j hj
        dsimp only
        have hcast1 :
            (((l₁ + d - 1 : ℕ) : ZMod n)) + (j : ZMod n) =
              (((l₁ + d - 1 + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        have hcast2 : ((d : ZMod n) - 1) + (j : ZMod n) = (((d - 1 + j : ℕ) : ZMod n)) := by
          have hnat : (d - 1 + j) + 1 = d + j := by omega
          calc
            (d : ZMod n) - 1 + (j : ZMod n) = (d : ZMod n) + (j : ZMod n) - 1 := by ring
            _ = (((d + j : ℕ) : ZMod n)) - 1 := by push_cast; ring
            _ = (((d - 1 + j : ℕ) : ZMod n)) := by
              rw [← hnat, Nat.cast_add, Nat.cast_one]
              ring
        rw [hcast1, hcast2]
        refine ⟨not_delayed1_natCast_aux hn hd1 hd2 (by omega) (by omega) _, ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          simp only [delayed2_iff, atNode1_iff, atNode2_iff]
          rintro (⟨ha1, _⟩ | ⟨_, ho2 | ha2⟩)
          · have ha1' : (d : ZMod n) - 1 = -1 := by
              rw [Nat.add_zero, Nat.cast_sub (by omega), Nat.cast_one] at ha1
              exact ha1
            exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
              ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha1'.symm⟩
          · rw [occupiesNode2_iff] at ho2
            have hsub : (((l₁ + d - 1 + 0 : ℕ) : ZMod n)) - (d : ZMod n) =
                (((l₁ - 1 : ℕ) : ZMod n)) := by
              have hnat : l₁ + d - 1 + 0 = (l₁ - 1) + d := by omega
              rw [hnat, Nat.cast_add]
              ring
            rw [hsub, zmod_natCast_val_lt_aux (by omega)] at ho2
            omega
          · exact zmod_natCast_ne_d_sub_one_aux hd1 hd2 (by omega) (by omega) ha2
        · exact not_delayed2_natCast_aux hn hd1 hd2 (by omega) (by omega) _)
    have hstate3 :
        traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n))
          (d - 1 + (l₁ - d) + (n - l₁ - d)) = (-1, (((n - l₁ - 1 : ℕ) : ZMod n))) := by
      rw [traj_add, hstate2, hseg3]
      ext
      · dsimp only
        have hnat : l₁ + d - 1 + (n - l₁ - d) = n - 1 := by omega
        rw [← Nat.cast_add, hnat, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
        ring
      · dsimp only
        have hnat : (n - l₁ - 1) + 1 = d + (n - l₁ - d) := by omega
        calc
          (d : ZMod n) - 1 + ((n - l₁ - d : ℕ) : ZMod n) =
              ((d : ZMod n) + ((n - l₁ - d : ℕ) : ZMod n)) - 1 := by ring
          _ = (((d + (n - l₁ - d) : ℕ) : ZMod n)) - 1 := by push_cast; ring
          _ = (((n - l₁ - 1 : ℕ) : ZMod n)) := by
            rw [← hnat, Nat.cast_add, Nat.cast_one]
            ring
    have hseg4 := fst_hold_snd_advance d l₁ l₂ (-1)
      (((n - l₁ - 1 : ℕ) : ZMod n)) (l₁ + l₂ - n) (by
        intro j hj
        have hcast :
            (((n - l₁ - 1 : ℕ) : ZMod n)) + (j : ZMod n) =
              (((n - l₁ - 1 + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        rw [hcast]
        refine ⟨?_, ?_⟩
        · simp only [delayed1_iff, atNode1_iff]
          refine Or.inl ⟨trivial, ?_⟩
          rw [occupiesNode1_iff, zmod_natCast_val_lt_aux (by omega)]
          omega
        · simp only [delayed2_iff, atNode1_iff, atNode2_iff]
          rintro (⟨ha1, _⟩ | ⟨ha2, ho2 | ha2'⟩)
          · exact zmod_natCast_ne_neg_one_aux hn (by omega) ha1
          · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
            omega
          · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
              ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2'⟩)
    have hstate4 :
        traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n))
          (d - 1 + (l₁ - d) + (n - l₁ - d) + (l₁ + l₂ - n)) = (-1, (l₂ : ZMod n) - 1) := by
      rw [traj_add, hstate3, hseg4]
      ext
      · rfl
      · dsimp only
        have hnat : (n - l₁ - 1 + (l₁ + l₂ - n)) + 1 = l₂ := by omega
        have hcast_eq : (((n - l₁ - 1 + (l₁ + l₂ - n) + 1 : ℕ) : ZMod n)) = (l₂ : ZMod n) :=
          congrArg Nat.cast hnat
        calc
          (((n - l₁ - 1 : ℕ) : ZMod n)) + ((l₁ + l₂ - n : ℕ) : ZMod n) =
              (((n - l₁ - 1 + (l₁ + l₂ - n) + 1 : ℕ) : ZMod n)) - 1 := by
            push_cast
            ring
          _ = (l₂ : ZMod n) - 1 := by rw [hcast_eq]
    have hnd1_5 : ¬delayed1 d l₂ (-1, (l₂ : ZMod n) - 1) := by
      simp only [delayed1_iff, atNode1_iff, atNode2_iff]
      rintro (⟨_, ho2⟩ | ⟨ha2, _⟩)
      · rw [occupiesNode1_iff, zmod_val_d_sub_one (by omega) hl₂] at ho2
        omega
      · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
          ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2⟩
    have hnd2_5 : ¬delayed2 d l₁ (-1, (l₂ : ZMod n) - 1) := by
      simp only [delayed2_iff, atNode1_iff, atNode2_iff]
      rintro (⟨ha1, _⟩ | ⟨ha2, ho2 | ha2'⟩)
      · have h0 : (l₂ : ZMod n) = 0 := by
          calc
            (l₂ : ZMod n) = ((l₂ : ZMod n) - 1) + 1 := by ring
            _ = (-1) + 1 := by rw [ha1]
            _ = 0 := by ring
        have hval := congrArg ZMod.val h0
        rw [zmod_natCast_val_lt_aux hl₂, ZMod.val_zero] at hval
        omega
      · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
        omega
      · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
          ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2'⟩
    have hstate5 :
        traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n))
          (d - 1 + (l₁ - d) + (n - l₁ - d) + (l₁ + l₂ - n) + 1) = (0, (l₂ : ZMod n)) := by
      rw [traj_succ, hstate4]
      ext
      · rw [step_fst_of_not_delayed1 hnd1_5]
        ring
      · rw [step_snd_of_not_delayed2 hnd2_5]
        ring
    refine ⟨d - 1 + (l₁ - d) + (n - l₁ - d) + (l₁ + l₂ - n) + 1 + l₁, ?_⟩
    rw [traj_add, hstate5, hstep_21]

/-! ### Theorem 2 & Section 8 Conclusion -/

/-- **Theorem 2** (`archiv-2-CM.tex:173-210`): Under `ValidParams n d l₁ l₂`, if `n < l₁ + l₂` and
`l₂ ≤ n - d`, then from every admissible initial state `x₀`, the system enters the unique limit
cycle containing `(l₁, 0)` and `(0, l₂)` of period `T = l₁ + l₂`, on which both clusters advance
`n` cells per period and have asymptotic average velocities `v₁ = v₂ = n / (l₁ + l₂)`. -/
theorem theorem2_intermediate_cycle {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hgt : n < l₁ + l₂) (hle_nd : l₂ ≤ n - d) {x₀ : State n} (hx₀ : IsAdmissible d l₁ l₂ x₀) :
    (∃ t₁, IsLimitCycle d l₁ l₂ x₀ t₁ (l₁ + l₂) ∧
      traj d l₁ l₂ x₀ t₁ = ((l₁ : ZMod n), 0) ∧
      traj d l₁ l₂ x₀ (t₁ + l₂) = (0, (l₂ : ZMod n)) ∧
      dist1 d l₁ l₂ (traj d l₁ l₂ x₀ t₁) (l₁ + l₂) = n ∧
      dist2 d l₁ l₂ (traj d l₁ l₂ x₀ t₁) (l₁ + l₂) = n) ∧
    Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop
      (nhds ((n : ℝ) / ((l₁ + l₂ : ℕ) : ℝ))) ∧
    Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop
      (nhds ((n : ℝ) / ((l₁ + l₂ : ℕ) : ℝ))) := by
  obtain ⟨_, hd1, hd2, hd_le_n, hl₁_pos, hl₁_le_l₂, _, _⟩ := validParams_bounds hp
  have hT_pos : 0 < l₁ + l₂ := by omega
  obtain ⟨hstep_12, hd1_12, hd2_12⟩ := cycle_l₁_zero_to_zero_l₂ hp hgt hle_nd
  obtain ⟨hstep_21, hd1_21, hd2_21⟩ := cycle_zero_l₂_to_l₁_zero hp hgt hle_nd
  obtain ⟨k₃, hk₃⟩ := cycle_d_add_l₁_to_zero_l₂ hp hgt hle_nd
  obtain ⟨k₄, hk₄⟩ := cycle_d_add_l₂_to_l₁_zero hp hgt hle_nd
  have hper_base : traj d l₁ l₂ ((l₁ : ZMod n), 0) (l₁ + l₂) = ((l₁ : ZMod n), 0) := by
    rw [Nat.add_comm, traj_add, hstep_12, hstep_21]
  have hd1_base : dist1 d l₁ l₂ ((l₁ : ZMod n), 0) (l₁ + l₂) = n := by
    rw [Nat.add_comm, dist1_add, hstep_12, hd1_12, hd1_21]
    omega
  have hd2_base : dist2 d l₁ l₂ ((l₁ : ZMod n), 0) (l₁ + l₂) = n := by
    rw [Nat.add_comm, dist2_add, hstep_12, hd2_12, hd2_21]
    omega
  obtain ⟨t₀, T, _, hc⟩ := exists_limitCycle hp.n_pos d l₁ l₂ x₀
  have hnot_free : ¬InFreeMovementFrom d l₁ l₂ x₀ t₀ := by
    intro hfree
    exact lemma1_not_free_movement_of_add_gt hp hgt hx₀
      ((resultsInFreeMovement_iff d l₁ l₂ x₀).mpr ⟨t₀, hfree⟩)
  have hnot_col : ¬InCollapseFrom d l₁ l₂ x₀ t₀ := by
    intro hcol
    obtain ⟨_, hno, _⟩ := theorem3_collapse_criterion hp
    exact hno (by omega) x₀ hx₀ ((resultsInCollapse_iff d l₁ l₂ x₀).mpr ⟨t₀, hcol⟩)
  obtain ⟨t₁, _, hcases⟩ := lemma2_canonical_states_on_limit_cycle hp hc hnot_free hnot_col
  have hex_entry : ∃ t₂, traj d l₁ l₂ x₀ t₂ = ((l₁ : ZMod n), 0) := by
    rcases hcases with h1 | h2 | h3 | h4
    · exact ⟨t₁, h1⟩
    · refine ⟨t₁ + l₁, ?_⟩
      rw [traj_add, h2, hstep_21]
    · refine ⟨t₁ + k₃ + l₁, ?_⟩
      rw [traj_add, traj_add, h3, hk₃, hstep_21]
    · refine ⟨t₁ + k₄, ?_⟩
      rw [traj_add, h4, hk₄]
  obtain ⟨t₂, ht₂⟩ := hex_entry
  have hcyc : IsLimitCycle d l₁ l₂ x₀ t₂ (l₁ + l₂) := by
    rw [isLimitCycle_iff]
    refine ⟨hT_pos, ?_⟩
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    calc
      traj d l₁ l₂ x₀ (t₂ + k + (l₁ + l₂)) =
          traj d l₁ l₂ (traj d l₁ l₂ (traj d l₁ l₂ x₀ t₂) (l₁ + l₂)) k := by
            rw [Nat.add_right_comm, traj_add, traj_add]
      _ = traj d l₁ l₂ (traj d l₁ l₂ x₀ t₂) k := by rw [ht₂, hper_base]
      _ = traj d l₁ l₂ x₀ (t₂ + k) := (traj_add d l₁ l₂ x₀ t₂ k).symm
  have hv1 := tendsto_avgVelocity1_of_isLimitCycle hcyc
  have hv2 := tendsto_avgVelocity2_of_isLimitCycle hcyc
  rw [ht₂, hd1_base] at hv1
  rw [ht₂, hd2_base] at hv2
  refine ⟨⟨t₂, hcyc, ht₂, ?_, ?_, ?_⟩, hv1, hv2⟩
  · rw [traj_add, ht₂, hstep_12]
  · rw [ht₂, hd1_base]
  · rw [ht₂, hd2_base]

/-- Along the intermediate limit cycle starting at `((l₁ : ZMod n), 0)`, `T = l₁ + l₂` is the
minimal positive period: no `0 < k < l₁ + l₂` returns to `((l₁ : ZMod n), 0)`. -/
theorem theorem2_minimal_period {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hgt : n < l₁ + l₂) (hle_nd : l₂ ≤ n - d) :
    ∀ k, 0 < k → k < l₁ + l₂ →
      traj d l₁ l₂ ((l₁ : ZMod n), 0) k ≠ ((l₁ : ZMod n), 0) := by
  obtain ⟨hn, hd1, hd2, hd_le_n, hl₁_pos, hl₁_le_l₂, hl₁_lt_n, hl₂⟩ := validParams_bounds hp
  have h2d := hp.two_d_le
  have h12_snd : ∀ k ≤ l₂, (traj d l₁ l₂ ((l₁ : ZMod n), 0) k).2 = (k : ZMod n) := by
    intro k hk
    by_cases hk1 : k ≤ n - 1 - l₁
    · have hseg := both_advance_segment d l₁ l₂ ((l₁ : ZMod n), (0 : ZMod n)) k (by
        intro j hj
        dsimp only
        have hcast : (l₁ : ZMod n) + (j : ZMod n) = (((l₁ + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        rw [hcast, zero_add]
        exact ⟨not_delayed1_natCast_aux hn hd1 hd2 (by omega) (by omega) _,
          not_delayed2_l₁_add_j_j hn hd1 hd2 (by omega) (by omega) (by omega)⟩)
      rw [hseg]
      simp
    · by_cases hk2 : k ≤ l₂ - 1
      · have hseg1 := both_advance_segment d l₁ l₂ ((l₁ : ZMod n), (0 : ZMod n)) (n - 1 - l₁) (by
          intro j hj
          dsimp only
          have hcast : (l₁ : ZMod n) + (j : ZMod n) = (((l₁ + j : ℕ) : ZMod n)) := by
            push_cast
            ring
          rw [hcast, zero_add]
          exact ⟨not_delayed1_natCast_aux hn hd1 hd2 (by omega) (by omega) _,
            not_delayed2_l₁_add_j_j hn hd1 hd2 (by omega) (by omega) (by omega)⟩)
        have hstate1 :
            traj d l₁ l₂ ((l₁ : ZMod n), 0) (n - 1 - l₁) =
              (-1, (((n - 1 - l₁ : ℕ) : ZMod n))) := by
          rw [hseg1]
          ext
          · dsimp only
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
            ring
          · simp
        let m := k - (n - 1 - l₁)
        have hm_le : m ≤ l₁ + l₂ - n := by omega
        have hseg2 := fst_hold_snd_advance d l₁ l₂ (-1)
          (((n - 1 - l₁ : ℕ) : ZMod n)) m (by
            intro j hj
            have hcast :
                (((n - 1 - l₁ : ℕ) : ZMod n)) + (j : ZMod n) =
                  (((n - 1 - l₁ + j : ℕ) : ZMod n)) := by
              push_cast
              ring
            rw [hcast]
            refine ⟨?_, ?_⟩
            · simp only [delayed1_iff, atNode1_iff]
              refine Or.inl ⟨trivial, ?_⟩
              rw [occupiesNode1_iff, zmod_natCast_val_lt_aux (by omega)]
              omega
            · simp only [delayed2_iff, atNode1_iff, atNode2_iff]
              rintro (⟨ha1, _⟩ | ⟨ha2, ho2 | ha2'⟩)
              · exact zmod_natCast_ne_neg_one_aux hn (by omega) ha1
              · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
                omega
              · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
                  ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2'⟩)
        have hk_eq : (n - 1 - l₁) + m = k := by omega
        rw [← hk_eq, traj_add, hstate1, hseg2]
        dsimp only
        have hnat : n - 1 - l₁ + m = k := by omega
        rw [← Nat.cast_add, hnat]
      · have hk_eq : k = l₂ := by omega
        subst hk_eq
        rw [(cycle_l₁_zero_to_zero_l₂ hp hgt hle_nd).1]
  have h21_fst : ∀ r ≤ l₁, (traj d l₁ l₂ (0, (l₂ : ZMod n)) r).1 = (r : ZMod n) := by
    intro r hr
    by_cases hr1 : r ≤ n - 1 - l₂
    · have hseg := both_advance_segment d l₁ l₂ ((0 : ZMod n), (l₂ : ZMod n)) r (by
        intro j hj
        dsimp only
        have hcast : (l₂ : ZMod n) + (j : ZMod n) = (((l₂ + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        rw [zero_add, hcast]
        exact ⟨not_delayed1_j_l₂_add_j (d := d) hn hd1 hd2 hl₂ (by omega) (by omega),
          not_delayed2_natCast_aux hn hd1 hd2 (by omega) (by omega) _⟩)
      rw [hseg]
      simp
    · by_cases hr2 : r ≤ l₁ - 1
      · have hseg1 := both_advance_segment d l₁ l₂ ((0 : ZMod n), (l₂ : ZMod n)) (n - 1 - l₂) (by
          intro j hj
          dsimp only
          have hcast : (l₂ : ZMod n) + (j : ZMod n) = (((l₂ + j : ℕ) : ZMod n)) := by
            push_cast
            ring
          rw [zero_add, hcast]
          exact ⟨not_delayed1_j_l₂_add_j (d := d) hn hd1 hd2 hl₂ (by omega) (by omega),
            not_delayed2_natCast_aux hn hd1 hd2 (by omega) (by omega) _⟩)
        have hstate1 :
            traj d l₁ l₂ (0, (l₂ : ZMod n)) (n - 1 - l₂) =
              ((((n - 1 - l₂ : ℕ) : ZMod n)), -1) := by
          rw [hseg1]
          ext
          · simp
          · dsimp only
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
            ring
        let m := r - (n - 1 - l₂)
        have hm_le : m ≤ l₁ + l₂ - n := by omega
        have hseg2 := fst_advance_snd_hold d l₁ l₂
          (((n - 1 - l₂ : ℕ) : ZMod n)) (-1) m (by
            intro j hj
            have hcast :
                (((n - 1 - l₂ : ℕ) : ZMod n)) + (j : ZMod n) =
                  (((n - 1 - l₂ + j : ℕ) : ZMod n)) := by
              push_cast
              ring
            rw [hcast]
            have hlt_l₁ : n - 1 - l₂ + j + 1 < l₁ := by omega
            have hlt_n : n - 1 - l₂ + j + 1 < n := by omega
            refine ⟨?_, ?_⟩
            · by_cases hjd : n - 1 - l₂ + j + 1 = d
              · simp only [delayed1_iff, atNode1_iff, atNode2_iff]
                rintro (⟨ha1, _⟩ | ⟨_, ho2⟩)
                · exact zmod_natCast_ne_neg_one_aux hn hlt_n ha1
                · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
                  omega
              · exact not_delayed1_natCast_aux hn hd1 hd2 hlt_n hjd _
            · simp only [delayed2_iff, atNode1_iff]
              refine Or.inl ⟨trivial, Or.inl ?_⟩
              rw [occupiesNode1_iff, zmod_natCast_val_lt_aux (by omega)]
              exact hlt_l₁)
        have hr_eq : (n - 1 - l₂) + m = r := by omega
        rw [← hr_eq, traj_add, hstate1, hseg2]
        dsimp only
        have hnat : n - 1 - l₂ + m = r := by omega
        rw [← Nat.cast_add, hnat]
      · have hr_eq : r = l₁ := by omega
        subst hr_eq
        rw [(cycle_zero_l₂_to_l₁_zero hp hgt hle_nd).1]
  intro k hk0 hk_lt heq
  by_cases hk_l₂ : k < l₂
  · have hsnd := congrArg Prod.snd heq
    rw [h12_snd k (le_of_lt hk_l₂)] at hsnd
    have hval := congrArg ZMod.val hsnd
    rw [zmod_natCast_val_lt_aux (by omega), ZMod.val_zero] at hval
    omega
  · by_cases hk_eq_l₂ : k = l₂
    · subst hk_eq_l₂
      rw [(cycle_l₁_zero_to_zero_l₂ hp hgt hle_nd).1] at heq
      have hfst := congrArg Prod.fst heq
      have hval := congrArg ZMod.val hfst
      rw [ZMod.val_zero, zmod_natCast_val_lt_aux hl₁_lt_n] at hval
      omega
    · have hl₂_lt_k : l₂ < k := by omega
      let r := k - l₂
      have hr0 : 0 < r := by omega
      have hr_lt : r < l₁ := by omega
      have hk_eq : l₂ + r = k := by omega
      rw [← hk_eq, traj_add, (cycle_l₁_zero_to_zero_l₂ hp hgt hle_nd).1] at heq
      have hfst := congrArg Prod.fst heq
      rw [h21_fst r (le_of_lt hr_lt)] at hfst
      have hval := congrArg ZMod.val hfst
      rw [zmod_natCast_val_lt_aux (by omega), zmod_natCast_val_lt_aux hl₁_lt_n] at hval
      omega

/-- Under `ValidParams n d l₁ l₂`, `n < l₁ + l₂`, and `l₂ ≤ n - d`, the minimal period of
`step d l₁ l₂` at `((l₁ : ZMod n), 0)` equals `l₁ + l₂`. -/
theorem theorem2_minimalPeriod_eq {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hgt : n < l₁ + l₂) (hle_nd : l₂ ≤ n - d) :
    Function.minimalPeriod (step d l₁ l₂) ((l₁ : ZMod n), 0) = l₁ + l₂ := by
  have hper_base : traj d l₁ l₂ ((l₁ : ZMod n), 0) (l₁ + l₂) = ((l₁ : ZMod n), 0) := by
    rw [Nat.add_comm, traj_add, (cycle_l₁_zero_to_zero_l₂ hp hgt hle_nd).1,
      (cycle_zero_l₂_to_l₁_zero hp hgt hle_nd).1]
  have hc : IsLimitCycle d l₁ l₂ ((l₁ : ZMod n), 0) 0 (l₁ + l₂) := by
    rw [isLimitCycle_iff]
    refine ⟨by have := hp.l₁_pos; omega, fun t _ ↦ ?_⟩
    rw [Nat.add_comm, traj_add, hper_base]
  have hmin := minimalPeriod_eq_of_isLimitCycle hc (by
    intro k hk0 hk_lt
    rw [traj_zero]
    exact theorem2_minimal_period hp hgt hle_nd k hk0 hk_lt)
  rw [traj_zero] at hmin
  exact hmin

/-- Uniqueness of the intermediate limit cycle across admissible initial states: any two
admissible states `x₀` and `y₀` eventually enter `((l₁ : ZMod n), 0)` and therefore generate the
same `Function.periodicOrbit` under `step d l₁ l₂`. -/
theorem theorem2_same_periodicOrbit {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hgt : n < l₁ + l₂) (hle_nd : l₂ ≤ n - d) {x₀ y₀ : State n}
    (hx₀ : IsAdmissible d l₁ l₂ x₀) (hy₀ : IsAdmissible d l₁ l₂ y₀) :
    ∃ t₁ t₂ : ℕ,
      traj d l₁ l₂ x₀ t₁ = ((l₁ : ZMod n), 0) ∧
      traj d l₁ l₂ y₀ t₂ = ((l₁ : ZMod n), 0) ∧
      Function.periodicOrbit (step d l₁ l₂) (traj d l₁ l₂ x₀ t₁) =
        Function.periodicOrbit (step d l₁ l₂) (traj d l₁ l₂ y₀ t₂) := by
  obtain ⟨⟨t₁, _, ht₁, _⟩, _, _⟩ := theorem2_intermediate_cycle hp hgt hle_nd hx₀
  obtain ⟨⟨t₂, _, ht₂, _⟩, _, _⟩ := theorem2_intermediate_cycle hp hgt hle_nd hy₀
  refine ⟨t₁, t₂, ht₁, ht₂, ?_⟩
  rw [ht₁, ht₂]

/-- **Section 8 Conclusion (three-regime restriction)** (`archiv-2-CM.tex:235-240`): When
parameters lie in any of the three regimes covered by Theorems 1, 2 (repaired), and 3 (repaired)
(`l₁ + l₂ ≤ n`, `n < l₁ + l₂ ∧ l₂ ≤ n - d`, or `d < l₁ ∧ n - d < l₂`), the asymptotic average
velocities of the two clusters are equal (`v₁ = v₂`), independent of the admissible initial state
`x₀`, and take the values `1`, `n / (l₁ + l₂)`, or `0` respectively. For the unconditional Section 8
statement across all `ValidParams` (including the fourth regime `l₁ ≤ d ∧ n - d < l₂ ∧ n < l₁ + l₂`
where `v₁ = v₂ = n / (2 * (l₁ + l₂) - n)`), see `conclusion_velocity_spectrum`. -/
theorem conclusion_velocity_modes_three_regimes {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hreg : l₁ + l₂ ≤ n ∨ (n < l₁ + l₂ ∧ l₂ ≤ n - d) ∨ (d < l₁ ∧ n - d < l₂)) :
    ∃ v : ℝ, (v = 1 ∨ v = (n : ℝ) / ((l₁ + l₂ : ℕ) : ℝ) ∨ v = 0) ∧
      ∀ x₀ : State n, IsAdmissible d l₁ l₂ x₀ →
        Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds v) ∧
        Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds v) := by
  rcases hreg with hfree | ⟨hgt, hle_nd⟩ | hcol
  · refine ⟨1, Or.inl rfl, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨_, _, hv1, hv2⟩ := theorem1_free_movement hp hfree hx₀
    exact ⟨hv1, hv2⟩
  · refine ⟨(n : ℝ) / ((l₁ + l₂ : ℕ) : ℝ), Or.inr (Or.inl rfl), fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨_, hv1, hv2⟩ := theorem2_intermediate_cycle hp hgt hle_nd hx₀
    exact ⟨hv1, hv2⟩
  · refine ⟨0, Or.inr (Or.inr rfl), fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨_, _, hvel⟩ := theorem3_collapse_criterion hp
    exact hvel hcol x₀ hx₀

end

end Papers.arxiv_2104_09544
