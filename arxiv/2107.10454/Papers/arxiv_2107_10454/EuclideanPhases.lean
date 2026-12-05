module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.EuclideanVertSnap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shift-Independent Multiset Simulation & Single-Line Vertical Patching (`main.tex:507-510`)

This module implements:
1. **Shift-independent multiset simulation (`simPatchInterval`, `simPatchLevel`,
   `simPatchBottomUp`)**: proves that bottom-up patching triggers `N(S, ℓ)` on a single vertical
   line depend ONLY on that line's `y`-multiset `S` (independent of horizontal shift `a` and of
   all other lines), satisfy `(R - 1) * ∑ ℓ, N(S, ℓ) ≤ S.card`, and leave `≤ R` strict-interior
   crossings in every interval at levels `ℓ_stop..D`.
2. **Single-line bottom-up vertical patching (`patchVertLineBottomUp`)** matching `simPatchBottomUp`
   1-to-1 on `lineYs` and adding ONLY corner horizontal crossings (`lineLevel D u < lineLevel D v`).
3. **0-cost point patching (`patchVertPoint`)** reducing the multiplicity of `(u, cy, y₀)` in
   `vertCrossRowList` to `≤ 2` while preserving `horizCrossColList` up to permutation.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped BigOperators

/-! ### Deterministic Multiset Simulation of Bottom-Up Patching -/

section MultisetSimulation

/-- Multiset of `y`-coordinates of vertical crossings of line `u` in walk `W`. -/
@[expose] noncomputable def lineYs {D : ℕ} (W : List (AtomicStep D)) (u : ℕ) : Multiset ℝ :=
  (((vertCrossList W).filter fun e ↦ decide (e.1 = u)).map Prod.snd : List ℝ)

theorem lineYs_eq {D : ℕ} (W : List (AtomicStep D)) (u : ℕ) :
    lineYs W u = (((vertCrossList W).filter fun e ↦ decide (e.1 = u)).map Prod.snd : List ℝ) :=
  rfl

/-- Multiset of `x`-coordinates of horizontal crossings of line `v` in walk `W`. -/
@[expose] noncomputable def lineXs {D : ℕ} (W : List (AtomicStep D)) (v : ℕ) : Multiset ℝ :=
  (((horizCrossList W).filter fun e ↦ decide (e.1 = v)).map Prod.snd : List ℝ)

theorem lineXs_eq {D : ℕ} (W : List (AtomicStep D)) (v : ℕ) :
    lineXs W v = (((horizCrossList W).filter fun e ↦ decide (e.1 = v)).map Prod.snd : List ℝ) :=
  rfl

theorem lineYs_swapXY {D : ℕ} (W : List (AtomicStep D)) (v : ℕ) :
    lineYs (W.map AtomicStep.swapXY) v = lineXs W v := by
  unfold lineYs lineXs; rw [vertCrossList_swapXY]

theorem lineXs_swapXY {D : ℕ} (W : List (AtomicStep D)) (u : ℕ) :
    lineXs (W.map AtomicStep.swapXY) u = lineYs W u := by
  unfold lineYs lineXs; rw [horizCrossList_swapXY]

/-- Deterministic multiset effect of patching a single open interval `(lo, hi)` when its crossing
count exceeds `R`: replaces the `c > R` points in `(lo, hi)` by `2` copies of `min` (if `c` even)
or `1` copy of `max` (if `c` odd), returning `(S', triggered)`. -/
noncomputable def simPatchInterval (R : ℕ) (lo hi : ℝ) (S : Multiset ℝ) : Multiset ℝ × ℕ :=
  let S_in := S.filter fun y ↦ lo < y ∧ y < hi
  let S_out := S.filter fun y ↦ ¬ (lo < y ∧ y < hi)
  if h : R < S_in.card then
    have hne : S_in.toFinset.Nonempty := by
      have hpos : 0 < S_in.card := by omega
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    let yStar : ℝ :=
      if S_in.card % 2 = 0 then S_in.toFinset.min' hne else S_in.toFinset.max' hne
    (S_out + Multiset.replicate (if S_in.card % 2 = 0 then 2 else 1) yStar, 1)
  else
    (S, 0)

theorem simPatchInterval_card_drop {R : ℕ} (hR : 2 ≤ R) (lo hi : ℝ) (S : Multiset ℝ) :
    (simPatchInterval R lo hi S).1.card + (R - 1) * (simPatchInterval R lo hi S).2 ≤ S.card := by
  classical
  unfold simPatchInterval
  dsimp only
  have hpart : (S.filter fun y ↦ lo < y ∧ y < hi).card +
      (S.filter fun y ↦ ¬ (lo < y ∧ y < hi)).card = S.card := by
    have := Multiset.filter_add_not (fun y : ℝ ↦ lo < y ∧ y < hi) S
    simpa using congrArg Multiset.card this
  by_cases h : R < (S.filter fun y ↦ lo < y ∧ y < hi).card
  · simp only [h, ↓reduceDIte, Multiset.card_add, Multiset.card_replicate, mul_one]
    split_ifs <;> omega
  · simp [h]

theorem simPatchInterval_le_card {R : ℕ} (hR : 2 ≤ R) (lo hi : ℝ) (S : Multiset ℝ) :
    (simPatchInterval R lo hi S).1.card ≤ S.card := by
  have := simPatchInterval_card_drop hR lo hi S; omega

theorem simPatchInterval_self_bound {R : ℕ} (hR : 2 ≤ R) (lo hi : ℝ) (S : Multiset ℝ) :
    ((simPatchInterval R lo hi S).1.filter fun y ↦ lo < y ∧ y < hi).card ≤ R := by
  classical
  unfold simPatchInterval
  dsimp only
  by_cases h : R < (S.filter fun y ↦ lo < y ∧ y < hi).card
  · simp only [h, ↓reduceDIte]
    rw [Multiset.filter_add]
    have hout0 : (S.filter fun y ↦ ¬ (lo < y ∧ y < hi)).filter (fun y ↦ lo < y ∧ y < hi) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      have h1 := Multiset.mem_filter.mp hx
      exact (Multiset.mem_filter.mp h1.1).2 h1.2
    rw [hout0, zero_add]
    refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
    rw [Multiset.card_replicate]
    split_ifs <;> omega
  · simp only [h, ↓reduceDIte]
    omega

theorem simPatchInterval_disjoint {R : ℕ} {lo hi lo' hi' : ℝ}
    (hdisj : hi ≤ lo' ∨ hi' ≤ lo) (S : Multiset ℝ) :
    (simPatchInterval R lo hi S).1.filter (fun y ↦ lo' < y ∧ y < hi') =
      S.filter (fun y ↦ lo' < y ∧ y < hi') := by
  classical
  unfold simPatchInterval
  dsimp only
  by_cases h : R < (S.filter fun y ↦ lo < y ∧ y < hi).card
  · simp only [h, ↓reduceDIte]
    set S_in := S.filter fun y ↦ lo < y ∧ y < hi
    have hpos : 0 < S_in.card := by omega
    have hne : S_in.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    set yStar := if S_in.card % 2 = 0 then S_in.toFinset.min' hne else S_in.toFinset.max' hne
    have hy_in : lo < yStar ∧ yStar < hi := by
      have hmem : yStar ∈ S_in := by
        dsimp only [yStar]; split_ifs
        · exact Multiset.mem_toFinset.mp (Finset.min'_mem _ hne)
        · exact Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
      exact (Multiset.mem_filter.mp hmem).2
    have hy_not : ¬ (lo' < yStar ∧ yStar < hi') := by
      rintro ⟨h1, h2⟩; rcases hdisj with hd | hd <;> linarith
    have hrep0 : (Multiset.replicate (if S_in.card % 2 = 0 then 2 else 1) yStar).filter
        (fun y ↦ lo' < y ∧ y < hi') = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      have h1 := Multiset.mem_filter.mp hx
      rw [(Multiset.mem_replicate.mp h1.1).2] at h1
      exact hy_not h1.2
    rw [Multiset.filter_add, hrep0, add_zero, Multiset.filter_filter]
    refine Multiset.filter_congr fun x _ ↦ ?_
    constructor
    · intro hx; exact hx.1
    · intro hx; refine ⟨hx, fun h1 ↦ ?_⟩; rcases hdisj with hd | hd <;> linarith
  · simp only [h, ↓reduceDIte]

theorem simPatchInterval_sub_bound {R : ℕ} (hR : 2 ≤ R) {lo hi lo' hi' : ℝ}
    (hsub : lo ≤ lo' ∧ hi' ≤ hi) (S : Multiset ℝ)
    (_hprev : (S.filter fun y ↦ lo' < y ∧ y < hi').card ≤ R) :
    ((simPatchInterval R lo hi S).1.filter fun y ↦ lo' < y ∧ y < hi').card ≤ R := by
  classical
  have hle : ((simPatchInterval R lo hi S).1.filter fun y ↦ lo' < y ∧ y < hi').card ≤
      ((simPatchInterval R lo hi S).1.filter fun y ↦ lo < y ∧ y < hi).card := by
    refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun x ↦ ?_)
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ⟨by linarith, by linarith⟩
    · exact Nat.zero_le _
    · exact le_rfl
  exact hle.trans (simPatchInterval_self_bound hR lo hi S)

theorem simPatchInterval_zero (R : ℕ) (lo hi : ℝ) :
    simPatchInterval R lo hi 0 = (0, 0) := by
  unfold simPatchInterval; simp

/-- Fold `simPatchInterval` across `q = 0, ..., n - 1` at level `ℓ`. -/
noncomputable def simPatchLevelAux (D R ℓ : ℕ) : ℕ → Multiset ℝ → Multiset ℝ × ℕ
  | 0, S => (S, 0)
  | n + 1, S =>
    let res₁ := simPatchLevelAux D R ℓ n S
    let lo : ℝ := ((n * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2
    let hi : ℝ := (((n + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2
    let res₂ := simPatchInterval R lo hi res₁.1
    (res₂.1, res₁.2 + res₂.2)

/-- Deterministic multiset patching of all `2^ℓ` intervals at level `ℓ`. -/
noncomputable def simPatchLevel (D R ℓ : ℕ) (S : Multiset ℝ) : Multiset ℝ × ℕ :=
  simPatchLevelAux D R ℓ (2 ^ ℓ) S

theorem simPatchLevelAux_zero (D R ℓ : ℕ) : ∀ n, simPatchLevelAux D R ℓ n 0 = (0, 0)
  | 0 => rfl
  | n + 1 => by simp [simPatchLevelAux, simPatchLevelAux_zero D R ℓ n, simPatchInterval_zero]

theorem simPatchLevel_zero (D R ℓ : ℕ) : simPatchLevel D R ℓ 0 = (0, 0) :=
  simPatchLevelAux_zero D R ℓ (2 ^ ℓ)

theorem simPatchLevelAux_card_drop {D R ℓ : ℕ} (hR : 2 ≤ R) :
    ∀ (n : ℕ) (S : Multiset ℝ),
      (simPatchLevelAux D R ℓ n S).1.card + (R - 1) * (simPatchLevelAux D R ℓ n S).2 ≤ S.card
  | 0, _ => by simp [simPatchLevelAux]
  | n + 1, S => by
    have ih := simPatchLevelAux_card_drop (D := D) (ℓ := ℓ) hR n S
    have h2 := simPatchInterval_card_drop hR (((n * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2)
      ((((n + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2) (simPatchLevelAux D R ℓ n S).1
    dsimp only [simPatchLevelAux]
    linarith

theorem simPatchLevel_card_drop {D R ℓ : ℕ} (hR : 2 ≤ R) (S : Multiset ℝ) :
    (simPatchLevel D R ℓ S).1.card + (R - 1) * (simPatchLevel D R ℓ S).2 ≤ S.card :=
  simPatchLevelAux_card_drop hR (2 ^ ℓ) S

theorem simPatchLevelAux_bounds {D R ℓ : ℕ} (hR : 2 ≤ R) :
    ∀ (n : ℕ) (S : Multiset ℝ),
      (∀ q < n,
        ((simPatchLevelAux D R ℓ n S).1.filter fun y ↦
          ((q * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 < y ∧
          y < (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2).card ≤ R) ∧
      (∀ lo' hi' : ℝ,
        (∀ q < n, (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 ≤ lo' ∨
          hi' ≤ ((q * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 ∨
          (((q * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 ≤ lo' ∧
            hi' ≤ (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2)) →
        (S.filter fun y ↦ lo' < y ∧ y < hi').card ≤ R →
        ((simPatchLevelAux D R ℓ n S).1.filter fun y ↦ lo' < y ∧ y < hi').card ≤ R) := by
  intro n; induction n with
  | zero => intro S; exact ⟨fun _ h ↦ by omega, fun _ _ _ h ↦ h⟩
  | succ n ih =>
    intro S
    obtain ⟨hprev_q, hprev_sub⟩ := ih S
    set res₁ := simPatchLevelAux D R ℓ n S
    set lo_n : ℝ := ((n * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2
    set hi_n : ℝ := (((n + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2
    constructor
    · intro q hq
      by_cases hqn : q = n
      · subst hqn; exact simPatchInterval_self_bound hR lo_n hi_n res₁.1
      · have hqlt : q < n := by omega
        have hdisj : (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 ≤ lo_n := by
          dsimp only [lo_n]
          have : (q + 1) * 2 ^ (D - ℓ) ≤ n * 2 ^ (D - ℓ) :=
            Nat.mul_le_mul_right _ (by omega)
          have hR' : (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) ≤ ((n * 2 ^ (D - ℓ) : ℕ) : ℝ) := by
            exact_mod_cast this
          linarith
        dsimp only [simPatchLevelAux]
        rw [simPatchInterval_disjoint (Or.inr hdisj)]
        exact hprev_q q hqlt
    · intro lo' hi' hcompat hS_le
      have h1 := hprev_sub lo' hi' (fun q hq ↦ hcompat q (by omega)) hS_le
      rcases hcompat n (Nat.lt_succ_self n) with h1' | h2' | h3'
      · dsimp only [simPatchLevelAux]
        rw [simPatchInterval_disjoint (Or.inl h1')]; exact h1
      · dsimp only [simPatchLevelAux]
        rw [simPatchInterval_disjoint (Or.inr h2')]; exact h1
      · exact simPatchInterval_sub_bound hR h3' res₁.1 h1

/-- Bottom-up deterministic multiset patching from level `D` down through `ℓ_stop`
(running `steps = D + 1 - ℓ_stop` levels: `D, D - 1, ..., ℓ_stop`). -/
noncomputable def simPatchBottomUpAux (D R : ℕ) : ℕ → Multiset ℝ → Multiset ℝ × (ℕ → ℕ)
  | 0, S => (S, fun _ ↦ 0)
  | k + 1, S =>
    let res₁ := simPatchBottomUpAux D R k S
    let ℓ := D - k
    let res₂ := simPatchLevel D R ℓ res₁.1
    (res₂.1, fun j ↦ if j = ℓ then res₂.2 else res₁.2 j)

/-- Deterministic bottom-up multiset patching stopping at level `ℓ_stop` (`1 ≤ ℓ_stop ≤ D`). -/
noncomputable def simPatchBottomUp (D R ℓ_stop : ℕ) (S : Multiset ℝ) : Multiset ℝ × (ℕ → ℕ) :=
  simPatchBottomUpAux D R (D + 1 - ℓ_stop) S

/-- **Prefix Invariance**: the trigger count at level `ℓ` (`ℓ_stop ≤ ℓ ≤ D`) depends ONLY on
`(D, R, S, ℓ)` and is 100% independent of `ℓ_stop` (hence independent of horizontal shift `a`)! -/
theorem simPatchBottomUpAux_trigger_indep (D R : ℕ) (S : Multiset ℝ) :
    ∀ (k₁ k₂ : ℕ), k₁ ≤ k₂ → ∀ (ℓ : ℕ), D - k₁ < ℓ → ℓ ≤ D →
      (simPatchBottomUpAux D R k₁ S).2 ℓ = (simPatchBottomUpAux D R k₂ S).2 ℓ := by
  intro k₁ k₂ hk
  induction k₂ with
  | zero => intro ℓ h1 h2; omega
  | succ k₂ ih =>
    intro ℓ h1 h2
    by_cases heq : k₁ = k₂ + 1
    · subst heq; rfl
    · have hk' : k₁ ≤ k₂ := by omega
      have hne : ℓ ≠ D - k₂ := by omega
      rw [ih hk' ℓ h1 h2]
      dsimp only [simPatchBottomUpAux]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]

theorem simPatchBottomUp_prefix {D R ℓ_stop ℓ : ℕ} (hℓs : 1 ≤ ℓ_stop) (hℓ1 : ℓ_stop ≤ ℓ)
    (hℓD : ℓ ≤ D) (S : Multiset ℝ) :
    (simPatchBottomUp D R ℓ_stop S).2 ℓ = (simPatchBottomUp D R 1 S).2 ℓ := by
  unfold simPatchBottomUp
  exact simPatchBottomUpAux_trigger_indep D R S (D + 1 - ℓ_stop) (D + 1 - 1) (by omega) ℓ
    (by omega) hℓD

theorem simPatchBottomUpAux_triggers_le {D R : ℕ} (hR : 2 ≤ R) :
    ∀ (k : ℕ), k ≤ D → ∀ (S : Multiset ℝ),
      (simPatchBottomUpAux D R k S).1.card +
        (R - 1) * ∑ j ∈ Finset.Icc (D + 1 - k) D, (simPatchBottomUpAux D R k S).2 j ≤ S.card := by
  intro k; induction k with
  | zero =>
    intro _ S
    simp [simPatchBottomUpAux]
  | succ k ih =>
    intro hk S
    have hprev := ih (by omega) S
    set res₁ := simPatchBottomUpAux D R k S
    set ℓ := D - k
    have hstep := simPatchLevel_card_drop (D := D) (ℓ := ℓ) hR res₁.1
    have hIcc : Finset.Icc (D + 1 - (k + 1)) D = insert ℓ (Finset.Icc (D + 1 - k) D) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; dsimp only [ℓ]; omega
    have hnot : ℓ ∉ Finset.Icc (D + 1 - k) D := by
      simp only [Finset.mem_Icc]; dsimp only [ℓ]; omega
    have hsum : ∑ j ∈ Finset.Icc (D + 1 - (k + 1)) D,
          (simPatchBottomUpAux D R (k + 1) S).2 j =
        (simPatchLevel D R ℓ res₁.1).2 +
          ∑ j ∈ Finset.Icc (D + 1 - k) D, res₁.2 j := by
      rw [hIcc, Finset.sum_insert hnot]
      dsimp only [simPatchBottomUpAux, ℓ]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ D - k := by simp only [Finset.mem_Icc] at hj; omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    dsimp only [simPatchBottomUpAux]
    rw [show ∑ j ∈ Finset.Icc (D + 1 - (k + 1)) D,
          (if j = D - k then (simPatchLevel D R (D - k) res₁.1).2 else res₁.2 j) =
        (simPatchLevel D R ℓ res₁.1).2 + ∑ j ∈ Finset.Icc (D + 1 - k) D, res₁.2 j from hsum]
    linarith

theorem simPatchBottomUp_triggers_le {D R : ℕ} (hD : 1 ≤ D) (hR : 2 ≤ R) (S : Multiset ℝ) :
    (R - 1) * ∑ ℓ ∈ Finset.Icc 1 D, (simPatchBottomUp D R 1 S).2 ℓ ≤ S.card := by
  have h := simPatchBottomUpAux_triggers_le (D := D) hR D le_rfl S
  unfold simPatchBottomUp
  have h1 : D + 1 - 1 = D := by omega
  have h2 : D + 1 - D = 1 := by omega
  rw [h1]
  rw [h2] at h
  omega

theorem simPatchBottomUpAux_zero (D R : ℕ) :
    ∀ k, simPatchBottomUpAux D R k 0 = (0, fun _ ↦ 0)
  | 0 => rfl
  | k + 1 => by
    simp only [simPatchBottomUpAux, simPatchBottomUpAux_zero D R k, simPatchLevel_zero]
    congr 1; funext j; split_ifs <;> rfl

theorem simPatchBottomUp_zero (D R ℓ : ℕ) :
    simPatchBottomUp D R ℓ 0 = (0, fun _ ↦ 0) :=
  simPatchBottomUpAux_zero D R _

/-- Every level-`ℓ` open interval (`ℓ_stop ≤ ℓ ≤ D`) has `≤ R` crossings
after `simPatchBottomUp`. -/
theorem simPatchBottomUpAux_bound {D R : ℕ} (hR : 2 ≤ R) :
    ∀ (k : ℕ), k ≤ D → ∀ (S : Multiset ℝ) (ℓ : ℕ),
      D + 1 - k ≤ ℓ → ℓ ≤ D →
      ∀ q < 2 ^ ℓ,
        ((simPatchBottomUpAux D R k S).1.filter fun y ↦
          ((q * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 < y ∧
          y < (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2).card ≤ R := by
  intro k; induction k with
  | zero => intro _ _ ℓ h1 h2; omega
  | succ k ih =>
    intro hk S ℓ h1 h2 q hq
    set res₁ := simPatchBottomUpAux D R k S
    set ℓ₀ := D - k
    by_cases heq : ℓ = ℓ₀
    · subst heq
      exact (simPatchLevelAux_bounds (D := D) (ℓ := ℓ₀) hR (2 ^ ℓ₀) res₁.1).1 q hq
    · have hgt : D + 1 - k ≤ ℓ := by omega
      have hprev := ih (by omega) S ℓ hgt h2 q hq
      have hcompat : ∀ q₀ < 2 ^ ℓ₀,
          ((((q₀ + 1) * 2 ^ (D - ℓ₀) : ℕ) : ℝ) - 1 / 2 ≤ ((q * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2) ∨
          ((((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 ≤ ((q₀ * 2 ^ (D - ℓ₀) : ℕ) : ℝ) - 1 / 2) ∨
          (((q₀ * 2 ^ (D - ℓ₀) : ℕ) : ℝ) - 1 / 2 ≤ ((q * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 ∧
            (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 ≤
              (((q₀ + 1) * 2 ^ (D - ℓ₀) : ℕ) : ℝ) - 1 / 2) := by
        intro q₀ _
        have hpow : 2 ^ (D - ℓ₀) = 2 ^ (ℓ - ℓ₀) * 2 ^ (D - ℓ) := by
          rw [← pow_add, show ℓ - ℓ₀ + (D - ℓ) = D - ℓ₀ by omega]
        set ratio := 2 ^ (ℓ - ℓ₀)
        have hrat_pos : 0 < ratio := Nat.two_pow_pos _
        by_cases hA : (q₀ + 1) * ratio ≤ q
        · left
          have : (q₀ + 1) * 2 ^ (D - ℓ₀) ≤ q * 2 ^ (D - ℓ) := by
            rw [hpow, ← mul_assoc]; exact Nat.mul_le_mul_right _ hA
          have hR' : (((q₀ + 1) * 2 ^ (D - ℓ₀) : ℕ) : ℝ) ≤ ((q * 2 ^ (D - ℓ) : ℕ) : ℝ) := by
            exact_mod_cast this
          linarith
        · by_cases hB : q + 1 ≤ q₀ * ratio
          · right; left
            have : (q + 1) * 2 ^ (D - ℓ) ≤ q₀ * 2 ^ (D - ℓ₀) := by
              rw [hpow, ← mul_assoc]; exact Nat.mul_le_mul_right _ hB
            have hR' : (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) ≤ ((q₀ * 2 ^ (D - ℓ₀) : ℕ) : ℝ) := by
              exact_mod_cast this
            linarith
          · right; right
            have h1' : q₀ * 2 ^ (D - ℓ₀) ≤ q * 2 ^ (D - ℓ) := by
              rw [hpow, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
            have h2' : (q + 1) * 2 ^ (D - ℓ) ≤ (q₀ + 1) * 2 ^ (D - ℓ₀) := by
              rw [hpow, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
            have h1R : ((q₀ * 2 ^ (D - ℓ₀) : ℕ) : ℝ) ≤ ((q * 2 ^ (D - ℓ) : ℕ) : ℝ) := by
              exact_mod_cast h1'
            have h2R : (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) ≤ (((q₀ + 1) * 2 ^ (D - ℓ₀) : ℕ) : ℝ) := by
              exact_mod_cast h2'
            exact ⟨by linarith, by linarith⟩
      exact (simPatchLevelAux_bounds (D := D) (ℓ := ℓ₀) hR (2 ^ ℓ₀) res₁.1).2 _ _ hcompat hprev

theorem simPatchBottomUp_bound {D R ℓ_stop ℓ : ℕ} (hR : 2 ≤ R) (hℓs : 1 ≤ ℓ_stop)
    (hℓ1 : ℓ_stop ≤ ℓ) (hℓD : ℓ ≤ D) (S : Multiset ℝ) (q : ℕ) (hq : q < 2 ^ ℓ) :
    ((simPatchBottomUp D R ℓ_stop S).1.filter fun y ↦
      ((q * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 < y ∧
      y < (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2).card ≤ R := by
  unfold simPatchBottomUp
  exact simPatchBottomUpAux_bound hR (D + 1 - ℓ_stop) (by omega) S ℓ (by omega) hℓD q hq

theorem simPatchBottomUp_eq_aux (D R ℓ_stop : ℕ) (S : Multiset ℝ) :
    simPatchBottomUp D R ℓ_stop S = simPatchBottomUpAux D R (D + 1 - ℓ_stop) S := by
  unfold simPatchBottomUp; rfl

theorem simPatchBottomUp_card_le {D R ℓ_stop : ℕ} (hR : 2 ≤ R) (hℓs : 1 ≤ ℓ_stop)
    (S : Multiset ℝ) :
    (simPatchBottomUp D R ℓ_stop S).1.card ≤ S.card := by
  have h := simPatchBottomUpAux_triggers_le (D := D) hR (D + 1 - ℓ_stop) (by omega) S
  unfold simPatchBottomUp; omega

/-- `y` is a level-`ℓ` gridline corner coordinate `k - 1/2` with `2^(D - ℓ) ∣ k`. -/
def isCornerAtLevel (D ℓ : ℕ) (y : ℝ) : Prop :=
  ∃ k : ℕ, 2 ^ (D - ℓ) ∣ k ∧ y = (k : ℝ) - 1 / 2

theorem isCornerAtLevel_of_lineLevel_lt {D ℓ_u ℓ v : ℕ} (hD : 1 ≤ D) (hℓu1 : 1 ≤ ℓ_u)
    (hℓuD : ℓ_u ≤ D) (h : lineLevel D v ≤ ℓ_u) (hℓ_le : ℓ_u ≤ ℓ) :
    isCornerAtLevel D ℓ ((v : ℝ) - 1 / 2) := by
  have hdvd : 2 ^ (D - ℓ_u) ∣ v := (lineLevel_le_iff hD hℓu1 hℓuD).mp h
  exact ⟨v, (Nat.pow_dvd_pow 2 (by omega)).trans hdvd, rfl⟩

theorem not_strict_of_isCornerAtLevel {D ℓ_stop ℓ : ℕ} (hℓ_le : ℓ_stop ≤ ℓ) {y : ℝ}
    (hc : isCornerAtLevel D ℓ_stop y) (q : ℕ) :
    ¬ (((q * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 < y ∧
      y < (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2) := by
  obtain ⟨k, hdvd, rfl⟩ := hc
  have hdvd' : 2 ^ (D - ℓ) ∣ k := (Nat.pow_dvd_pow 2 (by omega)).trans hdvd
  obtain ⟨m, rfl⟩ := hdvd'
  rintro ⟨h1, h2⟩
  have hpow : 0 < 2 ^ (D - ℓ) := Nat.two_pow_pos _
  have hlt1 : q * 2 ^ (D - ℓ) < m * 2 ^ (D - ℓ) := by
    rw [mul_comm m]
    have : ((q * 2 ^ (D - ℓ) : ℕ) : ℝ) < ((2 ^ (D - ℓ) * m : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hlt2 : m * 2 ^ (D - ℓ) < (q + 1) * 2 ^ (D - ℓ) := by
    rw [mul_comm m]
    have : ((2 ^ (D - ℓ) * m : ℕ) : ℝ) < (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hq1 : q < m := by nlinarith
  have hq2 : m < q + 1 := by nlinarith
  omega

private theorem simPatchInterval_add_corners {R : ℕ} {lo hi : ℝ} {S C : Multiset ℝ}
    (hC : ∀ y ∈ C, ¬ (lo < y ∧ y < hi)) :
    simPatchInterval R lo hi (S + C) =
      ((simPatchInterval R lo hi S).1 + C, (simPatchInterval R lo hi S).2) := by
  classical
  have hCin : C.filter (fun y ↦ lo < y ∧ y < hi) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro y hy; exact hC y (Multiset.mem_filter.mp hy).1 (Multiset.mem_filter.mp hy).2
  have hCout : C.filter (fun y ↦ ¬ (lo < y ∧ y < hi)) = C := by
    rw [Multiset.filter_eq_self]
    exact hC
  have hin : (S + C).filter (fun y ↦ lo < y ∧ y < hi) = S.filter (fun y ↦ lo < y ∧ y < hi) := by
    rw [Multiset.filter_add, hCin, add_zero]
  have hout : (S + C).filter (fun y ↦ ¬ (lo < y ∧ y < hi)) =
      S.filter (fun y ↦ ¬ (lo < y ∧ y < hi)) + C := by
    rw [Multiset.filter_add, hCout]
  unfold simPatchInterval
  dsimp only
  by_cases h : R < (S.filter fun y ↦ lo < y ∧ y < hi).card
  · simp only [h, hin, hout, ↓reduceDIte, Prod.mk.injEq, and_true]
    ac_rfl
  · simp only [h, hin, ↓reduceDIte]

private theorem simPatchLevelAux_add_corners {D R ℓ_stop ℓ : ℕ} (hℓ : ℓ_stop ≤ ℓ)
    {C : Multiset ℝ} (hC : ∀ y ∈ C, isCornerAtLevel D ℓ_stop y) :
    ∀ (n : ℕ) (S : Multiset ℝ),
      simPatchLevelAux D R ℓ n (S + C) =
        ((simPatchLevelAux D R ℓ n S).1 + C, (simPatchLevelAux D R ℓ n S).2)
  | 0, _ => rfl
  | n + 1, S => by
    have ih := simPatchLevelAux_add_corners (R := R) hℓ hC n S
    dsimp only [simPatchLevelAux]
    rw [ih]
    have hstep := simPatchInterval_add_corners (R := R)
      (lo := ((n * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2)
      (hi := (((n + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2)
      (S := (simPatchLevelAux D R ℓ n S).1) (C := C)
      (fun y hy ↦ not_strict_of_isCornerAtLevel hℓ (hC y hy) n)
    rw [hstep]

theorem simPatchBottomUpAux_add_corners {D R ℓ_stop : ℕ} {C : Multiset ℝ}
    (hC : ∀ y ∈ C, isCornerAtLevel D ℓ_stop y) :
    ∀ (k : ℕ), k ≤ D + 1 - ℓ_stop → ∀ (S : Multiset ℝ),
      simPatchBottomUpAux D R k (S + C) =
        ((simPatchBottomUpAux D R k S).1 + C, (simPatchBottomUpAux D R k S).2)
  | 0, _, _ => rfl
  | k + 1, hk, S => by
    have ih := simPatchBottomUpAux_add_corners (R := R) hC k (by omega) S
    dsimp only [simPatchBottomUpAux, simPatchLevel]
    rw [ih]
    have hstep := simPatchLevelAux_add_corners (D := D) (R := R) (ℓ := D - k) (by omega) hC
      (2 ^ (D - k)) (simPatchBottomUpAux D R k S).1
    rw [hstep]

theorem simPatchBottomUp_add_corners {D R ℓ_stop : ℕ} {C : Multiset ℝ}
    (hC : ∀ y ∈ C, isCornerAtLevel D ℓ_stop y) (S : Multiset ℝ) :
    simPatchBottomUp D R ℓ_stop (S + C) =
      ((simPatchBottomUp D R ℓ_stop S).1 + C, (simPatchBottomUp D R ℓ_stop S).2) := by
  unfold simPatchBottomUp
  exact simPatchBottomUpAux_add_corners hC (D + 1 - ℓ_stop) le_rfl S

end MultisetSimulation

/-! ### Phase 1: Vertical Bottom-Up Patching, Portal Snapping & 0-Cost Point Patching -/

section Phase1Vert

/-- Equivalence between `Tuple.sort y ⟨0, hc⟩` / `⟨c - 1, _⟩` and `Finset.min'` / `Finset.max'`. -/
private theorem tuple_sort_zero_eq_min' {c : ℕ} (hc : 0 < c) (y : Fin c → ℝ)
    (S : Multiset ℝ) (hS : S = ((List.finRange c).map y : List ℝ))
    (hne : S.toFinset.Nonempty) :
    y (Tuple.sort y ⟨0, hc⟩) = S.toFinset.min' hne := by
  have hmem : y (Tuple.sort y ⟨0, hc⟩) ∈ S.toFinset := by
    rw [Multiset.mem_toFinset, hS]; exact Multiset.mem_coe.mpr (List.mem_map.mpr
      ⟨_, List.mem_finRange _, rfl⟩)
  refine le_antisymm ?_ (Finset.min'_le _ _ hmem)
  refine Finset.le_min' _ _ _ fun x hx ↦ ?_
  rw [Multiset.mem_toFinset, hS] at hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
  have h0 : (⟨0, hc⟩ : Fin c) ≤ (Tuple.sort y).symm i := Fin.le_def.mpr (Nat.zero_le _)
  simpa using Tuple.monotone_sort y h0

private theorem tuple_sort_last_eq_max' {c : ℕ} (hc : 0 < c) (y : Fin c → ℝ)
    (S : Multiset ℝ) (hS : S = ((List.finRange c).map y : List ℝ))
    (hne : S.toFinset.Nonempty) :
    y (Tuple.sort y ⟨c - 1, by omega⟩) = S.toFinset.max' hne := by
  have hmem : y (Tuple.sort y ⟨c - 1, by omega⟩) ∈ S.toFinset := by
    rw [Multiset.mem_toFinset, hS]; exact Multiset.mem_coe.mpr (List.mem_map.mpr
      ⟨_, List.mem_finRange _, rfl⟩)
  refine le_antisymm (Finset.le_max' _ _ hmem) ?_
  refine Finset.max'_le _ _ _ fun x hx ↦ ?_
  rw [Multiset.mem_toFinset, hS] at hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
  have hle : (Tuple.sort y).symm i ≤ ⟨c - 1, by omega⟩ :=
    Fin.le_def.mpr (by dsimp only; have := ((Tuple.sort y).symm i).isLt; omega)
  simpa using Tuple.monotone_sort y hle

/-- Single-interval vertical patching step matching `simPatchInterval` 1-to-1 on `lineYs`. -/
private theorem patchVertOpenInterval {D R : ℕ} (hR : 2 ≤ R) (u v₀ v₁ : ℕ)
    (hu1 : 1 ≤ u) (huD : u < 2 ^ D) (hv : v₀ ≤ v₁)
    (W : List (AtomicStep D)) (hW : ValidAtomicWalk W) :
    let lo : ℝ := (v₀ : ℝ) - 1 / 2
    let hi : ℝ := (v₁ : ℝ) - 1 / 2
    ∃ W' : List (AtomicStep D),
      ValidAtomicWalk W' ∧
      (∀ hW' : W' ≠ [], (W'.head hW').cx = (W.head hW.1).cx ∧
        (W'.head hW').cy = (W.head hW.1).cy ∧ (W'.head hW').p = (W.head hW.1).p) ∧
      (∀ hW' : W' ≠ [], (W'.getLast hW').cx = (W.getLast hW.1).cx ∧
        (W'.getLast hW').cy = (W.getLast hW.1).cy ∧ (W'.getLast hW').q = (W.getLast hW.1).q) ∧
      (∀ cx cy, atomicWalkVisits W cx cy → atomicWalkVisits W' cx cy) ∧
      walkAtomicLen W' ≤ walkAtomicLen W +
        6 * (hi - lo) * ((simPatchInterval R lo hi (lineYs W u)).2 : ℝ) ∧
      lineYs W' u = (simPatchInterval R lo hi (lineYs W u)).1 ∧
      (∀ u' ≠ u, lineYs W' u' = lineYs W u') ∧
      (∃ extraH : List (ℕ × ℝ),
        (horizCrossList W').Perm (horizCrossList W ++ extraH) ∧
        ∀ e ∈ extraH, e.2 = (u : ℝ) - 1 / 2 ∧ v₀ < e.1 ∧ e.1 < v₁) := by
  classical
  set lo : ℝ := (v₀ : ℝ) - 1 / 2
  set hi : ℝ := (v₁ : ℝ) - 1 / 2
  let P : AtomicStep D → AtomicStep D → Bool := fun s₁ s₂ ↦
    decide (isVertCross u s₁ s₂ ∧ lo < ptY s₁.q ∧ ptY s₁.q < hi)
  let vcFn : AtomicStep D × AtomicStep D → Option (ℕ × ℝ) := fun e ↦
    if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then some (e.2.cx.val, ptY e.1.q)
    else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then some (e.1.cx.val, ptY e.1.q)
    else none
  have hvc_iff : ∀ e : AtomicStep D × AtomicStep D,
      vcFn e = some (u, ptY e.1.q) ↔ isVertCross u e.1 e.2 := by
    intro e; rw [isVertCross_iff]; dsimp only [vcFn]
    by_cases h1 : e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      constructor
      · intro hEq; injection hEq with hp
        exact ⟨h1.1, Or.inl ⟨by have := congrArg Prod.fst hp; omega, congrArg Prod.fst hp⟩⟩
      · rintro ⟨_, ⟨_, hr⟩ | ⟨hl, hr⟩⟩
        · simp [hr]
        · omega
    · by_cases h2 : e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        constructor
        · intro hEq; injection hEq with hp; exact ⟨h2.1, Or.inr ⟨congrArg Prod.fst hp,
            by have := congrArg Prod.fst hp; omega⟩⟩
        · rintro ⟨_, ⟨hl, hr⟩ | ⟨hl, _⟩⟩
          · omega
          · simp [hl]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        constructor
        · intro h; cases h
        · rintro ⟨hcy, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩
          · exact absurd ⟨hcy, by omega⟩ h1
          · exact absurd ⟨hcy, by omega⟩ h2
  have hvc_line : ∀ (e : AtomicStep D × AtomicStep D) (w : ℕ × ℝ),
      vcFn e = some w → w.2 = ptY e.1.q ∧ (w.1 = u ↔ isVertCross u e.1 e.2) := by
    intro e w hw
    have h2 : w.2 = ptY e.1.q := by
      dsimp only [vcFn] at hw; split_ifs at hw <;> (injection hw with h; rw [← h])
    refine ⟨h2, ⟨fun h1 ↦ ?_, fun hvc ↦ ?_⟩⟩
    · have hw' : vcFn e = some (u, ptY e.1.q) := by rw [hw]; congr 1; exact Prod.ext h1 h2
      exact (hvc_iff e).mp hw'
    · have hw' := (hvc_iff e).mpr hvc
      rw [hw] at hw'; injection hw' with h; exact congrArg Prod.fst h
  have hsel_eq_in : (((W.consecutivePairs.filter fun e ↦ P e.1 e.2).map fun e ↦ ptY e.1.q) :
      Multiset ℝ) = (lineYs W u).filter fun y ↦ lo < y ∧ y < hi := by
    have hgen : ∀ L : List (AtomicStep D × AtomicStep D),
        ((L.filter fun e ↦ P e.1 e.2).map fun e ↦ ptY e.1.q) =
          (((L.filterMap vcFn).filter fun w ↦ decide (w.1 = u)).map Prod.snd).filter
            fun y ↦ decide (lo < y ∧ y < hi) := by
      intro L; induction L with
      | nil => simp
      | cons e tl ih =>
        rw [List.filter_cons, List.filterMap_cons]
        cases hvc : vcFn e with
        | none =>
          have hP : P e.1 e.2 = false := by
            refine decide_eq_false fun h ↦ ?_
            have := (hvc_iff e).mpr h.1; rw [hvc] at this; cases this
          simp [hP, ih]
        | some w =>
          obtain ⟨hw2, hw1⟩ := hvc_line e w hvc
          by_cases hu : w.1 = u
          · have hvc_u : isVertCross u e.1 e.2 := hw1.mp hu
            simp only [List.filter_cons, decide_eq_true hu, ↓reduceIte, List.map_cons, hw2]
            by_cases hlo : lo < ptY e.1.q ∧ ptY e.1.q < hi
            · have hP : P e.1 e.2 = true := decide_eq_true ⟨hvc_u, hlo.1, hlo.2⟩
              simp [hP, hlo, ih]
            · have hP : P e.1 e.2 = false := decide_eq_false fun h ↦ hlo ⟨h.2.1, h.2.2⟩
              simp [hP, hlo, ih]
          · have hP : P e.1 e.2 = false := decide_eq_false fun h ↦ hu (hw1.mpr h.1)
            simp [hP, decide_eq_false hu, ih]
    unfold lineYs; rw [vertCrossList_eq_filterMap]
    have h1 := congrArg (fun L : List ℝ ↦ (L : Multiset ℝ)) (hgen W.consecutivePairs)
    simpa only [Multiset.filter_coe] using h1
  have hnsel_eq_out :
      ((((((W.consecutivePairs.filter fun e ↦ !P e.1 e.2).filterMap vcFn).filter
        fun w ↦ decide (w.1 = u)).map Prod.snd) : List ℝ) : Multiset ℝ) =
      (lineYs W u).filter fun y ↦ ¬ (lo < y ∧ y < hi) := by
    have hgen : ∀ L : List (AtomicStep D × AtomicStep D),
        (((L.filter fun e ↦ !P e.1 e.2).filterMap vcFn).filter
            fun w ↦ decide (w.1 = u)).map Prod.snd =
          (((L.filterMap vcFn).filter fun w ↦ decide (w.1 = u)).map Prod.snd).filter
            fun y ↦ decide (¬ (lo < y ∧ y < hi)) := by
      intro L; induction L with
      | nil => simp
      | cons e tl ih =>
        rw [List.filter_cons, List.filterMap_cons]
        cases hvc : vcFn e with
        | none =>
          have hP : P e.1 e.2 = false := decide_eq_false fun h ↦ by
            have := (hvc_iff e).mpr h.1; rw [hvc] at this; cases this
          simp [hP, hvc, ih]
        | some w =>
          obtain ⟨hw2, hw1⟩ := hvc_line e w hvc
          by_cases hu : w.1 = u
          · have hvc_u : isVertCross u e.1 e.2 := hw1.mp hu
            simp only [List.filter_cons, decide_eq_true hu, ↓reduceIte, List.map_cons, hw2]
            by_cases hlo : lo < ptY e.1.q ∧ ptY e.1.q < hi
            · have hP : P e.1 e.2 = true := decide_eq_true ⟨hvc_u, hlo.1, hlo.2⟩
              simp [hP, hlo, ih]
            · have hP : P e.1 e.2 = false := decide_eq_false fun h ↦ hlo ⟨h.2.1, h.2.2⟩
              simp [hP, hvc, hu, hw2, hlo, ih]
          · have hP : P e.1 e.2 = false := decide_eq_false fun h ↦ hu (hw1.mpr h.1)
            simp [hP, hvc, hu, ih]
    unfold lineYs; rw [vertCrossList_eq_filterMap]
    have h1 := congrArg (fun L : List ℝ ↦ (L : Multiset ℝ)) (hgen W.consecutivePairs)
    simpa only [Multiset.filter_coe] using h1
  have hnsel_other : ∀ u' ≠ u,
      ((((W.consecutivePairs.filter fun e ↦ !P e.1 e.2).filterMap vcFn).filter
        fun w ↦ decide (w.1 = u')).map Prod.snd) =
      (((vertCrossList W).filter fun w ↦ decide (w.1 = u')).map Prod.snd) := by
    intro u' hu'
    have hgen : ∀ L : List (AtomicStep D × AtomicStep D),
        (((L.filter fun e ↦ !P e.1 e.2).filterMap vcFn).filter
            fun w ↦ decide (w.1 = u')).map Prod.snd =
          (((L.filterMap vcFn).filter fun w ↦ decide (w.1 = u')).map Prod.snd) := by
      intro L; induction L with
      | nil => simp
      | cons e tl ih =>
        rw [List.filter_cons, List.filterMap_cons]
        cases hvc : vcFn e with
        | none =>
          by_cases hP : P e.1 e.2 = true <;> simp [hP, hvc, ih]
        | some w =>
          obtain ⟨_, hw1⟩ := hvc_line e w hvc
          by_cases hu'w : w.1 = u'
          · have hne : w.1 ≠ u := by omega
            have hP : P e.1 e.2 = false := decide_eq_false fun h ↦ hne (hw1.mpr h.1)
            simp [hP, hvc, hu'w, ih]
          · by_cases hP : P e.1 e.2 = true <;> simp [hP, hvc, hu'w, ih]
    exact hgen W.consecutivePairs
  set S_in := (lineYs W u).filter fun y ↦ lo < y ∧ y < hi
  by_cases htrig : R < S_in.card
  · have hP_spec : ∀ s₁ s₂, P s₁ s₂ = true →
        isVertCross u s₁ s₂ ∧ lo ≤ ptY s₁.q ∧ ptY s₁.q ≤ hi ∧ v₀ ≤ s₁.cy.val ∧ s₁.cy.val < v₁ := by
      intro s₁ s₂ hP
      obtain ⟨hvc, hlo, hhi⟩ := of_decide_eq_true hP
      have hcy := (inLeafCell_iff D s₁.cx s₁.cy s₁.q).mp s₁.hq
      have hv0_le : v₀ ≤ s₁.cy.val := by
        have : (v₀ : ℝ) < (s₁.cy.val : ℝ) + 1 := by dsimp only [lo] at hlo; linarith [hcy.2.2.2]
        have : v₀ < s₁.cy.val + 1 := by exact_mod_cast this
        omega
      have hv1_gt : s₁.cy.val < v₁ := by
        have : (s₁.cy.val : ℝ) < (v₁ : ℝ) := by dsimp only [hi] at hhi; linarith [hcy.2.2.1]
        exact_mod_cast this
      exact ⟨hvc, hlo.le, hhi.le, hv0_le, hv1_gt⟩
    have hle_lh : lo ≤ hi := by
      dsimp only [lo, hi]
      have : (v₀ : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast hv
      linarith
    obtain ⟨W', hW'_val, hW'_hd, hW'_gl, hW'_vis, hW'_len, hW'_vc_both, _,
        extraH, hW'_hc, hW'_ex, _, _⟩ :=
      patchVertPred W hW u v₀ v₁ hu1 huD lo hi hle_lh P hP_spec
    have hW'_vc := fun hc ↦ (hW'_vc_both hc).2
    have hc_eq : (W.consecutivePairs.filter fun e ↦ P e.1 e.2).length = S_in.card := by
      have := congrArg Multiset.card hsel_eq_in
      simpa using this
    have hc_pos : 0 < (W.consecutivePairs.filter fun e ↦ P e.1 e.2).length := by omega
    have hne_fin : S_in.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < S_in.card)
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    have hsim_eq : simPatchInterval R lo hi (lineYs W u) =
        ((lineYs W u).filter (fun y ↦ ¬ (lo < y ∧ y < hi)) +
          Multiset.replicate (if S_in.card % 2 = 0 then 2 else 1)
            (if S_in.card % 2 = 0 then S_in.toFinset.min' hne_fin
              else S_in.toFinset.max' hne_fin), 1) := by
      have htrig' : R < ((lineYs W u).filter fun y ↦ lo < y ∧ y < hi).card := htrig
      unfold simPatchInterval
      dsimp only
      simp only [htrig', ↓reduceDIte]
      rfl
    refine ⟨W', hW'_val, hW'_hd, hW'_gl, hW'_vis, ?_, ?_, ?_, ⟨extraH, hW'_hc, hW'_ex⟩⟩
    · rw [hsim_eq]; simpa using hW'_len
    · have hperm_u := ((hW'_vc hc_pos).filter (fun w ↦ decide (w.1 = u))).map Prod.snd
      let yFn : Fin (W.consecutivePairs.filter fun e ↦ P e.1 e.2).length → ℝ :=
        fun i ↦ ptY ((W.consecutivePairs.filter fun e ↦ P e.1 e.2)[i.val]'i.isLt).1.q
      have hW'_u : lineYs W' u =
          (((((W.consecutivePairs.filter fun e ↦ !P e.1 e.2).filterMap vcFn).filter
            fun w ↦ decide (w.1 = u)).map Prod.snd : List ℝ) : Multiset ℝ) +
          Multiset.replicate
            (if (W.consecutivePairs.filter fun e ↦ P e.1 e.2).length % 2 = 0 then 2 else 1)
            (if (W.consecutivePairs.filter fun e ↦ P e.1 e.2).length % 2 = 0 then
              yFn (Tuple.sort yFn ⟨0, hc_pos⟩)
            else
              yFn (Tuple.sort yFn
                ⟨(W.consecutivePairs.filter fun e ↦ P e.1 e.2).length - 1, by omega⟩)) := by
        unfold lineYs
        rw [Multiset.coe_eq_coe.mpr hperm_u]
        simp only [List.filter_append, List.map_append, List.filter_replicate, decide_true,
          ↓reduceIte, List.map_replicate, ← Multiset.coe_add, Multiset.coe_replicate]
        split_ifs <;> rfl
      rw [hW'_u, hnsel_eq_out, hsim_eq]
      dsimp only
      congr 1
      have hS_fin : S_in =
          ((List.finRange (W.consecutivePairs.filter fun e ↦ P e.1 e.2).length).map yFn :
            List ℝ) := by
        rw [← hsel_eq_in]
        congr 1
        refine List.ext_getElem (by simp) fun i hi _ ↦ by simp [yFn, List.getElem_finRange]
      by_cases hmod : (W.consecutivePairs.filter fun e ↦ P e.1 e.2).length % 2 = 0
      · have hmod' : S_in.card % 2 = 0 := by omega
        simp only [hmod, hmod', ↓reduceIte]
        congr 1
        exact tuple_sort_zero_eq_min' hc_pos yFn S_in hS_fin hne_fin
      · have hmod' : S_in.card % 2 ≠ 0 := by omega
        simp only [hmod, hmod', ↓reduceIte]
        congr 1
        exact tuple_sort_last_eq_max' hc_pos yFn S_in hS_fin hne_fin
    · intro u' hu'
      have hperm_u' := ((hW'_vc hc_pos).filter (fun w ↦ decide (w.1 = u'))).map Prod.snd
      unfold lineYs
      rw [Multiset.coe_eq_coe.mpr hperm_u']
      simp only [List.filter_append, List.filter_replicate,
        decide_eq_false hu'.symm, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact congrArg (fun L : List ℝ ↦ (L : Multiset ℝ)) (hnsel_other u' hu')
  · have hsim0 : simPatchInterval R lo hi (lineYs W u) = (lineYs W u, 0) := by
      have htrig' : ¬ R < ((lineYs W u).filter fun y ↦ lo < y ∧ y < hi).card := htrig
      unfold simPatchInterval; dsimp only; simp only [htrig', ↓reduceDIte]
    refine ⟨W, hW, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ h ↦ h,
      by rw [hsim0]; simp, by rw [hsim0], fun _ _ ↦ rfl,
      ⟨[], by simp, fun _ h ↦ by cases h⟩⟩

/-- Patch all `n` level-`ℓ` open intervals on line `u` (`lineLevel D u ≤ ℓ ≤ D`). -/
private theorem patchVertLevelAux {D R : ℕ} (hD : 1 ≤ D) (hR : 2 ≤ R) (u ℓ : ℕ)
    (hu1 : 1 ≤ u) (huD : u < 2 ^ D) (hℓu : lineLevel D u ≤ ℓ) (hℓD : ℓ ≤ D) :
    ∀ (n : ℕ), n ≤ 2 ^ ℓ → ∀ (W : List (AtomicStep D)) (hW : ValidAtomicWalk W),
      ∃ W' : List (AtomicStep D),
        ValidAtomicWalk W' ∧
        (∀ hW' : W' ≠ [], (W'.head hW').cx = (W.head hW.1).cx ∧
          (W'.head hW').cy = (W.head hW.1).cy ∧ (W'.head hW').p = (W.head hW.1).p) ∧
        (∀ hW' : W' ≠ [], (W'.getLast hW').cx = (W.getLast hW.1).cx ∧
          (W'.getLast hW').cy = (W.getLast hW.1).cy ∧ (W'.getLast hW').q = (W.getLast hW.1).q) ∧
        (∀ cx cy, atomicWalkVisits W cx cy → atomicWalkVisits W' cx cy) ∧
        walkAtomicLen W' ≤ walkAtomicLen W +
          6 * cellWidth D ℓ * ((simPatchLevelAux D R ℓ n (lineYs W u)).2 : ℝ) ∧
        lineYs W' u = (simPatchLevelAux D R ℓ n (lineYs W u)).1 ∧
        (∀ u' ≠ u, lineYs W' u' = lineYs W u') ∧
        (∃ extraH : List (ℕ × ℝ),
          (horizCrossList W').Perm (horizCrossList W ++ extraH) ∧
          ∀ e ∈ extraH, e.2 = (u : ℝ) - 1 / 2 ∧ lineLevel D u < lineLevel D e.1) := by
  have hℓ1 : 1 ≤ ℓ := (lineLevel_bounds hD u).1.trans hℓu
  intro n; induction n with
  | zero =>
    intro _ W hW
    exact ⟨W, hW, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ h ↦ h,
      by simp [simPatchLevelAux], rfl, fun _ _ ↦ rfl, ⟨[], by simp, fun _ h ↦ by cases h⟩⟩
  | succ n ih =>
    intro hn W hW
    obtain ⟨W₁, h1_val, h1_hd, h1_gl, h1_vis, h1_len, h1_yu, h1_yo, ex₁, h1_hc, h1_ex⟩ :=
      ih (by omega) W hW
    set v₀ := n * 2 ^ (D - ℓ)
    set v₁ := (n + 1) * 2 ^ (D - ℓ)
    have hv_le : v₀ ≤ v₁ := Nat.mul_le_mul_right _ (Nat.le_succ n)
    obtain ⟨W₂, h2_val, h2_hd, h2_gl, h2_vis, h2_len, h2_yu, h2_yo, ex₂, h2_hc, h2_ex⟩ :=
      patchVertOpenInterval hR u v₀ v₁ hu1 huD hv_le W₁ h1_val
    have hdiff : ((v₁ : ℝ) - 1 / 2) - ((v₀ : ℝ) - 1 / 2) = cellWidth D ℓ := by
      rw [cellWidth_eq]; dsimp only [v₀, v₁]; push_cast; ring
    refine ⟨W₂, h2_val,
      fun hne ↦ by
        obtain ⟨a, b, c⟩ := h2_hd hne; obtain ⟨d, e, f⟩ := h1_hd h1_val.1
        exact ⟨a.trans d, b.trans e, c.trans f⟩,
      fun hne ↦ by
        obtain ⟨a, b, c⟩ := h2_gl hne; obtain ⟨d, e, f⟩ := h1_gl h1_val.1
        exact ⟨a.trans d, b.trans e, c.trans f⟩,
      fun cx cy h ↦ h2_vis cx cy (h1_vis cx cy h), ?_, ?_,
      fun u' hu' ↦ (h2_yo u' hu').trans (h1_yo u' hu'),
      ⟨ex₁ ++ ex₂, h2_hc.trans ((h1_hc.append (List.Perm.refl _)).trans
        (by rw [List.append_assoc])), fun e he ↦ ?_⟩⟩
    · dsimp only [simPatchLevelAux]
      rw [h1_yu] at h2_len
      dsimp only [v₀, v₁] at hdiff h2_len
      rw [hdiff] at h2_len
      rw [Nat.cast_add]; linarith
    · dsimp only [simPatchLevelAux]; rw [← h1_yu]; exact h2_yu
    · rcases List.mem_append.mp he with h | h
      · exact h1_ex e h
      · obtain ⟨hx, hlo, hhi⟩ := h2_ex e h
        have hv1_eq : v₁ = v₀ + 2 ^ (D - ℓ) := by dsimp only [v₀, v₁]; ring
        exact ⟨hx, lineLevel_strict_between hD hℓ1 hℓD hℓu (dvd_mul_left _ _) hlo (hv1_eq ▸ hhi)⟩

/-- Bottom-up vertical patching of line `u` from level `D` down through `lineLevel D u`. -/
theorem patchVertLineBottomUp {D R : ℕ} (hD : 1 ≤ D) (hR : 2 ≤ R) (u : ℕ)
    (hu1 : 1 ≤ u) (huD : u < 2 ^ D) :
    ∀ (k : ℕ), k ≤ D + 1 - lineLevel D u → ∀ (W : List (AtomicStep D)) (hW : ValidAtomicWalk W),
      ∃ W' : List (AtomicStep D),
        ValidAtomicWalk W' ∧
        (∀ hW' : W' ≠ [], (W'.head hW').cx = (W.head hW.1).cx ∧
          (W'.head hW').cy = (W.head hW.1).cy ∧ (W'.head hW').p = (W.head hW.1).p) ∧
        (∀ hW' : W' ≠ [], (W'.getLast hW').cx = (W.getLast hW.1).cx ∧
          (W'.getLast hW').cy = (W.getLast hW.1).cy ∧ (W'.getLast hW').q = (W.getLast hW.1).q) ∧
        (∀ cx cy, atomicWalkVisits W cx cy → atomicWalkVisits W' cx cy) ∧
        walkAtomicLen W' ≤ walkAtomicLen W +
          ∑ ℓ ∈ Finset.Icc (D + 1 - k) D,
            6 * cellWidth D ℓ * ((simPatchBottomUpAux D R k (lineYs W u)).2 ℓ : ℝ) ∧
        lineYs W' u = (simPatchBottomUpAux D R k (lineYs W u)).1 ∧
        (∀ u' ≠ u, lineYs W' u' = lineYs W u') ∧
        (∃ extraH : List (ℕ × ℝ),
          (horizCrossList W').Perm (horizCrossList W ++ extraH) ∧
          ∀ e ∈ extraH, e.2 = (u : ℝ) - 1 / 2 ∧ lineLevel D u < lineLevel D e.1) := by
  have hℓu_bds := lineLevel_bounds hD u
  intro k; induction k with
  | zero =>
    intro _ W hW
    exact ⟨W, hW, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ h ↦ h,
      by simp [simPatchBottomUpAux], rfl, fun _ _ ↦ rfl, ⟨[], by simp, fun _ h ↦ by cases h⟩⟩
  | succ k ih =>
    intro hk W hW
    obtain ⟨W₁, h1_val, h1_hd, h1_gl, h1_vis, h1_len, h1_yu, h1_yo, ex₁, h1_hc, h1_ex⟩ :=
      ih (by omega) W hW
    set ℓ := D - k
    have hℓu : lineLevel D u ≤ ℓ := by omega
    have hℓD : ℓ ≤ D := by omega
    obtain ⟨W₂, h2_val, h2_hd, h2_gl, h2_vis, h2_len, h2_yu, h2_yo, ex₂, h2_hc, h2_ex⟩ :=
      patchVertLevelAux hD hR u ℓ hu1 huD hℓu hℓD (2 ^ ℓ) le_rfl W₁ h1_val
    have hIcc : Finset.Icc (D + 1 - (k + 1)) D = insert ℓ (Finset.Icc (D + 1 - k) D) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; dsimp only [ℓ]; omega
    have hnot : ℓ ∉ Finset.Icc (D + 1 - k) D := by
      simp only [Finset.mem_Icc]; dsimp only [ℓ]; omega
    refine ⟨W₂, h2_val,
      fun hne ↦ by
        obtain ⟨a, b, c⟩ := h2_hd hne; obtain ⟨d, e, f⟩ := h1_hd h1_val.1
        exact ⟨a.trans d, b.trans e, c.trans f⟩,
      fun hne ↦ by
        obtain ⟨a, b, c⟩ := h2_gl hne; obtain ⟨d, e, f⟩ := h1_gl h1_val.1
        exact ⟨a.trans d, b.trans e, c.trans f⟩,
      fun cx cy h ↦ h2_vis cx cy (h1_vis cx cy h), ?_, ?_,
      fun u' hu' ↦ (h2_yo u' hu').trans (h1_yo u' hu'),
      ⟨ex₁ ++ ex₂, h2_hc.trans ((h1_hc.append (List.Perm.refl _)).trans
        (by rw [List.append_assoc])), fun e he ↦ ?_⟩⟩
    · rw [hIcc, Finset.sum_insert hnot]
      dsimp only [simPatchBottomUpAux, ℓ]
      simp only [↓reduceIte]
      have hrest : ∑ x ∈ Finset.Icc (D + 1 - k) D,
            6 * cellWidth D x *
              ((if x = D - k then
                  (simPatchLevel D R (D - k) (simPatchBottomUpAux D R k (lineYs W u)).1).2
                else (simPatchBottomUpAux D R k (lineYs W u)).2 x : ℕ) : ℝ) =
          ∑ x ∈ Finset.Icc (D + 1 - k) D,
            6 * cellWidth D x * ((simPatchBottomUpAux D R k (lineYs W u)).2 x : ℝ) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ D - k := by simp only [Finset.mem_Icc] at hx; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      rw [hrest]
      change walkAtomicLen W₂ ≤ walkAtomicLen W +
        (6 * cellWidth D ℓ *
            ((simPatchLevel D R ℓ (simPatchBottomUpAux D R k (lineYs W u)).1).2 : ℝ) +
         ∑ x ∈ Finset.Icc (D + 1 - k) D,
           6 * cellWidth D x * ((simPatchBottomUpAux D R k (lineYs W u)).2 x : ℝ))
      unfold simPatchLevel
      rw [← h1_yu]
      linarith
    · dsimp only [simPatchBottomUpAux, ℓ, simPatchLevel] at h2_yu ⊢
      rw [← h1_yu]; exact h2_yu
    · rcases List.mem_append.mp he with h | h
      · exact h1_ex e h
      · exact h2_ex e h

/-- 0-cost point patching on a single vertical line `u`, leaf row `cy`, and coordinate `y₀`:
reduces the multiplicity of `(u, cy.val, y₀)` in `vertCrossRowList` to `≤ 2`, shrinks
`vertCrossRowList` as a sub-multiset, leaves all other `(u', cy', y')` counts unchanged, and
preserves `horizCrossColList` up to permutation. -/
theorem patchVertPoint {D : ℕ} (u : ℕ) (hu1 : 1 ≤ u) (huD : u < 2 ^ D) (cy : Fin (2 ^ D))
    (y₀ : ℝ) (W : List (AtomicStep D)) (hW : ValidAtomicWalk W) :
    ∃ W' : List (AtomicStep D),
      ValidAtomicWalk W' ∧
      (∀ hW' : W' ≠ [], (W'.head hW').cx = (W.head hW.1).cx ∧
        (W'.head hW').cy = (W.head hW.1).cy ∧ (W'.head hW').p = (W.head hW.1).p) ∧
      (∀ hW' : W' ≠ [], (W'.getLast hW').cx = (W.getLast hW.1).cx ∧
        (W'.getLast hW').cy = (W.getLast hW.1).cy ∧ (W'.getLast hW').q = (W.getLast hW.1).q) ∧
      (∀ cx cy', atomicWalkVisits W cx cy' → atomicWalkVisits W' cx cy') ∧
      walkAtomicLen W' ≤ walkAtomicLen W ∧
      ((vertCrossRowList W' : Multiset (ℕ × ℕ × ℝ)).count (u, cy.val, y₀) ≤ 2) ∧
      (∀ t : ℕ × ℕ × ℝ, t ≠ (u, cy.val, y₀) →
        (vertCrossRowList W' : Multiset (ℕ × ℕ × ℝ)).count t =
        (vertCrossRowList W : Multiset (ℕ × ℕ × ℝ)).count t) ∧
      ((vertCrossRowList W' : Multiset (ℕ × ℕ × ℝ)) ≤
        (vertCrossRowList W : Multiset (ℕ × ℕ × ℝ))) ∧
      (horizCrossColList W').Perm (horizCrossColList W) := by
  classical
  let P : AtomicStep D → AtomicStep D → Bool := fun s₁ s₂ ↦
    decide (isVertCross u s₁ s₂ ∧ s₁.cy = cy ∧ ptY s₁.q = y₀)
  have hP_spec : ∀ s₁ s₂, P s₁ s₂ = true →
      isVertCross u s₁ s₂ ∧ y₀ ≤ ptY s₁.q ∧ ptY s₁.q ≤ y₀ ∧ cy.val ≤ s₁.cy.val ∧
        s₁.cy.val < cy.val + 1 := by
    intro s₁ s₂ hP
    obtain ⟨hvc, hcy, hy⟩ := of_decide_eq_true hP
    exact ⟨hvc, hy.ge, hy.le, by rw [hcy], by rw [hcy]; omega⟩
  obtain ⟨W', hW'_val, hW'_hd, hW'_gl, hW'_vis, hW'_len, hW'_vc_both, hW'_c0,
      _, _, _, _, hhcc_perm⟩ :=
    patchVertPred W hW u cy.val (cy.val + 1) hu1 huD y₀ y₀ le_rfl P hP_spec
  have hlen0 : walkAtomicLen W' ≤ walkAtomicLen W := by linarith
  have hhcc : (horizCrossColList W').Perm (horizCrossColList W) := hhcc_perm rfl
  let vcrFn : AtomicStep D × AtomicStep D → Option (ℕ × ℕ × ℝ) := fun e ↦
    if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then
      some (e.2.cx.val, e.1.cy.val, ptY e.1.q)
    else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then
      some (e.1.cx.val, e.1.cy.val, ptY e.1.q)
    else none
  have hvcr_iff : ∀ e : AtomicStep D × AtomicStep D,
      vcrFn e = some (u, cy.val, y₀) ↔ P e.1 e.2 = true := by
    intro e
    dsimp only [vcrFn, P]
    rw [decide_eq_true_iff]
    by_cases h1 : e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      constructor
      · intro hEq; injection hEq with h
        have hu' : e.2.cx.val = u := congrArg Prod.fst h
        have hcy' : e.1.cy.val = cy.val := congrArg (fun p ↦ p.2.1) h
        have hy' : ptY e.1.q = y₀ := congrArg (fun p ↦ p.2.2) h
        exact ⟨⟨h1.1, Or.inl ⟨by omega, hu'⟩⟩, Fin.ext hcy', hy'⟩
      · rintro ⟨⟨_, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩, hcy', hy'⟩
        · simp [hr, hcy', hy']
        · omega
    · by_cases h2 : e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        constructor
        · intro hEq; injection hEq with h
          have hu' : e.1.cx.val = u := congrArg Prod.fst h
          have hcy' : e.1.cy.val = cy.val := congrArg (fun p ↦ p.2.1) h
          have hy' : ptY e.1.q = y₀ := congrArg (fun p ↦ p.2.2) h
          exact ⟨⟨h2.1, Or.inr ⟨hu', by omega⟩⟩, Fin.ext hcy', hy'⟩
        · rintro ⟨⟨_, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩, hcy', hy'⟩
          · omega
          · simp [hl, hcy', hy']
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        constructor
        · intro h; cases h
        · rintro ⟨⟨hcy0, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩, _, _⟩
          · exact absurd ⟨hcy0, by omega⟩ h1
          · exact absurd ⟨hcy0, by omega⟩ h2
  have hcnt_eq : (W.consecutivePairs.filter fun e ↦ P e.1 e.2).length =
      (vertCrossRowList W : Multiset (ℕ × ℕ × ℝ)).count (u, cy.val, y₀) := by
    have hgen : ∀ L : List (AtomicStep D × AtomicStep D),
        (L.filter fun e ↦ P e.1 e.2).length =
        ((L.filterMap vcrFn) : Multiset (ℕ × ℕ × ℝ)).count (u, cy.val, y₀) := by
      intro L; induction L with
      | nil => simp
      | cons e tl ih =>
        rw [List.filter_cons, List.filterMap_cons]
        cases hopt : vcrFn e with
        | none =>
          have hP : P e.1 e.2 = false := by
            cases hp : P e.1 e.2
            · rfl
            · have := (hvcr_iff e).mpr hp; rw [hopt] at this; cases this
          simp [hP, ih]
        | some t =>
          by_cases ht : t = (u, cy.val, y₀)
          · subst ht
            have hP : P e.1 e.2 = true := (hvcr_iff e).mp hopt
            simp [hP, ih]
          · have hP : P e.1 e.2 = false := by
              cases hp : P e.1 e.2
              · rfl
              · have := (hvcr_iff e).mpr hp; rw [hopt] at this
                exact absurd (Option.some.inj this) ht
            simp [hP, ht, ih]
    exact hgen W.consecutivePairs
  have hnotP_eq : ((W.consecutivePairs.filter fun e ↦ !P e.1 e.2).filterMap vcrFn) =
      (vertCrossRowList W).filter fun t ↦ decide (t ≠ (u, cy.val, y₀)) := by
    have hgen : ∀ L : List (AtomicStep D × AtomicStep D),
        ((L.filter fun e ↦ !P e.1 e.2).filterMap vcrFn) =
        (L.filterMap vcrFn).filter fun t ↦ decide (t ≠ (u, cy.val, y₀)) := by
      intro L; induction L with
      | nil => simp
      | cons e tl ih =>
        rw [List.filter_cons, List.filterMap_cons]
        cases hopt : vcrFn e with
        | none =>
          by_cases hP : P e.1 e.2 = true <;> simp [hP, hopt, ih]
        | some t =>
          by_cases ht : t = (u, cy.val, y₀)
          · subst ht
            have hP : P e.1 e.2 = true := (hvcr_iff e).mp hopt
            simp [hP, ih]
          · have hP : P e.1 e.2 = false := by
              cases hp : P e.1 e.2
              · rfl
              · have := (hvcr_iff e).mpr hp; rw [hopt] at this
                exact absurd (Option.some.inj this) ht
            simp [hP, hopt, ht, ih]
    exact hgen W.consecutivePairs
  by_cases hc0 : (W.consecutivePairs.filter fun e ↦ P e.1 e.2).length = 0
  · exact ⟨W, hW, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ h ↦ h, le_rfl,
      by omega, fun _ _ ↦ rfl, le_rfl, List.Perm.refl _⟩
  · have hc_pos : 0 < (W.consecutivePairs.filter fun e ↦ P e.1 e.2).length := by omega
    have hvcr_p := (hW'_vc_both hc_pos).1
    set sel := W.consecutivePairs.filter fun e ↦ P e.1 e.2
    set c := sel.length
    set y : Fin c → ℝ := fun i ↦ ptY (sel[i.val]'i.isLt).1.q
    set idxStar : Fin c :=
      if c % 2 = 0 then Tuple.sort y ⟨0, hc_pos⟩ else Tuple.sort y ⟨c - 1, by omega⟩
    have hidxP := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem idxStar.isLt)).2
    have hcyStar : (sel[idxStar.val]'idxStar.isLt).1.cy.val = cy.val := congrArg Fin.val hidxP.2.1
    have hyStar : y idxStar = y₀ := hidxP.2.2
    have hms_eq : (vertCrossRowList W' : Multiset (ℕ × ℕ × ℝ)) =
        ((vertCrossRowList W : Multiset (ℕ × ℕ × ℝ)).filter (· ≠ (u, cy.val, y₀))) +
        Multiset.replicate (if c % 2 = 0 then 2 else 1) (u, cy.val, y₀) := by
      rw [Multiset.coe_eq_coe.mpr hvcr_p, ← Multiset.coe_add, Multiset.coe_replicate]
      rw [hcyStar, hyStar]
      congr 1
      change (((W.consecutivePairs.filter fun e ↦ !P e.1 e.2).filterMap vcrFn : List _) :
          Multiset (ℕ × ℕ × ℝ)) = _
      rw [hnotP_eq]
      exact (Multiset.filter_coe (p := fun x ↦ x ≠ (u, cy.val, y₀)) (vertCrossRowList W)).symm
    have hrep_le2 : (if c % 2 = 0 then 2 else 1) ≤ 2 := by split_ifs <;> omega
    have hrep_lec : (if c % 2 = 0 then 2 else 1) ≤ c := by split_ifs <;> omega
    refine ⟨W', hW'_val, hW'_hd, hW'_gl, hW'_vis, hlen0, ?_, ?_, ?_, hhcc⟩
    · rw [hms_eq, Multiset.count_add, Multiset.count_filter_of_neg (by simp), zero_add,
        Multiset.count_replicate_self]
      exact hrep_le2
    · intro t ht
      rw [hms_eq, Multiset.count_add,
        Multiset.count_filter_of_pos (p := fun x ↦ x ≠ (u, cy.val, y₀)) ht,
        Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm ht), add_zero]
    · rw [Multiset.le_iff_count]
      intro t
      by_cases ht : t = (u, cy.val, y₀)
      · subst ht
        rw [hms_eq, Multiset.count_add, Multiset.count_filter_of_neg (by simp), zero_add,
          Multiset.count_replicate_self, ← hcnt_eq]
        exact hrep_lec
      · rw [hms_eq, Multiset.count_add,
          Multiset.count_filter_of_pos (p := fun x ↦ x ≠ (u, cy.val, y₀)) ht,
          Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm ht), add_zero]

end Phase1Vert

end Papers.arxiv_2107_10454

end
