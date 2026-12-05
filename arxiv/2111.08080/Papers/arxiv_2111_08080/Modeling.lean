module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Behdad Chalaki,
   Andreas A. Malikopoulos, "A Constrained Optimal Control Framework for Vehicle Platoons with
   Delayed Communication", arXiv:2111.08080 (v1), https://arxiv.org/abs/2111.08080. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modeling Framework for Optimal Platoon Coordination

Formalization of Section 2 (``) of A M Ishtiaque Mahbub, Behdad
Chalaki, and Andreas A. Malikopoulos, *A Constrained Optimal Control Framework for Vehicle Platoons
with Delayed Communication* (`arXiv:2111.08080v1`), under standard Lean axioms.

## Main declarations

- **Queues and platoon indexing**: `platoonQueue`, `activePlatoonQueue`, `platoonMembers`,
  `platoonFollowers`, `platoonSize`, along with membership and cardinality characterizations.
- **Double-integrator dynamics and entry/exit kinematics**: `IsDoubleIntegratorOn`,
  `IsDoubleIntegrator`, `IsFormedPlatoonAtEntry`, `lastMemberExitTime`, difference and cruising
  calculus lemmas, and the kinematic derivation `lastMember_pos_eq_exit_iff_from_entry`.
- **State, control, and safety constraints**: `SatisfiesControlBounds`, `SatisfiesSpeedBounds`,
  `safeInterPlatoonDist`, `IsInterPlatoonRearEndSafe`, `IsIntraPlatoonRearEndSafe`,
  `IsLateralSafeAfter`, `IsLateralSafeBefore`, `lateralSafetyResidual`, `IsLateralSafeMin`,
  the equivalence `isLateralSafeMin_iff`, and mutual exclusivity under positive headway.
- **Assumptions and information structures**: `IsBoundedDelay`,
  `IsInitialPlatoonStateFeasible`, `PlatoonInfoSet`, `LeaderBroadcast`, `memberInfoSet`, and
  the joint non-vacuity witness `modeling_framework_inhabited_witness`.

## Source correspondence

* `main_v1.tex`, Section 2 (``):
  - Assumption 1 (``): `IsBoundedDelay`.
  - Definition 2.1: `platoonQueue`, `activePlatoonQueue`, `mem_platoonQueue`, `card_platoonQueue`.
  - Definition 2.2: `platoonMembers`, `platoonFollowers`, `platoonSize`, `card_platoonMembers`,
    `card_platoonFollowers`.
  - Eq. (1) (``) & Remark 1 (``): `IsDoubleIntegratorOn`,
    `IsDoubleIntegrator`, `IsFormedPlatoonAtEntry`, and difference/cruising lemmas.
  - Eqs. (2)–(5) (``, ``,
    ``, ``):
    `SatisfiesControlBounds`, `SatisfiesSpeedBounds`, `safeInterPlatoonDist`,
    `IsInterPlatoonRearEndSafe`, `IsIntraPlatoonRearEndSafe`.
  - Eqs. (6)–(7), Remark 2 (``, ``), and Eq. (9)
    (``, ``, ``):
    `IsLateralSafeAfter`, `IsLateralSafeBefore`, `lastMemberExitTime`, `lateralSafetyResidual`,
    `IsLateralSafeMin`, `isLateralSafeMin_iff`, and `lastMember_pos_eq_exit_iff_of_cruise`.
  - Assumption 2 (``): `IsInitialPlatoonStateFeasible`,
    `isInitialPlatoonStateFeasible_of_isFormedPlatoonAtEntry`.
  - Definition 2.3 (``) & Remark 3 (``):
    `PlatoonInfoSet` (correcting the minor source notation slip writing `t^f` for `t^0` in the
    defining display for Eq. (10)).
  - Definition 2.4 & Remark 4 (``): `LeaderBroadcast`,
    `memberInfoSet`.

## Formalization Notes

None for Section 2 (`arXiv:2111.08080v1`).
-/

@[expose] public section

namespace Papers.arxiv_2111_08080

/-! ### Queues, Platoon Member Indexing, and Sizes -/

/-- Queue `{1, ..., L}` of platoons ordered by entry into the control zone. -/
def platoonQueue (L : ℕ) : Finset ℕ :=
  Finset.Icc 1 L

theorem platoonQueue_def : platoonQueue = Finset.Icc 1 :=
  rfl

@[simp, grind =]
theorem mem_platoonQueue {L i : ℕ} : i ∈ platoonQueue L ↔ 1 ≤ i ∧ i ≤ L :=
  Finset.mem_Icc

@[simp]
theorem card_platoonQueue (L : ℕ) : (platoonQueue L).card = L := by
  simp [platoonQueue]

@[simp]
theorem platoonQueue_zero : platoonQueue 0 = ∅ := by
  ext i
  simp only [mem_platoonQueue, Finset.notMem_empty, iff_false]
  omega

theorem platoonQueue_succ (L : ℕ) :
    platoonQueue (L + 1) = insert (L + 1) (platoonQueue L) := by
  ext i
  simp only [mem_platoonQueue, Finset.mem_insert]
  omega

theorem notMem_platoonQueue_erase (L i : ℕ) : i ∉ (platoonQueue L).erase i :=
  Finset.notMem_erase i (platoonQueue L)

theorem platoonQueue_erase_card {L i : ℕ} (hi : i ∈ platoonQueue L) :
    ((platoonQueue L).erase i).card = L - 1 := by
  rw [Finset.card_erase_of_mem hi, card_platoonQueue]

/-- Active platoon queue at time `t` obtained by removing platoons with exit time `tExit i ≤ t`. -/
noncomputable def activePlatoonQueue (L : ℕ) (tExit : ℕ → ℝ) (t : ℝ) : Finset ℕ :=
  @Finset.filter ℕ (fun i => t < tExit i) (Classical.decPred _) (platoonQueue L)

theorem activePlatoonQueue_def (L : ℕ) (tExit : ℕ → ℝ) (t : ℝ) :
    activePlatoonQueue L tExit t =
      @Finset.filter ℕ (fun i => t < tExit i) (Classical.decPred _) (platoonQueue L) :=
  rfl

@[simp, grind =]
theorem mem_activePlatoonQueue {L : ℕ} {tExit : ℕ → ℝ} {t : ℝ} {i : ℕ} :
    i ∈ activePlatoonQueue L tExit t ↔ (1 ≤ i ∧ i ≤ L) ∧ t < tExit i := by
  rw [activePlatoonQueue_def, @Finset.mem_filter ℕ (fun j => t < tExit j) (Classical.decPred _),
    mem_platoonQueue]

theorem activePlatoonQueue_subset (L : ℕ) (tExit : ℕ → ℝ) (t : ℝ) :
    activePlatoonQueue L tExit t ⊆ platoonQueue L := by
  intro i hi
  rw [mem_activePlatoonQueue] at hi
  exact mem_platoonQueue.mpr hi.1

theorem notMem_activePlatoonQueue_of_exit {L : ℕ} {tExit : ℕ → ℝ} {t : ℝ} {i : ℕ}
    (hi : tExit i ≤ t) : i ∉ activePlatoonQueue L tExit t := by
  rw [mem_activePlatoonQueue]
  intro h
  exact (not_lt_of_ge hi) h.2

theorem activePlatoonQueue_antitone {L : ℕ} {tExit : ℕ → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    activePlatoonQueue L tExit t₂ ⊆ activePlatoonQueue L tExit t₁ := by
  intro i hi
  rw [mem_activePlatoonQueue] at hi ⊢
  exact ⟨hi.1, lt_of_le_of_lt ht hi.2⟩

theorem activePlatoonQueue_eq_erase_of_single_exit {L : ℕ} {tExit : ℕ → ℝ} {t : ℝ} {k : ℕ}
    (hk : tExit k ≤ t) (hother : ∀ i ∈ platoonQueue L, i ≠ k → t < tExit i) :
    activePlatoonQueue L tExit t = (platoonQueue L).erase k := by
  ext i
  rw [mem_activePlatoonQueue, Finset.mem_erase, mem_platoonQueue]
  constructor
  · rintro ⟨hi, hlt⟩
    refine ⟨?_, hi⟩
    rintro rfl
    exact (not_lt_of_ge hk) hlt
  · rintro ⟨hne, hi⟩
    exact ⟨hi, hother i (mem_platoonQueue.mpr hi) hne⟩

theorem activePlatoonQueue_eq_empty_of_all_exited {L : ℕ} {tExit : ℕ → ℝ} {t : ℝ}
    (hall : ∀ i ∈ platoonQueue L, tExit i ≤ t) : activePlatoonQueue L tExit t = ∅ := by
  ext i
  simp only [mem_activePlatoonQueue, Finset.notMem_empty, iff_false]
  rintro ⟨hi, hlt⟩
  exact (not_lt_of_ge (hall i (mem_platoonQueue.mpr hi))) hlt

/-- Index set `{0, 1, ..., m}` of all vehicles in a platoon with last follower index `m`. -/
def platoonMembers (m : ℕ) : Finset ℕ :=
  Finset.Iic m

theorem platoonMembers_def : platoonMembers = Finset.Iic :=
  rfl

@[simp, grind =]
theorem mem_platoonMembers {m j : ℕ} : j ∈ platoonMembers m ↔ j ≤ m :=
  Finset.mem_Iic

theorem zero_mem_platoonMembers (m : ℕ) : 0 ∈ platoonMembers m :=
  mem_platoonMembers.mpr (Nat.zero_le m)

theorem last_mem_platoonMembers (m : ℕ) : m ∈ platoonMembers m :=
  mem_platoonMembers.mpr le_rfl

/-- Index set `{1, ..., m}` of follower vehicles in a platoon with last follower index `m`. -/
def platoonFollowers (m : ℕ) : Finset ℕ :=
  Finset.Icc 1 m

theorem platoonFollowers_def : platoonFollowers = Finset.Icc 1 :=
  rfl

@[simp, grind =]
theorem mem_platoonFollowers {m j : ℕ} : j ∈ platoonFollowers m ↔ 1 ≤ j ∧ j ≤ m :=
  Finset.mem_Icc

theorem zero_notMem_platoonFollowers (m : ℕ) : 0 ∉ platoonFollowers m := by
  simp

theorem platoonFollowers_zero : platoonFollowers 0 = ∅ := by
  ext j
  simp only [mem_platoonFollowers, Finset.notMem_empty, iff_false]
  omega

theorem platoonFollowers_eq_erase (m : ℕ) :
    platoonFollowers m = (platoonMembers m).erase 0 := by
  ext j
  rw [mem_platoonFollowers, Finset.mem_erase, mem_platoonMembers]
  omega

theorem platoonFollowers_subset_platoonMembers (m : ℕ) :
    platoonFollowers m ⊆ platoonMembers m := by
  intro j hj
  rw [mem_platoonFollowers] at hj
  exact mem_platoonMembers.mpr hj.2

theorem pred_mem_platoonMembers_of_mem_platoonFollowers {m j : ℕ}
    (hj : j ∈ platoonFollowers m) : j - 1 ∈ platoonMembers m := by
  rw [mem_platoonFollowers] at hj
  rw [mem_platoonMembers]
  omega

theorem platoonFollowers_eq_platoonQueue (m : ℕ) : platoonFollowers m = platoonQueue m :=
  rfl

/-- Total number of vehicles `m + 1` in a platoon indexed by `{0, ..., m}`. -/
def platoonSize (m : ℕ) : ℕ :=
  m + 1

theorem platoonSize_def : platoonSize = fun m => m + 1 :=
  rfl

@[simp, grind =]
theorem platoonSize_apply (m : ℕ) : platoonSize m = m + 1 :=
  rfl

theorem platoonSize_pos (m : ℕ) : 0 < platoonSize m :=
  Nat.succ_pos m

theorem card_platoonMembers (m : ℕ) : (platoonMembers m).card = platoonSize m := by
  simp [platoonMembers, platoonSize]

@[simp]
theorem card_platoonMembers_eq (m : ℕ) : (platoonMembers m).card = m + 1 :=
  card_platoonMembers m

@[simp]
theorem card_platoonFollowers (m : ℕ) : (platoonFollowers m).card = m := by
  simp [platoonFollowers]

/-! ### Double-Integrator Dynamics and Platoon Kinematics -/

/-- Double-integrator longitudinal dynamics `p' = v` and `v' = u` on a time set `s`. -/
def IsDoubleIntegratorOn (p v u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t

theorem isDoubleIntegratorOn_def (p v u : ℝ → ℝ) (s : Set ℝ) :
    IsDoubleIntegratorOn p v u s = ∀ t ∈ s, HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t :=
  rfl

@[simp, grind =]
theorem isDoubleIntegratorOn_iff (p v u : ℝ → ℝ) (s : Set ℝ) :
    IsDoubleIntegratorOn p v u s ↔ ∀ t ∈ s, HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t :=
  Iff.rfl

theorem IsDoubleIntegratorOn.mono {p v u : ℝ → ℝ} {s s' : Set ℝ} (hs : s ⊆ s')
    (h : IsDoubleIntegratorOn p v u s') : IsDoubleIntegratorOn p v u s :=
  fun t ht => h t (hs ht)

theorem IsDoubleIntegratorOn.hasDerivAt_pos {p v u : ℝ → ℝ} {s : Set ℝ}
    (h : IsDoubleIntegratorOn p v u s) {t : ℝ} (ht : t ∈ s) : HasDerivAt p (v t) t :=
  (h t ht).1

theorem IsDoubleIntegratorOn.hasDerivAt_vel {p v u : ℝ → ℝ} {s : Set ℝ}
    (h : IsDoubleIntegratorOn p v u s) {t : ℝ} (ht : t ∈ s) : HasDerivAt v (u t) t :=
  (h t ht).2

theorem IsDoubleIntegratorOn.continuousOn_pos {p v u : ℝ → ℝ} {s : Set ℝ}
    (h : IsDoubleIntegratorOn p v u s) : ContinuousOn p s :=
  fun _t ht => (h.hasDerivAt_pos ht).continuousAt.continuousWithinAt

theorem IsDoubleIntegratorOn.continuousOn_vel {p v u : ℝ → ℝ} {s : Set ℝ}
    (h : IsDoubleIntegratorOn p v u s) : ContinuousOn v s :=
  fun _t ht => (h.hasDerivAt_vel ht).continuousAt.continuousWithinAt

theorem IsDoubleIntegratorOn.comp_const_add {p v u : ℝ → ℝ} {s : Set ℝ} (a : ℝ)
    (h : IsDoubleIntegratorOn p v u s) :
    IsDoubleIntegratorOn (fun t => p (a + t)) (fun t => v (a + t)) (fun t => u (a + t))
      {t | a + t ∈ s} :=
  fun t ht => ⟨(h (a + t) ht).1.comp_const_add a t, (h (a + t) ht).2.comp_const_add a t⟩

theorem IsDoubleIntegratorOn.comp_add_const {p v u : ℝ → ℝ} {s : Set ℝ} (a : ℝ)
    (h : IsDoubleIntegratorOn p v u s) :
    IsDoubleIntegratorOn (fun t => p (t + a)) (fun t => v (t + a)) (fun t => u (t + a))
      {t | t + a ∈ s} :=
  fun t ht => ⟨(h (t + a) ht).1.comp_add_const t a, (h (t + a) ht).2.comp_add_const t a⟩

theorem IsDoubleIntegratorOn.comp_sub_const {p v u : ℝ → ℝ} {s : Set ℝ} (a : ℝ)
    (h : IsDoubleIntegratorOn p v u s) :
    IsDoubleIntegratorOn (fun t => p (t - a)) (fun t => v (t - a)) (fun t => u (t - a))
      {t | t - a ∈ s} :=
  fun t ht => ⟨(h (t - a) ht).1.comp_sub_const t a, (h (t - a) ht).2.comp_sub_const t a⟩

theorem IsDoubleIntegratorOn.shift_Icc {p v u : ℝ → ℝ} {t₀ t₁ a : ℝ}
    (h : IsDoubleIntegratorOn p v u (Set.Icc t₀ t₁)) :
    IsDoubleIntegratorOn (fun t => p (t + a)) (fun t => v (t + a)) (fun t => u (t + a))
      (Set.Icc (t₀ - a) (t₁ - a)) := by
  refine (h.comp_add_const a).mono ?_
  intro t ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Global double-integrator longitudinal dynamics `p' = v` and `v' = u` on `ℝ`. -/
def IsDoubleIntegrator (p v u : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t

theorem isDoubleIntegrator_def (p v u : ℝ → ℝ) :
    IsDoubleIntegrator p v u = ∀ t, HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t :=
  rfl

@[simp, grind =]
theorem isDoubleIntegrator_iff (p v u : ℝ → ℝ) :
    IsDoubleIntegrator p v u ↔ ∀ t, HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t :=
  Iff.rfl

theorem IsDoubleIntegrator.isDoubleIntegratorOn {p v u : ℝ → ℝ} (s : Set ℝ)
    (h : IsDoubleIntegrator p v u) : IsDoubleIntegratorOn p v u s :=
  fun t _ => h t

theorem isDoubleIntegratorOn_univ_iff (p v u : ℝ → ℝ) :
    IsDoubleIntegratorOn p v u Set.univ ↔ IsDoubleIntegrator p v u := by
  simp

theorem IsDoubleIntegrator.comp_const_add {p v u : ℝ → ℝ} (a : ℝ)
    (h : IsDoubleIntegrator p v u) :
    IsDoubleIntegrator (fun t => p (a + t)) (fun t => v (a + t)) (fun t => u (a + t)) :=
  fun t => ⟨(h (a + t)).1.comp_const_add a t, (h (a + t)).2.comp_const_add a t⟩

theorem IsDoubleIntegrator.comp_add_const {p v u : ℝ → ℝ} (a : ℝ)
    (h : IsDoubleIntegrator p v u) :
    IsDoubleIntegrator (fun t => p (t + a)) (fun t => v (t + a)) (fun t => u (t + a)) :=
  fun t => ⟨(h (t + a)).1.comp_add_const t a, (h (t + a)).2.comp_add_const t a⟩

theorem IsDoubleIntegrator.comp_sub_const {p v u : ℝ → ℝ} (a : ℝ)
    (h : IsDoubleIntegrator p v u) :
    IsDoubleIntegrator (fun t => p (t - a)) (fun t => v (t - a)) (fun t => u (t - a)) :=
  fun t => ⟨(h (t - a)).1.comp_sub_const t a, (h (t - a)).2.comp_sub_const t a⟩

/-- If `f` has zero derivative at every point of a convex set `s ⊆ ℝ`, then `f` is constant on
`s`. -/
theorem eq_const_of_hasDerivAt_eq_zero_on_convex {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivAt f 0 t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    f t = f t₀ := by
  have hbound :
      ‖f t - f t₀‖ ≤ 0 * ‖t - t₀‖ :=
    hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hf x hx).hasDerivWithinAt) (fun _ _ => by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  exact hbound

theorem IsDoubleIntegratorOn.vel_sub_eq_const_of_eq_ctrl {p₁ v₁ u₁ p₂ v₂ u₂ : ℝ → ℝ}
    {s : Set ℝ} (hs : Convex ℝ s) (h₁ : IsDoubleIntegratorOn p₁ v₁ u₁ s)
    (h₂ : IsDoubleIntegratorOn p₂ v₂ u₂ s) (hu : ∀ t ∈ s, u₁ t = u₂ t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : v₁ t - v₂ t = v₁ t₀ - v₂ t₀ := by
  have hconst := eq_const_of_hasDerivAt_eq_zero_on_convex (f := fun x => v₁ x - v₂ x) hs
    (fun x hx => by
      have hsub := (h₁.hasDerivAt_vel hx).sub (h₂.hasDerivAt_vel hx)
      rw [hu x hx, sub_self] at hsub
      exact hsub)
    ht₀ ht
  exact hconst

theorem IsDoubleIntegratorOn.vel_eq_of_eq_ctrl {p₁ v₁ u₁ p₂ v₂ u₂ : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (h₁ : IsDoubleIntegratorOn p₁ v₁ u₁ s)
    (h₂ : IsDoubleIntegratorOn p₂ v₂ u₂ s) (hu : ∀ t ∈ s, u₁ t = u₂ t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) (hv₀ : v₁ t₀ = v₂ t₀) : v₁ t = v₂ t := by
  have hconst := h₁.vel_sub_eq_const_of_eq_ctrl hs h₂ hu ht₀ ht
  linarith

theorem IsDoubleIntegratorOn.pos_sub_eq_affine_of_eq_ctrl {p₁ v₁ u₁ p₂ v₂ u₂ : ℝ → ℝ}
    {s : Set ℝ} (hs : Convex ℝ s) (h₁ : IsDoubleIntegratorOn p₁ v₁ u₁ s)
    (h₂ : IsDoubleIntegratorOn p₂ v₂ u₂ s) (hu : ∀ t ∈ s, u₁ t = u₂ t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : p₁ t - p₂ t = (p₁ t₀ - p₂ t₀) + (v₁ t₀ - v₂ t₀) * (t - t₀) := by
  let c := v₁ t₀ - v₂ t₀
  let g : ℝ → ℝ := fun x => (p₁ x - p₂ x) - c * (x - t₀)
  have hg : ∀ x ∈ s, HasDerivAt g 0 x := by
    intro x hx
    have hvel := h₁.vel_sub_eq_const_of_eq_ctrl hs h₂ hu ht₀ hx
    have hlin : HasDerivAt (fun y : ℝ => c * (y - t₀)) c x := by
      simpa using ((hasDerivAt_id x).sub_const t₀).const_mul c
    have hdiff := ((h₁.hasDerivAt_pos hx).sub (h₂.hasDerivAt_pos hx)).sub hlin
    have hzero : v₁ x - v₂ x - c = 0 := by
      dsimp [c]
      linarith
    rw [hzero] at hdiff
    convert hdiff using 1
  have hg_const := eq_const_of_hasDerivAt_eq_zero_on_convex hs hg ht₀ ht
  dsimp [g, c] at hg_const
  linarith

theorem IsDoubleIntegratorOn.pos_sub_eq_of_eq_ctrl {p₁ v₁ u₁ p₂ v₂ u₂ : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (h₁ : IsDoubleIntegratorOn p₁ v₁ u₁ s)
    (h₂ : IsDoubleIntegratorOn p₂ v₂ u₂ s) (hu : ∀ t ∈ s, u₁ t = u₂ t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) (hv₀ : v₁ t₀ = v₂ t₀) : p₁ t - p₂ t = p₁ t₀ - p₂ t₀ := by
  have haff := h₁.pos_sub_eq_affine_of_eq_ctrl hs h₂ hu ht₀ ht
  rw [hv₀, sub_self, zero_mul, add_zero] at haff
  exact haff

theorem IsDoubleIntegratorOn.vel_eq_of_eq_ctrl_on_Icc {p₁ v₁ u₁ p₂ v₂ u₂ : ℝ → ℝ}
    {t₀ t₁ : ℝ} (h₁ : IsDoubleIntegratorOn p₁ v₁ u₁ (Set.Icc t₀ t₁))
    (h₂ : IsDoubleIntegratorOn p₂ v₂ u₂ (Set.Icc t₀ t₁))
    (hu : ∀ t ∈ Set.Icc t₀ t₁, u₁ t = u₂ t) (hv₀ : v₁ t₀ = v₂ t₀) {t : ℝ}
    (ht : t ∈ Set.Icc t₀ t₁) : v₁ t = v₂ t :=
  h₁.vel_eq_of_eq_ctrl (convex_Icc t₀ t₁) h₂ hu ⟨le_rfl, ht.1.trans ht.2⟩ ht hv₀

theorem IsDoubleIntegratorOn.pos_sub_eq_of_eq_ctrl_on_Icc {p₁ v₁ u₁ p₂ v₂ u₂ : ℝ → ℝ}
    {t₀ t₁ : ℝ} (h₁ : IsDoubleIntegratorOn p₁ v₁ u₁ (Set.Icc t₀ t₁))
    (h₂ : IsDoubleIntegratorOn p₂ v₂ u₂ (Set.Icc t₀ t₁))
    (hu : ∀ t ∈ Set.Icc t₀ t₁, u₁ t = u₂ t) (hv₀ : v₁ t₀ = v₂ t₀) {t : ℝ}
    (ht : t ∈ Set.Icc t₀ t₁) : p₁ t - p₂ t = p₁ t₀ - p₂ t₀ :=
  h₁.pos_sub_eq_of_eq_ctrl (convex_Icc t₀ t₁) h₂ hu ⟨le_rfl, ht.1.trans ht.2⟩ ht hv₀

theorem IsDoubleIntegratorOn.vel_eq_const_of_ctrl_eq_zero {p v u : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (h : IsDoubleIntegratorOn p v u s) (hu : ∀ t ∈ s, u t = 0) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) : v t = v t₀ := by
  refine eq_const_of_hasDerivAt_eq_zero_on_convex hs (fun x hx => ?_) ht₀ ht
  have hvx := h.hasDerivAt_vel hx
  rwa [hu x hx] at hvx

theorem IsDoubleIntegratorOn.pos_eq_affine_of_ctrl_eq_zero {p v u : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (h : IsDoubleIntegratorOn p v u s) (hu : ∀ t ∈ s, u t = 0) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) : p t = p t₀ + v t₀ * (t - t₀) := by
  let g : ℝ → ℝ := fun x => p x - (p t₀ + v t₀ * (x - t₀))
  have hg : ∀ x ∈ s, HasDerivAt g 0 x := by
    intro x hx
    have hvx := h.vel_eq_const_of_ctrl_eq_zero hs hu ht₀ hx
    have hlin : HasDerivAt (fun y : ℝ => p t₀ + v t₀ * (y - t₀)) (v t₀) x := by
      simpa using (((hasDerivAt_id x).sub_const t₀).const_mul (v t₀)).const_add (p t₀)
    have hdiff := (h.hasDerivAt_pos hx).sub hlin
    rw [hvx, sub_self] at hdiff
    convert hdiff using 1
  have hg_const := eq_const_of_hasDerivAt_eq_zero_on_convex hs hg ht₀ ht
  dsimp [g] at hg_const
  linarith

/-- Formed-platoon entry condition at leader entry time `t₀`: each follower matches its
predecessor's speed and maintains bumper-to-bumper spacing `Δ` with vehicle length `l_c`. -/
def IsFormedPlatoonAtEntry (m : ℕ) (l_c Δ t₀ : ℝ) (p v : ℕ → ℝ → ℝ) : Prop :=
  ∀ j ∈ platoonFollowers m, v (j - 1) t₀ - v j t₀ = 0 ∧ p (j - 1) t₀ - p j t₀ - l_c = Δ

theorem isFormedPlatoonAtEntry_def (m : ℕ) (l_c Δ t₀ : ℝ) (p v : ℕ → ℝ → ℝ) :
    IsFormedPlatoonAtEntry m l_c Δ t₀ p v =
      ∀ j ∈ platoonFollowers m, v (j - 1) t₀ - v j t₀ = 0 ∧ p (j - 1) t₀ - p j t₀ - l_c = Δ :=
  rfl

@[simp, grind =]
theorem isFormedPlatoonAtEntry_iff (m : ℕ) (l_c Δ t₀ : ℝ) (p v : ℕ → ℝ → ℝ) :
    IsFormedPlatoonAtEntry m l_c Δ t₀ p v ↔
      ∀ j ∈ platoonFollowers m, v (j - 1) t₀ - v j t₀ = 0 ∧ p (j - 1) t₀ - p j t₀ - l_c = Δ :=
  Iff.rfl

theorem IsFormedPlatoonAtEntry.vel_eq_leader {m : ℕ} {l_c Δ t₀ : ℝ} {p v : ℕ → ℝ → ℝ}
    (h : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) {j : ℕ} (hj : j ≤ m) :
    v j t₀ = v 0 t₀ := by
  induction j with
  | zero => rfl
  | succ k ih =>
    have hk_mem : k + 1 ∈ platoonFollowers m := mem_platoonFollowers.mpr ⟨Nat.succ_pos k, hj⟩
    have hv := (h (k + 1) hk_mem).1
    have ihk := ih (Nat.le_of_succ_le hj)
    simp only [Nat.add_sub_cancel] at hv
    linarith

theorem IsFormedPlatoonAtEntry.pos_eq_leader_sub {m : ℕ} {l_c Δ t₀ : ℝ} {p v : ℕ → ℝ → ℝ}
    (h : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) {j : ℕ} (hj : j ≤ m) :
    p j t₀ = p 0 t₀ - (j : ℝ) * (Δ + l_c) := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hk_mem : k + 1 ∈ platoonFollowers m := mem_platoonFollowers.mpr ⟨Nat.succ_pos k, hj⟩
    have hp := (h (k + 1) hk_mem).2
    have ihk := ih (Nat.le_of_succ_le hj)
    simp only [Nat.add_sub_cancel] at hp
    push_cast
    linarith

theorem IsFormedPlatoonAtEntry.last_pos_eq {m : ℕ} {l_c Δ t₀ : ℝ} {p v : ℕ → ℝ → ℝ}
    (h : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) :
    p m t₀ = p 0 t₀ - ((platoonSize m - 1 : ℕ) : ℝ) * (Δ + l_c) := by
  simpa [platoonSize] using h.pos_eq_leader_sub (le_refl m)

theorem IsFormedPlatoonAtEntry.gap_eq_of_mem_followers {m : ℕ} {l_c Δ t₀ : ℝ}
    {p v : ℕ → ℝ → ℝ} (h : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) {j : ℕ}
    (hj : j ∈ platoonFollowers m) : p (j - 1) t₀ - p j t₀ = Δ + l_c := by
  have hp := (h j hj).2
  linarith

/-- Time at which the last vehicle of a platoon of size `M` exits the control zone when the leader
exits at `t_f` with speed `v_f` and intra-platoon spacing `Δ + l_c`. -/
noncomputable def lastMemberExitTime (t_f : ℝ) (M : ℕ) (Δ l_c v_f : ℝ) : ℝ :=
  t_f + ((M - 1 : ℕ) : ℝ) * (Δ + l_c) / v_f

theorem lastMemberExitTime_def :
    lastMemberExitTime = fun t_f M Δ l_c v_f => t_f + ((M - 1 : ℕ) : ℝ) * (Δ + l_c) / v_f :=
  rfl

@[simp, grind =]
theorem lastMemberExitTime_apply (t_f : ℝ) (M : ℕ) (Δ l_c v_f : ℝ) :
    lastMemberExitTime t_f M Δ l_c v_f = t_f + ((M - 1 : ℕ) : ℝ) * (Δ + l_c) / v_f :=
  rfl

theorem lastMemberExitTime_one (t_f Δ l_c v_f : ℝ) :
    lastMemberExitTime t_f 1 Δ l_c v_f = t_f := by
  simp

theorem lastMemberExitTime_platoonSize (t_f : ℝ) (m : ℕ) (Δ l_c v_f : ℝ) :
    lastMemberExitTime t_f (platoonSize m) Δ l_c v_f = t_f + (m : ℝ) * (Δ + l_c) / v_f := by
  simp [platoonSize]

theorem lastMemberExitTime_ge {t_f : ℝ} {M : ℕ} {Δ l_c v_f : ℝ} (hgap : 0 ≤ Δ + l_c)
    (hv : 0 < v_f) : t_f ≤ lastMemberExitTime t_f M Δ l_c v_f := by
  rw [lastMemberExitTime_apply]
  have hnonneg : 0 ≤ ((M - 1 : ℕ) : ℝ) * (Δ + l_c) / v_f := by positivity
  linarith

theorem lastMemberExitTime_lt {t_f : ℝ} {M : ℕ} {Δ l_c v_f : ℝ} (hM : 1 < M)
    (hgap : 0 < Δ + l_c) (hv : 0 < v_f) : t_f < lastMemberExitTime t_f M Δ l_c v_f := by
  rw [lastMemberExitTime_apply]
  have hM' : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hM
  have hpos : 0 < ((M - 1 : ℕ) : ℝ) * (Δ + l_c) / v_f := by positivity
  linarith

/-- Kinematic characterization of the last-member exit time on `[t_f, t_{i,m}^f]` when the last
member cruises at constant exit speed `v_f` after the leader reaches `p_exit` at `t_f`. -/
theorem lastMember_pos_eq_exit_iff_of_cruise {m : ℕ} {t_f p_exit Δ l_c v_f : ℝ}
    {p v u : ℕ → ℝ → ℝ} (hgap : 0 ≤ Δ + l_c) (hv : 0 < v_f) (hp₀ : p 0 t_f = p_exit)
    (hpm : p m t_f = p 0 t_f - (m : ℝ) * (Δ + l_c)) (hvm : v m t_f = v_f)
    (hdyn : IsDoubleIntegratorOn (p m) (v m) (u m)
      (Set.Icc t_f (lastMemberExitTime t_f (platoonSize m) Δ l_c v_f)))
    (hcruise : ∀ t ∈ Set.Icc t_f (lastMemberExitTime t_f (platoonSize m) Δ l_c v_f), u m t = 0)
    {t : ℝ} (ht : t ∈ Set.Icc t_f (lastMemberExitTime t_f (platoonSize m) Δ l_c v_f)) :
    p m t = p_exit ↔ t = lastMemberExitTime t_f (platoonSize m) Δ l_c v_f := by
  let t_last := lastMemberExitTime t_f (platoonSize m) Δ l_c v_f
  have ht_ge : t_f ≤ t_last := lastMemberExitTime_ge hgap hv
  have haff := hdyn.pos_eq_affine_of_ctrl_eq_zero (convex_Icc t_f t_last) hcruise
    ⟨le_rfl, ht_ge⟩ ht
  rw [hpm, hp₀, hvm] at haff
  rw [haff]
  have hv_ne : v_f ≠ 0 := ne_of_gt hv
  rw [lastMemberExitTime_platoonSize]
  constructor
  · intro heq
    have hmul : v_f * (t - t_f) = (m : ℝ) * (Δ + l_c) := by linarith
    have hdiv : t - t_f = (m : ℝ) * (Δ + l_c) / v_f := (eq_div_iff_mul_eq hv_ne).mpr (by linarith)
    linarith
  · intro hteq
    rw [hteq]
    have hmul : v_f * (t_f + (m : ℝ) * (Δ + l_c) / v_f - t_f) = (m : ℝ) * (Δ + l_c) := by
      field_simp [hv_ne]
      ring
    linarith

theorem lastMember_pos_eq_exit_of_cruise {m : ℕ} {t_f p_exit Δ l_c v_f : ℝ}
    {p v u : ℕ → ℝ → ℝ} (hgap : 0 ≤ Δ + l_c) (hv : 0 < v_f) (hp₀ : p 0 t_f = p_exit)
    (hpm : p m t_f = p 0 t_f - (m : ℝ) * (Δ + l_c)) (hvm : v m t_f = v_f)
    (hdyn : IsDoubleIntegratorOn (p m) (v m) (u m)
      (Set.Icc t_f (lastMemberExitTime t_f (platoonSize m) Δ l_c v_f)))
    (hcruise : ∀ t ∈ Set.Icc t_f (lastMemberExitTime t_f (platoonSize m) Δ l_c v_f), u m t = 0) :
    p m (lastMemberExitTime t_f (platoonSize m) Δ l_c v_f) = p_exit := by
  have ht_ge : t_f ≤ lastMemberExitTime t_f (platoonSize m) Δ l_c v_f :=
    lastMemberExitTime_ge hgap hv
  exact (lastMember_pos_eq_exit_iff_of_cruise hgap hv hp₀ hpm hvm hdyn hcruise
    ⟨ht_ge, le_rfl⟩).mpr rfl

/-- Variant of the last-member exit time characterization on `[t_f, ∞)`. -/
theorem lastMember_pos_eq_exit_iff_of_cruise_Ici {m : ℕ} {t_f p_exit Δ l_c v_f : ℝ}
    {p v u : ℕ → ℝ → ℝ} (hv : 0 < v_f) (hp₀ : p 0 t_f = p_exit)
    (hpm : p m t_f = p 0 t_f - (m : ℝ) * (Δ + l_c)) (hvm : v m t_f = v_f)
    (hdyn : IsDoubleIntegratorOn (p m) (v m) (u m) (Set.Ici t_f))
    (hcruise : ∀ t ∈ Set.Ici t_f, u m t = 0) {t : ℝ} (ht : t_f ≤ t) :
    p m t = p_exit ↔ t = lastMemberExitTime t_f (platoonSize m) Δ l_c v_f := by
  have haff := hdyn.pos_eq_affine_of_ctrl_eq_zero (convex_Ici t_f) hcruise le_rfl ht
  rw [hpm, hp₀, hvm] at haff
  rw [haff, lastMemberExitTime_platoonSize]
  have hv_ne : v_f ≠ 0 := ne_of_gt hv
  constructor
  · intro heq
    have hdiv : t - t_f = (m : ℝ) * (Δ + l_c) / v_f := (eq_div_iff_mul_eq hv_ne).mpr (by linarith)
    linarith
  · intro hteq
    rw [hteq]
    have hmul : v_f * (t_f + (m : ℝ) * (Δ + l_c) / v_f - t_f) = (m : ℝ) * (Δ + l_c) := by
      field_simp [hv_ne]
      ring
    linarith

/-- End-to-end derivation of the last-member exit time from entry formation at `t₀`, identical
leader-follower control on `[t₀, t_f]`, and constant-speed cruising on `[t_f, t_{i,m}^f]`. -/
theorem lastMember_pos_eq_exit_iff_from_entry {m : ℕ} {t₀ t_f p_exit Δ l_c v_f : ℝ}
    {p v u : ℕ → ℝ → ℝ} (ht₀ : t₀ ≤ t_f) (hgap : 0 ≤ Δ + l_c) (hv : 0 < v_f)
    (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v)
    (hdyn₀ : IsDoubleIntegratorOn (p 0) (v 0) (u 0) (Set.Icc t₀ t_f))
    (hdynm : IsDoubleIntegratorOn (p m) (v m) (u m) (Set.Icc t₀ t_f))
    (hctrl : ∀ t ∈ Set.Icc t₀ t_f, u m t = u 0 t)
    (hp₀ : p 0 t_f = p_exit) (hv₀ : v 0 t_f = v_f)
    (hdyn_post : IsDoubleIntegratorOn (p m) (v m) (u m)
      (Set.Icc t_f (lastMemberExitTime t_f (platoonSize m) Δ l_c v_f)))
    (hcruise : ∀ t ∈ Set.Icc t_f (lastMemberExitTime t_f (platoonSize m) Δ l_c v_f), u m t = 0)
    {t : ℝ} (ht : t ∈ Set.Icc t_f (lastMemberExitTime t_f (platoonSize m) Δ l_c v_f)) :
    p m t = p_exit ↔ t = lastMemberExitTime t_f (platoonSize m) Δ l_c v_f := by
  have hvm₀ : v m t₀ = v 0 t₀ := hform.vel_eq_leader (le_refl m)
  have hvmf : v m t_f = v_f := by
    rw [← hv₀]
    exact hdynm.vel_eq_of_eq_ctrl_on_Icc hdyn₀ hctrl hvm₀ ⟨ht₀, le_rfl⟩
  have hpm₀ : p m t₀ - p 0 t₀ = -((m : ℝ) * (Δ + l_c)) := by
    have := hform.pos_eq_leader_sub (le_refl m)
    linarith
  have hpmf_sub : p m t_f - p 0 t_f = p m t₀ - p 0 t₀ :=
    hdynm.pos_sub_eq_of_eq_ctrl_on_Icc hdyn₀ hctrl hvm₀ ⟨ht₀, le_rfl⟩
  have hpmf : p m t_f = p 0 t_f - (m : ℝ) * (Δ + l_c) := by linarith
  exact lastMember_pos_eq_exit_iff_of_cruise hgap hv hp₀ hpmf hvmf hdyn_post hcruise ht

/-! ### State, Control, Rear-End, and Lateral Safety Constraints -/

/-- Control-input box bounds `u_min ≤ u t ≤ u_max` on `s`. -/
def SatisfiesControlBounds (u_min u_max : ℝ) (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, u_min ≤ u t ∧ u t ≤ u_max

theorem satisfiesControlBounds_def (u_min u_max : ℝ) (u : ℝ → ℝ) (s : Set ℝ) :
    SatisfiesControlBounds u_min u_max u s = ∀ t ∈ s, u_min ≤ u t ∧ u t ≤ u_max :=
  rfl

@[simp, grind =]
theorem satisfiesControlBounds_iff (u_min u_max : ℝ) (u : ℝ → ℝ) (s : Set ℝ) :
    SatisfiesControlBounds u_min u_max u s ↔ ∀ t ∈ s, u_min ≤ u t ∧ u t ≤ u_max :=
  Iff.rfl

theorem SatisfiesControlBounds.mono {u_min u_max : ℝ} {u : ℝ → ℝ} {s s' : Set ℝ}
    (hs : s ⊆ s') (h : SatisfiesControlBounds u_min u_max u s') :
    SatisfiesControlBounds u_min u_max u s :=
  fun t ht => h t (hs ht)

theorem satisfiesControlBounds_iff_mem_Icc (u_min u_max : ℝ) (u : ℝ → ℝ) (s : Set ℝ) :
    SatisfiesControlBounds u_min u_max u s ↔ ∀ t ∈ s, u t ∈ Set.Icc u_min u_max :=
  Iff.rfl

/-- Speed bounds `0 < v_min ≤ v t ≤ v_max` on `s`. -/
def SatisfiesSpeedBounds (v_min v_max : ℝ) (v : ℝ → ℝ) (s : Set ℝ) : Prop :=
  0 < v_min ∧ ∀ t ∈ s, v_min ≤ v t ∧ v t ≤ v_max

theorem satisfiesSpeedBounds_def (v_min v_max : ℝ) (v : ℝ → ℝ) (s : Set ℝ) :
    SatisfiesSpeedBounds v_min v_max v s = (0 < v_min ∧ ∀ t ∈ s, v_min ≤ v t ∧ v t ≤ v_max) :=
  rfl

@[simp, grind =]
theorem satisfiesSpeedBounds_iff (v_min v_max : ℝ) (v : ℝ → ℝ) (s : Set ℝ) :
    SatisfiesSpeedBounds v_min v_max v s ↔ 0 < v_min ∧ ∀ t ∈ s, v_min ≤ v t ∧ v t ≤ v_max :=
  Iff.rfl

theorem SatisfiesSpeedBounds.mono {v_min v_max : ℝ} {v : ℝ → ℝ} {s s' : Set ℝ}
    (hs : s ⊆ s') (h : SatisfiesSpeedBounds v_min v_max v s') :
    SatisfiesSpeedBounds v_min v_max v s :=
  ⟨h.1, fun t ht => h.2 t (hs ht)⟩

theorem SatisfiesSpeedBounds.pos_of_mem {v_min v_max : ℝ} {v : ℝ → ℝ} {s : Set ℝ}
    (h : SatisfiesSpeedBounds v_min v_max v s) {t : ℝ} (ht : t ∈ s) : 0 < v t :=
  lt_of_lt_of_le h.1 (h.2 t ht).1

theorem SatisfiesSpeedBounds.ne_zero_of_mem {v_min v_max : ℝ} {v : ℝ → ℝ} {s : Set ℝ}
    (h : SatisfiesSpeedBounds v_min v_max v s) {t : ℝ} (ht : t ∈ s) : v t ≠ 0 :=
  ne_of_gt (h.pos_of_mem ht)

theorem satisfiesSpeedBounds_iff_mem_Icc (v_min v_max : ℝ) (v : ℝ → ℝ) (s : Set ℝ) :
    SatisfiesSpeedBounds v_min v_max v s ↔ 0 < v_min ∧ ∀ t ∈ s, v t ∈ Set.Icc v_min v_max :=
  Iff.rfl

/-- Safe speed-dependent inter-platoon spacing `γ + φ * v`. -/
def safeInterPlatoonDist (γ φ v : ℝ) : ℝ :=
  γ + φ * v

theorem safeInterPlatoonDist_def :
    safeInterPlatoonDist = fun γ φ v => γ + φ * v :=
  rfl

@[simp, grind =]
theorem safeInterPlatoonDist_apply (γ φ v : ℝ) :
    safeInterPlatoonDist γ φ v = γ + φ * v :=
  rfl

theorem safeInterPlatoonDist_pos {γ φ v : ℝ} (hγ : 0 ≤ γ) (hφ : 0 < φ) (hv : 0 < v) :
    0 < safeInterPlatoonDist γ φ v := by
  rw [safeInterPlatoonDist_apply]
  have hmul : 0 < φ * v := mul_pos hφ hv
  linarith

theorem safeInterPlatoonDist_mono {γ φ v₁ v₂ : ℝ} (hφ : 0 ≤ φ) (hv : v₁ ≤ v₂) :
    safeInterPlatoonDist γ φ v₁ ≤ safeInterPlatoonDist γ φ v₂ := by
  rw [safeInterPlatoonDist_apply, safeInterPlatoonDist_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hv hφ) γ

/-- Inter-platoon rear-end safety constraint between the last vehicle of preceding platoon `k`
and the leader of platoon `i` on time set `s`. -/
def IsInterPlatoonRearEndSafe (γ φ : ℝ) (p_last_k p_i v_i : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, safeInterPlatoonDist γ φ (v_i t) ≤ p_last_k t - p_i t

theorem isInterPlatoonRearEndSafe_def (γ φ : ℝ) (p_last_k p_i v_i : ℝ → ℝ) (s : Set ℝ) :
    IsInterPlatoonRearEndSafe γ φ p_last_k p_i v_i s =
      ∀ t ∈ s, safeInterPlatoonDist γ φ (v_i t) ≤ p_last_k t - p_i t :=
  rfl

@[simp, grind =]
theorem isInterPlatoonRearEndSafe_iff (γ φ : ℝ) (p_last_k p_i v_i : ℝ → ℝ) (s : Set ℝ) :
    IsInterPlatoonRearEndSafe γ φ p_last_k p_i v_i s ↔
      ∀ t ∈ s, safeInterPlatoonDist γ φ (v_i t) ≤ p_last_k t - p_i t :=
  Iff.rfl

theorem IsInterPlatoonRearEndSafe.mono {γ φ : ℝ} {p_last_k p_i v_i : ℝ → ℝ} {s s' : Set ℝ}
    (hs : s ⊆ s') (h : IsInterPlatoonRearEndSafe γ φ p_last_k p_i v_i s') :
    IsInterPlatoonRearEndSafe γ φ p_last_k p_i v_i s :=
  fun t ht => h t (hs ht)

/-- Intra-platoon rear-end safety constraint `p_{i,j-1}(t) - p_{i,j}(t) ≥ Δ + l_c` for every
follower `j ∈ platoonFollowers m` on time set `s`. -/
def IsIntraPlatoonRearEndSafe (m : ℕ) (Δ l_c : ℝ) (p : ℕ → ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ j ∈ platoonFollowers m, ∀ t ∈ s, Δ + l_c ≤ p (j - 1) t - p j t

theorem isIntraPlatoonRearEndSafe_def (m : ℕ) (Δ l_c : ℝ) (p : ℕ → ℝ → ℝ) (s : Set ℝ) :
    IsIntraPlatoonRearEndSafe m Δ l_c p s =
      ∀ j ∈ platoonFollowers m, ∀ t ∈ s, Δ + l_c ≤ p (j - 1) t - p j t :=
  rfl

@[simp, grind =]
theorem isIntraPlatoonRearEndSafe_iff (m : ℕ) (Δ l_c : ℝ) (p : ℕ → ℝ → ℝ) (s : Set ℝ) :
    IsIntraPlatoonRearEndSafe m Δ l_c p s ↔
      ∀ j ∈ platoonFollowers m, ∀ t ∈ s, Δ + l_c ≤ p (j - 1) t - p j t :=
  Iff.rfl

theorem IsIntraPlatoonRearEndSafe.mono {m : ℕ} {Δ l_c : ℝ} {p : ℕ → ℝ → ℝ} {s s' : Set ℝ}
    (hs : s ⊆ s') (h : IsIntraPlatoonRearEndSafe m Δ l_c p s') :
    IsIntraPlatoonRearEndSafe m Δ l_c p s :=
  fun j hj t ht => h j hj t (hs ht)

theorem isIntraPlatoonRearEndSafe_zero (Δ l_c : ℝ) (p : ℕ → ℝ → ℝ) (s : Set ℝ) :
    IsIntraPlatoonRearEndSafe 0 Δ l_c p s := by
  intro j hj
  rw [mem_platoonFollowers] at hj
  omega

theorem IsFormedPlatoonAtEntry.isIntraPlatoonRearEndSafe_singleton {m : ℕ} {l_c Δ t₀ : ℝ}
    {p v : ℕ → ℝ → ℝ} (h : IsFormedPlatoonAtEntry m l_c Δ t₀ p v) :
    IsIntraPlatoonRearEndSafe m Δ l_c p {t₀} := by
  intro j hj t ht
  rw [Set.mem_singleton_iff] at ht
  subst ht
  exact (h.gap_eq_of_mem_followers hj).ge

theorem IsFormedPlatoonAtEntry.isIntraPlatoonRearEndSafe_of_eq_ctrl {m : ℕ} {l_c Δ t₀ : ℝ}
    {p v u : ℕ → ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) (ht₀ : t₀ ∈ s)
    (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v)
    (hdyn : ∀ j ∈ platoonMembers m, IsDoubleIntegratorOn (p j) (v j) (u j) s)
    (hctrl : ∀ j ∈ platoonFollowers m, ∀ t ∈ s, u j t = u 0 t) :
    IsIntraPlatoonRearEndSafe m Δ l_c p s := by
  have hconst : ∀ j ≤ m, ∀ t ∈ s, p j t - p 0 t = p j t₀ - p 0 t₀ := by
    intro j hj t ht
    have hj_mem : j ∈ platoonMembers m := mem_platoonMembers.mpr hj
    have hv₀ : v j t₀ = v 0 t₀ := hform.vel_eq_leader hj
    have hu_eq : ∀ x ∈ s, u j x = u 0 x := by
      cases j with
      | zero => intro x _; rfl
      | succ k => exact hctrl (k + 1) (mem_platoonFollowers.mpr ⟨Nat.succ_pos k, hj⟩)
    exact (hdyn j hj_mem).pos_sub_eq_of_eq_ctrl hs (hdyn 0 (zero_mem_platoonMembers m))
      hu_eq ht₀ ht hv₀
  intro j hj t ht
  have hj_bounds := mem_platoonFollowers.mp hj
  have h1 := hconst (j - 1) (by omega) t ht
  have h2 := hconst j hj_bounds.2 t ht
  have hgap := hform.gap_eq_of_mem_followers hj
  linarith

/-- Lateral safety condition when platoon `i` reaches the conflict point at least `t_h` after
the last member of platoon `k` exits. -/
def IsLateralSafeAfter (t_h t_i_f t_k_last_f : ℝ) : Prop :=
  t_h ≤ t_i_f - t_k_last_f

theorem isLateralSafeAfter_def (t_h t_i_f t_k_last_f : ℝ) :
    IsLateralSafeAfter t_h t_i_f t_k_last_f = (t_h ≤ t_i_f - t_k_last_f) :=
  rfl

@[simp, grind =]
theorem isLateralSafeAfter_iff (t_h t_i_f t_k_last_f : ℝ) :
    IsLateralSafeAfter t_h t_i_f t_k_last_f ↔ t_h ≤ t_i_f - t_k_last_f :=
  Iff.rfl

/-- Lateral safety condition when the last member of platoon `i` clears the conflict point at
least `t_h` before the leader of platoon `k` arrives. -/
def IsLateralSafeBefore (t_h t_k_f t_i_last_f : ℝ) : Prop :=
  t_h ≤ t_k_f - t_i_last_f

theorem isLateralSafeBefore_def (t_h t_k_f t_i_last_f : ℝ) :
    IsLateralSafeBefore t_h t_k_f t_i_last_f = (t_h ≤ t_k_f - t_i_last_f) :=
  rfl

@[simp, grind =]
theorem isLateralSafeBefore_iff (t_h t_k_f t_i_last_f : ℝ) :
    IsLateralSafeBefore t_h t_k_f t_i_last_f ↔ t_h ≤ t_k_f - t_i_last_f :=
  Iff.rfl

/-- Minimax lateral safety residual
`min (t_h - (t_i_f - t_k_last_f)) (t_h - (t_k_f - t_i_last_f))`. -/
def lateralSafetyResidual (t_h t_i_f t_i_last_f t_k_f t_k_last_f : ℝ) : ℝ :=
  min (t_h - (t_i_f - t_k_last_f)) (t_h - (t_k_f - t_i_last_f))

theorem lateralSafetyResidual_def :
    lateralSafetyResidual = fun t_h t_i_f t_i_last_f t_k_f t_k_last_f =>
      min (t_h - (t_i_f - t_k_last_f)) (t_h - (t_k_f - t_i_last_f)) :=
  rfl

@[simp, grind =]
theorem lateralSafetyResidual_apply (t_h t_i_f t_i_last_f t_k_f t_k_last_f : ℝ) :
    lateralSafetyResidual t_h t_i_f t_i_last_f t_k_f t_k_last_f =
      min (t_h - (t_i_f - t_k_last_f)) (t_h - (t_k_f - t_i_last_f)) :=
  rfl

theorem lateralSafetyResidual_symm (t_h t_i_f t_i_last_f t_k_f t_k_last_f : ℝ) :
    lateralSafetyResidual t_h t_i_f t_i_last_f t_k_f t_k_last_f =
      lateralSafetyResidual t_h t_k_f t_k_last_f t_i_f t_i_last_f := by
  simp [min_comm]

/-- Combined minimax lateral safety constraint `lateralSafetyResidual ≤ 0`. -/
def IsLateralSafeMin (t_h t_i_f t_i_last_f t_k_f t_k_last_f : ℝ) : Prop :=
  lateralSafetyResidual t_h t_i_f t_i_last_f t_k_f t_k_last_f ≤ 0

theorem isLateralSafeMin_def (t_h t_i_f t_i_last_f t_k_f t_k_last_f : ℝ) :
    IsLateralSafeMin t_h t_i_f t_i_last_f t_k_f t_k_last_f =
      (lateralSafetyResidual t_h t_i_f t_i_last_f t_k_f t_k_last_f ≤ 0) :=
  rfl

theorem isLateralSafeMin_iff_residual (t_h t_i_f t_i_last_f t_k_f t_k_last_f : ℝ) :
    IsLateralSafeMin t_h t_i_f t_i_last_f t_k_f t_k_last_f ↔
      lateralSafetyResidual t_h t_i_f t_i_last_f t_k_f t_k_last_f ≤ 0 :=
  Iff.rfl

@[simp, grind =]
theorem isLateralSafeMin_iff (t_h t_i_f t_i_last_f t_k_f t_k_last_f : ℝ) :
    IsLateralSafeMin t_h t_i_f t_i_last_f t_k_f t_k_last_f ↔
      IsLateralSafeAfter t_h t_i_f t_k_last_f ∨ IsLateralSafeBefore t_h t_k_f t_i_last_f := by
  rw [isLateralSafeMin_iff_residual, lateralSafetyResidual_apply, min_le_iff,
    isLateralSafeAfter_iff, isLateralSafeBefore_iff, sub_nonpos, sub_nonpos]

theorem isLateralSafeMin_symm (t_h t_i_f t_i_last_f t_k_f t_k_last_f : ℝ) :
    IsLateralSafeMin t_h t_i_f t_i_last_f t_k_f t_k_last_f ↔
      IsLateralSafeMin t_h t_k_f t_k_last_f t_i_f t_i_last_f := by
  simp only [isLateralSafeMin_iff]
  exact or_comm

theorem not_isLateralSafeBefore_of_isLateralSafeAfter {t_h t_i_f t_i_last_f t_k_f t_k_last_f : ℝ}
    (hth : 0 < t_h) (hi : t_i_f ≤ t_i_last_f) (hk : t_k_f ≤ t_k_last_f)
    (hafter : IsLateralSafeAfter t_h t_i_f t_k_last_f) :
    ¬ IsLateralSafeBefore t_h t_k_f t_i_last_f := by
  rw [isLateralSafeAfter_iff] at hafter
  rw [isLateralSafeBefore_iff]
  intro hbefore
  linarith

theorem not_isLateralSafeAfter_of_isLateralSafeBefore {t_h t_i_f t_i_last_f t_k_f t_k_last_f : ℝ}
    (hth : 0 < t_h) (hi : t_i_f ≤ t_i_last_f) (hk : t_k_f ≤ t_k_last_f)
    (hbefore : IsLateralSafeBefore t_h t_k_f t_i_last_f) :
    ¬ IsLateralSafeAfter t_h t_i_f t_k_last_f :=
  fun hafter => not_isLateralSafeBefore_of_isLateralSafeAfter hth hi hk hafter hbefore

theorem isLateralSafeMin_exclusive_cases {t_h t_i_f t_i_last_f t_k_f t_k_last_f : ℝ}
    (hth : 0 < t_h) (hi : t_i_f ≤ t_i_last_f) (hk : t_k_f ≤ t_k_last_f)
    (hsafe : IsLateralSafeMin t_h t_i_f t_i_last_f t_k_f t_k_last_f) :
    (IsLateralSafeAfter t_h t_i_f t_k_last_f ∧ ¬ IsLateralSafeBefore t_h t_k_f t_i_last_f) ∨
      (IsLateralSafeBefore t_h t_k_f t_i_last_f ∧ ¬ IsLateralSafeAfter t_h t_i_f t_k_last_f) := by
  rw [isLateralSafeMin_iff] at hsafe
  rcases hsafe with hafter | hbefore
  · exact Or.inl ⟨hafter, not_isLateralSafeBefore_of_isLateralSafeAfter hth hi hk hafter⟩
  · exact Or.inr ⟨hbefore, not_isLateralSafeAfter_of_isLateralSafeBefore hth hi hk hbefore⟩

theorem not_isLateralSafeBefore_of_isLateralSafeAfter_lastMember
    {t_h t_i_f t_k_f Δ_i l_ci v_if Δ_k l_ck v_kf : ℝ} {M_i M_k : ℕ}
    (hth : 0 < t_h) (hgi : 0 ≤ Δ_i + l_ci) (hvi : 0 < v_if)
    (hgk : 0 ≤ Δ_k + l_ck) (hvk : 0 < v_kf)
    (hafter : IsLateralSafeAfter t_h t_i_f (lastMemberExitTime t_k_f M_k Δ_k l_ck v_kf)) :
    ¬ IsLateralSafeBefore t_h t_k_f (lastMemberExitTime t_i_f M_i Δ_i l_ci v_if) :=
  not_isLateralSafeBefore_of_isLateralSafeAfter hth
    (lastMemberExitTime_ge hgi hvi) (lastMemberExitTime_ge hgk hvk) hafter

/-! ### Assumptions and Information Structures -/

/-- Bounded non-negative inter-platoon communication delay `τ ∈ [τ_min, τ_max] ⊆ [0, ∞)`. -/
def IsBoundedDelay (τ_min τ_max τ : ℝ) : Prop :=
  0 ≤ τ_min ∧ τ_min ≤ τ ∧ τ ≤ τ_max

theorem isBoundedDelay_def (τ_min τ_max τ : ℝ) :
    IsBoundedDelay τ_min τ_max τ = (0 ≤ τ_min ∧ τ_min ≤ τ ∧ τ ≤ τ_max) :=
  rfl

@[simp, grind =]
theorem isBoundedDelay_iff (τ_min τ_max τ : ℝ) :
    IsBoundedDelay τ_min τ_max τ ↔ 0 ≤ τ_min ∧ τ_min ≤ τ ∧ τ ≤ τ_max :=
  Iff.rfl

theorem IsBoundedDelay.nonneg {τ_min τ_max τ : ℝ} (h : IsBoundedDelay τ_min τ_max τ) :
    0 ≤ τ :=
  h.1.trans h.2.1

theorem IsBoundedDelay.tau_min_le_tau_max {τ_min τ_max τ : ℝ}
    (h : IsBoundedDelay τ_min τ_max τ) : τ_min ≤ τ_max :=
  h.2.1.trans h.2.2

/-- Initial-state feasibility upon platoon entry at `t₀`: all platoon members satisfy speed
bounds, intra-platoon rear-end safety holds at `t₀`, and inter-platoon rear-end safety holds at
`t₀` against every preceding same-lane platoon trajectory in `preceding`. -/
def IsInitialPlatoonStateFeasible (m : ℕ) (l_c Δ v_min v_max γ φ t₀ : ℝ)
    (p v : ℕ → ℝ → ℝ) (preceding : Set (ℝ → ℝ)) : Prop :=
  (∀ j ∈ platoonMembers m, SatisfiesSpeedBounds v_min v_max (v j) {t₀}) ∧
    IsIntraPlatoonRearEndSafe m Δ l_c p {t₀} ∧
      ∀ p_last_k ∈ preceding, IsInterPlatoonRearEndSafe γ φ p_last_k (p 0) (v 0) {t₀}

theorem isInitialPlatoonStateFeasible_def (m : ℕ) (l_c Δ v_min v_max γ φ t₀ : ℝ)
    (p v : ℕ → ℝ → ℝ) (preceding : Set (ℝ → ℝ)) :
    IsInitialPlatoonStateFeasible m l_c Δ v_min v_max γ φ t₀ p v preceding =
      ((∀ j ∈ platoonMembers m, SatisfiesSpeedBounds v_min v_max (v j) {t₀}) ∧
        IsIntraPlatoonRearEndSafe m Δ l_c p {t₀} ∧
          ∀ p_last_k ∈ preceding, IsInterPlatoonRearEndSafe γ φ p_last_k (p 0) (v 0) {t₀}) :=
  rfl

@[simp, grind =]
theorem isInitialPlatoonStateFeasible_iff (m : ℕ) (l_c Δ v_min v_max γ φ t₀ : ℝ)
    (p v : ℕ → ℝ → ℝ) (preceding : Set (ℝ → ℝ)) :
    IsInitialPlatoonStateFeasible m l_c Δ v_min v_max γ φ t₀ p v preceding ↔
      (∀ j ∈ platoonMembers m, SatisfiesSpeedBounds v_min v_max (v j) {t₀}) ∧
        IsIntraPlatoonRearEndSafe m Δ l_c p {t₀} ∧
          ∀ p_last_k ∈ preceding, IsInterPlatoonRearEndSafe γ φ p_last_k (p 0) (v 0) {t₀} :=
  Iff.rfl

theorem IsFormedPlatoonAtEntry.satisfiesSpeedBounds_members {m : ℕ} {l_c Δ v_min v_max t₀ : ℝ}
    {p v : ℕ → ℝ → ℝ} (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v)
    (hv₀ : SatisfiesSpeedBounds v_min v_max (v 0) {t₀}) :
    ∀ j ∈ platoonMembers m, SatisfiesSpeedBounds v_min v_max (v j) {t₀} := by
  intro j hj
  rw [satisfiesSpeedBounds_iff] at hv₀ ⊢
  refine ⟨hv₀.1, fun t ht => ?_⟩
  rw [Set.mem_singleton_iff] at ht
  subst ht
  rw [hform.vel_eq_leader (mem_platoonMembers.mp hj)]
  exact hv₀.2 t (Set.mem_singleton t)

theorem isInitialPlatoonStateFeasible_of_isFormedPlatoonAtEntry {m : ℕ}
    {l_c Δ v_min v_max γ φ t₀ : ℝ} {p v : ℕ → ℝ → ℝ} {preceding : Set (ℝ → ℝ)}
    (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v)
    (hv₀ : SatisfiesSpeedBounds v_min v_max (v 0) {t₀})
    (hinter : ∀ p_last_k ∈ preceding, IsInterPlatoonRearEndSafe γ φ p_last_k (p 0) (v 0) {t₀}) :
    IsInitialPlatoonStateFeasible m l_c Δ v_min v_max γ φ t₀ p v preceding :=
  ⟨hform.satisfiesSpeedBounds_members hv₀, hform.isIntraPlatoonRearEndSafe_singleton, hinter⟩

/-- Coordinator platoon information set `I_i` available upon entry when `L_prev` prior platoons
are already present in the control zone (`L(t_i^0) = L_prev + 1`). -/
@[ext]
structure PlatoonInfoSet (L_prev : ℕ) where
  /-- Cubic policy coefficient vectors `[a_j, b_j, c_j, d_j]ᵀ` for prior platoons. -/
  φ : Fin L_prev → (Fin 4 → ℝ)
  /-- Platoon sizes `M_1, ..., M_{L_prev + 1}`. -/
  M : Fin (L_prev + 1) → ℕ
  /-- Control-zone entry times `t_1^0, ..., t_{L_prev + 1}^0`. -/
  t0 : Fin (L_prev + 1) → ℝ
  /-- Control-zone exit times `t_1^f, ..., t_{L_prev}^f` for prior platoons. -/
  tf : Fin L_prev → ℝ

namespace PlatoonInfoSet

/-- Endogenous size `M_i` of the newly entering platoon `i`. -/
def endogenousSize {L_prev : ℕ} (I : PlatoonInfoSet L_prev) : ℕ :=
  I.M (Fin.last L_prev)

/-- Endogenous entry time `t_i^0` of the newly entering platoon `i`. -/
def endogenousEntryTime {L_prev : ℕ} (I : PlatoonInfoSet L_prev) : ℝ :=
  I.t0 (Fin.last L_prev)

/-- Size `M_j` of an already-present platoon `j < L(t_i^0)`. -/
def priorSize {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (j : Fin L_prev) : ℕ :=
  I.M j.castSucc

/-- Entry time `t_j^0` of an already-present platoon `j < L(t_i^0)`. -/
def priorEntryTime {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (j : Fin L_prev) : ℝ :=
  I.t0 j.castSucc

theorem endogenousSize_def {L_prev : ℕ} (I : PlatoonInfoSet L_prev) :
    I.endogenousSize = I.M (Fin.last L_prev) :=
  rfl

theorem endogenousEntryTime_def {L_prev : ℕ} (I : PlatoonInfoSet L_prev) :
    I.endogenousEntryTime = I.t0 (Fin.last L_prev) :=
  rfl

theorem priorSize_def {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (j : Fin L_prev) :
    I.priorSize j = I.M j.castSucc :=
  rfl

theorem priorEntryTime_def {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (j : Fin L_prev) :
    I.priorEntryTime j = I.t0 j.castSucc :=
  rfl

/-- Appends the newly computed policy `(φ_i, t_i^f)` and the next arriving platoon's `(M_next,
t0_next)` to form the coordinator information set for the subsequent platoon. -/
def append {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (φ_i : Fin 4 → ℝ) (tf_i : ℝ)
    (M_next : ℕ) (t0_next : ℝ) : PlatoonInfoSet (L_prev + 1) where
  φ := Fin.snoc I.φ φ_i
  M := Fin.snoc I.M M_next
  t0 := Fin.snoc I.t0 t0_next
  tf := Fin.snoc I.tf tf_i

@[simp]
theorem append_φ_last {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (φ_i : Fin 4 → ℝ) (tf_i : ℝ)
    (M_next : ℕ) (t0_next : ℝ) :
    (I.append φ_i tf_i M_next t0_next).φ (Fin.last L_prev) = φ_i :=
  Fin.snoc_last (α := fun _ => (Fin 4 → ℝ)) φ_i I.φ

@[simp]
theorem append_tf_last {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (φ_i : Fin 4 → ℝ) (tf_i : ℝ)
    (M_next : ℕ) (t0_next : ℝ) :
    (I.append φ_i tf_i M_next t0_next).tf (Fin.last L_prev) = tf_i :=
  Fin.snoc_last (α := fun _ => ℝ) tf_i I.tf

@[simp]
theorem append_φ_castSucc {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (φ_i : Fin 4 → ℝ) (tf_i : ℝ)
    (M_next : ℕ) (t0_next : ℝ) (j : Fin L_prev) :
    (I.append φ_i tf_i M_next t0_next).φ j.castSucc = I.φ j :=
  Fin.snoc_castSucc (α := fun _ => (Fin 4 → ℝ)) φ_i I.φ j

@[simp]
theorem append_tf_castSucc {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (φ_i : Fin 4 → ℝ) (tf_i : ℝ)
    (M_next : ℕ) (t0_next : ℝ) (j : Fin L_prev) :
    (I.append φ_i tf_i M_next t0_next).tf j.castSucc = I.tf j :=
  Fin.snoc_castSucc (α := fun _ => ℝ) tf_i I.tf j

@[simp]
theorem append_endogenousSize {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (φ_i : Fin 4 → ℝ)
    (tf_i : ℝ) (M_next : ℕ) (t0_next : ℝ) :
    (I.append φ_i tf_i M_next t0_next).endogenousSize = M_next :=
  Fin.snoc_last (α := fun _ => ℕ) M_next I.M

@[simp]
theorem append_endogenousEntryTime {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (φ_i : Fin 4 → ℝ)
    (tf_i : ℝ) (M_next : ℕ) (t0_next : ℝ) :
    (I.append φ_i tf_i M_next t0_next).endogenousEntryTime = t0_next :=
  Fin.snoc_last (α := fun _ => ℝ) t0_next I.t0

end PlatoonInfoSet

/-- Unidirectional intra-platoon leader broadcast tuple `(p_{i,0}(t), v_{i,0}(t), u_{i,0}(t))`. -/
@[ext]
structure LeaderBroadcast where
  /-- Leader longitudinal position `p_{i,0}(t)`. -/
  pos : ℝ
  /-- Leader speed `v_{i,0}(t)`. -/
  vel : ℝ
  /-- Leader control input `u_{i,0}(t)`. -/
  ctrl : ℝ

/-- Member information set `I_{i,j}(t) = {p_{i,0}(t), v_{i,0}(t), u_{i,0}(t)}` broadcast from the
platoon leader to each follower at time `t`. -/
def memberInfoSet (p₀ v₀ u₀ : ℝ → ℝ) (t : ℝ) : LeaderBroadcast :=
  ⟨p₀ t, v₀ t, u₀ t⟩

theorem memberInfoSet_def :
    memberInfoSet = fun p₀ v₀ u₀ t => ⟨p₀ t, v₀ t, u₀ t⟩ :=
  rfl

@[simp]
theorem memberInfoSet_pos (p₀ v₀ u₀ : ℝ → ℝ) (t : ℝ) :
    (memberInfoSet p₀ v₀ u₀ t).pos = p₀ t :=
  rfl

@[simp]
theorem memberInfoSet_vel (p₀ v₀ u₀ : ℝ → ℝ) (t : ℝ) :
    (memberInfoSet p₀ v₀ u₀ t).vel = v₀ t :=
  rfl

@[simp]
theorem memberInfoSet_ctrl (p₀ v₀ u₀ : ℝ → ℝ) (t : ℝ) :
    (memberInfoSet p₀ v₀ u₀ t).ctrl = u₀ t :=
  rfl

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Jointly inhabited non-degenerate 3-vehicle platoon witness (`M = 3`, cruising speed `15` m/s,
control zone `[0, 600]` m, vehicle length `4` m, gap `2` m, delay `0.1` s) satisfying every
dynamical, entry-formation, constraint, feasibility, and information-structure predicate. -/
theorem modeling_framework_inhabited_witness :
    ∃ (p v u : ℕ → ℝ → ℝ) (p_last_k : ℝ → ℝ) (I : PlatoonInfoSet 1),
      (∀ j ∈ platoonMembers 2, IsDoubleIntegrator (p j) (v j) (u j)) ∧
      IsFormedPlatoonAtEntry 2 4 2 0 p v ∧
      (∀ j ∈ platoonMembers 2, SatisfiesControlBounds (-3) 3 (u j) (Set.Icc 0 40)) ∧
      (∀ j ∈ platoonMembers 2, SatisfiesSpeedBounds 10 20 (v j) (Set.Icc 0 40)) ∧
      IsIntraPlatoonRearEndSafe 2 2 4 p (Set.Icc 0 40) ∧
      IsInterPlatoonRearEndSafe 2 1 p_last_k (p 0) (v 0) (Set.Icc 0 40) ∧
      IsLateralSafeMin (3 / 2) 40 (lastMemberExitTime 40 (platoonSize 2) 2 4 15) 30 31 ∧
      IsBoundedDelay (1 / 20) (1 / 5) (1 / 10) ∧
      IsInitialPlatoonStateFeasible 2 4 2 10 20 2 1 0 p v {p_last_k} ∧
      I.endogenousSize = platoonSize 2 ∧
      I.endogenousEntryTime = 0 ∧
      memberInfoSet (p 0) (v 0) (u 0) 0 = ⟨0, 15, 0⟩ := by
  let p : ℕ → ℝ → ℝ := fun j t => 15 * t - (j : ℝ) * 6
  let v : ℕ → ℝ → ℝ := fun _ _ => 15
  let u : ℕ → ℝ → ℝ := fun _ _ => 0
  let p_last_k : ℝ → ℝ := fun t => 15 * t + 30
  let I : PlatoonInfoSet 1 :=
    { φ := fun _ => ![0, 0, 15, -30]
      M := ![2, 3]
      t0 := ![-20, 0]
      tf := ![16] }
  refine ⟨p, v, u, p_last_k, I, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _ t
    refine ⟨?_, ?_⟩
    · simpa [p, v] using ((hasDerivAt_id t).const_mul (15 : ℝ)).sub_const ((j : ℝ) * 6)
    · simpa [v, u] using hasDerivAt_const t (15 : ℝ)
  · intro j hj
    rw [mem_platoonFollowers] at hj
    have h1 : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
      have hj1 : 1 ≤ j := hj.1
      have : j = (j - 1) + 1 := by omega
      exact_mod_cast this
    dsimp [p, v]
    constructor
    · ring
    · rw [h1]
      ring
  · intro j _ t _
    dsimp [u]
    norm_num
  · intro j _
    refine ⟨by norm_num, fun t _ => ⟨by norm_num, by norm_num⟩⟩
  · intro j hj t _
    rw [mem_platoonFollowers] at hj
    have h1 : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
      have hj1 : 1 ≤ j := hj.1
      have : j = (j - 1) + 1 := by omega
      exact_mod_cast this
    dsimp [p]
    rw [h1]
    linarith
  · intro t _
    dsimp [p, v, p_last_k]
    norm_num
  · rw [isLateralSafeMin_iff, isLateralSafeAfter_iff]
    left
    norm_num
  · rw [isBoundedDelay_iff]
    norm_num
  · refine ⟨?_, ?_, ?_⟩
    · intro j _
      refine ⟨by norm_num, fun t _ => ⟨by norm_num, by norm_num⟩⟩
    · intro j hj t _
      rw [mem_platoonFollowers] at hj
      have h1 : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
        have hj1 : 1 ≤ j := hj.1
        have : j = (j - 1) + 1 := by omega
        exact_mod_cast this
      dsimp [p]
      rw [h1]
      linarith
    · intro q hq t _
      rw [Set.mem_singleton_iff] at hq
      subst hq
      dsimp [p, v, p_last_k]
      norm_num
  · rfl
  · rfl
  · ext <;> simp [p, v, u]

end Papers.arxiv_2111_08080
