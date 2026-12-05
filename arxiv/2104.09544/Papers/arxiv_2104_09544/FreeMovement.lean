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

public import «Papers».arxiv_2104_09544.CycleRecurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Criterion for Resulting in a State of Free Movement (Theorem 1)

This module proves Theorem 1 of Yashina, Tatashev, and Fomina (`arXiv:2104.09544`, Section 5):
when `l₁ + l₂ ≤ n`, from every admissible initial state `x₀`, the system enters a limit cycle of
free movement with minimal period `T = n` and average cluster velocities `v₁ = v₂ = 1`, which
together with Lemma 1 gives `ResultsInFreeMovement d l₁ l₂ x₀ ↔ l₁ + l₂ ≤ n`.

## Main declarations

- `Papers.«arxiv-2104.09544».AreDisjointArcs`: Disjointness of the cyclic cell arcs occupied by
  clusters 1 and 2 on `ZMod n`.
- `Papers.«arxiv-2104.09544».areDisjointArcs_step`: Preservation of arc disjointness under `step`.
- `Papers.«arxiv-2104.09544».inFreeMovementFrom_of_areDisjointArcs`: Any state with disjoint
  cluster arcs initiates free movement of period `n` and unit velocity.
- `Papers.«arxiv-2104.09544».theorem1_free_movement`: Theorem 1 (`archiv-2-CM.tex:110-115`).
- `Papers.«arxiv-2104.09544».theorem1_minimal_period`: Minimality of the period `n` in free
  movement (`Function.minimalPeriod (step d l₁ l₂) (traj d l₁ l₂ x₀ t₀) = n`).
- `Papers.«arxiv-2104.09544».free_movement_criterion_iff`: Exact necessary and sufficient
  criterion `ResultsInFreeMovement d l₁ l₂ x₀ ↔ l₁ + l₂ ≤ n` (`archiv-2-CM.tex:106-115`).

## Source correspondence

- Section 5, Theorem 1 (`archiv-2-CM.tex:106-165`): sufficiency of `l₁ + l₂ ≤ n` for resulting in
  free movement of minimal period `n` from every admissible initial state, and equivalence with
  Lemma 1 (`ResultsInFreeMovement d l₁ l₂ x₀ ↔ l₁ + l₂ ≤ n`).

## Formalization notes

None for the statement of Theorem 1; minor typographical misprints (`1` in place of `n` and
`(l₁ + d, 0), (0, l₂ + d)` in place of `(l₁ + d, d), (d, l₂ + d)`) in the paper's proof text
(`archiv-2-CM.tex:116-163`) are avoided by proving cyclic-arc disjointness uniformly across all
four Lemma 2 states.
-/

namespace Papers.arxiv_2104_09544

public section

open Filter Topology

/-- The cyclic cell arcs `{x.1 - j₁ | j₁ < l₁}` and `{x.2 - j₂ | j₂ < l₂}` occupied by clusters
1 and 2 in `ZMod n` are disjoint. -/
def AreDisjointArcs (n l₁ l₂ : ℕ) (x : State n) : Prop :=
  ∀ j₁ < l₁, ∀ j₂ < l₂, x.1 - (j₁ : ZMod n) ≠ x.2 - (j₂ : ZMod n)

lemma areDisjointArcs_shift {n l₁ l₂ : ℕ} {x : State n} (hdisj : AreDisjointArcs n l₁ l₂ x)
    (c : ZMod n) : AreDisjointArcs n l₁ l₂ (x.1 + c, x.2 + c) := by
  intro j₁ hj₁ j₂ hj₂ heq
  apply hdisj j₁ hj₁ j₂ hj₂
  calc
    x.1 - (j₁ : ZMod n) = (x.1 + c - (j₁ : ZMod n)) - c := by ring
    _ = (x.2 + c - (j₂ : ZMod n)) - c := by rw [heq]
    _ = x.2 - (j₂ : ZMod n) := by ring

lemma areDisjointArcs_imp_not_delayed {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂) {x : State n}
    (hdisj : AreDisjointArcs n l₁ l₂ x) : ¬delayed1 d l₂ x ∧ ¬delayed2 d l₁ x := by
  have : NeZero n := ⟨hp.n_pos.ne'⟩
  have hl₁ : 0 < l₁ := hp.l₁_pos
  have hl₂ : 0 < l₂ := lt_of_lt_of_le hp.l₁_pos hp.l₁_le_l₂
  refine ⟨?_, ?_⟩
  · simp only [delayed1_iff, atNode1_iff, atNode2_iff, occupiesNode1_iff, occupiesNode2_iff]
    rintro (⟨ha1, ho2⟩ | ⟨ha2, ho2⟩)
    · apply hdisj 0 hl₁ (x.2.val + 1) ho2
      have hcast : ((x.2.val + 1 : ℕ) : ZMod n) = x.2 + 1 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [Nat.cast_zero, sub_zero, ha1, hcast]
      ring
    · apply hdisj 0 hl₁ ((x.2 - (d : ZMod n)).val + 1) ho2
      have hcast : (((x.2 - (d : ZMod n)).val + 1 : ℕ) : ZMod n) = x.2 - (d : ZMod n) + 1 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [Nat.cast_zero, sub_zero, ha2, hcast]
      ring
  · simp only [delayed2_iff, atNode1_iff, atNode2_iff, occupiesNode1_iff, occupiesNode2_iff]
    rintro (⟨ha2, ho1 | ha1⟩ | ⟨ha2, ho1 | ha1⟩)
    · apply hdisj (x.1.val + 1) ho1 0 hl₂
      have hcast : ((x.1.val + 1 : ℕ) : ZMod n) = x.1 + 1 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [Nat.cast_zero, sub_zero, ha2, hcast]
      ring
    · apply hdisj 0 hl₁ 0 hl₂
      rw [Nat.cast_zero, sub_zero, sub_zero, ha1, ha2]
    · apply hdisj ((x.1 - (d : ZMod n)).val + 1) ho1 0 hl₂
      have hcast : (((x.1 - (d : ZMod n)).val + 1 : ℕ) : ZMod n) = x.1 - (d : ZMod n) + 1 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [Nat.cast_zero, sub_zero, ha2, hcast]
      ring
    · apply hdisj 0 hl₁ 0 hl₂
      rw [Nat.cast_zero, sub_zero, sub_zero, ha1, ha2]

/-- Arc disjointness is preserved by `step`, and both clusters advance by `1`. -/
theorem areDisjointArcs_step {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂) {x : State n}
    (hdisj : AreDisjointArcs n l₁ l₂ x) :
    step d l₁ l₂ x = (x.1 + 1, x.2 + 1) ∧ AreDisjointArcs n l₁ l₂ (step d l₁ l₂ x) := by
  obtain ⟨hnd1, hnd2⟩ := areDisjointArcs_imp_not_delayed hp hdisj
  have hstep : step d l₁ l₂ x = (x.1 + 1, x.2 + 1) := by
    ext
    · exact step_fst_of_not_delayed1 hnd1
    · exact step_snd_of_not_delayed2 hnd2
  refine ⟨hstep, ?_⟩
  rw [hstep]
  exact areDisjointArcs_shift hdisj 1

/-- Any state with disjoint cluster arcs initiates free movement with a limit cycle of period `n`
and average cluster velocities `1`. -/
theorem inFreeMovementFrom_of_areDisjointArcs {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    {x₀ : State n} {t₁ : ℕ} (hdisj : AreDisjointArcs n l₁ l₂ (traj d l₁ l₂ x₀ t₁)) :
    InFreeMovementFrom d l₁ l₂ x₀ t₁ ∧
      IsLimitCycle d l₁ l₂ x₀ t₁ n ∧
      Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 1) ∧
      Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 1) := by
  have hinv : ∀ k,
      AreDisjointArcs n l₁ l₂ (traj d l₁ l₂ x₀ (t₁ + k)) ∧
        traj d l₁ l₂ x₀ (t₁ + k) =
          ((traj d l₁ l₂ x₀ t₁).1 + (k : ZMod n), (traj d l₁ l₂ x₀ t₁).2 + (k : ZMod n)) := by
    intro k
    induction k with
    | zero => simpa using hdisj
    | succ k ih =>
      obtain ⟨hdisj_k, htraj_k⟩ := ih
      obtain ⟨hstep_k, hdisj_succ⟩ := areDisjointArcs_step hp hdisj_k
      rw [← Nat.add_assoc, traj_succ]
      refine ⟨hdisj_succ, ?_⟩
      rw [hstep_k, htraj_k]
      ext <;> (push_cast; ring)
  have hfree : InFreeMovementFrom d l₁ l₂ x₀ t₁ := by
    rw [inFreeMovementFrom_iff]
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact areDisjointArcs_imp_not_delayed hp (hinv k).1
  have hcyc : IsLimitCycle d l₁ l₂ x₀ t₁ n := by
    rw [isLimitCycle_iff]
    refine ⟨hp.n_pos, ?_⟩
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_assoc, (hinv (k + n)).2, (hinv k).2]
    ext <;> (push_cast; rw [ZMod.natCast_self]; ring)
  obtain ⟨hv1, hv2⟩ := tendsto_avgVelocity_of_inFreeMovementFrom hfree
  exact ⟨hfree, hcyc, hv1, hv2⟩

private lemma areDisjointArcs_l₁_zero {n l₁ l₂ : ℕ} (hn_pos : 0 < n) (hle : l₁ + l₂ ≤ n) :
    AreDisjointArcs n l₁ l₂ ((l₁ : ZMod n), 0) := by
  have : NeZero n := ⟨hn_pos.ne'⟩
  intro j₁ hj₁ j₂ hj₂ heq
  have h1 : ((l₁ : ZMod n) - (j₁ : ZMod n)).val = l₁ - j₁ := by
    have hcast : (l₁ : ZMod n) - (j₁ : ZMod n) = (((l₁ - j₁ : ℕ) : ZMod n)) := by
      rw [Nat.cast_sub (le_of_lt hj₁)]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  by_cases hj₂0 : j₂ = 0
  · subst hj₂0
    have hval := congrArg ZMod.val heq
    simp only [Nat.cast_zero, sub_zero, ZMod.val_zero] at hval
    rw [h1] at hval
    omega
  · have h2 : ((0 : ZMod n) - (j₂ : ZMod n)).val = n - j₂ := by
      have hcast : (0 : ZMod n) - (j₂ : ZMod n) = (((n - j₂ : ℕ) : ZMod n)) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self]
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hval := congrArg ZMod.val heq
    dsimp only at hval
    rw [h1, h2] at hval
    omega

private lemma areDisjointArcs_zero_l₂ {n l₁ l₂ : ℕ} (hn_pos : 0 < n) (hle : l₁ + l₂ ≤ n) :
    AreDisjointArcs n l₁ l₂ (0, (l₂ : ZMod n)) := by
  intro j₁ hj₁ j₂ hj₂ heq
  exact areDisjointArcs_l₁_zero hn_pos (by omega) j₂ hj₂ j₁ hj₁ heq.symm

/-- **Theorem 1** (`archiv-2-CM.tex:110-115`): If `l₁ + l₂ ≤ n`, then from any admissible initial
state `x₀`, the system results in a state of free movement, entering a limit cycle of period `n`
with average cluster velocities `v₁ = v₂ = 1`. -/
theorem theorem1_free_movement {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hle : l₁ + l₂ ≤ n) {x₀ : State n} (hx₀ : IsAdmissible d l₁ l₂ x₀) :
    ResultsInFreeMovement d l₁ l₂ x₀ ∧
      (∃ t₁, IsLimitCycle d l₁ l₂ x₀ t₁ n) ∧
      Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 1) ∧
      Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 1) := by
  obtain ⟨t₀, T, _, hc⟩ := exists_limitCycle hp.n_pos d l₁ l₂ x₀
  by_cases hfree0 : InFreeMovementFrom d l₁ l₂ x₀ t₀
  · have hfree0' := (inFreeMovementFrom_iff d l₁ l₂ x₀ t₀).mp hfree0
    have hlin : ∀ k, traj d l₁ l₂ x₀ (t₀ + k) =
        ((traj d l₁ l₂ x₀ t₀).1 + (k : ZMod n), (traj d l₁ l₂ x₀ t₀).2 + (k : ZMod n)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hfree0' (t₀ + k) (Nat.le_add_right t₀ k)
        rw [← Nat.add_assoc, traj_succ]
        ext
        · rw [step_fst_of_not_delayed1 hstep.1, ih]
          push_cast
          ring
        · rw [step_snd_of_not_delayed2 hstep.2, ih]
          push_cast
          ring
    have hcyc : IsLimitCycle d l₁ l₂ x₀ t₀ n := by
      rw [isLimitCycle_iff]
      refine ⟨hp.n_pos, ?_⟩
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [Nat.add_assoc, hlin (k + n), hlin k]
      ext <;> (push_cast; rw [ZMod.natCast_self]; ring)
    obtain ⟨hv1, hv2⟩ := tendsto_avgVelocity_of_inFreeMovementFrom hfree0
    exact ⟨(resultsInFreeMovement_iff d l₁ l₂ x₀).mpr ⟨t₀, hfree0⟩, ⟨t₀, hcyc⟩, hv1, hv2⟩
  · have hnot_col : ¬InCollapseFrom d l₁ l₂ x₀ t₀ := by
      intro hcol
      have hcol0 := ((inCollapseFrom_iff d l₁ l₂ x₀ t₀).mp hcol) t₀ (le_refl t₀)
      have hadm0 := isAdmissible_traj hp hx₀ t₀
      have hcs : IsCollapseState d l₁ l₂ (traj d l₁ l₂ x₀ t₀) :=
        (isCollapseState_def_iff d l₁ l₂ _).mpr ⟨hadm0, hcol0.1, hcol0.2⟩
      obtain ⟨hd_lt, hnd_lt⟩ := (lemma3_exists_isCollapseState_iff hp).mp ⟨_, hcs⟩
      omega
    obtain ⟨t₁, _, hcases⟩ := lemma2_canonical_states_on_limit_cycle hp hc hfree0 hnot_col
    have hdisj : AreDisjointArcs n l₁ l₂ (traj d l₁ l₂ x₀ t₁) := by
      rcases hcases with h1 | h2 | h3 | h4
      · rw [h1]
        exact areDisjointArcs_l₁_zero hp.n_pos hle
      · rw [h2]
        exact areDisjointArcs_zero_l₂ hp.n_pos hle
      · rw [h3, add_comm (d : ZMod n) (l₁ : ZMod n)]
        simpa using areDisjointArcs_shift (areDisjointArcs_l₁_zero hp.n_pos hle) (d : ZMod n)
      · rw [h4, add_comm (d : ZMod n) (l₂ : ZMod n)]
        simpa using areDisjointArcs_shift (areDisjointArcs_zero_l₂ hp.n_pos hle) (d : ZMod n)
    obtain ⟨hfree, hcyc, hv1, hv2⟩ := inFreeMovementFrom_of_areDisjointArcs hp hdisj
    exact ⟨(resultsInFreeMovement_iff d l₁ l₂ x₀).mpr ⟨t₁, hfree⟩, ⟨t₁, hcyc⟩, hv1, hv2⟩

/-- In a state of free movement from `t₀` on a contour of `n > 0` cells, `T = n` is the minimal
positive period of the limit cycle starting at `traj d l₁ l₂ x₀ t₀`. -/
theorem theorem1_minimal_period {n d l₁ l₂ : ℕ} (hn : 0 < n) {x₀ : State n} {t₀ : ℕ}
    (hfree : InFreeMovementFrom d l₁ l₂ x₀ t₀) :
    (∀ k, 0 < k → k < n → traj d l₁ l₂ x₀ (t₀ + k) ≠ traj d l₁ l₂ x₀ t₀) ∧
      Function.minimalPeriod (step d l₁ l₂) (traj d l₁ l₂ x₀ t₀) = n := by
  have : NeZero n := ⟨hn.ne'⟩
  have hfree' := (inFreeMovementFrom_iff d l₁ l₂ x₀ t₀).mp hfree
  have hlin : ∀ k, traj d l₁ l₂ x₀ (t₀ + k) =
      ((traj d l₁ l₂ x₀ t₀).1 + (k : ZMod n), (traj d l₁ l₂ x₀ t₀).2 + (k : ZMod n)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hfree' (t₀ + k) (Nat.le_add_right t₀ k)
      rw [← Nat.add_assoc, traj_succ]
      ext
      · rw [step_fst_of_not_delayed1 hstep.1, ih]
        push_cast
        ring
      · rw [step_snd_of_not_delayed2 hstep.2, ih]
        push_cast
        ring
  have hmin : ∀ k, 0 < k → k < n → traj d l₁ l₂ x₀ (t₀ + k) ≠ traj d l₁ l₂ x₀ t₀ := by
    intro k hk0 hkn heq
    rw [hlin k] at heq
    have hfst : (traj d l₁ l₂ x₀ t₀).1 + (k : ZMod n) = (traj d l₁ l₂ x₀ t₀).1 :=
      congrArg Prod.fst heq
    have hk_zero : (k : ZMod n) = 0 := by
      calc
        (k : ZMod n) =
            (traj d l₁ l₂ x₀ t₀).1 + (k : ZMod n) - (traj d l₁ l₂ x₀ t₀).1 := by ring
        _ = (traj d l₁ l₂ x₀ t₀).1 - (traj d l₁ l₂ x₀ t₀).1 := by rw [hfst]
        _ = 0 := sub_self _
    have hval := congrArg ZMod.val hk_zero
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkn, ZMod.val_zero] at hval
    omega
  have hcyc : IsLimitCycle d l₁ l₂ x₀ t₀ n := by
    rw [isLimitCycle_iff]
    refine ⟨hn, ?_⟩
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_assoc, hlin (k + n), hlin k]
    ext <;> (push_cast; rw [ZMod.natCast_self]; ring)
  refine ⟨hmin, minimalPeriod_eq_of_isLimitCycle hcyc ?_⟩
  intro k hk0 hkn
  rw [← traj_add]
  exact hmin k hk0 hkn

/-- Exact criterion for free movement: from any admissible initial state `x₀`, the system
results in a state of free movement if and only if `l₁ + l₂ ≤ n`. -/
theorem free_movement_criterion_iff {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    {x₀ : State n} (hx₀ : IsAdmissible d l₁ l₂ x₀) :
    ResultsInFreeMovement d l₁ l₂ x₀ ↔ l₁ + l₂ ≤ n := by
  constructor
  · intro hfree
    by_contra hnot
    exact lemma1_not_free_movement_of_add_gt hp (Nat.lt_of_not_le hnot) hx₀ hfree
  · intro hle
    exact (theorem1_free_movement hp hle hx₀).1

end

end Papers.arxiv_2104_09544
