module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy C. Y. Chan, Douglas S. Fearing,
   Craig Fernandes, Stephanie Kovalchik, "A Markov process approach to untangling intention
   versus execution in tennis", arXiv:2110.01527 (v1), https://arxiv.org/abs/2110.01527. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01527.BellmanOperator

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Undiscounted Absorbing Bellman Contractions, Value Functions, and Optimal Policies

Multi-step transient survival contraction theory, unique undiscounted Markov reward process and
Markov decision process value functions, value-iteration convergence, verification principles, and
optimal stationary deterministic policies formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_01527.exists_reachesAbsorbingIn_le_card`,
  `Papers.arxiv_2110_01527.reachesAbsorbingIn_card_of_reachesAbsorbingIn`,
  `Papers.arxiv_2110_01527.maxTransientMass`,
  `Papers.arxiv_2110_01527.maxTransientMass_card_lt_one`,
  `Papers.arxiv_2110_01527.absorbingContractionFactor`: loop-splicing bound on finite paths to
  absorption, worst-case $k$-step transient survival envelope, and strict $|T|$-step contraction
  factor `< 1` under `IsAbsorbingMDP` without artificial discount factors.
- `Papers.arxiv_2110_01527.mrpValue`, `Papers.arxiv_2110_01527.detPolicyValue`,
  `Papers.arxiv_2110_01527.mdpOptimalValue`: unique undiscounted MRP value vector (Equation (1)),
  deterministic policy value vector, and MDP optimal value vector (Equation (2)), with
  value-iteration convergence, super/subharmonic comparison principles, and `[0, 1]` bounds.
- `Papers.arxiv_2110_01527.IsOptimalDetPolicy`, `Papers.arxiv_2110_01527.optimalDetPolicy`,
  `Papers.arxiv_2110_01527.isOptimalDetPolicy_optimalDetPolicy`,
  `Papers.arxiv_2110_01527.detPolicyValue_eq_mdpOptimalValue_of_isOptimalDetPolicy`: optimal
  stationary deterministic policy characterization and attainment of `mdpOptimalValue` (Equation
  (3)).

## Source correspondence

Corresponds to `arXiv:2110.01527v1`, Sections 4.2.1–4.2.2:
- Section 4.2.1 (Markov reward process Bellman system, Equation (1)): `mrpValue`,
  `mrpBellmanOp_mrpValue`, `mrpValue_eq_bellman_sum`, `mrpValue_unique`.
- Section 4.2.2 (Markov decision process optimality system and optimal policy, Equations (2)–(3)):
  `mdpOptimalValue`, `mdpBellmanOp_mdpOptimalValue`, `mdpOptimalValue_eq_sup_permissible`,
  `IsOptimalDetPolicy`, `optimalDetPolicy`, `isOptimalDetPolicy_optimalDetPolicy`,
  `detPolicyValue_eq_mdpOptimalValue_of_isOptimalDetPolicy`, `mrpValue_le_mdpOptimalValue`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2110_01527

/-! ### Cycle Elimination and Multi-Step Transient Survival Bounds -/

section CycleElimination

variable {T A : Type*} [Fintype T]

omit [Fintype T] in
/-- Under `IsAbsorbingTransition`, any state that reaches absorption in $m$ steps also reaches
absorption in $m + r$ steps by remaining in the terminal absorbing state. -/
theorem ReachesAbsorbingIn.add_right {P : PointState T → A → PMF (PointState T)}
    (hAbs : IsAbsorbingTransition P) {d : PointState T → A} {s₀ : PointState T} {m : ℕ}
    (hm : ReachesAbsorbingIn P d s₀ m) (r : ℕ) :
    ReachesAbsorbingIn P d s₀ (m + r) := by
  rw [reachesAbsorbingIn_iff] at hm ⊢
  obtain ⟨path, h0, hlast, hstep⟩ := hm
  refine ⟨fun j ↦ if h : j.1 ≤ m then path ⟨j.1, Nat.lt_succ_of_le h⟩ else path (Fin.last m),
    by simp [h0], ?_, ?_⟩
  · simp only [Fin.last]
    split_ifs with h
    · have hr0 : r = 0 := by omega
      subst hr0
      exact hlast
    · exact hlast
  · intro i
    by_cases hi : i.1 < m
    · have hi1 : i.1 + 1 ≤ m := hi
      have hi0 : i.1 ≤ m := Nat.le_of_lt hi
      simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
      exact hstep ⟨i.1, hi⟩
    · have hnot1 : ¬ i.1 + 1 ≤ m := by omega
      have hsrc :
          (if h : i.1 ≤ m then path ⟨i.1, Nat.lt_succ_of_le h⟩ else path (Fin.last m)) =
            path (Fin.last m) := by
        split_ifs with h
        · exact congrArg path (Fin.ext (by dsimp [Fin.last]; omega))
        · rfl
      have hdst :
          (if h : i.1 + 1 ≤ m then path ⟨i.1 + 1, Nat.lt_succ_of_le h⟩ else path (Fin.last m)) =
            path (Fin.last m) := dite_eq_right_iff.mpr fun h ↦ absurd h hnot1
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [hsrc, hdst]
      rw [PointState.isAbsorbing_iff] at hlast
      rcases hlast with hwin | hlose
      · rw [hwin, hAbs.win_apply_win]
        exact one_ne_zero
      · rw [hlose, hAbs.lose_apply_lose]
        exact one_ne_zero

/-- Loop-splicing reduction: any finite positive-probability path from $s_0$ to an absorbing state
can be shortened to at most $|T|$ steps by truncating at the first absorbing visit and splicing out
any repeated transient state. -/
theorem exists_reachesAbsorbingIn_le_card {P : PointState T → A → PMF (PointState T)}
    {d : PointState T → A} {s₀ : PointState T} {k : ℕ}
    (hk : ReachesAbsorbingIn P d s₀ k) :
    ∃ m ≤ Fintype.card T, ReachesAbsorbingIn P d s₀ m := by
  classical
  have hex : ∃ n : ℕ, ReachesAbsorbingIn P d s₀ n := ⟨k, hk⟩
  let m := Nat.find hex
  have hm : ReachesAbsorbingIn P d s₀ m := Nat.find_spec hex
  refine ⟨m, ?_, hm⟩
  by_contra hgt
  push Not at hgt
  rw [reachesAbsorbingIn_iff] at hm
  obtain ⟨path, h0, hlast, hstep⟩ := hm
  have hall_trans : ∀ j : Fin (Fintype.card T + 1),
      ∃ t : T, path ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩ = .transient t := by
    intro j
    have hj_le : j.1 ≤ Fintype.card T := Nat.le_of_lt_succ j.2
    by_cases habs : (path ⟨j.1, by omega⟩).IsAbsorbing
    · exfalso
      have hj_reach : ReachesAbsorbingIn P d s₀ j.1 := by
        rw [reachesAbsorbingIn_iff]
        refine ⟨fun u ↦ path ⟨u.1, lt_trans u.2 (by omega)⟩, h0, habs, fun u ↦ ?_⟩
        exact hstep ⟨u.1, lt_trans u.2 (lt_of_le_of_lt hj_le hgt)⟩
      exact Nat.find_min hex (lt_of_le_of_lt hj_le hgt) hj_reach
    · exact PointState.isTransient_iff.mp
        (PointState.isTransient_iff_not_isAbsorbing.mpr habs)
  let visit : Fin (Fintype.card T + 1) → T := fun j ↦ (hall_trans j).choose
  have hvisit : ∀ j : Fin (Fintype.card T + 1),
      path ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩ = .transient (visit j) :=
    fun j ↦ (hall_trans j).choose_spec
  have hlt_card : Fintype.card T < Fintype.card (Fin (Fintype.card T + 1)) := by simp
  obtain ⟨j₁, j₂, hne, heq_visit⟩ := Fintype.exists_ne_map_eq_of_card_lt visit hlt_card
  wlog hjlt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm heq_visit.symm (lt_of_le_of_ne (not_lt.mp hjlt) hne.symm)
  have hj₁_le : j₁.1 ≤ Fintype.card T := Nat.le_of_lt_succ j₁.2
  have hj₂_le : j₂.1 ≤ Fintype.card T := Nat.le_of_lt_succ j₂.2
  have hj₁_lt_j₂ : j₁.1 < j₂.1 := hjlt
  have hpath_eq : path ⟨j₁.1, by omega⟩ = path ⟨j₂.1, by omega⟩ := by
    rw [hvisit j₁, hvisit j₂, heq_visit]
  let m' := m - (j₂.1 - j₁.1)
  have hm'_lt : m' < m := by omega
  have hm'_reach : ReachesAbsorbingIn P d s₀ m' := by
    rw [reachesAbsorbingIn_iff]
    refine ⟨fun u ↦ if u.1 ≤ j₁.1 then path ⟨u.1, by omega⟩
      else path ⟨u.1 + (j₂.1 - j₁.1), lt_of_lt_of_le (by have := u.2; omega) le_rfl⟩,
      ?_, ?_, ?_⟩
    · simp [h0]
    · have hnot : ¬ m' ≤ j₁.1 := by omega
      simp only [Fin.last, hnot, ↓reduceIte]
      convert hlast using 2
      exact Fin.ext (by dsimp; omega)
    · intro u
      have hu_lt_m' : u.1 < m' := u.2
      by_cases hu : u.1 < j₁.1
      · have hu0 : u.1 ≤ j₁.1 := Nat.le_of_lt hu
        have hu1 : u.1 + 1 ≤ j₁.1 := hu
        simp only [Fin.val_castSucc, Fin.val_succ, hu0, hu1, ↓reduceIte]
        exact hstep ⟨u.1, by omega⟩
      · by_cases hu_eq : u.1 = j₁.1
        · have hu0 : u.1 ≤ j₁.1 := le_of_eq hu_eq
          have hu1 : ¬ u.1 + 1 ≤ j₁.1 := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hu0, hu1, ↓reduceIte]
          have h1 : (⟨u.1, by omega⟩ : Fin (m + 1)) = ⟨j₁.1, by omega⟩ := Fin.ext hu_eq
          have h2 : (⟨u.1 + 1 + (j₂.1 - j₁.1), by omega⟩ : Fin (m + 1)) =
              ⟨j₂.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1, hpath_eq, h2]
          exact hstep ⟨j₂.1, by omega⟩
        · have hu0 : ¬ u.1 ≤ j₁.1 := by omega
          have hu1 : ¬ u.1 + 1 ≤ j₁.1 := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hu0, hu1, ↓reduceIte]
          have hsh : (⟨u.1 + 1 + (j₂.1 - j₁.1), by omega⟩ : Fin (m + 1)) =
              ⟨u.1 + (j₂.1 - j₁.1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hsh]
          exact hstep ⟨u.1 + (j₂.1 - j₁.1), by omega⟩
  exact Nat.find_min hex hm'_lt hm'_reach

/-- Under `IsAbsorbingTransition`, reachability of absorption in some finite number of steps implies
reachability in exactly `Fintype.card T` steps. -/
theorem reachesAbsorbingIn_card_of_reachesAbsorbingIn
    {P : PointState T → A → PMF (PointState T)} (hAbs : IsAbsorbingTransition P)
    {d : PointState T → A} {s₀ : PointState T} {k : ℕ}
    (hk : ReachesAbsorbingIn P d s₀ k) :
    ReachesAbsorbingIn P d s₀ (Fintype.card T) := by
  obtain ⟨m, hm_le, hm⟩ := exists_reachesAbsorbingIn_le_card hk
  have heq : m + (Fintype.card T - m) = Fintype.card T := Nat.add_sub_of_le hm_le
  exact heq ▸ hm.add_right hAbs (Fintype.card T - m)

/-- Worst-case $k$-step transient survival mass envelope over all permissible action sequences. -/
def maxTransientMass (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) : ℕ → PointState T → ℝ
  | 0, .transient _ => 1
  | 0, .win => 0
  | 0, .lose => 0
  | k + 1, .transient t =>
    (A_s (.transient t)).sup' (hA (.transient t)) fun a ↦
      ∑ t' : T, (P (.transient t) a (.transient t')).toReal *
        maxTransientMass P A_s hA k (.transient t')
  | _ + 1, .win => 0
  | _ + 1, .lose => 0

/-- Definitional unfolding of `maxTransientMass`. -/
lemma maxTransientMass_def (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (k : ℕ) (s : PointState T) :
    maxTransientMass P A_s hA k s =
      match k, s with
      | 0, .transient _ => 1
      | 0, .win => 0
      | 0, .lose => 0
      | k' + 1, .transient t =>
        (A_s (.transient t)).sup' (hA (.transient t)) fun a ↦
          ∑ t' : T, (P (.transient t) a (.transient t')).toReal *
            maxTransientMass P A_s hA k' (.transient t')
      | _ + 1, .win => 0
      | _ + 1, .lose => 0 := by cases k <;> cases s <;> rfl

/-- Zero-step transient survival mass at a transient state equals `1`. -/
@[simp, grind =]
lemma maxTransientMass_zero_transient (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (t : T) :
    maxTransientMass P A_s hA 0 (.transient t) = 1 := (rfl)

/-- Transient survival mass at `win` vanishes for every step count $k$. -/
@[simp, grind =]
lemma maxTransientMass_win (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (k : ℕ) :
    maxTransientMass P A_s hA k .win = 0 := by cases k <;> rfl

/-- Transient survival mass at `lose` vanishes for every step count $k$. -/
@[simp, grind =]
lemma maxTransientMass_lose (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (k : ℕ) :
    maxTransientMass P A_s hA k .lose = 0 := by cases k <;> rfl

/-- Recursive evaluation of `maxTransientMass` at step $k + 1$ on a transient state. -/
@[simp, grind =]
lemma maxTransientMass_succ_transient (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (k : ℕ) (t : T) :
    maxTransientMass P A_s hA (k + 1) (.transient t) =
      (A_s (.transient t)).sup' (hA (.transient t)) fun a ↦
        ∑ t' : T, (P (.transient t) a (.transient t')).toReal *
          maxTransientMass P A_s hA k (.transient t') := (rfl)

/-- Every value of `maxTransientMass` is nonnegative. -/
theorem maxTransientMass_nonneg (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (k : ℕ) (s : PointState T) :
    0 ≤ maxTransientMass P A_s hA k s := by
  induction k generalizing s with
  | zero => cases s <;> simp
  | succ k ih =>
    cases s with
    | transient t =>
      obtain ⟨a, ha⟩ := hA (.transient t)
      exact le_trans (Finset.sum_nonneg fun t' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (ih (.transient t')))
        (Finset.le_sup' (fun b ↦ ∑ t' : T, (P (.transient t) b (.transient t')).toReal *
          maxTransientMass P A_s hA k (.transient t')) ha)
    | win => simp
    | lose => simp

/-- Transient transition probability sum equals `1` minus the immediate `win` and `lose` masses. -/
theorem sum_transient_toReal_eq_one_sub (P : PointState T → A → PMF (PointState T))
    (s : PointState T) (a : A) :
    ∑ t' : T, (P s a (.transient t')).toReal =
      1 - (P s a .win).toReal - (P s a .lose).toReal := by
  have hsum := PMF.sum_toReal_eq_one (P s a)
  rw [sum_pointState] at hsum; linarith

/-- Transient transition probability sum from any state-action pair is at most `1`. -/
theorem sum_transient_toReal_le_one (P : PointState T → A → PMF (PointState T))
    (s : PointState T) (a : A) : ∑ t' : T, (P s a (.transient t')).toReal ≤ 1 := by
  rw [sum_transient_toReal_eq_one_sub]
  have hw : 0 ≤ (P s a .win).toReal := ENNReal.toReal_nonneg
  have hl : 0 ≤ (P s a .lose).toReal := ENNReal.toReal_nonneg
  linarith

/-- Every value of `maxTransientMass` is bounded above by `1`. -/
theorem maxTransientMass_le_one (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (k : ℕ) (s : PointState T) :
    maxTransientMass P A_s hA k s ≤ 1 := by
  induction k generalizing s with
  | zero => cases s <;> simp
  | succ k ih =>
    cases s with
    | transient t =>
      refine Finset.sup'_le (hA (.transient t)) _ fun a _ ↦ ?_
      exact (Finset.sum_le_sum fun t' _ ↦
        mul_le_mul_of_nonneg_left (ih (.transient t')) ENNReal.toReal_nonneg).trans
        (by simpa using sum_transient_toReal_le_one P (.transient t) a)
    | win => simp
    | lose => simp

/-- `maxTransientMass` is antitone in the step horizon $k$. -/
theorem maxTransientMass_antitone (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (s : PointState T) :
    Antitone (fun k ↦ maxTransientMass P A_s hA k s) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  induction k generalizing s with
  | zero =>
    cases s with
    | transient t => simpa using maxTransientMass_le_one P A_s hA 1 (.transient t)
    | win => simp
    | lose => simp
  | succ k ih =>
    cases s with
    | transient t =>
      refine Finset.sup'_le (hA (.transient t)) _ fun a ha ↦ le_trans
        (Finset.sum_le_sum fun t' _ ↦
          mul_le_mul_of_nonneg_left (ih (.transient t')) ENNReal.toReal_nonneg)
        (Finset.le_sup' (fun b ↦ ∑ t' : T, (P (.transient t) b (.transient t')).toReal *
          maxTransientMass P A_s hA k (.transient t')) ha)
    | win => simp
    | lose => simp

/-- Key finite-horizon exit theorem: in any finite `IsAbsorbingMDP`, the worst-case
`Fintype.card T`-step transient survival envelope from every transient state is `< 1`. -/
theorem maxTransientMass_card_lt_one {P : PointState T → A → PMF (PointState T)}
    {A_s : PointState T → Finset A} (hMDP : IsAbsorbingMDP P A_s) (t₀ : T) :
    maxTransientMass P A_s hMDP.permissible_nonempty (Fintype.card T) (.transient t₀) < 1 := by
  classical
  let hA := hMDP.permissible_nonempty
  let N := Fintype.card T
  refine lt_of_le_of_ne (maxTransientMass_le_one P A_s hA N (.transient t₀)) fun heq1 ↦ ?_
  have hex_act : ∀ (k : ℕ) (t : T), ∃ a ∈ A_s (.transient t),
      ∑ t' : T, (P (.transient t) a (.transient t')).toReal *
        maxTransientMass P A_s hA k (.transient t') =
      maxTransientMass P A_s hA (k + 1) (.transient t) := fun k t ↦ by
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' (hA (.transient t))
      fun b ↦ ∑ t' : T, (P (.transient t) b (.transient t')).toReal *
        maxTransientMass P A_s hA k (.transient t')
    exact ⟨a, ha, hsup.symm⟩
  let act (k : ℕ) (t : T) : A := (hex_act (N - 1 - k) t).choose
  have hact_mem (k : ℕ) (t : T) : act k t ∈ A_s (.transient t) :=
    (hex_act (N - 1 - k) t).choose_spec.1
  have hact_eq (k : ℕ) (hk : k < N) (t : T) :
      ∑ t' : T, (P (.transient t) (act k t) (.transient t')).toReal *
        maxTransientMass P A_s hA (N - 1 - k) (.transient t') =
      maxTransientMass P A_s hA (N - k) (.transient t) := by
    have hsub : N - 1 - k + 1 = N - k := by omega
    exact hsub ▸ (hex_act (N - 1 - k) t).choose_spec.2
  let R : ℕ → Finset T := Nat.rec {t₀} fun k Rk ↦
    Finset.univ.filter fun t' ↦ ∃ t ∈ Rk, P (.transient t) (act k t) (.transient t') ≠ 0
  have hR_one : ∀ k ≤ N, ∀ t ∈ R k, maxTransientMass P A_s hA (N - k) (.transient t) = 1 := by
    intro k hk
    induction k with
    | zero => intro t ht; simpa [Finset.mem_singleton.mp ht] using heq1
    | succ k ih =>
      intro t' ht'
      have hk_lt : k < N := by omega
      obtain ⟨t, ht, hpos_ne⟩ : ∃ t ∈ R k, P (.transient t) (act k t) (.transient t') ≠ 0 := by
        simpa [R] using ht'
      have hsum_eq1 := (hact_eq k hk_lt t).trans (ih (by omega) t ht)
      by_contra hne1
      have hsub_eq : N - (k + 1) = N - 1 - k := by omega
      rw [hsub_eq] at hne1
      have hlt1 := lt_of_le_of_ne (maxTransientMass_le_one P A_s hA _ _) hne1
      have hpos_real := ENNReal.toReal_pos hpos_ne ((P (.transient t) (act k t)).apply_ne_top _)
      have hstrict := Finset.sum_lt_sum (fun u _ ↦ mul_le_mul_of_nonneg_left
        (maxTransientMass_le_one P A_s hA (N - 1 - k) (.transient u))
        (ENNReal.toReal_nonneg : 0 ≤ (P (.transient t) (act k t) (.transient u)).toReal))
        ⟨t', Finset.mem_univ t', mul_lt_mul_of_pos_left hlt1 hpos_real⟩
      have hle_sum : ∑ u : T, (P (.transient t) (act k t) (.transient u)).toReal * 1 ≤ 1 := by
        simpa using sum_transient_toReal_le_one P (.transient t) (act k t)
      linarith
  have hR_closed : ∀ k < N, ∀ t ∈ R k,
      P (.transient t) (act k t) .win = 0 ∧ P (.transient t) (act k t) .lose = 0 := by
    intro k hk t ht
    have hsum_eq1 := (hact_eq k hk t).trans (hR_one k (Nat.le_of_lt hk) t ht)
    have htrans_ge1 : 1 ≤ ∑ u : T, (P (.transient t) (act k t) (.transient u)).toReal := by
      simpa using hsum_eq1.symm.trans_le (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
        (maxTransientMass_le_one P A_s hA _ _) ENNReal.toReal_nonneg)
    have hsub := sum_transient_toReal_eq_one_sub P (.transient t) (act k t)
    have hw0 : 0 ≤ (P (.transient t) (act k t) .win).toReal := ENNReal.toReal_nonneg
    have hl0 : 0 ≤ (P (.transient t) (act k t) .lose).toReal := ENNReal.toReal_nonneg
    exact ⟨(ENNReal.toReal_eq_zero_iff _).mp (by linarith) |>.resolve_right
        ((P (.transient t) (act k t)).apply_ne_top _),
      (ENNReal.toReal_eq_zero_iff _).mp (by linarith) |>.resolve_right
        ((P (.transient t) (act k t)).apply_ne_top _)⟩
  let U (m : ℕ) : Finset T := (Finset.range (m + 1)).biUnion R
  have hex_stab : ∃ m < N, U (m + 1) ⊆ U m := by
    by_contra hnostab
    push Not at hnostab
    have hcard_lb : ∀ m ≤ N, m + 1 ≤ (U m).card := fun m hm ↦ by
      induction m with
      | zero => simp [U, R]
      | succ m ihm =>
        obtain ⟨x, hx_in, hx_out⟩ := Finset.not_subset.mp (hnostab m (by omega))
        have hsub_u : U m ⊆ U (m + 1) := fun y hy ↦ by
          simp only [U, Finset.mem_biUnion, Finset.mem_range] at hy ⊢
          obtain ⟨j, hj, hyj⟩ := hy; exact ⟨j, by omega, hyj⟩
        have hlt_c := Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub_u |>.mpr
          ⟨x, hx_in, hx_out⟩)
        have hprev := ihm (by omega)
        omega
    have := hcard_lb N le_rfl
    have := Finset.card_le_univ (U N)
    omega
  obtain ⟨m, hm_lt, hstab⟩ := hex_stab
  have hmem_ex : ∀ t ∈ U m, ∃ j : ℕ, j ≤ m ∧ t ∈ R j := fun t ht ↦ by
    simp only [U, Finset.mem_biUnion, Finset.mem_range] at ht
    obtain ⟨j, hj, htj⟩ := ht; exact ⟨j, by omega, htj⟩
  let d_trap : PointState T → A := fun s ↦ match s with
    | .transient t => if ht : t ∈ U m then act (hmem_ex t ht).choose t
        else (hA (.transient t)).choose
    | .win => (hA .win).choose
    | .lose => (hA .lose).choose
  have hd_perm : IsPermissibleDetPolicy A_s d_trap := isPermissibleDetPolicy_iff.mpr fun s ↦ by
    cases s with
    | transient t =>
      simp only [d_trap]; split_ifs with ht
      · exact hact_mem _ t
      · exact (hA (.transient t)).choose_spec
    | win => exact (hA .win).choose_spec
    | lose => exact (hA .lose).choose_spec
  obtain ⟨k_abs, hk_abs⟩ := hMDP.reachesAbsorbing hd_perm t₀
  obtain ⟨path, hpath0, hpath_last, hpath_step⟩ := reachesAbsorbingIn_iff.mp hk_abs
  have hpath_in_U : ∀ r : Fin (k_abs + 1), ∃ t ∈ U m, path r = .transient t := fun r ↦ by
    induction r using Fin.induction with
    | zero =>
      refine ⟨t₀, ?_, hpath0⟩
      simp only [U, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨0, by omega, by simp [R]⟩
    | succ r ihr =>
      obtain ⟨t, htU, hrt⟩ := ihr
      have hstep_ne := hpath_step r
      let j := (hmem_ex t htU).choose
      have hj_spec : j ≤ m ∧ t ∈ R j := (hmem_ex t htU).choose_spec
      have hd_eq : d_trap (.transient t) = act j t := by simp only [d_trap, htU, ↓reduceDIte, j]
      rw [hrt, hd_eq] at hstep_ne
      have hclosed := hR_closed j (lt_of_le_of_lt hj_spec.1 hm_lt) t hj_spec.2
      rcases hnext : path r.succ with t' | _ | _
      · refine ⟨t', hstab ?_, rfl⟩
        rw [hnext] at hstep_ne
        have ht'_mem : t' ∈ R (j + 1) := by
          change t' ∈ Finset.univ.filter
            (fun u ↦ ∃ t ∈ R j, P (.transient t) (act j t) (.transient u) ≠ 0)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ t', t, hj_spec.2, hstep_ne⟩
        exact Finset.mem_biUnion.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), ht'_mem⟩
      · rw [hnext] at hstep_ne; exact absurd hclosed.1 hstep_ne
      · rw [hnext] at hstep_ne; exact absurd hclosed.2 hstep_ne
  obtain ⟨t_end, _, hend⟩ := hpath_in_U (Fin.last k_abs)
  exact PointState.isAbsorbing_transient t_end (hend ▸ hpath_last)

end CycleElimination

/-! ### Undiscounted Bellman Contractions, Value Functions, and Optimal Policies -/

section BellmanContractionAndValues

variable {T A : Type*} [Fintype T]

private def extendZero {S : Type*} (u : S → ℝ) : PointState S → ℝ
  | .transient t => u t
  | .win => 0
  | .lose => 0

private def restrictTransient {S : Type*} (V : PointState S → ℝ) : S → ℝ :=
  fun t ↦ V (.transient t)

private lemma isZeroAtAbsorbing_extendZero {S : Type*} (u : S → ℝ) :
    IsZeroAtAbsorbing (extendZero u) :=
  isZeroAtAbsorbing_iff.mpr ⟨rfl, rfl⟩

private lemma extendZero_restrictTransient {S : Type*} {V : PointState S → ℝ}
    (hV : IsZeroAtAbsorbing V) : extendZero (restrictTransient V) = V := by
  ext s; cases s with
  | transient _ => rfl
  | win => exact hV.win_eq.symm
  | lose => exact hV.lose_eq.symm

private lemma norm_extendZero_sub_eq (u w : T → ℝ) :
    ‖extendZero u - extendZero w‖ = ‖u - w‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (u - w))).mpr fun s ↦ ?_
    cases s with
    | transient t => simpa [extendZero] using norm_le_pi_norm (u - w) t
    | win => simp [extendZero]
    | lose => simp [extendZero]
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (extendZero u - extendZero w))).mpr fun t ↦ ?_
    simpa [extendZero] using norm_le_pi_norm (extendZero u - extendZero w) (.transient t)

/-- Iterates of `mrpBellmanOp` preserve `IsZeroAtAbsorbing`. -/
theorem isZeroAtAbsorbing_iterate_mrpBellmanOp [Fintype A]
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P)
    (f : PointState T → PMF A) {V : PointState T → ℝ} (hV : IsZeroAtAbsorbing V) (k : ℕ) :
    IsZeroAtAbsorbing ((mrpBellmanOp P f)^[k] V) := by
  induction k with
  | zero => exact hV
  | succ k ih => rw [Function.iterate_succ_apply']; exact isZeroAtAbsorbing_mrpBellmanOp hP f ih

/-- Iterates of `mdpBellmanOp` preserve `IsZeroAtAbsorbing`. -/
theorem isZeroAtAbsorbing_iterate_mdpBellmanOp
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P)
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty)
    {V : PointState T → ℝ} (hV : IsZeroAtAbsorbing V) (k : ℕ) :
    IsZeroAtAbsorbing ((mdpBellmanOp P A_s hA)^[k] V) := by
  induction k with
  | zero => exact hV
  | succ k ih =>
    rw [Function.iterate_succ_apply']; exact isZeroAtAbsorbing_mdpBellmanOp hP A_s hA ih

private lemma abs_iterate_sub_le_maxTransientMass
    {P : PointState T → A → PMF (PointState T)} {A_s : PointState T → Finset A}
    (hA : ∀ s, (A_s s).Nonempty) {G : (PointState T → ℝ) → (PointState T → ℝ)}
    (hGZ : ∀ {V}, IsZeroAtAbsorbing V → IsZeroAtAbsorbing (G V))
    (hGstep : ∀ {W₁ W₂}, IsZeroAtAbsorbing W₁ → IsZeroAtAbsorbing W₂ → ∀ t,
      |G W₁ (.transient t) - G W₂ (.transient t)| ≤
        (A_s (.transient t)).sup' (hA (.transient t)) fun a ↦
          ∑ t' : T, (P (.transient t) a (.transient t')).toReal *
            |W₁ (.transient t') - W₂ (.transient t')|)
    {V₁ V₂ : PointState T → ℝ} (hV₁ : IsZeroAtAbsorbing V₁) (hV₂ : IsZeroAtAbsorbing V₂)
    (k : ℕ) (s : PointState T) :
    |G^[k] V₁ s - G^[k] V₂ s| ≤ maxTransientMass P A_s hA k s * ‖V₁ - V₂‖ := by
  have hGZ_iter : ∀ {V}, IsZeroAtAbsorbing V → ∀ m, IsZeroAtAbsorbing (G^[m] V) := fun hV m ↦ by
    induction m with
    | zero => exact hV
    | succ m ih => rw [Function.iterate_succ_apply']; exact hGZ ih
  induction k generalizing s with
  | zero =>
    cases s with
    | transient t =>
      simp only [Function.iterate_zero, id_eq, maxTransientMass_zero_transient, one_mul]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (V₁ - V₂) (.transient t)
    | win => simp [hV₁.win_eq, hV₂.win_eq]
    | lose => simp [hV₁.lose_eq, hV₂.lose_eq]
  | succ k ih =>
    have hZ₁' := hGZ_iter hV₁ (k + 1)
    have hZ₂' := hGZ_iter hV₂ (k + 1)
    cases s with
    | transient t =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        maxTransientMass_succ_transient]
      refine (hGstep (hGZ_iter hV₁ k) (hGZ_iter hV₂ k) t).trans ?_
      refine Finset.sup'_le (hA (.transient t)) _ fun a ha ↦ ?_
      calc
        ∑ t' : T, (P (.transient t) a (.transient t')).toReal *
            |G^[k] V₁ (.transient t') - G^[k] V₂ (.transient t')| ≤
          ∑ t' : T, (P (.transient t) a (.transient t')).toReal *
            (maxTransientMass P A_s hA k (.transient t') * ‖V₁ - V₂‖) :=
          Finset.sum_le_sum fun t' _ ↦
            mul_le_mul_of_nonneg_left (ih (.transient t')) ENNReal.toReal_nonneg
        _ = (∑ t' : T, (P (.transient t) a (.transient t')).toReal *
              maxTransientMass P A_s hA k (.transient t')) * ‖V₁ - V₂‖ := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]
        _ ≤ ((A_s (.transient t)).sup' (hA (.transient t)) fun b ↦
              ∑ t' : T, (P (.transient t) b (.transient t')).toReal *
                maxTransientMass P A_s hA k (.transient t')) * ‖V₁ - V₂‖ :=
          mul_le_mul_of_nonneg_right (Finset.le_sup'
            (fun b ↦ ∑ t' : T, (P (.transient t) b (.transient t')).toReal *
              maxTransientMass P A_s hA k (.transient t')) ha) (norm_nonneg _)
    | win => rw [hZ₁'.win_eq, hZ₂'.win_eq]; simp
    | lose => rw [hZ₁'.lose_eq, hZ₂'.lose_eq]; simp

/-- Pointwise multi-step Lipschitz bound for `mrpBellmanOp` controlled by `maxTransientMass`. -/
theorem abs_iterate_mrpBellmanOp_sub_le [Fintype A]
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P)
    {A_s : PointState T → Finset A} (hA : ∀ s, (A_s s).Nonempty)
    {f : PointState T → PMF A} (hf : IsPermissibleIntentionDist A_s f)
    {V₁ V₂ : PointState T → ℝ} (hV₁ : IsZeroAtAbsorbing V₁) (hV₂ : IsZeroAtAbsorbing V₂)
    (k : ℕ) (s : PointState T) :
    |(mrpBellmanOp P f)^[k] V₁ s - (mrpBellmanOp P f)^[k] V₂ s| ≤
      maxTransientMass P A_s hA k s * ‖V₁ - V₂‖ := by
  refine abs_iterate_sub_le_maxTransientMass hA
    (fun hV ↦ isZeroAtAbsorbing_mrpBellmanOp hP f hV) (fun {W₁ W₂} hW₁ hW₂ t ↦ ?_) hV₁ hV₂ k s
  let S_sup := (A_s (.transient t)).sup' (hA (.transient t)) fun a ↦
    ∑ t' : T, (P (.transient t) a (.transient t')).toReal *
      |W₁ (.transient t') - W₂ (.transient t')|
  rw [mrpBellmanOp_eq_sum_permissible P hf W₁, mrpBellmanOp_eq_sum_permissible P hf W₂,
    ← Finset.sum_sub_distrib]
  calc
    |∑ a ∈ A_s (.transient t),
        ((f (.transient t) a).toReal * actionBellmanVal P W₁ (.transient t) a -
          (f (.transient t) a).toReal * actionBellmanVal P W₂ (.transient t) a)| ≤
      ∑ a ∈ A_s (.transient t), (f (.transient t) a).toReal * S_sup := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left ((abs_actionBellmanVal_transient_sub_le P hW₁ hW₂ t a).trans
        (Finset.le_sup' (fun b ↦ ∑ t' : T, (P (.transient t) b (.transient t')).toReal *
          |W₁ (.transient t') - W₂ (.transient t')|) ha)) ENNReal.toReal_nonneg
    _ = S_sup := by rw [← Finset.sum_mul, sum_toReal_permissible_eq_one hf (.transient t), one_mul]

/-- Pointwise multi-step Lipschitz bound for `mdpBellmanOp` controlled by `maxTransientMass`. -/
theorem abs_iterate_mdpBellmanOp_sub_le
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P)
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty)
    {V₁ V₂ : PointState T → ℝ} (hV₁ : IsZeroAtAbsorbing V₁) (hV₂ : IsZeroAtAbsorbing V₂)
    (k : ℕ) (s : PointState T) :
    |(mdpBellmanOp P A_s hA)^[k] V₁ s - (mdpBellmanOp P A_s hA)^[k] V₂ s| ≤
      maxTransientMass P A_s hA k s * ‖V₁ - V₂‖ := by
  refine abs_iterate_sub_le_maxTransientMass hA
    (fun hV ↦ isZeroAtAbsorbing_mdpBellmanOp hP A_s hA hV) (fun {W₁ W₂} hW₁ hW₂ t ↦ ?_) hV₁ hV₂ k s
  have hhalf : ∀ {U₁ U₂ : PointState T → ℝ}, IsZeroAtAbsorbing U₁ → IsZeroAtAbsorbing U₂ →
      mdpBellmanOp P A_s hA U₁ (.transient t) - mdpBellmanOp P A_s hA U₂ (.transient t) ≤
        (A_s (.transient t)).sup' (hA (.transient t)) fun a ↦
          ∑ t' : T, (P (.transient t) a (.transient t')).toReal *
            |U₁ (.transient t') - U₂ (.transient t')| := fun {U₁ U₂} hU₁ hU₂ ↦ by
    obtain ⟨a₁, ha₁, heq₁⟩ :=
      exists_mem_actionBellmanVal_eq_mdpBellmanOp P A_s hA U₁ (.transient t)
    have hle₂ := actionBellmanVal_le_mdpBellmanOp P A_s hA U₂ ha₁
    exact (sub_le_sub heq₁.symm.le hle₂).trans ((le_abs_self _).trans
      ((abs_actionBellmanVal_transient_sub_le P hU₁ hU₂ t a₁).trans
        (Finset.le_sup' (fun b ↦ ∑ t' : T, (P (.transient t) b (.transient t')).toReal *
          |U₁ (.transient t') - U₂ (.transient t')|) ha₁)))
  refine abs_le.mpr ⟨?_, hhalf hW₁ hW₂⟩
  have hrev := hhalf hW₂ hW₁
  simp_rw [abs_sub_comm (W₂ _) (W₁ _)] at hrev
  linarith

/-- Uniform contraction factor $\rho \in [0, 1)$ over all transient states at horizon
$N = \max(|T|, 1)$ for an `IsAbsorbingMDP`. -/
def absorbingContractionFactor {P : PointState T → A → PMF (PointState T)}
    {A_s : PointState T → Finset A} (hMDP : IsAbsorbingMDP P A_s) : ℝ :=
  if hT : (Finset.univ : Finset T).Nonempty then
    Finset.univ.sup' hT fun t ↦
      maxTransientMass P A_s hMDP.permissible_nonempty (max (Fintype.card T) 1) (.transient t)
  else 0

/-- Definitional unfolding of `absorbingContractionFactor`. -/
lemma absorbingContractionFactor_def {P : PointState T → A → PMF (PointState T)}
    {A_s : PointState T → Finset A} (hMDP : IsAbsorbingMDP P A_s) :
    absorbingContractionFactor hMDP =
      if hT : (Finset.univ : Finset T).Nonempty then
        Finset.univ.sup' hT fun t ↦
          maxTransientMass P A_s hMDP.permissible_nonempty (max (Fintype.card T) 1) (.transient t)
      else 0 := (rfl)

/-- `absorbingContractionFactor` lies in $[0, 1)$ for every finite `IsAbsorbingMDP`. -/
theorem absorbingContractionFactor_bounds {P : PointState T → A → PMF (PointState T)}
    {A_s : PointState T → Finset A} (hMDP : IsAbsorbingMDP P A_s) :
    0 ≤ absorbingContractionFactor hMDP ∧ absorbingContractionFactor hMDP < 1 := by
  rw [absorbingContractionFactor_def]
  split_ifs with hT
  · have ⟨t₀, ht₀⟩ := hT
    refine ⟨?_, ?_⟩
    · exact le_trans
        (maxTransientMass_nonneg P A_s hMDP.permissible_nonempty
          (max (Fintype.card T) 1) (.transient t₀))
        (Finset.le_sup'
          (fun t ↦ maxTransientMass P A_s hMDP.permissible_nonempty
            (max (Fintype.card T) 1) (.transient t)) ht₀)
    · refine (Finset.sup'_lt_iff hT).mpr fun t _ ↦ ?_
      exact lt_of_le_of_lt
        (maxTransientMass_antitone P A_s hMDP.permissible_nonempty (.transient t)
          (Nat.le_max_left _ _))
        (maxTransientMass_card_lt_one hMDP t)
  · exact ⟨le_rfl, zero_lt_one⟩

/-- At horizon $\max(|T|, 1)$, `maxTransientMass` at every state is bounded by
`absorbingContractionFactor hMDP`. -/
theorem maxTransientMass_le_absorbingContractionFactor
    {P : PointState T → A → PMF (PointState T)} {A_s : PointState T → Finset A}
    (hMDP : IsAbsorbingMDP P A_s) (s : PointState T) :
    maxTransientMass P A_s hMDP.permissible_nonempty (max (Fintype.card T) 1) s ≤
      absorbingContractionFactor hMDP := by
  cases s with
  | transient t =>
    rw [absorbingContractionFactor_def]
    split_ifs with hT
    · exact Finset.le_sup'
        (fun u ↦ maxTransientMass P A_s hMDP.permissible_nonempty
          (max (Fintype.card T) 1) (.transient u))
        (Finset.mem_univ t)
    · exact absurd ⟨t, Finset.mem_univ t⟩ hT
  | win => simpa using (absorbingContractionFactor_bounds hMDP).1
  | lose => simpa using (absorbingContractionFactor_bounds hMDP).1

private theorem existsUnique_fixedPoint_of_maxTransientMass_bound
    {P : PointState T → A → PMF (PointState T)} {A_s : PointState T → Finset A}
    (hMDP : IsAbsorbingMDP P A_s) {G : (PointState T → ℝ) → (PointState T → ℝ)}
    (hGZ : ∀ {V}, IsZeroAtAbsorbing V → IsZeroAtAbsorbing (G V))
    (hGlip : ∀ {V₁ V₂}, IsZeroAtAbsorbing V₁ → IsZeroAtAbsorbing V₂ → ∀ k s,
      |G^[k] V₁ s - G^[k] V₂ s| ≤
        maxTransientMass P A_s hMDP.permissible_nonempty k s * ‖V₁ - V₂‖) :
    ∃ V_star : PointState T → ℝ,
      IsZeroAtAbsorbing V_star ∧ G V_star = V_star ∧
      (∀ V, IsZeroAtAbsorbing V → G V = V → V = V_star) ∧
      (∀ V₀, IsZeroAtAbsorbing V₀ → Tendsto (fun k ↦ G^[k] V₀) atTop (nhds V_star)) := by
  let F : (T → ℝ) → (T → ℝ) := fun u ↦ restrictTransient (G (extendZero u))
  have hGZ_iter : ∀ {V}, IsZeroAtAbsorbing V → ∀ k, IsZeroAtAbsorbing (G^[k] V) := by
    intro V hV k
    induction k with
    | zero => exact hV
    | succ k ih => rw [Function.iterate_succ_apply']; exact hGZ ih
  have hF_iter : ∀ k u, F^[k] u = restrictTransient (G^[k] (extendZero u)) := by
    intro k u
    induction k with
    | zero => rfl
    | succ k ih =>
      have hstep : G (G^[k] (extendZero u)) = G^[k + 1] (extendZero u) :=
        (Function.iterate_succ_apply' G k (extendZero u)).symm
      rw [Function.iterate_succ_apply', ih]
      change restrictTransient (G (extendZero (restrictTransient (G^[k] (extendZero u))))) = _
      rw [extendZero_restrictTransient (hGZ_iter (isZeroAtAbsorbing_extendZero u) k), hstep]
  let N := max (Fintype.card T) 1
  have hN_pos : 1 ≤ N := Nat.le_max_right _ _
  let ρ := absorbingContractionFactor hMDP
  have hρ := absorbingContractionFactor_bounds hMDP
  have hC : ContractingWith (⟨ρ, hρ.1⟩ : ℝ≥0) (F^[N]) := by
    refine ⟨Subtype.mk_lt_mk.mpr hρ.2, LipschitzWith.of_dist_le_mul fun u w ↦ ?_⟩
    change dist (F^[N] u) (F^[N] w) ≤ ρ * dist u w
    rw [dist_eq_norm, dist_eq_norm, hF_iter N u, hF_iter N w]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hρ.1 (norm_nonneg (u - w)))).mpr fun t ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, restrictTransient, restrictTransient]
    calc
      |G^[N] (extendZero u) (.transient t) - G^[N] (extendZero w) (.transient t)| ≤
        maxTransientMass P A_s hMDP.permissible_nonempty N (.transient t) *
          ‖extendZero u - extendZero w‖ :=
        hGlip (isZeroAtAbsorbing_extendZero u) (isZeroAtAbsorbing_extendZero w) N (.transient t)
      _ = maxTransientMass P A_s hMDP.permissible_nonempty N (.transient t) * ‖u - w‖ := by
        rw [norm_extendZero_sub_eq]
      _ ≤ ρ * ‖u - w‖ :=
        mul_le_mul_of_nonneg_right (maxTransientMass_le_absorbingContractionFactor hMDP _)
          (norm_nonneg _)
  have hF1 : ∀ u w : T → ℝ, ‖F u - F w‖ ≤ ‖u - w‖ := by
    intro u w
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg (u - w))).mpr fun t ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have h1 := hGlip (isZeroAtAbsorbing_extendZero u) (isZeroAtAbsorbing_extendZero w)
      1 (.transient t)
    simp only [Function.iterate_one] at h1
    rw [norm_extendZero_sub_eq] at h1
    exact h1.trans (by
      simpa using mul_le_mul_of_nonneg_right
        (maxTransientMass_le_one P A_s hMDP.permissible_nonempty 1 (.transient t))
        (norm_nonneg _))
  let u_star := hC.fixedPoint (F^[N])
  have hFN_fix : F^[N] u_star = u_star := hC.fixedPoint_isFixedPt
  have hF_comm : F^[N] (F u_star) = F u_star := by
    rw [← Function.iterate_succ_apply F N u_star, Function.iterate_succ_apply' F N u_star, hFN_fix]
  have hF_fix : F u_star = u_star := hC.fixedPoint_unique hF_comm
  have hiter_fix : ∀ r : ℕ, F^[r] u_star = u_star := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, hF_fix]
  have hiter_lip : ∀ r : ℕ, ∀ u w : T → ℝ, ‖F^[r] u - F^[r] w‖ ≤ ‖u - w‖ := by
    intro r
    induction r with
    | zero => intro u w; simp
    | succ r ih =>
      intro u w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hF1 _ _).trans (ih u w)
  refine ⟨extendZero u_star, isZeroAtAbsorbing_extendZero u_star, ?_, ?_, ?_⟩
  · rw [← extendZero_restrictTransient (hGZ (isZeroAtAbsorbing_extendZero u_star))]
    exact congrArg extendZero hF_fix
  · intro V hZV hGV
    have hu : F (restrictTransient V) = restrictTransient V := by
      change restrictTransient (G (extendZero (restrictTransient V))) = restrictTransient V
      rw [extendZero_restrictTransient hZV, hGV]
    have huN : F^[N] (restrictTransient V) = restrictTransient V := by
      induction N with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hu]
    rw [← extendZero_restrictTransient hZV, hC.fixedPoint_unique huN]
  · intro V₀ hZV₀
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiv : Tendsto (fun k ↦ k / N) atTop atTop :=
      Nat.tendsto_div_const_atTop (Nat.one_le_iff_ne_zero.mp hN_pos)
    have hsubseq : Tendsto (fun q ↦ ‖(F^[N])^[q] (restrictTransient V₀) - u_star‖)
        atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hC.tendsto_iterate_fixedPoint (restrictTransient V₀))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hsubseq.comp hdiv)
    have hZk := hGZ_iter hZV₀ k
    have hext : G^[k] V₀ = extendZero (F^[k] (restrictTransient V₀)) := by
      rw [hF_iter k, extendZero_restrictTransient hZV₀, extendZero_restrictTransient hZk]
    have hk_decomp : k = k % N + N * (k / N) := (Nat.mod_add_div k N).symm
    rw [hext, norm_extendZero_sub_eq]
    calc
      ‖F^[k] (restrictTransient V₀) - u_star‖ =
          ‖F^[k % N] ((F^[N])^[k / N] (restrictTransient V₀)) - F^[k % N] u_star‖ := by
        rw [hiter_fix (k % N), ← Function.iterate_mul, ← Function.iterate_add_apply, ← hk_decomp]
      _ ≤ ‖(F^[N])^[k / N] (restrictTransient V₀) - u_star‖ := hiter_lip (k % N) _ _

omit [Fintype T] in
private lemma op_le_of_tendsto_iterate {G : (PointState T → ℝ) → (PointState T → ℝ)}
    {V_star W : PointState T → ℝ} (hmono : ∀ ⦃V₁ V₂⦄, V₁ ≤ V₂ → G V₁ ≤ G V₂) (hW : G W ≤ W)
    (htend : Tendsto (fun k ↦ G^[k] W) atTop (nhds V_star)) : V_star ≤ W := by
  have hiter : ∀ k : ℕ, G^[k] W ≤ W := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hmono ih).trans hW
  exact fun s ↦ le_of_tendsto' ((continuous_apply s).tendsto _ |>.comp htend) fun k ↦ hiter k s

omit [Fintype T] in
private lemma le_op_of_tendsto_iterate {G : (PointState T → ℝ) → (PointState T → ℝ)}
    {V_star W : PointState T → ℝ} (hmono : ∀ ⦃V₁ V₂⦄, V₁ ≤ V₂ → G V₁ ≤ G V₂) (hW : W ≤ G W)
    (htend : Tendsto (fun k ↦ G^[k] W) atTop (nhds V_star)) : W ≤ V_star := by
  have hiter : ∀ k : ℕ, W ≤ G^[k] W := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact hW.trans (hmono ih)
  exact fun s ↦ ge_of_tendsto' ((continuous_apply s).tendsto _ |>.comp htend) fun k ↦ hiter k s

/-- Existence and uniqueness of the undiscounted MRP Bellman fixed point vanishing at absorbing
states. -/
theorem existsUnique_mrpBellmanFixedPoint [Fintype A]
    (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) :
    ∃! V : PointState T → ℝ, IsZeroAtAbsorbing V ∧ mrpBellmanOp P f V = V := by
  obtain ⟨V_star, hZ, hfix, huniq, _⟩ := existsUnique_fixedPoint_of_maxTransientMass_bound hMDP
    (fun hV ↦ isZeroAtAbsorbing_mrpBellmanOp hMDP.isAbsorbingTransition f hV)
    (fun hV₁ hV₂ k s ↦ abs_iterate_mrpBellmanOp_sub_le hMDP.isAbsorbingTransition
      hMDP.permissible_nonempty hf hV₁ hV₂ k s)
  exact ⟨V_star, ⟨hZ, hfix⟩, fun V hV ↦ huniq V hV.1 hV.2⟩

/-- Unique undiscounted Markov reward process value function solving the absorbing Bellman system
with zero boundary values at `win` and `lose`. -/
def mrpValue [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) : PointState T → ℝ :=
  (existsUnique_mrpBellmanFixedPoint P A_s hMDP f hf).choose

/-- Definitional unfolding of `mrpValue`. -/
lemma mrpValue_def [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) :
    mrpValue P A_s hMDP f hf = (existsUnique_mrpBellmanFixedPoint P A_s hMDP f hf).choose := (rfl)

/-- `mrpValue` satisfies `IsZeroAtAbsorbing`. -/
theorem isZeroAtAbsorbing_mrpValue [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) : IsZeroAtAbsorbing (mrpValue P A_s hMDP f hf) :=
  (existsUnique_mrpBellmanFixedPoint P A_s hMDP f hf).choose_spec.1.1

/-- Boundary evaluation of `mrpValue` at `win`. -/
@[simp, grind =]
lemma mrpValue_win [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) : mrpValue P A_s hMDP f hf .win = 0 :=
  (isZeroAtAbsorbing_mrpValue P A_s hMDP f hf).win_eq

/-- Boundary evaluation of `mrpValue` at `lose`. -/
@[simp, grind =]
lemma mrpValue_lose [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) : mrpValue P A_s hMDP f hf .lose = 0 :=
  (isZeroAtAbsorbing_mrpValue P A_s hMDP f hf).lose_eq

/-- Fixed-point equation `mrpBellmanOp P f (mrpValue ...) = mrpValue ...`. -/
@[simp, grind =]
theorem mrpBellmanOp_mrpValue [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) :
    mrpBellmanOp P f (mrpValue P A_s hMDP f hf) = mrpValue P A_s hMDP f hf :=
  (existsUnique_mrpBellmanFixedPoint P A_s hMDP f hf).choose_spec.1.2

/-- Pointwise MRP Bellman equation holding across all states $s \in \mathrm{PointState}\,T$. -/
theorem mrpValue_eq_bellman_sum [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) (s : PointState T) :
    mrpValue P A_s hMDP f hf s =
      ∑ a : A, (f s a).toReal * ∑ s' : PointState T, (P s a s').toReal *
        (pointReward s a s' + mrpValue P A_s hMDP f hf s') := by
  rw [← congrFun (mrpBellmanOp_mrpValue P A_s hMDP f hf) s, mrpBellmanOp_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [actionBellmanVal_def]

/-- Uniqueness of `mrpValue` among fixed points vanishing at `win` and `lose`. -/
theorem mrpValue_unique [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) {V : PointState T → ℝ}
    (hZ : IsZeroAtAbsorbing V) (hfix : mrpBellmanOp P f V = V) : V = mrpValue P A_s hMDP f hf :=
  (existsUnique_mrpBellmanFixedPoint P A_s hMDP f hf).choose_spec.2 V ⟨hZ, hfix⟩

/-- Value-iteration convergence for `mrpBellmanOp` from any initial vector vanishing at `win` and
`lose`. -/
theorem tendsto_iterate_mrpBellmanOp_mrpValue [Fintype A]
    (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) {V₀ : PointState T → ℝ}
    (hV₀ : IsZeroAtAbsorbing V₀) :
    Tendsto (fun k ↦ (mrpBellmanOp P f)^[k] V₀) atTop (nhds (mrpValue P A_s hMDP f hf)) := by
  obtain ⟨V_star, hZ, hfix, _, htend⟩ := existsUnique_fixedPoint_of_maxTransientMass_bound hMDP
    (fun hV ↦ isZeroAtAbsorbing_mrpBellmanOp hMDP.isAbsorbingTransition f hV)
    (fun hV₁ hV₂ k s ↦ abs_iterate_mrpBellmanOp_sub_le hMDP.isAbsorbingTransition
      hMDP.permissible_nonempty hf hV₁ hV₂ k s)
  exact mrpValue_unique P A_s hMDP f hf hZ hfix ▸ htend V₀ hV₀

/-- Superharmonic comparison principle for `mrpValue`. -/
theorem mrpValue_le_of_mrpBellmanOp_le [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) {W : PointState T → ℝ}
    (hZW : IsZeroAtAbsorbing W) (hW : mrpBellmanOp P f W ≤ W) : mrpValue P A_s hMDP f hf ≤ W :=
  op_le_of_tendsto_iterate (fun _ _ h ↦ mrpBellmanOp_mono P f h) hW
    (tendsto_iterate_mrpBellmanOp_mrpValue P A_s hMDP f hf hZW)

/-- Subharmonic comparison principle for `mrpValue`. -/
theorem le_mrpValue_of_le_mrpBellmanOp [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) {W : PointState T → ℝ}
    (hZW : IsZeroAtAbsorbing W) (hW : W ≤ mrpBellmanOp P f W) : W ≤ mrpValue P A_s hMDP f hf :=
  le_op_of_tendsto_iterate (fun _ _ h ↦ mrpBellmanOp_mono P f h) hW
    (tendsto_iterate_mrpBellmanOp_mrpValue P A_s hMDP f hf hZW)

/-- `mrpValue` is nonnegative at every point state. -/
theorem zero_le_mrpValue [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) (s : PointState T) :
    0 ≤ mrpValue P A_s hMDP f hf s := by
  refine le_mrpValue_of_le_mrpBellmanOp P A_s hMDP f hf isZeroAtAbsorbing_zero (fun u ↦ ?_) s
  rw [Pi.zero_apply, mrpBellmanOp_apply]
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  rw [actionBellmanVal_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by simp [pointReward_nonneg])

/-- Existence and uniqueness of the undiscounted MDP Bellman optimality fixed point vanishing at
absorbing states. -/
theorem existsUnique_mdpBellmanFixedPoint (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) :
    ∃! V : PointState T → ℝ,
      IsZeroAtAbsorbing V ∧ mdpBellmanOp P A_s hMDP.permissible_nonempty V = V := by
  obtain ⟨V_star, hZ, hfix, huniq, _⟩ := existsUnique_fixedPoint_of_maxTransientMass_bound hMDP
    (fun hV ↦ isZeroAtAbsorbing_mdpBellmanOp hMDP.isAbsorbingTransition A_s
      hMDP.permissible_nonempty hV)
    (fun hV₁ hV₂ k s ↦ abs_iterate_mdpBellmanOp_sub_le hMDP.isAbsorbingTransition A_s
      hMDP.permissible_nonempty hV₁ hV₂ k s)
  exact ⟨V_star, ⟨hZ, hfix⟩, fun V hV ↦ huniq V hV.1 hV.2⟩

/-- Unique undiscounted Markov decision process optimal value function solving the Bellman
optimality equation with zero boundary values at `win` and `lose`. -/
def mdpOptimalValue (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) : PointState T → ℝ :=
  (existsUnique_mdpBellmanFixedPoint P A_s hMDP).choose

/-- Definitional unfolding of `mdpOptimalValue`. -/
lemma mdpOptimalValue_def (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) :
    mdpOptimalValue P A_s hMDP = (existsUnique_mdpBellmanFixedPoint P A_s hMDP).choose := (rfl)

/-- `mdpOptimalValue` satisfies `IsZeroAtAbsorbing`. -/
theorem isZeroAtAbsorbing_mdpOptimalValue (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) :
    IsZeroAtAbsorbing (mdpOptimalValue P A_s hMDP) :=
  (existsUnique_mdpBellmanFixedPoint P A_s hMDP).choose_spec.1.1

/-- Boundary evaluation of `mdpOptimalValue` at `win`. -/
@[simp, grind =]
lemma mdpOptimalValue_win (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) :
    mdpOptimalValue P A_s hMDP .win = 0 :=
  (isZeroAtAbsorbing_mdpOptimalValue P A_s hMDP).win_eq

/-- Boundary evaluation of `mdpOptimalValue` at `lose`. -/
@[simp, grind =]
lemma mdpOptimalValue_lose (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) :
    mdpOptimalValue P A_s hMDP .lose = 0 :=
  (isZeroAtAbsorbing_mdpOptimalValue P A_s hMDP).lose_eq

/-- Fixed-point optimality equation `mdpBellmanOp P A_s hA V* = V*`. -/
@[simp, grind =]
theorem mdpBellmanOp_mdpOptimalValue (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) :
    mdpBellmanOp P A_s hMDP.permissible_nonempty (mdpOptimalValue P A_s hMDP) =
      mdpOptimalValue P A_s hMDP :=
  (existsUnique_mdpBellmanFixedPoint P A_s hMDP).choose_spec.1.2

/-- Pointwise MDP Bellman optimality equation across all states $s \in \mathrm{PointState}\,T$. -/
theorem mdpOptimalValue_eq_sup_permissible (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (s : PointState T) :
    mdpOptimalValue P A_s hMDP s =
      (A_s s).sup' (hMDP.permissible_nonempty s) fun a ↦
        ∑ s' : PointState T, (P s a s').toReal *
          (pointReward s a s' + mdpOptimalValue P A_s hMDP s') := by
  rw [← congrFun (mdpBellmanOp_mdpOptimalValue P A_s hMDP) s, mdpBellmanOp_apply]
  exact Finset.sup'_congr (hMDP.permissible_nonempty s) rfl fun a _ ↦ by rw [actionBellmanVal_def]

/-- When all actions are permissible ($A_s = \mathrm{univ}$), `mdpOptimalValue` maximizes over all
actions $a \in A$ at every state $s$. -/
theorem mdpOptimalValue_univ_eq_sup [Fintype A] [Nonempty A]
    (P : PointState T → A → PMF (PointState T))
    (hMDP : IsAbsorbingMDP P (fun _ ↦ Finset.univ)) (s : PointState T) :
    mdpOptimalValue P (fun _ ↦ Finset.univ) hMDP s =
      Finset.univ.sup' Finset.univ_nonempty fun a ↦
        ∑ s' : PointState T, (P s a s').toReal *
          (pointReward s a s' + mdpOptimalValue P (fun _ ↦ Finset.univ) hMDP s') :=
  mdpOptimalValue_eq_sup_permissible P (fun _ ↦ Finset.univ) hMDP s

/-- Uniqueness of `mdpOptimalValue` among fixed points vanishing at `win` and `lose`. -/
theorem mdpOptimalValue_unique (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) {V : PointState T → ℝ}
    (hZ : IsZeroAtAbsorbing V) (hfix : mdpBellmanOp P A_s hMDP.permissible_nonempty V = V) :
    V = mdpOptimalValue P A_s hMDP :=
  (existsUnique_mdpBellmanFixedPoint P A_s hMDP).choose_spec.2 V ⟨hZ, hfix⟩

/-- Value-iteration convergence for the MDP Bellman optimality operator from any initial vector
vanishing at `win` and `lose`. -/
theorem tendsto_iterate_mdpBellmanOp_mdpOptimalValue (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) {V₀ : PointState T → ℝ}
    (hV₀ : IsZeroAtAbsorbing V₀) :
    Tendsto (fun k ↦ (mdpBellmanOp P A_s hMDP.permissible_nonempty)^[k] V₀) atTop
      (nhds (mdpOptimalValue P A_s hMDP)) := by
  obtain ⟨V_star, hZ, hfix, _, htend⟩ := existsUnique_fixedPoint_of_maxTransientMass_bound hMDP
    (fun hV ↦ isZeroAtAbsorbing_mdpBellmanOp hMDP.isAbsorbingTransition A_s
      hMDP.permissible_nonempty hV)
    (fun hV₁ hV₂ k s ↦ abs_iterate_mdpBellmanOp_sub_le hMDP.isAbsorbingTransition A_s
      hMDP.permissible_nonempty hV₁ hV₂ k s)
  exact mdpOptimalValue_unique P A_s hMDP hZ hfix ▸ htend V₀ hV₀

/-- Superharmonic comparison principle for `mdpOptimalValue`. -/
theorem mdpOptimalValue_le_of_mdpBellmanOp_le (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) {W : PointState T → ℝ}
    (hZW : IsZeroAtAbsorbing W) (hW : mdpBellmanOp P A_s hMDP.permissible_nonempty W ≤ W) :
    mdpOptimalValue P A_s hMDP ≤ W :=
  op_le_of_tendsto_iterate (fun _ _ h ↦ mdpBellmanOp_mono P A_s hMDP.permissible_nonempty h) hW
    (tendsto_iterate_mdpBellmanOp_mdpOptimalValue P A_s hMDP hZW)

/-- Subharmonic comparison principle for `mdpOptimalValue`. -/
theorem le_mdpOptimalValue_of_le_mdpBellmanOp (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) {W : PointState T → ℝ}
    (hZW : IsZeroAtAbsorbing W) (hW : W ≤ mdpBellmanOp P A_s hMDP.permissible_nonempty W) :
    W ≤ mdpOptimalValue P A_s hMDP :=
  le_op_of_tendsto_iterate (fun _ _ h ↦ mdpBellmanOp_mono P A_s hMDP.permissible_nonempty h) hW
    (tendsto_iterate_mdpBellmanOp_mdpOptimalValue P A_s hMDP hZW)

/-- `mdpOptimalValue` is nonnegative at every point state. -/
theorem zero_le_mdpOptimalValue (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (s : PointState T) :
    0 ≤ mdpOptimalValue P A_s hMDP s := by
  refine le_mdpOptimalValue_of_le_mdpBellmanOp P A_s hMDP isZeroAtAbsorbing_zero (fun u ↦ ?_) s
  obtain ⟨a, ha⟩ := hMDP.permissible_nonempty u
  refine le_trans ?_ (actionBellmanVal_le_mdpBellmanOp P A_s hMDP.permissible_nonempty 0 ha)
  rw [Pi.zero_apply, actionBellmanVal_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by simp [pointReward_nonneg])

/-- `mdpOptimalValue` is bounded above by `1` at every point state. -/
theorem mdpOptimalValue_le_one (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (s : PointState T) :
    mdpOptimalValue P A_s hMDP s ≤ 1 := by
  let W1 : PointState T → ℝ := extendZero (fun _ ↦ 1)
  have hZW1 : IsZeroAtAbsorbing W1 := isZeroAtAbsorbing_extendZero _
  have hle : mdpOptimalValue P A_s hMDP ≤ W1 := by
    refine mdpOptimalValue_le_of_mdpBellmanOp_le P A_s hMDP hZW1 ?_
    rw [mdpBellmanOp_le_iff]
    intro u a _
    cases u with
    | transient t =>
      rw [actionBellmanVal_transient P hZW1 t a]
      change (P (.transient t) a .win).toReal +
          ∑ t' : T, (P (.transient t) a (.transient t')).toReal * 1 ≤ 1
      have hsum := PMF.sum_toReal_eq_one (P (.transient t) a)
      rw [sum_pointState] at hsum
      have hl : 0 ≤ (P (.transient t) a .lose).toReal := ENNReal.toReal_nonneg
      simp only [mul_one]; linarith
    | win => rw [actionBellmanVal_win hMDP.isAbsorbingTransition hZW1.win_eq, hZW1.win_eq]
    | lose => rw [actionBellmanVal_lose hMDP.isAbsorbingTransition hZW1.lose_eq, hZW1.lose_eq]
  exact (hle s).trans (by cases s <;> simp [W1, extendZero])

/-- Every permissible randomized intention distribution achieves an MRP value bounded above
pointwise by `mdpOptimalValue`. -/
theorem mrpValue_le_mdpOptimalValue [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s)
    {f : PointState T → PMF A} (hf : IsPermissibleIntentionDist A_s f) :
    mrpValue P A_s hMDP f hf ≤ mdpOptimalValue P A_s hMDP :=
  mrpValue_le_of_mrpBellmanOp_le P A_s hMDP f hf (isZeroAtAbsorbing_mdpOptimalValue P A_s hMDP)
    ((mrpBellmanOp_le_mdpBellmanOp P A_s hMDP.permissible_nonempty hf
      (mdpOptimalValue P A_s hMDP)).trans_eq (mdpBellmanOp_mdpOptimalValue P A_s hMDP))

/-- `mrpValue` is bounded above by `1` at every point state. -/
theorem mrpValue_le_one [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) (s : PointState T) :
    mrpValue P A_s hMDP f hf s ≤ 1 :=
  (mrpValue_le_mdpOptimalValue P A_s hMDP hf s).trans (mdpOptimalValue_le_one P A_s hMDP s)

/-- Value function of a permissible deterministic policy $d : \mathrm{PointState}\,T \to A$,
specializing `mrpValue` to the Dirac intention distribution $s \mapsto \delta_{d(s)}$. -/
def detPolicyValue [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (d : PointState T → A)
    (hd : IsPermissibleDetPolicy A_s d) : PointState T → ℝ :=
  mrpValue P A_s hMDP (fun s ↦ PMF.pure (d s)) (isPermissibleIntentionDist_pure.mpr hd)

/-- Definitional unfolding of `detPolicyValue`. -/
lemma detPolicyValue_def [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (d : PointState T → A)
    (hd : IsPermissibleDetPolicy A_s d) :
    detPolicyValue P A_s hMDP d hd =
      mrpValue P A_s hMDP (fun s ↦ PMF.pure (d s)) (isPermissibleIntentionDist_pure.mpr hd) :=
  (rfl)

/-- `detPolicyValue` satisfies `IsZeroAtAbsorbing`. -/
theorem isZeroAtAbsorbing_detPolicyValue [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (d : PointState T → A)
    (hd : IsPermissibleDetPolicy A_s d) : IsZeroAtAbsorbing (detPolicyValue P A_s hMDP d hd) :=
  isZeroAtAbsorbing_mrpValue P A_s hMDP _ _

/-- Boundary evaluation of `detPolicyValue` at `win`. -/
@[simp, grind =]
lemma detPolicyValue_win [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (d : PointState T → A)
    (hd : IsPermissibleDetPolicy A_s d) : detPolicyValue P A_s hMDP d hd .win = 0 :=
  (isZeroAtAbsorbing_detPolicyValue P A_s hMDP d hd).win_eq

/-- Boundary evaluation of `detPolicyValue` at `lose`. -/
@[simp, grind =]
lemma detPolicyValue_lose [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (d : PointState T → A)
    (hd : IsPermissibleDetPolicy A_s d) : detPolicyValue P A_s hMDP d hd .lose = 0 :=
  (isZeroAtAbsorbing_detPolicyValue P A_s hMDP d hd).lose_eq

/-- Pointwise Bellman fixed-point equation for a permissible deterministic policy $d$. -/
theorem actionBellmanVal_detPolicyValue [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (d : PointState T → A)
    (hd : IsPermissibleDetPolicy A_s d) (s : PointState T) :
    actionBellmanVal P (detPolicyValue P A_s hMDP d hd) s (d s) =
      detPolicyValue P A_s hMDP d hd s := by
  rw [← mrpBellmanOp_pure P d, detPolicyValue_def]
  exact congrFun (mrpBellmanOp_mrpValue P A_s hMDP _ _) s

/-- `detPolicyValue` lies in `[0, 1]` at every point state. -/
theorem detPolicyValue_bounds [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (d : PointState T → A)
    (hd : IsPermissibleDetPolicy A_s d) (s : PointState T) :
    0 ≤ detPolicyValue P A_s hMDP d hd s ∧ detPolicyValue P A_s hMDP d hd s ≤ 1 :=
  ⟨zero_le_mrpValue P A_s hMDP _ _ s, mrpValue_le_one P A_s hMDP _ _ s⟩

/-- Predicate characterizing stationary deterministic optimal policies $\pi^*(s) \in
\arg\max_{a \in A_s} \sum_{s' \in S} P(s' \mid s, a)\,(r(s, a, s') + V^*(s'))$. -/
def IsOptimalDetPolicy (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (d : PointState T → A) : Prop :=
  IsPermissibleDetPolicy A_s d ∧
    ∀ s, ∀ a ∈ A_s s,
      actionBellmanVal P (mdpOptimalValue P A_s hMDP) s a ≤
        actionBellmanVal P (mdpOptimalValue P A_s hMDP) s (d s)

/-- Definitional unfolding of `IsOptimalDetPolicy`. -/
lemma isOptimalDetPolicy_def (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (d : PointState T → A) :
    IsOptimalDetPolicy P A_s hMDP d =
      (IsPermissibleDetPolicy A_s d ∧
        ∀ s, ∀ a ∈ A_s s,
          actionBellmanVal P (mdpOptimalValue P A_s hMDP) s a ≤
            actionBellmanVal P (mdpOptimalValue P A_s hMDP) s (d s)) := (rfl)

/-- Logical characterization of `IsOptimalDetPolicy`. -/
@[simp, grind =]
lemma isOptimalDetPolicy_iff {P : PointState T → A → PMF (PointState T)}
    {A_s : PointState T → Finset A} {hMDP : IsAbsorbingMDP P A_s} {d : PointState T → A} :
    IsOptimalDetPolicy P A_s hMDP d ↔
      IsPermissibleDetPolicy A_s d ∧
        ∀ s, ∀ a ∈ A_s s,
          actionBellmanVal P (mdpOptimalValue P A_s hMDP) s a ≤
            actionBellmanVal P (mdpOptimalValue P A_s hMDP) s (d s) := Iff.rfl

/-- Every optimal deterministic policy is permissible. -/
lemma IsOptimalDetPolicy.isPermissible {P : PointState T → A → PMF (PointState T)}
    {A_s : PointState T → Finset A} {hMDP : IsAbsorbingMDP P A_s}
    {d : PointState T → A} (hd : IsOptimalDetPolicy P A_s hMDP d) :
    IsPermissibleDetPolicy A_s d := hd.1

/-- Characterization of `IsOptimalDetPolicy` by attaining `mdpOptimalValue` in the Bellman
optimality equation at every state. -/
theorem isOptimalDetPolicy_iff_actionBellmanVal_eq
    {P : PointState T → A → PMF (PointState T)} {A_s : PointState T → Finset A}
    {hMDP : IsAbsorbingMDP P A_s} {d : PointState T → A} :
    IsOptimalDetPolicy P A_s hMDP d ↔
      IsPermissibleDetPolicy A_s d ∧
        ∀ s, actionBellmanVal P (mdpOptimalValue P A_s hMDP) s (d s) =
          mdpOptimalValue P A_s hMDP s := by
  rw [isOptimalDetPolicy_iff]
  refine and_congr_right fun hd ↦ ⟨fun hmax s ↦ ?_, fun heq s a ha ↦ ?_⟩
  · have hmem : d s ∈ A_s s := isPermissibleDetPolicy_iff.mp hd s
    have hfix := congrFun (mdpBellmanOp_mdpOptimalValue P A_s hMDP) s
    refine le_antisymm (hfix ▸ actionBellmanVal_le_mdpBellmanOp P A_s
      hMDP.permissible_nonempty _ hmem) ?_
    rw [← hfix, mdpBellmanOp_apply]
    exact Finset.sup'_le (hMDP.permissible_nonempty s) _ fun a ha ↦ hmax s a ha
  · have hfix := congrFun (mdpBellmanOp_mdpOptimalValue P A_s hMDP) s
    rw [heq s, ← hfix]
    exact actionBellmanVal_le_mdpBellmanOp P A_s hMDP.permissible_nonempty _ ha

/-- Canonical stationary deterministic optimal policy $\pi^*$ selected from the nonempty finite
maximizer set in each state. -/
def optimalDetPolicy (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (s : PointState T) : A :=
  (exists_mem_actionBellmanVal_eq_mdpBellmanOp P A_s hMDP.permissible_nonempty
    (mdpOptimalValue P A_s hMDP) s).choose

/-- Definitional unfolding of `optimalDetPolicy`. -/
lemma optimalDetPolicy_def (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (s : PointState T) :
    optimalDetPolicy P A_s hMDP s =
      (exists_mem_actionBellmanVal_eq_mdpBellmanOp P A_s hMDP.permissible_nonempty
        (mdpOptimalValue P A_s hMDP) s).choose := (rfl)

/-- `optimalDetPolicy` satisfies `IsOptimalDetPolicy`. -/
theorem isOptimalDetPolicy_optimalDetPolicy (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) :
    IsOptimalDetPolicy P A_s hMDP (optimalDetPolicy P A_s hMDP) := by
  rw [isOptimalDetPolicy_iff_actionBellmanVal_eq, isPermissibleDetPolicy_iff]
  exact ⟨fun s ↦ (exists_mem_actionBellmanVal_eq_mdpBellmanOp P A_s hMDP.permissible_nonempty
      (mdpOptimalValue P A_s hMDP) s).choose_spec.1,
    fun s ↦ (exists_mem_actionBellmanVal_eq_mdpBellmanOp P A_s hMDP.permissible_nonempty
      (mdpOptimalValue P A_s hMDP) s).choose_spec.2.trans
      (congrFun (mdpBellmanOp_mdpOptimalValue P A_s hMDP) s)⟩

/-- `optimalDetPolicy` is a permissible deterministic policy. -/
theorem isPermissibleDetPolicy_optimalDetPolicy (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) :
    IsPermissibleDetPolicy A_s (optimalDetPolicy P A_s hMDP) :=
  (isOptimalDetPolicy_optimalDetPolicy P A_s hMDP).isPermissible

/-- Every optimal deterministic policy $d$ achieves `detPolicyValue = mdpOptimalValue`. -/
theorem detPolicyValue_eq_mdpOptimalValue_of_isOptimalDetPolicy [Fintype A]
    (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hMDP : IsAbsorbingMDP P A_s) {d : PointState T → A}
    (hd : IsOptimalDetPolicy P A_s hMDP d) :
    detPolicyValue P A_s hMDP d hd.isPermissible = mdpOptimalValue P A_s hMDP := by
  have hd_eq := (isOptimalDetPolicy_iff_actionBellmanVal_eq.mp hd).2
  symm
  rw [detPolicyValue_def]
  refine mrpValue_unique P A_s hMDP (fun s ↦ PMF.pure (d s))
    (isPermissibleIntentionDist_pure.mpr hd.isPermissible)
    (isZeroAtAbsorbing_mdpOptimalValue P A_s hMDP) ?_
  ext s; rw [mrpBellmanOp_pure, hd_eq s]

/-- Evaluating `detPolicyValue` on `optimalDetPolicy` recovers `mdpOptimalValue`. -/
@[simp]
theorem detPolicyValue_optimalDetPolicy [Fintype A]
    (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hMDP : IsAbsorbingMDP P A_s) :
    detPolicyValue P A_s hMDP (optimalDetPolicy P A_s hMDP)
      (isPermissibleDetPolicy_optimalDetPolicy P A_s hMDP) =
      mdpOptimalValue P A_s hMDP :=
  detPolicyValue_eq_mdpOptimalValue_of_isOptimalDetPolicy P A_s hMDP
    (isOptimalDetPolicy_optimalDetPolicy P A_s hMDP)

end BellmanContractionAndValues

end Papers.arxiv_2110_01527
