module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Asadi, Sarah Nurre Pinkley, "A
   Monotone Approximate Dynamic Programming Approach for the Stochastic Scheduling, Allocation,
   and Inventory Replenishment Problem: Applications to Drone and Electric Vehicle Battery Swap
   Stations", arXiv:2105.07026, https://arxiv.org/abs/2105.07026, DOI:
   https://doi.org/10.1287/trsc.2021.1108. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07026.MonotoneValueBase

import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Repaired Monotonicity Theorems and Witnesses in SAIRP

Formalization of repaired monotonicity theorems for the SAIRP
model (`arXiv:2105.07026v1`) under upward-compatible actions, Bellman-dominating actions, and a
high-cost regime, together with non-degenerate witnesses (`dischargeOnly_optValue_monotone`,
`dominatingStation_optValue_monotone`, `dischargeOnly_nondegenerate_witness`).

## Main declarations

- `thm4_repaired_upwardFeas`, `thm5_repaired_upwardFeas`, `thm4_repaired_of_dominating`,
  `thm5_repaired_of_dominating`: repaired monotonicity theorems in $s^1_t$ and $(s^1_t, s^2_t)$.
- `dischargeOnlyActions`, `dischargeOnly_optValue_monotone`, `dischargeOnly_nondegenerate_witness`,
  `thm5_of_high_repl_charge_cost`, `thm4_of_high_repl_charge_cost`, `twoPointDemand`,
  `dominatingStation`, `dominatingStation_optValue_monotone`: positive regimes and witnesses.
-/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2105_07026

private lemma optValue_eq_fhOptValue (st : BatterySwapStation) (t : ℕ) :
    st.optValue t = ProbabilityTheory.fhOptValue (fun _ s ↦ st.feasActions s)
      (fun _ s ↦ st.feasActions_nonempty s) st.transitionPMF st.expectedReward
      st.terminalReward st.horizon t := rfl

private lemma transitionMap_fst (st : BatterySwapStation)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (a : ℤ × ℕ) (d : Fin (st.batteries + 1)) :
    (st.transitionMap s a d).1 = st.nextCharge s a d.1 := rfl

private lemma transitionMap_snd (st : BatterySwapStation)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (a : ℤ × ℕ) (d : Fin (st.batteries + 1)) :
    (st.transitionMap s a d).2 = st.nextCap s.2 a := rfl

private lemma fhActionVal_sairp_eq (st : BatterySwapStation) (t : ℕ)
    (v : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (a : ℤ × ℕ) :
    ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t v s a =
      ∑ d : Fin (st.batteries + 1), (st.cappedDemand t d).toReal *
        (st.realizedReward t s a d.1 + v (st.transitionMap s a d)) :=
  ProbabilityTheory.fhActionVal_disturbance_eq st.cappedDemand (fun _ ↦ st.transitionMap)
    (fun k s a d ↦ st.realizedReward k s a d.1) t v s a

@[instance_reducible]
private def stateChargeOrder (st : BatterySwapStation) :
    Preorder (Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) where
  le u v := u.1 ≤ v.1 ∧ u.2 = v.2
  lt u v := (u.1 ≤ v.1 ∧ u.2 = v.2) ∧ ¬(v.1 ≤ u.1 ∧ v.2 = u.2)
  le_refl _ := ⟨le_rfl, rfl⟩
  le_trans _ _ _ huv hvw := ⟨huv.1.trans hvw.1, huv.2.trans hvw.2⟩
  lt_iff_le_not_ge _ _ := Iff.rfl

/-! ### Repaired Monotonicity Theorems -/

/-- Repaired Theorem 3: for any nonempty sub-action family `feas'` of
`st.feasActions` that is upward-compatible in $s^1$ for fixed $s^2$, `ProbabilityTheory.fhOptValue`
is monotone non-decreasing in $s^1$. -/
theorem thm4_repaired_upwardFeas (st : BatterySwapStation)
    (feas' : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
    (hfeas' : ∀ t s, (feas' t s).Nonempty)
    (hsub : ∀ t < st.horizon, ∀ s, feas' t s ⊆ st.feasActions s)
    (hup : ∀ t < st.horizon, ∀ s2, ∀ ⦃s1 s1' : Fin (st.batteries + 1)⦄,
      s1 ≤ s1' → feas' t (s1, s2) ⊆ feas' t (s1', s2))
    (t : ℕ) (s2 : Fin (st.gridSteps + 2)) :
    Monotone (fun s1 ↦ ProbabilityTheory.fhOptValue feas' hfeas'
      st.transitionPMF st.expectedReward st.terminalReward st.horizon t (s1, s2)) := by
  let S := Fin (st.batteries + 1) × Fin (st.gridSteps + 2)
  let ord := stateChargeOrder st
  have hmono : @Monotone S ℝ ord _ (ProbabilityTheory.fhOptValue feas' hfeas'
      st.transitionPMF st.expectedReward st.terminalReward st.horizon t) := by
    refine @ProbabilityTheory.fhOptValue_mono_of_disturbance S (ℤ × ℕ) (Fin (st.batteries + 1))
      _ _ ord feas' hfeas' st.cappedDemand (fun _ ↦ st.transitionMap)
      (fun k s a d ↦ st.realizedReward k s a d.1) st.terminalReward st.horizon
      (fun k hk s s' hss' ↦ ?_) (fun k hk s s' hss' a _ w _ ↦ ?_)
      (fun k hk s s' hss' a ha w _ ↦ ?_) (fun s s' hss' ↦ ?_) t
    · rcases s with ⟨s1, x2⟩; rcases s' with ⟨s1', x2'⟩; obtain ⟨h1, rfl⟩ := hss'
      exact hup k hk x2 h1
    · rcases s with ⟨s1, x2⟩; rcases s' with ⟨s1', x2'⟩; obtain ⟨h1, rfl⟩ := hss'
      exact thm4_cond2_realizedReward st k h1 x2 a w.1
    · rcases s with ⟨s1, x2⟩; rcases s' with ⟨s1', x2'⟩
      have ha1m : negAction a.1 ≤ s1.1 := (st.mem_feasActions_bounds (hsub k hk _ ha)).2.1
      obtain ⟨h1, rfl⟩ := hss'
      refine ⟨?_, rfl⟩
      rw [transitionMap_fst, transitionMap_fst]
      exact thm4_cond1_nextCharge st h1 x2 ha1m w.1
    · rcases s with ⟨s1, x2⟩; rcases s' with ⟨s1', x2'⟩; obtain ⟨h1, rfl⟩ := hss'
      exact thm4_cond3_terminalReward st x2 h1
  exact fun _ _ hs1 ↦ hmono (show ord.le (_, s2) (_, s2) from ⟨hs1, rfl⟩)

/-- Repaired Theorem 4: for any nonempty sub-action family `feas'` of
`st.feasActions` that is jointly upward-compatible (`feas' t s ⊆ feas' t s'` whenever `s ≤ s'`),
`ProbabilityTheory.fhOptValue` is jointly monotone non-decreasing in $(s^1, s^2)$. -/
theorem thm5_repaired_upwardFeas (st : BatterySwapStation)
    (feas' : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
    (hfeas' : ∀ t s, (feas' t s).Nonempty)
    (hsub : ∀ t < st.horizon, ∀ s, feas' t s ⊆ st.feasActions s)
    (hup : ∀ t < st.horizon, ∀ ⦃s s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)⦄,
      s ≤ s' → feas' t s ⊆ feas' t s')
    (t : ℕ) :
    Monotone (ProbabilityTheory.fhOptValue feas' hfeas'
      st.transitionPMF st.expectedReward st.terminalReward st.horizon t) := by
  let V := ProbabilityTheory.fhOptValue feas' hfeas'
    st.transitionPMF st.expectedReward st.terminalReward st.horizon
  suffices h : ∀ d m : ℕ, m ≤ st.horizon → st.horizon - m = d →
      (∀ x1, V m (x1, 0) = 0) ∧ Monotone (V m) by
    by_cases hle : t ≤ st.horizon
    · exact (h (st.horizon - t) t hle rfl).2
    · rw [ProbabilityTheory.fhOptValue_of_le _ _ _ _ _ _ (by omega : st.horizon ≤ t)]
      exact thm5_cond3_terminalReward st
  intro d; induction d with
  | zero =>
    intro m hm h0
    have hmeq : m = st.horizon := by omega
    subst hmeq
    have ht : V st.horizon = st.terminalReward :=
      ProbabilityTheory.fhOptValue_terminal _ _ _ _ _ _
    exact ⟨fun x1 ↦ by rw [ht, st.terminalReward_absorbing],
      by rw [ht]; exact thm5_cond3_terminalReward st⟩
  | succ d ih =>
    intro m hm hmd
    have hlt : m < st.horizon := by omega
    obtain ⟨ih_abs, ih_mono⟩ := ih (m + 1) (by omega) (by omega)
    have hsing : ∀ x1, feas' m (x1, 0) = {(0, 0)} := fun x1 ↦ by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      obtain ⟨a0, ha0⟩ := hfeas' m (x1, 0)
      have ha0_eq : a0 = (0, 0) := by
        have hmem := hsub m hlt (x1, 0) ha0
        rwa [st.feasActions_absorbing, Finset.mem_singleton] at hmem
      refine ⟨ha0_eq ▸ ha0, fun a ha ↦ ?_⟩
      have hmem := hsub m hlt (x1, 0) ha
      rwa [st.feasActions_absorbing, Finset.mem_singleton] at hmem
    have habs : ∀ x1, V m (x1, 0) = 0 := fun x1 ↦ by
      change ProbabilityTheory.fhOptValue _ _ _ _ _ _ m (x1, 0) = 0
      rw [ProbabilityTheory.fhOptValue_step _ _ _ _ _ _ hlt,
        ProbabilityTheory.fhOptBellmanOp_apply]
      simp only [hsing x1, Finset.sup'_singleton, fhActionVal_sairp_eq]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have htr : st.transitionMap (x1, 0) (0, 0) w = (x1, 0) :=
        Prod.ext (by rw [transitionMap_fst, st.nextCharge_absorbing])
          (by rw [transitionMap_snd, st.nextCap_absorbing])
      rw [st.realizedReward_absorbing, zero_add, htr]
      exact mul_eq_zero_of_right _ (ih_abs x1)
    refine ⟨habs, fun s s' hss' ↦ ?_⟩
    by_cases hs2 : s.2 = 0
    · have h0 : s = (s.1, 0) := Prod.ext rfl hs2
      rw [h0, habs s.1]
      by_cases hs2' : s'.2 = 0
      · have h0' : s' = (s'.1, 0) := Prod.ext rfl hs2'
        rw [h0', habs s'.1]
      · have h0mem : ((0 : ℤ), 0) ∈ feas' m (s.1, 0) := by
          rw [hsing]; exact Finset.mem_singleton_self _
        have h0' : ((0 : ℤ), 0) ∈ feas' m s' := hup m hlt (h0 ▸ hss') h0mem
        change 0 ≤ ProbabilityTheory.fhOptValue _ _ _ _ _ _ m s'
        rw [ProbabilityTheory.fhOptValue_step _ _ _ _ _ _ hlt]
        refine le_trans ?_ (ProbabilityTheory.fhActionVal_le_fhOptBellmanOp feas' hfeas'
          st.transitionPMF st.expectedReward m (V (m + 1)) s' h0')
        rw [fhActionVal_sairp_eq]
        refine Finset.sum_nonneg fun w _ ↦ mul_nonneg ENNReal.toReal_nonneg (add_nonneg ?_ ?_)
        · rw [st.realizedReward_def]; simp only [hs2', ↓reduceIte, posAction_zero, negAction_zero,
            Nat.cast_zero, mul_zero, sub_zero, add_zero]
          exact mul_nonneg (st.swapRate_nonneg s'.2) (Nat.cast_nonneg _)
        · rw [← ih_abs 0]; exact ih_mono ⟨Fin.zero_le _, Fin.zero_le _⟩
    · change ProbabilityTheory.fhOptValue _ _ _ _ _ _ m s ≤
        ProbabilityTheory.fhOptValue _ _ _ _ _ _ m s'
      rw [ProbabilityTheory.fhOptValue_step _ _ _ _ _ _ hlt,
        ProbabilityTheory.fhOptBellmanOp_apply]
      refine Finset.sup'_le (hfeas' m s) _ fun a ha ↦ ?_
      have ha' : a ∈ feas' m s' := hup m hlt hss' ha
      refine le_trans ?_ (ProbabilityTheory.fhActionVal_le_fhOptBellmanOp feas' hfeas'
        st.transitionPMF st.expectedReward m (V (m + 1)) s' ha')
      rw [fhActionVal_sairp_eq, fhActionVal_sairp_eq]
      refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
        ENNReal.toReal_nonneg
      · exact thm5_cond2_realizedReward_of_feas st m hss' (hsub m hlt s ha) w.1
      · exact ih_mono (thm5_cond1_transition st hss' (fun h ↦ absurd h hs2) (hsub m hlt s ha) w)

/-- Dominating-action preservation theorem for monotonicity of `st.optValue` in $s^1$:
`st.optValue t (·, s2)` is monotone whenever every feasible action at $(s^1,
s^2)$ is matched by a dominating feasible action at $((s^1)', s^2)$ in one-step Bellman
$Q$-values with continuation `st.optValue (t + 1)`. -/
theorem thm4_repaired_of_dominating (st : BatterySwapStation)
    (hdom : ∀ t < st.horizon,
      (∀ s2, Monotone (fun s1 ↦ st.optValue (t + 1) (s1, s2))) →
        ∀ s2, ∀ ⦃s1 s1' : Fin (st.batteries + 1)⦄, s1 ≤ s1' →
          ∀ a ∈ st.feasActions (s1, s2), ∃ a' ∈ st.feasActions (s1', s2),
            ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t
              (st.optValue (t + 1)) (s1, s2) a ≤
              ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t
                (st.optValue (t + 1)) (s1', s2) a')
    (t : ℕ) (s2 : Fin (st.gridSteps + 2)) :
    Monotone (fun s1 ↦ st.optValue t (s1, s2)) := by
  suffices h : ∀ d k : ℕ, k ≤ st.horizon → st.horizon - k = d →
      ∀ x2 : Fin (st.gridSteps + 2), Monotone (fun s1 ↦ st.optValue k (s1, x2)) by
    by_cases hle : t ≤ st.horizon
    · exact h (st.horizon - t) t hle rfl s2
    · intro s1 s1' hs1; dsimp only
      rw [optValue_eq_fhOptValue,
        ProbabilityTheory.fhOptValue_of_le _ _ _ _ _ _ (by omega : st.horizon ≤ t)]
      exact thm4_cond3_terminalReward st s2 hs1
  intro d; induction d with
  | zero =>
    intro k hk h0 x2
    have hkeq : k = st.horizon := by omega
    subst hkeq; rw [optValue_eq_fhOptValue, ProbabilityTheory.fhOptValue_terminal]
    exact thm4_cond3_terminalReward st x2
  | succ d ih =>
    intro k hk hkd x2 s1 s1' hs1; dsimp only
    have hlt : k < st.horizon := by omega
    have ih1 : ∀ y2, Monotone (fun y1 ↦ st.optValue (k + 1) (y1, y2)) :=
      ih (k + 1) (by omega) (by omega)
    rw [optValue_eq_fhOptValue, ProbabilityTheory.fhOptValue_step _ _ _ _ _ _ hlt,
      ProbabilityTheory.fhOptBellmanOp_apply]
    refine Finset.sup'_le (st.feasActions_nonempty (s1, x2)) _ fun a ha ↦ ?_
    obtain ⟨a', ha', hle⟩ := hdom k hlt ih1 x2 hs1 a ha
    exact hle.trans (ProbabilityTheory.fhActionVal_le_fhOptBellmanOp
      (fun _ s ↦ st.feasActions s) (fun _ s ↦ st.feasActions_nonempty s)
      st.transitionPMF st.expectedReward k (st.optValue (k + 1)) (s1', x2) ha')

/-- Dominating-action preservation theorem for joint monotonicity of `st.optValue` in
$(s^1, s^2)$: `st.optValue t` is jointly monotone whenever every feasible action
at $s$ is matched by a dominating feasible action at $s'$ in one-step Bellman $Q$-values with
continuation `st.optValue (t + 1)`. -/
theorem thm5_repaired_of_dominating (st : BatterySwapStation)
    (hdom : ∀ t < st.horizon,
      Monotone (st.optValue (t + 1)) →
        ∀ ⦃s s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)⦄, s ≤ s' →
          ∀ a ∈ st.feasActions s, ∃ a' ∈ st.feasActions s',
            ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t
              (st.optValue (t + 1)) s a ≤
              ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t
                (st.optValue (t + 1)) s' a')
    (t : ℕ) :
    Monotone (st.optValue t) := by
  suffices h : ∀ d k : ℕ, k ≤ st.horizon → st.horizon - k = d → Monotone (st.optValue k) by
    by_cases hle : t ≤ st.horizon
    · exact h (st.horizon - t) t hle rfl
    · rw [optValue_eq_fhOptValue,
        ProbabilityTheory.fhOptValue_of_le _ _ _ _ _ _ (by omega : st.horizon ≤ t)]
      exact thm5_cond3_terminalReward st
  intro d; induction d with
  | zero =>
    intro k hk h0
    have hkeq : k = st.horizon := by omega
    subst hkeq; rw [optValue_eq_fhOptValue, ProbabilityTheory.fhOptValue_terminal]
    exact thm5_cond3_terminalReward st
  | succ d ih =>
    intro k hk hkd s s' hss'
    have hlt : k < st.horizon := by omega
    have ih1 : Monotone (st.optValue (k + 1)) := ih (k + 1) (by omega) (by omega)
    rw [optValue_eq_fhOptValue, ProbabilityTheory.fhOptValue_step _ _ _ _ _ _ hlt,
      ProbabilityTheory.fhOptBellmanOp_apply]
    refine Finset.sup'_le (st.feasActions_nonempty s) _ fun a ha ↦ ?_
    obtain ⟨a', ha', hle⟩ := hdom k hlt ih1 hss' a ha
    exact hle.trans (ProbabilityTheory.fhActionVal_le_fhOptBellmanOp
      (fun _ u ↦ st.feasActions u) (fun _ u ↦ st.feasActions_nonempty u)
      st.transitionPMF st.expectedReward k (st.optValue (k + 1)) s' ha')

/-- Non-replacing, non-recharging discharging action subset on a `BatterySwapStation`, witnessing
non-vacuity of `thm4_repaired_upwardFeas` and `thm5_repaired_upwardFeas` on arbitrary stations. -/
def dischargeOnlyActions (st : BatterySwapStation)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) : Finset (ℤ × ℕ) :=
  if s.2 = 0 then {(0, 0)}
  else (st.feasActions s).filter (fun a ↦ a.1 ≤ 0 ∧ a.2 = 0)

lemma dischargeOnlyActions_nonempty (st : BatterySwapStation)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    (dischargeOnlyActions st s).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  rw [dischargeOnlyActions]; split_ifs
  · simp
  · exact Finset.mem_filter.mpr ⟨st.zero_mem_feasActions s, le_rfl, rfl⟩

lemma dischargeOnlyActions_sub (st : BatterySwapStation)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    dischargeOnlyActions st s ⊆ st.feasActions s := by
  intro a ha
  rw [dischargeOnlyActions] at ha; split_ifs at ha
  · rw [Finset.mem_singleton] at ha; subst ha; exact st.zero_mem_feasActions s
  · exact (Finset.mem_filter.mp ha).1

lemma dischargeOnlyActions_upward (st : BatterySwapStation)
    {s s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)} (hs : s ≤ s') :
    dischargeOnlyActions st s ⊆ dischargeOnlyActions st s' := by
  intro a ha
  rcases s with ⟨s1, s2⟩; rcases s' with ⟨s1', s2'⟩
  rw [stateLe_iff] at hs
  by_cases hs2 : s2 = 0 <;> by_cases hs2' : s2' = 0
  · simp only [dischargeOnlyActions, hs2, hs2', ↓reduceIte] at ha ⊢; exact ha
  · simp only [dischargeOnlyActions, hs2, hs2', ↓reduceIte, Finset.mem_singleton] at ha ⊢
    subst ha; exact Finset.mem_filter.mpr ⟨st.zero_mem_feasActions (s1', s2'), le_rfl, rfl⟩
  · exact absurd (Fin.le_zero_iff.mp (hs2' ▸ hs.2)) hs2
  · simp only [dischargeOnlyActions, hs2, hs2', ↓reduceIte, Finset.mem_filter] at ha ⊢
    rcases ha with ⟨hmem, ha1, ha2⟩; rcases a with ⟨a1, b2⟩
    dsimp only at ha1 ha2; subst ha2
    obtain ⟨_, hlo, _⟩ := (st.mem_feasActions_pos_iff hs2).mp hmem
    refine ⟨(st.mem_feasActions_pos_iff hs2').mpr ⟨Nat.zero_le _, ?_, ?_⟩, ha1, rfl⟩
    · have hs1 : (-(s1'.1 : ℤ)) ≤ -(s1.1 : ℤ) := by have : s1.1 ≤ s1'.1 := hs.1; omega
      exact (max_le_max_right _ hs1).trans hlo
    · exact le_min (Int.natCast_nonneg _ |>.trans' ha1) (Int.natCast_nonneg _ |>.trans' ha1)

/-- On every `BatterySwapStation`, restricting decisions to `dischargeOnlyActions` yields a jointly
monotone optimal value function in $(s^1, s^2)$. -/
theorem dischargeOnly_optValue_monotone (st : BatterySwapStation) (t : ℕ) :
    Monotone (ProbabilityTheory.fhOptValue (fun _ s ↦ dischargeOnlyActions st s)
      (fun _ s ↦ dischargeOnlyActions_nonempty st s)
      st.transitionPMF st.expectedReward st.terminalReward st.horizon t) :=
  thm5_repaired_upwardFeas st (fun _ s ↦ dischargeOnlyActions st s)
    (fun _ s ↦ dischargeOnlyActions_nonempty st s)
    (fun _ _ s ↦ dischargeOnlyActions_sub st s)
    (fun _ _ _ _ hs ↦ dischargeOnlyActions_upward st hs) t

/-! ### Sufficient High-Cost Regime for Full-Action Monotonicity -/

private lemma realizedReward_le_three_beta_mul_batteries (st : BatterySwapStation)
    (t : ℕ) {s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)}
    {a : ℤ × ℕ} (ha : a ∈ st.feasActions s) (d : ℕ) :
    st.realizedReward t s a d ≤ 3 * st.beta * (st.batteries : ℝ) := by
  have hbeta := st.beta_nonneg; have hM : (0 : ℝ) ≤ st.batteries := Nat.cast_nonneg _
  by_cases hs2 : s.2 = 0
  · rw [show s = (s.1, 0) from Prod.ext rfl hs2, st.realizedReward_absorbing]; positivity
  · rw [st.realizedReward_def]; simp only [hs2, ↓reduceIte]
    have hmin : ((min d (s.1.1 - negAction a.1) : ℕ) : ℝ) ≤ st.batteries := by
      exact_mod_cast (min_le_right d _).trans ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ s.1.2))
    have hneg : (negAction a.1 : ℝ) ≤ st.batteries := by
      exact_mod_cast (st.mem_feasActions_bounds ha).2.1.trans (Nat.le_of_lt_succ s.1.2)
    have h1 := mul_le_mul (st.swapRate_le_two_beta s.2) hmin (Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul (st.dischargeRev_le_beta t) hneg (Nat.cast_nonneg _) hbeta
    have h3 := mul_nonneg (st.chargeCost_nonneg t) (Nat.cast_nonneg (α := ℝ) (posAction a.1))
    have h4 := mul_nonneg (st.replaceCost_nonneg t) (Nat.cast_nonneg (α := ℝ) a.2)
    linarith

private lemma terminalReward_le_three_beta_mul_batteries (st : BatterySwapStation)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    st.terminalReward s ≤ 3 * st.beta * (st.batteries : ℝ) := by
  have hbeta := st.beta_nonneg; have hM : (0 : ℝ) ≤ st.batteries := Nat.cast_nonneg _
  by_cases hs2 : s.2 = 0
  · rw [show s = (s.1, 0) from Prod.ext rfl hs2, st.terminalReward_absorbing]; positivity
  · rw [st.terminalReward_def]; simp only [hs2, ↓reduceIte]
    have hs1 : (s.1.1 : ℝ) ≤ st.batteries := by exact_mod_cast Nat.le_of_lt_succ s.1.2
    have h1 := mul_le_mul (st.swapRate_le_two_beta s.2) hs1 (Nat.cast_nonneg _) (by positivity)
    nlinarith

private lemma optValue_le_horizon_mul (st : BatterySwapStation) {t : ℕ} (ht : t ≤ st.horizon)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    st.optValue t s ≤ ((st.horizon - t + 1 : ℕ) : ℝ) * (3 * st.beta * (st.batteries : ℝ)) := by
  suffices h : ∀ d k : ℕ, k ≤ st.horizon → st.horizon - k = d →
      ∀ u, st.optValue k u ≤
        ((st.horizon - k + 1 : ℕ) : ℝ) * (3 * st.beta * (st.batteries : ℝ)) from
    h (st.horizon - t) t ht rfl s
  intro d; induction d with
  | zero =>
    intro k hk h0 u; have hkeq : k = st.horizon := by omega
    subst hkeq; rw [optValue_eq_fhOptValue, ProbabilityTheory.fhOptValue_terminal, Nat.sub_self]
    simp only [zero_add, Nat.cast_one, one_mul]
    exact terminalReward_le_three_beta_mul_batteries st u
  | succ d ih =>
    intro k hk hkd u; have hlt : k < st.horizon := by omega
    rw [optValue_eq_fhOptValue, ProbabilityTheory.fhOptValue_step _ _ _ _ _ _ hlt,
      ProbabilityTheory.fhOptBellmanOp_apply]
    refine Finset.sup'_le (st.feasActions_nonempty u) _ fun a ha ↦ ?_
    rw [fhActionVal_sairp_eq]
    calc ∑ w : Fin (st.batteries + 1), (st.cappedDemand k w).toReal *
          (st.realizedReward k u a w.1 + st.optValue (k + 1) (st.transitionMap u a w))
      _ ≤ ∑ w : Fin (st.batteries + 1), (st.cappedDemand k w).toReal *
          (3 * st.beta * (st.batteries : ℝ) +
            ((st.horizon - (k + 1) + 1 : ℕ) : ℝ) * (3 * st.beta * (st.batteries : ℝ))) :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
          (add_le_add (realizedReward_le_three_beta_mul_batteries st k ha w.1)
            (ih (k + 1) (by omega) (by omega) _)) ENNReal.toReal_nonneg
      _ = ((st.horizon - k + 1 : ℕ) : ℝ) * (3 * st.beta * (st.batteries : ℝ)) := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        have hcast : ((st.horizon - (k + 1) + 1 : ℕ) : ℝ) + 1 =
            ((st.horizon - k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega :
          st.horizon - (k + 1) + 1 + 1 = st.horizon - k + 1)
        rw [← hcast]; ring

private lemma high_cost_dominating_step (st : BatterySwapStation)
    (hcost : ∀ t < st.horizon,
      ((st.horizon - t + 1 : ℕ) : ℝ) * (3 * st.beta * st.batteries) ≤ st.chargeCost t ∧
        ((st.horizon - t + 1 : ℕ) : ℝ) * (3 * st.beta * st.batteries) ≤ st.replaceCost t)
    {t : ℕ} (ht : t < st.horizon)
    {s s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)} (hs : s ≤ s')
    {a : ℤ × ℕ} (ha : a ∈ st.feasActions s)
    (hv : ∀ w : Fin (st.batteries + 1),
      st.transitionMap s a w ≤ st.transitionMap s' a w →
        st.optValue (t + 1) (st.transitionMap s a w) ≤
          st.optValue (t + 1) (st.transitionMap s' a w)) :
    ∃ a' ∈ st.feasActions s',
      ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t
        (st.optValue (t + 1)) s a ≤
        ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t
          (st.optValue (t + 1)) s' a' := by
  by_cases hdis : a.2 = 0 ∧ a.1 ≤ 0
  · have ha_sub : a ∈ dischargeOnlyActions st s := by
      rw [dischargeOnlyActions]; split_ifs with hs2
      · have hs_eq : s = (s.1, 0) := Prod.ext rfl hs2
        have ha0 : a = (0, 0) := by
          rwa [hs_eq, st.feasActions_absorbing, Finset.mem_singleton] at ha
        exact Finset.mem_singleton.mpr ha0
      · exact Finset.mem_filter.mpr ⟨ha, hdis.2, hdis.1⟩
    refine ⟨a, dischargeOnlyActions_sub st s' (dischargeOnlyActions_upward st hs ha_sub), ?_⟩
    by_cases hs2 : s.2 = 0
    · have hs_eq : s = (s.1, 0) := Prod.ext rfl hs2
      have ha0 : a = (0, 0) := by
        rwa [hs_eq, st.feasActions_absorbing, Finset.mem_singleton] at ha
      subst ha0; rw [fhActionVal_sairp_eq, fhActionVal_sairp_eq]
      refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have htr0 : st.transitionMap s (0, 0) w = (s.1, 0) :=
        Prod.ext (by rw [transitionMap_fst, hs_eq, st.nextCharge_absorbing])
          (by rw [transitionMap_snd, hs2, st.nextCap_absorbing])
      rw [hs_eq, st.realizedReward_absorbing, zero_add, ← hs_eq, htr0, st.optValue_absorbing]
      have hr := thm5_cond2_realizedReward_of_feas st t hs ha w.1
      have hr0 : st.realizedReward t s (0, 0) w.1 = 0 := by
        rw [hs_eq, st.realizedReward_absorbing]
      have hv_nn := st.optValue_nonneg (t + 1) (st.transitionMap s' (0, 0) w)
      linarith
    · rw [fhActionVal_sairp_eq, fhActionVal_sairp_eq]
      exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
        (add_le_add (thm5_cond2_realizedReward_of_feas st t hs ha w.1)
          (hv w (thm5_cond1_transition st hs (fun h ↦ absurd h hs2) ha w)))
        ENNReal.toReal_nonneg
  · refine ⟨(0, 0), st.zero_mem_feasActions s', ?_⟩
    have hs2 : s.2 ≠ 0 := fun h0 ↦ by
      have hs_eq : s = (s.1, 0) := Prod.ext rfl h0
      have ha0 : a = (0, 0) := by
        rwa [hs_eq, st.feasActions_absorbing, Finset.mem_singleton] at ha
      exact hdis ⟨by simp [ha0], by simp [ha0]⟩
    have hs2' : s'.2 ≠ 0 := fun h0 ↦ hs2 (Fin.le_zero_iff.mp (h0 ▸ hs.2))
    rw [fhActionVal_sairp_eq, fhActionVal_sairp_eq]
    refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [st.realizedReward_def, st.realizedReward_def]
    simp only [hs2, hs2', ↓reduceIte, posAction_zero, negAction_zero, tsub_zero,
      Nat.cast_zero, mul_zero, add_zero]
    have hmin : ((min w.1 (s.1.1 - negAction a.1) : ℕ) : ℝ) ≤ ((min w.1 s'.1.1 : ℕ) : ℝ) := by
      have hs1 : s.1.1 ≤ s'.1.1 := hs.1
      exact_mod_cast (by omega : min w.1 (s.1.1 - negAction a.1) ≤ min w.1 s'.1.1)
    have hswap := mul_le_mul (st.swapRate_mono hs.2) hmin (Nat.cast_nonneg _)
      (st.swapRate_nonneg s'.2)
    have hneg : (negAction a.1 : ℝ) ≤ st.batteries := by
      exact_mod_cast (st.mem_feasActions_bounds ha).2.1.trans (Nat.le_of_lt_succ s.1.2)
    have hdis1 := mul_le_mul (st.dischargeRev_le_beta t) hneg (Nat.cast_nonneg _) st.beta_nonneg
    have hdis2 : 0 ≤ st.beta * (st.batteries : ℝ) :=
      mul_nonneg st.beta_nonneg (Nat.cast_nonneg _)
    have hv_ub : st.optValue (t + 1) (st.transitionMap s a w) ≤
        ((st.horizon - t : ℕ) : ℝ) * (3 * st.beta * (st.batteries : ℝ)) := by
      have hsub : st.horizon - (t + 1) + 1 = st.horizon - t := by omega
      simpa [hsub] using optValue_le_horizon_mul st (by omega : t + 1 ≤ st.horizon)
        (st.transitionMap s a w)
    have hpen : ((st.horizon - t + 1 : ℕ) : ℝ) * (3 * st.beta * (st.batteries : ℝ)) ≤
        st.chargeCost t * (posAction a.1 : ℝ) + st.replaceCost t * (a.2 : ℝ) := by
      by_cases ha2 : 0 < a.2
      · have ha2_ge : (1 : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast ha2
        have h1 : st.replaceCost t ≤ st.replaceCost t * (a.2 : ℝ) := by
          nlinarith [st.replaceCost_nonneg t]
        have h2 := mul_nonneg (st.chargeCost_nonneg t) (Nat.cast_nonneg (α := ℝ) (posAction a.1))
        linarith [(hcost t ht).2]
      · have hap_ge : (1 : ℝ) ≤ (posAction a.1 : ℝ) := by
          exact_mod_cast (show 1 ≤ posAction a.1 by rw [posAction_of_nonneg (by omega)]; omega)
        have h1 : st.chargeCost t ≤ st.chargeCost t * (posAction a.1 : ℝ) := by
          nlinarith [st.chargeCost_nonneg t]
        have h2 := mul_nonneg (st.replaceCost_nonneg t) (Nat.cast_nonneg (α := ℝ) a.2)
        linarith [(hcost t ht).1]
    have hsum_ub : ((st.horizon - t : ℕ) : ℝ) * (3 * st.beta * (st.batteries : ℝ)) +
        3 * st.beta * (st.batteries : ℝ) =
        ((st.horizon - t + 1 : ℕ) : ℝ) * (3 * st.beta * (st.batteries : ℝ)) := by
      have hcast : ((st.horizon - t + 1 : ℕ) : ℝ) = ((st.horizon - t : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [hcast]; ring
    have hv_nn := st.optValue_nonneg (t + 1) (st.transitionMap s' (0, 0) w)
    set X := st.swapRate s.2 * ((min w.1 (s.1.1 - negAction a.1) : ℕ) : ℝ)
    set Y := st.swapRate s'.2 * ((min w.1 s'.1.1 : ℕ) : ℝ)
    set C := st.chargeCost t * (posAction a.1 : ℝ) + st.replaceCost t * (a.2 : ℝ)
    set D := st.dischargeRev t * (negAction a.1 : ℝ)
    set V1 := st.optValue (t + 1) (st.transitionMap s a w)
    set V2 := st.optValue (t + 1) (st.transitionMap s' (0, 0) w)
    linarith

/-- Sufficient high-cost condition for joint monotonicity of `st.optValue`:
when recharging and replacement costs dominate the remaining horizon's maximum swap/discharging
revenue, `hdom` holds on the full `st.feasActions`, so `st.optValue t` is jointly monotone. -/
theorem thm5_of_high_repl_charge_cost (st : BatterySwapStation)
    (hcost : ∀ t < st.horizon,
      ((st.horizon - t + 1 : ℕ) : ℝ) * (3 * st.beta * st.batteries) ≤ st.chargeCost t ∧
        ((st.horizon - t + 1 : ℕ) : ℝ) * (3 * st.beta * st.batteries) ≤ st.replaceCost t)
    (t : ℕ) : Monotone (st.optValue t) :=
  thm5_repaired_of_dominating st (fun _ hk ih _ _ hss' _ ha ↦
    high_cost_dominating_step st hcost hk hss' ha fun _ htr ↦ ih htr) t

/-- Sufficient high-cost condition for monotonicity of `st.optValue` in $s^1$:
when recharging and replacement costs dominate the remaining horizon's maximum swap/discharging
revenue, `st.optValue t (·, s2)` is monotone for every `t` and `s2`. -/
theorem thm4_of_high_repl_charge_cost (st : BatterySwapStation)
    (hcost : ∀ t < st.horizon,
      ((st.horizon - t + 1 : ℕ) : ℝ) * (3 * st.beta * st.batteries) ≤ st.chargeCost t ∧
        ((st.horizon - t + 1 : ℕ) : ℝ) * (3 * st.beta * st.batteries) ≤ st.replaceCost t)
    (t : ℕ) (s2 : Fin (st.gridSteps + 2)) : Monotone (fun s1 ↦ st.optValue t (s1, s2)) :=
  fun _ _ hs1 ↦ thm5_of_high_repl_charge_cost st hcost t (show (_, s2) ≤ (_, s2) from ⟨hs1, le_rfl⟩)

/-! ### Non-Degenerate Witnesses -/

/-- Symmetric two-point demand distribution assigning probability $1/2$ each to $0$ and $1$. -/
noncomputable def twoPointDemand : ℕ → PMF ℕ :=
  fun _ ↦ (PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ENNReal))
    (by simp only [Fintype.sum_bool, one_div, ENNReal.inv_two_add_inv_two])).map
    (fun b : Bool ↦ if b then (1 : ℕ) else 0)

private lemma cappedDemand_twoPoint_apply (st : BatterySwapStation)
    (hD : st.demand = twoPointDemand) (t : ℕ) (d : Fin (st.batteries + 1)) :
    (st.cappedDemand t d).toReal = if d.1 = 0 ∨ d.1 = 1 then (1 / 2 : ℝ) else 0 := by
  classical
  have hM : 1 ≤ st.batteries := st.batteries_pos
  have hmap : st.cappedDemand t = (PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ENNReal))
      (by simp only [Fintype.sum_bool, one_div, ENNReal.inv_two_add_inv_two])).map
      (fun b : Bool ↦ if b then (⟨1, Nat.lt_succ_of_le hM⟩ : Fin (st.batteries + 1))
        else (0 : Fin (st.batteries + 1))) := by
    change (st.demand t).map _ = _; rw [hD, twoPointDemand, PMF.map_comp]
    congr 1; funext b; cases b <;> ext <;> simp [min_eq_left hM]
  rw [hmap, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases hd0 : d.1 = 0
  · have hd_eq : d = 0 := Fin.ext hd0; subst hd_eq
    have hne : (0 : Fin (st.batteries + 1)) ≠ ⟨1, Nat.lt_succ_of_le hM⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this
    simp [hne, PMF.ofFintype_apply]
  · by_cases hd1 : d.1 = 1
    · have hd_eq : d = ⟨1, Nat.lt_succ_of_le hM⟩ := Fin.ext hd1; subst hd_eq
      have hne : (⟨1, Nat.lt_succ_of_le hM⟩ : Fin (st.batteries + 1)) ≠ 0 :=
        fun h ↦ by have := congrArg Fin.val h; simp at this
      simp [hne, hd0, PMF.ofFintype_apply]
    · have hne0 : d ≠ 0 := fun h ↦ hd0 (congrArg Fin.val h)
      have hne1 : d ≠ ⟨1, Nat.lt_succ_of_le hM⟩ := fun h ↦ hd1 (congrArg Fin.val h)
      simp [hne0, hne1, hd0, hd1]

private lemma fhActionVal_twoPoint_eq (st : BatterySwapStation)
    (hD : st.demand = twoPointDemand) (t : ℕ)
    (v : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (a : ℤ × ℕ) :
    ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t v s a =
      (1 / 2 : ℝ) * (st.realizedReward t s a 0 + v (st.transitionMap s a 0)) +
        (1 / 2 : ℝ) * (st.realizedReward t s a 1 +
          v (st.transitionMap s a ⟨1, Nat.lt_succ_of_le st.batteries_pos⟩)) := by
  rw [fhActionVal_sairp_eq]
  have h01 : (0 : Fin (st.batteries + 1)) ≠ ⟨1, Nat.lt_succ_of_le st.batteries_pos⟩ :=
    fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [Finset.sum_eq_add (0 : Fin (st.batteries + 1))
      ⟨1, Nat.lt_succ_of_le st.batteries_pos⟩ h01
      (fun d _ hne ↦ by
        have hv0 : d.1 ≠ 0 := fun h ↦ hne.1 (Fin.ext h)
        have hv1 : d.1 ≠ 1 := fun h ↦ hne.2 (Fin.ext h)
        rw [cappedDemand_twoPoint_apply st hD t d]; simp [hv0, hv1])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
    cappedDemand_twoPoint_apply st hD t 0,
    cappedDemand_twoPoint_apply st hD t ⟨1, Nat.lt_succ_of_le st.batteries_pos⟩]
  simp only [Fin.val_zero, true_or, or_true, ↓reduceIte]

/-- Non-degenerate SAIRP station ($M = 2, \Phi = 1, H = 2, L = 2, \theta = \frac{4}{5},
\varepsilon = \frac{1}{10}, \delta^C = \frac{1}{100}, \beta = 1, K_t = 20, J_t = 1, L_t = 20$,
2-point demand on $\{0, 1\}$) satisfying the high-cost dominating-action regime. -/
def dominatingStation : BatterySwapStation :=
  { batteries := 2, batteries_pos := (by decide), plugins := 1,
    horizon := 2, horizon_pos := (by decide),
    threshold := 4 / 5, threshold_pos := (by norm_num), threshold_lt_one := (by norm_num),
    gridSteps := 2, gridSteps_pos := (by decide), eps := 1 / 10, eps_pos := (by norm_num),
    grid_end := (by norm_num), degradation := 1 / 100, degradation_nonneg := (by norm_num),
    degradation_le_one := (by norm_num), beta := 1, beta_nonneg := (by norm_num),
    chargeCost := fun _ ↦ 20, chargeCost_nonneg := fun _ ↦ (by norm_num),
    dischargeRev := fun _ ↦ 1, dischargeRev_nonneg := fun _ ↦ (by norm_num),
    dischargeRev_le_beta := fun _ ↦ (by norm_num),
    replaceCost := fun _ ↦ 20, replaceCost_nonneg := fun _ ↦ (by norm_num),
    demand := twoPointDemand }

/-- Unconditional monotonicity of `dominatingStation.optValue` in $(s^1, s^2)$ and in $s^1$,
witnessing non-vacuity of `thm4_repaired_of_dominating` and `thm5_repaired_of_dominating`. -/
theorem dominatingStation_optValue_monotone :
    (∀ t, Monotone (dominatingStation.optValue t)) ∧
      (∀ t s2, Monotone (fun s1 ↦ dominatingStation.optValue t (s1, s2))) := by
  have hcost : ∀ t < dominatingStation.horizon,
      ((dominatingStation.horizon - t + 1 : ℕ) : ℝ) *
          (3 * dominatingStation.beta * dominatingStation.batteries) ≤
        dominatingStation.chargeCost t ∧
      ((dominatingStation.horizon - t + 1 : ℕ) : ℝ) *
          (3 * dominatingStation.beta * dominatingStation.batteries) ≤
        dominatingStation.replaceCost t := by
    intro t ht; change t < 2 at ht
    interval_cases t <;> (dsimp only [dominatingStation]; norm_num)
  exact ⟨thm5_of_high_repl_charge_cost dominatingStation hcost,
    thm4_of_high_repl_charge_cost dominatingStation hcost⟩

private def dischargeWitnessStation : BatterySwapStation :=
  { batteries := 10, batteries_pos := (by decide), plugins := 3,
    horizon := 2, horizon_pos := (by decide),
    threshold := 4 / 5, threshold_pos := (by norm_num), threshold_lt_one := (by norm_num),
    gridSteps := 2, gridSteps_pos := (by decide), eps := 1 / 10, eps_pos := (by norm_num),
    grid_end := (by norm_num), degradation := 1 / 100, degradation_nonneg := (by norm_num),
    degradation_le_one := (by norm_num), beta := 1, beta_nonneg := (by norm_num),
    chargeCost := fun _ ↦ 1, chargeCost_nonneg := fun _ ↦ (by norm_num),
    dischargeRev := fun _ ↦ 1, dischargeRev_nonneg := fun _ ↦ (by norm_num),
    dischargeRev_le_beta := fun _ ↦ (by norm_num),
    replaceCost := fun _ ↦ 1, replaceCost_nonneg := fun _ ↦ (by norm_num),
    demand := twoPointDemand }

/-- Concrete non-degenerate witness ($M = 10, \Phi = 3$) showing `dischargeOnlyActions st s`
contains at least two distinct feasible actions. -/
theorem dischargeOnly_nondegenerate_witness :
    ∃ (st : BatterySwapStation) (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)),
      st.batteries = 10 ∧ st.plugins = 3 ∧ 2 ≤ (dischargeOnlyActions st s).card := by
  let s : Fin (dischargeWitnessStation.batteries + 1) ×
      Fin (dischargeWitnessStation.gridSteps + 2) :=
    (⟨3, by change 3 < 10 + 1; decide⟩, ⟨1, by change 1 < 2 + 2; decide⟩)
  have hs2 : s.2 ≠ 0 := Fin.ext_iff.ne.mpr (by decide)
  have h0 : ((0 : ℤ), 0) ∈ dischargeOnlyActions dischargeWitnessStation s := by
    rw [dischargeOnlyActions]; simp only [hs2, ↓reduceIte, Finset.mem_filter]
    exact ⟨dischargeWitnessStation.zero_mem_feasActions s, by decide⟩
  have hm1 : ((-1 : ℤ), 0) ∈ dischargeOnlyActions dischargeWitnessStation s := by
    rw [dischargeOnlyActions]; simp only [hs2, ↓reduceIte, Finset.mem_filter]
    refine ⟨(dischargeWitnessStation.mem_feasActions_pos_iff hs2).mpr ?_, by decide⟩
    norm_num [dischargeWitnessStation, s]
  exact ⟨dischargeWitnessStation, s, rfl, rfl,
    Finset.one_lt_card.mpr ⟨(0, 0), h0, (-1, 0), hm1, by decide⟩⟩

end Papers.arxiv_2105_07026

end
end
