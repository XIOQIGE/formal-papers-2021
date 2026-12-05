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

public import Papers.arxiv_2105_07026.Defs

import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Monotone Value Functions: State Ordering, Theorem 2, and Stagewise Conditions

Formalization of the base monotonicity results from Section 4.2 (`\label{MonotoneValuefunction}`,
`TS_Manuscript.tex:447–468`) and Appendix B (`\label{APP2}`, `TS_Manuscript.tex:1474–1718`) of
Asadi and Nurre Pinkley (`arXiv:2105.07026v1`): multidimensional state ordering,
partially non-decreasing functions, unconditional monotonicity of $V_t^*$ in
$s^2_t$, and stagewise fixed-action transition, reward, and terminal-reward
conditions for `\label{Thm4}` and `\label{Thm5}`.

## Main declarations

- `Papers.arxiv_2105_07026.stateLe_iff`,
  `Papers.arxiv_2105_07026.stateLe_capVal_iff`,
  `Papers.arxiv_2105_07026.partiallyNondecreasing_iff`: Definitions `\label{Def2}` and
  `\label{Def3}`.
- `Papers.arxiv_2105_07026.thm3_cond1_transition`, `thm3_cond1_transitionMap`,
  `thm3_cond2_reward_of_pos`, `thm3_cond2_reward`, `thm3_cond2_expectedReward`,
  `thm3_cond3_terminal`, `thm3_cond4_demand_indep`, `thm3_optValue_mono_s2`: unconditional
  monotonicity in $s^2_t$.
- `Papers.arxiv_2105_07026.thm4_cond1_nextCharge`, `thm4_cond1_nextCharge_of_feas`,
  `thm4_cond2_realizedReward`, `thm4_cond3_terminalReward`, `thm5_cond1_transition`,
  `thm5_cond2_realizedReward`, `thm5_cond2_realizedReward_of_feas`,
  `thm5_cond3_terminalReward`: stagewise transition, reward, and terminal-reward conditions for
  `\label{Thm4}` and `\label{Thm5}`.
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

private lemma nextCharge_val_of_ne_zero (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0)
    (a : ℤ × ℕ) (d : ℕ) :
    (st.nextCharge (s1, s2) a d).1 =
      min st.batteries
        (s1.1 + a.2 + posAction a.1 - negAction a.1 - min d (s1.1 - negAction a.1)) := by
  change (if (s1, s2).2 = 0 then s1 else _).1 = _
  simp only [hs2, ↓reduceIte]

private lemma feasActions_eq_of_ne_zero (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) {s2 s2' : Fin (st.gridSteps + 2)}
    (hs2 : s2 ≠ 0) (hs2' : s2' ≠ 0) :
    st.feasActions (s1, s2) = st.feasActions (s1, s2') := by
  rw [st.feasActions_def (s1, s2), st.feasActions_def (s1, s2')]
  simp only [hs2, hs2', ↓reduceIte]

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

/-! ### Partial Order and Partially Non-Decreasing Functions -/

/-- Componentwise partial order $\preceq$ on $S^1 \times S^2$ (`\label{Def2}`,
`TS_Manuscript.tex:1485`). -/
lemma stateLe_iff (st : BatterySwapStation)
    (s s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    s ≤ s' ↔ s.1 ≤ s'.1 ∧ s.2 ≤ s'.2 :=
  Prod.le_def

/-- Real-valued capacity characterization of the product state order on $S^1 \times S^2$. -/
lemma stateLe_capVal_iff (st : BatterySwapStation)
    (s s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    s ≤ s' ↔ s.1.1 ≤ s'.1.1 ∧ st.capVal s.2 ≤ st.capVal s'.2 := by
  rw [stateLe_iff, Fin.le_def, st.capVal_le_capVal_iff]

/-- A function $F : S^1 \times S^2 \to \mathbb{R}$ is partially non-decreasing (`\label{Def3}`,
`TS_Manuscript.tex:1490`) iff it is `Monotone`. -/
lemma partiallyNondecreasing_iff (st : BatterySwapStation)
    (F : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ) :
    Monotone F ↔ ∀ ⦃s s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)⦄,
      s.1 ≤ s'.1 → s.2 ≤ s'.2 → F s ≤ F s' :=
  ⟨fun h s s' h1 h2 ↦ h ((stateLe_iff st s s').mpr ⟨h1, h2⟩),
    fun h s s' hs ↦ h ((stateLe_iff st s s').mp hs).1 ((stateLe_iff st s s').mp hs).2⟩

/-! ### Unconditional Monotonicity in $s^2_t$ (Theorem 2) -/

/-- Condition 1 for monotonicity in $s^2_t$ (`\label{Thm3}`, `TS_Manuscript.tex:1502`): for any
$a^2 \le M$, `nextCap` is monotone in $s^2_t$, and for $s^2_t \neq 0$, `nextCharge` is independent
of $s^2_t$. -/
theorem thm3_cond1_transition (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) {s2 s2' : Fin (st.gridSteps + 2)}
    (hs : s2 ≤ s2') {a : ℤ × ℕ} (ha2 : a.2 ≤ st.batteries) (d : ℕ) :
    st.nextCap s2 a ≤ st.nextCap s2' a ∧
      (s2 ≠ 0 → st.nextCharge (s1, s2) a d = st.nextCharge (s1, s2') a d) := by
  refine ⟨st.nextCap_mono_s2 ha2 hs, fun hs2 ↦ ?_⟩
  have hs2' : s2' ≠ 0 := fun h ↦ hs2 (Fin.le_zero_iff.mp (h ▸ hs))
  apply Fin.ext
  rw [nextCharge_val_of_ne_zero st s1 hs2 a d, nextCharge_val_of_ne_zero st s1 hs2' a d]

/-- On operational states $s^2_t \neq 0$, `transitionMap` is monotone non-decreasing in $s^2_t$
for any action with $a^2 \le M$. -/
lemma thm3_cond1_transitionMap (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) {s2 s2' : Fin (st.gridSteps + 2)}
    (hs2 : s2 ≠ 0) (hs : s2 ≤ s2') {a : ℤ × ℕ} (ha2 : a.2 ≤ st.batteries)
    (d : Fin (st.batteries + 1)) :
    st.transitionMap (s1, s2) a d ≤ st.transitionMap (s1, s2') a d := by
  have h := thm3_cond1_transition st s1 hs ha2 d.1
  rw [stateLe_iff, transitionMap_fst, transitionMap_fst, transitionMap_snd, transitionMap_snd]
  exact ⟨(h.2 hs2).le, h.1⟩

/-- On operational states $s^2_t \neq 0$, `realizedReward` is non-decreasing in $s^2_t$ for
every action $a \in \mathbb{Z} \times \mathbb{N}$. -/
lemma thm3_cond2_reward_of_pos (st : BatterySwapStation)
    (t : ℕ) (s1 : Fin (st.batteries + 1)) {s2 s2' : Fin (st.gridSteps + 2)}
    (hs2 : s2 ≠ 0) (hs : s2 ≤ s2') (a : ℤ × ℕ) (d : ℕ) :
    st.realizedReward t (s1, s2) a d ≤ st.realizedReward t (s1, s2') a d := by
  have hs2' : s2' ≠ 0 := fun h ↦ hs2 (Fin.le_zero_iff.mp (h ▸ hs))
  rw [st.realizedReward_def, st.realizedReward_def]
  simp only [hs2, hs2', ↓reduceIte]
  have hrate : st.swapRate s2 ≤ st.swapRate s2' := st.swapRate_mono hs
  gcongr

/-- Condition 2 for monotonicity in $s^2_t$ (`\label{Thm3}`, `TS_Manuscript.tex:1506`): for any
action $a \in A_{(s^1, s^2)}$, `realizedReward` is non-decreasing in $s^2_t$. -/
theorem thm3_cond2_reward (st : BatterySwapStation)
    (t : ℕ) (s1 : Fin (st.batteries + 1)) {s2 s2' : Fin (st.gridSteps + 2)}
    (hs : s2 ≤ s2') {a : ℤ × ℕ} (ha : a ∈ st.feasActions (s1, s2)) (d : ℕ) :
    st.realizedReward t (s1, s2) a d ≤ st.realizedReward t (s1, s2') a d := by
  by_cases hs2 : s2 = 0
  · subst hs2
    rw [st.feasActions_absorbing, Finset.mem_singleton] at ha; subst ha
    rw [st.realizedReward_absorbing, st.realizedReward_def]
    split_ifs with hs2'
    · exact le_rfl
    · simp only [posAction_zero, negAction_zero, Nat.cast_zero, mul_zero, sub_zero, add_zero]
      exact mul_nonneg (st.swapRate_nonneg s2') (Nat.cast_nonneg _)
  · exact thm3_cond2_reward_of_pos st t s1 hs2 hs a d

/-- Expected stage reward `expectedReward` is non-decreasing in $s^2_t$ for $a \in A_{(s^1, s^2)}$.
-/
lemma thm3_cond2_expectedReward (st : BatterySwapStation)
    (t : ℕ) (s1 : Fin (st.batteries + 1)) {s2 s2' : Fin (st.gridSteps + 2)}
    (hs : s2 ≤ s2') {a : ℤ × ℕ} (ha : a ∈ st.feasActions (s1, s2)) :
    st.expectedReward t (s1, s2) a ≤ st.expectedReward t (s1, s2') a := by
  rw [st.expectedReward_def, st.expectedReward_def,
    ProbabilityTheory.fhDisturbanceReward_def, ProbabilityTheory.fhDisturbanceReward_def]
  exact Finset.sum_le_sum fun d _ ↦
    mul_le_mul_of_nonneg_left (thm3_cond2_reward st t s1 hs ha d.1) ENNReal.toReal_nonneg

/-- Condition 3 for monotonicity in $s^2_t$ (`\label{Thm3}`, `TS_Manuscript.tex:1518`):
`terminalReward` is monotone non-decreasing in $s^2_N$. -/
theorem thm3_cond3_terminal (st : BatterySwapStation) (s1 : Fin (st.batteries + 1)) :
    Monotone (fun s2 ↦ st.terminalReward (s1, s2)) := by
  intro s2 s2' hs; dsimp only
  by_cases hs2 : s2 = 0
  · subst hs2; rw [st.terminalReward_absorbing]; exact st.terminalReward_nonneg (s1, s2')
  · have hs2' : s2' ≠ 0 := fun h ↦ hs2 (Fin.le_zero_iff.mp (h ▸ hs))
    rw [st.terminalReward_def, st.terminalReward_def]; simp only [hs2, hs2', ↓reduceIte]
    have hrate : st.swapRate s2 ≤ st.swapRate s2' := st.swapRate_mono hs
    gcongr

/-- Condition 4 for monotonicity in $s^2_t$ (`\label{Thm3}`, `TS_Manuscript.tex:1520`): the
exogenous demand distributions `st.demand t` and `st.cappedDemand t` do not depend on $s^2_t$, so
on operational states $s^2_t \neq 0$ the first-coordinate marginal of `st.transitionPMF` is
independent of $s^2_t$. -/
theorem thm3_cond4_demand_indep (st : BatterySwapStation)
    (t : ℕ) (s1 : Fin (st.batteries + 1)) {s2 s2' : Fin (st.gridSteps + 2)}
    (hs2 : s2 ≠ 0) (hs2' : s2' ≠ 0) (a : ℤ × ℕ) :
    (st.transitionPMF t (s1, s2) a).map Prod.fst =
      (st.transitionPMF t (s1, s2') a).map Prod.fst := by
  rw [st.transitionPMF_def, st.transitionPMF_def,
    ProbabilityTheory.fhDisturbanceKernel_def, ProbabilityTheory.fhDisturbanceKernel_def,
    PMF.map_comp, PMF.map_comp]
  congr 1; ext d
  simp only [Function.comp_apply, transitionMap_fst]
  rw [nextCharge_val_of_ne_zero st s1 hs2 a d.1, nextCharge_val_of_ne_zero st s1 hs2' a d.1]

/-- Theorem 2 (`\label{Thm3}`, `TS_Manuscript.tex:453, 1496`): unconditionally for every
`BatterySwapStation`, epoch `t`, and full-battery count `s1`, $s^2 \mapsto V_t^*(s^1, s^2)$ is
monotone non-decreasing. -/
theorem thm3_optValue_mono_s2 (st : BatterySwapStation)
    (t : ℕ) (s1 : Fin (st.batteries + 1)) :
    Monotone (fun s2 ↦ st.optValue t (s1, s2)) := by
  suffices h : ∀ d k : ℕ, k ≤ st.horizon → st.horizon - k = d →
      ∀ x1 : Fin (st.batteries + 1), Monotone (fun s2 ↦ st.optValue k (x1, s2)) by
    by_cases hle : t ≤ st.horizon
    · exact h (st.horizon - t) t hle rfl s1
    · intro s2 s2' hs; dsimp only
      rw [optValue_eq_fhOptValue,
        ProbabilityTheory.fhOptValue_of_le _ _ _ _ _ _ (by omega : st.horizon ≤ t)]
      exact thm3_cond3_terminal st s1 hs
  intro d; induction d with
  | zero =>
    intro k hk h0 x1 s2 s2' hs; dsimp only
    have hkeq : k = st.horizon := by omega
    subst hkeq; rw [optValue_eq_fhOptValue, ProbabilityTheory.fhOptValue_terminal]
    exact thm3_cond3_terminal st x1 hs
  | succ d ih =>
    intro k hk hkd x1 s2 s2' hs; dsimp only
    have hlt : k < st.horizon := by omega
    by_cases hs2 : s2 = 0
    · subst hs2; rw [st.optValue_absorbing]; exact st.optValue_nonneg k (x1, s2')
    · have hs2' : s2' ≠ 0 := fun h0' ↦ hs2 (Fin.le_zero_iff.mp (h0' ▸ hs))
      have ih1 := ih (k + 1) (by omega) (by omega)
      rw [optValue_eq_fhOptValue, ProbabilityTheory.fhOptValue_step _ _ _ _ _ _ hlt,
        ProbabilityTheory.fhOptBellmanOp_apply]
      refine Finset.sup'_le (st.feasActions_nonempty (x1, s2)) _ fun a ha ↦ ?_
      have ha' : a ∈ st.feasActions (x1, s2') := (feasActions_eq_of_ne_zero st x1 hs2 hs2') ▸ ha
      refine le_trans ?_ (ProbabilityTheory.fhActionVal_le_fhOptBellmanOp
        (fun _ s ↦ st.feasActions s) (fun _ s ↦ st.feasActions_nonempty s)
        st.transitionPMF st.expectedReward k (st.optValue (k + 1)) (x1, s2') ha')
      rw [fhActionVal_sairp_eq, fhActionVal_sairp_eq]
      refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hr := thm3_cond2_reward st k x1 hs ha w.1
      have ha2 : a.2 ≤ st.batteries := (st.mem_feasActions_bounds ha).1.trans (Nat.sub_le _ _)
      have htr := thm3_cond1_transition st x1 hs ha2 w.1
      have hv : st.optValue (k + 1) (st.transitionMap (x1, s2) a w) ≤
          st.optValue (k + 1) (st.transitionMap (x1, s2') a w) := by
        rw [← Prod.eta (st.transitionMap (x1, s2) a w),
          ← Prod.eta (st.transitionMap (x1, s2') a w),
          transitionMap_fst, transitionMap_fst, transitionMap_snd, transitionMap_snd, htr.2 hs2]
        exact ih1 _ htr.1
      exact add_le_add hr hv

/-! ### Fixed-Action Conditions in $s^1_t$ and $(s^1_t, s^2_t)$ (`TS_Manuscript.tex:1540–1718`) -/

/-- Condition 1 for monotonicity in $s^1_t$ (`\label{Thm4}`, `TS_Manuscript.tex:1540`): for any
fixed $s^2_t$ and action $a$ with $a^{1-} \le s^1_t$, `nextCharge` is monotone in $s^1_t$. -/
theorem thm4_cond1_nextCharge (st : BatterySwapStation)
    {s1 s1' : Fin (st.batteries + 1)} (hs1 : s1 ≤ s1')
    (s2 : Fin (st.gridSteps + 2)) {a : ℤ × ℕ} (ha1m : negAction a.1 ≤ s1.1) (d : ℕ) :
    st.nextCharge (s1, s2) a d ≤ st.nextCharge (s1', s2) a d := by
  by_cases hs2 : s2 = 0
  · subst hs2; rw [st.nextCharge_absorbing, st.nextCharge_absorbing]; exact hs1
  · rw [Fin.le_def, nextCharge_val_of_ne_zero st s1 hs2 a d,
      nextCharge_val_of_ne_zero st s1' hs2 a d]
    have hs1_nat : s1.1 ≤ s1'.1 := hs1
    omega

/-- Specialization of `thm4_cond1_nextCharge` when $a \in A_{(s^1, s^2)}$. -/
lemma thm4_cond1_nextCharge_of_feas (st : BatterySwapStation)
    {s1 s1' : Fin (st.batteries + 1)} (hs1 : s1 ≤ s1')
    (s2 : Fin (st.gridSteps + 2)) {a : ℤ × ℕ} (ha : a ∈ st.feasActions (s1, s2)) (d : ℕ) :
    st.nextCharge (s1, s2) a d ≤ st.nextCharge (s1', s2) a d :=
  thm4_cond1_nextCharge st hs1 s2 (st.mem_feasActions_bounds ha).2.1 d

/-- Condition 2 for monotonicity in $s^1_t$ (`\label{Thm4}`, `TS_Manuscript.tex:1565`): for any
fixed $s^2_t$ and any action $a \in \mathbb{Z} \times \mathbb{N}$, `realizedReward` is monotone in
$s^1_t$. -/
theorem thm4_cond2_realizedReward (st : BatterySwapStation)
    (t : ℕ) {s1 s1' : Fin (st.batteries + 1)} (hs1 : s1 ≤ s1')
    (s2 : Fin (st.gridSteps + 2)) (a : ℤ × ℕ) (d : ℕ) :
    st.realizedReward t (s1, s2) a d ≤ st.realizedReward t (s1', s2) a d := by
  by_cases hs2 : s2 = 0
  · subst hs2; rw [st.realizedReward_absorbing, st.realizedReward_absorbing]
  · rw [st.realizedReward_def, st.realizedReward_def]; simp only [hs2, ↓reduceIte]
    have hswap_nn : 0 ≤ st.swapRate s2 := st.swapRate_nonneg s2
    have hs1_nat : s1.1 ≤ s1'.1 := hs1
    have hmin : min d (s1.1 - negAction a.1) ≤ min d (s1'.1 - negAction a.1) := by omega
    gcongr

/-- Condition 3 for monotonicity in $s^1_t$ (`\label{Thm4}`, `TS_Manuscript.tex:1592`):
`terminalReward` is monotone non-decreasing in $s^1_N$. -/
theorem thm4_cond3_terminalReward (st : BatterySwapStation) (s2 : Fin (st.gridSteps + 2)) :
    Monotone (fun s1 ↦ st.terminalReward (s1, s2)) := by
  intro s1 s1' hs1; dsimp only
  by_cases hs2 : s2 = 0
  · subst hs2; rw [st.terminalReward_absorbing, st.terminalReward_absorbing]
  · rw [st.terminalReward_def, st.terminalReward_def]; simp only [hs2, ↓reduceIte]
    have hswap_nn : 0 ≤ st.swapRate s2 := st.swapRate_nonneg s2
    have hs1_nat : s1.1 ≤ s1'.1 := hs1
    gcongr

/-- Condition 1 for joint monotonicity in $(s^1_t, s^2_t)$ (`\label{Thm5}`,
`TS_Manuscript.tex:1630`): `transitionMap` is jointly monotone for $s \preceq s'$ and $a \in A_s$
whenever $s$ and $s'$ lie in the same regime (`s.2 = 0 → s'.2 = 0`). -/
theorem thm5_cond1_transition (st : BatterySwapStation)
    {s s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)}
    (hs : s ≤ s') (hs_regime : s.2 = 0 → s'.2 = 0)
    {a : ℤ × ℕ} (ha : a ∈ st.feasActions s) (d : Fin (st.batteries + 1)) :
    st.transitionMap s a d ≤ st.transitionMap s' a d := by
  rcases s with ⟨s1, s2⟩; rcases s' with ⟨s1', s2'⟩
  rw [stateLe_iff] at hs ⊢
  rw [transitionMap_fst, transitionMap_fst, transitionMap_snd, transitionMap_snd]
  by_cases hs2 : s2 = 0
  · have hs2' : s2' = 0 := hs_regime hs2
    subst hs2; subst hs2'
    rw [st.nextCharge_absorbing, st.nextCharge_absorbing, st.nextCap_absorbing]
    exact ⟨hs.1, le_rfl⟩
  · have ha2 : a.2 ≤ st.batteries := (st.mem_feasActions_bounds ha).1.trans (Nat.sub_le _ _)
    have ha1m : negAction a.1 ≤ s1.1 := (st.mem_feasActions_bounds ha).2.1
    have h3 := thm3_cond1_transition st s1' hs.2 ha2 d.1
    have h4 := thm4_cond1_nextCharge st hs.1 s2 ha1m d.1
    exact ⟨h4.trans (h3.2 hs2).le, h3.1⟩

/-- Condition 2 for joint monotonicity in $(s^1_t, s^2_t)$ (`\label{Thm5}`,
`TS_Manuscript.tex:1655`): `realizedReward` is jointly monotone whenever $s^2_t \neq 0$ or
$a = (0, 0)$. -/
theorem thm5_cond2_realizedReward (st : BatterySwapStation)
    (t : ℕ) {s s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)}
    (hs : s ≤ s') {a : ℤ × ℕ} (ha : s.2 ≠ 0 ∨ a = (0, 0)) (d : ℕ) :
    st.realizedReward t s a d ≤ st.realizedReward t s' a d := by
  rcases s with ⟨s1, s2⟩; rcases s' with ⟨s1', s2'⟩
  rw [stateLe_iff] at hs
  by_cases hs2 : s2 = 0
  · have ha0 : a = (0, 0) := ha.resolve_left (not_not.mpr hs2)
    subst hs2; subst ha0
    rw [st.realizedReward_absorbing, st.realizedReward_def]
    split_ifs with hs2'
    · exact le_rfl
    · simp only [posAction_zero, negAction_zero, Nat.cast_zero, mul_zero, sub_zero, add_zero]
      exact mul_nonneg (st.swapRate_nonneg s2') (Nat.cast_nonneg _)
  · exact (thm4_cond2_realizedReward st t hs.1 s2 a d).trans
      (thm3_cond2_reward_of_pos st t s1' hs2 hs.2 a d)

/-- Specialization of `thm5_cond2_realizedReward` for any action $a \in A_s$. -/
lemma thm5_cond2_realizedReward_of_feas (st : BatterySwapStation)
    (t : ℕ) {s s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)}
    (hs : s ≤ s') {a : ℤ × ℕ} (ha : a ∈ st.feasActions s) (d : ℕ) :
    st.realizedReward t s a d ≤ st.realizedReward t s' a d := by
  apply thm5_cond2_realizedReward st t hs _ d
  rcases s with ⟨s1, s2⟩
  by_cases hs2 : s2 = 0
  · right; subst hs2; rwa [st.feasActions_absorbing, Finset.mem_singleton] at ha
  · exact Or.inl hs2

/-- Condition 3 for joint monotonicity in $(s^1_t, s^2_t)$ (`\label{Thm5}`,
`TS_Manuscript.tex:1697`): `terminalReward` is monotone non-decreasing on all of $S^1 \times S^2$.
-/
theorem thm5_cond3_terminalReward (st : BatterySwapStation) :
    Monotone st.terminalReward := by
  intro s s' hs
  rcases s with ⟨s1, s2⟩; rcases s' with ⟨s1', s2'⟩
  rw [stateLe_iff] at hs
  exact (thm4_cond3_terminalReward st s2 hs.1).trans (thm3_cond3_terminal st s1' hs.2)

end Papers.arxiv_2105_07026

end
end
