module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2108_06007.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-!
# Associated Discounted-Cost Dynamic Programming and Monotonicity

Formalization of Proposition 1 and Lemma 1
from Section III and Appendices A–B of `arXiv:2108.06007v1`:
finite-horizon value iteration convergence, Bellman's optimality equation, stationary optimal
policy existence, and monotonicity of the finite- and infinite-horizon value functions.

## Main declarations

- **Finite-horizon DP and Bellman optimality**:
  `argMin4`, `argMin3`, `argMin4_eq_toAction`, `dpValExt`, `qVal4Ext`, `dpVal`, `qVal4`,
  `dpValExt_eq_dpVal`, `optDiscValExt`, `optDiscVal`, `tendsto_dpValExt`, `tendsto_dpVal`,
  `optDiscVal_le_historyDiscountedCost`, `optDiscVal_le_discountedCost`, `optDiscVal_bellman`,
  `optDiscPolicy`, `discountedCost_optDiscPolicy`.
- **Monotonicity of value functions**:
  `dpValExt_mono_j`, `dpValExt_mono_i`, `optDiscValExt_mono_j`, `optDiscValExt_mono_i`,
  `optDiscVal_mono_j`, `optDiscVal_mono_i`.

## Source correspondence

Anchored to `AgeVSenergy.tex` (`arXiv:2108.06007v1`, Section III):

- **Proposition 1 (Eqs. (13)–(15))**:
  `dpVal`, `tendsto_dpVal`, `optDiscVal_le_discountedCost`, `optDiscVal_bellman`,
  `discountedCost_optDiscPolicy`.
- **Lemma 1 (Eqs. (16)–(17))**:
  `dpValExt_mono_j`, `dpValExt_mono_i`, `optDiscVal_mono_j`, `optDiscVal_mono_i`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory ProbabilityTheory

/-! ### Finite Argmin with Priority Tie-Breaking -/

/-- Fold-left argmin over a finite list breaking ties in favor of higher `prio`. -/
noncomputable def pickBest {α : Type*} (val : α → ℝ) (prio : α → ℕ) : α → List α → α
  | best, [] => best
  | best, x :: xs =>
    let best' := if val x < val best ∨ (val x = val best ∧ prio best < prio x) then x else best
    pickBest val prio best' xs

/-- `pickBest` attains the minimum over `best` and all elements of `xs`. -/
theorem pickBest_le {α : Type*} (val : α → ℝ) (prio : α → ℕ) (best : α) (xs : List α) :
    val (pickBest val prio best xs) ≤ val best ∧
      ∀ y ∈ xs, val (pickBest val prio best xs) ≤ val y := by
  induction xs generalizing best with
  | nil => simp [pickBest]
  | cons x xs ih =>
    dsimp [pickBest]
    set best' := if val x < val best ∨ (val x = val best ∧ prio best < prio x) then x else best
    obtain ⟨h1, h2⟩ := ih best'
    have hbest' : val best' ≤ val best ∧ val best' ≤ val x := by
      dsimp [best']
      split_ifs with h
      · rcases h with hlt | ⟨heq, _⟩
        · exact ⟨hlt.le, le_rfl⟩
        · exact ⟨heq.le, le_rfl⟩
      · push Not at h
        exact ⟨le_rfl, h.1⟩
    refine ⟨h1.trans hbest'.1, fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h1.trans hbest'.2
    · exact h2 y hy

/-- Any element tying with `pickBest` has priority at most that of `pickBest`. -/
theorem pickBest_prio {α : Type*} (val : α → ℝ) (prio : α → ℕ) (best : α) (xs : List α) :
    ∀ y ∈ best :: xs, val (pickBest val prio best xs) = val y →
      prio y ≤ prio (pickBest val prio best xs) := by
  induction xs generalizing best with
  | nil =>
    intro y hy _
    simp only [List.mem_singleton] at hy
    subst hy
    simp [pickBest]
  | cons x xs ih =>
    dsimp [pickBest]
    set best' := if val x < val best ∨ (val x = val best ∧ prio best < prio x) then x else best
    have hbest' : (val best' ≤ val best ∧ (val best' = val best → prio best ≤ prio best')) ∧
        (val best' ≤ val x ∧ (val best' = val x → prio x ≤ prio best')) := by
      dsimp [best']
      split_ifs with h
      · rcases h with hlt | ⟨heq, hpr⟩
        · exact ⟨⟨hlt.le, fun h1 ↦ absurd h1 hlt.ne⟩, ⟨le_rfl, fun _ ↦ le_rfl⟩⟩
        · exact ⟨⟨heq.le, fun _ ↦ hpr.le⟩, ⟨le_rfl, fun _ ↦ le_rfl⟩⟩
      · push Not at h
        refine ⟨⟨le_rfl, fun _ ↦ le_rfl⟩, ⟨h.1, fun h1 ↦ ?_⟩⟩
        exact h.2 h1.symm
    have h1 := (pickBest_le val prio best' xs).1
    intro y hy heq
    rcases List.mem_cons.mp hy with hy_eq | hy
    · rw [hy_eq] at heq ⊢
      have hval_eq : val (pickBest val prio best' xs) = val best' := by
        linarith [hbest'.1.1]
      exact (hbest'.1.2 (by linarith)).trans (ih best' best' List.mem_cons_self hval_eq)
    · rcases List.mem_cons.mp hy with hy_eq | hy
      · rw [hy_eq] at heq ⊢
        have hval_eq : val (pickBest val prio best' xs) = val best' := by
          linarith [hbest'.2.1]
        exact (hbest'.2.2 (by linarith)).trans (ih best' best' List.mem_cons_self hval_eq)
      · exact ih best' y (List.mem_cons_of_mem best' hy) heq

/-- Canonical 4-action minimizer breaking ties via `senseTransmit > retransmit > sleep > senseOnly`.
-/
noncomputable def argMin4 (val : StatusUpdateAction → ℝ) : StatusUpdateAction :=
  pickBest val StatusUpdateAction.priority .senseTransmit [.retransmit, .sleep, .senseOnly]

/-- `argMin4 val` achieves the global minimum of `val` over all four actions. -/
theorem argMin4_le (val : StatusUpdateAction → ℝ) (u : StatusUpdateAction) :
    val (argMin4 val) ≤ val u := by
  have h := pickBest_le val StatusUpdateAction.priority .senseTransmit
    [.retransmit, .sleep, .senseOnly]
  rcases u with _ | _ | _ | _
  · exact h.2 .sleep (by simp)
  · exact h.2 .retransmit (by simp)
  · exact h.2 .senseOnly (by simp)
  · exact h.1

/-- When `u` ties with `argMin4 val`, `argMin4 val` has at least as high priority as `u`. -/
theorem argMin4_prio (val : StatusUpdateAction → ℝ) {u : StatusUpdateAction}
    (heq : val (argMin4 val) = val u) :
    u.priority ≤ (argMin4 val).priority := by
  have h := pickBest_prio val StatusUpdateAction.priority .senseTransmit
    [.retransmit, .sleep, .senseOnly]
  have hmem : u ∈ (.senseTransmit :: [.retransmit, .sleep, .senseOnly]) := by
    cases u <;> simp
  exact h u hmem heq

/-- Canonical 3-action minimizer breaking ties via `senseTransmit > retransmit > sleep`. -/
noncomputable def argMin3 (val : ReducedAction → ℝ) : ReducedAction :=
  pickBest val ReducedAction.priority .senseTransmit [.retransmit, .sleep]

/-- `argMin3 val` achieves the global minimum of `val` over all three reduced actions. -/
theorem argMin3_le (val : ReducedAction → ℝ) (u : ReducedAction) :
    val (argMin3 val) ≤ val u := by
  have h := pickBest_le val ReducedAction.priority .senseTransmit [.retransmit, .sleep]
  rcases u with _ | _ | _
  · exact h.2 .sleep (by simp)
  · exact h.2 .retransmit (by simp)
  · exact h.1

/-- When `u : ReducedAction` ties with `argMin3 val`, `argMin3 val` has at least as high
priority as `u`. -/
theorem argMin3_prio (val : ReducedAction → ℝ) {u : ReducedAction}
    (heq : val (argMin3 val) = val u) :
    u.priority ≤ (argMin3 val).priority := by
  have h := pickBest_prio val ReducedAction.priority .senseTransmit [.retransmit, .sleep]
  have hmem : u ∈ (.senseTransmit :: [.retransmit, .sleep]) := by
    cases u <;> simp
  exact h u hmem heq

/-- If a 4-action objective agrees with a 3-action objective on `ReducedAction` and `.senseOnly`
is no better than the 3-action optimum, then `argMin4` coincides with `(argMin3 val3).toAction`. -/
theorem argMin4_eq_toAction (val4 : StatusUpdateAction → ℝ) (val3 : ReducedAction → ℝ)
    (hagree : ∀ u : ReducedAction, val4 u.toAction = val3 u)
    (hsense : val4 (argMin3 val3).toAction ≤ val4 .senseOnly) :
    argMin4 val4 = (argMin3 val3).toAction := by
  set u3 := argMin3 val3
  set u4 := argMin4 val4
  have hu3_min : ∀ v : StatusUpdateAction, val4 u3.toAction ≤ val4 v := by
    intro v
    cases v with
    | sleep => simpa only [hagree, ← ReducedAction.toAction_sleep] using argMin3_le val3 .sleep
    | retransmit =>
      simpa only [hagree, ← ReducedAction.toAction_retransmit] using
        argMin3_le val3 .retransmit
    | senseOnly => exact hsense
    | senseTransmit =>
      simpa only [hagree, ← ReducedAction.toAction_senseTransmit] using
        argMin3_le val3 .senseTransmit
  have hval_eq : val4 u4 = val4 u3.toAction :=
    le_antisymm (argMin4_le val4 u3.toAction) (hu3_min u4)
  have hu4_ne : u4 ≠ .senseOnly := by
    intro h
    have hp := argMin4_prio val4 hval_eq
    have hpr : (argMin4 val4).priority = StatusUpdateAction.senseOnly.priority :=
      congrArg StatusUpdateAction.priority h
    rw [hpr] at hp
    rcases hu3 : u3 with _ | _ | _ <;> rw [hu3] at hp <;> simp at hp
  obtain ⟨r4, hr4⟩ : ∃ r : ReducedAction, u4 = r.toAction := by
    cases hu4 : u4 with
    | sleep => exact ⟨.sleep, rfl⟩
    | retransmit => exact ⟨.retransmit, rfl⟩
    | senseOnly => exact absurd hu4 hu4_ne
    | senseTransmit => exact ⟨.senseTransmit, rfl⟩
  have hval_r4 : val4 u4 = val4 r4.toAction := congrArg val4 hr4
  have hval3_eq : val3 u3 = val3 r4 := by
    rw [← hagree u3, ← hagree r4, ← hval_eq, hval_r4]
  have hp3 : r4.priority ≤ u3.priority := argMin3_prio val3 hval3_eq
  have hp4 : u3.toAction.priority ≤ r4.toAction.priority := by
    have h := argMin4_prio val4 hval_eq
    rwa [← hr4]
  have hr_eq : u3 = r4 := by
    rcases hu3 : u3 with _ | _ | _ <;> rcases hr4' : r4 with _ | _ | _ <;>
      rw [hu3, hr4'] at hp3 hp4 <;> simp at hp3 hp4
  rw [hr4, hr_eq]

private lemma abs_argMin4_sub_le (f g : StatusUpdateAction → ℝ) :
    |f (argMin4 f) - g (argMin4 g)| ≤ ∑ u : StatusUpdateAction, |f u - g u| := by
  have hle1 : f (argMin4 f) - g (argMin4 g) ≤ f (argMin4 g) - g (argMin4 g) :=
    sub_le_sub_right (argMin4_le f (argMin4 g)) _
  have hle2 : g (argMin4 g) - f (argMin4 f) ≤ g (argMin4 f) - f (argMin4 f) :=
    sub_le_sub_right (argMin4_le g (argMin4 f)) _
  have hb1 : |f (argMin4 g) - g (argMin4 g)| ≤ ∑ u : StatusUpdateAction, |f u - g u| :=
    Finset.single_le_sum (fun u _ ↦ abs_nonneg (f u - g u)) (Finset.mem_univ (argMin4 g))
  have hb2 : |f (argMin4 f) - g (argMin4 f)| ≤ ∑ u : StatusUpdateAction, |f u - g u| :=
    Finset.single_le_sum (fun u _ ↦ abs_nonneg (f u - g u)) (Finset.mem_univ (argMin4 f))
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · exact hle1.trans ((le_abs_self _).trans hb1)
  · linarith [(neg_le_abs (f (argMin4 f) - g (argMin4 f))).trans hb2]

/-! ### Extended and Restricted Dynamic Programming Operators -/

/-- One-step 4-action Q-value on extended integer coordinates `(i, j)` for continuation value
`V : ℕ → ℕ → ℝ`. -/
@[expose]
def qVal4Ext (params : StatusUpdateParams) (α : ℝ) (V : ℕ → ℕ → ℝ) (i j : ℕ) :
    StatusUpdateAction → ℝ
  | .sleep => (j : ℝ) + α * V (i + 1) (j + 1)
  | .retransmit => (j : ℝ) + params.ω * params.eT +
      α * params.p * V (i + 1) (j + 1) + α * (1 - params.p) * V (i + 1) (i + 1)
  | .senseOnly => (j : ℝ) + params.ω * params.eS + α * V 1 (j + 1)
  | .senseTransmit => (j : ℝ) + params.ω * (params.eT + params.eS) +
      α * params.p * V 1 (j + 1) + α * (1 - params.p) * V 1 1

@[simp, grind =]
theorem qVal4Ext_sleep (params : StatusUpdateParams) (α : ℝ) (V : ℕ → ℕ → ℝ) (i j : ℕ) :
    qVal4Ext params α V i j .sleep = (j : ℝ) + α * V (i + 1) (j + 1) := rfl

@[simp, grind =]
theorem qVal4Ext_retransmit (params : StatusUpdateParams) (α : ℝ) (V : ℕ → ℕ → ℝ) (i j : ℕ) :
    qVal4Ext params α V i j .retransmit = (j : ℝ) + params.ω * params.eT +
      α * params.p * V (i + 1) (j + 1) + α * (1 - params.p) * V (i + 1) (i + 1) := rfl

@[simp, grind =]
theorem qVal4Ext_senseOnly (params : StatusUpdateParams) (α : ℝ) (V : ℕ → ℕ → ℝ) (i j : ℕ) :
    qVal4Ext params α V i j .senseOnly = (j : ℝ) + params.ω * params.eS + α * V 1 (j + 1) := rfl

@[simp, grind =]
theorem qVal4Ext_senseTransmit (params : StatusUpdateParams) (α : ℝ) (V : ℕ → ℕ → ℝ) (i j : ℕ) :
    qVal4Ext params α V i j .senseTransmit = (j : ℝ) + params.ω * (params.eT + params.eS) +
      α * params.p * V 1 (j + 1) + α * (1 - params.p) * V 1 1 := rfl

/-- Finite-horizon 4-action DP value function `J_n(i, j)` on `ℕ × ℕ`. -/
@[expose]
noncomputable def dpValExt (params : StatusUpdateParams) (α : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, i, j =>
    let q := qVal4Ext params α (dpValExt params α n) i j
    q (argMin4 q)

@[simp, grind =]
theorem dpValExt_zero (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) :
    dpValExt params α 0 i j = 0 := rfl

/-- One-step recursion for `dpValExt`. -/
theorem dpValExt_succ (params : StatusUpdateParams) (α : ℝ) (n i j : ℕ) :
    dpValExt params α (n + 1) i j =
      qVal4Ext params α (dpValExt params α n) i j
        (argMin4 (qVal4Ext params α (dpValExt params α n) i j)) := rfl

/-- Action upper bound for one-step `dpValExt`. -/
theorem dpValExt_succ_le (params : StatusUpdateParams) (α : ℝ) (n i j : ℕ)
    (u : StatusUpdateAction) :
    dpValExt params α (n + 1) i j ≤ qVal4Ext params α (dpValExt params α n) i j u :=
  argMin4_le (qVal4Ext params α (dpValExt params α n) i j) u

/-- One-step 4-action Q-value on `AoIState` for continuation value `V : AoIState → ℝ`. -/
noncomputable def qVal4 (params : StatusUpdateParams) (α : ℝ) (V : AoIState → ℝ)
    (x : AoIState) (u : StatusUpdateAction) : ℝ :=
  stageCost params x u +
    α * ∑' x' : AoIState, (transitionPMF params.p params.hp0.le params.hp1.le x u x').toReal * V x'

/-- Closed-form two-point evaluation of `qVal4`. -/
theorem qVal4_eq_explicit (params : StatusUpdateParams) (α : ℝ) (V : AoIState → ℝ)
    (x : AoIState) (u : StatusUpdateAction) :
    qVal4 params α V x u =
      stageCost params x u +
        α * ((1 - params.p) * V (x.ofNextSlotAges u.sense u.transmit true) +
          params.p * V (x.ofNextSlotAges u.sense u.transmit false)) := by
  rw [qVal4, tsum_transitionPMF_toReal_mul params.p params.hp0.le params.hp1.le x u V]

/-- `qVal4` agrees with `qVal4Ext` on valid `AoIState` coordinates. -/
theorem qVal4_eq_qVal4Ext (params : StatusUpdateParams) (α : ℝ) (V : ℕ → ℕ → ℝ)
    (x : AoIState) (u : StatusUpdateAction) :
    qVal4 params α (fun y ↦ V y.aoiT y.aoiR) x u = qVal4Ext params α V x.aoiT x.aoiR u := by
  rw [qVal4_eq_explicit]
  cases u <;>
    simp only [stageCost_apply, stageEnergy_sleep, stageEnergy_retransmit, stageEnergy_senseOnly,
      stageEnergy_senseTransmit, StatusUpdateAction.sense_sleep,
      StatusUpdateAction.sense_retransmit, StatusUpdateAction.sense_senseOnly,
      StatusUpdateAction.sense_senseTransmit, StatusUpdateAction.transmit_sleep,
      StatusUpdateAction.transmit_retransmit, StatusUpdateAction.transmit_senseOnly,
      StatusUpdateAction.transmit_senseTransmit, AoIState.ofNextSlotAges_sleep,
      AoIState.ofNextSlotAges_retransmit_fail, AoIState.ofNextSlotAges_retransmit_succ,
      AoIState.ofNextSlotAges_senseOnly, AoIState.ofNextSlotAges_senseTransmit_fail,
      AoIState.ofNextSlotAges_senseTransmit_succ, AoIState.stepSleep_aoiT,
      AoIState.stepSleep_aoiR, AoIState.stepRetransmitSucc_aoiT,
      AoIState.stepRetransmitSucc_aoiR, AoIState.stepSenseOnly_aoiT,
      AoIState.stepSenseOnly_aoiR, AoIState.init_aoiT, AoIState.init_aoiR,
      qVal4Ext_sleep, qVal4Ext_retransmit,
      qVal4Ext_senseOnly, qVal4Ext_senseTransmit] <;>
    ring

/-- Finite-horizon 4-action DP value function `J_n(x)` on `AoIState`. -/
@[expose]
noncomputable def dpVal (params : StatusUpdateParams) (α : ℝ) (n : ℕ) (x : AoIState) : ℝ :=
  dpValExt params α n x.aoiT x.aoiR

/-- `dpVal` agrees with `dpValExt` on `(x.aoiT, x.aoiR)`. -/
theorem dpValExt_eq_dpVal (params : StatusUpdateParams) (α : ℝ) (n : ℕ) (x : AoIState) :
    dpValExt params α n x.aoiT x.aoiR = dpVal params α n x := rfl

@[simp, grind =]
theorem dpVal_zero (params : StatusUpdateParams) (α : ℝ) (x : AoIState) :
    dpVal params α 0 x = 0 := rfl

/-- One-step recursion for `dpVal`. -/
theorem dpVal_succ (params : StatusUpdateParams) (α : ℝ) (n : ℕ) (x : AoIState) :
    dpVal params α (n + 1) x =
      qVal4 params α (dpVal params α n) x
        (argMin4 (qVal4 params α (dpVal params α n) x)) := by
  have hfun : qVal4 params α (dpVal params α n) x =
      qVal4Ext params α (dpValExt params α n) x.aoiT x.aoiR := by
    ext u
    exact qVal4_eq_qVal4Ext params α (dpValExt params α n) x u
  rw [dpVal, dpValExt_succ, hfun]

/-- Action upper bound for one-step `dpVal`. -/
theorem dpVal_succ_le (params : StatusUpdateParams) (α : ℝ) (n : ℕ) (x : AoIState)
    (u : StatusUpdateAction) :
    dpVal params α (n + 1) x ≤ qVal4 params α (dpVal params α n) x u := by
  have hq : qVal4 params α (dpVal params α n) x u =
      qVal4Ext params α (dpValExt params α n) x.aoiT x.aoiR u :=
    qVal4_eq_qVal4Ext params α (dpValExt params α n) x u
  rw [dpVal, hq]
  exact dpValExt_succ_le params α n x.aoiT x.aoiR u

/-! ### Finite-Horizon Optimality and Uniform Convergence of DP -/

/-- Finite-horizon `n`-stage discounted expected cost under a general history-dependent policy. -/
noncomputable def finiteHorizonHistoryCost (params : StatusUpdateParams) (α : ℝ)
    (π : HistoryPolicy) (x₀ : AoIState) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, α ^ k * historyStageExpectedCost params π x₀ k

private lemma historyDistAt_one_step (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : HistoryPolicy) (x₀ : AoIState) (m : ℕ) :
    historyDistAt p hp0 hp1 π x₀ (m + 1) =
      (π [] x₀).bind fun u ↦
        (transitionPMF p hp0 hp1 x₀ u).bind fun x₁ ↦
          (historyDistAt p hp0 hp1 (π.shift x₀ u) x₁ m).bind fun hx ↦
            PMF.pure ((x₀, u) :: hx.1, hx.2) := by
  induction m with
  | zero =>
    simp [historyDistAt_zero, historyDistAt_succ, PMF.pure_bind]
  | succ k ih =>
    rw [historyDistAt_succ, ih]
    simp only [PMF.bind_bind]
    congr 1
    ext u
    congr 1
    ext x₁
    simp only [historyDistAt_succ, PMF.bind_bind, PMF.pure_bind]
    rfl

private lemma eq_of_pure_ne_zero' {α : Type*} {a b : α} (h : PMF.pure a b ≠ 0) : b = a := by
  classical
  by_contra hne
  exact h (by simp [PMF.pure_apply, hne])

private lemma exists_ne_zero_of_bind_ne_zero' {α β : Type*} {p : PMF α} {f : α → PMF β}
    {b : β} (hb : (p.bind f) b ≠ 0) : ∃ a, p a ≠ 0 ∧ f a b ≠ 0 := by
  by_contra h
  push Not at h
  apply hb
  rw [PMF.bind_apply, tsum_eq_zero_iff]
  intro a
  by_cases ha : p a = 0
  · simp [ha]
  · simp [h a ha]

private lemma historyStageExpectedCost_succ (params : StatusUpdateParams)
    (π : HistoryPolicy) (x₀ : AoIState) (m : ℕ) :
    historyStageExpectedCost params π x₀ (m + 1) =
      ∑' u : StatusUpdateAction, (π [] x₀ u).toReal *
        ∑' x₁ : AoIState, (transitionPMF params.p params.hp0.le params.hp1.le x₀ u x₁).toReal *
          historyStageExpectedCost params (π.shift x₀ u) x₁ m := by
  set p := params.p
  have hp0 := params.hp0.le
  have hp1 := params.hp1.le
  set f : (List (AoIState × StatusUpdateAction) × AoIState) → ℝ :=
    fun hx ↦ ∑' u : StatusUpdateAction, (π hx.1 hx.2 u).toReal * stageCost params hx.2 u
  have hf_bdd : ∀ hx : List (AoIState × StatusUpdateAction) × AoIState,
      hx.2.aoiR ≤ x₀.aoiR + (m + 1) →
      |f hx| ≤ (x₀.aoiR + (m + 1) : ℝ) + params.ω * (params.eS + params.eT) := by
    intro hx haoi
    rw [abs_of_nonneg (tsum_nonneg fun u ↦
      mul_nonneg ENNReal.toReal_nonneg (stageCost_nonneg params hx.2 u))]
    calc
      f hx ≤ ∑' u : StatusUpdateAction,
          (π hx.1 hx.2 u).toReal *
            ((x₀.aoiR + (m + 1) : ℝ) + params.ω * (params.eS + params.eT)) := by
        refine Summable.tsum_le_tsum (fun u ↦ ?_) Summable.of_finite Summable.of_finite
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hcast : (hx.2.aoiR : ℝ) ≤ (x₀.aoiR + (m + 1) : ℝ) := by exact_mod_cast haoi
        linarith [stageCost_le params hx.2 u]
      _ = (x₀.aoiR + (m + 1) : ℝ) + params.ω * (params.eS + params.eT) := by
        rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (π hx.1 hx.2).apply_ne_top,
          (π hx.1 hx.2).tsum_coe, ENNReal.toReal_one, one_mul]
  have hM3 : ∀ u : StatusUpdateAction,
      ∀ x₁ : AoIState, transitionPMF p hp0 hp1 x₀ u x₁ ≠ 0 →
        ∀ hx₁ : List (AoIState × StatusUpdateAction) × AoIState,
          historyDistAt p hp0 hp1 (π.shift x₀ u) x₁ m hx₁ ≠ 0 →
            ∀ hx₂ : List (AoIState × StatusUpdateAction) × AoIState,
              PMF.pure ((x₀, u) :: hx₁.1, hx₁.2) hx₂ ≠ 0 →
                |f hx₂| ≤ (x₀.aoiR + (m + 1) : ℝ) + params.ω * (params.eS + params.eT) := by
    intro u x₁ hx₁_tr hx₁ hhx₁ hx₂ hhx₂
    obtain rfl := eq_of_pure_ne_zero' hhx₂
    have hx₁_aoi : hx₁.2.aoiR ≤ x₁.aoiR + m := (historyDistAt_support_inv hhx₁).2
    have hx₁_step : x₁.aoiR ≤ x₀.aoiR + 1 := transitionPMF_support_aoiR_le hx₁_tr
    exact hf_bdd _ (by dsimp only; omega)
  have hM2 : ∀ u : StatusUpdateAction,
      ∀ x₁ : AoIState, transitionPMF p hp0 hp1 x₀ u x₁ ≠ 0 →
        ∀ hx : List (AoIState × StatusUpdateAction) × AoIState,
          ((historyDistAt p hp0 hp1 (π.shift x₀ u) x₁ m).bind fun hx₁ ↦
            PMF.pure ((x₀, u) :: hx₁.1, hx₁.2)) hx ≠ 0 →
              |f hx| ≤ (x₀.aoiR + (m + 1) : ℝ) + params.ω * (params.eS + params.eT) := by
    intro u x₁ hx₁_tr hx hhx
    obtain ⟨hx_pair, hhx₁, hhx₂⟩ := exists_ne_zero_of_bind_ne_zero' hhx
    exact hM3 u x₁ hx₁_tr hx_pair hhx₁ hx hhx₂
  have hM1 : ∀ u : StatusUpdateAction,
      ∀ hx : List (AoIState × StatusUpdateAction) × AoIState,
        ((transitionPMF p hp0 hp1 x₀ u).bind fun x₁ ↦
          (historyDistAt p hp0 hp1 (π.shift x₀ u) x₁ m).bind fun hx₁ ↦
            PMF.pure ((x₀, u) :: hx₁.1, hx₁.2)) hx ≠ 0 →
              |f hx| ≤ (x₀.aoiR + (m + 1) : ℝ) + params.ω * (params.eS + params.eT) := by
    intro u hx hhx
    obtain ⟨x₁, hx₁_tr, hhx₁⟩ := exists_ne_zero_of_bind_ne_zero' hhx
    exact hM2 u x₁ hx₁_tr hx hhx₁
  rw [historyStageExpectedCost_def, historyDistAt_one_step p hp0 hp1 π x₀ m]
  rw [tsum_pmfBind_toReal_mul_of_bdd _ _ f
    (M := (x₀.aoiR + (m + 1) : ℝ) + params.ω * (params.eS + params.eT))
    (fun u hx _ hhx ↦ hM1 u hx hhx)]
  refine tsum_congr fun u ↦ ?_
  congr 1
  rw [tsum_pmfBind_toReal_mul_of_bdd _ _ f
    (M := (x₀.aoiR + (m + 1) : ℝ) + params.ω * (params.eS + params.eT))
    (fun x₁ hx hx₁_tr hhx ↦ hM2 u x₁ hx₁_tr hx hhx)]
  refine tsum_congr fun x₁ ↦ ?_
  by_cases hx₁_tr : transitionPMF p hp0 hp1 x₀ u x₁ = 0
  · simp [p, hx₁_tr]
  · congr 1
    rw [tsum_pmfBind_toReal_mul_of_bdd _ _ f
      (M := (x₀.aoiR + (m + 1) : ℝ) + params.ω * (params.eS + params.eT))
      (fun hx₁ hx₂ hhx₁ hhx₂ ↦ hM3 u x₁ hx₁_tr hx₁ hhx₁ hx₂ hhx₂)]
    refine tsum_congr fun hx₁ ↦ ?_
    have hpure : (∑' hx₂ : List (AoIState × StatusUpdateAction) × AoIState,
        (PMF.pure ((x₀, u) :: hx₁.1, hx₁.2) hx₂).toReal * f hx₂) =
        f ((x₀, u) :: hx₁.1, hx₁.2) := by
      classical
      have hrew : (fun hx₂ : List (AoIState × StatusUpdateAction) × AoIState ↦
          (PMF.pure ((x₀, u) :: hx₁.1, hx₁.2) hx₂).toReal * f hx₂) =
          fun hx₂ ↦ if hx₂ = ((x₀, u) :: hx₁.1, hx₁.2) then
            f ((x₀, u) :: hx₁.1, hx₁.2) else 0 := by
        ext hx₂
        rw [PMF.pure_apply]
        split_ifs with h <;> simp [h]
      rw [hrew, tsum_ite_eq]
    rw [hpure]
    rfl

private lemma finiteHorizonHistoryCost_succ (params : StatusUpdateParams) {α : ℝ}
    (π : HistoryPolicy) (x₀ : AoIState) (m : ℕ) :
    finiteHorizonHistoryCost params α π x₀ (m + 1) =
      ∑' u : StatusUpdateAction, (π [] x₀ u).toReal *
        (stageCost params x₀ u +
          α * ∑' x₁ : AoIState,
            (transitionPMF params.p params.hp0.le params.hp1.le x₀ u x₁).toReal *
              finiteHorizonHistoryCost params α (π.shift x₀ u) x₁ m) := by
  rw [finiteHorizonHistoryCost, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, pow_succ', mul_assoc]
  have hzero : historyStageExpectedCost params π x₀ 0 =
      ∑' u : StatusUpdateAction, (π [] x₀ u).toReal * stageCost params x₀ u := by
    classical
    rw [historyStageExpectedCost_def]
    have hrew : (fun hx : List (AoIState × StatusUpdateAction) × AoIState ↦
        (historyDistAt params.p params.hp0.le params.hp1.le π x₀ 0 hx).toReal *
          ∑' u : StatusUpdateAction, (π hx.1 hx.2 u).toReal * stageCost params hx.2 u) =
        fun hx ↦ if hx = ([], x₀) then
          ∑' u : StatusUpdateAction, (π [] x₀ u).toReal * stageCost params x₀ u else 0 := by
      ext hx
      rw [historyDistAt_zero, PMF.pure_apply]
      split_ifs with h <;> simp [h]
    rw [hrew, tsum_ite_eq]
  rw [hzero]
  have hsum_tail : (∑ k ∈ Finset.range m,
      α * (α ^ k * historyStageExpectedCost params π x₀ (k + 1))) =
      ∑' u : StatusUpdateAction, (π [] x₀ u).toReal *
        (α * ∑' x₁ : AoIState,
          (transitionPMF params.p params.hp0.le params.hp1.le x₀ u x₁).toReal *
            finiteHorizonHistoryCost params α (π.shift x₀ u) x₁ m) := by
    simp_rw [historyStageExpectedCost_succ]
    have hcongr1 : (∑ k ∈ Finset.range m, α * (α ^ k * ∑' u : StatusUpdateAction,
        (π [] x₀ u).toReal *
          ∑' x₁ : AoIState,
            (transitionPMF params.p params.hp0.le params.hp1.le x₀ u x₁).toReal *
              historyStageExpectedCost params (π.shift x₀ u) x₁ k)) =
        ∑ k ∈ Finset.range m, ∑ u : StatusUpdateAction,
          (π [] x₀ u).toReal * (α * (α ^ k *
            ∑' x₁ : AoIState,
              (transitionPMF params.p params.hp0.le params.hp1.le x₀ u x₁).toReal *
                historyStageExpectedCost params (π.shift x₀ u) x₁ k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [tsum_fintype, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    rw [hcongr1, Finset.sum_comm, tsum_fintype]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    have hL : ∀ k : ℕ, (∑' x₁ : AoIState,
        (transitionPMF params.p params.hp0.le params.hp1.le x₀ u x₁).toReal *
          historyStageExpectedCost params (π.shift x₀ u) x₁ k) =
        (1 - params.p) * historyStageExpectedCost params (π.shift x₀ u)
          (x₀.ofNextSlotAges u.sense u.transmit true) k +
        params.p * historyStageExpectedCost params (π.shift x₀ u)
          (x₀.ofNextSlotAges u.sense u.transmit false) k := fun k ↦
      tsum_transitionPMF_toReal_mul params.p params.hp0.le params.hp1.le x₀ u
        (fun x₁ ↦ historyStageExpectedCost params (π.shift x₀ u) x₁ k)
    have hR : (∑' x₁ : AoIState,
        (transitionPMF params.p params.hp0.le params.hp1.le x₀ u x₁).toReal *
          finiteHorizonHistoryCost params α (π.shift x₀ u) x₁ m) =
        (1 - params.p) * finiteHorizonHistoryCost params α (π.shift x₀ u)
          (x₀.ofNextSlotAges u.sense u.transmit true) m +
        params.p * finiteHorizonHistoryCost params α (π.shift x₀ u)
          (x₀.ofNextSlotAges u.sense u.transmit false) m :=
      tsum_transitionPMF_toReal_mul params.p params.hp0.le params.hp1.le x₀ u
        (fun x₁ ↦ finiteHorizonHistoryCost params α (π.shift x₀ u) x₁ m)
    rw [hR]
    simp_rw [hL]
    simp only [finiteHorizonHistoryCost, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum_tail, ← Summable.tsum_add Summable.of_finite Summable.of_finite]
  refine tsum_congr fun u ↦ ?_
  ring

/-- `dpVal params α n x₀` lower-bounds the `n`-stage discounted expected cost of every
history-dependent policy `π`. -/
theorem dpVal_le_finiteHorizonHistoryCost (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (π : HistoryPolicy) (x₀ : AoIState) (n : ℕ) :
    dpVal params α n x₀ ≤ finiteHorizonHistoryCost params α π x₀ n := by
  induction n generalizing π x₀ with
  | zero => simp [finiteHorizonHistoryCost]
  | succ m ih =>
    rw [finiteHorizonHistoryCost_succ]
    have hstep : ∑' u : StatusUpdateAction, (π [] x₀ u).toReal * dpVal params α (m + 1) x₀ ≤
        ∑' u : StatusUpdateAction, (π [] x₀ u).toReal *
          (stageCost params x₀ u +
            α * ∑' x₁ : AoIState,
              (transitionPMF params.p params.hp0.le params.hp1.le x₀ u x₁).toReal *
                finiteHorizonHistoryCost params α (π.shift x₀ u) x₁ m) := by
      refine Summable.tsum_le_tsum (fun u ↦ ?_) Summable.of_finite Summable.of_finite
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hbell := dpVal_succ_le params α m x₀ u
      have hcont : ∑' x₁ : AoIState,
          (transitionPMF params.p params.hp0.le params.hp1.le x₀ u x₁).toReal *
            dpVal params α m x₁ ≤
          ∑' x₁ : AoIState,
          (transitionPMF params.p params.hp0.le params.hp1.le x₀ u x₁).toReal *
            finiteHorizonHistoryCost params α (π.shift x₀ u) x₁ m := by
        rw [tsum_transitionPMF_toReal_mul, tsum_transitionPMF_toReal_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (ih (π.shift x₀ u) _) (sub_nonneg.mpr params.hp1.le))
          (mul_le_mul_of_nonneg_left (ih (π.shift x₀ u) _) params.hp0.le)
      rw [qVal4] at hbell
      linarith [mul_le_mul_of_nonneg_left hcont hα0]
    have hconst : (∑' u : StatusUpdateAction, (π [] x₀ u).toReal * dpVal params α (m + 1) x₀) =
        dpVal params α (m + 1) x₀ := by
      rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (π [] x₀).apply_ne_top,
        (π [] x₀).tsum_coe, ENNReal.toReal_one, one_mul]
    linarith

private lemma abs_convex_comb_le {p α a b C : ℝ} (hp0 : 0 ≤ p) (hp1 : 0 ≤ 1 - p) (hα0 : 0 ≤ α)
    (ha : α * |a| ≤ C) (hb : α * |b| ≤ C) :
    |p * (α * a) + (1 - p) * (α * b)| ≤ C := by
  calc
    |p * (α * a) + (1 - p) * (α * b)|
      ≤ p * (α * |a|) + (1 - p) * (α * |b|) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hα0]
        · rw [abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hα0]
    _ ≤ p * C + (1 - p) * C :=
        add_le_add (mul_le_mul_of_nonneg_left ha hp0) (mul_le_mul_of_nonneg_left hb hp1)
    _ = C := by ring

private lemma abs_dpValExt_succ_sub_le (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (n i j : ℕ) :
    |dpValExt params α (n + 1) i j - dpValExt params α n i j| ≤
      α ^ n * ((max i j : ℝ) + n + params.ω * (params.eS + params.eT)) := by
  induction n generalizing i j with
  | zero =>
    simp only [dpValExt_zero, sub_zero, pow_zero, Nat.cast_zero, add_zero, one_mul]
    have hle : dpValExt params α 1 i j ≤ (max i j : ℝ) + params.ω * (params.eS + params.eT) := by
      calc
        dpValExt params α 1 i j ≤ qVal4Ext params α (dpValExt params α 0) i j .sleep :=
          dpValExt_succ_le params α 0 i j .sleep
        _ = (j : ℝ) := by simp
        _ ≤ (max i j : ℝ) + params.ω * (params.eS + params.eT) := by
          have hij : (j : ℝ) ≤ (max i j : ℝ) := by exact_mod_cast le_max_right i j
          linarith [mul_nonneg params.hω.le (add_nonneg params.heS params.heT.le)]
    have hnonneg : 0 ≤ dpValExt params α 1 i j := by
      have hωS : 0 ≤ params.ω * params.eS := mul_nonneg params.hω.le params.heS
      have hωT : 0 ≤ params.ω * params.eT := mul_nonneg params.hω.le params.heT.le
      rw [dpValExt_succ]
      cases argMin4 (qVal4Ext params α (dpValExt params α 0) i j) <;>
        simp only [qVal4Ext_sleep, qVal4Ext_retransmit, qVal4Ext_senseOnly,
          qVal4Ext_senseTransmit, dpValExt_zero, mul_zero, add_zero] <;>
        linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [abs_of_nonneg hnonneg]
    exact hle
  | succ m ih =>
    set f := qVal4Ext params α (dpValExt params α (m + 1)) i j
    set g := qVal4Ext params α (dpValExt params α m) i j
    have hp0 := params.hp0.le
    have hp1 : 0 ≤ 1 - params.p := sub_nonneg.mpr params.hp1.le
    have hstep_bound : ∀ a b : ℕ, max a b ≤ max i j + 1 →
        α * |dpValExt params α (m + 1) a b - dpValExt params α m a b| ≤
          α ^ (m + 1) * ((max i j : ℝ) + (m + 1) + params.ω * (params.eS + params.eT)) := by
      intro a b hab
      have h1 := ih a b
      have hcast : (max a b : ℝ) ≤ (max i j : ℝ) + 1 := by exact_mod_cast hab
      calc
        α * |dpValExt params α (m + 1) a b - dpValExt params α m a b|
          ≤ α * (α ^ m * ((max a b : ℝ) + m + params.ω * (params.eS + params.eT))) :=
            mul_le_mul_of_nonneg_left h1 hα0
        _ ≤ α * (α ^ m * ((max i j : ℝ) + 1 + m + params.ω * (params.eS + params.eT))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hα0 m)) hα0
        _ = α ^ (m + 1) * ((max i j : ℝ) + (m + 1) + params.ω * (params.eS + params.eT)) := by
            ring
    have hdiff : ∀ u : StatusUpdateAction,
        |f u - g u| ≤
          α ^ (m + 1) * ((max i j : ℝ) + (m + 1) + params.ω * (params.eS + params.eT)) := by
      intro u
      cases u with
      | sleep =>
        have hrew : f .sleep - g .sleep =
            α * (dpValExt params α (m + 1) (i + 1) (j + 1) -
              dpValExt params α m (i + 1) (j + 1)) := by
          simp only [f, g, qVal4Ext_sleep]
          ring
        rw [hrew, abs_mul, abs_of_nonneg hα0]
        exact hstep_bound (i + 1) (j + 1) (by omega)
      | retransmit =>
        have hrew : f .retransmit - g .retransmit =
            params.p * (α * (dpValExt params α (m + 1) (i + 1) (j + 1) -
              dpValExt params α m (i + 1) (j + 1))) +
            (1 - params.p) * (α * (dpValExt params α (m + 1) (i + 1) (i + 1) -
              dpValExt params α m (i + 1) (i + 1))) := by
          simp only [f, g, qVal4Ext_retransmit]
          ring
        rw [hrew]
        exact abs_convex_comb_le hp0 hp1 hα0
          (hstep_bound (i + 1) (j + 1) (by omega)) (hstep_bound (i + 1) (i + 1) (by omega))
      | senseOnly =>
        have hrew : f .senseOnly - g .senseOnly =
            α * (dpValExt params α (m + 1) 1 (j + 1) - dpValExt params α m 1 (j + 1)) := by
          simp only [f, g, qVal4Ext_senseOnly]
          ring
        rw [hrew, abs_mul, abs_of_nonneg hα0]
        exact hstep_bound 1 (j + 1) (by omega)
      | senseTransmit =>
        have hrew : f .senseTransmit - g .senseTransmit =
            params.p * (α * (dpValExt params α (m + 1) 1 (j + 1) -
              dpValExt params α m 1 (j + 1))) +
            (1 - params.p) * (α * (dpValExt params α (m + 1) 1 1 -
              dpValExt params α m 1 1)) := by
          simp only [f, g, qVal4Ext_senseTransmit]
          ring
        rw [hrew]
        exact abs_convex_comb_le hp0 hp1 hα0
          (hstep_bound 1 (j + 1) (by omega)) (hstep_bound 1 1 (by omega))
    have hle1 : dpValExt params α (m + 2) i j - dpValExt params α (m + 1) i j ≤
        f (argMin4 g) - g (argMin4 g) :=
      sub_le_sub_right (dpValExt_succ_le params α (m + 1) i j (argMin4 g)) _
    have hle2 : dpValExt params α (m + 1) i j - dpValExt params α (m + 2) i j ≤
        g (argMin4 f) - f (argMin4 f) :=
      sub_le_sub_right (dpValExt_succ_le params α m i j (argMin4 f)) _
    have hb1 := hdiff (argMin4 g)
    have hb2 := hdiff (argMin4 f)
    push_cast at hb1 hb2 ⊢
    rw [abs_sub_le_iff]
    refine ⟨hle1.trans ((le_abs_self _).trans hb1), ?_⟩
    linarith [neg_le_abs (f (argMin4 f) - g (argMin4 f))]

private lemma cauchySeq_dpValExt (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    CauchySeq (fun n ↦ dpValExt params α n i j) := by
  set C := (max i j : ℝ) + params.ω * (params.eS + params.eT)
  have hnorm : ‖α‖ < 1 := by
    rw [Real.norm_of_nonneg hα0]
    exact hα1
  have hsum : Summable (fun n : ℕ ↦ α ^ n * (C + n)) := by
    have h1 : (fun n : ℕ ↦ α ^ n * (C + n)) = fun n : ℕ ↦ C * α ^ n + (n : ℝ) * α ^ n := by
      ext n
      ring
    rw [h1]
    exact ((summable_geometric_of_lt_one hα0 hα1).mul_left C).add
      (by simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm)
  refine cauchySeq_of_summable_dist ?_
  refine Summable.of_nonneg_of_le (fun n ↦ dist_nonneg) (fun n ↦ ?_) hsum
  rw [Real.dist_eq, abs_sub_comm]
  simpa only [C, add_assoc, add_comm (params.ω * (params.eS + params.eT)) (n : ℝ)] using
    abs_dpValExt_succ_sub_le params hα0 n i j

/-- Optimal infinite-horizon `α`-discounted value function `J_α(i, j)` on `ℕ × ℕ`. -/
@[expose]
noncomputable def optDiscValExt (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ dpValExt params α n i j)

theorem optDiscValExt_def (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) :
    optDiscValExt params α i j =
      Filter.limUnder Filter.atTop (fun n ↦ dpValExt params α n i j) := rfl

/-- Optimal infinite-horizon `α`-discounted value function `J_α(x)` on `AoIState`. -/
@[expose]
noncomputable def optDiscVal (params : StatusUpdateParams) (α : ℝ) (x : AoIState) : ℝ :=
  optDiscValExt params α x.aoiT x.aoiR

theorem optDiscVal_def (params : StatusUpdateParams) (α : ℝ) (x : AoIState) :
    optDiscVal params α x = optDiscValExt params α x.aoiT x.aoiR := rfl

/-- `optDiscValExt` agrees with `optDiscVal` on `(x.aoiT, x.aoiR)`. -/
theorem optDiscValExt_eq_optDiscVal (params : StatusUpdateParams) (α : ℝ) (x : AoIState) :
    optDiscValExt params α x.aoiT x.aoiR = optDiscVal params α x := rfl

/-- Finite-horizon extended DP value iteration converges to `optDiscValExt`. -/
theorem tendsto_dpValExt (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    Filter.Tendsto (fun n ↦ dpValExt params α n i j) Filter.atTop
      (nhds (optDiscValExt params α i j)) :=
  (cauchySeq_dpValExt params hα0 hα1 i j).tendsto_limUnder

/-- Finite-horizon DP value iteration converges to `optDiscVal`. -/
theorem tendsto_dpVal (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x : AoIState) :
    Filter.Tendsto (fun n ↦ dpVal params α n x) Filter.atTop
      (nhds (optDiscVal params α x)) :=
  tendsto_dpValExt params hα0 hα1 x.aoiT x.aoiR

private lemma dpValExt_nonneg (params : StatusUpdateParams) {α : ℝ} (hα0 : 0 ≤ α)
    (n i j : ℕ) : 0 ≤ dpValExt params α n i j := by
  induction n generalizing i j with
  | zero => simp
  | succ m ih =>
    have hp0 := params.hp0.le
    have hp1 : 0 ≤ 1 - params.p := sub_nonneg.mpr params.hp1.le
    have hωS : 0 ≤ params.ω * params.eS := mul_nonneg params.hω.le params.heS
    have hωT : 0 ≤ params.ω * params.eT := mul_nonneg params.hω.le params.heT.le
    have hωTS : 0 ≤ params.ω * (params.eT + params.eS) :=
      mul_nonneg params.hω.le (add_nonneg params.heT.le params.heS)
    rw [dpValExt_succ]
    cases argMin4 (qVal4Ext params α (dpValExt params α m) i j) <;>
      simp only [qVal4Ext_sleep, qVal4Ext_retransmit, qVal4Ext_senseOnly, qVal4Ext_senseTransmit]
    · exact add_nonneg (Nat.cast_nonneg j) (mul_nonneg hα0 (ih _ _))
    · exact add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg j) hωT)
        (mul_nonneg (mul_nonneg hα0 hp0) (ih _ _))) (mul_nonneg (mul_nonneg hα0 hp1) (ih _ _))
    · exact add_nonneg (add_nonneg (Nat.cast_nonneg j) hωS) (mul_nonneg hα0 (ih _ _))
    · exact add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg j) hωTS)
        (mul_nonneg (mul_nonneg hα0 hp0) (ih _ _))) (mul_nonneg (mul_nonneg hα0 hp1) (ih _ _))

/-- `optDiscVal` is nonnegative on every state. -/
theorem optDiscVal_nonneg (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x : AoIState) :
    0 ≤ optDiscVal params α x :=
  ge_of_tendsto (tendsto_dpVal params hα0 hα1 x)
    (Filter.Eventually.of_forall fun n ↦ dpValExt_nonneg params hα0 n x.aoiT x.aoiR)

/-- `optDiscVal params α x₀` lower-bounds the infinite-horizon discounted cost of every
history-dependent policy. -/
theorem optDiscVal_le_historyDiscountedCost (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (π : HistoryPolicy) (x₀ : AoIState) :
    optDiscVal params α x₀ ≤ historyDiscountedCost params α π x₀ := by
  have hle : ∀ n, dpVal params α n x₀ ≤ historyDiscountedCost params α π x₀ := by
    intro n
    refine (dpVal_le_finiteHorizonHistoryCost params hα0 π x₀ n).trans ?_
    exact (summable_historyDiscountedCost params hα0 hα1 π x₀).sum_le_tsum (Finset.range n)
      fun k _ ↦ mul_nonneg (pow_nonneg hα0 k) (historyStageExpectedCost_nonneg params π x₀ k)
  exact le_of_tendsto (tendsto_dpVal params hα0 hα1 x₀) (Filter.Eventually.of_forall hle)

/-- `optDiscVal params α x₀` lower-bounds the infinite-horizon discounted cost of every
Markov policy. -/
theorem optDiscVal_le_discountedCost (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (π : MarkovPolicy) (x₀ : AoIState) :
    optDiscVal params α x₀ ≤ discountedCost params α π x₀ := by
  rw [discountedCost_eq_historyDiscountedCost]
  exact optDiscVal_le_historyDiscountedCost params hα0 hα1 π.toHistoryPolicy x₀

/-- Uniform upper bound on `optDiscVal params α x₀`. -/
theorem optDiscVal_le (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x₀ : AoIState) :
    optDiscVal params α x₀ ≤
      (1 / (1 - α)) * ((x₀.aoiR : ℝ) + params.ω * (params.eS + params.eT) + α / (1 - α)) :=
  (optDiscVal_le_discountedCost params hα0 hα1 (fun _ _ ↦ PMF.pure .sleep) x₀).trans
    (discountedCost_le params hα0 hα1 _ x₀)

/-- Pointwise convergence of finite-horizon extended Q-values to infinite-horizon Q-values. -/
theorem tendsto_qVal4Ext (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) (u : StatusUpdateAction) :
    Filter.Tendsto (fun n ↦ qVal4Ext params α (dpValExt params α n) i j u) Filter.atTop
      (nhds (qVal4Ext params α (optDiscValExt params α) i j u)) := by
  have ht := fun a b ↦ tendsto_dpValExt params hα0 hα1 a b
  cases u with
  | sleep =>
    simpa only [qVal4Ext_sleep] using tendsto_const_nhds.add ((ht (i + 1) (j + 1)).const_mul α)
  | retransmit =>
    simpa only [qVal4Ext_retransmit] using
      (tendsto_const_nhds.add ((ht (i + 1) (j + 1)).const_mul (α * params.p))).add
        ((ht (i + 1) (i + 1)).const_mul (α * (1 - params.p)))
  | senseOnly =>
    simpa only [qVal4Ext_senseOnly] using tendsto_const_nhds.add ((ht 1 (j + 1)).const_mul α)
  | senseTransmit =>
    simpa only [qVal4Ext_senseTransmit] using
      (tendsto_const_nhds.add ((ht 1 (j + 1)).const_mul (α * params.p))).add
        ((ht 1 1).const_mul (α * (1 - params.p)))

/-- Extended Bellman optimality equation on `ℕ × ℕ`. -/
theorem optDiscValExt_bellman (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    optDiscValExt params α i j =
      qVal4Ext params α (optDiscValExt params α) i j
        (argMin4 (qVal4Ext params α (optDiscValExt params α) i j)) := by
  set f := qVal4Ext params α (optDiscValExt params α) i j
  have hlim : Filter.Tendsto
      (fun n ↦ qVal4Ext params α (dpValExt params α n) i j
        (argMin4 (qVal4Ext params α (dpValExt params α n) i j)))
      Filter.atTop (nhds (f (argMin4 f))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsum_zero : ∀ s : Finset StatusUpdateAction, Filter.Tendsto
        (fun n ↦ ∑ u ∈ s, |qVal4Ext params α (dpValExt params α n) i j u - f u|)
        Filter.atTop (nhds 0) := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        have ha_lim : Filter.Tendsto
            (fun n ↦ |qVal4Ext params α (dpValExt params α n) i j a - f a|)
            Filter.atTop (nhds 0) := by
          simpa only [Real.norm_eq_abs] using
            tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_qVal4Ext params hα0 hα1 i j a)
        simpa [Finset.sum_insert ha] using ha_lim.add ih
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) (hsum_zero Finset.univ)
    simpa only [Real.norm_eq_abs] using
      abs_argMin4_sub_le (qVal4Ext params α (dpValExt params α n) i j) f
  have hshift : Filter.Tendsto (fun n ↦ dpValExt params α (n + 1) i j) Filter.atTop
      (nhds (optDiscValExt params α i j)) :=
    (tendsto_dpValExt params hα0 hα1 i j).comp (Filter.tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hshift hlim

/-- Bellman optimality equation for `J_α(x)` on `AoIState`. -/
theorem optDiscVal_bellman (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x : AoIState) :
    optDiscVal params α x =
      qVal4 params α (optDiscVal params α) x
        (argMin4 (qVal4 params α (optDiscVal params α) x)) := by
  have hfun : qVal4 params α (optDiscVal params α) x =
      qVal4Ext params α (optDiscValExt params α) x.aoiT x.aoiR := by
    ext u
    exact qVal4_eq_qVal4Ext params α (optDiscValExt params α) x u
  rw [optDiscVal, optDiscValExt_bellman params hα0 hα1 x.aoiT x.aoiR, hfun]

/-- Action upper bound in Bellman's equation: `J_α(x) ≤ Q_α(x, u)` for every `u ∈ U`. -/
theorem optDiscVal_le_qVal4 (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x : AoIState) (u : StatusUpdateAction) :
    optDiscVal params α x ≤ qVal4 params α (optDiscVal params α) x u := by
  rw [optDiscVal_bellman params hα0 hα1 x]
  exact argMin4_le (qVal4 params α (optDiscVal params α) x) u

/-- Canonical Bellman-optimal stationary deterministic policy `μ_α`. -/
@[expose]
noncomputable def optDiscPolicy (params : StatusUpdateParams) (α : ℝ) : DeterministicPolicy :=
  fun x ↦ argMin4 (qVal4 params α (optDiscVal params α) x)

theorem optDiscPolicy_def (params : StatusUpdateParams) (α : ℝ) :
    optDiscPolicy params α = fun x ↦ argMin4 (qVal4 params α (optDiscVal params α) x) := rfl

private lemma summable_stateDistAt_mul_optDiscVal (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) :
    Summable (fun x : AoIState ↦
      (stateDistAt params.p params.hp0.le params.hp1.le π x₀ k x).toReal *
        optDiscVal params α x) := by
  set d := stateDistAt params.p params.hp0.le params.hp1.le π x₀ k
  set M := (1 / (1 - α)) * ((x₀.aoiR + k : ℝ) + params.ω * (params.eS + params.eT) + α / (1 - α))
  have hd_sum : Summable (fun x : AoIState ↦ (d x).toReal) :=
    ENNReal.summable_toReal (by rw [d.tsum_coe]; exact ENNReal.one_ne_top)
  refine Summable.of_norm_bounded (hd_sum.mul_left M) fun x ↦ ?_
  by_cases hx : d x = 0
  · simp [hx]
  · have haoi : (x.aoiR : ℝ) ≤ (x₀.aoiR + k : ℝ) := by
      exact_mod_cast stateDistAt_support_aoiR_le hx
    have hnonneg := optDiscVal_nonneg params hα0 hα1 x
    have hle : optDiscVal params α x ≤ M := by
      refine (optDiscVal_le params hα0 hα1 x).trans ?_
      refine mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr (sub_nonneg.mpr hα1.le))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg hnonneg,
      mul_comm M _]
    exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg

/-- Stationary deterministic policy `optDiscPolicy params α` attains `optDiscVal params α x₀`. -/
theorem discountedCost_optDiscPolicy (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x₀ : AoIState) :
    discountedCost params α (optDiscPolicy params α).toMarkov x₀ = optDiscVal params α x₀ := by
  set π := (optDiscPolicy params α).toMarkov
  set p := params.p
  have hp0 := params.hp0.le
  have hp1 := params.hp1.le
  set V : ℕ → ℝ := fun k ↦
    ∑' x : AoIState, (stateDistAt p hp0 hp1 π x₀ k x).toReal * optDiscVal params α x
  have hV_step : ∀ k, stageExpectedCost params π x₀ k + α * V (k + 1) = V k := by
    intro k
    set d := stateDistAt p hp0 hp1 π x₀ k
    have hd_sum : Summable (fun x : AoIState ↦ (d x).toReal) :=
      ENNReal.summable_toReal (by rw [d.tsum_coe]; exact ENNReal.one_ne_top)
    have hbell_x : ∀ x : AoIState, optDiscVal params α x =
        stageCost params x (optDiscPolicy params α x) +
          α * ∑' x' : AoIState,
            (transitionPMF p hp0 hp1 x (optDiscPolicy params α x) x').toReal *
              optDiscVal params α x' := by
      intro x
      exact optDiscVal_bellman params hα0 hα1 x
    have hV_succ : V (k + 1) = ∑' x : AoIState, (d x).toReal *
        ∑' x' : AoIState, (transitionPMF p hp0 hp1 x (optDiscPolicy params α x) x').toReal *
          optDiscVal params α x' := by
      change (∑' x : AoIState, (stateDistAt p hp0 hp1 π x₀ (k + 1) x).toReal *
        optDiscVal params α x) = _
      rw [stateDistAt_succ]
      rw [tsum_pmfBind_toReal_mul_of_bdd d _ (optDiscVal params α)
        (M := (1 / (1 - α)) *
          ((x₀.aoiR + (k + 1) : ℝ) + params.ω * (params.eS + params.eT) + α / (1 - α)))
        fun x x' hx hx' ↦ ?_]
      · refine tsum_congr fun x ↦ ?_
        congr 1
        simp [π, PMF.pure_bind]
      · obtain ⟨u, _, htr⟩ := exists_ne_zero_of_bind_ne_zero' hx'
        have haoi : x'.aoiR ≤ x₀.aoiR + (k + 1) := by
          have h1 := stateDistAt_support_aoiR_le hx
          have h2 := transitionPMF_support_aoiR_le htr
          omega
        rw [abs_of_nonneg (optDiscVal_nonneg params hα0 hα1 x')]
        refine (optDiscVal_le params hα0 hα1 x').trans ?_
        have hcast : (x'.aoiR : ℝ) ≤ (x₀.aoiR + (k + 1) : ℝ) := by exact_mod_cast haoi
        exact mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr (sub_nonneg.mpr hα1.le))
    have hcost_k : stageExpectedCost params π x₀ k =
        ∑' x : AoIState, (d x).toReal * stageCost params x (optDiscPolicy params α x) := by
      rw [stageExpectedCost_def]
      refine tsum_congr fun x ↦ ?_
      congr 1
      classical
      have hrew : (fun u : StatusUpdateAction ↦
          (π k x u).toReal * stageCost params x u) =
          fun u ↦ if u = optDiscPolicy params α x then
            stageCost params x (optDiscPolicy params α x) else 0 := by
        ext u
        simp only [π, DeterministicPolicy.toMarkov_apply, PMF.pure_apply]
        split_ifs with h <;> simp [h]
      rw [hrew, tsum_ite_eq]
    have hsum_c : Summable (fun x : AoIState ↦
        (d x).toReal * stageCost params x (optDiscPolicy params α x)) := by
      refine Summable.of_norm_bounded
        (hd_sum.mul_left ((x₀.aoiR + k : ℝ) + params.ω * (params.eS + params.eT))) fun x ↦ ?_
      by_cases hx : d x = 0
      · simp [hx]
      · have haoi : (x.aoiR : ℝ) ≤ (x₀.aoiR + k : ℝ) := by
          exact_mod_cast stateDistAt_support_aoiR_le hx
        have hnonneg := stageCost_nonneg params x (optDiscPolicy params α x)
        have hle : stageCost params x (optDiscPolicy params α x) ≤
            (x₀.aoiR + k : ℝ) + params.ω * (params.eS + params.eT) := by
          linarith [stageCost_le params x (optDiscPolicy params α x)]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
          abs_of_nonneg hnonneg, mul_comm ((x₀.aoiR + k : ℝ) + _) _]
        exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
    have hsum_q : Summable (fun x : AoIState ↦
        (d x).toReal * (α * ∑' x' : AoIState,
          (transitionPMF p hp0 hp1 x (optDiscPolicy params α x) x').toReal *
            optDiscVal params α x')) := by
      have heq : (fun x : AoIState ↦ (d x).toReal * (α * ∑' x' : AoIState,
          (transitionPMF p hp0 hp1 x (optDiscPolicy params α x) x').toReal *
            optDiscVal params α x')) =
          fun x ↦ (d x).toReal * optDiscVal params α x -
            (d x).toReal * stageCost params x (optDiscPolicy params α x) := by
        ext x
        rw [hbell_x x]
        ring
      rw [heq]
      exact (summable_stateDistAt_mul_optDiscVal params hα0 hα1 π x₀ k).sub hsum_c
    have hV_succ' : α * V (k + 1) = ∑' x : AoIState, (d x).toReal * (α * ∑' x' : AoIState,
        (transitionPMF p hp0 hp1 x (optDiscPolicy params α x) x').toReal *
          optDiscVal params α x') := by
      rw [hV_succ, ← tsum_mul_left]
      refine tsum_congr fun x ↦ by ring
    rw [hcost_k, hV_succ', ← Summable.tsum_add hsum_c hsum_q]
    refine tsum_congr fun x ↦ ?_
    rw [hbell_x x]
    ring
  have htel : ∀ K : ℕ, finiteHorizonDiscountedCost params α π x₀ K + α ^ K * V K =
      optDiscVal params α x₀ := by
    intro K
    induction K with
    | zero =>
      simp only [finiteHorizonDiscountedCost_zero, pow_zero, one_mul, zero_add, V, stateDistAt_zero]
      classical
      have hrew : (fun x : AoIState ↦ (PMF.pure x₀ x).toReal * optDiscVal params α x) =
          fun x ↦ if x = x₀ then optDiscVal params α x₀ else 0 := by
        ext x
        rw [PMF.pure_apply]
        split_ifs with h <;> simp [h]
      rw [hrew, tsum_ite_eq]
    | succ m ih =>
      rw [finiteHorizonDiscountedCost_succ]
      have hstep := hV_step m
      calc
        (finiteHorizonDiscountedCost params α π x₀ m + α ^ m * stageExpectedCost params π x₀ m) +
            α ^ (m + 1) * V (m + 1)
          = finiteHorizonDiscountedCost params α π x₀ m +
              α ^ m * (stageExpectedCost params π x₀ m + α * V (m + 1)) := by ring
        _ = finiteHorizonDiscountedCost params α π x₀ m + α ^ m * V m := by rw [hstep]
        _ = optDiscVal params α x₀ := ih
  have hV_bound : ∀ K : ℕ, 0 ≤ V K ∧ V K ≤
      (1 / (1 - α)) * ((x₀.aoiR : ℝ) + K + params.ω * (params.eS + params.eT) + α / (1 - α)) := by
    intro K
    set d := stateDistAt p hp0 hp1 π x₀ K
    have hd_sum : Summable (fun x : AoIState ↦ (d x).toReal) :=
      ENNReal.summable_toReal (by rw [d.tsum_coe]; exact ENNReal.one_ne_top)
    refine ⟨tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg
      (optDiscVal_nonneg params hα0 hα1 x), ?_⟩
    set M := (1 / (1 - α)) *
      ((x₀.aoiR : ℝ) + K + params.ω * (params.eS + params.eT) + α / (1 - α))
    calc
      V K ≤ ∑' x : AoIState, (d x).toReal * M := by
        refine Summable.tsum_le_tsum (fun x ↦ ?_)
          (summable_stateDistAt_mul_optDiscVal params hα0 hα1 π x₀ K)
          (hd_sum.mul_right M)
        by_cases hx : d x = 0
        · simp only [d, hx, ENNReal.toReal_zero, zero_mul, le_refl]
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have haoi : (x.aoiR : ℝ) ≤ (x₀.aoiR : ℝ) + K := by
            exact_mod_cast stateDistAt_support_aoiR_le hx
          refine (optDiscVal_le params hα0 hα1 x).trans ?_
          exact mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr (sub_nonneg.mpr hα1.le))
      _ = M := by
        rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq d.apply_ne_top, d.tsum_coe, ENNReal.toReal_one,
          one_mul]
  have htail_zero : Filter.Tendsto (fun K : ℕ ↦ α ^ K * V K) Filter.atTop (nhds 0) := by
    set C₁ := (1 / (1 - α)) * ((x₀.aoiR : ℝ) + params.ω * (params.eS + params.eT) + α / (1 - α))
    set C₂ := 1 / (1 - α)
    have h1 : Filter.Tendsto (fun K : ℕ ↦ α ^ K) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
    have h2 : Filter.Tendsto (fun K : ℕ ↦ (K : ℝ) * α ^ K) Filter.atTop (nhds 0) := by
      have hnorm : ‖α‖ < 1 := by
        rw [Real.norm_of_nonneg hα0]
        exact hα1
      simpa only [pow_one] using
        (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).tendsto_atTop_zero
    have hdom : Filter.Tendsto (fun K : ℕ ↦ C₁ * α ^ K + C₂ * ((K : ℝ) * α ^ K))
        Filter.atTop (nhds 0) := by
      simpa using (h1.const_mul C₁).add (h2.const_mul C₂)
    refine squeeze_zero (fun K ↦ mul_nonneg (pow_nonneg hα0 K) (hV_bound K).1) (fun K ↦ ?_) hdom
    have hK := (hV_bound K).2
    have hpow : 0 ≤ α ^ K := pow_nonneg hα0 K
    have hlin : (1 / (1 - α)) *
        ((x₀.aoiR : ℝ) + K + params.ω * (params.eS + params.eT) + α / (1 - α)) =
        C₁ + C₂ * K := by
      dsimp [C₁, C₂]
      ring
    rw [hlin] at hK
    nlinarith
  have hfin_lim : Filter.Tendsto (finiteHorizonDiscountedCost params α π x₀)
      Filter.atTop (nhds (optDiscVal params α x₀)) := by
    have heq : finiteHorizonDiscountedCost params α π x₀ =
        fun K ↦ optDiscVal params α x₀ - α ^ K * V K := by
      ext K
      linarith [htel K]
    rw [heq]
    simpa using tendsto_const_nhds.sub htail_zero
  exact tendsto_nhds_unique (tendsto_finiteHorizonDiscountedCost params hα0 hα1 π x₀) hfin_lim

/-! ### Monotonicity of Value Functions -/

private lemma dpValExt_one (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) :
    dpValExt params α 1 i j = (j : ℝ) := by
  have hle : dpValExt params α 1 i j ≤ (j : ℝ) := by
    simpa using dpValExt_succ_le params α 0 i j .sleep
  have hge : (j : ℝ) ≤ dpValExt params α 1 i j := by
    have hωS : 0 ≤ params.ω * params.eS := mul_nonneg params.hω.le params.heS
    have hωT : 0 ≤ params.ω * params.eT := mul_nonneg params.hω.le params.heT.le
    rw [dpValExt_succ]
    cases argMin4 (qVal4Ext params α (dpValExt params α 0) i j) <;>
      simp <;>
      linarith [Nat.cast_nonneg (α := ℝ) j]
  exact le_antisymm hle hge

/-- Monotonicity in receiver AoI `j`: `J_n(i, j + 1) - J_n(i, j) ≥ 1`. -/
theorem dpValExt_mono_j (params : StatusUpdateParams) {α : ℝ} (hα0 : 0 ≤ α)
    {n : ℕ} (hn : 1 ≤ n) (i j : ℕ) :
    1 ≤ dpValExt params α n i (j + 1) - dpValExt params α n i j := by
  induction n, hn using Nat.le_induction generalizing i j with
  | base =>
    rw [dpValExt_one, dpValExt_one]
    push_cast
    linarith
  | succ k hk ih =>
    have hnonneg : ∀ a b, dpValExt params α k a b ≤ dpValExt params α k a (b + 1) := by
      intro a b
      linarith [ih a b]
    rw [dpValExt_succ]
    have hp0 := params.hp0.le
    cases hu : argMin4 (qVal4Ext params α (dpValExt params α k) i (j + 1)) with
    | sleep =>
      have hle := dpValExt_succ_le params α k i j .sleep
      simp only [qVal4Ext_sleep] at hle ⊢
      push_cast
      linarith [mul_le_mul_of_nonneg_left (hnonneg (i + 1) (j + 1)) hα0]
    | retransmit =>
      have hle := dpValExt_succ_le params α k i j .retransmit
      simp only [qVal4Ext_retransmit] at hle ⊢
      push_cast
      linarith [mul_le_mul_of_nonneg_left (hnonneg (i + 1) (j + 1)) (mul_nonneg hα0 hp0)]
    | senseOnly =>
      have hle := dpValExt_succ_le params α k i j .senseOnly
      simp only [qVal4Ext_senseOnly] at hle ⊢
      push_cast
      linarith [mul_le_mul_of_nonneg_left (hnonneg 1 (j + 1)) hα0]
    | senseTransmit =>
      have hle := dpValExt_succ_le params α k i j .senseTransmit
      simp only [qVal4Ext_senseTransmit] at hle ⊢
      push_cast
      linarith [mul_le_mul_of_nonneg_left (hnonneg 1 (j + 1)) (mul_nonneg hα0 hp0)]

/-- Monotonicity in transmitter AoI `i`: `J_n(i + 1, j) - J_n(i, j) ≥ 0`. -/
theorem dpValExt_mono_i (params : StatusUpdateParams) {α : ℝ} (hα0 : 0 ≤ α)
    (n i j : ℕ) :
    0 ≤ dpValExt params α n (i + 1) j - dpValExt params α n i j := by
  induction n generalizing i j with
  | zero => simp
  | succ k ih =>
    have hmono_i : ∀ a b, dpValExt params α k a b ≤ dpValExt params α k (a + 1) b := by
      intro a b
      linarith [ih a b]
    rw [dpValExt_succ]
    have hp0 := params.hp0.le
    have hp1 : 0 ≤ 1 - params.p := sub_nonneg.mpr params.hp1.le
    cases hu : argMin4 (qVal4Ext params α (dpValExt params α k) (i + 1) j) with
    | sleep =>
      have hle := dpValExt_succ_le params α k i j .sleep
      simp only [qVal4Ext_sleep] at hle ⊢
      linarith [mul_le_mul_of_nonneg_left (hmono_i (i + 1) (j + 1)) hα0]
    | retransmit =>
      have hle := dpValExt_succ_le params α k i j .retransmit
      simp only [qVal4Ext_retransmit] at hle ⊢
      have h1 := mul_le_mul_of_nonneg_left (hmono_i (i + 1) (j + 1)) (mul_nonneg hα0 hp0)
      have h2 : dpValExt params α k (i + 1) (i + 1) ≤ dpValExt params α k (i + 2) (i + 2) := by
        rcases k with _ | m
        · simp
        · have hj : dpValExt params α (m + 1) (i + 2) (i + 1) ≤
              dpValExt params α (m + 1) (i + 2) (i + 2) := by
            linarith [dpValExt_mono_j params hα0 (Nat.succ_pos m) (i + 2) (i + 1)]
          exact (hmono_i (i + 1) (i + 1)).trans hj
      linarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hα0 hp1)]
    | senseOnly =>
      have hle := dpValExt_succ_le params α k i j .senseOnly
      simp only [qVal4Ext_senseOnly] at hle ⊢
      linarith
    | senseTransmit =>
      have hle := dpValExt_succ_le params α k i j .senseTransmit
      simp only [qVal4Ext_senseTransmit] at hle ⊢
      linarith

/-- Infinite-horizon monotonicity in receiver AoI `j` on `ℕ × ℕ`:
`J_α(i, j + 1) - J_α(i, j) ≥ 1`. -/
theorem optDiscValExt_mono_j (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    1 ≤ optDiscValExt params α i (j + 1) - optDiscValExt params α i j := by
  have ht := (tendsto_dpValExt params hα0 hα1 i (j + 1)).sub (tendsto_dpValExt params hα0 hα1 i j)
  refine ge_of_tendsto ht ?_
  rw [Filter.eventually_atTop]
  exact ⟨1, fun n hn ↦ dpValExt_mono_j params hα0 hn i j⟩

/-- Infinite-horizon monotonicity in transmitter AoI `i` on `ℕ × ℕ`:
`J_α(i + 1, j) - J_α(i, j) ≥ 0`. -/
theorem optDiscValExt_mono_i (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    0 ≤ optDiscValExt params α (i + 1) j - optDiscValExt params α i j := by
  have ht := (tendsto_dpValExt params hα0 hα1 (i + 1) j).sub (tendsto_dpValExt params hα0 hα1 i j)
  exact ge_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ dpValExt_mono_i params hα0 n i j)

/-- Infinite-horizon monotonicity in receiver AoI `j` on `AoIState`. -/
theorem optDiscVal_mono_j (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    1 ≤ optDiscVal params α ⟨i, j + 1, hi, Nat.le_succ_of_le hij⟩ -
      optDiscVal params α ⟨i, j, hi, hij⟩ :=
  optDiscValExt_mono_j params hα0 hα1 i j

/-- Infinite-horizon monotonicity in transmitter AoI `i` on `AoIState`. -/
theorem optDiscVal_mono_i (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) (hi : 1 ≤ i) (hij : i + 1 ≤ j) :
    0 ≤ optDiscVal params α ⟨i + 1, j, Nat.le_succ_of_le hi, hij⟩ -
      optDiscVal params α ⟨i, j, hi, (Nat.le_succ i).trans hij⟩ :=
  optDiscValExt_mono_i params hα0 hα1 i j

end Papers.arxiv_2108_06007
