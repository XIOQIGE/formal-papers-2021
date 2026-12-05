module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, "Optimal communication and control
   strategies in a multi-agent MDP problem", arXiv:2104.10923 (v1),
   https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_10923.ConditionalIndependence
public import PaperLib.Probability.Decision.MarkovDecisionProcess.FiniteHorizon

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Single-Agent Reduced MDP Construction (Facts 1 and 2 of Appendix B and Appendix D.2)

This module constructs the controlled Markov kernels, conditional stage costs, Fact 1 and Fact 2
conditional probability and conditional expectation identities, and the single-agent
`NonstationaryMDP` used in the proof of simplified-strategy optimality (``) in
Appendix B (`` of `AN_AppB.tex`) and Appendix D.2 (`` of
`AN_App_erasure.tex`) of Sudhakara, Kartik, Jain, and Nayyar (`arXiv:2104.10923v1`).

When agent $-i$'s strategy $\sigma_{-i}$ is fixed arbitrarily, agent $i$'s reduced states
$R^i_t = (X^i_t, C_t)$ and $R^i_{t^+} = (X^i_t, C_{t^+})$ evolve via Markovian transition kernels
`reducedCommKernel` and `reducedCtrlKernel` and incur conditional expected instantaneous
communication and control costs `reducedCommCost` and `reducedCtrlCost` that depend solely on
$(R^i_t, M^i_t)$, $(R^i_{t^+}, U^i_t)$, and $\sigma_{-i}$ — never on agent $i$'s past local states
$X^i_{1:t-1}$, past actions $U^i_{1:t-1}$, or strategy $\sigma_i$.

## Main declarations

- `Papers.arxiv_2104_10923.TwoAgentCommMDP.AgentReducedStateBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.AgentReducedStateAfter`: reduced Markovian states
  $R^i_t = (X^i_t, C_t)$ and $R^i_{t^+} = (X^i_t, C_{t^+})$.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.otherCondPMFBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.otherCondPMFAfter`: normalized conditional
  local-history distributions of agent $-i$ given $C_t$ and $C_{t^+}$.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.reducedCommKernel`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.reducedCtrlKernel`: Fact 1 Markovian transition
  kernels.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.reducedCommCost`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.reducedCtrlCost`: Fact 2 conditional stage costs.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.condProbReducedAfter_eq_reducedCommKernel`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condProbReducedBeforeSucc_eq_reducedCtrlKernel`: Fact 1
  controlled Markov property of $\{R^i_t, R^i_{t^+}\}$.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.condExpCommCost_eq_reducedCommCost`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condExpCtrlCost_eq_reducedCtrlCost`: Fact 2 conditional
  stage cost identities.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.singleAgentMDP`: exact `NonstationaryMDP` for agent
  $i$'s strategy optimization subproblem.

## Source correspondence

- `AN_AppB.tex`:
  - Fact 1 (``, ``):
    `condProbReducedAfter_eq_reducedCommKernel`,
    `condProbReducedBeforeSucc_eq_reducedCtrlKernel`.
  - Fact 2 (``, ``):
    `condExpCommCost_eq_reducedCommCost`,
    `condExpCtrlCost_eq_reducedCtrlCost`.
- `AN_App_erasure.tex`:
  - Fact 1 (``, ``):
    `condProbReducedAfter_eq_reducedCommKernel`,
    `condProbReducedBeforeSucc_eq_reducedCtrlKernel`.
  - Fact 2 (``, ``):
    `condExpCommCost_eq_reducedCommCost`,
    `condExpCtrlCost_eq_reducedCtrlCost`.

## Formalization notes

None in this module.
-/

@[expose] public section

open scoped BigOperators ENNReal

universe u

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

namespace TwoAgentCommMDP

variable {T : ℕ} (sys : TwoAgentCommMDP.{u} T)

/-- Combine values `vi : α i` and `vj : α (!i)` into a two-agent dependent function
`∀ b : Bool, α b`. -/
def pairAt {α : Bool → Type*} (i : Bool) (vi : α i) (vj : α (!i)) : ∀ b : Bool, α b :=
  fun b ↦ if hb : b = i then hb ▸ vi else (Bool.eq_not_iff.mpr hb) ▸ vj

@[simp, grind =]
lemma pairAt_self {α : Bool → Type*} (i : Bool) (vi : α i) (vj : α (!i)) :
    pairAt i vi vj i = vi := by
  simp [pairAt]

@[simp, grind =]
lemma pairAt_not {α : Bool → Type*} (i : Bool) (vi : α i) (vj : α (!i)) :
    pairAt i vi vj (!i) = vj := by
  cases i <;> rfl

private def localHistAfterEquiv (j : Bool) (t : ℕ) :
    LocalHistBefore sys.State sys.Action j t × sys.Action j ≃
      LocalHistAfter sys.State sys.Action j t where
  toFun p := (p.1.1, Fin.snoc p.1.2 p.2)
  invFun hjA := ((hjA.1, Fin.init hjA.2), hjA.2 (Fin.last t))
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
private def localHistBeforeSuccEquiv (j : Bool) (t : ℕ) :
    LocalHistAfter sys.State sys.Action j t × sys.State j ≃
      LocalHistBefore sys.State sys.Action j (t + 1) where
  toFun p := (Fin.snoc p.1.1 p.2, p.1.2)
  invFun hjB := ((Fin.init hjB.1, hjB.2), hjB.1 (Fin.last (t + 1)))
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
private def trajAfterDecompEquiv (i : Bool) (t : ℕ) :
    ((LocalHistBefore sys.State sys.Action i t × sys.Action i) ×
      LocalHistAfter sys.State sys.Action (!i) t) × CommonInfoAfter sys.State t ≃
      TrajAfter sys.State sys.Action t where
  toFun p := (pairAt i (p.1.1.1.1, Fin.snoc p.1.1.1.2 p.1.1.2) p.1.2, p.2)
  invFun τ :=
    (((( (τ.1 i).1, Fin.init (τ.1 i).2 ), (τ.1 i).2 (Fin.last t)), τ.1 (!i)), τ.2)
  left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ ↦ by simp
  right_inv τ := by
    refine Prod.ext ?_ rfl
    ext b : 1
    by_cases hb : b = i
    · subst hb; simp
    · have hbn : b = !i := Bool.eq_not_iff.mpr hb; subst hbn; simp
private def trajBeforeSuccDecompEquiv (i : Bool) (t : ℕ) :
    ((LocalHistAfter sys.State sys.Action i t × sys.State i) ×
      LocalHistBefore sys.State sys.Action (!i) (t + 1)) × CommonInfoBefore sys.State (t + 1) ≃
      TrajBefore sys.State sys.Action (t + 1) where
  toFun p := (pairAt i (Fin.snoc p.1.1.1.1 p.1.1.2, p.1.1.1.2) p.1.2, p.2)
  invFun τ :=
    ((((Fin.init (τ.1 i).1, (τ.1 i).2), (τ.1 i).1 (Fin.last (t + 1))), τ.1 (!i)), τ.2)
  left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ ↦ by simp
  right_inv τ := by
    refine Prod.ext ?_ rfl
    ext b : 1
    by_cases hb : b = i
    · subst hb; simp
    · have hbn : b = !i := Bool.eq_not_iff.mpr hb; subst hbn; simp

/-- Reduced Markov state $R^i_t = (X^i_t, C_t)$ before communication at step $k \le T$. -/
abbrev AgentReducedStateBefore (i : Bool) (k : ℕ) : Type u :=
  sys.State i × CommonInfoBefore sys.State k
/-- Reduced Markov state $R^i_{t^+} = (X^i_t, C_{t^+})$ after communication at stage
$t \in \mathrm{Fin}\,T$. -/
abbrev AgentReducedStateAfter (i : Bool) (t : ℕ) : Type u :=
  sys.State i × CommonInfoAfter sys.State t
private lemma msgLocalMatch_nonneg {X : Bool → Type u} (i : Bool) (z : CommMsg X) (xi : X i) :
    0 ≤ msgLocalMatch i z xi := by
  classical
  cases z with
  | none => exact zero_le_one
  | some xObs => change 0 ≤ @ite ℝ _ _ 1 0; split_ifs <;> norm_num
lemma localWeightBefore_zero_eq (i : Bool) (σi : AgentStrategy sys.State sys.Action T i)
    (hi : LocalHistBefore sys.State sys.Action i 0) (c : CommonInfoBefore sys.State 0) :
    sys.localWeightBefore i σi (Nat.zero_le T) hi c = (sys.initDist i (hi.1 0)).toReal := rfl
lemma localWeightBefore_succ_eq (i : Bool) (σi : AgentStrategy sys.State sys.Action T i)
    {k : ℕ} (hk : k + 1 ≤ T) (hi : LocalHistBefore sys.State sys.Action i (k + 1))
    (c : CommonInfoBefore sys.State (k + 1)) :
    sys.localWeightBefore i σi hk hi c =
      sys.localWeightAfter i σi ⟨k, hk⟩ (Fin.init hi.1, hi.2) c *
        (sys.localKernel i ⟨k, hk⟩ (Fin.init hi.1 (Fin.last k)) (hi.2 (Fin.last k))
          (hi.1 (Fin.last (k + 1)))).toReal := rfl
lemma localWeightAfter_eq (i : Bool) (σi : AgentStrategy sys.State sys.Action T i)
    (t : Fin T) (hi : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.localWeightAfter i σi t hi cPlus =
      let d := Classical.decEq (sys.Action i)
      let hiPrev : LocalHistBefore sys.State sys.Action i t.1 := (hi.1, Fin.init hi.2)
      let cPrev : CommonInfoBefore sys.State t.1 := (Fin.init cPlus.1, Fin.init cPlus.2)
      sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hiPrev cPrev *
        (if cPlus.2 (Fin.last t.1) i = σi.comm t (hiPrev, cPrev) then 1 else 0) *
        msgLocalMatch i (cPlus.1 (Fin.last t.1)) (hi.1 (Fin.last t.1)) *
        @ite ℝ (hi.2 (Fin.last t.1) = σi.ctrl t (hiPrev, cPlus))
          (d (hi.2 (Fin.last t.1)) (σi.ctrl t (hiPrev, cPlus))) 1 0 := rfl
lemma sumLocalWeightBefore_eq (j : Bool) (σj : AgentStrategy sys.State sys.Action T j)
    {k : ℕ} (hk : k ≤ T) (c : CommonInfoBefore sys.State k) :
    sys.sumLocalWeightBefore j σj hk c =
      ∑ hj : LocalHistBefore sys.State sys.Action j k, sys.localWeightBefore j σj hk hj c := rfl
lemma sumLocalWeightAfter_eq (j : Bool) (σj : AgentStrategy sys.State sys.Action T j)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) :
    sys.sumLocalWeightAfter j σj t cPlus =
      ∑ hj : LocalHistAfter sys.State sys.Action j t.1, sys.localWeightAfter j σj t hj cPlus := rfl
/-- Evaluating `localWeightAfter` when agent $j$ takes its prescribed control action
`σj.ctrl t (hj, cPlus)`. -/
lemma localWeightAfter_snoc_ctrl (j : Bool) (σj : AgentStrategy sys.State sys.Action T j)
    (t : Fin T) (hj : LocalHistBefore sys.State sys.Action j t.1)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.localWeightAfter j σj t (hj.1, Fin.snoc hj.2 (σj.ctrl t (hj, cPlus))) cPlus =
      sys.localWeightBefore j σj (Nat.le_of_lt t.isLt) hj
          (Fin.init cPlus.1, Fin.init cPlus.2) *
        (if cPlus.2 (Fin.last t.1) j =
            σj.comm t (hj, (Fin.init cPlus.1, Fin.init cPlus.2)) then 1 else 0) *
        msgLocalMatch j (cPlus.1 (Fin.last t.1)) (hj.1 (Fin.last t.1)) := by
  rw [sys.localWeightAfter_eq]; dsimp only
  simp only [Fin.init_snoc, Fin.snoc_last, ↓reduceIte, mul_one]
/-- `localWeightAfter` vanishes whenever agent $j$'s control action `uj` differs from
`σj.ctrl t (hj, cPlus)`. -/
lemma localWeightAfter_snoc_of_ne (j : Bool) (σj : AgentStrategy sys.State sys.Action T j)
    (t : Fin T) (hj : LocalHistBefore sys.State sys.Action j t.1)
    (cPlus : CommonInfoAfter sys.State t.1) (uj : sys.Action j)
    (hne : uj ≠ σj.ctrl t (hj, cPlus)) :
    sys.localWeightAfter j σj t (hj.1, Fin.snoc hj.2 uj) cPlus = 0 := by
  classical
  rw [sys.localWeightAfter_eq]; dsimp only
  simp only [Fin.init_snoc, Fin.snoc_last]
  have hzero : @ite ℝ (uj = σj.ctrl t (hj, cPlus))
      (Classical.decEq (sys.Action j) uj (σj.ctrl t (hj, cPlus))) 1 0 = 0 := by
    split_ifs with heq
    · exact absurd heq hne
    · rfl
  rw [hzero, mul_zero]
/-- Nonnegativity of `localWeightBefore`. -/
lemma localWeightBefore_nonneg (i : Bool) (σi : AgentStrategy sys.State sys.Action T i) :
    ∀ {k : ℕ} (hk : k ≤ T) (hi : LocalHistBefore sys.State sys.Action i k)
      (c : CommonInfoBefore sys.State k),
      0 ≤ sys.localWeightBefore i σi hk hi c
  | 0, _, hi, c => by rw [sys.localWeightBefore_zero_eq]; exact ENNReal.toReal_nonneg
  | k + 1, hk, hi, c => by
      rw [sys.localWeightBefore_succ_eq i σi hk hi c, sys.localWeightAfter_eq]; dsimp only
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ENNReal.toReal_nonneg
      · exact localWeightBefore_nonneg i σi (Nat.le_of_lt hk) _ _
      · split_ifs <;> norm_num
      · exact msgLocalMatch_nonneg i _ _
      · split_ifs <;> norm_num
/-- Nonnegativity of `localWeightAfter`. -/
lemma localWeightAfter_nonneg (i : Bool) (σi : AgentStrategy sys.State sys.Action T i)
    (t : Fin T) (hi : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) :
    0 ≤ sys.localWeightAfter i σi t hi cPlus := by
  rw [sys.localWeightAfter_eq]; dsimp only
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_
  · exact sys.localWeightBefore_nonneg i σi (Nat.le_of_lt t.isLt) _ _
  · split_ifs <;> norm_num
  · exact msgLocalMatch_nonneg i _ _
  · split_ifs <;> norm_num

/-- Canonical arbitrary witness in `LocalHistBefore`. -/
noncomputable def defaultLocalHistBefore (i : Bool) (k : ℕ) :
    LocalHistBefore sys.State sys.Action i k :=
  (fun _ ↦ Classical.arbitrary (sys.State i), fun _ ↦ Classical.arbitrary (sys.Action i))

/-- Canonical arbitrary witness in `LocalHistAfter`. -/
noncomputable def defaultLocalHistAfter (i : Bool) (t : ℕ) :
    LocalHistAfter sys.State sys.Action i t :=
  (fun _ ↦ Classical.arbitrary (sys.State i), fun _ ↦ Classical.arbitrary (sys.Action i))

/-- Normalized conditional distribution `PMF (LocalHistBefore sys.State sys.Action j k)` of agent
$j$'s local history given common information $c$, depending only on $\sigma_j$. -/
noncomputable def otherCondPMFBefore (j : Bool) (σj : AgentStrategy sys.State sys.Action T j)
    {k : ℕ} (hk : k ≤ T) (c : CommonInfoBefore sys.State k) :
    PMF (LocalHistBefore sys.State sys.Action j k) :=
  if hpos : 0 < sys.sumLocalWeightBefore j σj hk c then
    PMF.ofFintype
      (fun hj ↦ ENNReal.ofReal
        (sys.localWeightBefore j σj hk hj c / sys.sumLocalWeightBefore j σj hk c))
      (by
        have hnonneg : ∀ hj, 0 ≤ sys.localWeightBefore j σj hk hj c /
            sys.sumLocalWeightBefore j σj hk c := fun hj ↦
          div_nonneg (sys.localWeightBefore_nonneg j σj hk hj c) (le_of_lt hpos)
        rw [← ENNReal.ofReal_sum_of_nonneg fun hj _ ↦ hnonneg hj,
          ← Finset.sum_div, ← sys.sumLocalWeightBefore_eq,
          div_self (ne_of_gt hpos), ENNReal.ofReal_one])
  else PMF.pure (sys.defaultLocalHistBefore j k)

/-- Multiplying `otherCondPMFBefore` by `sumLocalWeightBefore` recovers `localWeightBefore`
unconditionally (including when `sumLocalWeightBefore = 0`). -/
lemma toReal_otherCondPMFBefore_mul_sum (j : Bool) (σj : AgentStrategy sys.State sys.Action T j)
    {k : ℕ} (hk : k ≤ T) (c : CommonInfoBefore sys.State k)
    (hj : LocalHistBefore sys.State sys.Action j k) :
    (sys.otherCondPMFBefore j σj hk c hj).toReal * sys.sumLocalWeightBefore j σj hk c =
      sys.localWeightBefore j σj hk hj c := by
  have hsumNonneg : 0 ≤ sys.sumLocalWeightBefore j σj hk c := by
    rw [sys.sumLocalWeightBefore_eq]
    exact Finset.sum_nonneg fun h' _ ↦ sys.localWeightBefore_nonneg j σj hk h' c
  by_cases hpos : 0 < sys.sumLocalWeightBefore j σj hk c
  · unfold otherCondPMFBefore; split_ifs
    have hdiv := div_nonneg (sys.localWeightBefore_nonneg j σj hk hj c) (le_of_lt hpos)
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal hdiv, div_mul_cancel₀ _ (ne_of_gt hpos)]
  · have hsum0 : sys.sumLocalWeightBefore j σj hk c = 0 := le_antisymm (not_lt.mp hpos) hsumNonneg
    have hterm0 : sys.localWeightBefore j σj hk hj c = 0 := by
      have hle : sys.localWeightBefore j σj hk hj c ≤ sys.sumLocalWeightBefore j σj hk c := by
        rw [sys.sumLocalWeightBefore_eq]
        exact Finset.single_le_sum (fun h' _ ↦ sys.localWeightBefore_nonneg j σj hk h' c)
          (Finset.mem_univ hj)
      linarith [sys.localWeightBefore_nonneg j σj hk hj c]
    rw [hsum0, hterm0, mul_zero]

/-- Normalized conditional distribution `PMF (LocalHistAfter sys.State sys.Action j t.1)` of agent
$j$'s local history given $c^+$, depending only on $\sigma_j$. -/
noncomputable def otherCondPMFAfter (j : Bool) (σj : AgentStrategy sys.State sys.Action T j)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) :
    PMF (LocalHistAfter sys.State sys.Action j t.1) :=
  if hpos : 0 < sys.sumLocalWeightAfter j σj t cPlus then
    PMF.ofFintype
      (fun hj ↦ ENNReal.ofReal
        (sys.localWeightAfter j σj t hj cPlus / sys.sumLocalWeightAfter j σj t cPlus))
      (by
        have hnonneg : ∀ hj, 0 ≤ sys.localWeightAfter j σj t hj cPlus /
            sys.sumLocalWeightAfter j σj t cPlus := fun hj ↦
          div_nonneg (sys.localWeightAfter_nonneg j σj t hj cPlus) (le_of_lt hpos)
        rw [← ENNReal.ofReal_sum_of_nonneg fun hj _ ↦ hnonneg hj,
          ← Finset.sum_div, ← sys.sumLocalWeightAfter_eq,
          div_self (ne_of_gt hpos), ENNReal.ofReal_one])
  else PMF.pure (sys.defaultLocalHistAfter j t.1)

/-- Multiplying `otherCondPMFAfter` by `sumLocalWeightAfter` recovers `localWeightAfter`
unconditionally (including when `sumLocalWeightAfter = 0`). -/
lemma toReal_otherCondPMFAfter_mul_sum (j : Bool) (σj : AgentStrategy sys.State sys.Action T j)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1)
    (hj : LocalHistAfter sys.State sys.Action j t.1) :
    (sys.otherCondPMFAfter j σj t cPlus hj).toReal * sys.sumLocalWeightAfter j σj t cPlus =
      sys.localWeightAfter j σj t hj cPlus := by
  have hsumNonneg : 0 ≤ sys.sumLocalWeightAfter j σj t cPlus := by
    rw [sys.sumLocalWeightAfter_eq]
    exact Finset.sum_nonneg fun h' _ ↦ sys.localWeightAfter_nonneg j σj t h' cPlus
  by_cases hpos : 0 < sys.sumLocalWeightAfter j σj t cPlus
  · unfold otherCondPMFAfter; split_ifs
    have hdiv := div_nonneg (sys.localWeightAfter_nonneg j σj t hj cPlus) (le_of_lt hpos)
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal hdiv, div_mul_cancel₀ _ (ne_of_gt hpos)]
  · have hsum0 : sys.sumLocalWeightAfter j σj t cPlus = 0 := le_antisymm (not_lt.mp hpos) hsumNonneg
    have hterm0 : sys.localWeightAfter j σj t hj cPlus = 0 := by
      have hle : sys.localWeightAfter j σj t hj cPlus ≤ sys.sumLocalWeightAfter j σj t cPlus := by
        rw [sys.sumLocalWeightAfter_eq]
        exact Finset.single_le_sum (fun h' _ ↦ sys.localWeightAfter_nonneg j σj t h' cPlus)
          (Finset.mem_univ hj)
      linarith [sys.localWeightAfter_nonneg j σj t hj cPlus]
    rw [hsum0, hterm0, mul_zero]

/-- Controlled Markov kernel for the communication sub-step from $R^i_t = (x^i_t, c_t)$ and
communication action $m^i_t$ to $R^i_{t^+} = (x^i_t, c_{t^+})$, depending only on agent $-i$'s
strategy $\sigma_{-i}$. -/
noncomputable def reducedCommKernel (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (r : sys.AgentReducedStateBefore i t.1) (mi : CommAct) :
    PMF (sys.AgentReducedStateAfter i t.1) :=
  (sys.otherCondPMFBefore (!i) σOther (Nat.le_of_lt t.isLt) r.2).bind fun hj ↦
    let xj : sys.State (!i) := hj.1 (Fin.last t.1)
    let mj : CommAct := σOther.comm t (hj, r.2)
    let xJoint : ∀ b : Bool, sys.State b := pairAt i r.1 xj
    let mJoint : Bool → CommAct := pairAt i mi mj
    (channelPMF pe hpe0 hpe1 xJoint mJoint).map fun z ↦
      (r.1, appendCommonInfo r.2 z mJoint)

/-- Unfolding formula for `reducedCommKernel`. -/
lemma reducedCommKernel_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (r : sys.AgentReducedStateBefore i t.1) (mi : CommAct) :
    sys.reducedCommKernel pe hpe0 hpe1 i σOther t r mi =
      (sys.otherCondPMFBefore (!i) σOther (Nat.le_of_lt t.isLt) r.2).bind fun hj ↦
        let xj : sys.State (!i) := hj.1 (Fin.last t.1)
        let mj : CommAct := σOther.comm t (hj, r.2)
        let xJoint : ∀ b : Bool, sys.State b := pairAt i r.1 xj
        let mJoint : Bool → CommAct := pairAt i mi mj
        (channelPMF pe hpe0 hpe1 xJoint mJoint).map fun z ↦
          (r.1, appendCommonInfo r.2 z mJoint) := rfl

private lemma reducedCommKernel_eq_zero_of_forall (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (xi : sys.State i) (c : CommonInfoBefore sys.State t.1) (mi : CommAct)
    (rPlus : sys.AgentReducedStateAfter i t.1)
    (hnone : ∀ hj z, rPlus ≠ (xi, appendCommonInfo c z (pairAt i mi (σOther.comm t (hj, c))))) :
    sys.reducedCommKernel pe hpe0 hpe1 i σOther t (xi, c) mi rPlus = 0 := by
  classical
  rw [reducedCommKernel, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun hj _ ↦ ?_
  suffices ((channelPMF pe hpe0 hpe1 (pairAt i xi (hj.1 (Fin.last t.1)))
      (pairAt i mi (σOther.comm t (hj, c)))).map
        (fun z ↦ (xi, appendCommonInfo c z (pairAt i mi (σOther.comm t (hj, c))))) rPlus) = 0 by
    rw [this, mul_zero]
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  split_ifs with heq
  · exact absurd heq (hnone hj z)
  · rfl

/-- `reducedCommKernel` vanishes whenever the post-communication local state `xi'` differs from
`xi`. -/
lemma reducedCommKernel_eq_zero_of_fst_ne (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (xi : sys.State i) (c : CommonInfoBefore sys.State t.1) (mi : CommAct)
    (xi' : sys.State i) (cPlus : CommonInfoAfter sys.State t.1) (hne : xi' ≠ xi) :
    sys.reducedCommKernel pe hpe0 hpe1 i σOther t (xi, c) mi (xi', cPlus) = 0 :=
  sys.reducedCommKernel_eq_zero_of_forall pe hpe0 hpe1 i σOther t xi c mi (xi', cPlus)
    fun _ _ heq ↦ hne (Prod.mk.inj heq).1

/-- `reducedCommKernel` vanishes whenever `cPlus` does not extend `c`. -/
lemma reducedCommKernel_eq_zero_of_init_ne (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (xi : sys.State i) (c : CommonInfoBefore sys.State t.1) (mi : CommAct)
    (xi' : sys.State i) (cPlus : CommonInfoAfter sys.State t.1)
    (hne : (Fin.init cPlus.1, Fin.init cPlus.2) ≠ c) :
    sys.reducedCommKernel pe hpe0 hpe1 i σOther t (xi, c) mi (xi', cPlus) = 0 :=
  sys.reducedCommKernel_eq_zero_of_forall pe hpe0 hpe1 i σOther t xi c mi (xi', cPlus)
    fun _ _ heq ↦ hne (by
      have hcEq := (Prod.mk.inj heq).2
      have h1 := congr_arg Fin.init (Prod.mk.inj hcEq).1
      have h2 := congr_arg Fin.init (Prod.mk.inj hcEq).2
      simp only [Fin.init_snoc] at h1 h2
      exact Prod.ext h1 h2)

/-- Sum of `localWeightBefore` weighted by communication consistency equals
`sumLocalWeightAfter`. -/
lemma sum_localWeightBefore_comm_eq_sumLocalWeightAfter
    (j : Bool) (σj : AgentStrategy sys.State sys.Action T j)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) :
    (∑ hj : LocalHistBefore sys.State sys.Action j t.1,
        sys.localWeightBefore j σj (Nat.le_of_lt t.isLt) hj (Fin.init cPlus.1, Fin.init cPlus.2) *
          (if cPlus.2 (Fin.last t.1) j =
              σj.comm t (hj, (Fin.init cPlus.1, Fin.init cPlus.2)) then 1 else 0) *
          msgLocalMatch j (cPlus.1 (Fin.last t.1)) (hj.1 (Fin.last t.1))) =
      sys.sumLocalWeightAfter j σj t cPlus := by
  classical
  symm
  rw [sys.sumLocalWeightAfter_eq, ← Equiv.sum_comp (sys.localHistAfterEquiv j t.1),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun hj _ ↦ ?_
  rw [Finset.sum_eq_single (σj.ctrl t (hj, cPlus))]
  · exact sys.localWeightAfter_snoc_ctrl j σj t hj cPlus
  · intro uj _ hne; exact sys.localWeightAfter_snoc_of_ne j σj t hj cPlus uj hne
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma msgLocalMatch_pairAt_not {X : Bool → Type u} (i : Bool) (z : CommMsg X)
    (xi : X i) (xj : X (!i)) :
    msgLocalMatch false z (pairAt i xi xj false) * msgLocalMatch true z (pairAt i xi xj true) =
      msgLocalMatch i z xi * msgLocalMatch (!i) z xj := by
  cases i
  · change msgLocalMatch false z (pairAt false xi xj false) *
        msgLocalMatch true z (pairAt false xi xj true) =
      msgLocalMatch false z xi * msgLocalMatch true z xj
    rw [pairAt_self]
    have hft : pairAt false xi xj true = xj := rfl
    rw [hft]
  · change msgLocalMatch false z (pairAt true xi xj false) *
        msgLocalMatch true z (pairAt true xi xj true) =
      msgLocalMatch true z xi * msgLocalMatch false z xj
    rw [pairAt_self]
    have htf : pairAt true xi xj false = xj := rfl
    rw [htf, mul_comm]

/-- Exact evaluation formula for `reducedCommKernel` at `(xi, cPlus)` when `cPlus` extends `c`,
multiplying by agent $-i$'s unnormalized weight sum `sumLocalWeightBefore`. -/
lemma toReal_reducedCommKernel_mul_sum_eq_of_eq (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (xi : sys.State i) (c : CommonInfoBefore sys.State t.1) (mi : CommAct)
    (cPlus : CommonInfoAfter sys.State t.1) (hc : (Fin.init cPlus.1, Fin.init cPlus.2) = c) :
    (sys.reducedCommKernel pe hpe0 hpe1 i σOther t (xi, c) mi (xi, cPlus)).toReal *
      (channelTraceWeight pe c *
        sys.sumLocalWeightBefore (!i) σOther (Nat.le_of_lt t.isLt) c) =
      (if cPlus.2 (Fin.last t.1) i = mi then 1 else 0) *
        msgLocalMatch i (cPlus.1 (Fin.last t.1)) xi *
        (channelTraceWeight pe cPlus * sys.sumLocalWeightAfter (!i) σOther t cPlus) := by
  classical
  let zt : CommMsg sys.State := cPlus.1 (Fin.last t.1)
  let mt : Bool → CommAct := cPlus.2 (Fin.last t.1)
  rw [reducedCommKernel, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun hj _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul]
  rw [Finset.sum_mul]
  have hterm : ∀ hj : LocalHistBefore sys.State sys.Action (!i) t.1,
      (sys.otherCondPMFBefore (!i) σOther (Nat.le_of_lt t.isLt) c hj).toReal *
        ((channelPMF pe hpe0 hpe1 (pairAt i xi (hj.1 (Fin.last t.1)))
          (pairAt i mi (σOther.comm t (hj, c)))).map
            (fun z ↦ (xi, appendCommonInfo c z (pairAt i mi (σOther.comm t (hj, c)))))
            (xi, cPlus)).toReal *
        (channelTraceWeight pe c *
          sys.sumLocalWeightBefore (!i) σOther (Nat.le_of_lt t.isLt) c) =
      ((sys.otherCondPMFBefore (!i) σOther (Nat.le_of_lt t.isLt) c hj).toReal *
        sys.sumLocalWeightBefore (!i) σOther (Nat.le_of_lt t.isLt) c) *
        channelTraceWeight pe c *
        ((channelPMF pe hpe0 hpe1 (pairAt i xi (hj.1 (Fin.last t.1)))
          (pairAt i mi (σOther.comm t (hj, c)))).map
            (fun z ↦ (xi, appendCommonInfo c z (pairAt i mi (σOther.comm t (hj, c)))))
            (xi, cPlus)).toReal := fun _ ↦ by ring
  simp_rw [hterm, sys.toReal_otherCondPMFBefore_mul_sum]
  by_cases hmi : mt i = mi
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hmi hnot), one_mul]
    have hmap : ∀ hj : LocalHistBefore sys.State sys.Action (!i) t.1,
        ((channelPMF pe hpe0 hpe1 (pairAt i xi (hj.1 (Fin.last t.1)))
          (pairAt i mi (σOther.comm t (hj, c)))).map
            (fun z ↦ (xi, appendCommonInfo c z (pairAt i mi (σOther.comm t (hj, c)))))
            (xi, cPlus)).toReal =
          (if mt (!i) = σOther.comm t (hj, c) then 1 else 0) *
            channelStepScalar pe zt mt * msgLocalMatch i zt xi *
            msgLocalMatch (!i) zt (hj.1 (Fin.last t.1)) := by
      intro hj
      have hmiff :
          cPlus = appendCommonInfo c zt (pairAt i mi (σOther.comm t (hj, c))) ↔
            mt (!i) = σOther.comm t (hj, c) := by
        constructor
        · intro heq
          have h2 := congr_fun (congr_fun (Prod.mk.inj heq).2 (Fin.last t.1)) (!i)
          simpa [appendCommonInfo_snd, mt] using h2
        · intro hmj
          have hpairEq : pairAt i mi (σOther.comm t (hj, c)) = mt := by
            ext b; by_cases hb : b = i
            · subst hb; simp [hmi]
            · have hbn : b = !i := Bool.eq_not_iff.mpr hb; subst hbn; simp [hmj]
          rw [hpairEq, ← hc]
          exact Prod.ext (Fin.snoc_init_self cPlus.1).symm (Fin.snoc_init_self cPlus.2).symm
      have hmapENN :
          (channelPMF pe hpe0 hpe1 (pairAt i xi (hj.1 (Fin.last t.1)))
            (pairAt i mi (σOther.comm t (hj, c)))).map
              (fun z ↦ (xi, appendCommonInfo c z (pairAt i mi (σOther.comm t (hj, c)))))
              (xi, cPlus) =
            if mt (!i) = σOther.comm t (hj, c) then
              channelPMF pe hpe0 hpe1 (pairAt i xi (hj.1 (Fin.last t.1))) mt zt
            else 0 := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single zt]
        · by_cases hmj : mt (!i) = σOther.comm t (hj, c)
          · have hcEq := hmiff.mpr hmj
            have hpairEq : pairAt i mi (σOther.comm t (hj, c)) = mt := by
              ext b; by_cases hb : b = i
              · subst hb; simp [hmi]
              · have hbn : b = !i := Bool.eq_not_iff.mpr hb; subst hbn; simp [hmj]
            simp [hmj, hcEq, hpairEq]
          · have hcNe : cPlus ≠ appendCommonInfo c zt (pairAt i mi (σOther.comm t (hj, c))) :=
              fun heq ↦ hmj (hmiff.mp heq)
            simp [hmj, hcNe]
        · intro z _ hzne
          split_ifs with heq
          · exfalso; apply hzne
            have hz := congr_fun (Prod.mk.inj (Prod.mk.inj heq).2).1 (Fin.last t.1)
            simpa [appendCommonInfo_fst, zt] using hz.symm
          · rfl
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      rw [hmapENN]
      by_cases hmj : mt (!i) = σOther.comm t (hj, c)
      · simp only [hmj, ↓reduceIte]
        rw [sys.toReal_channelPMF_eq_mul_msgLocalMatch, mul_assoc, msgLocalMatch_pairAt_not]
        ring
      · simp [hmj]
    simp_rw [hmap]
    rw [← sys.sum_localWeightBefore_comm_eq_sumLocalWeightAfter]
    have hctw : channelTraceWeight pe cPlus =
        channelTraceWeight pe c * channelStepScalar pe zt mt := by
      change channelTraceWeight pe (Fin.init cPlus.1, Fin.init cPlus.2) *
        channelStepScalar pe zt mt = _
      rw [hc]
    rw [hctw]
    simp_rw [hc]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun hj _ ↦ ?_
    dsimp only [zt, mt]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmi), zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun hj _ ↦ ?_
    suffices ((channelPMF pe hpe0 hpe1 (pairAt i xi (hj.1 (Fin.last t.1)))
        (pairAt i mi (σOther.comm t (hj, c)))).map
          (fun z ↦ (xi, appendCommonInfo c z (pairAt i mi (σOther.comm t (hj, c)))))
          (xi, cPlus)) = 0 by simp [this]
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    split_ifs with heq
    · exfalso; apply hmi
      have h2 := congr_fun (congr_fun (Prod.mk.inj (Prod.mk.inj heq).2).2 (Fin.last t.1)) i
      simpa [appendCommonInfo_snd, mt] using h2
    · rfl
/-- Full indicator evaluation formula for `reducedCommKernel`, multiplying by agent $-i$'s
unnormalized weight sum `sumLocalWeightBefore`. -/
lemma toReal_reducedCommKernel_mul_sum_eq (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) [DecidableEq (sys.State i)] [DecidableEq (CommonInfoBefore sys.State t.1)]
    (xi : sys.State i) (c : CommonInfoBefore sys.State t.1) (mi : CommAct)
    (xi' : sys.State i) (cPlus : CommonInfoAfter sys.State t.1) :
    (sys.reducedCommKernel pe hpe0 hpe1 i σOther t (xi, c) mi (xi', cPlus)).toReal *
      (channelTraceWeight pe c *
        sys.sumLocalWeightBefore (!i) σOther (Nat.le_of_lt t.isLt) c) =
      (if xi' = xi then 1 else 0) *
        (if (Fin.init cPlus.1, Fin.init cPlus.2) = c then 1 else 0) *
        (if cPlus.2 (Fin.last t.1) i = mi then 1 else 0) *
        msgLocalMatch i (cPlus.1 (Fin.last t.1)) xi *
        (channelTraceWeight pe cPlus * sys.sumLocalWeightAfter (!i) σOther t cPlus) := by
  by_cases hxi : xi' = xi
  · subst hxi
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd rfl hnot), one_mul]
    by_cases hc : (Fin.init cPlus.1, Fin.init cPlus.2) = c
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc hnot), one_mul]
      exact sys.toReal_reducedCommKernel_mul_sum_eq_of_eq pe hpe0 hpe1 i σOther t xi' c mi cPlus hc
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), zero_mul, zero_mul, zero_mul,
        sys.reducedCommKernel_eq_zero_of_init_ne pe hpe0 hpe1 i σOther t xi' c mi xi' cPlus hc,
        ENNReal.toReal_zero, zero_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxi), zero_mul, zero_mul, zero_mul, zero_mul,
      sys.reducedCommKernel_eq_zero_of_fst_ne pe hpe0 hpe1 i σOther t xi c mi xi' cPlus hxi,
      ENNReal.toReal_zero, zero_mul]
/-- Controlled Markov kernel for the plant evolution sub-step from $R^i_{t^+} = (x^i_t, c_{t^+})$
and control action $u^i_t$ to $R^i_{t+1} = (x^i_{t+1}, c_{t+1})$ via agent $i$'s local plant
dynamics. -/
noncomputable def reducedCtrlKernel (i : Bool) (t : Fin T)
    (rPlus : sys.AgentReducedStateAfter i t.1) (ui : sys.Action i) :
    PMF (sys.AgentReducedStateBefore i (t.1 + 1)) :=
  (sys.localKernel i t rPlus.1 ui).map fun xiNext ↦ (xiNext, rPlus.2)
lemma reducedCtrlKernel_def (i : Bool) (t : Fin T)
    (rPlus : sys.AgentReducedStateAfter i t.1) (ui : sys.Action i) :
    sys.reducedCtrlKernel i t rPlus ui =
      (sys.localKernel i t rPlus.1 ui).map fun xiNext ↦ (xiNext, rPlus.2) := rfl
/-- Evaluating `reducedCtrlKernel` at `(xiNext, rPlus.2)` recovers `localKernel`. -/
lemma reducedCtrlKernel_apply_self (i : Bool) (t : Fin T)
    (rPlus : sys.AgentReducedStateAfter i t.1) (ui : sys.Action i) (xiNext : sys.State i) :
    sys.reducedCtrlKernel i t rPlus ui (xiNext, rPlus.2) =
      sys.localKernel i t rPlus.1 ui xiNext := by
  classical
  rw [reducedCtrlKernel, PMF.map_apply, tsum_fintype, Finset.sum_eq_single xiNext]
  · simp
  · intro x' _ hne; split_ifs with heq
    · exact absurd (Prod.mk.inj heq).1.symm hne
    · rfl
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs
/-- `reducedCtrlKernel` vanishes when the common-information component changes. -/
lemma reducedCtrlKernel_eq_zero_of_snd_ne (i : Bool) (t : Fin T)
    (rPlus : sys.AgentReducedStateAfter i t.1) (ui : sys.Action i)
    (rNext : sys.AgentReducedStateBefore i (t.1 + 1)) (hne : rNext.2 ≠ rPlus.2) :
    sys.reducedCtrlKernel i t rPlus ui rNext = 0 := by
  classical
  rw [reducedCtrlKernel, PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun x' _ ↦ ?_
  split_ifs with heq
  · exact absurd (Prod.mk.inj heq).2 hne
  · rfl
/-- `sumLocalWeightBefore` at $t + 1$ equals `sumLocalWeightAfter` at $t$. -/
lemma sumLocalWeightBefore_succ_eq_sumLocalWeightAfter
    (j : Bool) (σj : AgentStrategy sys.State sys.Action T j)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) :
    sys.sumLocalWeightBefore j σj t.isLt cPlus = sys.sumLocalWeightAfter j σj t cPlus := by
  classical
  rw [sys.sumLocalWeightBefore_eq, sys.sumLocalWeightAfter_eq,
    ← Equiv.sum_comp (sys.localHistBeforeSuccEquiv j t.1), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun hjA _ ↦ ?_
  have hterm : ∀ xNext : sys.State j,
      sys.localWeightBefore j σj t.isLt (sys.localHistBeforeSuccEquiv j t.1 (hjA, xNext)) cPlus =
        sys.localWeightAfter j σj t hjA cPlus *
          (sys.localKernel j t (hjA.1 (Fin.last t.1)) (hjA.2 (Fin.last t.1)) xNext).toReal := by
    intro xNext
    rw [sys.localWeightBefore_succ_eq j σj t.isLt]
    dsimp only [localHistBeforeSuccEquiv]; simp [Fin.init_snoc, Fin.snoc_last]
  simp_rw [hterm]
  rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
/-- Conditional expected instantaneous communication cost $\kappa^i_t(r^i_t, m^i_t)$ with
state-dependent communication weight $\rho(X_t)$, depending only on $(r^i_t, m^i_t)$ and
$\sigma_{-i}$. -/
noncomputable def reducedCommCost (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (r : sys.AgentReducedStateBefore i t.1) (mi : CommAct) : ℝ :=
  ∑ hj : LocalHistBefore sys.State sys.Action (!i) t.1,
    (sys.otherCondPMFBefore (!i) σOther (Nat.le_of_lt t.isLt) r.2 hj).toReal *
      (ρ (pairAt i r.1 (hj.1 (Fin.last t.1))) *
        (if commOr (pairAt i mi (σOther.comm t (hj, r.2))) = 1 then 1 else 0))
lemma reducedCommCost_def (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (r : sys.AgentReducedStateBefore i t.1) (mi : CommAct) :
    sys.reducedCommCost ρ i σOther t r mi =
      ∑ hj : LocalHistBefore sys.State sys.Action (!i) t.1,
        (sys.otherCondPMFBefore (!i) σOther (Nat.le_of_lt t.isLt) r.2 hj).toReal *
          (ρ (pairAt i r.1 (hj.1 (Fin.last t.1))) *
            (if commOr (pairAt i mi (σOther.comm t (hj, r.2))) = 1 then 1 else 0)) := rfl
/-- Conditional expected instantaneous control cost $\kappa^i_{t^+}(r^i_{t^+}, u^i_t)$, depending
only on $(r^i_{t^+}, u^i_t)$ and $\sigma_{-i}$. -/
noncomputable def reducedCtrlCost
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (rPlus : sys.AgentReducedStateAfter i t.1) (ui : sys.Action i) : ℝ :=
  ∑ hj : LocalHistAfter sys.State sys.Action (!i) t.1,
    (sys.otherCondPMFAfter (!i) σOther t rPlus.2 hj).toReal *
      sys.controlCost t (pairAt i rPlus.1 (hj.1 (Fin.last t.1)))
        (pairAt i ui (hj.2 (Fin.last t.1)))
lemma reducedCtrlCost_def
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (rPlus : sys.AgentReducedStateAfter i t.1) (ui : sys.Action i) :
    sys.reducedCtrlCost i σOther t rPlus ui =
      ∑ hj : LocalHistAfter sys.State sys.Action (!i) t.1,
        (sys.otherCondPMFAfter (!i) σOther t rPlus.2 hj).toReal *
          sys.controlCost t (pairAt i rPlus.1 (hj.1 (Fin.last t.1)))
            (pairAt i ui (hj.2 (Fin.last t.1))) := rfl
private lemma probAfter_pairAt_eq_mul (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T) (i : Bool)
    (hiA : LocalHistAfter sys.State sys.Action i t.1)
    (hjA : LocalHistAfter sys.State sys.Action (!i) t.1)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probAfter pe hpe0 hpe1 σ t (pairAt i hiA hjA) cPlus =
      channelTraceWeight pe cPlus *
        sys.localWeightAfter i (σ i) t hiA cPlus *
        sys.localWeightAfter (!i) (σ (!i)) t hjA cPlus := by
  rw [sys.probAfter_eq_mul_weights]
  cases i
  · change channelTraceWeight pe cPlus *
        sys.localWeightAfter false (σ false) t
          (pairAt (α := fun b ↦ LocalHistAfter sys.State sys.Action b t.1) false hiA hjA false)
          cPlus *
        sys.localWeightAfter true (σ true) t
          (pairAt (α := fun b ↦ LocalHistAfter sys.State sys.Action b t.1) false hiA hjA true)
          cPlus =
      channelTraceWeight pe cPlus *
        sys.localWeightAfter false (σ false) t hiA cPlus *
        sys.localWeightAfter true (σ true) t hjA cPlus
    have hft : pairAt (α := fun b ↦ LocalHistAfter sys.State sys.Action b t.1) false hiA hjA true =
        hjA := rfl
    rw [pairAt_self, hft]
  · change channelTraceWeight pe cPlus *
        sys.localWeightAfter false (σ false) t
          (pairAt (α := fun b ↦ LocalHistAfter sys.State sys.Action b t.1) true hiA hjA false)
          cPlus *
        sys.localWeightAfter true (σ true) t
          (pairAt (α := fun b ↦ LocalHistAfter sys.State sys.Action b t.1) true hiA hjA true)
          cPlus =
      channelTraceWeight pe cPlus *
        sys.localWeightAfter true (σ true) t hiA cPlus *
        sys.localWeightAfter false (σ false) t hjA cPlus
    have htf : pairAt (α := fun b ↦ LocalHistAfter sys.State sys.Action b t.1) true hiA hjA false =
        hjA := rfl
    rw [pairAt_self, htf]; ring
private lemma currJointState_pairAt {t : ℕ} (i : Bool)
    (hiA : LocalHistAfter sys.State sys.Action i t)
    (hjA : LocalHistAfter sys.State sys.Action (!i) t) (cPlus : CommonInfoAfter sys.State t) :
    TrajAfter.currJointState (pairAt i hiA hjA, cPlus) =
      pairAt i (hiA.1 (Fin.last t)) (hjA.1 (Fin.last t)) := by
  ext b; by_cases hb : b = i
  · subst hb; simp
  · have hbn : b = !i := Bool.eq_not_iff.mpr hb; subst hbn; simp
private lemma currJointAction_pairAt {t : ℕ} (i : Bool)
    (hiA : LocalHistAfter sys.State sys.Action i t)
    (hjA : LocalHistAfter sys.State sys.Action (!i) t) (cPlus : CommonInfoAfter sys.State t) :
    TrajAfter.currJointAction (pairAt i hiA hjA, cPlus) =
      pairAt i (hiA.2 (Fin.last t)) (hjA.2 (Fin.last t)) := by
  ext b; by_cases hb : b = i
  · subst hb; simp
  · have hbn : b = !i := Bool.eq_not_iff.mpr hb; subst hbn; simp

/-- Conditional probability $P^\sigma(R^i_{t^+} = r^+ \mid H^i_t = h^i_t, C_t = c_t)$ under joint
strategy $\sigma$ that agent $i$'s post-communication reduced state $R^i_{t^+} = (X^i_t, C_{t^+})$
equals `rPlus` given agent $i$'s pre-communication history `(hi, c)` at stage
$t \in \mathrm{Fin}\,T$. -/
noncomputable def condProbReducedAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hi : LocalHistBefore sys.State sys.Action i t.1)
    (c : CommonInfoBefore sys.State t.1) (rPlus : sys.AgentReducedStateAfter i t.1) : ℝ :=
  (((sys.rolloutAfter pe hpe0 hpe1 σ t).map fun τ ↦
      ((((τ.1 i).1, Fin.init (τ.1 i).2), (Fin.init τ.2.1, Fin.init τ.2.2)),
        ((τ.1 i).1 (Fin.last t.1), τ.2))) ((hi, c), rPlus)).toReal /
    sys.probAgentBefore pe hpe0 hpe1 σ (Nat.le_of_lt t.isLt) i hi c

/-- Unfolding formula for `condProbReducedAfter`. -/
lemma condProbReducedAfter_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hi : LocalHistBefore sys.State sys.Action i t.1)
    (c : CommonInfoBefore sys.State t.1) (rPlus : sys.AgentReducedStateAfter i t.1) :
    sys.condProbReducedAfter pe hpe0 hpe1 σ t i hi c rPlus =
      (((sys.rolloutAfter pe hpe0 hpe1 σ t).map fun τ ↦
          ((((τ.1 i).1, Fin.init (τ.1 i).2), (Fin.init τ.2.1, Fin.init τ.2.2)),
            ((τ.1 i).1 (Fin.last t.1), τ.2))) ((hi, c), rPlus)).toReal /
        sys.probAgentBefore pe hpe0 hpe1 σ (Nat.le_of_lt t.isLt) i hi c := rfl

/-- Controlled Markov transition property for the communication sub-step: under any joint strategy
$\sigma$, given agent $i$'s pre-communication history `(hi, c)` at stage $t$ with positive
probability, the conditional probability that $R^i_{t^+}$ equals `rPlus` is given by
`reducedCommKernel`, depending only on $R^i_t = (x^i_t, c_t)$, $M^i_t = f^i_t(h^i_t, c_t)$, and
$\sigma_{-i}$. -/
theorem condProbReducedAfter_eq_reducedCommKernel (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hi : LocalHistBefore sys.State sys.Action i t.1)
    (c : CommonInfoBefore sys.State t.1) (rPlus : sys.AgentReducedStateAfter i t.1)
    (hpos : 0 < sys.probAgentBefore pe hpe0 hpe1 σ (Nat.le_of_lt t.isLt) i hi c) :
    sys.condProbReducedAfter pe hpe0 hpe1 σ t i hi c rPlus =
      (sys.reducedCommKernel pe hpe0 hpe1 i (σ (!i)) t
        (hi.1 (Fin.last t.1), c) ((σ i).comm t (hi, c)) rPlus).toReal := by
  classical
  rcases rPlus with ⟨xi', cPlus⟩
  rw [condProbReducedAfter, div_eq_iff (ne_of_gt hpos), PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun τ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]),
    ← Equiv.sum_comp (sys.trajAfterDecompEquiv i t.1), Fintype.sum_prod_type, Finset.sum_comm]
  trans ∑ c' : CommonInfoAfter sys.State t.1,
      ∑ hi' : LocalHistBefore sys.State sys.Action i t.1,
        ∑ ui : sys.Action i,
          ∑ hjA : LocalHistAfter sys.State sys.Action (!i) t.1,
            if c' = cPlus ∧ hi' = hi ∧ xi' = hi.1 (Fin.last t.1) ∧
                (Fin.init cPlus.1, Fin.init cPlus.2) = c
              then sys.probAfter pe hpe0 hpe1 σ t (pairAt i (hi'.1, Fin.snoc hi'.2 ui) hjA) c'
              else 0
  · refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun hi' _ ↦ Finset.sum_congr rfl fun ui _ ↦
      Finset.sum_congr rfl fun hjA _ ↦ ?_
    have hpa : (sys.trajAfterDecompEquiv i t.1 (((hi', ui), hjA), c')).1 i =
        (hi'.1, Fin.snoc hi'.2 ui) := by
      change pairAt (α := fun b ↦ LocalHistAfter sys.State sys.Action b t.1) i
          (hi'.1, Fin.snoc hi'.2 ui) hjA i = (hi'.1, Fin.snoc hi'.2 ui)
      exact pairAt_self _ _ _
    have hpb : (sys.trajAfterDecompEquiv i t.1 (((hi', ui), hjA), c')).2 = c' := rfl
    split_ifs with hL hR hR2
    · rfl
    · exfalso; apply hR
      rw [hpa, hpb, Fin.init_snoc] at hL
      have p1 := (Prod.mk.inj hL).1; have p2 := (Prod.mk.inj hL).2
      have hc' : c' = cPlus := (Prod.mk.inj p2).2.symm
      have hhi' : hi' = hi := (Prod.mk.inj p1).1.symm
      refine ⟨hc', hhi', (Prod.mk.inj p2).1.trans (congr_arg (fun h ↦ h.1 (Fin.last t.1)) hhi'), ?_⟩
      simpa [hc'] using (Prod.mk.inj p1).2.symm
    · exfalso; apply hL; rcases hR2 with ⟨rfl, rfl, rfl, rfl⟩
      rw [hpa, hpb, Fin.init_snoc]
    · rfl
  by_cases hxi : xi' = hi.1 (Fin.last t.1)
  · subst hxi
    by_cases hc : (Fin.init cPlus.1, Fin.init cPlus.2) = c
    · rw [Finset.sum_eq_single cPlus]
      · rw [Finset.sum_eq_single hi]
        · simp only [true_and, hc, ↓reduceIte]
          rw [Finset.sum_comm]
          have hsumAgent : ∀ ui : sys.Action i,
              (∑ hjA : LocalHistAfter sys.State sys.Action (!i) t.1,
                sys.probAfter pe hpe0 hpe1 σ t (pairAt i (hi.1, Fin.snoc hi.2 ui) hjA) cPlus) =
              sys.probAgentAfter pe hpe0 hpe1 σ t i (hi.1, Fin.snoc hi.2 ui) cPlus :=
            fun _ ↦ rfl
          trans ∑ ui : sys.Action i,
              channelTraceWeight pe cPlus *
                sys.localWeightAfter i (σ i) t (hi.1, Fin.snoc hi.2 ui) cPlus *
                sys.sumLocalWeightAfter (!i) (σ (!i)) t cPlus
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ui _ ↦ (hsumAgent ui).trans
              (sys.probAgentAfter_eq_mul pe hpe0 hpe1 σ t i (hi.1, Fin.snoc hi.2 ui) cPlus)
          rw [Finset.sum_eq_single ((σ i).ctrl t (hi, cPlus))]
          · rw [sys.localWeightAfter_snoc_ctrl, hc, sys.probAgentBefore_eq_mul]
            have hkEq := sys.toReal_reducedCommKernel_mul_sum_eq_of_eq pe hpe0 hpe1 i (σ (!i)) t
              (hi.1 (Fin.last t.1)) c ((σ i).comm t (hi, c)) cPlus hc
            calc
              channelTraceWeight pe cPlus *
                  (sys.localWeightBefore i (σ i) (Nat.le_of_lt t.isLt) hi c *
                    (if cPlus.2 (Fin.last t.1) i = (σ i).comm t (hi, c) then 1 else 0) *
                    msgLocalMatch i (cPlus.1 (Fin.last t.1)) (hi.1 (Fin.last t.1))) *
                  sys.sumLocalWeightAfter (!i) (σ (!i)) t cPlus
                = sys.localWeightBefore i (σ i) (Nat.le_of_lt t.isLt) hi c *
                  ((if cPlus.2 (Fin.last t.1) i = (σ i).comm t (hi, c) then 1 else 0) *
                    msgLocalMatch i (cPlus.1 (Fin.last t.1)) (hi.1 (Fin.last t.1)) *
                    (channelTraceWeight pe cPlus *
                      sys.sumLocalWeightAfter (!i) (σ (!i)) t cPlus)) := by ring
              _ = sys.localWeightBefore i (σ i) (Nat.le_of_lt t.isLt) hi c *
                  ((sys.reducedCommKernel pe hpe0 hpe1 i (σ (!i)) t
                    (hi.1 (Fin.last t.1), c) ((σ i).comm t (hi, c))
                    (hi.1 (Fin.last t.1), cPlus)).toReal *
                    (channelTraceWeight pe c *
                      sys.sumLocalWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) c)) := by
                  rw [← hkEq]
              _ = _ := by ring
          · intro ui _ huiNe
            rw [sys.localWeightAfter_snoc_of_ne i (σ i) t hi cPlus ui huiNe, mul_zero, zero_mul]
          · exact fun habs ↦ absurd (Finset.mem_univ _) habs
        · intro hi' _ hneHi; simp [hneHi]
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      · intro c' _ hcNe; simp [hcNe]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    · rw [sys.reducedCommKernel_eq_zero_of_init_ne pe hpe0 hpe1 i (σ (!i)) t
          (hi.1 (Fin.last t.1)) c ((σ i).comm t (hi, c)) (hi.1 (Fin.last t.1)) cPlus hc,
        ENNReal.toReal_zero, zero_mul]
      simp [hc]
  · rw [sys.reducedCommKernel_eq_zero_of_fst_ne pe hpe0 hpe1 i (σ (!i)) t
        (hi.1 (Fin.last t.1)) c ((σ i).comm t (hi, c)) xi' cPlus hxi,
      ENNReal.toReal_zero, zero_mul]
    simp [hxi]

/-- Conditional probability $P^\sigma(R^i_{t+1} = r_{\mathrm{next}} \mid H^i_{t^+} = h^i_{t^+},
C_{t^+} = c^+)$ under joint strategy $\sigma$ that agent $i$'s next pre-communication reduced state
$R^i_{t+1} = (X^i_{t+1}, C_{t+1})$ equals `rNext` given agent $i$'s post-control history
`(hiAfter, cPlus)` at stage $t \in \mathrm{Fin}\,T$. -/
noncomputable def condProbReducedBeforeSucc (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hiAfter : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1)
    (rNext : sys.AgentReducedStateBefore i (t.1 + 1)) : ℝ :=
  (((sys.rolloutBefore pe hpe0 hpe1 σ (t.1 + 1) t.isLt).map fun τ ↦
      (((Fin.init (τ.1 i).1, (τ.1 i).2), τ.2),
        ((τ.1 i).1 (Fin.last (t.1 + 1)), τ.2))) ((hiAfter, cPlus), rNext)).toReal /
    sys.probAgentAfter pe hpe0 hpe1 σ t i hiAfter cPlus

/-- Unfolding formula for `condProbReducedBeforeSucc`. -/
lemma condProbReducedBeforeSucc_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hiAfter : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1)
    (rNext : sys.AgentReducedStateBefore i (t.1 + 1)) :
    sys.condProbReducedBeforeSucc pe hpe0 hpe1 σ t i hiAfter cPlus rNext =
      (((sys.rolloutBefore pe hpe0 hpe1 σ (t.1 + 1) t.isLt).map fun τ ↦
          (((Fin.init (τ.1 i).1, (τ.1 i).2), τ.2),
            ((τ.1 i).1 (Fin.last (t.1 + 1)), τ.2))) ((hiAfter, cPlus), rNext)).toReal /
        sys.probAgentAfter pe hpe0 hpe1 σ t i hiAfter cPlus := rfl

/-- Controlled Markov transition property for the plant evolution sub-step: under any joint
strategy $\sigma$, given agent $i$'s post-control history `(hiAfter, cPlus)` at stage $t$ with
positive probability, the conditional probability that $R^i_{t+1}$ equals `rNext` is given by
`reducedCtrlKernel`, depending only on $R^i_{t^+} = (x^i_t, c_{t^+})$ and $U^i_t = u^i_t$. -/
theorem condProbReducedBeforeSucc_eq_reducedCtrlKernel (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hiAfter : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) (rNext : sys.AgentReducedStateBefore i (t.1 + 1))
    (hpos : 0 < sys.probAgentAfter pe hpe0 hpe1 σ t i hiAfter cPlus) :
    sys.condProbReducedBeforeSucc pe hpe0 hpe1 σ t i hiAfter cPlus rNext =
      (sys.reducedCtrlKernel i t
        (hiAfter.1 (Fin.last t.1), cPlus) (hiAfter.2 (Fin.last t.1)) rNext).toReal := by
  classical
  rcases rNext with ⟨xiNext, cNext⟩
  rw [condProbReducedBeforeSucc, div_eq_iff (ne_of_gt hpos), PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun τ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]),
    ← Equiv.sum_comp (sys.trajBeforeSuccDecompEquiv i t.1), Fintype.sum_prod_type, Finset.sum_comm]
  trans ∑ c' : CommonInfoBefore sys.State (t.1 + 1),
      ∑ hiA' : LocalHistAfter sys.State sys.Action i t.1,
        ∑ xi' : sys.State i,
          ∑ hjB : LocalHistBefore sys.State sys.Action (!i) (t.1 + 1),
            if c' = cPlus ∧ hiA' = hiAfter ∧ xi' = xiNext ∧ cNext = cPlus
              then sys.probBefore pe hpe0 hpe1 σ t.isLt
                (pairAt i (Fin.snoc hiA'.1 xi', hiA'.2) hjB) c'
              else 0
  · refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun hiA' _ ↦ Finset.sum_congr rfl fun xi' _ ↦
      Finset.sum_congr rfl fun hjB _ ↦ ?_
    have hpb : (sys.trajBeforeSuccDecompEquiv i t.1 (((hiA', xi'), hjB), c')).1 i =
        (Fin.snoc hiA'.1 xi', hiA'.2) := by
      change pairAt (α := fun b ↦ LocalHistBefore sys.State sys.Action b (t.1 + 1)) i
          (Fin.snoc hiA'.1 xi', hiA'.2) hjB i = (Fin.snoc hiA'.1 xi', hiA'.2)
      exact pairAt_self _ _ _
    have hpc : (sys.trajBeforeSuccDecompEquiv i t.1 (((hiA', xi'), hjB), c')).2 = c' := rfl
    split_ifs with hL hR hR2
    · rfl
    · exfalso; apply hR
      rw [hpb, hpc] at hL
      dsimp only at hL
      rw [Fin.init_snoc, Fin.snoc_last] at hL
      have p1 := (Prod.mk.inj hL).1; have p2 := (Prod.mk.inj hL).2
      have hc' : c' = cPlus := (Prod.mk.inj p1).2.symm
      exact ⟨hc', (Prod.mk.inj p1).1.symm, (Prod.mk.inj p2).1.symm, (Prod.mk.inj p2).2.trans hc'⟩
    · exfalso; apply hL; rcases hR2 with ⟨rfl, rfl, rfl, rfl⟩
      rw [hpb, hpc]
      dsimp only
      rw [Fin.init_snoc, Fin.snoc_last]
    · rfl
  by_cases hc : cNext = cPlus
  · rw [hc, sys.reducedCtrlKernel_apply_self, Finset.sum_eq_single cPlus]
    · rw [Finset.sum_eq_single hiAfter]
      · rw [Finset.sum_eq_single xiNext]
        · simp only [true_and, ↓reduceIte]
          have hsumAgent :
              (∑ hjB : LocalHistBefore sys.State sys.Action (!i) (t.1 + 1),
                sys.probBefore pe hpe0 hpe1 σ t.isLt
                  (pairAt i (Fin.snoc hiAfter.1 xiNext, hiAfter.2) hjB) cPlus) =
              sys.probAgentBefore pe hpe0 hpe1 σ t.isLt i
                (Fin.snoc hiAfter.1 xiNext, hiAfter.2) cPlus := rfl
          rw [hsumAgent, sys.probAgentBefore_eq_mul, sys.localWeightBefore_succ_eq i (σ i) t.isLt,
            sys.sumLocalWeightBefore_succ_eq_sumLocalWeightAfter, sys.probAgentAfter_eq_mul]
          simp only [Fin.init_snoc, Fin.snoc_last]; ring
        · intro x' _ hxNe; simp [hxNe]
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      · intro hiA' _ hneHi; simp [hneHi]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    · intro c' _ hcNe; simp [hcNe]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  · rw [sys.reducedCtrlKernel_eq_zero_of_snd_ne i t
        (hiAfter.1 (Fin.last t.1), cPlus) (hiAfter.2 (Fin.last t.1)) (xiNext, cNext) hc,
      ENNReal.toReal_zero, zero_mul]
    simp [hc]

/-- Conditional expected instantaneous communication cost
$\mathbb{E}^\sigma[\rho(X_t)\mathbf{1}_{\{M^{\mathrm{or}}_t = 1\}} \mid H^i_t = h^i_t, C_t = c_t]$
given agent $i$'s pre-communication history `(hi, c)` at stage $t \in \mathrm{Fin}\,T$. -/
noncomputable def condExpCommCost (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hi : LocalHistBefore sys.State sys.Action i t.1)
    (c : CommonInfoBefore sys.State t.1) : ℝ :=
  (∑ ui : sys.Action i,
    ∑ hjA : LocalHistAfter sys.State sys.Action (!i) t.1,
      ∑ z : CommMsg sys.State,
        ∑ m : Bool → CommAct,
          let τ : TrajAfter sys.State sys.Action t.1 :=
            (pairAt i (hi.1, Fin.snoc hi.2 ui) hjA, appendCommonInfo c z m)
          (sys.rolloutAfter pe hpe0 hpe1 σ t τ).toReal *
            (ρ τ.currJointState * (if commOr τ.currCommAct = 1 then 1 else 0))) /
    sys.probAgentBefore pe hpe0 hpe1 σ (Nat.le_of_lt t.isLt) i hi c

/-- Unfolding formula for `condExpCommCost`. -/
lemma condExpCommCost_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hi : LocalHistBefore sys.State sys.Action i t.1)
    (c : CommonInfoBefore sys.State t.1) :
    sys.condExpCommCost pe hpe0 hpe1 ρ σ t i hi c =
      (∑ ui : sys.Action i,
        ∑ hjA : LocalHistAfter sys.State sys.Action (!i) t.1,
          ∑ z : CommMsg sys.State,
            ∑ m : Bool → CommAct,
              let τ : TrajAfter sys.State sys.Action t.1 :=
                (pairAt i (hi.1, Fin.snoc hi.2 ui) hjA, appendCommonInfo c z m)
              (sys.rolloutAfter pe hpe0 hpe1 σ t τ).toReal *
                (ρ τ.currJointState * (if commOr τ.currCommAct = 1 then 1 else 0))) /
        sys.probAgentBefore pe hpe0 hpe1 σ (Nat.le_of_lt t.isLt) i hi c := rfl

/-- Conditional stage communication cost identity: under any joint strategy $\sigma$, given agent
$i$'s pre-communication history `(hi, c)` at stage $t$ with positive probability, the conditional
expected instantaneous communication cost equals `reducedCommCost`, depending only on
$R^i_t = (x^i_t, c_t)$, $M^i_t = f^i_t(h^i_t, c_t)$, and $\sigma_{-i}$. -/
theorem condExpCommCost_eq_reducedCommCost (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hi : LocalHistBefore sys.State sys.Action i t.1)
    (c : CommonInfoBefore sys.State t.1)
    (hpos : 0 < sys.probAgentBefore pe hpe0 hpe1 σ (Nat.le_of_lt t.isLt) i hi c) :
    sys.condExpCommCost pe hpe0 hpe1 ρ σ t i hi c =
      sys.reducedCommCost ρ i (σ (!i)) t (hi.1 (Fin.last t.1), c) ((σ i).comm t (hi, c)) := by
  classical
  rw [condExpCommCost, div_eq_iff (ne_of_gt hpos), Finset.sum_comm]
  have hcollapseUi : ∀ hjA : LocalHistAfter sys.State sys.Action (!i) t.1,
      (∑ ui : sys.Action i, ∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
        let τ : TrajAfter sys.State sys.Action t.1 :=
          (pairAt i (hi.1, Fin.snoc hi.2 ui) hjA, appendCommonInfo c z m)
        (sys.rolloutAfter pe hpe0 hpe1 σ t τ).toReal *
          (ρ τ.currJointState * (if commOr τ.currCommAct = 1 then 1 else 0))) =
      ∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
        channelTraceWeight pe (appendCommonInfo c z m) *
          (sys.localWeightBefore i (σ i) (Nat.le_of_lt t.isLt) hi c *
            (if m i = (σ i).comm t (hi, c) then 1 else 0) *
            msgLocalMatch i z (hi.1 (Fin.last t.1))) *
          sys.localWeightAfter (!i) (σ (!i)) t hjA (appendCommonInfo c z m) *
          (ρ (pairAt i (hi.1 (Fin.last t.1)) (hjA.1 (Fin.last t.1))) *
            (if commOr m = 1 then 1 else 0)) := by
    intro hjA
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let cPlus := appendCommonInfo c z m
    rw [Finset.sum_eq_single ((σ i).ctrl t (hi, cPlus))]
    · change sys.probAfter pe hpe0 hpe1 σ t
          (pairAt i (hi.1, Fin.snoc hi.2 ((σ i).ctrl t (hi, cPlus))) hjA) cPlus * _ = _
      rw [sys.probAfter_pairAt_eq_mul, sys.localWeightAfter_snoc_ctrl, sys.currJointState_pairAt]
      simp only [cPlus, appendCommonInfo_fst, appendCommonInfo_snd, Fin.init_snoc, Fin.snoc_last,
        TrajAfter.currCommAct_apply]
    · intro ui _ huiNe
      change sys.probAfter pe hpe0 hpe1 σ t (pairAt i (hi.1, Fin.snoc hi.2 ui) hjA) cPlus * _ = 0
      rw [sys.probAfter_pairAt_eq_mul,
        sys.localWeightAfter_snoc_of_ne i (σ i) t hi cPlus ui huiNe, mul_zero, zero_mul, zero_mul]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  simp_rw [hcollapseUi]
  rw [← Equiv.sum_comp (sys.localHistAfterEquiv (!i) t.1), Fintype.sum_prod_type]
  have hcollapseUj : ∀ hj : LocalHistBefore sys.State sys.Action (!i) t.1,
      (∑ uj : sys.Action (!i), ∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
        channelTraceWeight pe (appendCommonInfo c z m) *
          (sys.localWeightBefore i (σ i) (Nat.le_of_lt t.isLt) hi c *
            (if m i = (σ i).comm t (hi, c) then 1 else 0) *
            msgLocalMatch i z (hi.1 (Fin.last t.1))) *
          sys.localWeightAfter (!i) (σ (!i)) t (hj.1, Fin.snoc hj.2 uj) (appendCommonInfo c z m) *
          (ρ (pairAt i (hi.1 (Fin.last t.1)) (hj.1 (Fin.last t.1))) *
            (if commOr m = 1 then 1 else 0))) =
      ∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
        channelTraceWeight pe (appendCommonInfo c z m) *
          (sys.localWeightBefore i (σ i) (Nat.le_of_lt t.isLt) hi c *
            (if m i = (σ i).comm t (hi, c) then 1 else 0) *
            msgLocalMatch i z (hi.1 (Fin.last t.1))) *
          (sys.localWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) hj c *
            (if m (!i) = (σ (!i)).comm t (hj, c) then 1 else 0) *
            msgLocalMatch (!i) z (hj.1 (Fin.last t.1))) *
          (ρ (pairAt i (hi.1 (Fin.last t.1)) (hj.1 (Fin.last t.1))) *
            (if commOr m = 1 then 1 else 0)) := by
    intro hj
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let cPlus := appendCommonInfo c z m
    rw [Finset.sum_eq_single ((σ (!i)).ctrl t (hj, cPlus))]
    · rw [sys.localWeightAfter_snoc_ctrl]
      have h1 : (Fin.init cPlus.1, Fin.init cPlus.2) = c := by
        have hc1 : cPlus.1 = Fin.snoc c.1 z := appendCommonInfo_fst c z m
        have hc2 : cPlus.2 = Fin.snoc c.2 m := appendCommonInfo_snd c z m
        refine Prod.ext ?_ ?_
        · rw [hc1]; exact Fin.init_snoc (α := fun _ ↦ CommMsg sys.State) z c.1
        · rw [hc2]; exact Fin.init_snoc (α := fun _ ↦ Bool → CommAct) m c.2
      have h2 : cPlus.2 (Fin.last t.1) = m := by
        have hc2 : cPlus.2 = Fin.snoc c.2 m := appendCommonInfo_snd c z m
        rw [hc2]; exact Fin.snoc_last (α := fun _ ↦ Bool → CommAct) m c.2
      have h3 : cPlus.1 (Fin.last t.1) = z := by
        have hc1 : cPlus.1 = Fin.snoc c.1 z := appendCommonInfo_fst c z m
        rw [hc1]; exact Fin.snoc_last (α := fun _ ↦ CommMsg sys.State) z c.1
      rw [h1, h2, h3]
    · intro uj _ hujNe
      rw [sys.localWeightAfter_snoc_of_ne (!i) (σ (!i)) t hj cPlus uj hujNe, mul_zero, zero_mul]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  trans ∑ hj : LocalHistBefore sys.State sys.Action (!i) t.1,
      ∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
        channelTraceWeight pe (appendCommonInfo c z m) *
          (sys.localWeightBefore i (σ i) (Nat.le_of_lt t.isLt) hi c *
            (if m i = (σ i).comm t (hi, c) then 1 else 0) *
            msgLocalMatch i z (hi.1 (Fin.last t.1))) *
          (sys.localWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) hj c *
            (if m (!i) = (σ (!i)).comm t (hj, c) then 1 else 0) *
            msgLocalMatch (!i) z (hj.1 (Fin.last t.1))) *
          (ρ (pairAt i (hi.1 (Fin.last t.1)) (hj.1 (Fin.last t.1))) *
            (if commOr m = 1 then 1 else 0))
  · exact Finset.sum_congr rfl fun hj _ ↦ hcollapseUj hj
  rw [reducedCommCost, Finset.sum_mul, sys.probAgentBefore_eq_mul]
  refine Finset.sum_congr rfl fun hj _ ↦ ?_
  let mi : CommAct := (σ i).comm t (hi, c)
  let mj : CommAct := (σ (!i)).comm t (hj, c)
  let mJoint : Bool → CommAct := pairAt (α := fun _ ↦ CommAct) i mi mj
  let xJoint := pairAt i (hi.1 (Fin.last t.1)) (hj.1 (Fin.last t.1))
  have hmCollapse : ∀ z : CommMsg sys.State,
      (∑ m : Bool → CommAct,
        channelTraceWeight pe (appendCommonInfo c z m) *
          (sys.localWeightBefore i (σ i) (Nat.le_of_lt t.isLt) hi c *
            (if m i = mi then 1 else 0) * msgLocalMatch i z (hi.1 (Fin.last t.1))) *
          (sys.localWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) hj c *
            (if m (!i) = mj then 1 else 0) * msgLocalMatch (!i) z (hj.1 (Fin.last t.1))) *
          (ρ xJoint * (if commOr m = 1 then 1 else 0))) =
      (channelTraceWeight pe c * sys.localWeightBefore i (σ i) (Nat.le_of_lt t.isLt) hi c *
        sys.localWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) hj c *
        (ρ xJoint * (if commOr mJoint = 1 then 1 else 0))) *
        (channelPMF pe hpe0 hpe1 xJoint mJoint z).toReal := by
    intro z
    rw [Finset.sum_eq_single mJoint]
    · have hctw : channelTraceWeight pe (appendCommonInfo c z mJoint) =
          channelTraceWeight pe c * channelStepScalar pe z mJoint := by
        change channelTraceWeight pe
            (Fin.init (appendCommonInfo c z mJoint).1,
              Fin.init (appendCommonInfo c z mJoint).2) *
          channelStepScalar pe ((appendCommonInfo c z mJoint).1 (Fin.last t.1))
            ((appendCommonInfo c z mJoint).2 (Fin.last t.1)) = _
        have h1 : (Fin.init (appendCommonInfo c z mJoint).1,
            Fin.init (appendCommonInfo c z mJoint).2) = c := by
          rw [appendCommonInfo_fst, appendCommonInfo_snd]
          exact Prod.ext (Fin.init_snoc (α := fun _ ↦ CommMsg sys.State) z c.1)
            (Fin.init_snoc (α := fun _ ↦ Bool → CommAct) mJoint c.2)
        have h2 : (appendCommonInfo c z mJoint).1 (Fin.last t.1) = z := by
          rw [appendCommonInfo_fst]; exact Fin.snoc_last (α := fun _ ↦ CommMsg sys.State) z c.1
        have h3 : (appendCommonInfo c z mJoint).2 (Fin.last t.1) = mJoint := by
          rw [appendCommonInfo_snd]; exact Fin.snoc_last (α := fun _ ↦ Bool → CommAct) mJoint c.2
        rw [h1, h2, h3]
      have hchan : (channelPMF pe hpe0 hpe1 xJoint mJoint z).toReal =
          channelStepScalar pe z mJoint *
            msgLocalMatch i z (hi.1 (Fin.last t.1)) *
            msgLocalMatch (!i) z (hj.1 (Fin.last t.1)) := by
        rw [sys.toReal_channelPMF_eq_mul_msgLocalMatch, mul_assoc,
          msgLocalMatch_pairAt_not i z (hi.1 (Fin.last t.1)) (hj.1 (Fin.last t.1)), ← mul_assoc]
      have hmSelf : mJoint i = mi := by
        dsimp only [mJoint]; exact pairAt_self (α := fun _ ↦ CommAct) i mi mj
      have hmNot : mJoint (!i) = mj := by
        dsimp only [mJoint]; exact pairAt_not (α := fun _ ↦ CommAct) i mi mj
      rw [hctw, hchan, ite_eq_left_iff.mpr (fun h ↦ absurd hmSelf h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hmNot h)]
      ring
    · intro m _ hmNe
      by_cases hmiEq : m i = mi
      · have hmjNe : m (!i) ≠ mj := by
          intro hmjEq; apply hmNe; ext b; by_cases hb : b = i
          · subst hb; simp [mJoint, hmiEq]
          · have hbn : b = !i := Bool.eq_not_iff.mpr hb; subst hbn; simp [mJoint, hmjEq]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmjNe), mul_zero, zero_mul, mul_zero, zero_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmiEq), mul_zero, zero_mul, mul_zero, zero_mul,
          zero_mul]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  trans ∑ z : CommMsg sys.State,
      (channelTraceWeight pe c * sys.localWeightBefore i (σ i) (Nat.le_of_lt t.isLt) hi c *
        sys.localWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) hj c *
        (ρ xJoint * (if commOr mJoint = 1 then 1 else 0))) *
        (channelPMF pe hpe0 hpe1 xJoint mJoint z).toReal
  · exact Finset.sum_congr rfl fun z _ ↦ hmCollapse z
  rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one,
    ← sys.toReal_otherCondPMFBefore_mul_sum (!i) (σ (!i)) (Nat.le_of_lt t.isLt) c hj]
  dsimp only [xJoint, mJoint, mi, mj]; ring

/-- Conditional expected instantaneous control cost
$\mathbb{E}^\sigma[c_t(X_t, U_t) \mid H^i_{t^+} = h^i_{t^+}, C_{t^+} = c^+]$ given agent $i$'s
post-control history `(hiAfter, cPlus)` at stage $t \in \mathrm{Fin}\,T$. -/
noncomputable def condExpCtrlCost (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hiAfter : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) : ℝ :=
  (∑ hj : LocalHistAfter sys.State sys.Action (!i) t.1,
    let τ : TrajAfter sys.State sys.Action t.1 := (pairAt i hiAfter hj, cPlus)
    (sys.rolloutAfter pe hpe0 hpe1 σ t τ).toReal *
      sys.controlCost t τ.currJointState τ.currJointAction) /
    sys.probAgentAfter pe hpe0 hpe1 σ t i hiAfter cPlus

/-- Unfolding formula for `condExpCtrlCost`. -/
lemma condExpCtrlCost_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hiAfter : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.condExpCtrlCost pe hpe0 hpe1 σ t i hiAfter cPlus =
      (∑ hj : LocalHistAfter sys.State sys.Action (!i) t.1,
        let τ : TrajAfter sys.State sys.Action t.1 := (pairAt i hiAfter hj, cPlus)
        (sys.rolloutAfter pe hpe0 hpe1 σ t τ).toReal *
          sys.controlCost t τ.currJointState τ.currJointAction) /
        sys.probAgentAfter pe hpe0 hpe1 σ t i hiAfter cPlus := rfl

/-- Conditional stage control cost identity: under any joint strategy $\sigma$, given agent $i$'s
post-control history `(hiAfter, cPlus)` at stage $t$ with positive probability, the conditional
expected instantaneous control cost equals `reducedCtrlCost`, depending only on
$R^i_{t^+} = (x^i_t, c_{t^+})$, $U^i_t = u^i_t$, and $\sigma_{-i}$. -/
theorem condExpCtrlCost_eq_reducedCtrlCost (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hiAfter : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1)
    (hpos : 0 < sys.probAgentAfter pe hpe0 hpe1 σ t i hiAfter cPlus) :
    sys.condExpCtrlCost pe hpe0 hpe1 σ t i hiAfter cPlus =
      sys.reducedCtrlCost i (σ (!i)) t (hiAfter.1 (Fin.last t.1), cPlus)
        (hiAfter.2 (Fin.last t.1)) := by
  rw [condExpCtrlCost, div_eq_iff (ne_of_gt hpos), reducedCtrlCost, Finset.sum_mul,
    sys.probAgentAfter_eq_mul]
  refine Finset.sum_congr rfl fun hj _ ↦ ?_
  change sys.probAfter pe hpe0 hpe1 σ t (pairAt i hiAfter hj) cPlus * _ = _
  rw [sys.probAfter_pairAt_eq_mul, sys.currJointState_pairAt, sys.currJointAction_pairAt,
    ← sys.toReal_otherCondPMFAfter_mul_sum (!i) (σ (!i)) t cPlus hj]
  ring

/-- Single-stage composite action for agent $i$ at stage $t \in \mathrm{Fin}\,T$: a binary
communication decision $m^i_t \in \mathrm{Fin}\,2$ together with a post-communication control map
$\psi^i_t : C_{t^+} \to \mathcal{U}^i$. -/
abbrev SingleStageAgentDecision (i : Bool) (t : Fin T) : Type u :=
  ULift.{u} CommAct × (CommonInfoAfter sys.State t.1 → sys.Action i)

/-- Combined stage-$t$ Markov transition from $R^i_t = (x^i_t, c_t)$ under composite decision
$(m^i_t, \psi^i_t)$ to $R^i_{t+1} = (x^i_{t+1}, c_{t+1})$. -/
noncomputable def singleStageKernel (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (r : sys.AgentReducedStateBefore i t.1)
    (act : sys.SingleStageAgentDecision i t) :
    PMF (sys.AgentReducedStateBefore i (t.1 + 1)) :=
  (sys.reducedCommKernel pe hpe0 hpe1 i σOther t r act.1.down).bind fun rPlus ↦
    sys.reducedCtrlKernel i t rPlus (act.2 rPlus.2)

lemma singleStageKernel_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (r : sys.AgentReducedStateBefore i t.1)
    (act : sys.SingleStageAgentDecision i t) :
    sys.singleStageKernel pe hpe0 hpe1 i σOther t r act =
      (sys.reducedCommKernel pe hpe0 hpe1 i σOther t r act.1.down).bind fun rPlus ↦
        sys.reducedCtrlKernel i t rPlus (act.2 rPlus.2) := rfl

/-- `singleStageKernel` vanishes whenever `sNext.2` does not extend `c`. -/
lemma singleStageKernel_eq_zero_of_init_ne (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (xi : sys.State i) (c : CommonInfoBefore sys.State t.1)
    (act : sys.SingleStageAgentDecision i t)
    (sNext : sys.AgentReducedStateBefore i (t.1 + 1))
    (hne : (Fin.init sNext.2.1, Fin.init sNext.2.2) ≠ c) :
    sys.singleStageKernel pe hpe0 hpe1 i σOther t (xi, c) act sNext = 0 := by
  classical
  rw [singleStageKernel, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun rPlus _ ↦ ?_
  by_cases hcPlus : rPlus.2 = sNext.2
  · have hneR : (Fin.init rPlus.2.1, Fin.init rPlus.2.2) ≠ c := by rwa [hcPlus]
    rw [sys.reducedCommKernel_eq_zero_of_init_ne pe hpe0 hpe1 i σOther t xi c act.1.down
        rPlus.1 rPlus.2 hneR, zero_mul]
  · rw [sys.reducedCtrlKernel_eq_zero_of_snd_ne i t rPlus (act.2 rPlus.2) sNext (Ne.symm hcPlus),
      mul_zero]

/-- Combined stage-$t$ expected cost from $R^i_t = (x^i_t, c_t)$ under composite decision
$(m^i_t, \psi^i_t)$. -/
noncomputable def singleStageCost (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (r : sys.AgentReducedStateBefore i t.1)
    (act : sys.SingleStageAgentDecision i t) : ℝ :=
  sys.reducedCommCost ρ i σOther t r act.1.down +
    ∑ rPlus : sys.AgentReducedStateAfter i t.1,
      (sys.reducedCommKernel pe hpe0 hpe1 i σOther t r act.1.down rPlus).toReal *
        sys.reducedCtrlCost i σOther t rPlus (act.2 rPlus.2)

lemma singleStageCost_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (t : Fin T) (r : sys.AgentReducedStateBefore i t.1)
    (act : sys.SingleStageAgentDecision i t) :
    sys.singleStageCost pe hpe0 hpe1 ρ i σOther t r act =
      sys.reducedCommCost ρ i σOther t r act.1.down +
        ∑ rPlus : sys.AgentReducedStateAfter i t.1,
          (sys.reducedCommKernel pe hpe0 hpe1 i σOther t r act.1.down rPlus).toReal *
            sys.reducedCtrlCost i σOther t rPlus (act.2 rPlus.2) := rfl
/-- Exact $T$-stage `NonstationaryMDP` on reduced state $R^i_t = (X^i_t, C_t)$ for agent $i$'s
subproblem when agent $-i$'s strategy `σOther` is fixed. -/
noncomputable def singleAgentMDP (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) :
    NonstationaryMDP.{u} T where
  State s := sys.AgentReducedStateBefore i s.1
  Action t := sys.SingleStageAgentDecision i t
  stateFintype _ := inferInstance
  actionFintype := by
    intro _
    classical
    infer_instance
  actionNonempty _ := ⟨(ULift.up 0, fun _ ↦ Classical.arbitrary (sys.Action i))⟩
  transition t r act := sys.singleStageKernel pe hpe0 hpe1 i σOther t r act
  stageCost t r act := sys.singleStageCost pe hpe0 hpe1 ρ i σOther t r act
  terminalCost _ := 0
@[simp] lemma singleAgentMDP_state (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) (s : Fin (T + 1)) :
    (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).State s = sys.AgentReducedStateBefore i s.1 := rfl
@[simp] lemma singleAgentMDP_action (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) (t : Fin T) :
    (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).Action t = sys.SingleStageAgentDecision i t := rfl
@[simp] lemma singleAgentMDP_transition (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) (t : Fin T)
    (r : sys.AgentReducedStateBefore i t.1) (act : sys.SingleStageAgentDecision i t) :
    (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).transition t r act =
      sys.singleStageKernel pe hpe0 hpe1 i σOther t r act := rfl
@[simp] lemma singleAgentMDP_stageCost (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) (t : Fin T)
    (r : sys.AgentReducedStateBefore i t.1) (act : sys.SingleStageAgentDecision i t) :
    (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).stageCost t r act =
      sys.singleStageCost pe hpe0 hpe1 ρ i σOther t r act := rfl
@[simp] lemma singleAgentMDP_terminalCost (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (r : sys.AgentReducedStateBefore i T) :
    (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).terminalCost r = 0 := rfl
/-- Initial state distribution on `(singleAgentMDP ...).State 0` with $X^i_1 \sim P_{X^i_1}$ and
empty initial common information. -/
noncomputable def singleAgentInitPMF (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) :
    PMF ((sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).State ⟨0, Nat.zero_lt_succ T⟩) :=
  (sys.initDist i).map fun xi₀ ↦ (xi₀, (Fin.elim0, Fin.elim0))
lemma singleAgentInitPMF_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) :
    sys.singleAgentInitPMF pe hpe0 hpe1 ρ i σOther =
      (sys.initDist i).map fun xi₀ ↦ (xi₀, (Fin.elim0, Fin.elim0)) := rfl

/-- Reconstruct agent $i$'s full pre-communication information
$I^i_{k+1} = ((X^i_{1:k+1}, U^i_{1:k}), C_{k+1})$ from a $k$-step history of `singleAgentMDP`. -/
def extractInfoFromMDPHist {pe : ℝ} {hpe0 : 0 ≤ pe} {hpe1 : pe ≤ 1}
    {ρ : (∀ b : Bool, sys.State b) → ℝ} {i : Bool}
    {σOther : AgentStrategy sys.State sys.Action T (!i)} :
    ∀ {k : ℕ} (hk : k ≤ T),
      (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).History k hk →
        AgentInfoBefore sys.State sys.Action i k
  | 0, _, r₀ => ((fun _ ↦ r₀.1, Fin.elim0), r₀.2)
  | _ + 1, hk, (hPrev, act, rNext) =>
      let prev := extractInfoFromMDPHist (Nat.le_of_lt hk) hPrev
      ((Fin.snoc prev.1.1 rNext.1, Fin.snoc prev.1.2 (act.2 rNext.2)), rNext.2)
@[simp] lemma extractInfoFromMDPHist_zero {pe : ℝ} {hpe0 : 0 ≤ pe} {hpe1 : pe ≤ 1}
    {ρ : (∀ b : Bool, sys.State b) → ℝ} {i : Bool}
    {σOther : AgentStrategy sys.State sys.Action T (!i)}
    (r₀ : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).History 0 (Nat.zero_le T)) :
    sys.extractInfoFromMDPHist (Nat.zero_le T) r₀ = ((fun _ ↦ r₀.1, Fin.elim0), r₀.2) := rfl
@[simp] lemma extractInfoFromMDPHist_succ {pe : ℝ} {hpe0 : 0 ≤ pe} {hpe1 : pe ≤ 1}
    {ρ : (∀ b : Bool, sys.State b) → ℝ} {i : Bool}
    {σOther : AgentStrategy sys.State sys.Action T (!i)}
    {k : ℕ} (hk : k + 1 ≤ T)
    (hPrev : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).History k (Nat.le_of_lt hk))
    (act : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).Action ⟨k, hk⟩)
    (rNext : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).State ⟨k + 1, Nat.lt_succ_of_le hk⟩) :
    sys.extractInfoFromMDPHist hk (hPrev, act, rNext) =
      let prev := sys.extractInfoFromMDPHist (Nat.le_of_lt hk) hPrev
      ((Fin.snoc prev.1.1 rNext.1, Fin.snoc prev.1.2 (act.2 rNext.2)), rNext.2) := rfl
/-- Embed any full-history `AgentStrategy` $\sigma_i = (f^i, g^i)$ into a `HistoryStrategy` of
`singleAgentMDP`. -/
def toMDPHistoryStrategy (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (i : Bool)
    (σOther : AgentStrategy sys.State sys.Action T (!i))
    (σi : AgentStrategy sys.State sys.Action T i) :
    (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).HistoryStrategy :=
  fun k hk h ↦
    let info := sys.extractInfoFromMDPHist (Nat.le_of_lt hk) h
    (ULift.up (σi.comm ⟨k, hk⟩ info), fun cPlus ↦ σi.ctrl ⟨k, hk⟩ (info.1, cPlus))
@[simp] lemma toMDPHistoryStrategy_apply (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (i : Bool)
    (σOther : AgentStrategy sys.State sys.Action T (!i))
    (σi : AgentStrategy sys.State sys.Action T i) {k : ℕ} (hk : k < T)
    (h : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).History k (Nat.le_of_lt hk)) :
    sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i σOther σi k hk h =
      let info := sys.extractInfoFromMDPHist (Nat.le_of_lt hk) h
      (ULift.up (σi.comm ⟨k, hk⟩ info), fun cPlus ↦ σi.ctrl ⟨k, hk⟩ (info.1, cPlus)) := rfl
/-- Convert any `MarkovStrategy` $\mu$ of `singleAgentMDP` into a `SimplifiedAgentStrategy`
$(\bar{f}^i, \bar{g}^i)$. -/
def ofMDPMarkovStrategy (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (i : Bool)
    (σOther : AgentStrategy sys.State sys.Action T (!i))
    (μ : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).MarkovStrategy) :
    SimplifiedAgentStrategy sys.State sys.Action T i where
  comm t xi c := (μ t (xi, c)).1.down
  ctrl t xi cPlus := (μ t (xi, (Fin.init cPlus.1, Fin.init cPlus.2))).2 cPlus
@[simp] lemma ofMDPMarkovStrategy_comm (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (i : Bool)
    (σOther : AgentStrategy sys.State sys.Action T (!i))
    (μ : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).MarkovStrategy)
    (t : Fin T) (xi : sys.State i) (c : CommonInfoBefore sys.State t.1) :
    (sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i σOther μ).comm t xi c = (μ t (xi, c)).1.down := rfl
@[simp] lemma ofMDPMarkovStrategy_ctrl (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (i : Bool)
    (σOther : AgentStrategy sys.State sys.Action T (!i))
    (μ : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).MarkovStrategy)
    (t : Fin T) (xi : sys.State i) (cPlus : CommonInfoAfter sys.State t.1) :
    (sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i σOther μ).ctrl t xi cPlus =
      (μ t (xi, (Fin.init cPlus.1, Fin.init cPlus.2))).2 cPlus := rfl
/-- Canonical history constructor in `singleAgentMDP` from $(h^i_k, c_k)$ under $\sigma_i$. -/
def buildMDPHist (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (i : Bool)
    (σOther : AgentStrategy sys.State sys.Action T (!i))
    (σi : AgentStrategy sys.State sys.Action T i) :
    ∀ {k : ℕ} (hk : k ≤ T),
      LocalHistBefore sys.State sys.Action i k → CommonInfoBefore sys.State k →
        (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).History k hk
  | 0, _, hi, c => (hi.1 0, c)
  | k + 1, hk, hi, c =>
      let hiPrev : LocalHistBefore sys.State sys.Action i k := (Fin.init hi.1, Fin.init hi.2)
      let cPrev : CommonInfoBefore sys.State k := (Fin.init c.1, Fin.init c.2)
      let hPrev := buildMDPHist pe hpe0 hpe1 ρ i σOther σi (Nat.le_of_lt hk) hiPrev cPrev
      let act : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).Action ⟨k, hk⟩ :=
        (ULift.up (σi.comm ⟨k, hk⟩ (hiPrev, cPrev)), fun cPlus ↦ σi.ctrl ⟨k, hk⟩ (hiPrev, cPlus))
      let rNext : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).State
          ⟨k + 1, Nat.lt_succ_of_le hk⟩ := (hi.1 (Fin.last (k + 1)), c)
      (hPrev, act, rNext)
@[simp] lemma buildMDPHist_zero (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (i : Bool)
    (σOther : AgentStrategy sys.State sys.Action T (!i))
    (σi : AgentStrategy sys.State sys.Action T i)
    (hi : LocalHistBefore sys.State sys.Action i 0) (c : CommonInfoBefore sys.State 0) :
    sys.buildMDPHist pe hpe0 hpe1 ρ i σOther σi (Nat.zero_le T) hi c = (hi.1 0, c) := rfl
lemma buildMDPHist_succ (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (i : Bool)
    (σOther : AgentStrategy sys.State sys.Action T (!i))
    (σi : AgentStrategy sys.State sys.Action T i) {k : ℕ} (hk : k + 1 ≤ T)
    (hi : LocalHistBefore sys.State sys.Action i (k + 1)) (c : CommonInfoBefore sys.State (k + 1)) :
    sys.buildMDPHist pe hpe0 hpe1 ρ i σOther σi hk hi c =
      let hiPrev : LocalHistBefore sys.State sys.Action i k := (Fin.init hi.1, Fin.init hi.2)
      let cPrev : CommonInfoBefore sys.State k := (Fin.init c.1, Fin.init c.2)
      (sys.buildMDPHist pe hpe0 hpe1 ρ i σOther σi (Nat.le_of_lt hk) hiPrev cPrev,
        (ULift.up (σi.comm ⟨k, hk⟩ (hiPrev, cPrev)), fun cPlus ↦ σi.ctrl ⟨k, hk⟩ (hiPrev, cPlus)),
        (hi.1 (Fin.last (k + 1)), c)) := rfl
@[simp] lemma currState_buildMDPHist (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (i : Bool)
    (σOther : AgentStrategy sys.State sys.Action T (!i))
    (σi : AgentStrategy sys.State sys.Action T i) :
    ∀ {k : ℕ} (hk : k ≤ T) (hi : LocalHistBefore sys.State sys.Action i k)
      (c : CommonInfoBefore sys.State k),
      (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).currState hk
        (sys.buildMDPHist pe hpe0 hpe1 ρ i σOther σi hk hi c) = (hi.1 (Fin.last k), c)
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => rfl
/-- When `localWeightBefore i σi hk hi c ≠ 0`, `extractInfoFromMDPHist` on `buildMDPHist`
recovers `(hi, c)` identically. -/
lemma extractInfoFromMDPHist_buildMDPHist_of_ne_zero
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (i : Bool)
    (σOther : AgentStrategy sys.State sys.Action T (!i))
    (σi : AgentStrategy sys.State sys.Action T i) :
    ∀ {k : ℕ} (hk : k ≤ T) (hi : LocalHistBefore sys.State sys.Action i k)
      (c : CommonInfoBefore sys.State k),
      sys.localWeightBefore i σi hk hi c ≠ 0 →
      sys.extractInfoFromMDPHist hk
        (sys.buildMDPHist pe hpe0 hpe1 ρ i σOther σi hk hi c) = (hi, c)
  | 0, _, hi, c, _ => by
      dsimp only [buildMDPHist, extractInfoFromMDPHist]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · ext j; fin_cases j; rfl
      · ext j; exact Fin.elim0 j
  | k + 1, hk, hi, c, hne => by
      rw [sys.localWeightBefore_succ_eq i σi hk hi c, sys.localWeightAfter_eq] at hne
      dsimp only at hne
      have hprevNe : sys.localWeightBefore i σi (Nat.le_of_lt hk)
          (Fin.init hi.1, Fin.init hi.2) (Fin.init c.1, Fin.init c.2) ≠ 0 := by
        intro h0; apply hne; rw [h0]; simp
      have huEq : hi.2 (Fin.last k) =
          σi.ctrl ⟨k, hk⟩ ((Fin.init hi.1, Fin.init hi.2), c) := by
        classical
        by_contra hneU; apply hne
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneU), mul_zero, zero_mul]
      have ih := extractInfoFromMDPHist_buildMDPHist_of_ne_zero pe hpe0 hpe1 ρ i σOther σi
        (Nat.le_of_lt hk) (Fin.init hi.1, Fin.init hi.2) (Fin.init c.1, Fin.init c.2) hprevNe
      dsimp only [buildMDPHist, extractInfoFromMDPHist]
      rw [ih, ← huEq]
      exact Prod.ext (Prod.ext (Fin.snoc_init_self hi.1) (Fin.snoc_init_self hi.2)) rfl
end TwoAgentCommMDP
end Papers.arxiv_2104_10923
