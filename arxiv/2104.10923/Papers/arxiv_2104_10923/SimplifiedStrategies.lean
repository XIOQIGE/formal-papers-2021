module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, "Optimal communication and control
   strategies in a multi-agent MDP problem", arXiv:2104.10923 (v1),
   https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_10923.SingleAgentMDP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Simplified Strategies: Structural Reduction Without Loss of Optimality (Proposition 1)

This module formalizes Proposition 1 (`` in `Prelim_results.tex`, lines 29–40,
with proof in Appendix B `` of `AN_AppB.tex`) and its erasure-channel
generalization (Section 5 `Coordinator.tex` line 177 and Appendix D.2 `` in
`AN_App_erasure.tex`), together with the state-dependent communication cost case
(Section 5 `Coordinator.tex` eq. ``).

Building on the single-agent reduced `NonstationaryMDP` constructed in `SingleAgentMDP.lean`, we
prove both the single-agent best-response reduction and the joint strategy reduction:
1. **Exact cost bridge and Markovian optimality**: We prove an exact evaluation identity equating
   `singleAgentMDP.totalExpectedCost` with `expectedStateDepTotalCost` for every full-history
   strategy $\sigma_i = (f^i, g^i)$ of agent $i$, and apply
   `NonstationaryMDP.exists_markovStrategy_totalExpectedCost_le` from `PaperLib` to obtain a
   simplified strategy $\bar{\sigma}_i = (\bar{f}^i, \bar{g}^i)$ achieving expected total cost no
   greater than that of $\sigma_i$.
2. **Joint structural optimality (Proposition 1)**: Applying the single-agent reduction
   sequentially to agent $1$ (`false`) and agent $2$ (`true`), for every joint full-history
   strategy profile $\sigma = ((f^1, g^1), (f^2, g^2))$, there exists a joint simplified strategy
   profile $\bar{\sigma} = ((\bar{f}^1, \bar{g}^1), (\bar{f}^2, \bar{g}^2))$ achieving expected
   total cost $\le$ that of $\sigma$.

## Main declarations

- `Papers.arxiv_2104_10923.TwoAgentCommMDP.stageExpectedStateDepCost_eq_sum_singleStageCost`:
  stage-cost identity connecting `stageExpectedStateDepCost` to `singleStageCost`.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.singleAgentMDP_totalExpectedCost_eq`: exact cost
  bridge between `singleAgentMDP` and `expectedStateDepTotalCost` for arbitrary full-history
  strategies.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.exists_simplifiedAgentStrategy_le_stateDep`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.exists_simplifiedJointStrategy_le_stateDep`:
  single-agent and joint simplified-strategy optimality for general $p_e \in [0, 1]$ and
  state-dependent $\rho(X_t)$.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.exists_simplifiedAgentStrategy_le`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.exists_simplifiedJointStrategy_le`: constant-$\rho$
  erasure specializations.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.noiseless_exists_simplifiedAgentStrategy_le`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.noiseless_exists_simplifiedJointStrategy_le`:
  noiseless ($p_e = 0$) constant-$\rho$ specializations.

## Source correspondence

- `Prelim_results.tex`:
  - Proposition 1 (``, equations `` and
    ``).
- `AN_AppB.tex`:
  - Appendix B (``, lines 35–75).
- `Coordinator.tex` (line 177) and `AN_App_erasure.tex`:
  - Appendix D.2 (``, lines 240–276).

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

/-- At any stage $t \in \mathrm{Fin}\,T$, `stageExpectedStateDepCost` under
`updateJointStrategy σ i σi` equals the unnormalized-weight sum of `singleStageCost` over
$(h^i_t, c_t)$. -/
lemma stageExpectedStateDepCost_eq_sum_singleStageCost
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (i : Bool)
    (σ : JointStrategy sys.State sys.Action T)
    (σi : AgentStrategy sys.State sys.Action T i) (t : Fin T) :
    let σ' := updateJointStrategy σ i σi
    sys.stageExpectedStateDepCost pe hpe0 hpe1 ρ σ' t =
      ∑ hi : LocalHistBefore sys.State sys.Action i t.1,
        ∑ c : CommonInfoBefore sys.State t.1,
          (channelTraceWeight pe c *
            sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
            sys.sumLocalWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) c) *
          sys.singleStageCost pe hpe0 hpe1 ρ i (σ (!i)) t
            (hi.1 (Fin.last t.1), c)
            (ULift.up (σi.comm t (hi, c)), fun cPlus ↦ σi.ctrl t (hi, cPlus)) := by
  classical
  intro σ'
  have hσi : σ' i = σi := updateJointStrategy_self σ i σi
  have hσOther : σ' (!i) = σ (!i) :=
    updateJointStrategy_ne σ (by cases i <;> decide) σi
  rw [stageExpectedStateDepCost_def]
  simp_rw [mul_add, Finset.sum_add_distrib, sys.singleStageCost_def, mul_add,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · have hcommLHS :
        (∑ τ : TrajAfter sys.State sys.Action t.1,
            (sys.rolloutAfter pe hpe0 hpe1 σ' t τ).toReal *
              (ρ τ.currJointState * (if commOr τ.currCommAct = 1 then 1 else 0))) =
          ∑ τ₀ : TrajBefore sys.State sys.Action t.1,
            (sys.rolloutBefore pe hpe0 hpe1 σ' t.1 (Nat.le_of_lt t.isLt) τ₀).toReal *
              (ρ τ₀.currJointState *
                (if commOr (fun b ↦ (σ' b).comm t (τ₀.agentInfo b)) = 1 then 1 else 0)) := by
      simp_rw [rolloutAfter_def, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun τ₀ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      have hmapExp : ∀ {β : Type u} [Fintype β] (P : PMF (CommMsg sys.State))
          (g : CommMsg sys.State → β) (w : β → ℝ),
          (∑ τ : β, ((P.map g) τ).toReal * w τ) =
            ∑ z : CommMsg sys.State, (P z).toReal * w (g z) := by
        intro β _ P g w
        classical
        have hterm : ∀ τ : β,
            ((P.map g) τ).toReal * w τ =
              ∑ z : CommMsg sys.State, (if τ = g z then (P z).toReal else 0) * w τ := by
          intro τ
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun z _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]), Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          split_ifs <;> [rfl; simp]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_eq_single (g z)]
        · simp
        · intro τ _ hne; simp [hne]
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      rw [stepCommCtrl_def, hmapExp]
      let m₀ : Bool → CommAct := fun b ↦ (σ' b).comm t (τ₀.agentInfo b)
      let g : CommMsg sys.State → TrajAfter sys.State sys.Action t.1 := fun z ↦
        (fun b ↦ ((τ₀.1 b).1, Fin.snoc (τ₀.1 b).2
          ((σ' b).ctrl t (τ₀.1 b, appendCommonInfo τ₀.2 z m₀))),
          appendCommonInfo τ₀.2 z m₀)
      have hconst : ∀ z : CommMsg sys.State,
          ρ (g z).currJointState * (if commOr (g z).currCommAct = 1 then 1 else 0) =
            ρ τ₀.currJointState * (if commOr m₀ = 1 then 1 else 0) := by
        intro z
        have hm : (g z).currCommAct = m₀ := by
          ext b
          simp [g, TrajAfter.currCommAct_apply]
        rw [hm]
        rfl
      change (∑ z : CommMsg sys.State,
          (channelPMF pe hpe0 hpe1 τ₀.currJointState m₀ z).toReal *
            (ρ (g z).currJointState * (if commOr (g z).currCommAct = 1 then 1 else 0))) = _
      simp_rw [hconst, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rfl
    rw [hcommLHS, Fintype.sum_prod_type]
    let eBefore : LocalHistBefore sys.State sys.Action i t.1 ×
        LocalHistBefore sys.State sys.Action (!i) t.1 ≃
        ∀ b : Bool, LocalHistBefore sys.State sys.Action b t.1 :=
      { toFun := fun ⟨hi, hj⟩ ↦ pairAt i hi hj
        invFun := fun hAll ↦ (hAll i, hAll (!i))
        left_inv := fun ⟨hi, hj⟩ ↦ by simp
        right_inv := fun hAll ↦ by
          ext b : 1
          by_cases hb : b = i
          · subst hb; simp
          · have hbn : b = !i := Bool.eq_not_iff.mpr hb
            subst hbn; simp }
    have hsumE : ∀ g : (∀ b : Bool, LocalHistBefore sys.State sys.Action b t.1) → ℝ,
        (∑ hAll, g hAll) = ∑ hi, ∑ hj, g (eBefore (hi, hj)) :=
      fun g ↦ by rw [← Equiv.sum_comp eBefore, Fintype.sum_prod_type]
    rw [hsumE]
    refine Finset.sum_congr rfl fun hi _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sys.reducedCommCost_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun hj _ ↦ ?_
    have hprob :
        (sys.rolloutBefore pe hpe0 hpe1 σ' t.1 (Nat.le_of_lt t.isLt)
          (eBefore (hi, hj), c)).toReal =
          channelTraceWeight pe c *
            sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
            sys.localWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) hj c := by
      cases i
      · change sys.probBefore pe hpe0 hpe1 σ' (Nat.le_of_lt t.isLt) (pairAt false hi hj) c =
          channelTraceWeight pe c *
            sys.localWeightBefore false σi (Nat.le_of_lt t.isLt) hi c *
            sys.localWeightBefore true (σ true) (Nat.le_of_lt t.isLt) hj c
        rw [sys.probBefore_eq_mul_weights, hσi]
        have htrue : σ' true = σ true := hσOther
        rw [htrue]
        rfl
      · change sys.probBefore pe hpe0 hpe1 σ' (Nat.le_of_lt t.isLt) (pairAt true hi hj) c =
          channelTraceWeight pe c *
            sys.localWeightBefore true σi (Nat.le_of_lt t.isLt) hi c *
            sys.localWeightBefore false (σ false) (Nat.le_of_lt t.isLt) hj c
        rw [sys.probBefore_eq_mul_weights, hσi]
        have hfalse : σ' false = σ false := hσOther
        rw [hfalse]
        change channelTraceWeight pe c *
            sys.localWeightBefore false (σ false) (Nat.le_of_lt t.isLt) hj c *
            sys.localWeightBefore true σi (Nat.le_of_lt t.isLt) hi c = _
        ring
    rw [hprob]
    have hmulSum := sys.toReal_otherCondPMFBefore_mul_sum (!i) (σ (!i)) (Nat.le_of_lt t.isLt) c hj
    have hcurrX : TrajBefore.currJointState (eBefore (hi, hj), c) =
        pairAt i (hi.1 (Fin.last t.1)) (hj.1 (Fin.last t.1)) := by
      ext b
      by_cases hb : b = i
      · subst hb; simp [eBefore]
      · have hbn : b = !i := Bool.eq_not_iff.mpr hb
        subst hbn; simp [eBefore]
    have hcurrM : (fun b ↦ (σ' b).comm t (TrajBefore.agentInfo (eBefore (hi, hj), c) b)) =
        pairAt i (σi.comm t (hi, c)) ((σ (!i)).comm t (hj, c)) := by
      ext b
      by_cases hb : b = i
      · subst hb
        simp [eBefore, hσi]
      · have hbn : b = !i := Bool.eq_not_iff.mpr hb
        subst hbn
        simp [eBefore, hσOther]
    rw [hcurrX, hcurrM]
    calc
      channelTraceWeight pe c * sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
          sys.localWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) hj c *
          (ρ (pairAt i (hi.1 (Fin.last t.1)) (hj.1 (Fin.last t.1))) *
            (if commOr (pairAt i (σi.comm t (hi, c)) ((σ (!i)).comm t (hj, c))) = 1
             then 1 else 0))
        = channelTraceWeight pe c * sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
          ((sys.otherCondPMFBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) c hj).toReal *
            sys.sumLocalWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) c) *
          (ρ (pairAt i (hi.1 (Fin.last t.1)) (hj.1 (Fin.last t.1))) *
            (if commOr (pairAt i (σi.comm t (hi, c)) ((σ (!i)).comm t (hj, c))) = 1
             then 1 else 0)) := by rw [hmulSum]
      _ = _ := by ring
  · have hrhs :
        (∑ hi : LocalHistBefore sys.State sys.Action i t.1,
          ∑ c : CommonInfoBefore sys.State t.1,
            (channelTraceWeight pe c *
              sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
              sys.sumLocalWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) c) *
            ∑ rPlus : sys.AgentReducedStateAfter i t.1,
              (sys.reducedCommKernel pe hpe0 hpe1 i (σ (!i)) t
                (hi.1 (Fin.last t.1), c) (σi.comm t (hi, c)) rPlus).toReal *
                sys.reducedCtrlCost i (σ (!i)) t rPlus (σi.ctrl t (hi, rPlus.2))) =
        ∑ hi : LocalHistBefore sys.State sys.Action i t.1,
          ∑ cPlus : CommonInfoAfter sys.State t.1,
            ∑ hj : LocalHistAfter sys.State sys.Action (!i) t.1,
              channelTraceWeight pe cPlus *
                sys.localWeightAfter i σi t (hi.1, Fin.snoc hi.2 (σi.ctrl t (hi, cPlus))) cPlus *
                sys.localWeightAfter (!i) (σ (!i)) t hj cPlus *
                sys.controlCost t
                  (pairAt i (hi.1 (Fin.last t.1)) (hj.1 (Fin.last t.1)))
                  (pairAt i (σi.ctrl t (hi, cPlus)) (hj.2 (Fin.last t.1))) := by
      refine Finset.sum_congr rfl fun hi _ ↦ ?_
      have hsumAfter : ∀ g : sys.AgentReducedStateAfter i t.1 → ℝ,
          (∑ rPlus, g rPlus) = ∑ xi', ∑ cPlus, g (xi', cPlus) :=
        fun g ↦ Fintype.sum_prod_type g
      simp_rw [Finset.mul_sum, hsumAfter]
      rw [Finset.sum_comm, Finset.sum_eq_single (hi.1 (Fin.last t.1))]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cPlus _ ↦ ?_
        rw [Finset.sum_eq_single (Fin.init cPlus.1, Fin.init cPlus.2)]
        · have hkEq := sys.toReal_reducedCommKernel_mul_sum_eq pe hpe0 hpe1 i (σ (!i)) t
            (hi.1 (Fin.last t.1)) (Fin.init cPlus.1, Fin.init cPlus.2)
            (σi.comm t (hi, (Fin.init cPlus.1, Fin.init cPlus.2)))
            (hi.1 (Fin.last t.1)) cPlus
          simp only [↓reduceIte, one_mul] at hkEq
          have hprod :
              channelTraceWeight pe (Fin.init cPlus.1, Fin.init cPlus.2) *
                sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi
                  (Fin.init cPlus.1, Fin.init cPlus.2) *
                sys.sumLocalWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt)
                  (Fin.init cPlus.1, Fin.init cPlus.2) *
                ((sys.reducedCommKernel pe hpe0 hpe1 i (σ (!i)) t
                  (hi.1 (Fin.last t.1), (Fin.init cPlus.1, Fin.init cPlus.2))
                  (σi.comm t (hi, (Fin.init cPlus.1, Fin.init cPlus.2)))
                  (hi.1 (Fin.last t.1), cPlus)).toReal *
                  sys.reducedCtrlCost i (σ (!i)) t (hi.1 (Fin.last t.1), cPlus)
                    (σi.ctrl t (hi, cPlus))) =
              sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi
                  (Fin.init cPlus.1, Fin.init cPlus.2) *
                ((sys.reducedCommKernel pe hpe0 hpe1 i (σ (!i)) t
                  (hi.1 (Fin.last t.1), (Fin.init cPlus.1, Fin.init cPlus.2))
                  (σi.comm t (hi, (Fin.init cPlus.1, Fin.init cPlus.2)))
                  (hi.1 (Fin.last t.1), cPlus)).toReal *
                  (channelTraceWeight pe (Fin.init cPlus.1, Fin.init cPlus.2) *
                    sys.sumLocalWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt)
                      (Fin.init cPlus.1, Fin.init cPlus.2))) *
                sys.reducedCtrlCost i (σ (!i)) t (hi.1 (Fin.last t.1), cPlus)
                  (σi.ctrl t (hi, cPlus)) := by ring
          rw [hprod, hkEq, sys.reducedCtrlCost_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun hj _ ↦ ?_
          have hmulAfter := sys.toReal_otherCondPMFAfter_mul_sum (!i) (σ (!i)) t cPlus hj
          have hlAfter := sys.localWeightAfter_snoc_ctrl i σi t hi cPlus
          rw [hlAfter]
          calc
            sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi
                (Fin.init cPlus.1, Fin.init cPlus.2) *
              ((if cPlus.2 (Fin.last t.1) i =
                  σi.comm t (hi, (Fin.init cPlus.1, Fin.init cPlus.2)) then 1 else 0) *
                msgLocalMatch i (cPlus.1 (Fin.last t.1)) (hi.1 (Fin.last t.1)) *
                (channelTraceWeight pe cPlus * sys.sumLocalWeightAfter (!i) (σ (!i)) t cPlus)) *
              ((sys.otherCondPMFAfter (!i) (σ (!i)) t cPlus hj).toReal *
                sys.controlCost t (pairAt i (hi.1 (Fin.last t.1)) (hj.1 (Fin.last t.1)))
                  (pairAt i (σi.ctrl t (hi, cPlus)) (hj.2 (Fin.last t.1))))
              = channelTraceWeight pe cPlus *
                (sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi
                  (Fin.init cPlus.1, Fin.init cPlus.2) *
                  (if cPlus.2 (Fin.last t.1) i =
                      σi.comm t (hi, (Fin.init cPlus.1, Fin.init cPlus.2)) then 1 else 0) *
                  msgLocalMatch i (cPlus.1 (Fin.last t.1)) (hi.1 (Fin.last t.1))) *
                ((sys.otherCondPMFAfter (!i) (σ (!i)) t cPlus hj).toReal *
                  sys.sumLocalWeightAfter (!i) (σ (!i)) t cPlus) *
                sys.controlCost t (pairAt i (hi.1 (Fin.last t.1)) (hj.1 (Fin.last t.1)))
                  (pairAt i (σi.ctrl t (hi, cPlus)) (hj.2 (Fin.last t.1))) := by ring
            _ = _ := by rw [hmulAfter]
        · intro c _ hcNe
          have hkEq := sys.toReal_reducedCommKernel_mul_sum_eq pe hpe0 hpe1 i (σ (!i)) t
            (hi.1 (Fin.last t.1)) c (σi.comm t (hi, c)) (hi.1 (Fin.last t.1)) cPlus
          have hcNe' : (Fin.init cPlus.1, Fin.init cPlus.2) ≠ c := Ne.symm hcNe
          simp only [hcNe', ↓reduceIte, mul_zero, zero_mul] at hkEq
          calc
            channelTraceWeight pe c * sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
                sys.sumLocalWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) c *
              ((sys.reducedCommKernel pe hpe0 hpe1 i (σ (!i)) t (hi.1 (Fin.last t.1), c)
                  (σi.comm t (hi, c)) (hi.1 (Fin.last t.1), cPlus)).toReal *
                sys.reducedCtrlCost i (σ (!i)) t (hi.1 (Fin.last t.1), cPlus)
                  (σi.ctrl t (hi, cPlus)))
              = sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
                ((sys.reducedCommKernel pe hpe0 hpe1 i (σ (!i)) t (hi.1 (Fin.last t.1), c)
                    (σi.comm t (hi, c)) (hi.1 (Fin.last t.1), cPlus)).toReal *
                  (channelTraceWeight pe c *
                    sys.sumLocalWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) c)) *
                sys.reducedCtrlCost i (σ (!i)) t (hi.1 (Fin.last t.1), cPlus)
                  (σi.ctrl t (hi, cPlus)) := by ring
            _ = 0 := by rw [hkEq, mul_zero, zero_mul]
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      · intro xi' _ hxiNe
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun cPlus _ ↦ ?_
        have hkEq := sys.toReal_reducedCommKernel_mul_sum_eq pe hpe0 hpe1 i (σ (!i)) t
          (hi.1 (Fin.last t.1)) c (σi.comm t (hi, c)) xi' cPlus
        simp only [hxiNe, ↓reduceIte, zero_mul] at hkEq
        calc
          channelTraceWeight pe c * sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
              sys.sumLocalWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) c *
            ((sys.reducedCommKernel pe hpe0 hpe1 i (σ (!i)) t (hi.1 (Fin.last t.1), c)
                (σi.comm t (hi, c)) (xi', cPlus)).toReal *
              sys.reducedCtrlCost i (σ (!i)) t (xi', cPlus) (σi.ctrl t (hi, cPlus)))
            = sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
              ((sys.reducedCommKernel pe hpe0 hpe1 i (σ (!i)) t (hi.1 (Fin.last t.1), c)
                  (σi.comm t (hi, c)) (xi', cPlus)).toReal *
                (channelTraceWeight pe c *
                  sys.sumLocalWeightBefore (!i) (σ (!i)) (Nat.le_of_lt t.isLt) c)) *
              sys.reducedCtrlCost i (σ (!i)) t (xi', cPlus) (σi.ctrl t (hi, cPlus)) := by ring
          _ = 0 := by rw [hkEq, mul_zero, zero_mul]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    rw [hrhs, Fintype.sum_prod_type]
    let eAfter : (LocalHistBefore sys.State sys.Action i t.1 × sys.Action i) ×
        LocalHistAfter sys.State sys.Action (!i) t.1 ≃
        ∀ b : Bool, LocalHistAfter sys.State sys.Action b t.1 :=
      { toFun := fun ⟨⟨hi, ui⟩, hj⟩ ↦ pairAt i (hi.1, Fin.snoc hi.2 ui) hj
        invFun := fun hAll ↦
          ((((hAll i).1, Fin.init (hAll i).2), (hAll i).2 (Fin.last t.1)), hAll (!i))
        left_inv := fun ⟨⟨hi, ui⟩, hj⟩ ↦ by simp
        right_inv := fun hAll ↦ by
          ext b : 1
          by_cases hb : b = i
          · subst hb
            simp
          · have hbn : b = !i := Bool.eq_not_iff.mpr hb
            subst hbn
            simp }
    have hsumEAfter : ∀ g : (∀ b : Bool, LocalHistAfter sys.State sys.Action b t.1) → ℝ,
        (∑ hAll, g hAll) = ∑ hi, ∑ ui, ∑ hj, g (eAfter ((hi, ui), hj)) :=
      fun g ↦ by rw [← Equiv.sum_comp eAfter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [hsumEAfter]
    refine Finset.sum_congr rfl fun hi _ ↦ ?_
    conv_lhs =>
      enter [2, ui]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun cPlus _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun hj _ ↦ ?_
    rw [Finset.sum_eq_single (σi.ctrl t (hi, cPlus))]
    · have hprob :
          (sys.rolloutAfter pe hpe0 hpe1 σ' t
            (eAfter ((hi, σi.ctrl t (hi, cPlus)), hj), cPlus)).toReal =
            channelTraceWeight pe cPlus *
              sys.localWeightAfter i σi t (hi.1, Fin.snoc hi.2 (σi.ctrl t (hi, cPlus))) cPlus *
              sys.localWeightAfter (!i) (σ (!i)) t hj cPlus := by
        cases i
        · change sys.probAfter pe hpe0 hpe1 σ' t
            (pairAt false (hi.1, Fin.snoc hi.2 (σi.ctrl t (hi, cPlus))) hj) cPlus =
            channelTraceWeight pe cPlus *
              sys.localWeightAfter false σi t (hi.1, Fin.snoc hi.2 (σi.ctrl t (hi, cPlus))) cPlus *
              sys.localWeightAfter true (σ true) t hj cPlus
          rw [sys.probAfter_eq_mul_weights, hσi]
          have htrue : σ' true = σ true := hσOther
          rw [htrue]
          rfl
        · change sys.probAfter pe hpe0 hpe1 σ' t
            (pairAt true (hi.1, Fin.snoc hi.2 (σi.ctrl t (hi, cPlus))) hj) cPlus =
            channelTraceWeight pe cPlus *
              sys.localWeightAfter true σi t (hi.1, Fin.snoc hi.2 (σi.ctrl t (hi, cPlus))) cPlus *
              sys.localWeightAfter false (σ false) t hj cPlus
          rw [sys.probAfter_eq_mul_weights, hσi]
          have hfalse : σ' false = σ false := hσOther
          rw [hfalse]
          change channelTraceWeight pe cPlus *
              sys.localWeightAfter false (σ false) t hj cPlus *
              sys.localWeightAfter true σi t (hi.1, Fin.snoc hi.2 (σi.ctrl t (hi, cPlus))) cPlus = _
          ring
      rw [hprob]
      have hx : TrajAfter.currJointState (eAfter ((hi, σi.ctrl t (hi, cPlus)), hj), cPlus) =
          pairAt i (hi.1 (Fin.last t.1)) (hj.1 (Fin.last t.1)) := by
        ext b
        by_cases hb : b = i
        · subst hb; simp [eAfter]
        · have hbn : b = !i := Bool.eq_not_iff.mpr hb
          subst hbn; simp [eAfter]
      have hu : TrajAfter.currJointAction (eAfter ((hi, σi.ctrl t (hi, cPlus)), hj), cPlus) =
          pairAt i (σi.ctrl t (hi, cPlus)) (hj.2 (Fin.last t.1)) := by
        ext b
        by_cases hb : b = i
        · subst hb; simp [eAfter]
        · have hbn : b = !i := Bool.eq_not_iff.mpr hb
          subst hbn; simp [eAfter]
      rw [hx, hu]
    · intro ui _ huiNe
      have hprob0 :
          (sys.rolloutAfter pe hpe0 hpe1 σ' t (eAfter ((hi, ui), hj), cPlus)).toReal = 0 := by
        have hl0 := sys.localWeightAfter_snoc_of_ne i σi t hi cPlus ui huiNe
        cases i
        · change sys.probAfter pe hpe0 hpe1 σ' t
              (pairAt false (hi.1, Fin.snoc hi.2 ui) hj) cPlus = 0
          rw [sys.probAfter_eq_mul_weights, hσi]
          change channelTraceWeight pe cPlus *
              sys.localWeightAfter false σi t (hi.1, Fin.snoc hi.2 ui) cPlus * _ = 0
          rw [hl0, mul_zero, zero_mul]
        · change sys.probAfter pe hpe0 hpe1 σ' t (pairAt true (hi.1, Fin.snoc hi.2 ui) hj) cPlus = 0
          rw [sys.probAfter_eq_mul_weights, hσi]
          change _ * sys.localWeightAfter true σi t (hi.1, Fin.snoc hi.2 ui) cPlus = 0
          rw [hl0, mul_zero]
      rw [hprob0, zero_mul]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- One-step transition along `singleStageKernel` advances the unnormalized trajectory weight
factor from stage $t$ to stage $t + 1$. -/
private lemma singleStageKernel_continuation_sum (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (σi : AgentStrategy sys.State sys.Action T i)
    (t : Fin T) [DecidableEq (CommonInfoBefore sys.State t.1)]
    (hi : LocalHistBefore sys.State sys.Action i t.1)
    (c : CommonInfoBefore sys.State t.1)
    (V : LocalHistBefore sys.State sys.Action i (t.1 + 1) →
      CommonInfoBefore sys.State (t.1 + 1) → ℝ) :
    (channelTraceWeight pe c *
        sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
        sys.sumLocalWeightBefore (!i) σOther (Nat.le_of_lt t.isLt) c) *
      (∑ sNext : sys.AgentReducedStateBefore i (t.1 + 1),
        (sys.singleStageKernel pe hpe0 hpe1 i σOther t (hi.1 (Fin.last t.1), c)
          (ULift.up (σi.comm t (hi, c)), fun cPlus ↦ σi.ctrl t (hi, cPlus)) sNext).toReal *
          V (Fin.snoc hi.1 sNext.1, Fin.snoc hi.2 (σi.ctrl t (hi, sNext.2))) sNext.2) =
      ∑ xiNext : sys.State i,
        ∑ ui : sys.Action i,
          ∑ cPlus : CommonInfoBefore sys.State (t.1 + 1),
            (if (Fin.init cPlus.1, Fin.init cPlus.2) = c then 1 else 0) *
              (channelTraceWeight pe cPlus *
                sys.localWeightBefore i σi t.isLt (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 ui) cPlus *
                sys.sumLocalWeightBefore (!i) σOther t.isLt cPlus) *
              V (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 ui) cPlus := by
  classical
  have hexpand : ∀ sNext : sys.AgentReducedStateBefore i (t.1 + 1),
      (sys.singleStageKernel pe hpe0 hpe1 i σOther t (hi.1 (Fin.last t.1), c)
        (ULift.up (σi.comm t (hi, c)), fun cPlus ↦ σi.ctrl t (hi, cPlus)) sNext).toReal =
        ∑ rPlus : sys.AgentReducedStateAfter i t.1,
          (sys.reducedCommKernel pe hpe0 hpe1 i σOther t (hi.1 (Fin.last t.1), c)
            (σi.comm t (hi, c)) rPlus).toReal *
            (if sNext.2 = rPlus.2 then
              (sys.localKernel i t rPlus.1 (σi.ctrl t (hi, rPlus.2)) sNext.1).toReal
             else 0) := by
    intro sNext
    rw [sys.singleStageKernel_def, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun rPlus _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun rPlus _ ↦ ?_
    rw [ENNReal.toReal_mul]
    congr 1
    by_cases hcEq : sNext.2 = rPlus.2
    · have hpair : sNext = (sNext.1, rPlus.2) := Prod.ext rfl hcEq
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hcEq hnot, hpair,
        sys.reducedCtrlKernel_apply_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcEq,
        sys.reducedCtrlKernel_eq_zero_of_snd_ne i t rPlus _ sNext hcEq, ENNReal.toReal_zero]
  simp_rw [hexpand, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (hi.1 (Fin.last t.1))]
  · have hinner : ∀ cPlus : CommonInfoAfter sys.State t.1,
        (channelTraceWeight pe c *
            sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
            sys.sumLocalWeightBefore (!i) σOther (Nat.le_of_lt t.isLt) c) *
          ∑ sNext : sys.AgentReducedStateBefore i (t.1 + 1),
            (sys.reducedCommKernel pe hpe0 hpe1 i σOther t (hi.1 (Fin.last t.1), c)
              (σi.comm t (hi, c)) (hi.1 (Fin.last t.1), cPlus)).toReal *
              (if sNext.2 = cPlus then
                (sys.localKernel i t (hi.1 (Fin.last t.1)) (σi.ctrl t (hi, cPlus)) sNext.1).toReal
               else 0) *
              V (Fin.snoc hi.1 sNext.1, Fin.snoc hi.2 (σi.ctrl t (hi, sNext.2))) sNext.2 =
        ∑ xiNext : sys.State i,
          ∑ ui : sys.Action i,
            (if (Fin.init cPlus.1, Fin.init cPlus.2) = c then 1 else 0) *
              (channelTraceWeight pe cPlus *
                sys.localWeightBefore i σi t.isLt (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 ui) cPlus *
                sys.sumLocalWeightBefore (!i) σOther t.isLt cPlus) *
              V (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 ui) cPlus := by
      intro cPlus
      have hsNextSum :
          (∑ sNext : sys.AgentReducedStateBefore i (t.1 + 1),
            (sys.reducedCommKernel pe hpe0 hpe1 i σOther t (hi.1 (Fin.last t.1), c)
              (σi.comm t (hi, c)) (hi.1 (Fin.last t.1), cPlus)).toReal *
              (if sNext.2 = cPlus then
                (sys.localKernel i t (hi.1 (Fin.last t.1)) (σi.ctrl t (hi, cPlus)) sNext.1).toReal
               else 0) *
              V (Fin.snoc hi.1 sNext.1, Fin.snoc hi.2 (σi.ctrl t (hi, sNext.2))) sNext.2) =
          ∑ xiNext : sys.State i,
            (sys.reducedCommKernel pe hpe0 hpe1 i σOther t (hi.1 (Fin.last t.1), c)
              (σi.comm t (hi, c)) (hi.1 (Fin.last t.1), cPlus)).toReal *
              (sys.localKernel i t (hi.1 (Fin.last t.1)) (σi.ctrl t (hi, cPlus)) xiNext).toReal *
              V (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 (σi.ctrl t (hi, cPlus))) cPlus := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single cPlus]
        · simp
        · intro c' _ hcNe
          exact Finset.sum_eq_zero fun x _ ↦ by simp [hcNe]
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      rw [hsNextSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xiNext _ ↦ ?_
      rw [Finset.sum_eq_single (σi.ctrl t (hi, cPlus))]
      · have hkEq := sys.toReal_reducedCommKernel_mul_sum_eq pe hpe0 hpe1 i σOther t
          (hi.1 (Fin.last t.1)) c (σi.comm t (hi, c)) (hi.1 (Fin.last t.1)) cPlus
        simp only [↓reduceIte, one_mul] at hkEq
        have hsumEq := sys.sumLocalWeightBefore_succ_eq_sumLocalWeightAfter (!i) σOther t cPlus
        by_cases hcEq : (Fin.init cPlus.1, Fin.init cPlus.2) = c
        · have hlNext :
              sys.localWeightBefore i σi t.isLt
                (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 (σi.ctrl t (hi, cPlus))) cPlus =
              sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
                (if cPlus.2 (Fin.last t.1) i = σi.comm t (hi, c) then 1 else 0) *
                msgLocalMatch i (cPlus.1 (Fin.last t.1)) (hi.1 (Fin.last t.1)) *
                (sys.localKernel i t (hi.1 (Fin.last t.1)) (σi.ctrl t (hi, cPlus))
                  xiNext).toReal := by
            rw [sys.localWeightBefore_succ_eq i σi t.isLt _ cPlus]
            simp only [Fin.init_snoc, Fin.snoc_last]
            rw [sys.localWeightAfter_snoc_ctrl i σi t hi cPlus, hcEq]
          rw [hlNext, hsumEq]
          calc
            channelTraceWeight pe c * sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
                sys.sumLocalWeightBefore (!i) σOther (Nat.le_of_lt t.isLt) c *
              ((sys.reducedCommKernel pe hpe0 hpe1 i σOther t (hi.1 (Fin.last t.1), c)
                  (σi.comm t (hi, c)) (hi.1 (Fin.last t.1), cPlus)).toReal *
                (sys.localKernel i t (hi.1 (Fin.last t.1)) (σi.ctrl t (hi, cPlus))
                  xiNext).toReal *
                V (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 (σi.ctrl t (hi, cPlus))) cPlus)
              = sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
                ((sys.reducedCommKernel pe hpe0 hpe1 i σOther t (hi.1 (Fin.last t.1), c)
                    (σi.comm t (hi, c)) (hi.1 (Fin.last t.1), cPlus)).toReal *
                  (channelTraceWeight pe c *
                    sys.sumLocalWeightBefore (!i) σOther (Nat.le_of_lt t.isLt) c)) *
                (sys.localKernel i t (hi.1 (Fin.last t.1)) (σi.ctrl t (hi, cPlus))
                  xiNext).toReal *
                V (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 (σi.ctrl t (hi, cPlus))) cPlus := by ring
            _ = _ := by
              rw [hkEq]
              simp only [hcEq, ↓reduceIte]
              ring
        · simp only [hcEq, ↓reduceIte, zero_mul] at hkEq ⊢
          calc
            channelTraceWeight pe c * sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
                sys.sumLocalWeightBefore (!i) σOther (Nat.le_of_lt t.isLt) c *
              ((sys.reducedCommKernel pe hpe0 hpe1 i σOther t (hi.1 (Fin.last t.1), c)
                  (σi.comm t (hi, c)) (hi.1 (Fin.last t.1), cPlus)).toReal *
                (sys.localKernel i t (hi.1 (Fin.last t.1)) (σi.ctrl t (hi, cPlus))
                  xiNext).toReal *
                V (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 (σi.ctrl t (hi, cPlus))) cPlus)
              = sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
                ((sys.reducedCommKernel pe hpe0 hpe1 i σOther t (hi.1 (Fin.last t.1), c)
                    (σi.comm t (hi, c)) (hi.1 (Fin.last t.1), cPlus)).toReal *
                  (channelTraceWeight pe c *
                    sys.sumLocalWeightBefore (!i) σOther (Nat.le_of_lt t.isLt) c)) *
                (sys.localKernel i t (hi.1 (Fin.last t.1)) (σi.ctrl t (hi, cPlus))
                  xiNext).toReal *
                V (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 (σi.ctrl t (hi, cPlus))) cPlus := by ring
            _ = 0 := by rw [hkEq, mul_zero, zero_mul, zero_mul]
      · intro ui _ huiNe
        have hl0 : sys.localWeightBefore i σi t.isLt
            (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 ui) cPlus = 0 := by
          rw [sys.localWeightBefore_succ_eq i σi t.isLt _ cPlus, Fin.init_snoc,
            sys.localWeightAfter_snoc_of_ne i σi t hi cPlus ui huiNe, zero_mul]
        simp [hl0]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xiNext _ ↦ Finset.sum_comm
  · intro xi' _ hxiNe
    refine Finset.sum_eq_zero fun cPlus _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun sNext _ ↦ ?_
    have hkEq := sys.toReal_reducedCommKernel_mul_sum_eq pe hpe0 hpe1 i σOther t
      (hi.1 (Fin.last t.1)) c (σi.comm t (hi, c)) xi' cPlus
    simp only [hxiNe, ↓reduceIte, zero_mul] at hkEq
    calc
      channelTraceWeight pe c * sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
          sys.sumLocalWeightBefore (!i) σOther (Nat.le_of_lt t.isLt) c *
        ((sys.reducedCommKernel pe hpe0 hpe1 i σOther t (hi.1 (Fin.last t.1), c)
            (σi.comm t (hi, c)) (xi', cPlus)).toReal *
          (if sNext.2 = cPlus then
            (sys.localKernel i t xi' (σi.ctrl t (hi, cPlus)) sNext.1).toReal
           else 0) *
          V (Fin.snoc hi.1 sNext.1, Fin.snoc hi.2 (σi.ctrl t (hi, sNext.2))) sNext.2)
        = sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hi c *
          ((sys.reducedCommKernel pe hpe0 hpe1 i σOther t (hi.1 (Fin.last t.1), c)
              (σi.comm t (hi, c)) (xi', cPlus)).toReal *
            (channelTraceWeight pe c *
              sys.sumLocalWeightBefore (!i) σOther (Nat.le_of_lt t.isLt) c)) *
          (if sNext.2 = cPlus then
            (sys.localKernel i t xi' (σi.ctrl t (hi, cPlus)) sNext.1).toReal
           else 0) *
          V (Fin.snoc hi.1 sNext.1, Fin.snoc hi.2 (σi.ctrl t (hi, sNext.2))) sNext.2 := by ring
      _ = 0 := by rw [hkEq, mul_zero, zero_mul, zero_mul]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- Auxiliary single-agent MDP sharing states, actions, transitions, and stage costs with
`singleAgentMDP` while adding a terminal penalty `w sT.2` on $C_{T+1}$. -/
private noncomputable abbrev singleAgentMDPWithTerm
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (w : CommonInfoBefore sys.State T → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) :
    NonstationaryMDP T :=
  { sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther with
    terminalCost := fun sT ↦ w sT.2 }

private def toMwHist
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (w : CommonInfoBefore sys.State T → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) :
    ∀ {k : ℕ} (hk : k ≤ T),
      (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).History k hk →
      (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i σOther).History k hk
  | 0, _, s => s
  | _ + 1, hk, (h, a, s') =>
      (toMwHist pe hpe0 hpe1 ρ w i σOther (Nat.le_of_succ_le hk) h, a, s')

private def ofMwHist
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (w : CommonInfoBefore sys.State T → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) :
    ∀ {k : ℕ} (hk : k ≤ T),
      (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i σOther).History k hk →
      (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).History k hk
  | 0, _, s => s
  | _ + 1, hk, (h, a, s') =>
      (ofMwHist pe hpe0 hpe1 ρ w i σOther (Nat.le_of_succ_le hk) h, a, s')

@[simp]
private lemma ofMwHist_toMwHist
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (w : CommonInfoBefore sys.State T → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) :
    ∀ {k : ℕ} (hk : k ≤ T)
      (h : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).History k hk),
      sys.ofMwHist pe hpe0 hpe1 ρ w i σOther hk
        (sys.toMwHist pe hpe0 hpe1 ρ w i σOther hk h) = h
  | 0, _, _ => rfl
  | _ + 1, hk, (h, a, s') => by
      dsimp only [toMwHist, ofMwHist]
      rw [ofMwHist_toMwHist pe hpe0 hpe1 ρ w i σOther (Nat.le_of_succ_le hk) h]

@[simp]
private lemma currState_toMwHist
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (w : CommonInfoBefore sys.State T → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) :
    ∀ {k : ℕ} (hk : k ≤ T)
      (h : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).History k hk),
      (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i σOther).currState hk
        (sys.toMwHist pe hpe0 hpe1 ρ w i σOther hk h) =
      (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).currState hk h
  | 0, _, _ => rfl
  | _ + 1, _, (_, _, _) => rfl

@[simp]
private lemma currState_ofMwHist
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (w : CommonInfoBefore sys.State T → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) :
    ∀ {k : ℕ} (hk : k ≤ T)
      (h : (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i σOther).History k hk),
      (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).currState hk
        (sys.ofMwHist pe hpe0 hpe1 ρ w i σOther hk h) =
      (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i σOther).currState hk h
  | 0, _, _ => rfl
  | _ + 1, _, (_, _, _) => rfl

private def toMwStrategy
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (w : CommonInfoBefore sys.State T → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (π : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).HistoryStrategy) :
    (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i σOther).HistoryStrategy :=
  fun k hk h ↦ π k hk (sys.ofMwHist pe hpe0 hpe1 ρ w i σOther (Nat.le_of_lt hk) h)

@[simp]
private lemma ofMwHist_zero_eq
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i)) :
    ∀ {k : ℕ} (hk : k ≤ T)
      (h : (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ (fun _ ↦ 0) i σOther).History k hk),
      sys.ofMwHist pe hpe0 hpe1 ρ (fun _ ↦ 0) i σOther hk h = h
  | 0, _, _ => rfl
  | _ + 1, hk, (h, a, s') => by
      dsimp only [ofMwHist]
      rw [ofMwHist_zero_eq pe hpe0 hpe1 ρ i σOther (Nat.le_of_succ_le hk) h]
      rfl

@[simp]
private lemma toMwStrategy_zero_eq
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (i : Bool) (σOther : AgentStrategy sys.State sys.Action T (!i))
    (π : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).HistoryStrategy) :
    sys.toMwStrategy pe hpe0 hpe1 ρ (fun _ ↦ 0) i σOther π = π := by
  funext k hk h
  dsimp only [toMwStrategy]
  rw [sys.ofMwHist_zero_eq]

/-- Backward induction invariant equating the weighted `historyCostToGo` of
`toMDPHistoryStrategy ... σi` along `buildMDPHist` at stage $k \le T$ with the sum of remaining
stage expected costs from $k$ to $T - 1$ plus expected terminal penalty `w`. -/
private lemma sum_weighted_historyCostToGo_eq_remaining_stages
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (w : CommonInfoBefore sys.State T → ℝ) (i : Bool)
    (σ : JointStrategy sys.State sys.Action T)
    (σi : AgentStrategy sys.State sys.Action T i) :
    ∀ (r k : ℕ) (hkr : k + r = T),
      (∑ hi : LocalHistBefore sys.State sys.Action i k,
        ∑ c : CommonInfoBefore sys.State k,
          (channelTraceWeight pe c *
            sys.localWeightBefore i σi (by omega) hi c *
            sys.sumLocalWeightBefore (!i) (σ (!i)) (by omega) c) *
          (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i (σ (!i))).historyCostToGo
            (sys.toMwStrategy pe hpe0 hpe1 ρ w i (σ (!i))
              (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i)) σi)) k (by omega)
            (sys.toMwHist pe hpe0 hpe1 ρ w i (σ (!i)) (by omega)
              (sys.buildMDPHist pe hpe0 hpe1 ρ i (σ (!i)) σi (by omega) hi c))) =
        (∑ j : Fin r,
          sys.stageExpectedStateDepCost pe hpe0 hpe1 ρ (updateJointStrategy σ i σi)
            ⟨k + j.1, by omega⟩) +
        ∑ cT : CommonInfoBefore sys.State T,
          sys.probCommonBefore pe hpe0 hpe1 (updateJointStrategy σ i σi) le_rfl cT * w cT
  | 0, k, hkr => by
      have hkT : T = k := by omega
      subst hkT
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun cT _ ↦ ?_
      have hterm : ∀ hi : LocalHistBefore sys.State sys.Action i T,
          (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i (σ (!i))).historyCostToGo
            (sys.toMwStrategy pe hpe0 hpe1 ρ w i (σ (!i))
              (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i)) σi)) T le_rfl
            (sys.toMwHist pe hpe0 hpe1 ρ w i (σ (!i)) le_rfl
              (sys.buildMDPHist pe hpe0 hpe1 ρ i (σ (!i)) σi le_rfl hi cT)) = w cT := by
        intro hi
        rw [NonstationaryMDP.historyCostToGo_last]
        change (fun sT : sys.AgentReducedStateBefore i T ↦ w sT.2)
          ((sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i (σ (!i))).currState le_rfl
            (sys.toMwHist pe hpe0 hpe1 ρ w i (σ (!i)) le_rfl
              (sys.buildMDPHist pe hpe0 hpe1 ρ i (σ (!i)) σi le_rfl hi cT))) = w cT
        rw [sys.currState_toMwHist, sys.currState_buildMDPHist]
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1
      rw [← Finset.mul_sum, ← sys.sumLocalWeightBefore_eq, sys.probCommonBefore_eq_mul_sums]
      cases i
      · simp only [updateJointStrategy_self, updateJointStrategy_ne, ne_eq,
          Bool.true_eq_false, not_false_eq_true]
        rfl
      · simp only [updateJointStrategy_self, updateJointStrategy_ne, ne_eq,
          Bool.false_eq_true, not_false_eq_true]
        exact mul_right_comm _ _ _
  | r + 1, k, hkr => by
      classical
      have hk : k < T := by omega
      let M := sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i (σ (!i))
      let π₀ := sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i)) σi
      let π := sys.toMwStrategy pe hpe0 hpe1 ρ w i (σ (!i)) π₀
      have hstepTerm : ∀ (hi : LocalHistBefore sys.State sys.Action i k)
          (c : CommonInfoBefore sys.State k),
          (channelTraceWeight pe c *
            sys.localWeightBefore i σi (Nat.le_of_lt hk) hi c *
            sys.sumLocalWeightBefore (!i) (σ (!i)) (Nat.le_of_lt hk) c) *
          M.historyCostToGo π k (Nat.le_of_lt hk)
            (sys.toMwHist pe hpe0 hpe1 ρ w i (σ (!i)) (Nat.le_of_lt hk)
              (sys.buildMDPHist pe hpe0 hpe1 ρ i (σ (!i)) σi (Nat.le_of_lt hk) hi c)) =
          (channelTraceWeight pe c *
            sys.localWeightBefore i σi (Nat.le_of_lt hk) hi c *
            sys.sumLocalWeightBefore (!i) (σ (!i)) (Nat.le_of_lt hk) c) *
          (sys.singleStageCost pe hpe0 hpe1 ρ i (σ (!i)) ⟨k, hk⟩
            (hi.1 (Fin.last k), c)
            (ULift.up (σi.comm ⟨k, hk⟩ (hi, c)), fun cPlus ↦ σi.ctrl ⟨k, hk⟩ (hi, cPlus)) +
            ∑ sNext : sys.AgentReducedStateBefore i (k + 1),
              (sys.singleStageKernel pe hpe0 hpe1 i (σ (!i)) ⟨k, hk⟩
                (hi.1 (Fin.last k), c)
                (ULift.up (σi.comm ⟨k, hk⟩ (hi, c)), fun cPlus ↦ σi.ctrl ⟨k, hk⟩ (hi, cPlus))
                sNext).toReal *
              M.historyCostToGo π (k + 1) hk
                (sys.toMwHist pe hpe0 hpe1 ρ w i (σ (!i)) hk
                  (sys.buildMDPHist pe hpe0 hpe1 ρ i (σ (!i)) σi hk
                    (Fin.snoc hi.1 sNext.1, Fin.snoc hi.2 (σi.ctrl ⟨k, hk⟩ (hi, sNext.2)))
                    sNext.2))) := by
        intro hi c
        by_cases hne : sys.localWeightBefore i σi (Nat.le_of_lt hk) hi c = 0
        · simp [hne]
        · congr 1
          rw [M.historyCostToGo_step π hk]
          have hextr := sys.extractInfoFromMDPHist_buildMDPHist_of_ne_zero pe hpe0 hpe1 ρ i
            (σ (!i)) σi (Nat.le_of_lt hk) hi c hne
          have hπ : π k hk (sys.toMwHist pe hpe0 hpe1 ρ w i (σ (!i)) (Nat.le_of_lt hk)
              (sys.buildMDPHist pe hpe0 hpe1 ρ i (σ (!i)) σi (Nat.le_of_lt hk) hi c)) =
              (ULift.up (σi.comm ⟨k, hk⟩ (hi, c)), fun cPlus ↦ σi.ctrl ⟨k, hk⟩ (hi, cPlus)) := by
            dsimp only [π, π₀, toMwStrategy]
            rw [sys.ofMwHist_toMwHist, sys.toMDPHistoryStrategy_apply, hextr]
          have hcurr : M.currState (Nat.le_of_lt hk)
              (sys.toMwHist pe hpe0 hpe1 ρ w i (σ (!i)) (Nat.le_of_lt hk)
                (sys.buildMDPHist pe hpe0 hpe1 ρ i (σ (!i)) σi (Nat.le_of_lt hk) hi c)) =
              (hi.1 (Fin.last k), c) := by
            rw [sys.currState_toMwHist, sys.currState_buildMDPHist]
          rw [hπ, hcurr]
          change sys.singleStageCost pe hpe0 hpe1 ρ i (σ (!i)) ⟨k, hk⟩ _ _ +
            ∑ sNext : sys.AgentReducedStateBefore i (k + 1),
              (sys.singleStageKernel pe hpe0 hpe1 i (σ (!i)) ⟨k, hk⟩ _ _ sNext).toReal * _ = _
          congr 1
          refine Finset.sum_congr rfl fun sNext _ ↦ ?_
          by_cases hcInit : (Fin.init sNext.2.1, Fin.init sNext.2.2) = c
          · congr 2
            rw [sys.buildMDPHist_succ]
            simp only [toMwHist, Fin.init_snoc, Fin.snoc_last, hcInit]
            rfl
          · have hk0 := sys.singleStageKernel_eq_zero_of_init_ne pe hpe0 hpe1 i (σ (!i)) ⟨k, hk⟩
              (hi.1 (Fin.last k)) c
              (ULift.up (σi.comm ⟨k, hk⟩ (hi, c)), fun cPlus ↦ σi.ctrl ⟨k, hk⟩ (hi, cPlus))
              sNext hcInit
            simp only [hk0, ENNReal.toReal_zero, zero_mul]
      dsimp only [M, π, π₀] at hstepTerm
      simp_rw [hstepTerm, mul_add, Finset.sum_add_distrib]
      rw [Fin.sum_univ_succ, add_assoc]
      simp only [Fin.val_zero, add_zero]
      congr 1
      · exact (sys.stageExpectedStateDepCost_eq_sum_singleStageCost pe hpe0 hpe1 ρ i σ σi
          ⟨k, hk⟩).symm
      · refine (Finset.sum_congr rfl fun hi _ ↦
            Finset.sum_congr rfl fun c _ ↦
              sys.singleStageKernel_continuation_sum pe hpe0 hpe1 i (σ (!i)) σi ⟨k, hk⟩ hi c
                (fun hiNext cNext ↦ M.historyCostToGo π (k + 1) hk
                  (sys.toMwHist pe hpe0 hpe1 ρ w i (σ (!i)) hk
                    (sys.buildMDPHist pe hpe0 hpe1 ρ i (σ (!i)) σi hk hiNext cNext)))).trans ?_
        have hcollapseC : ∀ hi : LocalHistBefore sys.State sys.Action i k,
            (∑ c : CommonInfoBefore sys.State k,
              ∑ xiNext : sys.State i,
                ∑ ui : sys.Action i,
                  ∑ cPlus : CommonInfoBefore sys.State (k + 1),
                    (if (Fin.init cPlus.1, Fin.init cPlus.2) = c then 1 else 0) *
                      (channelTraceWeight pe cPlus *
                        sys.localWeightBefore i σi hk (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 ui)
                          cPlus *
                        sys.sumLocalWeightBefore (!i) (σ (!i)) hk cPlus) *
                      M.historyCostToGo π (k + 1) hk
                        (sys.toMwHist pe hpe0 hpe1 ρ w i (σ (!i)) hk
                          (sys.buildMDPHist pe hpe0 hpe1 ρ i (σ (!i)) σi hk
                            (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 ui) cPlus))) =
            ∑ xiNext : sys.State i,
              ∑ ui : sys.Action i,
                ∑ cPlus : CommonInfoBefore sys.State (k + 1),
                  (channelTraceWeight pe cPlus *
                    sys.localWeightBefore i σi hk (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 ui) cPlus *
                    sys.sumLocalWeightBefore (!i) (σ (!i)) hk cPlus) *
                  M.historyCostToGo π (k + 1) hk
                    (sys.toMwHist pe hpe0 hpe1 ρ w i (σ (!i)) hk
                      (sys.buildMDPHist pe hpe0 hpe1 ρ i (σ (!i)) σi hk
                        (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 ui) cPlus)) := by
          intro hi
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xiNext _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ui _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun cPlus _ ↦ ?_
          rw [Finset.sum_eq_single (Fin.init cPlus.1, Fin.init cPlus.2)]
          · simp
          · intro c _ hcNe
            have hcNe' : (Fin.init cPlus.1, Fin.init cPlus.2) ≠ c := Ne.symm hcNe
            simp [hcNe']
          · exact fun habs ↦ absurd (Finset.mem_univ _) habs
        simp_rw [hcollapseC]
        let eHist : (LocalHistBefore sys.State sys.Action i k × sys.State i × sys.Action i) ≃
            LocalHistBefore sys.State sys.Action i (k + 1) :=
          { toFun := fun ⟨hi, xiNext, ui⟩ ↦ (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 ui)
            invFun := fun hiNext ↦
              ((Fin.init hiNext.1, Fin.init hiNext.2),
                (hiNext.1 (Fin.last (k + 1)), hiNext.2 (Fin.last k)))
            left_inv := fun ⟨hi, xiNext, ui⟩ ↦ by simp
            right_inv := fun hiNext ↦ by simp }
        have hreparam :
            (∑ hi : LocalHistBefore sys.State sys.Action i k,
              ∑ xiNext : sys.State i,
                ∑ ui : sys.Action i,
                  ∑ cPlus : CommonInfoBefore sys.State (k + 1),
                    (channelTraceWeight pe cPlus *
                      sys.localWeightBefore i σi hk (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 ui)
                        cPlus *
                      sys.sumLocalWeightBefore (!i) (σ (!i)) hk cPlus) *
                    M.historyCostToGo π (k + 1) hk
                      (sys.toMwHist pe hpe0 hpe1 ρ w i (σ (!i)) hk
                        (sys.buildMDPHist pe hpe0 hpe1 ρ i (σ (!i)) σi hk
                          (Fin.snoc hi.1 xiNext, Fin.snoc hi.2 ui) cPlus))) =
            ∑ hiNext : LocalHistBefore sys.State sys.Action i (k + 1),
              ∑ cPlus : CommonInfoBefore sys.State (k + 1),
                (channelTraceWeight pe cPlus *
                  sys.localWeightBefore i σi hk hiNext cPlus *
                  sys.sumLocalWeightBefore (!i) (σ (!i)) hk cPlus) *
                M.historyCostToGo π (k + 1) hk
                  (sys.toMwHist pe hpe0 hpe1 ρ w i (σ (!i)) hk
                    (sys.buildMDPHist pe hpe0 hpe1 ρ i (σ (!i)) σi hk hiNext cPlus)) := by
          symm
          rw [← Equiv.sum_comp eHist]
          exact (Fintype.sum_prod_type _).trans
            (Finset.sum_congr rfl fun hi _ ↦ Fintype.sum_prod_type _)
        rw [hreparam, sum_weighted_historyCostToGo_eq_remaining_stages pe hpe0 hpe1 ρ w i σ σi r
          (k + 1) (by omega)]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        ext
        simp [Fin.val_succ]
        omega

/-- Expected cost identity for `singleAgentMDPWithTerm`. -/
private lemma singleAgentMDPWithTerm_totalExpectedCost_eq
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (w : CommonInfoBefore sys.State T → ℝ) (i : Bool)
    (σ : JointStrategy sys.State sys.Action T)
    (σi : AgentStrategy sys.State sys.Action T i) :
    (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i (σ (!i))).totalExpectedCost
      (sys.singleAgentInitPMF pe hpe0 hpe1 ρ i (σ (!i)))
      (sys.toMwStrategy pe hpe0 hpe1 ρ w i (σ (!i))
        (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i)) σi)) =
    sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ (updateJointStrategy σ i σi) +
      ∑ cT : CommonInfoBefore sys.State T,
        sys.probCommonBefore pe hpe0 hpe1 (updateJointStrategy σ i σi) le_rfl cT * w cT := by
  classical
  have h0 := sys.sum_weighted_historyCostToGo_eq_remaining_stages pe hpe0 hpe1 ρ w i σ σi T 0
    (zero_add T)
  simp only [zero_add, Fin.eta] at h0
  rw [expectedStateDepTotalCost_def, ← h0, NonstationaryMDP.totalExpectedCost_def]
  have hsumOther0 : ∀ c : CommonInfoBefore sys.State 0,
      sys.sumLocalWeightBefore (!i) (σ (!i)) (Nat.zero_le T) c = 1 := by
    intro c
    rw [sys.sumLocalWeightBefore_eq]
    let e0 : sys.State (!i) ≃ LocalHistBefore sys.State sys.Action (!i) 0 :=
      { toFun := fun x0 ↦ (fun _ ↦ x0, Fin.elim0)
        invFun := fun hj ↦ hj.1 0
        left_inv := fun _ ↦ rfl
        right_inv := fun hj ↦ Prod.ext (by ext x; fin_cases x; rfl) (by ext x; exact Fin.elim0 x) }
    rw [← Equiv.sum_comp e0]
    simp_rw [sys.localWeightBefore_zero_eq]
    exact PMF.sum_toReal_eq_one (sys.initDist (!i))
  let e0i : sys.State i ≃ LocalHistBefore sys.State sys.Action i 0 :=
    { toFun := fun x0 ↦ (fun _ ↦ x0, Fin.elim0)
      invFun := fun hi ↦ hi.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun hi ↦ Prod.ext (by ext x; fin_cases x; rfl) (by ext x; exact Fin.elim0 x) }
  change (∑ s₀ : sys.State i × CommonInfoBefore sys.State 0,
      (sys.singleAgentInitPMF pe hpe0 hpe1 ρ i (σ (!i)) s₀).toReal *
        (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i (σ (!i))).historyCostToGo
          (sys.toMwStrategy pe hpe0 hpe1 ρ w i (σ (!i))
            (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i)) σi)) 0 (Nat.zero_le T) s₀) = _
  rw [Fintype.sum_prod_type]
  have hcUnique : ∀ c : CommonInfoBefore sys.State 0, c = (Fin.elim0, Fin.elim0) :=
    fun c ↦ Prod.ext (by ext x; exact Fin.elim0 x) (by ext x; exact Fin.elim0 x)
  rw [← Equiv.sum_comp e0i]
  refine Finset.sum_congr rfl fun xi0 _ ↦ ?_
  rw [Finset.sum_eq_single (Fin.elim0, Fin.elim0), Finset.sum_eq_single (Fin.elim0, Fin.elim0)]
  · have hinit :
        (sys.singleAgentInitPMF pe hpe0 hpe1 ρ i (σ (!i))
          (xi0, (Fin.elim0, Fin.elim0))).toReal =
          (sys.initDist i xi0).toReal := by
      have hENN :
          ((sys.initDist i).map
            (fun xi₀ : sys.State i ↦ (xi₀, ((Fin.elim0, Fin.elim0) :
              CommonInfoBefore sys.State 0))))
            (xi0, (Fin.elim0, Fin.elim0)) =
            sys.initDist i xi0 := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single xi0]
        · simp
        · intro x' _ hne
          split_ifs with heq
          · exact absurd (Prod.mk.inj heq).1.symm hne
          · rfl
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      exact congr_arg ENNReal.toReal hENN
    rw [hinit, hsumOther0]
    simp [e0i, toMwHist, sys.localWeightBefore_zero_eq]
  · exact fun c _ hcNe ↦ absurd (hcUnique c) hcNe
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  · exact fun c _ hcNe ↦ absurd (hcUnique c) hcNe
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- For any joint strategy $\sigma$ and any full-history strategy $\sigma_i$ of agent $i$, the
total expected cost of `toMDPHistoryStrategy ... σi` in `singleAgentMDP` equals
`expectedStateDepTotalCost` of `updateJointStrategy σ i σi`. -/
theorem singleAgentMDP_totalExpectedCost_eq
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (i : Bool)
    (σ : JointStrategy sys.State sys.Action T)
    (σi : AgentStrategy sys.State sys.Action T i) :
    (sys.singleAgentMDP pe hpe0 hpe1 ρ i (σ (!i))).totalExpectedCost
      (sys.singleAgentInitPMF pe hpe0 hpe1 ρ i (σ (!i)))
      (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i)) σi) =
    sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ (updateJointStrategy σ i σi) := by
  have h0 := sys.singleAgentMDPWithTerm_totalExpectedCost_eq pe hpe0 hpe1 ρ (fun _ ↦ 0) i σ σi
  rw [sys.toMwStrategy_zero_eq] at h0
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at h0
  exact h0

/-- For any `MarkovStrategy` $\mu$ of `singleAgentMDPWithTerm`, its embedded `toHistory` has the
same `historyCostToGo` as `toMwStrategy ... (toMDPHistoryStrategy ... (ofMDPMarkovStrategy ... μ))`
from every history. -/
private lemma historyCostToGo_toHistory_eq_ofMDPMarkovStrategy
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (w : CommonInfoBefore sys.State T → ℝ) (i : Bool)
    (σOther : AgentStrategy sys.State sys.Action T (!i))
    (μ : (sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther).MarkovStrategy) :
    ∀ (r k : ℕ) (hkr : k + r = T)
      (h : (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i σOther).History k (by omega)),
      (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i σOther).historyCostToGo
        ((sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i σOther).toHistory μ) k (by omega) h =
      (sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i σOther).historyCostToGo
        (sys.toMwStrategy pe hpe0 hpe1 ρ w i σOther
          (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i σOther
            (sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i σOther μ).toAgentStrategy)) k (by omega) h
  | 0, k, hkr, h => by
      have hkT : k = T := by omega
      subst hkT
      rw [NonstationaryMDP.historyCostToGo_last, NonstationaryMDP.historyCostToGo_last]
  | r + 1, k, hkr, h => by
      classical
      have hk : k < T := by omega
      let M := sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i σOther
      let M₀ := sys.singleAgentMDP pe hpe0 hpe1 ρ i σOther
      let sSimp := sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i σOther μ
      let πμ := sys.toMwStrategy pe hpe0 hpe1 ρ w i σOther
        (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i σOther sSimp.toAgentStrategy)
      let h₀ : M₀.History k (Nat.le_of_lt hk) :=
        sys.ofMwHist pe hpe0 hpe1 ρ w i σOther (Nat.le_of_lt hk) h
      have hextrCurr :
          ((sys.extractInfoFromMDPHist (Nat.le_of_lt hk) h₀).1.1 (Fin.last k),
            (sys.extractInfoFromMDPHist (Nat.le_of_lt hk) h₀).2) =
            M.currState (Nat.le_of_lt hk) h := by
        rw [← sys.currState_ofMwHist pe hpe0 hpe1 ρ w i σOther (Nat.le_of_lt hk) h]
        cases k with
        | zero => rfl
        | succ k' =>
            rcases h with ⟨hPrev, act, rNext⟩
            dsimp only [h₀, ofMwHist]
            rw [sys.extractInfoFromMDPHist_succ, NonstationaryMDP.currState_succ]
            simp only [Fin.snoc_last]
            rfl
      rw [M.historyCostToGo_step (M.toHistory μ) hk h,
        M.historyCostToGo_step πμ hk h]
      let st : sys.AgentReducedStateBefore i k := M.currState (Nat.le_of_lt hk) h
      let act1 : sys.SingleStageAgentDecision i ⟨k, hk⟩ := M.toHistory μ k hk h
      let act2 : sys.SingleStageAgentDecision i ⟨k, hk⟩ := πμ k hk h
      have hact1 : act2.1 = act1.1 := by
        dsimp only [act1, act2, πμ, sSimp, toMwStrategy, h₀]
        rw [sys.toMDPHistoryStrategy_apply, M.toHistory_apply]
        simp only [SimplifiedAgentStrategy.toAgentStrategy_comm, sys.ofMDPMarkovStrategy_comm]
        rw [show ((sys.extractInfoFromMDPHist (Nat.le_of_lt hk) h₀).1.1 (Fin.last k),
            (sys.extractInfoFromMDPHist (Nat.le_of_lt hk) h₀).2) =
          M.currState (Nat.le_of_lt hk) h from hextrCurr]
      have hact2 : ∀ cPlus : CommonInfoAfter sys.State k,
          (Fin.init cPlus.1, Fin.init cPlus.2) = st.2 →
          act2.2 cPlus = act1.2 cPlus := by
        intro cPlus hcInit
        dsimp only [act1, act2, πμ, sSimp, toMwStrategy, h₀]
        rw [sys.toMDPHistoryStrategy_apply, M.toHistory_apply]
        simp only [SimplifiedAgentStrategy.toAgentStrategy_ctrl, sys.ofMDPMarkovStrategy_ctrl,
          hcInit]
        have hx1 : (sys.extractInfoFromMDPHist (Nat.le_of_lt hk) h₀).1.1 (Fin.last k) = st.1 :=
          congr_arg Prod.fst hextrCurr
        rw [hx1]
        rfl
      have hstage : M.stageCost ⟨k, hk⟩ st (M.toHistory μ k hk h) =
          M.stageCost ⟨k, hk⟩ st (πμ k hk h) := by
        change sys.singleStageCost pe hpe0 hpe1 ρ i σOther ⟨k, hk⟩ st act1 =
          sys.singleStageCost pe hpe0 hpe1 ρ i σOther ⟨k, hk⟩ st act2
        rw [sys.singleStageCost_def, sys.singleStageCost_def, hact1]
        congr 1
        refine Finset.sum_congr rfl fun rPlus _ ↦ ?_
        by_cases hcInit : (Fin.init rPlus.2.1, Fin.init rPlus.2.2) = st.2
        · rw [hact2 rPlus.2 hcInit]
        · have hr0 := sys.reducedCommKernel_eq_zero_of_init_ne pe hpe0 hpe1 i σOther ⟨k, hk⟩
            st.1 st.2 act1.1.down rPlus.1 rPlus.2 hcInit
          have hstEq : (st.1, st.2) = st := rfl
          have hrEq : (rPlus.1, rPlus.2) = rPlus := rfl
          rw [hstEq, hrEq] at hr0
          simp [hr0]
      have htrans : ∀ sNext : sys.AgentReducedStateBefore i (k + 1),
          M.transition ⟨k, hk⟩ st (M.toHistory μ k hk h) sNext =
            M.transition ⟨k, hk⟩ st (πμ k hk h) sNext := by
        intro sNext
        change sys.singleStageKernel pe hpe0 hpe1 i σOther ⟨k, hk⟩ st act1 sNext =
          sys.singleStageKernel pe hpe0 hpe1 i σOther ⟨k, hk⟩ st act2 sNext
        by_cases hcInit : (Fin.init sNext.2.1, Fin.init sNext.2.2) = st.2
        · rw [sys.singleStageKernel_def, sys.singleStageKernel_def, hact1,
            PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
          refine Finset.sum_congr rfl fun rPlus _ ↦ ?_
          by_cases hrEq : rPlus.2 = sNext.2
          · have hrInit : (Fin.init rPlus.2.1, Fin.init rPlus.2.2) = st.2 := by
              rw [hrEq]
              exact hcInit
            rw [hact2 rPlus.2 hrInit]
          · have hneSnd : sNext.2 ≠ rPlus.2 := Ne.symm hrEq
            rw [sys.reducedCtrlKernel_eq_zero_of_snd_ne i ⟨k, hk⟩ rPlus _ sNext hneSnd,
              sys.reducedCtrlKernel_eq_zero_of_snd_ne i ⟨k, hk⟩ rPlus _ sNext hneSnd,
              mul_zero]
        · have h0L := sys.singleStageKernel_eq_zero_of_init_ne pe hpe0 hpe1 i σOther ⟨k, hk⟩
            st.1 st.2 act1 sNext hcInit
          have h0R := sys.singleStageKernel_eq_zero_of_init_ne pe hpe0 hpe1 i σOther ⟨k, hk⟩
            st.1 st.2 act2 sNext hcInit
          exact h0L.trans h0R.symm
      rw [hstage]
      congr 1
      refine Finset.sum_congr rfl fun sNext _ ↦ ?_
      rw [htrans sNext]
      congr 1
      have hmarkov1 := M.historyCostToGo_toHistory μ (k + 1) hk (h, M.toHistory μ k hk h, sNext)
      have hmarkov2 := M.historyCostToGo_toHistory μ (k + 1) hk (h, πμ k hk h, sNext)
      have hih := historyCostToGo_toHistory_eq_ofMDPMarkovStrategy pe hpe0 hpe1 ρ w i σOther μ
        r (k + 1) (by omega) (h, πμ k hk h, sNext)
      rw [hmarkov1, NonstationaryMDP.currState_succ, ← hih, hmarkov2,
        NonstationaryMDP.currState_succ]

/-- For any joint strategy profile $\sigma$ and any agent $i \in \mathrm{Bool}$, there exists a
simplified strategy $\bar{\sigma}_i = (\bar{f}^i, \bar{g}^i)$ depending only on $(X^i_t, C_t)$ and
$(X^i_t, C_{t^+})$ such that replacing $\sigma_i$ by $\bar{\sigma}_i$ achieves expected total cost
at most that of any full-history strategy $\sigma_i$ of agent $i$ (for general $p_e \in [0, 1]$ and
state-dependent $\rho$). -/
theorem exists_simplifiedAgentStrategy_le_stateDep
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ) (i : Bool)
    (σ : JointStrategy sys.State sys.Action T) :
    ∃ s_i : SimplifiedAgentStrategy sys.State sys.Action T i,
      ∀ σi : AgentStrategy sys.State sys.Action T i,
        sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ
          (updateJointStrategy σ i s_i.toAgentStrategy) ≤
        sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ
          (updateJointStrategy σ i σi) := by
  let M := sys.singleAgentMDP pe hpe0 hpe1 ρ i (σ (!i))
  let initP := sys.singleAgentInitPMF pe hpe0 hpe1 ρ i (σ (!i))
  obtain ⟨μ, hμ⟩ := M.exists_markovStrategy_totalExpectedCost_le initP
  refine ⟨sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i (σ (!i)) μ, fun σi ↦ ?_⟩
  rw [← sys.singleAgentMDP_totalExpectedCost_eq pe hpe0 hpe1 ρ i σ
      (sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i (σ (!i)) μ).toAgentStrategy,
    ← sys.singleAgentMDP_totalExpectedCost_eq pe hpe0 hpe1 ρ i σ σi]
  have heq :
      M.totalExpectedCost initP (M.toHistory μ) =
        M.totalExpectedCost initP
          (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i))
            (sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i (σ (!i)) μ).toAgentStrategy) := by
    rw [NonstationaryMDP.totalExpectedCost_def, NonstationaryMDP.totalExpectedCost_def]
    refine Finset.sum_congr rfl fun s0 _ ↦ congr_arg ((initP s0).toReal * ·) ?_
    have h0 := sys.historyCostToGo_toHistory_eq_ofMDPMarkovStrategy pe hpe0 hpe1 ρ (fun _ ↦ 0) i
      (σ (!i)) μ T 0 (zero_add T) s0
    rwa [sys.toMwStrategy_zero_eq] at h0
  rw [← heq]
  exact hμ (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i)) σi)

/-- Restricting both agents to simplified strategies $M^i_t = \bar{f}^i_t(X^i_t, C_t)$ and
$U^i_t = \bar{g}^i_t(X^i_t, C_{t^+})$ is without loss of optimality for general $p_e \in [0, 1]$
and state-dependent communication cost $\rho(X_t)$. -/
theorem exists_simplifiedJointStrategy_le_stateDep
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (σ : JointStrategy sys.State sys.Action T) :
    ∃ s : SimplifiedJointStrategy sys.State sys.Action T,
      sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ s.toJointStrategy ≤
        sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ σ := by
  obtain ⟨s0, hs0⟩ := sys.exists_simplifiedAgentStrategy_le_stateDep pe hpe0 hpe1 ρ false σ
  have h1 : sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ
      (updateJointStrategy σ false s0.toAgentStrategy) ≤
      sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ σ := by
    simpa [updateJointStrategy_eq_self] using hs0 (σ false)
  let σ₁ := updateJointStrategy σ false s0.toAgentStrategy
  obtain ⟨s1, hs1⟩ := sys.exists_simplifiedAgentStrategy_le_stateDep pe hpe0 hpe1 ρ true σ₁
  have h2 : sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ
      (updateJointStrategy σ₁ true s1.toAgentStrategy) ≤
      sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ σ₁ := by
    simpa [updateJointStrategy_eq_self] using hs1 (σ₁ true)
  let s : SimplifiedJointStrategy sys.State sys.Action T := fun b ↦ Bool.rec s0 s1 b
  have hsEq : s.toJointStrategy = updateJointStrategy σ₁ true s1.toAgentStrategy := by
    ext b : 1
    cases b <;> simp [s, σ₁]
  refine ⟨s, ?_⟩
  rw [hsEq]
  exact h2.trans h1

/-- Single-agent simplified-strategy optimality for erasure channel $p_e \in [0, 1]$ and constant
communication cost $\rho \in \mathbb{R}$. -/
theorem exists_simplifiedAgentStrategy_le
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1) (ρ : ℝ) (i : Bool)
    (σ : JointStrategy sys.State sys.Action T) :
    ∃ s_i : SimplifiedAgentStrategy sys.State sys.Action T i,
      ∀ σi : AgentStrategy sys.State sys.Action T i,
        sys.expectedTotalCost pe hpe0 hpe1 ρ
          (updateJointStrategy σ i s_i.toAgentStrategy) ≤
        sys.expectedTotalCost pe hpe0 hpe1 ρ
          (updateJointStrategy σ i σi) :=
  sys.exists_simplifiedAgentStrategy_le_stateDep pe hpe0 hpe1 (fun _ ↦ ρ) i σ

/-- Joint simplified-strategy optimality for erasure channel $p_e \in [0, 1]$ and constant
communication cost $\rho \in \mathbb{R}$. -/
theorem exists_simplifiedJointStrategy_le
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1) (ρ : ℝ)
    (σ : JointStrategy sys.State sys.Action T) :
    ∃ s : SimplifiedJointStrategy sys.State sys.Action T,
      sys.expectedTotalCost pe hpe0 hpe1 ρ s.toJointStrategy ≤
        sys.expectedTotalCost pe hpe0 hpe1 ρ σ :=
  sys.exists_simplifiedJointStrategy_le_stateDep pe hpe0 hpe1 (fun _ ↦ ρ) σ

/-- Single-agent simplified-strategy optimality in the noiseless model ($p_e = 0$) with constant
communication cost $\rho \in \mathbb{R}$. -/
theorem noiseless_exists_simplifiedAgentStrategy_le
    (ρ : ℝ) (i : Bool) (σ : JointStrategy sys.State sys.Action T) :
    ∃ s_i : SimplifiedAgentStrategy sys.State sys.Action T i,
      ∀ σi : AgentStrategy sys.State sys.Action T i,
        sys.noiselessExpectedTotalCost ρ
          (updateJointStrategy σ i s_i.toAgentStrategy) ≤
        sys.noiselessExpectedTotalCost ρ
          (updateJointStrategy σ i σi) :=
  sys.exists_simplifiedAgentStrategy_le 0 le_rfl zero_le_one ρ i σ

/-- Joint simplified-strategy optimality in the noiseless model ($p_e = 0$) with constant
communication cost $\rho \in \mathbb{R}$. -/
theorem noiseless_exists_simplifiedJointStrategy_le
    (ρ : ℝ) (σ : JointStrategy sys.State sys.Action T) :
    ∃ s : SimplifiedJointStrategy sys.State sys.Action T,
      sys.noiselessExpectedTotalCost ρ s.toJointStrategy ≤
        sys.noiselessExpectedTotalCost ρ σ :=
  sys.exists_simplifiedJointStrategy_le 0 le_rfl zero_le_one ρ σ

/-- Single-agent strategy simplification preserving any almost-sure common-information constraint
$P(C_{T+1})$: if $\sigma$ places positive terminal probability only on common-information histories
satisfying `P`, then agent $i$ can switch to a `SimplifiedAgentStrategy` without violating `P` on
any positive-probability history and without increasing `expectedStateDepTotalCost`. -/
theorem exists_simplifiedAgentStrategy_le_stateDep_of_commonPred
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (P : CommonInfoBefore sys.State T → Prop) (i : Bool)
    (σ : JointStrategy sys.State sys.Action T)
    (hP : ∀ c : CommonInfoBefore sys.State T,
      0 < sys.probCommonBefore pe hpe0 hpe1 σ le_rfl c → P c) :
    ∃ s_i : SimplifiedAgentStrategy sys.State sys.Action T i,
      (∀ c : CommonInfoBefore sys.State T,
        0 < sys.probCommonBefore pe hpe0 hpe1
          (updateJointStrategy σ i s_i.toAgentStrategy) le_rfl c → P c) ∧
      sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ
        (updateJointStrategy σ i s_i.toAgentStrategy) ≤
      sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ σ := by
  classical
  let M := sys.singleAgentMDP pe hpe0 hpe1 ρ i (σ (!i))
  let initP := sys.singleAgentInitPMF pe hpe0 hpe1 ρ i (σ (!i))
  let costOf : M.MarkovStrategy → ℝ := fun μ ↦
    sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ
      (updateJointStrategy σ i
        (sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i (σ (!i)) μ).toAgentStrategy)
  let violOf : M.MarkovStrategy → ℝ := fun μ ↦
    ∑ c : CommonInfoBefore sys.State T,
      sys.probCommonBefore pe hpe0 hpe1
        (updateJointStrategy σ i
          (sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i (σ (!i)) μ).toAgentStrategy)
        le_rfl c * (if P c then 0 else 1)
  have hprobNonneg : ∀ (σ' : JointStrategy sys.State sys.Action T)
      (c : CommonInfoBefore sys.State T),
      0 ≤ sys.probCommonBefore pe hpe0 hpe1 σ' le_rfl c :=
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hviolNonneg : ∀ μ : M.MarkovStrategy, 0 ≤ violOf μ := fun μ ↦
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (hprobNonneg _ c) (by split_ifs <;> norm_num)
  have hviolZeroIff : ∀ μ : M.MarkovStrategy, violOf μ ≤ 0 →
      ∀ c : CommonInfoBefore sys.State T,
        0 < sys.probCommonBefore pe hpe0 hpe1
          (updateJointStrategy σ i
            (sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i (σ (!i)) μ).toAgentStrategy)
          le_rfl c → P c := by
    intro μ hle0 c hpos
    by_contra hnotP
    have hsingle : sys.probCommonBefore pe hpe0 hpe1
        (updateJointStrategy σ i
          (sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i (σ (!i)) μ).toAgentStrategy)
        le_rfl c * (if P c then 0 else 1) ≤ violOf μ :=
      Finset.single_le_sum
        (f := fun c' ↦ sys.probCommonBefore pe hpe0 hpe1
          (updateJointStrategy σ i
            (sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i (σ (!i)) μ).toAgentStrategy)
          le_rfl c' * (if P c' then 0 else 1))
        (fun c' _ ↦ mul_nonneg (hprobNonneg _ c') (by split_ifs <;> norm_num))
        (Finset.mem_univ c)
    simp only [hnotP, ↓reduceIte, mul_one] at hsingle
    linarith
  let B : ℝ := sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ σ
  let badSet : Finset M.MarkovStrategy := Finset.univ.filter fun μ ↦ 0 < violOf μ
  by_cases hbad : badSet.Nonempty
  · let vMin : ℝ := badSet.inf' hbad violOf
    let cMin : ℝ := badSet.inf' hbad costOf
    let K : ℝ := max 0 ((B - cMin) / vMin + 1)
    have hvMinPos : 0 < vMin :=
      (Finset.lt_inf'_iff _).mpr fun μ hμ ↦ (Finset.mem_filter.mp hμ).2
    let w : CommonInfoBefore sys.State T → ℝ := fun c ↦ if P c then 0 else K
    let Mw := sys.singleAgentMDPWithTerm pe hpe0 hpe1 ρ w i (σ (!i))
    obtain ⟨μ, hμ⟩ := Mw.exists_markovStrategy_totalExpectedCost_le initP
    have hμEq : Mw.totalExpectedCost initP (Mw.toHistory μ) = costOf μ + K * violOf μ := by
      have hhist : Mw.totalExpectedCost initP (Mw.toHistory μ) =
          Mw.totalExpectedCost initP
            (sys.toMwStrategy pe hpe0 hpe1 ρ w i (σ (!i))
              (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i))
                (sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i (σ (!i)) μ).toAgentStrategy)) := by
        rw [NonstationaryMDP.totalExpectedCost_def, NonstationaryMDP.totalExpectedCost_def]
        refine Finset.sum_congr rfl fun s0 _ ↦ ?_
        rw [sys.historyCostToGo_toHistory_eq_ofMDPMarkovStrategy pe hpe0 hpe1 ρ w i (σ (!i)) μ
          T 0 (zero_add T) s0]
      rw [hhist, sys.singleAgentMDPWithTerm_totalExpectedCost_eq pe hpe0 hpe1 ρ w i σ]
      congr 1
      dsimp only [violOf, w]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> ring
    have hσEq : Mw.totalExpectedCost initP
        (sys.toMwStrategy pe hpe0 hpe1 ρ w i (σ (!i))
          (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i)) (σ i))) = B := by
      rw [sys.singleAgentMDPWithTerm_totalExpectedCost_eq pe hpe0 hpe1 ρ w i σ (σ i)]
      simp only [updateJointStrategy_eq_self]
      have hterm0 : (∑ cT : CommonInfoBefore sys.State T,
          sys.probCommonBefore pe hpe0 hpe1 σ le_rfl cT * w cT) = 0 :=
        Finset.sum_eq_zero fun cT _ ↦ by
          by_cases hpos : 0 < sys.probCommonBefore pe hpe0 hpe1 σ le_rfl cT
          · simp [w, hP cT hpos]
          · simp [le_antisymm (not_lt.mp hpos) (hprobNonneg σ cT)]
      rw [hterm0, add_zero]
    have hleB : costOf μ + K * violOf μ ≤ B := by
      rw [← hμEq, ← hσEq]
      exact hμ (sys.toMwStrategy pe hpe0 hpe1 ρ w i (σ (!i))
        (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i)) (σ i)))
    have hnotBad : μ ∉ badSet := fun hmem ↦ by
      have hvLe : vMin ≤ violOf μ := Finset.inf'_le violOf hmem
      have hcLe : cMin ≤ costOf μ := Finset.inf'_le costOf hmem
      have h1 : ((B - cMin) / vMin + 1) * vMin ≤ K * violOf μ :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hvMinPos)).trans
          (mul_le_mul_of_nonneg_left hvLe (le_max_left 0 _))
      have h2 : ((B - cMin) / vMin + 1) * vMin = B - cMin + vMin := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hvMinPos), one_mul]
      linarith
    have hvLe0 : violOf μ ≤ 0 := by
      by_contra hgt
      exact hnotBad (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, not_le.mp hgt⟩)
    refine ⟨sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i (σ (!i)) μ, hviolZeroIff μ hvLe0, ?_⟩
    rw [le_antisymm hvLe0 (hviolNonneg μ), mul_zero, add_zero] at hleB
    exact hleB
  · obtain ⟨μ, hμ⟩ := M.exists_markovStrategy_totalExpectedCost_le initP
    have hvLe0 : violOf μ ≤ 0 := by
      by_contra hgt
      exact hbad ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ μ, not_le.mp hgt⟩⟩
    refine ⟨sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i (σ (!i)) μ, hviolZeroIff μ hvLe0, ?_⟩
    have hRHS : sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ σ =
        M.totalExpectedCost initP (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i)) (σ i)) := by
      simpa [updateJointStrategy_eq_self] using
        (sys.singleAgentMDP_totalExpectedCost_eq pe hpe0 hpe1 ρ i σ (σ i)).symm
    rw [← sys.singleAgentMDP_totalExpectedCost_eq pe hpe0 hpe1 ρ i σ
        (sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i (σ (!i)) μ).toAgentStrategy, hRHS]
    have heq : M.totalExpectedCost initP (M.toHistory μ) =
        M.totalExpectedCost initP
          (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i))
            (sys.ofMDPMarkovStrategy pe hpe0 hpe1 ρ i (σ (!i)) μ).toAgentStrategy) := by
      rw [NonstationaryMDP.totalExpectedCost_def, NonstationaryMDP.totalExpectedCost_def]
      refine Finset.sum_congr rfl fun s0 _ ↦ congr_arg ((initP s0).toReal * ·) ?_
      have h0 := sys.historyCostToGo_toHistory_eq_ofMDPMarkovStrategy pe hpe0 hpe1 ρ (fun _ ↦ 0) i
        (σ (!i)) μ T 0 (zero_add T) s0
      rwa [sys.toMwStrategy_zero_eq] at h0
    rw [← heq]
    exact hμ (sys.toMDPHistoryStrategy pe hpe0 hpe1 ρ i (σ (!i)) (σ i))

/-- Joint strategy simplification preserving any almost-sure common-information constraint
$P(C_{T+1})$: for any full-history joint strategy $\sigma$ whose positive-probability terminal
common-information histories satisfy `P`, there exists a `SimplifiedJointStrategy` whose
positive-probability terminal common-information histories also satisfy `P` and whose expected cost
is at most that of $\sigma$. -/
theorem exists_simplifiedJointStrategy_le_stateDep_of_commonPred
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ b : Bool, sys.State b) → ℝ)
    (P : CommonInfoBefore sys.State T → Prop)
    (σ : JointStrategy sys.State sys.Action T)
    (hP : ∀ c : CommonInfoBefore sys.State T,
      0 < sys.probCommonBefore pe hpe0 hpe1 σ le_rfl c → P c) :
    ∃ s : SimplifiedJointStrategy sys.State sys.Action T,
      (∀ c : CommonInfoBefore sys.State T,
        0 < sys.probCommonBefore pe hpe0 hpe1 s.toJointStrategy le_rfl c → P c) ∧
      sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ s.toJointStrategy ≤
        sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ σ := by
  obtain ⟨s0, hP0, hs0⟩ := sys.exists_simplifiedAgentStrategy_le_stateDep_of_commonPred
    pe hpe0 hpe1 ρ P false σ hP
  let σ₁ := updateJointStrategy σ false s0.toAgentStrategy
  obtain ⟨s1, hP1, hs1⟩ := sys.exists_simplifiedAgentStrategy_le_stateDep_of_commonPred
    pe hpe0 hpe1 ρ P true σ₁ hP0
  let s : SimplifiedJointStrategy sys.State sys.Action T := fun b ↦ Bool.rec s0 s1 b
  have hsEq : s.toJointStrategy = updateJointStrategy σ₁ true s1.toAgentStrategy := by
    ext b : 1
    cases b <;> simp [s, σ₁]
  refine ⟨s, ?_, ?_⟩
  · rw [hsEq]; exact hP1
  · rw [hsEq]; exact hs1.trans hs0

end TwoAgentCommMDP

end Papers.arxiv_2104_10923
