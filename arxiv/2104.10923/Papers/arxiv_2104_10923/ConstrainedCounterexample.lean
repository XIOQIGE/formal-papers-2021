module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Sudhakara, Dhruva Kartik, Rahul Jain,
   Ashutosh Nayyar, "Optimal communication and control strategies in a multi-agent MDP problem",
   arXiv:2104.10923 (v1), https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10923.ConstrainedVerbatimDP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Horizon-3 Dead-End Counterexample to Boundary Substitution in Constrained Communication

This module formalizes a concrete multi-state horizon-$3$ counterexample accompanying Section 6
(`constrained.tex`, lines 17–31) of Sudhakara, Kartik, Jain, and
Nayyar, "Optimal communication and control strategies in a multi-agent MDP problem"
(`arXiv:2104.10923v1`), under standard Lean axioms. Every state, action, and disturbance carrier
has cardinality $2$ (`Fin 2`), with full-support uniform initial priors and disturbances and
nontrivial controlled stochastic transitions.

Under communication constraints $(s_{\min}, s_{\max}, N) = (0, 1, 1)$ over horizon $T = 3$ (where
both $N < T$ and $s_{\max} < T$) at communication cost $\rho = 0$:
1. A compliant full-history joint strategy exists (`constrainedDeadEndCompliantCoord`) and achieves
   expected total cost $1 / 2$.
2. Every compliant full-history joint strategy must follow the unique admissible communication
   schedule `(0, 1, 0)` almost surely, so no communication occurs at stage $0$ and expected total
   cost is at least $1 / 2$.
3. The verbatim boundary recursion `paperConstrainedDPValueBefore` evaluates to $0 < 1 / 2$, and
   the induced strategy `paperConstrainedCoordinatorStrategy` violates `IsCommCompliantCoord` by
   entering the dead-end counter state $(s^a, s^b) = (1, 1)$ at stage $2$.

## Main declarations

- `Papers.arxiv_2104_10923.constrainedDeadEndConstraints`: constraint parameters
  $(s_{\min}, s_{\max}, N) = (0, 1, 1)$.
- `Papers.arxiv_2104_10923.constrainedDeadEndMDP`: concrete horizon-$3$ `TwoAgentCommMDP` on
  binary state, action, and disturbance spaces `Fin 2`.
- `Papers.arxiv_2104_10923.constrainedDeadEndCompliantCoord`: compliant coordinator strategy
  achieving exact expected cost $1 / 2$.
- `Papers.arxiv_2104_10923.paperConstrainedDP_deadEnd_counterexample`: joint theorem establishing
  feasibility, lower bound $1 / 2$, verbatim DP value $0$, and non-compliance of
  `paperConstrainedCoordinatorStrategy`.

## Source correspondence

- `constrained.tex`:
  - Constraints (1)–(3) and Theorem 3 (``, lines 9–31):
    `constrainedDeadEndConstraints`, `constrainedDeadEndMDP`,
    `paperConstrainedDP_deadEnd_counterexample`.

## Formalization notes

In `arXiv:2104.10923v1`, Theorem 3 (`constrained.tex`, lines 30–31) specifies boundary rules at
counter values $(s^a, s^b)$ by setting $(\gamma^1, \gamma^2) \equiv (0, 0)$ whenever $s^b = N$ or
$s^a < s_{\min}$, and $(\gamma^1, \gamma^2) \equiv (1, 1)$ whenever $s^b < N$ and $s^a = s_{\max}$,
with terminal condition $V_{T+1}(\pi^1, \pi^2, s^a, s^b) = 0$. When both $N < T$ and $s_{\max} < T$,
a trajectory can reach $(s^a, s^b) = (s_{\max}, N)$ before stage $T$, where neither silence
($s^a + 1 > s_{\max}$) nor communication ($s^b + 1 > N$) is admissible; assigning $\gamma \equiv 0$
with finite continuation cost treats that dead-end counter state as feasible and leads stage $0$ to
select a non-compliant prescription (`paperConstrainedDP_deadEnd_counterexample`). The repaired
extended-real dynamic program across all $(T, s_{\min}, s_{\max}, N)$ is proved in
`Papers.arxiv_2104_10923.ConstrainedComm`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

/-- Uniform probability mass function on `Fin 2` for `constrainedDeadEndMDP`. -/
noncomputable def deadEndUnifFin2 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private lemma toReal_deadEndUnifFin2 (x : Fin 2) : (deadEndUnifFin2 x).toReal = 1 / 2 := by
  rw [deadEndUnifFin2, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num)]

/-- Communication constraint parameters $(s_{\min}, s_{\max}, N) = (0, 1, 1)$ for the horizon-$3$
dead-end counterexample: at most $1$ consecutive silent step and at most $1$ total communication. -/
def constrainedDeadEndConstraints : CommConstraints where
  sMin := 0
  sMax := 1
  maxComms := 1
  hsMinLe := Nat.zero_le 1

/-- Binary state space `Fin 2` for each agent in `constrainedDeadEndMDP`. -/
abbrev DeadEndState (_ : Bool) : Type := Fin 2

/-- Binary control action space `Fin 2` for each agent in `constrainedDeadEndMDP`. -/
abbrev DeadEndAction (_ : Bool) : Type := Fin 2

/-- Concrete horizon-$3$ `TwoAgentCommMDP` on binary state, action, and disturbance spaces `Fin 2`
for both agents, with uniform priors and disturbances, additive mod-$2$ stochastic dynamics
`x + u + w`, stage-$0$ state-estimation cost `if u true = x false then 0 else 1`, and zero control
cost at stages $1$ and $2$. -/
noncomputable def constrainedDeadEndMDP : TwoAgentCommMDP.{0} 3 where
  State := DeadEndState
  Action := DeadEndAction
  Disturb _ := Fin 2
  stateFintype _ := inferInstance
  stateNonempty _ := ⟨0⟩
  actionFintype _ := inferInstance
  actionNonempty _ := ⟨0⟩
  disturbFintype _ := inferInstance
  initDist _ := deadEndUnifFin2
  disturbDist _ := deadEndUnifFin2
  dyn _ _ x u w := x + u + w
  controlCost t x u := if t.1 = 0 then (if u true = x false then 0 else 1) else 0

/-- Compliant coordinator strategy on `constrainedDeadEndMDP` that stays silent at stages $0$ and
$2$, communicates at stage $1$, and applies constant control `0` at all stages. -/
def constrainedDeadEndCompliantCoord :
    CoordinatorStrategy constrainedDeadEndMDP.State constrainedDeadEndMDP.Action 3 where
  commPresc t _ _ _ := if t.1 = 1 then 1 else 0
  ctrlPresc _ _ _ _ := (0 : Fin 2)

private lemma constrainedDeadEndMDP_controlCost (t : Fin 3)
    (x : ∀ i : Bool, constrainedDeadEndMDP.State i)
    (u : ∀ i : Bool, constrainedDeadEndMDP.Action i) :
    constrainedDeadEndMDP.controlCost t x u =
      if t.1 = 0 then (if (show Fin 2 from u true) = (show Fin 2 from x false) then 0 else 1)
      else 0 := rfl

private lemma constrainedDeadEndMDP_controlCost_nonneg (t : Fin 3)
    (x : ∀ i : Bool, constrainedDeadEndMDP.State i)
    (u : ∀ i : Bool, constrainedDeadEndMDP.Action i) :
    0 ≤ constrainedDeadEndMDP.controlCost t x u := by
  rw [constrainedDeadEndMDP_controlCost]
  split_ifs <;> norm_num

private def deadEndMatchAction (v : constrainedDeadEndMDP.State false) (i : Bool) :
    constrainedDeadEndMDP.Action i := v

private lemma constrainedDeadEndMDP_controlCost_zero_match
    (xObs : ∀ i : Bool, constrainedDeadEndMDP.State i) :
    constrainedDeadEndMDP.controlCost ⟨0, by decide⟩ xObs
      (deadEndMatchAction (xObs false)) = 0 := by
  rw [constrainedDeadEndMDP_controlCost]
  split_ifs with h1 h2
  · rfl
  · exact absurd rfl h2
  · exact absurd rfl h1

private lemma toReal_constrainedDeadEndMDP_initDist (i : Bool)
    (x : constrainedDeadEndMDP.State i) :
    (constrainedDeadEndMDP.initDist i x).toReal = 1 / 2 :=
  toReal_deadEndUnifFin2 x

private def deadEndPair (a b : Fin 2) (i : Bool) : constrainedDeadEndMDP.State i :=
  if i then b else a

private lemma sum_fin2_pair (f : (∀ i : Bool, constrainedDeadEndMDP.State i) → ℝ) :
    (∑ x : ∀ i : Bool, constrainedDeadEndMDP.State i, f x) =
      f (deadEndPair 0 0) + f (deadEndPair 0 1) +
        f (deadEndPair 1 0) + f (deadEndPair 1 1) := by
  let e : Fin 2 × Fin 2 ≃ ∀ i : Bool, constrainedDeadEndMDP.State i :=
    { toFun := fun p ↦ deadEndPair p.1 p.2
      invFun := fun g ↦ (g false, g true)
      left_inv := fun p ↦ by rcases p with ⟨_, _⟩; rfl
      right_inv := fun g ↦ by ext b; cases b <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  dsimp [e]
  ring

private lemma obeys_constrainedDeadEndConstraints_schedule
    (c : CommonInfoBefore constrainedDeadEndMDP.State 3)
    (hob : ObeysCommConstraints constrainedDeadEndConstraints c) :
    commOr (c.2 ⟨0, by decide⟩) = 0 ∧
      commOr (c.2 ⟨1, by decide⟩) = 1 ∧
      commOr (c.2 ⟨2, by decide⟩) = 0 := by
  let c2 : CommonInfoBefore constrainedDeadEndMDP.State 2 := (Fin.init c.1, Fin.init c.2)
  let c1 : CommonInfoBefore constrainedDeadEndMDP.State 1 := (Fin.init c2.1, Fin.init c2.2)
  let c0 : CommonInfoBefore constrainedDeadEndMDP.State 0 := (Fin.init c1.1, Fin.init c1.2)
  have hc2 : appendCommonInfo c2 (c.1 (Fin.last 2)) (c.2 (Fin.last 2)) = c := Prod.ext
    (by rw [appendCommonInfo_fst]; exact Fin.snoc_init_self c.1)
    (by rw [appendCommonInfo_snd]; exact Fin.snoc_init_self c.2)
  have hc1 : appendCommonInfo c1 (c2.1 (Fin.last 1)) (c2.2 (Fin.last 1)) = c2 := Prod.ext
    (by rw [appendCommonInfo_fst]; exact Fin.snoc_init_self c2.1)
    (by rw [appendCommonInfo_snd]; exact Fin.snoc_init_self c2.2)
  have hc0 : appendCommonInfo c0 (c1.1 (Fin.last 0)) (c1.2 (Fin.last 0)) = c1 := Prod.ext
    (by rw [appendCommonInfo_fst]; exact Fin.snoc_init_self c1.1)
    (by rw [appendCommonInfo_snd]; exact Fin.snoc_init_self c1.2)
  rw [← hc2, obeysCommConstraints_appendCommonInfo] at hob
  obtain ⟨hob2, hstep2_1, hstep2_0⟩ := hob
  rw [← hc1, obeysCommConstraints_appendCommonInfo] at hob2
  obtain ⟨hob1, hstep1_1, hstep1_0⟩ := hob2
  rw [← hc0, obeysCommConstraints_appendCommonInfo] at hob1
  obtain ⟨_, _, _⟩ := hob1
  have hm0_eq : c1.2 (Fin.last 0) = c.2 ⟨0, by decide⟩ := rfl
  have hm1_eq : c2.2 (Fin.last 1) = c.2 ⟨1, by decide⟩ := rfl
  have hm2_eq : c.2 (Fin.last 2) = c.2 ⟨2, by decide⟩ := rfl
  have hcs0 : commCounters c0 = (0, 0) := commCounters_zero c0
  have hcs1 : commCounters c1 = stepCommCounters (0, 0) (commOr (c.2 ⟨0, by decide⟩)) := by
    rw [← hc0, commCounters_appendCommonInfo, hcs0, hm0_eq]
  have hcs2 :
      commCounters c2 = stepCommCounters (commCounters c1) (commOr (c.2 ⟨1, by decide⟩)) := by
    rw [← hc1, commCounters_appendCommonInfo, hm1_eq]
  rcases commOr_eq_zero_or_one (c.2 ⟨0, by decide⟩) with h0 | h0
  · rcases commOr_eq_zero_or_one (c.2 ⟨1, by decide⟩) with h1 | h1
    · exfalso
      have hs := hstep1_0 (by rwa [hm1_eq])
      rw [hcs1, h0, stepCommCounters_zero] at hs
      exact absurd hs (by decide)
    · rcases commOr_eq_zero_or_one (c.2 ⟨2, by decide⟩) with h2 | h2
      · exact ⟨h0, h1, h2⟩
      · exfalso
        have hs := (hstep2_1 (by rwa [hm2_eq])).2
        rw [hcs2, hcs1, h0, h1, stepCommCounters_zero, stepCommCounters_one] at hs
        exact absurd hs (by decide)
  · rcases commOr_eq_zero_or_one (c.2 ⟨1, by decide⟩) with h1 | h1
    · rcases commOr_eq_zero_or_one (c.2 ⟨2, by decide⟩) with h2 | h2
      · exfalso
        have hs := hstep2_0 (by rwa [hm2_eq])
        rw [hcs2, hcs1, h0, h1, stepCommCounters_one, stepCommCounters_zero] at hs
        exact absurd hs (by decide)
      · exfalso
        have hs := (hstep2_1 (by rwa [hm2_eq])).2
        rw [hcs2, hcs1, h0, h1, stepCommCounters_one, stepCommCounters_zero] at hs
        exact absurd hs (by decide)
    · exfalso
      have hs := (hstep1_1 (by rwa [hm1_eq])).2
      rw [hcs1, h0, stepCommCounters_one] at hs
      exact absurd hs (by decide)

private lemma constrainedDeadEndMDP_stage_ge_one_cost_zero
    (d : CoordinatorStrategy constrainedDeadEndMDP.State constrainedDeadEndMDP.Action 3)
    {t : Fin 3} (ht : t.1 ≠ 0) :
    constrainedDeadEndMDP.stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ 0)
      d.toJointStrategy t = 0 := by
  rw [constrainedDeadEndMDP.stageExpectedCost_coord_eq 0 d t]
  have h1 : (∑ c : CommonInfoBefore constrainedDeadEndMDP.State t.1,
      constrainedDeadEndMDP.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
        (Nat.le_of_lt t.isLt) c *
        (0 * ∑ x : ∀ i : Bool, constrainedDeadEndMDP.State i,
          (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then 1 else 0) *
            ((constrainedDeadEndMDP.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c
                (x false)).toReal *
              (constrainedDeadEndMDP.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c
                (x true)).toReal))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by ring
  have h2 : (∑ cPlus : CommonInfoAfter constrainedDeadEndMDP.State t.1,
      constrainedDeadEndMDP.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
        ∑ x : ∀ i : Bool, constrainedDeadEndMDP.State i,
          constrainedDeadEndMDP.controlCost t x (fun i ↦ d.ctrlPresc t i cPlus (x i)) *
            ((constrainedDeadEndMDP.coordBeliefAfter d false t cPlus (x false)).toReal *
              (constrainedDeadEndMDP.coordBeliefAfter d true t cPlus (x true)).toReal)) = 0 := by
    refine Finset.sum_eq_zero fun cPlus _ ↦ ?_
    have hcc : ∀ x, constrainedDeadEndMDP.controlCost t x (fun i ↦ d.ctrlPresc t i cPlus (x i)) =
        0 := fun x ↦ by
      change (if t.1 = 0 then _ else (0 : ℝ)) = 0
      simp only [ht, ↓reduceIte]
    simp [hcc]
  rw [h1, h2, add_zero]

private lemma constrainedDeadEndMDP_paperValueBefore_ge_one_eq_zero
    {k : ℕ} (hk : k ≤ 3) (hk1 : 1 ≤ k)
    (π : ∀ i : Bool, PMF (constrainedDeadEndMDP.State i)) (cs : ℕ × ℕ) :
    constrainedDeadEndMDP.paperConstrainedDPValueBefore constrainedDeadEndConstraints 0
      k hk π cs = 0 := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, k = 3 - r := ⟨3 - k, by omega⟩
  induction r generalizing π cs with
  | zero => exact constrainedDeadEndMDP.paperConstrainedDPValueBefore_last _ _ _ _
  | succ r ih =>
      have hk_lt : 3 - (r + 1) < 3 := by omega
      have hk_succ_le : 3 - r ≤ 3 := by omega
      have hk_succ_eq : 3 - (r + 1) + 1 = 3 - r := by omega
      have hk_succ_ge1 : 1 ≤ 3 - r := by omega
      have hvAfter : ∀ πPlus cs',
          constrainedDeadEndMDP.paperConstrainedDPValueAfter constrainedDeadEndConstraints 0
            ⟨3 - (r + 1), hk_lt⟩ πPlus cs' = 0 := by
        intro πPlus cs'
        rw [constrainedDeadEndMDP.paperConstrainedDPValueAfter_eq]
        have hzero : ∀ lam : ∀ i : Bool,
            CtrlPrescription constrainedDeadEndMDP.State constrainedDeadEndMDP.Action i,
            constrainedDeadEndMDP.constrainedBellmanCtrlStep ⟨3 - (r + 1), hk_lt⟩
              (constrainedDeadEndMDP.paperConstrainedDPValueBefore constrainedDeadEndConstraints 0
                (3 - (r + 1) + 1) hk_lt) πPlus cs' lam = 0 := by
          intro lam
          rw [TwoAgentCommMDP.constrainedBellmanCtrlStep_def]
          have ht0 : (3 - (r + 1) : ℕ) ≠ 0 := by omega
          have hsum0 : (∑ x : ∀ i : Bool, constrainedDeadEndMDP.State i,
              constrainedDeadEndMDP.controlCost ⟨3 - (r + 1), hk_lt⟩ x (fun i ↦ lam i (x i)) *
                ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by
              have hc0 : constrainedDeadEndMDP.controlCost ⟨3 - (r + 1), hk_lt⟩ x
                  (fun i ↦ lam i (x i)) = 0 := by
                change (if (3 - (r + 1) : ℕ) = 0 then _ else (0 : ℝ)) = 0
                simp only [ht0, ↓reduceIte]
              rw [hc0, zero_mul]
          have hcont : constrainedDeadEndMDP.paperConstrainedDPValueBefore
              constrainedDeadEndConstraints 0 (3 - (r + 1) + 1) hk_lt
              (fun i ↦ constrainedDeadEndMDP.betaUpdate i ⟨3 - (r + 1), hk_lt⟩ (πPlus i) (lam i))
              cs' = 0 := by
            have heq_k : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ ≤ 3) (h₂ : k₂ ≤ 3), k₁ = k₂ →
                constrainedDeadEndMDP.paperConstrainedDPValueBefore
                  constrainedDeadEndConstraints 0 k₁ h₁ =
                constrainedDeadEndMDP.paperConstrainedDPValueBefore
                  constrainedDeadEndConstraints 0 k₂ h₂ := by
              rintro k₁ _ h₁ h₂ rfl; rfl
            have h1 := ih
              (fun i ↦ constrainedDeadEndMDP.betaUpdate i ⟨3 - (r + 1), hk_lt⟩ (πPlus i) (lam i))
              cs' hk_succ_le hk_succ_ge1
            exact (congr_fun (congr_fun (heq_k _ _ _ _ hk_succ_eq) _) cs').trans h1
          rw [hsum0, hcont, add_zero]
        let lam0 : ∀ i : Bool,
            CtrlPrescription constrainedDeadEndMDP.State constrainedDeadEndMDP.Action i :=
          fun _ _ ↦ (0 : Fin 2)
        exact le_antisymm
          (le_trans (Finset.inf'_le _ (Finset.mem_univ lam0)) (hzero lam0).le)
          (Finset.le_inf' _ _ fun lam _ ↦ (hzero lam).ge)
      rw [constrainedDeadEndMDP.paperConstrainedDPValueBefore_lt _ _ hk_lt]
      have hvFun : constrainedDeadEndMDP.paperConstrainedDPValueAfter constrainedDeadEndConstraints
          0 ⟨3 - (r + 1), hk_lt⟩ = fun _ _ ↦ 0 := funext fun a ↦ funext fun b ↦ hvAfter a b
      dsimp only
      rw [hvFun]
      have hstep0 : ∀ γ, constrainedDeadEndMDP.paperBellmanCommStep 0 (fun _ _ ↦ 0) π cs γ = 0 := by
        intro γ; simp [TwoAgentCommMDP.paperBellmanCommStep_def]
      let γ0 : ∀ i : Bool, CommPrescription constrainedDeadEndMDP.State i := fun _ _ ↦ 0
      split_ifs
      · exact hstep0 _
      · exact hstep0 _
      · exact le_antisymm
          (le_trans (Finset.inf'_le _ (Finset.mem_univ γ0)) (hstep0 γ0).le)
          (Finset.le_inf' _ _ fun γ _ ↦ (hstep0 γ).ge)

private lemma constrainedDeadEndMDP_paperValueBefore_zero :
    constrainedDeadEndMDP.paperConstrainedDPValueBefore constrainedDeadEndConstraints 0
      0 (Nat.zero_le 3) constrainedDeadEndMDP.initDist (0, 0) = 0 := by
  classical
  have hv1 : ∀ π cs, constrainedDeadEndMDP.paperConstrainedDPValueBefore
      constrainedDeadEndConstraints 0 1 (by decide) π cs = 0 :=
    fun π cs ↦ constrainedDeadEndMDP_paperValueBefore_ge_one_eq_zero (by decide) le_rfl π cs
  have hvAfterPure : ∀ xObs : ∀ i : Bool, constrainedDeadEndMDP.State i,
      constrainedDeadEndMDP.paperConstrainedDPValueAfter constrainedDeadEndConstraints 0
        ⟨0, by decide⟩ (fun i ↦ PMF.pure (xObs i)) (0, 1) = 0 := by
    intro xObs
    rw [constrainedDeadEndMDP.paperConstrainedDPValueAfter_eq]
    have hnonneg : ∀ lam : ∀ i : Bool,
        CtrlPrescription constrainedDeadEndMDP.State constrainedDeadEndMDP.Action i,
        0 ≤ constrainedDeadEndMDP.constrainedBellmanCtrlStep ⟨0, by decide⟩
          (constrainedDeadEndMDP.paperConstrainedDPValueBefore constrainedDeadEndConstraints 0
            1 (by decide)) (fun i ↦ PMF.pure (xObs i)) (0, 1) lam := by
      intro lam
      rw [TwoAgentCommMDP.constrainedBellmanCtrlStep_def, hv1, add_zero]
      exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (constrainedDeadEndMDP_controlCost_nonneg _ x _)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    let lamMatch : ∀ i : Bool,
        CtrlPrescription constrainedDeadEndMDP.State constrainedDeadEndMDP.Action i :=
      fun i _ ↦ deadEndMatchAction (xObs false) i
    have hmatch0 : constrainedDeadEndMDP.constrainedBellmanCtrlStep ⟨0, by decide⟩
        (constrainedDeadEndMDP.paperConstrainedDPValueBefore constrainedDeadEndConstraints 0
          1 (by decide)) (fun i ↦ PMF.pure (xObs i)) (0, 1) lamMatch = 0 := by
      rw [TwoAgentCommMDP.constrainedBellmanCtrlStep_def, hv1, add_zero,
        Finset.sum_eq_single xObs]
      · rw [constrainedDeadEndMDP_controlCost_zero_match xObs, zero_mul]
      · intro x _ hxNe
        have hne : x false ≠ xObs false ∨ x true ≠ xObs true := by
          by_contra hnot; push Not at hnot
          exact hxNe (funext fun b ↦ by cases b <;> [exact hnot.1; exact hnot.2])
        rcases hne with hf | ht
        · simp [PMF.pure_apply, hf]
        · simp [PMF.pure_apply, ht]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    exact le_antisymm
      (le_trans (Finset.inf'_le _ (Finset.mem_univ lamMatch)) hmatch0.le)
      (Finset.le_inf' _ _ fun lam _ ↦ hnonneg lam)
  have hvAfterNonneg : ∀ πPlus cs,
      0 ≤ constrainedDeadEndMDP.paperConstrainedDPValueAfter constrainedDeadEndConstraints 0
        ⟨0, by decide⟩ πPlus cs := by
    intro πPlus cs
    rw [constrainedDeadEndMDP.paperConstrainedDPValueAfter_eq]
    refine Finset.le_inf' _ _ fun lam _ ↦ ?_
    rw [TwoAgentCommMDP.constrainedBellmanCtrlStep_def, hv1, add_zero]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (constrainedDeadEndMDP_controlCost_nonneg _ x _)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  rw [constrainedDeadEndMDP.paperConstrainedDPValueBefore_lt _ _ (by decide : 0 < 3)]
  have hnot1 : ¬ (constrainedDeadEndConstraints.maxComms ≤ (0, 0).2 ∨
      (0, 0).1 < constrainedDeadEndConstraints.sMin) := by
    simp [constrainedDeadEndConstraints]
  have hnot2 : ¬ (constrainedDeadEndConstraints.sMax ≤ (0, 0).1) := by
    simp [constrainedDeadEndConstraints]
  dsimp only
  simp only [hnot1, hnot2, ↓reduceIte]
  refine le_antisymm ?_ ?_
  · let γ1 : ∀ i : Bool, CommPrescription constrainedDeadEndMDP.State i := fun _ _ ↦ 1
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ γ1)) ?_
    rw [constrainedDeadEndMDP.paperBellmanCommStep_one_presc, zero_add]
    exact (Finset.sum_eq_zero fun xObs _ ↦ by rw [hvAfterPure xObs, mul_zero]).le
  · refine Finset.le_inf' _ _ fun γ _ ↦ ?_
    rw [TwoAgentCommMDP.paperBellmanCommStep_def, zero_mul, zero_add]
    exact add_nonneg
      (mul_nonneg (constrainedDeadEndMDP.noiselessNoneProb_nonneg _ _) (hvAfterNonneg _ _))
      (Finset.sum_nonneg fun xObs _ ↦
        mul_nonneg (constrainedDeadEndMDP.noiselessSomeProb_nonneg _ _ _) (hvAfterNonneg _ _))

private lemma constrainedDeadEndCompliantCoord_isCompliant :
    constrainedDeadEndMDP.IsCommCompliantCoord constrainedDeadEndConstraints
      constrainedDeadEndCompliantCoord := by
  intro c hpos
  let d : CoordinatorStrategy constrainedDeadEndMDP.State constrainedDeadEndMDP.Action 3 :=
    constrainedDeadEndCompliantCoord
  let c2 : CommonInfoBefore constrainedDeadEndMDP.State 2 := (Fin.init c.1, Fin.init c.2)
  let c1 : CommonInfoBefore constrainedDeadEndMDP.State 1 := (Fin.init c2.1, Fin.init c2.2)
  let c0 : CommonInfoBefore constrainedDeadEndMDP.State 0 := (Fin.init c1.1, Fin.init c1.2)
  have hc2 : appendCommonInfo c2 (c.1 (Fin.last 2)) (c.2 (Fin.last 2)) = c := Prod.ext
    (by rw [appendCommonInfo_fst]; exact Fin.snoc_init_self c.1)
    (by rw [appendCommonInfo_snd]; exact Fin.snoc_init_self c.2)
  have hc1 : appendCommonInfo c1 (c2.1 (Fin.last 1)) (c2.2 (Fin.last 1)) = c2 := Prod.ext
    (by rw [appendCommonInfo_fst]; exact Fin.snoc_init_self c2.1)
    (by rw [appendCommonInfo_snd]; exact Fin.snoc_init_self c2.2)
  have hc0 : appendCommonInfo c0 (c1.1 (Fin.last 0)) (c1.2 (Fin.last 0)) = c1 := Prod.ext
    (by rw [appendCommonInfo_fst]; exact Fin.snoc_init_self c1.1)
    (by rw [appendCommonInfo_snd]; exact Fin.snoc_init_self c1.2)
  have hpAfterc : 0 < constrainedDeadEndMDP.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy
      ⟨2, by decide⟩ c := by
    have heq := constrainedDeadEndMDP.probCommonBefore_succ_eq_after 0 le_rfl zero_le_one
      d.toJointStrategy ⟨2, by decide⟩ c
    linarith
  have hpAfter2 : 0 < constrainedDeadEndMDP.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy
      ⟨2, by decide⟩ (appendCommonInfo c2 (c.1 (Fin.last 2)) (c.2 (Fin.last 2))) := by
    rwa [hc2]
  have hp2 : 0 < constrainedDeadEndMDP.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
      (by decide : 2 ≤ 3) c2 :=
    constrainedDeadEndMDP.probCommonBefore_init_pos 0 le_rfl zero_le_one d.toJointStrategy
      ⟨2, by decide⟩ c hpAfterc
  have hpAfterc2 : 0 < constrainedDeadEndMDP.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy
      ⟨1, by decide⟩ c2 := by
    have heq := constrainedDeadEndMDP.probCommonBefore_succ_eq_after 0 le_rfl zero_le_one
      d.toJointStrategy ⟨1, by decide⟩ c2
    linarith
  have hpAfter1 : 0 < constrainedDeadEndMDP.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy
      ⟨1, by decide⟩ (appendCommonInfo c1 (c2.1 (Fin.last 1)) (c2.2 (Fin.last 1))) := by
    rwa [hc1]
  have hp1 : 0 < constrainedDeadEndMDP.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
      (by decide : 1 ≤ 3) c1 :=
    constrainedDeadEndMDP.probCommonBefore_init_pos 0 le_rfl zero_le_one d.toJointStrategy
      ⟨1, by decide⟩ c2 hpAfterc2
  have hpAfterc1 : 0 < constrainedDeadEndMDP.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy
      ⟨0, by decide⟩ c1 := by
    have heq := constrainedDeadEndMDP.probCommonBefore_succ_eq_after 0 le_rfl zero_le_one
      d.toJointStrategy ⟨0, by decide⟩ c1
    linarith
  have hpAfter0 : 0 < constrainedDeadEndMDP.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy
      ⟨0, by decide⟩ (appendCommonInfo c0 (c1.1 (Fin.last 0)) (c1.2 (Fin.last 0))) := by
    rwa [hc0]
  have hm0 : commOr (c1.2 (Fin.last 0)) = 0 := by
    rcases constrainedDeadEndMDP.pos_probCommonAfter_noiseless_cases d ⟨0, by decide⟩ c0
      (c1.1 (Fin.last 0)) (c1.2 (Fin.last 0)) hpAfter0 with ⟨_, _, h0, _⟩ | ⟨xObs, _, hmeq, hm1, _⟩
    · exact h0
    · exfalso
      have hm_zero : (fun i ↦ d.commPresc ⟨0, by decide⟩ i c0 (xObs i)) = fun _ ↦ 0 := rfl
      rw [hmeq, hm_zero, commOr_const_zero] at hm1
      exact absurd hm1 (by decide)
  have hm1 : commOr (c2.2 (Fin.last 1)) = 1 := by
    rcases constrainedDeadEndMDP.pos_probCommonAfter_noiseless_cases d ⟨1, by decide⟩ c1
      (c2.1 (Fin.last 1)) (c2.2 (Fin.last 1)) hpAfter1 with ⟨_, _, _, hnp⟩ | ⟨_, _, _, hm1, _⟩
    · exfalso
      have hpresc1 : (fun i ↦ d.commPresc ⟨1, by decide⟩ i c1) = fun _ _ ↦ 1 := rfl
      rw [hpresc1, constrainedDeadEndMDP.noiselessNoneProb_one_presc] at hnp; linarith
    · exact hm1
  have hm2 : commOr (c.2 (Fin.last 2)) = 0 := by
    rcases constrainedDeadEndMDP.pos_probCommonAfter_noiseless_cases d ⟨2, by decide⟩ c2
      (c.1 (Fin.last 2)) (c.2 (Fin.last 2)) hpAfter2 with ⟨_, _, h0, _⟩ | ⟨xObs, _, hmeq, hm1', _⟩
    · exact h0
    · exfalso
      have hm_zero : (fun i ↦ d.commPresc ⟨2, by decide⟩ i c2 (xObs i)) = fun _ ↦ 0 := rfl
      rw [hmeq, hm_zero, commOr_const_zero] at hm1'
      exact absurd hm1' (by decide)
  have hcs0 : commCounters c0 = (0, 0) := commCounters_zero c0
  have hcs1 : commCounters c1 = (1, 0) := by
    rw [← hc0, commCounters_appendCommonInfo, hcs0, hm0, stepCommCounters_zero]
  have hcs2 : commCounters c2 = (0, 1) := by
    rw [← hc1, commCounters_appendCommonInfo, hcs1, hm1, stepCommCounters_one]
  have hob0 : ObeysCommConstraints constrainedDeadEndConstraints c0 :=
    obeysCommConstraints_zero _ c0
  have hob1 : ObeysCommConstraints constrainedDeadEndConstraints c1 := by
    rw [← hc0, obeysCommConstraints_appendCommonInfo]
    exact ⟨hob0, fun h1 ↦ absurd (hm0.symm.trans h1) (by decide),
      fun _ ↦ by rw [hcs0]; decide⟩
  have hob2 : ObeysCommConstraints constrainedDeadEndConstraints c2 := by
    rw [← hc1, obeysCommConstraints_appendCommonInfo]
    exact ⟨hob1, fun _ ↦ by rw [hcs1]; decide,
      fun h0 ↦ absurd (hm1.symm.trans h0) (by decide)⟩
  rw [← hc2, obeysCommConstraints_appendCommonInfo]
  exact ⟨hob2, fun h1 ↦ absurd (hm2.symm.trans h1) (by decide),
    fun _ ↦ by rw [hcs2]; decide⟩

private lemma constrainedDeadEndCompliantCoord_cost :
    constrainedDeadEndMDP.noiselessCoordExpectedCost 0 constrainedDeadEndCompliantCoord =
      1 / 2 := by
  let sys := constrainedDeadEndMDP
  let d : CoordinatorStrategy sys.State sys.Action 3 := constrainedDeadEndCompliantCoord
  let t0 : Fin 3 := ⟨0, by decide⟩
  rw [TwoAgentCommMDP.noiselessCoordExpectedCost_def,
    TwoAgentCommMDP.noiselessExpectedTotalCost_def, TwoAgentCommMDP.expectedTotalCost_def,
    TwoAgentCommMDP.expectedStateDepTotalCost_def, Fin.sum_univ_three,
    ← CoordinatorStrategy.toJointStrategy_def]
  have hs1 : sys.stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ 0)
      d.toJointStrategy 1 = 0 :=
    constrainedDeadEndMDP_stage_ge_one_cost_zero d (t := 1) (by decide)
  have hs2 : sys.stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ 0)
      d.toJointStrategy 2 = 0 :=
    constrainedDeadEndMDP_stage_ge_one_cost_zero d (t := 2) (by decide)
  have h0eq : (0 : Fin 3) = t0 := rfl
  rw [hs1, hs2, add_zero, add_zero, h0eq, sys.stageExpectedCost_coord_eq 0 d t0]
  have hcomm0 : (∑ c : CommonInfoBefore sys.State 0,
      sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (by decide) c *
        (0 * ∑ x : ∀ i : Bool, sys.State i,
          (if commOr (fun i ↦ d.commPresc t0 i c (x i)) = 1 then 1 else 0) *
            ((sys.coordBeliefBefore d false 0 (by decide) c (x false)).toReal *
              (sys.coordBeliefBefore d true 0 (by decide) c (x true)).toReal))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by ring
  rw [hcomm0, zero_add]
  let c0 : CommonInfoBefore sys.State 0 := (Fin.elim0, Fin.elim0)
  let cPlus0 : CommonInfoAfter sys.State 0 := appendCommonInfo c0 none (fun _ ↦ 0)
  rw [Finset.sum_eq_single cPlus0]
  · have hp : sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t0 cPlus0 = 1 := by
      rw [sys.probCommonAfter_noiseless_none_zero, sys.probCommonBefore_zero_one, one_mul]
      exact sys.noiselessNoneProb_zero_presc _
    have hbel : ∀ i, sys.coordBeliefAfter d i t0 cPlus0 = sys.initDist i := by
      intro i
      have hpos : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t0 cPlus0 := by
        linarith
      have heta := sys.coordBeliefAfter_eq_etaNoiseless_of_pos d t0 i cPlus0 hpos
      have hinit : (Fin.init cPlus0.1, Fin.init cPlus0.2) = c0 :=
        Prod.ext (funext fun j ↦ Fin.elim0 j) (funext fun j ↦ Fin.elim0 j)
      have hz : cPlus0.1 (Fin.last 0) = none := by
        rw [appendCommonInfo_fst, Fin.snoc_last]
      rw [heta, hinit, hz, sys.coordBeliefBefore_zero]
      exact sys.etaNoiseless_eq_self_of_noiselessNoneProb_eq_one sys.initDist (fun _ _ ↦ 0)
        (sys.noiselessNoneProb_zero_presc sys.initDist) i
    rw [hp, one_mul, hbel false, hbel true]
    dsimp only [sys]
    rw [sum_fin2_pair]
    simp only [constrainedDeadEndMDP_controlCost, toReal_constrainedDeadEndMDP_initDist,
      deadEndPair]
    change (if (0 : ℕ) = 0 then (if (0 : Fin 2) = 0 then (0 : ℝ) else 1) else 0) *
        (1 / 2 * (1 / 2)) +
      (if (0 : ℕ) = 0 then (if (0 : Fin 2) = 0 then (0 : ℝ) else 1) else 0) *
        (1 / 2 * (1 / 2)) +
      (if (0 : ℕ) = 0 then (if (0 : Fin 2) = 1 then (0 : ℝ) else 1) else 0) *
        (1 / 2 * (1 / 2)) +
      (if (0 : ℕ) = 0 then (if (0 : Fin 2) = 1 then (0 : ℝ) else 1) else 0) *
        (1 / 2 * (1 / 2)) =
      1 / 2
    norm_num
  · intro cPlus _ hne
    have hp0 : sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t0 cPlus = 0 := by
      by_contra hnz
      have hpos := lt_of_le_of_ne
        (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one _ t0 cPlus) (Ne.symm hnz)
      have hinit : (Fin.init cPlus.1, Fin.init cPlus.2) = c0 :=
        Prod.ext (funext fun j ↦ Fin.elim0 j) (funext fun j ↦ Fin.elim0 j)
      have hcEq : appendCommonInfo c0 (cPlus.1 (Fin.last 0)) (cPlus.2 (Fin.last 0)) = cPlus :=
        Prod.ext
          (by rw [appendCommonInfo_fst, ← hinit]; exact Fin.snoc_init_self cPlus.1)
          (by rw [appendCommonInfo_snd, ← hinit]; exact Fin.snoc_init_self cPlus.2)
      rw [← hcEq] at hpos
      rcases sys.pos_probCommonAfter_noiseless_cases d t0
        c0 (cPlus.1 (Fin.last 0)) (cPlus.2 (Fin.last 0)) hpos with
        ⟨hz, hm, _, _⟩ | ⟨xObs, _, hmeq, hm1, _⟩
      · apply hne; rw [← hcEq, hz, hm]
      · have hm_zero : (fun i ↦ d.commPresc t0 i c0 (xObs i)) = fun _ ↦ 0 := rfl
        rw [hmeq, hm_zero, commOr_const_zero] at hm1
        exact absurd hm1 (by decide)
    rw [hp0, zero_mul]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma exists_pos_step_coord_ext
    (d : CoordinatorStrategy constrainedDeadEndMDP.State constrainedDeadEndMDP.Action 3)
    {k : ℕ} (hk : k < 3) (c : CommonInfoBefore constrainedDeadEndMDP.State k)
    (hp : 0 < constrainedDeadEndMDP.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
      (Nat.le_of_lt hk) c) :
    ∃ z m, 0 < constrainedDeadEndMDP.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
      hk (appendCommonInfo c z m) := by
  let π := fun i ↦ constrainedDeadEndMDP.coordBeliefBefore d i k (Nat.le_of_lt hk) c
  let γ := fun i ↦ d.commPresc ⟨k, hk⟩ i c
  by_cases hnp : 0 < constrainedDeadEndMDP.noiselessNoneProb π γ
  · refine ⟨none, fun _ ↦ 0, ?_⟩
    rw [constrainedDeadEndMDP.probCommonBefore_succ_eq_after 0 le_rfl zero_le_one
      d.toJointStrategy ⟨k, hk⟩,
      constrainedDeadEndMDP.probCommonAfter_noiseless_none_zero]
    exact mul_pos hp hnp
  · have hnp0 := le_antisymm (not_lt.mp hnp) (constrainedDeadEndMDP.noiselessNoneProb_nonneg π γ)
    have hsum := constrainedDeadEndMDP.noiselessNoneProb_add_sum_some π γ
    rw [hnp0, zero_add] at hsum
    obtain ⟨xObs, _, hxObs⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by linarith : (∑ x, constrainedDeadEndMDP.noiselessSomeProb π γ x) ≠ 0)
    have hposSome := lt_of_le_of_ne
      (constrainedDeadEndMDP.noiselessSomeProb_nonneg π γ xObs) (Ne.symm hxObs)
    refine ⟨some xObs, fun i ↦ γ i (xObs i), ?_⟩
    rw [constrainedDeadEndMDP.probCommonBefore_succ_eq_after 0 le_rfl zero_le_one
      d.toJointStrategy ⟨k, hk⟩,
      constrainedDeadEndMDP.probCommonAfter_noiseless_some_eq]
    exact mul_pos hp hposSome

private lemma half_le_constrainedDeadEndMDP_compliant
    (σ : JointStrategy constrainedDeadEndMDP.State constrainedDeadEndMDP.Action 3)
    (hσ : constrainedDeadEndMDP.IsCommCompliantJoint constrainedDeadEndConstraints σ) :
    1 / 2 ≤ constrainedDeadEndMDP.noiselessExpectedTotalCost 0 σ := by
  obtain ⟨d, hdComp, hdCost⟩ := constrainedDeadEndMDP.exists_compliantCoordinatorStrategy_le
    constrainedDeadEndConstraints 0 σ hσ
  refine le_trans ?_ hdCost
  let t0 : Fin 3 := ⟨0, by decide⟩
  rw [TwoAgentCommMDP.noiselessCoordExpectedCost_def,
    TwoAgentCommMDP.noiselessExpectedTotalCost_def, TwoAgentCommMDP.expectedTotalCost_def,
    TwoAgentCommMDP.expectedStateDepTotalCost_def, Fin.sum_univ_three,
    ← CoordinatorStrategy.toJointStrategy_def]
  have hs1 : constrainedDeadEndMDP.stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ 0)
      d.toJointStrategy 1 = 0 :=
    constrainedDeadEndMDP_stage_ge_one_cost_zero d (t := 1) (by decide)
  have hs2 : constrainedDeadEndMDP.stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ 0)
      d.toJointStrategy 2 = 0 :=
    constrainedDeadEndMDP_stage_ge_one_cost_zero d (t := 2) (by decide)
  have h0eq : (0 : Fin 3) = t0 := rfl
  rw [hs1, hs2, add_zero, add_zero, h0eq, constrainedDeadEndMDP.stageExpectedCost_coord_eq 0 d t0]
  have hcomm0 : (∑ c : CommonInfoBefore constrainedDeadEndMDP.State 0,
      constrainedDeadEndMDP.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
        (by decide) c *
        (0 * ∑ x : ∀ i : Bool, constrainedDeadEndMDP.State i,
          (if commOr (fun i ↦ d.commPresc t0 i c (x i)) = 1 then 1 else 0) *
            ((constrainedDeadEndMDP.coordBeliefBefore d false 0 (by decide) c
                (x false)).toReal *
              (constrainedDeadEndMDP.coordBeliefBefore d true 0 (by decide) c
                (x true)).toReal))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by ring
  rw [hcomm0, zero_add]
  let c0 : CommonInfoBefore constrainedDeadEndMDP.State 0 := (Fin.elim0, Fin.elim0)
  let cPlus0 : CommonInfoAfter constrainedDeadEndMDP.State 0 := appendCommonInfo c0 none (fun _ ↦ 0)
  have hsome0 : ∀ xObs : ∀ i : Bool, constrainedDeadEndMDP.State i,
      constrainedDeadEndMDP.noiselessSomeProb constrainedDeadEndMDP.initDist
        (fun i ↦ d.commPresc t0 i c0) xObs = 0 := by
    intro xObs
    by_contra hnz
    have hposSome := lt_of_le_of_ne
      (constrainedDeadEndMDP.noiselessSomeProb_nonneg _ _ xObs) (Ne.symm hnz)
    let mObs : Bool → CommAct := fun i ↦ d.commPresc t0 i c0 (xObs i)
    have hpAfter0 : 0 < constrainedDeadEndMDP.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy
        t0 (appendCommonInfo c0 (some xObs) mObs) := by
      rw [constrainedDeadEndMDP.probCommonAfter_noiseless_some_eq,
        constrainedDeadEndMDP.probCommonBefore_zero_one, one_mul]
      have hbel0 : (fun i ↦ constrainedDeadEndMDP.coordBeliefBefore d i 0 (by decide) c0) =
          constrainedDeadEndMDP.initDist :=
        funext fun i ↦ constrainedDeadEndMDP.coordBeliefBefore_zero d i c0
      rwa [hbel0]
    have hp1 : 0 < constrainedDeadEndMDP.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
        (by decide : 1 ≤ 3) (appendCommonInfo c0 (some xObs) mObs) := by
      have heq := constrainedDeadEndMDP.probCommonBefore_succ_eq_after 0 le_rfl zero_le_one
        d.toJointStrategy t0 (appendCommonInfo c0 (some xObs) mObs)
      linarith
    rcases constrainedDeadEndMDP.pos_probCommonAfter_noiseless_cases d t0 c0
      (some xObs) mObs hpAfter0 with ⟨habs, _⟩ | ⟨_, _, _, hm1, _⟩
    · cases habs
    · obtain ⟨z1, m1, hp2⟩ := exists_pos_step_coord_ext d (by decide : 1 < 3)
        (appendCommonInfo c0 (some xObs) mObs) hp1
      obtain ⟨z2, m2, hp3⟩ := exists_pos_step_coord_ext d (by decide : 2 < 3)
        (appendCommonInfo (appendCommonInfo c0 (some xObs) mObs) z1 m1) hp2
      have hsched := obeys_constrainedDeadEndConstraints_schedule _ (hdComp _ hp3)
      have hm0_eq : (appendCommonInfo
          (appendCommonInfo (appendCommonInfo c0 (some xObs) mObs) z1 m1) z2 m2).2
          ⟨0, by decide⟩ = mObs := by
        have hidx : (⟨0, by decide⟩ : Fin 3) = Fin.castSucc (Fin.castSucc (Fin.last 0)) := rfl
        rw [hidx, appendCommonInfo_snd, Fin.snoc_castSucc, appendCommonInfo_snd,
          Fin.snoc_castSucc, appendCommonInfo_snd, Fin.snoc_last]
      rw [hm0_eq, hm1] at hsched
      exact absurd hsched.1 (by decide)
  have hnone1 : constrainedDeadEndMDP.noiselessNoneProb constrainedDeadEndMDP.initDist
      (fun i ↦ d.commPresc t0 i c0) = 1 := by
    have hsum := constrainedDeadEndMDP.noiselessNoneProb_add_sum_some
      constrainedDeadEndMDP.initDist (fun i ↦ d.commPresc t0 i c0)
    rw [Finset.sum_eq_zero fun x _ ↦ hsome0 x, add_zero] at hsum
    exact hsum
  have hbel0 : (fun i ↦ constrainedDeadEndMDP.coordBeliefBefore d i 0 (by decide) c0) =
      constrainedDeadEndMDP.initDist :=
    funext fun i ↦ constrainedDeadEndMDP.coordBeliefBefore_zero d i c0
  have hpAfter0 : constrainedDeadEndMDP.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy
      t0 cPlus0 = 1 := by
    rw [constrainedDeadEndMDP.probCommonAfter_noiseless_none_zero,
      constrainedDeadEndMDP.probCommonBefore_zero_one, one_mul, hbel0, hnone1]
  have hbelAfter : ∀ i, constrainedDeadEndMDP.coordBeliefAfter d i t0 cPlus0 =
      constrainedDeadEndMDP.initDist i := by
    intro i
    have heta := constrainedDeadEndMDP.coordBeliefAfter_eq_etaNoiseless_of_pos d t0 i
      cPlus0 (by linarith)
    have hinit : (Fin.init cPlus0.1, Fin.init cPlus0.2) = c0 :=
      Prod.ext (funext fun j ↦ Fin.elim0 j) (funext fun j ↦ Fin.elim0 j)
    have hz : cPlus0.1 (Fin.last 0) = none := by
      rw [appendCommonInfo_fst, Fin.snoc_last]
    rw [heta, hinit, hz, constrainedDeadEndMDP.coordBeliefBefore_zero]
    exact constrainedDeadEndMDP.etaNoiseless_eq_self_of_noiselessNoneProb_eq_one
      constrainedDeadEndMDP.initDist _ hnone1 i
  have hnonneg : ∀ cPlus : CommonInfoAfter constrainedDeadEndMDP.State 0,
      0 ≤ constrainedDeadEndMDP.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy
          t0 cPlus *
        ∑ x : ∀ i : Bool, constrainedDeadEndMDP.State i,
          constrainedDeadEndMDP.controlCost t0 x
            (fun i ↦ d.ctrlPresc t0 i cPlus (x i)) *
            ((constrainedDeadEndMDP.coordBeliefAfter d false t0 cPlus
                (x false)).toReal *
              (constrainedDeadEndMDP.coordBeliefAfter d true t0 cPlus
                (x true)).toReal) := by
    intro cPlus
    exact mul_nonneg (constrainedDeadEndMDP.probCommonAfter_nonneg 0 le_rfl zero_le_one _ _ _)
      (Finset.sum_nonneg fun x _ ↦ mul_nonneg (constrainedDeadEndMDP_controlCost_nonneg _ x _)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  refine le_trans ?_ (Finset.single_le_sum (f := fun cPlus ↦
    constrainedDeadEndMDP.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy
      t0 cPlus *
      ∑ x : ∀ i : Bool, constrainedDeadEndMDP.State i,
        constrainedDeadEndMDP.controlCost t0 x
          (fun i ↦ d.ctrlPresc t0 i cPlus (x i)) *
          ((constrainedDeadEndMDP.coordBeliefAfter d false t0 cPlus
              (x false)).toReal *
            (constrainedDeadEndMDP.coordBeliefAfter d true t0 cPlus
              (x true)).toReal)) (fun cPlus _ ↦ hnonneg cPlus) (Finset.mem_univ cPlus0))
  rw [hpAfter0, one_mul, hbelAfter false, hbelAfter true, sum_fin2_pair]
  simp only [constrainedDeadEndMDP_controlCost, toReal_constrainedDeadEndMDP_initDist, deadEndPair]
  let g : Fin 2 → Fin 2 := d.ctrlPresc t0 true cPlus0
  change 1 / 2 ≤
    (if (0 : ℕ) = 0 then (if g 0 = 0 then (0 : ℝ) else 1) else 0) * (1 / 2 * (1 / 2)) +
    (if (0 : ℕ) = 0 then (if g 1 = 0 then (0 : ℝ) else 1) else 0) * (1 / 2 * (1 / 2)) +
    (if (0 : ℕ) = 0 then (if g 0 = 1 then (0 : ℝ) else 1) else 0) * (1 / 2 * (1 / 2)) +
    (if (0 : ℕ) = 0 then (if g 1 = 1 then (0 : ℝ) else 1) else 0) * (1 / 2 * (1 / 2))
  have fin2_cases (v : Fin 2) : v = 0 ∨ v = 1 := by fin_cases v <;> simp
  rcases fin2_cases (g 0) with h0 | h0 <;> rcases fin2_cases (g 1) with h1 | h1 <;>
    simp [h0, h1] <;> norm_num

/-- **Horizon-$3$ Dead-End Counterexample When $N < T$ and $s_{\max} < T$**: On
`constrainedDeadEndMDP` ($T = 3$, binary state/action/disturbance carriers `Fin 2`, uniform priors
and disturbances) with `constrainedDeadEndConstraints` ($s_{\min} = 0$, $s_{\max} = 1$, $N = 1$)
and $\rho = 0$:
1. A compliant full-history joint strategy exists and achieves expected total cost $1 / 2$.
2. Every compliant full-history joint strategy has expected total cost at least $1 / 2$.
3. The verbatim boundary recursion `paperConstrainedDPValueBefore` evaluates to $0 < 1 / 2$.
4. The induced strategy `paperConstrainedCoordinatorStrategy` violates `IsCommCompliantCoord`. -/
theorem paperConstrainedDP_deadEnd_counterexample :
    (∃ σ : JointStrategy constrainedDeadEndMDP.State constrainedDeadEndMDP.Action 3,
      constrainedDeadEndMDP.IsCommCompliantJoint constrainedDeadEndConstraints σ ∧
        constrainedDeadEndMDP.noiselessExpectedTotalCost 0 σ = 1 / 2) ∧
    (∀ σ : JointStrategy constrainedDeadEndMDP.State constrainedDeadEndMDP.Action 3,
      constrainedDeadEndMDP.IsCommCompliantJoint constrainedDeadEndConstraints σ →
        1 / 2 ≤ constrainedDeadEndMDP.noiselessExpectedTotalCost 0 σ) ∧
    constrainedDeadEndMDP.paperConstrainedDPValueBefore constrainedDeadEndConstraints 0
      0 (Nat.zero_le 3) constrainedDeadEndMDP.initDist (0, 0) = 0 ∧
    ¬ constrainedDeadEndMDP.IsCommCompliantCoord constrainedDeadEndConstraints
      (constrainedDeadEndMDP.paperConstrainedCoordinatorStrategy
        constrainedDeadEndConstraints 0) := by
  let d0 : CoordinatorStrategy constrainedDeadEndMDP.State constrainedDeadEndMDP.Action 3 :=
    constrainedDeadEndCompliantCoord
  refine ⟨⟨d0.toJointStrategy, constrainedDeadEndCompliantCoord_isCompliant, ?_⟩,
    half_le_constrainedDeadEndMDP_compliant,
    constrainedDeadEndMDP_paperValueBefore_zero, ?_⟩
  · have heq : constrainedDeadEndMDP.noiselessExpectedTotalCost 0 d0.toJointStrategy =
        constrainedDeadEndMDP.noiselessCoordExpectedCost 0 d0 := by
      rw [TwoAgentCommMDP.noiselessCoordExpectedCost_def, CoordinatorStrategy.toJointStrategy_def]
    rw [heq]
    exact constrainedDeadEndCompliantCoord_cost
  · intro hcomp
    have hcost0 : constrainedDeadEndMDP.noiselessExpectedTotalCost 0
        (constrainedDeadEndMDP.paperConstrainedCoordinatorStrategy
          constrainedDeadEndConstraints 0).toJointStrategy = 0 := by
      have heq : constrainedDeadEndMDP.noiselessExpectedTotalCost 0
          (constrainedDeadEndMDP.paperConstrainedCoordinatorStrategy
            constrainedDeadEndConstraints 0).toJointStrategy =
          constrainedDeadEndMDP.noiselessCoordExpectedCost 0
            (constrainedDeadEndMDP.paperConstrainedCoordinatorStrategy
              constrainedDeadEndConstraints 0) := by
        rw [TwoAgentCommMDP.noiselessCoordExpectedCost_def, CoordinatorStrategy.toJointStrategy_def]
      rw [heq, constrainedDeadEndMDP.noiselessCoordExpectedCost_paperConstrainedCoordinatorStrategy,
        constrainedDeadEndMDP_paperValueBefore_zero]
    have hge := half_le_constrainedDeadEndMDP_compliant _ hcomp
    linarith

end Papers.arxiv_2104_10923
