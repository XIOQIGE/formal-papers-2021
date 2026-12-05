module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, "Optimal communication and control
   strategies in a multi-agent MDP problem", arXiv:2104.10923 (v1),
   https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_10923.ConstrainedModel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Verbatim Constrained Coordinator Dynamic Program

This module formalizes the belief-counter feedback coordinator strategies, telescoping Bellman
identities, and verbatim constrained dynamic program of Section 6
(`constrained.tex`, Theorem 3 and ``,
lines 17–31) of Sudhakara, Kartik, Jain, and Nayyar, "Optimal communication and control strategies
in a multi-agent MDP problem" (`arXiv:2104.10923v1`), under standard Lean axioms.

We prove:
- **Universal lower bound and greedy attainment**: For all $(T, s_{\min}, s_{\max}, N)$,
  `paperConstrainedDPValueBefore` at `initDist` and $(0, 0)$ equals the expected cost of
  `paperConstrainedCoordinatorStrategy` and is at most the expected cost of every compliant
  full-history joint strategy $\sigma$.
- **Exactness and global optimality when $T \le N \lor T \le s_{\max}$**: Whenever either the
  communication budget $N$ or the maximum silent duration $s_{\max}$ is at least the horizon $T$,
  `paperConstrainedCoordinatorStrategy` is almost surely compliant and globally optimal among all
  compliant full-history joint strategies (`paperConstrainedCoordinatorStrategy_optimal`).

See `Papers.arxiv_2104_10923.ConstrainedComm` for the horizon-$3$ dead-end counterexample when
$N < T$ and $s_{\max} < T$ and the sharp repaired extended-real (`EReal`) dynamic program.

## Main declarations

- `Papers.arxiv_2104_10923.TwoAgentCommMDP.feedbackCoordinatorStrategy`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.bellman_lower_bound_initial`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.bellman_eq_initial`: belief-counter feedback
  coordinator strategies and telescoping Bellman lower-bound and attainment identities.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.paperConstrainedDPValueBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.paperConstrainedDPValueAfter`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.paperConstrainedCoordinatorStrategy`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.paperConstrainedCoordinatorStrategy_optimal`:
  verbatim constrained Bellman value functions, greedy coordinator strategy, and global optimality
  when $T \le N \lor T \le s_{\max}$.

## Source correspondence

- `constrained.tex`: Theorem 3 and ``
  (lines 17–31).

## Formalization notes

In `arXiv:2104.10923v1`, Theorem 3 (`constrained.tex`, lines 30–31) sets $\gamma \equiv 0$ when
$s^b = N \lor s^a < s_{\min}$ and $\gamma \equiv 1$ when $s^b < N \land s^a = s_{\max}$ with
$V_{T+1} = 0$. This holds verbatim when $T \le N$ or $T \le s_{\max}$
(`paperConstrainedCoordinatorStrategy_optimal`); when $N < T$ and $s_{\max} < T$, see
`Papers.arxiv_2104_10923.ConstrainedComm` for the dead-end counterexample at $(s_{\max}, N)$ and
the sharp `EReal` repair.
-/

@[expose] public section

open scoped BigOperators ENNReal

universe u

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

namespace TwoAgentCommMDP

variable {T : ℕ} (sys : TwoAgentCommMDP.{u} T)

/-- Finite-type instance for communication prescriptions of agent `i`. -/
noncomputable local instance instFintypeVerbatimCommPresc (i : Bool) :
    Fintype (CommPrescription sys.State i) := by classical infer_instance
/-- Finite-type instance for control prescriptions of agent `i`. -/
noncomputable local instance instFintypeVerbatimCtrlPresc (i : Bool) :
    Fintype (CtrlPrescription sys.State sys.Action i) := by classical infer_instance
local instance instNonemptyVerbatimCommPresc (i : Bool) :
    Nonempty (CommPrescription sys.State i) := ⟨fun _ ↦ 0⟩
noncomputable local instance instNonemptyVerbatimCtrlPresc (i : Bool) :
    Nonempty (CtrlPrescription sys.State sys.Action i) :=
  ⟨fun _ ↦ Classical.arbitrary (sys.Action i)⟩

/-! ### 1. Belief-Counter Feedback Policies and Telescoping Bellman Evaluation -/

/-- Real-valued Bellman control expression at `πPlus` and `cs` under `lam` and `vNext`. -/
noncomputable def constrainedBellmanCtrlStep (t : Fin T)
    (vNext : (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ)
    (lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i) : ℝ :=
  (∑ x : ∀ i : Bool, sys.State i,
      sys.controlCost t x (fun i ↦ lam i (x i)) *
        ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) +
    vNext (fun i ↦ sys.betaUpdate i t (πPlus i) (lam i)) cs

/-- Unfolding formula for `constrainedBellmanCtrlStep`. -/
lemma constrainedBellmanCtrlStep_def (t : Fin T)
    (vNext : (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ)
    (lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i) :
    sys.constrainedBellmanCtrlStep t vNext πPlus cs lam =
      (∑ x : ∀ i : Bool, sys.State i,
          sys.controlCost t x (fun i ↦ lam i (x i)) *
            ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) +
        vNext (fun i ↦ sys.betaUpdate i t (πPlus i) (lam i)) cs := rfl

/-- Real-valued Bellman communication expression at `π` and `cs` under `γ` and `vAfter`. -/
noncomputable def paperBellmanCommStep (ρ : ℝ)
    (vAfter : (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ)
    (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ)
    (γ : ∀ i : Bool, CommPrescription sys.State i) : ℝ :=
  ρ * (∑ x : ∀ i : Bool, sys.State i,
      (if commOr (fun i ↦ γ i (x i)) = 1 then 1 else 0) *
        ((π false (x false)).toReal * (π true (x true)).toReal)) +
    sys.noiselessNoneProb π γ *
      vAfter (fun i ↦ sys.etaNoiseless i (π i) (γ i) none) (cs.1 + 1, cs.2) +
    ∑ xObs : ∀ i : Bool, sys.State i,
      sys.noiselessSomeProb π γ xObs * vAfter (fun i ↦ PMF.pure (xObs i)) (0, cs.2 + 1)

/-- Unfolding formula for `paperBellmanCommStep`. -/
lemma paperBellmanCommStep_def (ρ : ℝ)
    (vAfter : (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ)
    (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ)
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.paperBellmanCommStep ρ vAfter π cs γ =
      ρ * (∑ x : ∀ i : Bool, sys.State i,
          (if commOr (fun i ↦ γ i (x i)) = 1 then 1 else 0) *
            ((π false (x false)).toReal * (π true (x true)).toReal)) +
        sys.noiselessNoneProb π γ *
          vAfter (fun i ↦ sys.etaNoiseless i (π i) (γ i) none) (cs.1 + 1, cs.2) +
        ∑ xObs : ∀ i : Bool, sys.State i,
          sys.noiselessSomeProb π γ xObs * vAfter (fun i ↦ PMF.pure (xObs i)) (0, cs.2 + 1) := rfl

/-- Stage-indexed communication prescription feedback rules on beliefs and counters. -/
abbrev CommFeedbackRule : Type u :=
  Fin T → (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ∀ i : Bool, CommPrescription sys.State i

/-- Stage-indexed control prescription feedback rules on beliefs and counters. -/
abbrev CtrlFeedbackRule : Type u :=
  Fin T → (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ →
    ∀ i : Bool, CtrlPrescription sys.State sys.Action i

/-- Recursive pre-communication belief trajectory driven by `(commRule, ctrlRule)`. -/
noncomputable def constrainedFeedbackBeliefBefore
    (commRule : sys.CommFeedbackRule) (ctrlRule : sys.CtrlFeedbackRule) :
    ∀ (k : ℕ), k ≤ T → CommonInfoBefore sys.State k → ∀ i : Bool, PMF (sys.State i)
  | 0, _, _, i => sys.initDist i
  | k + 1, hk, c, i =>
      let cPrev : CommonInfoBefore sys.State k := (Fin.init c.1, Fin.init c.2)
      let πPrev := constrainedFeedbackBeliefBefore commRule ctrlRule k (Nat.le_of_succ_le hk) cPrev
      let γk := commRule ⟨k, hk⟩ πPrev (commCounters cPrev)
      let πPlus : ∀ j : Bool, PMF (sys.State j) :=
        fun j ↦ sys.etaErasure j (πPrev j) (γk j) (c.1 (Fin.last k)) (c.2 (Fin.last k) j)
      sys.betaUpdate i ⟨k, hk⟩ (πPlus i) (ctrlRule ⟨k, hk⟩ πPlus (commCounters c) i)

/-- Centralized coordinator strategy induced by feedback rules `(commRule, ctrlRule)`. -/
noncomputable def feedbackCoordinatorStrategy
    (commRule : sys.CommFeedbackRule) (ctrlRule : sys.CtrlFeedbackRule) :
    CoordinatorStrategy sys.State sys.Action T where
  commPresc t i c :=
    commRule t (sys.constrainedFeedbackBeliefBefore commRule ctrlRule t.1 (Nat.le_of_lt t.isLt) c)
      (commCounters c) i
  ctrlPresc t i cPlus :=
    let cPrev : CommonInfoBefore sys.State t.1 := (Fin.init cPlus.1, Fin.init cPlus.2)
    let πPrev :=
      sys.constrainedFeedbackBeliefBefore commRule ctrlRule t.1 (Nat.le_of_lt t.isLt) cPrev
    let γt := commRule t πPrev (commCounters cPrev)
    let πPlus : ∀ j : Bool, PMF (sys.State j) :=
      fun j ↦ sys.etaErasure j (πPrev j) (γt j) (cPlus.1 (Fin.last t.1)) (cPlus.2 (Fin.last t.1) j)
    ctrlRule t πPlus (commCounters cPlus) i

/-- `coordBeliefBefore` under `feedbackCoordinatorStrategy` matches
`constrainedFeedbackBeliefBefore`. -/
lemma coordBeliefBefore_feedbackCoordinatorStrategy
    (commRule : sys.CommFeedbackRule) (ctrlRule : sys.CtrlFeedbackRule) :
    ∀ {k : ℕ} (hk : k ≤ T) (c : CommonInfoBefore sys.State k) (i : Bool),
      sys.coordBeliefBefore (sys.feedbackCoordinatorStrategy commRule ctrlRule) i k hk c =
        sys.constrainedFeedbackBeliefBefore commRule ctrlRule k hk c i
  | 0, _, c, i => sys.coordBeliefBefore_zero _ i c
  | k + 1, hk, c, i => by
      rw [sys.coordBeliefBefore_succ _ i ⟨k, hk⟩ c, sys.coordBeliefAfter_def]
      have ih : (fun j ↦ sys.coordBeliefBefore (sys.feedbackCoordinatorStrategy commRule ctrlRule)
            j k (Nat.le_of_lt (⟨k, hk⟩ : Fin T).isLt) (Fin.init c.1, Fin.init c.2)) =
          sys.constrainedFeedbackBeliefBefore commRule ctrlRule k (Nat.le_of_succ_le hk)
            (Fin.init c.1, Fin.init c.2) :=
        funext fun j ↦ coordBeliefBefore_feedbackCoordinatorStrategy commRule ctrlRule
          (Nat.le_of_succ_le hk) (Fin.init c.1, Fin.init c.2) j
      dsimp only [constrainedFeedbackBeliefBefore]; rw [congr_fun ih i]; rfl

/-- Communication prescription chosen by `feedbackCoordinatorStrategy` at `(t, c)`. -/
lemma commPresc_feedbackCoordinatorStrategy
    (commRule : sys.CommFeedbackRule) (ctrlRule : sys.CtrlFeedbackRule)
    (t : Fin T) (c : CommonInfoBefore sys.State t.1) :
    (fun i ↦ (sys.feedbackCoordinatorStrategy commRule ctrlRule).commPresc t i c) =
      commRule t (fun i ↦ sys.coordBeliefBefore (sys.feedbackCoordinatorStrategy commRule ctrlRule)
        i t.1 (Nat.le_of_lt t.isLt) c) (commCounters c) := by
  rw [funext fun i ↦ sys.coordBeliefBefore_feedbackCoordinatorStrategy commRule ctrlRule
    (Nat.le_of_lt t.isLt) c i]; rfl

/-- Post-communication belief `coordBeliefAfter` under `feedbackCoordinatorStrategy`. -/
lemma coordBeliefAfter_feedbackCoordinatorStrategy
    (commRule : sys.CommFeedbackRule) (ctrlRule : sys.CtrlFeedbackRule)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) (i : Bool) :
    sys.coordBeliefAfter (sys.feedbackCoordinatorStrategy commRule ctrlRule) i t cPlus =
      let cPrev : CommonInfoBefore sys.State t.1 := (Fin.init cPlus.1, Fin.init cPlus.2)
      let πPrev :=
        sys.constrainedFeedbackBeliefBefore commRule ctrlRule t.1 (Nat.le_of_lt t.isLt) cPrev
      sys.etaErasure i (πPrev i) (commRule t πPrev (commCounters cPrev) i)
        (cPlus.1 (Fin.last t.1)) (cPlus.2 (Fin.last t.1) i) := by
  rw [sys.coordBeliefAfter_def, sys.coordBeliefBefore_feedbackCoordinatorStrategy]; rfl

/-- Control prescription chosen by `feedbackCoordinatorStrategy` at `(t, cPlus)`. -/
lemma ctrlPresc_feedbackCoordinatorStrategy
    (commRule : sys.CommFeedbackRule) (ctrlRule : sys.CtrlFeedbackRule)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) :
    (fun i ↦ (sys.feedbackCoordinatorStrategy commRule ctrlRule).ctrlPresc t i cPlus) =
      ctrlRule t (fun i ↦ sys.coordBeliefAfter (sys.feedbackCoordinatorStrategy commRule ctrlRule)
        i t cPlus) (commCounters cPlus) := by
  rw [funext fun j ↦ sys.coordBeliefAfter_feedbackCoordinatorStrategy commRule ctrlRule t cPlus j]
  rfl

private lemma sum_probCommonBefore_paperBellmanCommStep_eq
    (ρ : ℝ) (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (vAfter : (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ) :
    (∑ c : CommonInfoBefore sys.State t.1,
        sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
          sys.paperBellmanCommStep ρ vAfter
            (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c) (commCounters c)
            (fun i ↦ d.commPresc t i c)) =
      (∑ c : CommonInfoBefore sys.State t.1,
        sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
          (ρ * ∑ x : ∀ i : Bool, sys.State i,
            (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then 1 else 0) *
              ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
                (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal))) +
      ∑ cPlus : CommonInfoAfter sys.State t.1,
        sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
          vAfter (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus) := by
  classical
  simp_rw [paperBellmanCommStep, mul_add, Finset.sum_add_distrib, add_assoc]; congr 1
  rw [sys.sum_over_appendCommonInfo t.1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_option]; congr 1
  · rw [Finset.sum_eq_single (fun _ ↦ 0)]
    · rw [← mul_assoc, ← sys.probCommonAfter_noiseless_none_zero d t c]
      by_cases hpos : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
          (appendCommonInfo c none (fun _ ↦ 0))
      · have hbel : (fun i ↦ sys.coordBeliefAfter d i t (appendCommonInfo c none (fun _ ↦ 0))) =
            fun i ↦ sys.etaNoiseless i
              (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c) (d.commPresc t i c) none :=
          funext fun i ↦ by
            simpa [appendCommonInfo_fst, appendCommonInfo_snd] using
              sys.coordBeliefAfter_eq_etaNoiseless_of_pos d t i _ hpos
        rw [hbel, commCounters_appendCommonInfo, commOr_const_zero, stepCommCounters_zero]
      · rw [le_antisymm (not_lt.mp hpos)
          (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one d.toJointStrategy t _), zero_mul,
          zero_mul]
    · intro _ _ hmNe; rw [sys.probCommonAfter_noiseless_none_of_ne d t c hmNe, zero_mul]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xObs _ ↦ ?_
    let mObs : Bool → CommAct := fun i ↦ d.commPresc t i c (xObs i)
    rw [Finset.sum_eq_single mObs]
    · rw [← mul_assoc, ← sys.probCommonAfter_noiseless_some_eq d t c xObs]
      by_cases hpos : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
          (appendCommonInfo c (some xObs) mObs)
      · rcases sys.pos_probCommonAfter_noiseless_cases d t c (some xObs) mObs hpos with
          ⟨habs, _⟩ | ⟨_, _, _, hm1, _⟩
        · cases habs
        · have hbel : (fun i ↦ sys.coordBeliefAfter d i t (appendCommonInfo c (some xObs) mObs)) =
              fun i ↦ PMF.pure (xObs i) :=
            funext fun i ↦ by rw [sys.coordBeliefAfter_def]; simp [appendCommonInfo_fst]
          rw [hbel, commCounters_appendCommonInfo, hm1, stepCommCounters_one]
      · rw [le_antisymm (not_lt.mp hpos)
          (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one d.toJointStrategy t _), zero_mul,
          zero_mul]
    · intro _ _ hmNe; rw [sys.probCommonAfter_noiseless_some_of_ne d t c xObs hmNe, zero_mul]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private noncomputable def expValAtStage
    (d : CoordinatorStrategy sys.State sys.Action T)
    (vBefore : ∀ (k : ℕ), k ≤ T → (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ) (k : ℕ) : ℝ :=
  if hk : k ≤ T then
    ∑ c : CommonInfoBefore sys.State k,
      sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy hk c *
        vBefore k hk (fun i ↦ sys.coordBeliefBefore d i k hk c) (commCounters c)
  else 0

private lemma expValAtStage_zero
    (d : CoordinatorStrategy sys.State sys.Action T)
    (vBefore : ∀ (k : ℕ), k ≤ T → (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ) :
    expValAtStage sys d vBefore 0 = vBefore 0 (Nat.zero_le T) sys.initDist (0, 0) := by
  classical
  have hk0 : 0 ≤ T := Nat.zero_le T
  simp only [expValAtStage, hk0, ↓reduceDIte]
  rw [Finset.sum_eq_single (Fin.elim0, Fin.elim0)]
  · rw [sys.probCommonBefore_zero_one, one_mul, commCounters_zero,
      show (fun i ↦ sys.coordBeliefBefore d i 0 hk0 (Fin.elim0, Fin.elim0)) = sys.initDist from
        funext fun i ↦ sys.coordBeliefBefore_zero d i _]
  · exact fun c _ hcNe ↦ absurd
      (Prod.ext (funext fun j ↦ Fin.elim0 j) (funext fun j ↦ Fin.elim0 j)) hcNe
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma sum_ctrlCost_add_expValAtStage_succ
    (d : CoordinatorStrategy sys.State sys.Action T)
    (vBefore : ∀ (k : ℕ), k ≤ T → (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ) (t : Fin T) :
    (∑ cPlus : CommonInfoAfter sys.State t.1,
      sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
        ∑ x : ∀ i : Bool, sys.State i,
          sys.controlCost t x (fun i ↦ d.ctrlPresc t i cPlus (x i)) *
            ((sys.coordBeliefAfter d false t cPlus (x false)).toReal *
              (sys.coordBeliefAfter d true t cPlus (x true)).toReal)) +
      expValAtStage sys d vBefore (t.1 + 1) =
    ∑ cPlus : CommonInfoAfter sys.State t.1,
      sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
        sys.constrainedBellmanCtrlStep t (vBefore (t.1 + 1) t.isLt)
          (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus)
          (fun i ↦ d.ctrlPresc t i cPlus) := by
  have hk1 : t.1 + 1 ≤ T := t.isLt
  simp only [expValAtStage, hk1, ↓reduceDIte]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun cPlus _ ↦ ?_
  rw [sys.probCommonBefore_succ_eq_after 0 le_rfl zero_le_one d.toJointStrategy t cPlus, ← mul_add,
    show (fun i ↦ sys.coordBeliefBefore d i (t.1 + 1) hk1 cPlus) =
      fun i ↦ sys.betaUpdate i t (sys.coordBeliefAfter d i t cPlus) (d.ctrlPresc t i cPlus) from
      funext fun i ↦ sys.coordBeliefBefore_succ d i t cPlus]
  rfl

/-- Telescoping Bellman lower bound along positive-probability trajectories of `d`. -/
lemma bellman_lower_bound_initial
    (ρ : ℝ) (d : CoordinatorStrategy sys.State sys.Action T)
    (vBefore : ∀ (k : ℕ), k ≤ T → (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ)
    (vAfter : Fin T → (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ)
    (hTerm : ∀ cT : CommonInfoBefore sys.State T,
      0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy le_rfl cT →
      vBefore T le_rfl (fun i ↦ sys.coordBeliefBefore d i T le_rfl cT) (commCounters cT) ≤ 0)
    (hComm : ∀ (t : Fin T) (c : CommonInfoBefore sys.State t.1),
      0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c →
      vBefore t.1 (Nat.le_of_lt t.isLt)
        (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c) (commCounters c) ≤
        sys.paperBellmanCommStep ρ (vAfter t)
          (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c) (commCounters c)
          (fun i ↦ d.commPresc t i c))
    (hCtrl : ∀ (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1),
      0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus →
      vAfter t (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus) ≤
        sys.constrainedBellmanCtrlStep t (vBefore (t.1 + 1) t.isLt)
          (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus)
          (fun i ↦ d.ctrlPresc t i cPlus)) :
    vBefore 0 (Nat.zero_le T) sys.initDist (0, 0) ≤ sys.noiselessCoordExpectedCost ρ d := by
  have hstep : ∀ t : Fin T,
      expValAtStage sys d vBefore t.1 - expValAtStage sys d vBefore (t.1 + 1) ≤
        sys.stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ ρ) d.toJointStrategy t := by
    intro t; have hk0 : t.1 ≤ T := Nat.le_of_lt t.isLt
    have h1 : expValAtStage sys d vBefore t.1 ≤
        ∑ c : CommonInfoBefore sys.State t.1,
          sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy hk0 c *
            sys.paperBellmanCommStep ρ (vAfter t)
              (fun i ↦ sys.coordBeliefBefore d i t.1 hk0 c) (commCounters c)
              (fun i ↦ d.commPresc t i c) := by
      simp only [expValAtStage, hk0, ↓reduceDIte]; refine Finset.sum_le_sum fun c _ ↦ ?_
      by_cases hp : 0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy hk0 c
      · exact mul_le_mul_of_nonneg_left (hComm t c hp) (le_of_lt hp)
      · rw [le_antisymm (not_lt.mp hp)
          (sys.probCommonBefore_nonneg 0 le_rfl zero_le_one d.toJointStrategy hk0 c), zero_mul,
          zero_mul]
    rw [sum_probCommonBefore_paperBellmanCommStep_eq sys ρ d t (vAfter t)] at h1
    have h2 : (∑ cPlus : CommonInfoAfter sys.State t.1,
          sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
            vAfter t (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus)) ≤
        ∑ cPlus : CommonInfoAfter sys.State t.1,
          sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
            sys.constrainedBellmanCtrlStep t (vBefore (t.1 + 1) t.isLt)
              (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus)
              (fun i ↦ d.ctrlPresc t i cPlus) := by
      refine Finset.sum_le_sum fun cPlus _ ↦ ?_
      by_cases hp : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus
      · exact mul_le_mul_of_nonneg_left (hCtrl t cPlus hp) (le_of_lt hp)
      · rw [le_antisymm (not_lt.mp hp)
          (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one d.toJointStrategy t cPlus), zero_mul,
          zero_mul]
    rw [← sum_ctrlCost_add_expValAtStage_succ sys d vBefore t] at h2
    linarith [sys.stageExpectedCost_coord_eq ρ d t]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ hstep t
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ expValAtStage sys d vBefore k - expValAtStage sys d vBefore (k + 1)) T,
    Finset.sum_range_sub' (expValAtStage sys d vBefore) T, expValAtStage_zero sys d vBefore] at hsum
  have hT : expValAtStage sys d vBefore T ≤ 0 := by
    simp only [expValAtStage, le_rfl, ↓reduceDIte]; refine Finset.sum_nonpos fun cT _ ↦ ?_
    by_cases hp : 0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy le_rfl cT
    · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp) (hTerm cT hp)
    · rw [le_antisymm (not_lt.mp hp)
        (sys.probCommonBefore_nonneg 0 le_rfl zero_le_one d.toJointStrategy le_rfl cT), zero_mul]
  rw [noiselessCoordExpectedCost_def, noiselessExpectedTotalCost_def, expectedTotalCost_def,
    expectedStateDepTotalCost_def, ← CoordinatorStrategy.toJointStrategy_def]
  linarith

/-- Telescoping Bellman equality along positive-probability trajectories of `d`. -/
lemma bellman_eq_initial
    (ρ : ℝ) (d : CoordinatorStrategy sys.State sys.Action T)
    (vBefore : ∀ (k : ℕ), k ≤ T → (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ)
    (vAfter : Fin T → (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ)
    (hTerm : ∀ cT : CommonInfoBefore sys.State T,
      0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy le_rfl cT →
      vBefore T le_rfl (fun i ↦ sys.coordBeliefBefore d i T le_rfl cT) (commCounters cT) = 0)
    (hComm : ∀ (t : Fin T) (c : CommonInfoBefore sys.State t.1),
      0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c →
      vBefore t.1 (Nat.le_of_lt t.isLt)
        (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c) (commCounters c) =
        sys.paperBellmanCommStep ρ (vAfter t)
          (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c) (commCounters c)
          (fun i ↦ d.commPresc t i c))
    (hCtrl : ∀ (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1),
      0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus →
      vAfter t (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus) =
        sys.constrainedBellmanCtrlStep t (vBefore (t.1 + 1) t.isLt)
          (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus)
          (fun i ↦ d.ctrlPresc t i cPlus)) :
    vBefore 0 (Nat.zero_le T) sys.initDist (0, 0) = sys.noiselessCoordExpectedCost ρ d := by
  have hstep : ∀ t : Fin T,
      sys.stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ ρ) d.toJointStrategy t =
        expValAtStage sys d vBefore t.1 - expValAtStage sys d vBefore (t.1 + 1) := fun t ↦ by
    have hk0 : t.1 ≤ T := Nat.le_of_lt t.isLt
    have h1 : expValAtStage sys d vBefore t.1 =
        ∑ c : CommonInfoBefore sys.State t.1,
          sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy hk0 c *
            sys.paperBellmanCommStep ρ (vAfter t)
              (fun i ↦ sys.coordBeliefBefore d i t.1 hk0 c) (commCounters c)
              (fun i ↦ d.commPresc t i c) := by
      simp only [expValAtStage, hk0, ↓reduceDIte]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hp : 0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy hk0 c
      · rw [hComm t c hp]
      · rw [le_antisymm (not_lt.mp hp)
          (sys.probCommonBefore_nonneg 0 le_rfl zero_le_one d.toJointStrategy hk0 c), zero_mul,
          zero_mul]
    rw [sum_probCommonBefore_paperBellmanCommStep_eq sys ρ d t (vAfter t)] at h1
    have h2 : (∑ cPlus : CommonInfoAfter sys.State t.1,
          sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
            vAfter t (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus)) =
        ∑ cPlus : CommonInfoAfter sys.State t.1,
          sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
            sys.constrainedBellmanCtrlStep t (vBefore (t.1 + 1) t.isLt)
              (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus)
              (fun i ↦ d.ctrlPresc t i cPlus) := by
      refine Finset.sum_congr rfl fun cPlus _ ↦ ?_
      by_cases hp : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus
      · rw [hCtrl t cPlus hp]
      · rw [le_antisymm (not_lt.mp hp)
          (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one d.toJointStrategy t cPlus), zero_mul,
          zero_mul]
    rw [← sum_ctrlCost_add_expValAtStage_succ sys d vBefore t] at h2
    linarith [sys.stageExpectedCost_coord_eq ρ d t]
  have hT : expValAtStage sys d vBefore T = 0 := by
    simp only [expValAtStage, le_rfl, ↓reduceDIte]; refine Finset.sum_eq_zero fun cT _ ↦ ?_
    by_cases hp : 0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy le_rfl cT
    · rw [hTerm cT hp, mul_zero]
    · rw [le_antisymm (not_lt.mp hp)
        (sys.probCommonBefore_nonneg 0 le_rfl zero_le_one d.toJointStrategy le_rfl cT), zero_mul]
  rw [noiselessCoordExpectedCost_def, noiselessExpectedTotalCost_def, expectedTotalCost_def,
    expectedStateDepTotalCost_def, ← CoordinatorStrategy.toJointStrategy_def]
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ expValAtStage sys d vBefore k - expValAtStage sys d vBefore (k + 1)) T,
    Finset.sum_range_sub' (expValAtStage sys d vBefore) T, expValAtStage_zero sys d vBefore, hT,
    sub_zero]

/-! ### 2. Verbatim Constrained Dynamic Program and Exactness When $T \le N \lor T \le s_{\max}$ -/

@[simp]
lemma paperBellmanCommStep_zero_presc (ρ : ℝ)
    (vAfter : (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ)
    (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    sys.paperBellmanCommStep ρ vAfter π cs (fun _ _ ↦ 0) = vAfter π (cs.1 + 1, cs.2) := by
  simp [paperBellmanCommStep]

@[simp]
lemma paperBellmanCommStep_one_presc (ρ : ℝ)
    (vAfter : (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ)
    (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    sys.paperBellmanCommStep ρ vAfter π cs (fun _ _ ↦ 1) =
      ρ + ∑ xObs : ∀ i : Bool, sys.State i,
        ((π false (xObs false)).toReal * (π true (xObs true)).toReal) *
          vAfter (fun i ↦ PMF.pure (xObs i)) (0, cs.2 + 1) := by
  simp [paperBellmanCommStep, sys.sum_jointBelief_eq_one π]

/-- Backward-recursion fuel helper for `paperConstrainedDPValueBefore`. -/
noncomputable def paperConstrainedDPAux (cstr : CommConstraints) (ρ : ℝ) :
    ℕ → ℕ → (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ
  | 0, _, _, _ => 0
  | r + 1, k, π, cs =>
      if hk : k < T then
        let t : Fin T := ⟨k, hk⟩
        let vAfter : (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → ℝ := fun πPlus cs' ↦
          Finset.univ.inf' Finset.univ_nonempty
            (sys.constrainedBellmanCtrlStep t (paperConstrainedDPAux cstr ρ r (k + 1)) πPlus cs')
        if cstr.maxComms ≤ cs.2 ∨ cs.1 < cstr.sMin then
          sys.paperBellmanCommStep ρ vAfter π cs (fun _ _ ↦ 0)
        else if cstr.sMax ≤ cs.1 then
          sys.paperBellmanCommStep ρ vAfter π cs (fun _ _ ↦ 1)
        else
          Finset.univ.inf' Finset.univ_nonempty (sys.paperBellmanCommStep ρ vAfter π cs)
      else 0

/-- Verbatim pre-communication constrained Bellman value function
$V_{k+1}(\pi^1, \pi^2, s^a, s^b)$ with terminal value $0$ at $k = T$ and boundary prescription
substitutions $\gamma \equiv 0$ when $N \le s^b \lor s^a < s_{\min}$ and $\gamma \equiv 1$ when
$s^b < N \land s_{\max} \le s^a$. -/
noncomputable def paperConstrainedDPValueBefore (cstr : CommConstraints) (ρ : ℝ)
    (k : ℕ) (_hk : k ≤ T) (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) : ℝ :=
  sys.paperConstrainedDPAux cstr ρ (T - k) k π cs

/-- Verbatim post-communication constrained Bellman value function
$V_{(t+1)^+}(\pi^1, \pi^2, s^a, s^b)$. -/
noncomputable def paperConstrainedDPValueAfter (cstr : CommConstraints) (ρ : ℝ)
    (t : Fin T) (πPlus : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (sys.constrainedBellmanCtrlStep t (sys.paperConstrainedDPValueBefore cstr ρ (t.1 + 1) t.isLt)
      πPlus cs)

@[simp]
theorem paperConstrainedDPValueBefore_last (cstr : CommConstraints) (ρ : ℝ)
    (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    sys.paperConstrainedDPValueBefore cstr ρ T le_rfl π cs = 0 := by
  rw [paperConstrainedDPValueBefore, Nat.sub_self]; rfl

/-- Unfolding formula for `paperConstrainedDPValueAfter`. -/
theorem paperConstrainedDPValueAfter_eq (cstr : CommConstraints) (ρ : ℝ)
    (t : Fin T) (πPlus : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    sys.paperConstrainedDPValueAfter cstr ρ t πPlus cs =
      Finset.univ.inf' Finset.univ_nonempty
        (sys.constrainedBellmanCtrlStep t
          (sys.paperConstrainedDPValueBefore cstr ρ (t.1 + 1) t.isLt) πPlus cs) := rfl

/-- Exact Bellman recursion of `paperConstrainedDPValueBefore` at stage $k < T$. -/
theorem paperConstrainedDPValueBefore_lt (cstr : CommConstraints) (ρ : ℝ)
    {k : ℕ} (hk : k < T) (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    sys.paperConstrainedDPValueBefore cstr ρ k (Nat.le_of_lt hk) π cs =
      let vAfter := sys.paperConstrainedDPValueAfter cstr ρ ⟨k, hk⟩
      if cstr.maxComms ≤ cs.2 ∨ cs.1 < cstr.sMin then
        sys.paperBellmanCommStep ρ vAfter π cs (fun _ _ ↦ 0)
      else if cstr.sMax ≤ cs.1 then
        sys.paperBellmanCommStep ρ vAfter π cs (fun _ _ ↦ 1)
      else
        Finset.univ.inf' Finset.univ_nonempty (sys.paperBellmanCommStep ρ vAfter π cs) := by
  have hsub : T - k = (T - (k + 1)) + 1 := by omega
  rw [paperConstrainedDPValueBefore, hsub]; simp only [paperConstrainedDPAux, hk, ↓reduceDIte]; rfl

/-- Communication feedback rule for `paperConstrainedCoordinatorStrategy`. -/
noncomputable def paperConstrainedCommRule (cstr : CommConstraints) (ρ : ℝ)
    (t : Fin T) (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    ∀ i : Bool, CommPrescription sys.State i :=
  if cstr.maxComms ≤ cs.2 ∨ cs.1 < cstr.sMin then fun _ _ ↦ 0
  else if cstr.sMax ≤ cs.1 then fun _ _ ↦ 1
  else Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (sys.paperBellmanCommStep ρ (sys.paperConstrainedDPValueAfter cstr ρ t) π cs))

/-- Unfolding formula for `paperConstrainedCommRule`. -/
lemma paperConstrainedCommRule_def (cstr : CommConstraints) (ρ : ℝ)
    (t : Fin T) (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    sys.paperConstrainedCommRule cstr ρ t π cs =
      if cstr.maxComms ≤ cs.2 ∨ cs.1 < cstr.sMin then fun _ _ ↦ 0
      else if cstr.sMax ≤ cs.1 then fun _ _ ↦ 1
      else Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (sys.paperBellmanCommStep ρ (sys.paperConstrainedDPValueAfter cstr ρ t) π cs)) := rfl

/-- Control feedback rule for `paperConstrainedCoordinatorStrategy`. -/
noncomputable def paperConstrainedCtrlRule (cstr : CommConstraints) (ρ : ℝ)
    (t : Fin T) (πPlus : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    ∀ i : Bool, CtrlPrescription sys.State sys.Action i :=
  Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (sys.constrainedBellmanCtrlStep t (sys.paperConstrainedDPValueBefore cstr ρ (t.1 + 1) t.isLt)
      πPlus cs))

/-- Greedy coordinator strategy induced by `paperConstrainedDPValueBefore`. -/
noncomputable def paperConstrainedCoordinatorStrategy (cstr : CommConstraints) (ρ : ℝ) :
    CoordinatorStrategy sys.State sys.Action T :=
  sys.feedbackCoordinatorStrategy (sys.paperConstrainedCommRule cstr ρ)
    (sys.paperConstrainedCtrlRule cstr ρ)

/-- Unfolding formula for `paperConstrainedCoordinatorStrategy`. -/
lemma paperConstrainedCoordinatorStrategy_def (cstr : CommConstraints) (ρ : ℝ) :
    sys.paperConstrainedCoordinatorStrategy cstr ρ =
      sys.feedbackCoordinatorStrategy (sys.paperConstrainedCommRule cstr ρ)
        (sys.paperConstrainedCtrlRule cstr ρ) := rfl

/-- `paperConstrainedCommRule` attains `paperConstrainedDPValueBefore`. -/
lemma paperConstrainedCommRule_attains (cstr : CommConstraints) (ρ : ℝ)
    (t : Fin T) (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    sys.paperBellmanCommStep ρ (sys.paperConstrainedDPValueAfter cstr ρ t) π cs
        (sys.paperConstrainedCommRule cstr ρ t π cs) =
      sys.paperConstrainedDPValueBefore cstr ρ t.1 (Nat.le_of_lt t.isLt) π cs := by
  rw [sys.paperConstrainedDPValueBefore_lt cstr ρ t.isLt π cs]
  dsimp only [paperConstrainedCommRule]; split_ifs
  · rfl
  · rfl
  · exact (Classical.choose_spec (Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (sys.paperBellmanCommStep ρ (sys.paperConstrainedDPValueAfter cstr ρ t) π cs))).2.symm

/-- `paperConstrainedCtrlRule` attains `paperConstrainedDPValueAfter`. -/
lemma paperConstrainedCtrlRule_attains (cstr : CommConstraints) (ρ : ℝ)
    (t : Fin T) (πPlus : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    sys.constrainedBellmanCtrlStep t (sys.paperConstrainedDPValueBefore cstr ρ (t.1 + 1) t.isLt)
        πPlus cs (sys.paperConstrainedCtrlRule cstr ρ t πPlus cs) =
      sys.paperConstrainedDPValueAfter cstr ρ t πPlus cs :=
  (Classical.choose_spec (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (sys.constrainedBellmanCtrlStep t (sys.paperConstrainedDPValueBefore cstr ρ (t.1 + 1) t.isLt)
      πPlus cs))).2.symm

/-- The expected cost of `paperConstrainedCoordinatorStrategy` equals
`paperConstrainedDPValueBefore` evaluated at `initDist` and $(0, 0)$. -/
theorem noiselessCoordExpectedCost_paperConstrainedCoordinatorStrategy
    (cstr : CommConstraints) (ρ : ℝ) :
    sys.noiselessCoordExpectedCost ρ (sys.paperConstrainedCoordinatorStrategy cstr ρ) =
      sys.paperConstrainedDPValueBefore cstr ρ 0 (Nat.zero_le T) sys.initDist (0, 0) := by
  symm
  refine sys.bellman_eq_initial ρ (sys.paperConstrainedCoordinatorStrategy cstr ρ)
    (sys.paperConstrainedDPValueBefore cstr ρ) (sys.paperConstrainedDPValueAfter cstr ρ)
    (fun _ _ ↦ sys.paperConstrainedDPValueBefore_last cstr ρ _ _)
    (fun t c _ ↦ ?_) (fun t cPlus _ ↦ ?_)
  · rw [paperConstrainedCoordinatorStrategy_def, sys.commPresc_feedbackCoordinatorStrategy,
      sys.paperConstrainedCommRule_attains]
  · rw [paperConstrainedCoordinatorStrategy_def, sys.ctrlPresc_feedbackCoordinatorStrategy,
      sys.paperConstrainedCtrlRule_attains]

/-- Universal lower bound: `paperConstrainedDPValueBefore` at $(0, 0)$ never exceeds the noiseless
expected total cost of any compliant full-history joint strategy $\sigma$. -/
theorem paperConstrainedDPValueBefore_le_noiselessExpectedTotalCost
    (cstr : CommConstraints) (ρ : ℝ) (σ : JointStrategy sys.State sys.Action T)
    (hσ : sys.IsCommCompliantJoint cstr σ) :
    sys.paperConstrainedDPValueBefore cstr ρ 0 (Nat.zero_le T) sys.initDist (0, 0) ≤
      sys.noiselessExpectedTotalCost ρ σ := by
  obtain ⟨d, hdComp, hdCost⟩ := sys.exists_compliantCoordinatorStrategy_le cstr ρ σ hσ
  refine (sys.bellman_lower_bound_initial ρ d
    (sys.paperConstrainedDPValueBefore cstr ρ) (sys.paperConstrainedDPValueAfter cstr ρ)
    (fun _ _ ↦ (sys.paperConstrainedDPValueBefore_last cstr ρ _ _).le)
    (fun t c hpos ↦ ?_) (fun t cPlus _ ↦ ?_)).trans hdCost
  · let π := fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c
    let cs := commCounters c; let γ := fun i ↦ d.commPresc t i c
    let vAfter := sys.paperConstrainedDPValueAfter cstr ρ t
    change sys.paperConstrainedDPValueBefore cstr ρ t.1 (Nat.le_of_lt t.isLt) π cs ≤
      sys.paperBellmanCommStep ρ vAfter π cs γ
    rw [sys.paperConstrainedDPValueBefore_lt cstr ρ t.isLt π cs]; dsimp only
    split_ifs with hforbid hforce
    · have hsome0 : ∀ xObs : ∀ i : Bool, sys.State i, sys.noiselessSomeProb π γ xObs = 0 := by
        intro xObs; by_contra hnz
        have hposSome := lt_of_le_of_ne (sys.noiselessSomeProb_nonneg π γ xObs) (Ne.symm hnz)
        let mObs : Bool → CommAct := fun i ↦ γ i (xObs i)
        have hpAfter : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
            (appendCommonInfo c (some xObs) mObs) := by
          rw [sys.probCommonAfter_noiseless_some_eq]; exact mul_pos hpos hposSome
        rcases sys.pos_probCommonAfter_noiseless_cases d t c (some xObs) mObs hpAfter with
          ⟨habs, _⟩ | ⟨_, _, _, hm1, _⟩
        · cases habs
        · have hob := sys.obeysCommConstraints_of_probCommonBefore_pos cstr d.toJointStrategy hdComp
            t.isLt _ (by rwa [sys.probCommonBefore_succ_eq_after])
          obtain ⟨hsMin, hmaxC⟩ :=
            (obeysCommConstraints_appendCommonInfo cstr c _ _ |>.mp hob).2.1 hm1
          change cstr.sMin ≤ cs.1 at hsMin; change cs.2 < cstr.maxComms at hmaxC; omega
      have hnone1 : sys.noiselessNoneProb π γ = 1 := by
        simpa [hsome0] using sys.noiselessNoneProb_add_sum_some π γ
      have hbel : (fun i ↦ sys.etaNoiseless i (π i) (γ i) none) = π :=
        funext fun i ↦ sys.etaNoiseless_eq_self_of_noiselessNoneProb_eq_one π γ hnone1 i
      have hcomm0 : (∑ x : ∀ i : Bool, sys.State i,
          (if commOr (fun i ↦ γ i (x i)) = 1 then 1 else 0) *
            ((π false (x false)).toReal * (π true (x true)).toReal)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simpa [noiselessSomeProb_def] using hsome0 x
      rw [sys.paperBellmanCommStep_zero_presc]; dsimp only [paperBellmanCommStep]
      rw [hcomm0, mul_zero, zero_add, hnone1, one_mul, hbel,
        Finset.sum_eq_zero fun xObs _ ↦ by rw [hsome0 xObs, zero_mul], add_zero]
    · have hnone0 : sys.noiselessNoneProb π γ = 0 := by
        by_contra hnz
        have hposNone := lt_of_le_of_ne (sys.noiselessNoneProb_nonneg π γ) (Ne.symm hnz)
        have hpAfter : 0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy t.isLt
            (appendCommonInfo c none (fun _ ↦ 0)) := by
          rw [sys.probCommonBefore_succ_eq_after, sys.probCommonAfter_noiseless_none_zero]
          exact mul_pos hpos hposNone
        have hob := sys.obeysCommConstraints_of_probCommonBefore_pos cstr d.toJointStrategy hdComp
          t.isLt _ hpAfter
        have hsLt := (obeysCommConstraints_appendCommonInfo cstr c _ _ |>.mp hob).2.2
          commOr_const_zero
        change cs.1 < cstr.sMax at hsLt; omega
      have hsomeEq := sys.noiselessSomeProb_eq_prod_of_noiselessNoneProb_eq_zero π γ hnone0
      have hcomm1 : (∑ x : ∀ i : Bool, sys.State i,
          (if commOr (fun i ↦ γ i (x i)) = 1 then 1 else 0) *
            ((π false (x false)).toReal * (π true (x true)).toReal)) = 1 := by
        have h : (∑ x : ∀ i : Bool, sys.State i, sys.noiselessSomeProb π γ x) =
            ∑ x : ∀ i : Bool, sys.State i,
              (π false (x false)).toReal * (π true (x true)).toReal :=
          Finset.sum_congr rfl fun x _ ↦ hsomeEq x
        simp only [noiselessSomeProb_def] at h; exact h.trans (sys.sum_jointBelief_eq_one π)
      rw [sys.paperBellmanCommStep_one_presc]; dsimp only [paperBellmanCommStep]
      rw [hcomm1, mul_one, hnone0, zero_mul, add_zero]; simp_rw [hsomeEq]; exact le_rfl
    · exact Finset.inf'_le _ (Finset.mem_univ γ)
  · exact Finset.inf'_le _ (Finset.mem_univ (fun i ↦ d.ctrlPresc t i cPlus))

private lemma obeysCommConstraints_paperStrategy_of_horizon_le
    (cstr : CommConstraints) (ρ : ℝ) (hhor : T ≤ cstr.maxComms ∨ T ≤ cstr.sMax) :
    ∀ {k : ℕ} (hk : k ≤ T) (c : CommonInfoBefore sys.State k),
      0 < sys.probCommonBefore 0 le_rfl zero_le_one
        (sys.paperConstrainedCoordinatorStrategy cstr ρ).toJointStrategy hk c →
      ObeysCommConstraints cstr c
  | 0, _, c, _ => obeysCommConstraints_zero cstr c
  | k + 1, hk, cPlus, hpos => by
      let d := sys.paperConstrainedCoordinatorStrategy cstr ρ
      let t : Fin T := ⟨k, hk⟩
      let cPrev : CommonInfoBefore sys.State k := (Fin.init cPlus.1, Fin.init cPlus.2)
      let zt := cPlus.1 (Fin.last k); let mt := cPlus.2 (Fin.last k)
      have hcEq : appendCommonInfo cPrev zt mt = cPlus := Prod.ext
        (by rw [appendCommonInfo_fst]; exact Fin.snoc_init_self cPlus.1)
        (by rw [appendCommonInfo_snd]; exact Fin.snoc_init_self cPlus.2)
      have hpAfter : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
          (appendCommonInfo cPrev zt mt) := by
        rwa [hcEq, ← sys.probCommonBefore_succ_eq_after]
      have hpPrev := sys.probCommonBefore_init_pos 0 le_rfl zero_le_one d.toJointStrategy t cPlus
        (by rwa [← hcEq])
      have ih := obeysCommConstraints_paperStrategy_of_horizon_le cstr ρ hhor
        (Nat.le_of_lt t.isLt) cPrev hpPrev
      let π := fun i ↦ sys.coordBeliefBefore d i k (Nat.le_of_lt t.isLt) cPrev
      have hpresc : (fun i ↦ d.commPresc t i cPrev) =
          sys.paperConstrainedCommRule cstr ρ t π (commCounters cPrev) :=
        sys.commPresc_feedbackCoordinatorStrategy _ _ t cPrev
      have hcs1_le : (commCounters cPrev).1 ≤ k := fst_commCounters_le cPrev
      have hcs2_le : (commCounters cPrev).2 ≤ k := snd_commCounters_le cPrev
      obtain ⟨hb1, hb2⟩ := commCounters_bounds_of_obeys cstr ih
      rw [← hcEq, obeysCommConstraints_appendCommonInfo]
      rcases sys.pos_probCommonAfter_noiseless_cases d t cPrev zt mt hpAfter with
        ⟨_, _, hm0, hnp⟩ | ⟨xObs, _, hmeq, hm1, _⟩
      · refine ⟨ih, fun h1 ↦ absurd (hm0.symm.trans h1) (by decide), fun _ ↦ ?_⟩
        rcases hhor with hN | hsMax
        · by_cases hsMin : (commCounters cPrev).1 < cstr.sMin
          · exact lt_of_lt_of_le hsMin cstr.hsMinLe
          · have hnotForbid : ¬ (cstr.maxComms ≤ (commCounters cPrev).2 ∨
                (commCounters cPrev).1 < cstr.sMin) := by omega
            have hnotForce : ¬ (cstr.sMax ≤ (commCounters cPrev).1) := fun hforce ↦ by
              have h1 : (fun i ↦ d.commPresc t i cPrev) = fun _ _ ↦ 1 := by
                simp only [hpresc, paperConstrainedCommRule, hnotForbid, hforce, ↓reduceIte]
              rw [h1, sys.noiselessNoneProb_one_presc] at hnp; linarith
            omega
        · omega
      · refine ⟨ih, fun _ ↦ ?_, fun h0 ↦ absurd (h0.symm.trans hm1) (by decide)⟩
        have hnotForbid : ¬ (cstr.maxComms ≤ (commCounters cPrev).2 ∨
            (commCounters cPrev).1 < cstr.sMin) := fun hf ↦ by
          have h0 : (fun i ↦ d.commPresc t i cPrev) = fun _ _ ↦ 0 := by
            simp only [hpresc, paperConstrainedCommRule, hf, ↓reduceIte]
          have hm0 : mt = fun _ ↦ 0 := by
            rw [hmeq]; funext i; exact congr_fun (congr_fun h0 i) (xObs i)
          rw [hm0, commOr_const_zero] at hm1; exact absurd hm1 (by decide)
        omega

/-- Whenever $T \le N$ or $T \le s_{\max}$, `paperConstrainedCoordinatorStrategy` satisfies
`IsCommCompliantCoord`. -/
theorem isCommCompliantCoord_paperConstrainedCoordinatorStrategy
    (cstr : CommConstraints) (ρ : ℝ) (hhor : T ≤ cstr.maxComms ∨ T ≤ cstr.sMax) :
    sys.IsCommCompliantCoord cstr (sys.paperConstrainedCoordinatorStrategy cstr ρ) :=
  fun c hpos ↦ obeysCommConstraints_paperStrategy_of_horizon_le sys cstr ρ hhor le_rfl c hpos

/-- **Exactness and Global Optimality of Verbatim Constrained DP When $T \le N \lor T \le
s_{\max}$**: whenever either $N \ge T$ or $s_{\max} \ge T$, `paperConstrainedCoordinatorStrategy`
is compliant, attains `paperConstrainedDPValueBefore` at $(0, 0)$, and achieves expected cost at
most that of every compliant full-history joint strategy $\sigma$. -/
theorem paperConstrainedCoordinatorStrategy_optimal
    (cstr : CommConstraints) (ρ : ℝ) (hhor : T ≤ cstr.maxComms ∨ T ≤ cstr.sMax) :
    sys.IsCommCompliantCoord cstr (sys.paperConstrainedCoordinatorStrategy cstr ρ) ∧
      sys.noiselessCoordExpectedCost ρ (sys.paperConstrainedCoordinatorStrategy cstr ρ) =
        sys.paperConstrainedDPValueBefore cstr ρ 0 (Nat.zero_le T) sys.initDist (0, 0) ∧
      ∀ σ : JointStrategy sys.State sys.Action T,
        sys.IsCommCompliantJoint cstr σ →
        sys.noiselessExpectedTotalCost ρ
            (sys.paperConstrainedCoordinatorStrategy cstr ρ).toJointStrategy ≤
          sys.noiselessExpectedTotalCost ρ σ := by
  refine ⟨sys.isCommCompliantCoord_paperConstrainedCoordinatorStrategy cstr ρ hhor,
    sys.noiselessCoordExpectedCost_paperConstrainedCoordinatorStrategy cstr ρ, fun σ hσ ↦ ?_⟩
  have heq : sys.noiselessExpectedTotalCost ρ
      (sys.paperConstrainedCoordinatorStrategy cstr ρ).toJointStrategy =
      sys.noiselessCoordExpectedCost ρ (sys.paperConstrainedCoordinatorStrategy cstr ρ) := by
    rw [noiselessCoordExpectedCost_def, CoordinatorStrategy.toJointStrategy_def]
  rw [heq, sys.noiselessCoordExpectedCost_paperConstrainedCoordinatorStrategy]
  exact sys.paperConstrainedDPValueBefore_le_noiselessExpectedTotalCost cstr ρ σ hσ

end TwoAgentCommMDP

end Papers.arxiv_2104_10923
