module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, "Optimal communication and control
   strategies in a multi-agent MDP problem", arXiv:2104.10923 (v1),
   https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_10923.Model

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Independence Property Given Common Information

This module formalizes Lemma 1 (`` in `Prelim_results.tex` and Appendix A
`` in `AN_Appendix.tex`) together with its erasure-channel generalization
(Section 5 `Coordinator.tex` line 177 and Appendix D.1 `` in
`AN_App_erasure.tex`) of Sudhakara, Kartik, Jain, and Nayyar (`arXiv:2104.10923v1`).

For any erasure probability $p_e \in [0, 1]$ (including the noiseless case $p_e = 0$) and any
choice of full-history strategies $\sigma = ((f^1, g^1), (f^2, g^2))$, at every stage $t$:
1. Before communication, the joint conditional distribution of $(X_{1:t}, U_{1:t-1})$ given common
   information $C_t = c_t$ (with positive probability $P(C_t = c_t) > 0$) factorizes as the product
   of the two agents' marginal conditional distributions:
   $$P(x_{1:t}, u_{1:t-1} \mid c_t) = \prod_{i \in \{1, 2\}} P(x^i_{1:t}, u^i_{1:t-1} \mid c_t).$$
2. After communication and control, the joint conditional distribution of $(X_{1:t}, U_{1:t})$
   given $C_{t^+} = c_{t^+}$ (with $P(C_{t^+} = c_{t^+}) > 0$) factorizes as:
   $$P(x_{1:t}, u_{1:t} \mid c_{t^+}) =
     \prod_{i \in \{1, 2\}} P(x^i_{1:t}, u^i_{1:t} \mid c_{t^+}).$$
3. Furthermore, each agent's conditional local-history distribution
   $P(x^i_{1:t}, u^i_{1:t-1} \mid c_t)$ depends **only** on agent $i$'s own strategy $(f^i, g^i)$
   and not on agent $-i$'s strategy (whenever $c_t$ has positive probability under both strategy
   profiles).

## Main declarations

- `Papers.arxiv_2104_10923.TwoAgentCommMDP.probBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.probCommonBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condProbBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condMarginalBefore`: joint, common-information, and
  conditional probabilities before communication.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.probAfter`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.probCommonAfter`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condProbAfter`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condMarginalAfter`: joint, common-information, and
  conditional probabilities after communication and control.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.localWeightBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.localWeightAfter`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.probBefore_eq_mul_weights`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.probAfter_eq_mul_weights`: exact product
  decomposition of unnormalized trajectory probabilities into strategy-isolated single-agent path
  weights.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.condProbBefore_eq_mul`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condProbAfter_eq_mul`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condMarginalBefore_eq_of_eq_self`: conditional
  independence and strategy-independence given common information.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.noiseless_condProbBefore_eq_mul`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.noiseless_condProbAfter_eq_mul`: noiseless
  specializations ($p_e = 0$).

## Source correspondence

- `Prelim_results.tex`:
  - Lemma 1 (``, equations `` and ``, and
    strategy-independence claim on line 22).
- `AN_Appendix.tex`:
  - Section A (``, lines 1–152).
- `Coordinator.tex` (line 177) and `AN_App_erasure.tex`:
  - Section D.1 (``, lines 13–195).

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

/-- Real joint probability $P(X_{1:k+1} = x_{1:k+1}, U_{1:k} = u_{1:k}, C_{k+1} = c)$ before
communication at 0-indexed step $k \le T$. -/
noncomputable def probBefore (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (h : ∀ i : Bool, LocalHistBefore sys.State sys.Action i k)
    (c : CommonInfoBefore sys.State k) : ℝ :=
  (sys.rolloutBefore pe hpe0 hpe1 σ k hk (h, c)).toReal

/-- Unfolding formula for `probBefore`. -/
lemma probBefore_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (h : ∀ i : Bool, LocalHistBefore sys.State sys.Action i k)
    (c : CommonInfoBefore sys.State k) :
    sys.probBefore pe hpe0 hpe1 σ hk h c =
      (sys.rolloutBefore pe hpe0 hpe1 σ k hk (h, c)).toReal := rfl

/-- Marginal probability $P(C_{k+1} = c)$ of common information $c$ before communication at
0-indexed step $k \le T$. -/
noncomputable def probCommonBefore (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (c : CommonInfoBefore sys.State k) : ℝ :=
  ∑ h : ∀ i : Bool, LocalHistBefore sys.State sys.Action i k,
    sys.probBefore pe hpe0 hpe1 σ hk h c

/-- Unfolding formula for `probCommonBefore`. -/
lemma probCommonBefore_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (c : CommonInfoBefore sys.State k) :
    sys.probCommonBefore pe hpe0 hpe1 σ hk c =
      ∑ h : ∀ i : Bool, LocalHistBefore sys.State sys.Action i k,
        sys.probBefore pe hpe0 hpe1 σ hk h c := rfl

/-- Agent $i$'s marginal joint probability $P(X^i_{1:k+1} = x^i_{1:k+1}, U^i_{1:k} = u^i_{1:k},
C_{k+1} = c)$ before communication at step $k \le T$. -/
noncomputable def probAgentBefore (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (i : Bool) (hi : LocalHistBefore sys.State sys.Action i k)
    (c : CommonInfoBefore sys.State k) : ℝ :=
  ∑ hj : LocalHistBefore sys.State sys.Action (!i) k,
    sys.probBefore pe hpe0 hpe1 σ hk
      (fun b ↦ if hb : b = i then hb ▸ hi else (Bool.eq_not_iff.mpr hb) ▸ hj) c

/-- Conditional joint probability $P(x_{1:k+1}, u_{1:k} \mid c)$ before communication at step
$k \le T$. -/
noncomputable def condProbBefore (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (h : ∀ i : Bool, LocalHistBefore sys.State sys.Action i k)
    (c : CommonInfoBefore sys.State k) : ℝ :=
  sys.probBefore pe hpe0 hpe1 σ hk h c / sys.probCommonBefore pe hpe0 hpe1 σ hk c

/-- Agent $i$'s conditional marginal probability $P(x^i_{1:k+1}, u^i_{1:k} \mid c)$ before
communication at step $k \le T$. -/
noncomputable def condMarginalBefore (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (i : Bool) (hi : LocalHistBefore sys.State sys.Action i k)
    (c : CommonInfoBefore sys.State k) : ℝ :=
  sys.probAgentBefore pe hpe0 hpe1 σ hk i hi c / sys.probCommonBefore pe hpe0 hpe1 σ hk c

/-- Real joint probability $P(X_{1:t+1} = x_{1:t+1}, U_{1:t+1} = u_{1:t+1}, C_{(t+1)^+} = c^+)$
after communication and control at stage $t \in \mathrm{Fin}\,T$. -/
noncomputable def probAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) : ℝ :=
  (sys.rolloutAfter pe hpe0 hpe1 σ t (h, cPlus)).toReal

/-- Unfolding formula for `probAfter`. -/
lemma probAfter_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probAfter pe hpe0 hpe1 σ t h cPlus =
      (sys.rolloutAfter pe hpe0 hpe1 σ t (h, cPlus)).toReal := rfl

/-- Marginal probability $P(C_{(t+1)^+} = c^+)$ of post-communication common information $c^+$ at
stage $t \in \mathrm{Fin}\,T$. -/
noncomputable def probCommonAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (cPlus : CommonInfoAfter sys.State t.1) : ℝ :=
  ∑ h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1,
    sys.probAfter pe hpe0 hpe1 σ t h cPlus

/-- Unfolding formula for `probCommonAfter`. -/
lemma probCommonAfter_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probCommonAfter pe hpe0 hpe1 σ t cPlus =
      ∑ h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1,
        sys.probAfter pe hpe0 hpe1 σ t h cPlus := rfl

/-- Agent $i$'s marginal joint probability $P(X^i_{1:t+1}, U^i_{1:t+1}, C_{(t+1)^+} = c^+)$ after
communication and control at stage $t \in \mathrm{Fin}\,T$. -/
noncomputable def probAgentAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hi : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) : ℝ :=
  ∑ hj : LocalHistAfter sys.State sys.Action (!i) t.1,
    sys.probAfter pe hpe0 hpe1 σ t
      (fun b ↦ if hb : b = i then hb ▸ hi else (Bool.eq_not_iff.mpr hb) ▸ hj) cPlus

/-- Conditional joint probability $P(x_{1:t+1}, u_{1:t+1} \mid c^+)$ after communication and
control at stage $t \in \mathrm{Fin}\,T$. -/
noncomputable def condProbAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) : ℝ :=
  sys.probAfter pe hpe0 hpe1 σ t h cPlus / sys.probCommonAfter pe hpe0 hpe1 σ t cPlus

/-- Agent $i$'s conditional marginal probability $P(x^i_{1:t+1}, u^i_{1:t+1} \mid c^+)$ after
communication and control at stage $t \in \mathrm{Fin}\,T$. -/
noncomputable def condMarginalAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hi : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) : ℝ :=
  sys.probAgentAfter pe hpe0 hpe1 σ t i hi cPlus / sys.probCommonAfter pe hpe0 hpe1 σ t cPlus

/-- Channel scalar factor at a single step $(z, m)$:
- if `z = none`: $p_e$ when `commOr m = 1`, and $1$ when `commOr m = 0`;
- if `z = some xObs`: $1 - p_e$ when `commOr m = 1`, and $0$ when `commOr m = 0`. -/
def channelStepScalar {X : Bool → Type u} (pe : ℝ) (z : CommMsg X) (m : Bool → CommAct) : ℝ :=
  match z with
  | none => if commOr m = 1 then pe else 1
  | some _ => if commOr m = 1 then 1 - pe else 0

/-- Single-agent message consistency indicator at step $(z, x^i)$: equals $1$ if `z = none`, and
$\mathbf{1}_{\{x^i = x_{\mathrm{obs}}^i\}}$ if `z = some xObs`. -/
noncomputable def msgLocalMatch {X : Bool → Type u} (i : Bool) (z : CommMsg X) (xi : X i) : ℝ :=
  match z with
  | none => 1
  | some xObs =>
      let d := Classical.decEq (X i)
      @ite ℝ (xi = xObs i) (d xi (xObs i)) 1 0

/-- Key factorization of the channel transition probability into a common scalar factor and the
product of the two agents' local consistency indicators. -/
lemma toReal_channelPMF_eq_mul_msgLocalMatch (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (x : ∀ i : Bool, sys.State i) (m : Bool → CommAct) (z : CommMsg sys.State) :
    (channelPMF pe hpe0 hpe1 x m z).toReal =
      channelStepScalar pe z m *
        msgLocalMatch false z (x false) * msgLocalMatch true z (x true) := by
  classical
  cases z with
  | none =>
      simp [channelStepScalar, msgLocalMatch]
  | some xObs =>
      rw [toReal_channelPMF_some]
      by_cases hm : commOr m = 1
      · by_cases hx : xObs = x
        · subst hx
          simp [channelStepScalar, msgLocalMatch, hm]
        · have hnot : ¬(x false = xObs false ∧ x true = xObs true) := by
            intro ⟨h0, h1⟩
            apply hx
            ext b
            cases b
            · exact h0.symm
            · exact h1.symm
          by_cases h0 : x false = xObs false
          · have h1 : x true ≠ xObs true := fun h1 ↦ hnot ⟨h0, h1⟩
            simp [channelStepScalar, msgLocalMatch, hm, hx, h0, h1]
          · simp [channelStepScalar, msgLocalMatch, hm, hx, h0]
      · simp [channelStepScalar, msgLocalMatch, hm]

/-- Product of `channelStepScalar` along a common-information prefix $c \in C_{k+1}$. -/
def channelTraceWeight {X : Bool → Type u} (pe : ℝ) :
    ∀ {k : ℕ}, CommonInfoBefore X k → ℝ
  | 0, _ => 1
  | _ + 1, c =>
      channelTraceWeight pe (Fin.init c.1, Fin.init c.2) *
        channelStepScalar pe (c.1 (Fin.last _)) (c.2 (Fin.last _))

@[simp]
lemma channelTraceWeight_zero {X : Bool → Type u} (pe : ℝ) (c : CommonInfoBefore X 0) :
    channelTraceWeight pe c = 1 :=
  rfl

lemma channelTraceWeight_succ {X : Bool → Type u} (pe : ℝ) {k : ℕ}
    (c : CommonInfoBefore X (k + 1)) :
    channelTraceWeight pe c =
      channelTraceWeight pe (Fin.init c.1, Fin.init c.2) *
        channelStepScalar pe (c.1 (Fin.last k)) (c.2 (Fin.last k)) :=
  rfl

/-- Single-agent unnormalized path weight before communication at step $k \le T$, depending ONLY on
agent $i$'s own strategy $\sigma_i$ and local dynamics. -/
noncomputable def localWeightBefore (i : Bool) (σi : AgentStrategy sys.State sys.Action T i) :
    ∀ {k : ℕ}, k ≤ T →
      LocalHistBefore sys.State sys.Action i k → CommonInfoBefore sys.State k → ℝ
  | 0, _, hi, _ => (sys.initDist i (hi.1 0)).toReal
  | k + 1, hk, hi, c =>
      let d := Classical.decEq (sys.Action i)
      let hk' : k < T := hk
      let hiPrev : LocalHistBefore sys.State sys.Action i k := (Fin.init hi.1, Fin.init hi.2)
      let cPrev : CommonInfoBefore sys.State k := (Fin.init c.1, Fin.init c.2)
      let zk : CommMsg sys.State := c.1 (Fin.last k)
      let mk : Bool → CommAct := c.2 (Fin.last k)
      let xk : sys.State i := hiPrev.1 (Fin.last k)
      let uk : sys.Action i := hi.2 (Fin.last k)
      let xNext : sys.State i := hi.1 (Fin.last (k + 1))
      localWeightBefore i σi (Nat.le_of_lt hk') hiPrev cPrev *
        (if mk i = σi.comm ⟨k, hk'⟩ (hiPrev, cPrev) then 1 else 0) *
        msgLocalMatch i zk xk *
        @ite ℝ (uk = σi.ctrl ⟨k, hk'⟩ (hiPrev, c)) (d uk (σi.ctrl ⟨k, hk'⟩ (hiPrev, c))) 1 0 *
        (sys.localKernel i ⟨k, hk'⟩ xk uk xNext).toReal

/-- Single-agent unnormalized path weight after communication and control at stage
$t \in \mathrm{Fin}\,T$, depending ONLY on agent $i$'s own strategy $\sigma_i$ and local
dynamics. -/
noncomputable def localWeightAfter (i : Bool) (σi : AgentStrategy sys.State sys.Action T i)
    (t : Fin T) (hi : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) : ℝ :=
  let d := Classical.decEq (sys.Action i)
  let hiPrev : LocalHistBefore sys.State sys.Action i t.1 := (hi.1, Fin.init hi.2)
  let cPrev : CommonInfoBefore sys.State t.1 := (Fin.init cPlus.1, Fin.init cPlus.2)
  let zt : CommMsg sys.State := cPlus.1 (Fin.last t.1)
  let mt : Bool → CommAct := cPlus.2 (Fin.last t.1)
  let xt : sys.State i := hi.1 (Fin.last t.1)
  let ut : sys.Action i := hi.2 (Fin.last t.1)
  sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hiPrev cPrev *
    (if mt i = σi.comm t (hiPrev, cPrev) then 1 else 0) *
    msgLocalMatch i zt xt *
    @ite ℝ (ut = σi.ctrl t (hiPrev, cPlus)) (d ut (σi.ctrl t (hiPrev, cPlus))) 1 0

private lemma toReal_prodPMF_bool {α : Bool → Type u} [∀ i, Fintype (α i)]
    (P : ∀ i : Bool, PMF (α i)) (x : ∀ i : Bool, α i) :
    (prodPMF P x).toReal = (P false (x false)).toReal * (P true (x true)).toReal := by
  rw [toReal_prodPMF_apply, Fintype.prod_bool]
  exact mul_comm _ _

private lemma bool_fun_ite_eq {α : Bool → Type*} [∀ b, DecidableEq (α b)]
    (f g : ∀ b : Bool, α b) :
    (if f = g then (1 : ℝ) else 0) =
      (if f false = g false then 1 else 0) * (if f true = g true then 1 else 0) := by
  by_cases h0 : f false = g false <;> by_cases h1 : f true = g true
  · have hall : f = g := by
      ext b
      cases b
      · exact h0
      · exact h1
    simp [hall]
  · have hne : f ≠ g := fun heq ↦ h1 (congr_fun heq true)
    simp [h0, h1, hne]
  · have hne : f ≠ g := fun heq ↦ h0 (congr_fun heq false)
    simp [h0, h1, hne]
  · have hne : f ≠ g := fun heq ↦ h0 (congr_fun heq false)
    simp [h0, h1, hne]

private lemma probBefore_zero_eq_mul_weights (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T)
    (h : ∀ i : Bool, LocalHistBefore sys.State sys.Action i 0)
    (c : CommonInfoBefore sys.State 0) :
    sys.probBefore pe hpe0 hpe1 σ (Nat.zero_le T) h c =
      channelTraceWeight pe c *
        sys.localWeightBefore false (σ false) (Nat.zero_le T) (h false) c *
        sys.localWeightBefore true (σ true) (Nat.zero_le T) (h true) c := by
  classical
  have hc : c = (Fin.elim0, Fin.elim0) := by
    refine Prod.ext ?_ ?_ <;> (ext x; exact Fin.elim0 x)
  have hh : h = fun i ↦ (fun _ ↦ (h i).1 0, Fin.elim0) := by
    ext i : 1
    refine Prod.ext ?_ ?_
    · ext j
      fin_cases j
      rfl
    · ext j
      exact Fin.elim0 j
  have hinitENN :
      sys.rolloutBefore pe hpe0 hpe1 σ 0 (Nat.zero_le T) (h, c) =
        sys.initJointPMF (fun i ↦ (h i).1 0) := by
    rw [rolloutBefore_zero, initTrajBefore_def, PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single (fun i ↦ (h i).1 0)]
    · split_ifs with heq
      · rfl
      · exfalso
        exact heq (Prod.ext hh hc)
    · intro x₀ _ hx₀
      split_ifs with heq
      · exfalso
        apply hx₀
        ext i
        have hi := congr_fun (Prod.mk.inj heq).1 i
        exact (congr_fun (Prod.mk.inj hi).1 0).symm
      · rfl
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  rw [probBefore, hinitENN, initJointPMF_def, toReal_prodPMF_bool]
  simp [channelTraceWeight, localWeightBefore]

private lemma probAfter_eq_mul_weights_of_before (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (ih : ∀ (h₀ : ∀ i : Bool, LocalHistBefore sys.State sys.Action i t.1)
        (c₀ : CommonInfoBefore sys.State t.1),
      sys.probBefore pe hpe0 hpe1 σ (Nat.le_of_lt t.isLt) h₀ c₀ =
        channelTraceWeight pe c₀ *
          sys.localWeightBefore false (σ false) (Nat.le_of_lt t.isLt) (h₀ false) c₀ *
          sys.localWeightBefore true (σ true) (Nat.le_of_lt t.isLt) (h₀ true) c₀)
    (h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probAfter pe hpe0 hpe1 σ t h cPlus =
      channelTraceWeight pe cPlus *
        sys.localWeightAfter false (σ false) t (h false) cPlus *
        sys.localWeightAfter true (σ true) t (h true) cPlus := by
  classical
  let hPrev : ∀ i : Bool, LocalHistBefore sys.State sys.Action i t.1 :=
    fun i ↦ ((h i).1, Fin.init (h i).2)
  let cPrev : CommonInfoBefore sys.State t.1 := (Fin.init cPlus.1, Fin.init cPlus.2)
  let τPrev : TrajBefore sys.State sys.Action t.1 := (hPrev, cPrev)
  let zt : CommMsg sys.State := cPlus.1 (Fin.last t.1)
  let mt : Bool → CommAct := cPlus.2 (Fin.last t.1)
  let ut : ∀ i : Bool, sys.Action i := fun i ↦ (h i).2 (Fin.last t.1)
  rw [probAfter, rolloutAfter_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun τ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul]
  have hsingle :
      (∑ τ : TrajBefore sys.State sys.Action t.1,
          (sys.rolloutBefore pe hpe0 hpe1 σ t.1 (Nat.le_of_lt t.isLt) τ).toReal *
            (sys.stepCommCtrl pe hpe0 hpe1 σ t τ (h, cPlus)).toReal) =
        (sys.rolloutBefore pe hpe0 hpe1 σ t.1 (Nat.le_of_lt t.isLt) τPrev).toReal *
          (sys.stepCommCtrl pe hpe0 hpe1 σ t τPrev (h, cPlus)).toReal := by
    refine Finset.sum_eq_single τPrev (fun τ _ hne ↦ ?_)
      (fun habs ↦ absurd (Finset.mem_univ _) habs)
    suffices sys.stepCommCtrl pe hpe0 hpe1 σ t τ (h, cPlus) = 0 by simp [this]
    rw [stepCommCtrl_def, PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    split_ifs with heq
    · exfalso
      apply hne
      have hcEq := (Prod.mk.inj heq).2
      have hhEq := (Prod.mk.inj heq).1
      have hc1 : τ.2.1 = cPrev.1 := by
        have := congr_arg Fin.init (Prod.mk.inj hcEq).1
        simpa [appendCommonInfo_fst, cPrev] using this.symm
      have hc2 : τ.2.2 = cPrev.2 := by
        have := congr_arg Fin.init (Prod.mk.inj hcEq).2
        simpa [appendCommonInfo_snd, cPrev] using this.symm
      have hτ2 : τ.2 = cPrev := Prod.ext hc1 hc2
      have hτ1 : τ.1 = hPrev := by
        ext i : 1
        have hi := congr_fun hhEq i
        refine Prod.ext ?_ ?_
        · exact (Prod.mk.inj hi).1.symm
        · have h2 := congr_arg Fin.init (Prod.mk.inj hi).2
          simpa [hPrev] using h2.symm
      exact Prod.ext hτ1 hτ2
    · rfl
  rw [hsingle]
  have hprevProb :
      (sys.rolloutBefore pe hpe0 hpe1 σ t.1 (Nat.le_of_lt t.isLt) τPrev).toReal =
        channelTraceWeight pe cPrev *
          sys.localWeightBefore false (σ false) (Nat.le_of_lt t.isLt) (hPrev false) cPrev *
          sys.localWeightBefore true (σ true) (Nat.le_of_lt t.isLt) (hPrev true) cPrev :=
    ih hPrev cPrev
  rw [hprevProb]
  let mChosen : Bool → CommAct := fun j ↦ (σ j).comm t (hPrev j, cPrev)
  let uChosen : ∀ i : Bool, sys.Action i := fun i ↦ (σ i).ctrl t (hPrev i, cPlus)
  have hstepENN :
      sys.stepCommCtrl pe hpe0 hpe1 σ t τPrev (h, cPlus) =
        if mt = mChosen ∧ ut = uChosen then
          channelPMF pe hpe0 hpe1 (TrajBefore.currJointState τPrev) mChosen zt
        else 0 := by
    rw [stepCommCtrl_def, PMF.map_apply, tsum_fintype, Finset.sum_eq_single zt]
    · have hiff :
          (h, cPlus) =
            (fun i ↦ ((τPrev.1 i).1,
              Fin.snoc (τPrev.1 i).2
                ((σ i).ctrl t (τPrev.1 i, appendCommonInfo τPrev.2 zt mChosen))),
              appendCommonInfo τPrev.2 zt mChosen) ↔
            (mt = mChosen ∧ ut = uChosen) := by
        constructor
        · intro hpair
          have hcEq := (Prod.mk.inj hpair).2
          have hhEq := (Prod.mk.inj hpair).1
          have hmEq : mt = mChosen := by
            have := congr_fun (Prod.mk.inj hcEq).2 (Fin.last t.1)
            rw [Fin.snoc_last] at this
            exact this
          have hcPlusEq : appendCommonInfo τPrev.2 zt mChosen = cPlus := hcEq.symm
          have huEq : ut = uChosen := by
            ext i
            have hi := congr_fun (Prod.mk.inj (congr_fun hhEq i)).2 (Fin.last t.1)
            rw [Fin.snoc_last] at hi
            exact hi.trans (congr_arg (fun c' ↦ (σ i).ctrl t (hPrev i, c')) hcPlusEq)
          exact ⟨hmEq, huEq⟩
        · rintro ⟨hmEq, huEq⟩
          have hcPlusEq : cPlus = appendCommonInfo cPrev zt mChosen := by
            refine Prod.ext ?_ ?_
            · exact (Fin.snoc_init_self cPlus.1).symm
            · rw [← hmEq]
              exact (Fin.snoc_init_self cPlus.2).symm
          have hhEq :
              h = fun i ↦ ((hPrev i).1,
                Fin.snoc (hPrev i).2
                  ((σ i).ctrl t (hPrev i, appendCommonInfo cPrev zt mChosen))) := by
            ext i : 1
            refine Prod.ext rfl ?_
            rw [← hcPlusEq]
            change (h i).2 = Fin.snoc (Fin.init (h i).2) (uChosen i)
            have hui : uChosen i = (h i).2 (Fin.last t.1) := (congr_fun huEq i).symm
            rw [hui, Fin.snoc_init_self]
          exact Prod.ext hhEq hcPlusEq
      split_ifs
      · rfl
      · exfalso
        tauto
      · exfalso
        tauto
      · rfl
    · intro z _ hzne
      split_ifs with heq
      · exfalso
        apply hzne
        have hc1 := congr_fun (Prod.mk.inj (Prod.mk.inj heq).2).1 (Fin.last t.1)
        simpa [appendCommonInfo_fst, zt] using hc1.symm
      · rfl
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  have hstep :
      (sys.stepCommCtrl pe hpe0 hpe1 σ t τPrev (h, cPlus)).toReal =
        (if mt = mChosen then 1 else 0) *
          (if ut = uChosen then 1 else 0) *
          (channelPMF pe hpe0 hpe1 (TrajBefore.currJointState τPrev) mChosen zt).toReal := by
    rw [hstepENN]
    by_cases hmEq : mt = mChosen <;> by_cases huEq : ut = uChosen <;>
      simp [hmEq, huEq]
  rw [hstep]
  have hmSplit := bool_fun_ite_eq mt mChosen
  have huSplit := bool_fun_ite_eq ut uChosen
  have hl0 : sys.localWeightAfter false (σ false) t (h false) cPlus =
      sys.localWeightBefore false (σ false) (Nat.le_of_lt t.isLt) (hPrev false) cPrev *
        (if mt false = mChosen false then 1 else 0) *
        msgLocalMatch false zt ((h false).1 (Fin.last t.1)) *
        (if ut false = uChosen false then 1 else 0) := by
    unfold localWeightAfter
    congr 1
  have hl1 : sys.localWeightAfter true (σ true) t (h true) cPlus =
      sys.localWeightBefore true (σ true) (Nat.le_of_lt t.isLt) (hPrev true) cPrev *
        (if mt true = mChosen true then 1 else 0) *
        msgLocalMatch true zt ((h true).1 (Fin.last t.1)) *
        (if ut true = uChosen true then 1 else 0) := by
    unfold localWeightAfter
    congr 1
  by_cases hmEq : mt = mChosen
  · have hchan :
        (channelPMF pe hpe0 hpe1 (TrajBefore.currJointState τPrev) mChosen zt).toReal =
          channelStepScalar pe zt mt *
            msgLocalMatch false zt ((h false).1 (Fin.last t.1)) *
            msgLocalMatch true zt ((h true).1 (Fin.last t.1)) := by
      rw [← hmEq, sys.toReal_channelPMF_eq_mul_msgLocalMatch]
      rfl
    have hctw : channelTraceWeight pe cPlus =
        channelTraceWeight pe cPrev * channelStepScalar pe zt mt := rfl
    rw [hchan, hmSplit, huSplit, hctw, hl0, hl1]
    ring
  · have hzero :
        (if mt false = mChosen false then (1 : ℝ) else 0) *
          (if mt true = mChosen true then 1 else 0) = 0 := by
      rw [← hmSplit]
      simp [hmEq]
    rw [hmSplit, hzero, hl0, hl1]
    calc
      channelTraceWeight pe cPrev *
          sys.localWeightBefore false (σ false) (Nat.le_of_lt t.isLt) (hPrev false) cPrev *
          sys.localWeightBefore true (σ true) (Nat.le_of_lt t.isLt) (hPrev true) cPrev *
          (0 * (if ut = uChosen then 1 else 0) *
            (channelPMF pe hpe0 hpe1 (TrajBefore.currJointState τPrev) mChosen zt).toReal)
        = 0 := by ring
      _ = ((if mt false = mChosen false then (1 : ℝ) else 0) *
            (if mt true = mChosen true then 1 else 0)) *
          (channelTraceWeight pe cPlus *
            sys.localWeightBefore false (σ false) (Nat.le_of_lt t.isLt) (hPrev false) cPrev *
            msgLocalMatch false zt ((h false).1 (Fin.last t.1)) *
            (if ut false = uChosen false then 1 else 0) *
            sys.localWeightBefore true (σ true) (Nat.le_of_lt t.isLt) (hPrev true) cPrev *
            msgLocalMatch true zt ((h true).1 (Fin.last t.1)) *
            (if ut true = uChosen true then 1 else 0)) := by
          rw [hzero, zero_mul]
      _ = channelTraceWeight pe cPlus *
          (sys.localWeightBefore false (σ false) (Nat.le_of_lt t.isLt) (hPrev false) cPrev *
            (if mt false = mChosen false then 1 else 0) *
            msgLocalMatch false zt ((h false).1 (Fin.last t.1)) *
            (if ut false = uChosen false then 1 else 0)) *
          (sys.localWeightBefore true (σ true) (Nat.le_of_lt t.isLt) (hPrev true) cPrev *
            (if mt true = mChosen true then 1 else 0) *
            msgLocalMatch true zt ((h true).1 (Fin.last t.1)) *
            (if ut true = uChosen true then 1 else 0)) := by ring

private lemma probBefore_succ_eq_mul_weights_of_after (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (ihAfter : ∀ (h₀ : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1)
        (cPlus : CommonInfoAfter sys.State t.1),
      sys.probAfter pe hpe0 hpe1 σ t h₀ cPlus =
        channelTraceWeight pe cPlus *
          sys.localWeightAfter false (σ false) t (h₀ false) cPlus *
          sys.localWeightAfter true (σ true) t (h₀ true) cPlus)
    (h : ∀ i : Bool, LocalHistBefore sys.State sys.Action i (t.1 + 1))
    (c : CommonInfoBefore sys.State (t.1 + 1)) :
    sys.probBefore pe hpe0 hpe1 σ t.isLt h c =
      channelTraceWeight pe c *
        sys.localWeightBefore false (σ false) t.isLt (h false) c *
        sys.localWeightBefore true (σ true) t.isLt (h true) c := by
  classical
  let hPrev : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1 :=
    fun i ↦ (Fin.init (h i).1, (h i).2)
  let τPrev : TrajAfter sys.State sys.Action t.1 := (hPrev, c)
  let xNext : ∀ i : Bool, sys.State i := fun i ↦ (h i).1 (Fin.last (t.1 + 1))
  rw [probBefore, rolloutBefore_succ, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun τ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul]
  have hsingle :
      (∑ τ : TrajAfter sys.State sys.Action t.1,
          (sys.rolloutAfter pe hpe0 hpe1 σ t τ).toReal *
            (sys.stepPlant t τ (h, c)).toReal) =
        (sys.rolloutAfter pe hpe0 hpe1 σ t τPrev).toReal *
          (sys.stepPlant t τPrev (h, c)).toReal := by
    refine Finset.sum_eq_single τPrev (fun τ _ hne ↦ ?_)
      (fun habs ↦ absurd (Finset.mem_univ _) habs)
    suffices sys.stepPlant t τ (h, c) = 0 by simp [this]
    rw [stepPlant_def, PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun x' _ ↦ ?_
    split_ifs with heq
    · exfalso
      apply hne
      have hcEq : τ.2 = c := (Prod.mk.inj heq).2.symm
      have hhEq := (Prod.mk.inj heq).1
      have hτ1 : τ.1 = hPrev := by
        ext i : 1
        have hi := congr_fun hhEq i
        refine Prod.ext ?_ ?_
        · have h1 := congr_arg Fin.init (Prod.mk.inj hi).1
          simpa [hPrev] using h1.symm
        · exact (Prod.mk.inj hi).2.symm
      exact Prod.ext hτ1 hcEq
    · rfl
  rw [hsingle]
  have hprev :
      (sys.rolloutAfter pe hpe0 hpe1 σ t τPrev).toReal =
        channelTraceWeight pe c *
          sys.localWeightAfter false (σ false) t (hPrev false) c *
          sys.localWeightAfter true (σ true) t (hPrev true) c :=
    ihAfter hPrev c
  have hplantENN :
      sys.stepPlant t τPrev (h, c) =
        sys.jointStepPMF t (TrajAfter.currJointState τPrev)
          (TrajAfter.currJointAction τPrev) xNext := by
    rw [stepPlant_def, PMF.map_apply, tsum_fintype, Finset.sum_eq_single xNext]
    · split_ifs with hpair
      · rfl
      · exfalso
        apply hpair
        refine Prod.ext ?_ rfl
        ext i : 1
        refine Prod.ext ?_ rfl
        exact (Fin.snoc_init_self (h i).1).symm
    · intro x' _ hne
      split_ifs with heq
      · exfalso
        apply hne
        ext i
        have hi := congr_fun (Prod.mk.inj (congr_fun (Prod.mk.inj heq).1 i)).1 (Fin.last (t.1 + 1))
        simpa [xNext] using hi.symm
      · rfl
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  have hplant :
      (sys.stepPlant t τPrev (h, c)).toReal =
        (sys.localKernel false t ((hPrev false).1 (Fin.last t.1))
            ((hPrev false).2 (Fin.last t.1)) (xNext false)).toReal *
          (sys.localKernel true t ((hPrev true).1 (Fin.last t.1))
            ((hPrev true).2 (Fin.last t.1)) (xNext true)).toReal := by
    rw [hplantENN, jointStepPMF_def, toReal_prodPMF_bool]
    rfl
  rw [hprev, hplant]
  have hl0 :
      sys.localWeightBefore false (σ false) t.isLt (h false) c =
        sys.localWeightAfter false (σ false) t (hPrev false) c *
          (sys.localKernel false t ((hPrev false).1 (Fin.last t.1))
            ((hPrev false).2 (Fin.last t.1)) (xNext false)).toReal := by
    unfold localWeightBefore localWeightAfter
    rfl
  have hl1 :
      sys.localWeightBefore true (σ true) t.isLt (h true) c =
        sys.localWeightAfter true (σ true) t (hPrev true) c *
          (sys.localKernel true t ((hPrev true).1 (Fin.last t.1))
            ((hPrev true).2 (Fin.last t.1)) (xNext true)).toReal := by
    unfold localWeightBefore localWeightAfter
    rfl
  rw [hl0, hl1]
  ring

/-- **Exact Path-Weight Factorization Before Communication**: For every stage $k \le T$, the joint
probability $P(x_{1:k+1}, u_{1:k}, c)$ factors into `channelTraceWeight pe c` times the product of
the two agents' strategy-isolated local weights `localWeightBefore`. -/
theorem probBefore_eq_mul_weights (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) :
    ∀ {k : ℕ} (hk : k ≤ T)
      (h : ∀ i : Bool, LocalHistBefore sys.State sys.Action i k)
      (c : CommonInfoBefore sys.State k),
      sys.probBefore pe hpe0 hpe1 σ hk h c =
        channelTraceWeight pe c *
          sys.localWeightBefore false (σ false) hk (h false) c *
          sys.localWeightBefore true (σ true) hk (h true) c
  | 0, _, h, c => sys.probBefore_zero_eq_mul_weights pe hpe0 hpe1 σ h c
  | k + 1, hk, h, c =>
      sys.probBefore_succ_eq_mul_weights_of_after pe hpe0 hpe1 σ ⟨k, hk⟩
        (sys.probAfter_eq_mul_weights_of_before pe hpe0 hpe1 σ ⟨k, hk⟩
          (fun h₀ c₀ ↦ probBefore_eq_mul_weights pe hpe0 hpe1 σ (Nat.le_of_lt hk) h₀ c₀))
        h c

/-- **Exact Path-Weight Factorization After Communication and Control**: For every stage
$t \in \mathrm{Fin}\,T$, the joint probability $P(x_{1:t+1}, u_{1:t+1}, c^+)$ factors into
`channelTraceWeight pe cPlus` times the product of the two agents' strategy-isolated local weights
`localWeightAfter`. -/
theorem probAfter_eq_mul_weights (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probAfter pe hpe0 hpe1 σ t h cPlus =
      channelTraceWeight pe cPlus *
        sys.localWeightAfter false (σ false) t (h false) cPlus *
        sys.localWeightAfter true (σ true) t (h true) cPlus :=
  sys.probAfter_eq_mul_weights_of_before pe hpe0 hpe1 σ t
    (fun h₀ c₀ ↦ sys.probBefore_eq_mul_weights pe hpe0 hpe1 σ (Nat.le_of_lt t.isLt) h₀ c₀) h cPlus

private def boolPiEquivProd (α : Bool → Type u) : (∀ i : Bool, α i) ≃ α false × α true where
  toFun f := (f false, f true)
  invFun p i := Bool.rec p.1 p.2 i
  left_inv f := by
    ext i
    cases i <;> rfl
  right_inv p := by
    rcases p with ⟨_, _⟩
    rfl

private lemma sum_boolPi_mul {α : Bool → Type u} [∀ i, Fintype (α i)]
    (w0 : α false → ℝ) (w1 : α true → ℝ) :
    (∑ h : ∀ i : Bool, α i, w0 (h false) * w1 (h true)) =
      (∑ h0 : α false, w0 h0) * (∑ h1 : α true, w1 h1) := by
  rw [← Equiv.sum_comp (boolPiEquivProd α).symm]
  simp only [boolPiEquivProd, Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h0 _ ↦ ?_
  rw [Finset.mul_sum]

/-- Sum of `localWeightBefore` over all local histories of agent $i$. -/
noncomputable def sumLocalWeightBefore (i : Bool) (σi : AgentStrategy sys.State sys.Action T i)
    {k : ℕ} (hk : k ≤ T) (c : CommonInfoBefore sys.State k) : ℝ :=
  ∑ hi : LocalHistBefore sys.State sys.Action i k, sys.localWeightBefore i σi hk hi c

/-- Sum of `localWeightAfter` over all local histories of agent $i$. -/
noncomputable def sumLocalWeightAfter (i : Bool) (σi : AgentStrategy sys.State sys.Action T i)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) : ℝ :=
  ∑ hi : LocalHistAfter sys.State sys.Action i t.1, sys.localWeightAfter i σi t hi cPlus

/-- `probCommonBefore` factors as `channelTraceWeight * sumLocalWeightBefore false *
sumLocalWeightBefore true`. -/
lemma probCommonBefore_eq_mul_sums (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (c : CommonInfoBefore sys.State k) :
    sys.probCommonBefore pe hpe0 hpe1 σ hk c =
      channelTraceWeight pe c *
        sys.sumLocalWeightBefore false (σ false) hk c *
        sys.sumLocalWeightBefore true (σ true) hk c := by
  rw [probCommonBefore]
  simp_rw [sys.probBefore_eq_mul_weights pe hpe0 hpe1 σ hk _ c, mul_assoc]
  rw [← Finset.mul_sum,
    sum_boolPi_mul (α := fun i ↦ LocalHistBefore sys.State sys.Action i k)
      (fun h0 ↦ sys.localWeightBefore false (σ false) hk h0 c)
      (fun h1 ↦ sys.localWeightBefore true (σ true) hk h1 c)]
  simp only [sumLocalWeightBefore]

/-- `probCommonAfter` factors as `channelTraceWeight * sumLocalWeightAfter false *
sumLocalWeightAfter true`. -/
lemma probCommonAfter_eq_mul_sums (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probCommonAfter pe hpe0 hpe1 σ t cPlus =
      channelTraceWeight pe cPlus *
        sys.sumLocalWeightAfter false (σ false) t cPlus *
        sys.sumLocalWeightAfter true (σ true) t cPlus := by
  rw [probCommonAfter]
  simp_rw [sys.probAfter_eq_mul_weights pe hpe0 hpe1 σ t _ cPlus, mul_assoc]
  rw [← Finset.mul_sum,
    sum_boolPi_mul (α := fun i ↦ LocalHistAfter sys.State sys.Action i t.1)
      (fun h0 ↦ sys.localWeightAfter false (σ false) t h0 cPlus)
      (fun h1 ↦ sys.localWeightAfter true (σ true) t h1 cPlus)]
  simp only [sumLocalWeightAfter]

/-- `probAgentBefore` factors into `channelTraceWeight`, agent $i$'s `localWeightBefore`, and
agent $-i$'s `sumLocalWeightBefore`. -/
lemma probAgentBefore_eq_mul (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (i : Bool) (hi : LocalHistBefore sys.State sys.Action i k)
    (c : CommonInfoBefore sys.State k) :
    sys.probAgentBefore pe hpe0 hpe1 σ hk i hi c =
      channelTraceWeight pe c *
        sys.localWeightBefore i (σ i) hk hi c *
        sys.sumLocalWeightBefore (!i) (σ (!i)) hk c := by
  cases i
  · rw [probAgentBefore]
    have hfun : ∀ hj : LocalHistBefore sys.State sys.Action true k,
        sys.probBefore pe hpe0 hpe1 σ hk
          (fun b ↦ if hb : b = false then hb ▸ hi else (Bool.eq_not_iff.mpr hb) ▸ hj) c =
        (channelTraceWeight pe c * sys.localWeightBefore false (σ false) hk hi c) *
          sys.localWeightBefore true (σ true) hk hj c := by
      intro hj
      rw [sys.probBefore_eq_mul_weights]
      simp
    simp_rw [hfun]
    rw [← Finset.mul_sum]
    rfl
  · rw [probAgentBefore]
    have hfun : ∀ hj : LocalHistBefore sys.State sys.Action false k,
        sys.probBefore pe hpe0 hpe1 σ hk
          (fun b ↦ if hb : b = true then hb ▸ hi else (Bool.eq_not_iff.mpr hb) ▸ hj) c =
        (channelTraceWeight pe c * sys.localWeightBefore true (σ true) hk hi c) *
          sys.localWeightBefore false (σ false) hk hj c := by
      intro hj
      rw [sys.probBefore_eq_mul_weights]
      have hd0 : (if hb : false = true then hb ▸ hi else (Bool.eq_not_iff.mpr hb) ▸ hj) = hj := by
        simp
      have hd1 : (if hb : true = true then hb ▸ hi else (Bool.eq_not_iff.mpr hb) ▸ hj) = hi := by
        simp
      rw [hd0, hd1]
      ring
    simp_rw [hfun]
    rw [← Finset.mul_sum]
    rfl

/-- `probAgentAfter` factors into `channelTraceWeight`, agent $i$'s `localWeightAfter`, and
agent $-i$'s `sumLocalWeightAfter`. -/
lemma probAgentAfter_eq_mul (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hi : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probAgentAfter pe hpe0 hpe1 σ t i hi cPlus =
      channelTraceWeight pe cPlus *
        sys.localWeightAfter i (σ i) t hi cPlus *
        sys.sumLocalWeightAfter (!i) (σ (!i)) t cPlus := by
  cases i
  · rw [probAgentAfter]
    have hfun : ∀ hj : LocalHistAfter sys.State sys.Action true t.1,
        sys.probAfter pe hpe0 hpe1 σ t
          (fun b ↦ if hb : b = false then hb ▸ hi else (Bool.eq_not_iff.mpr hb) ▸ hj) cPlus =
        (channelTraceWeight pe cPlus * sys.localWeightAfter false (σ false) t hi cPlus) *
          sys.localWeightAfter true (σ true) t hj cPlus := by
      intro hj
      rw [sys.probAfter_eq_mul_weights]
      simp
    simp_rw [hfun]
    rw [← Finset.mul_sum]
    rfl
  · rw [probAgentAfter]
    have hfun : ∀ hj : LocalHistAfter sys.State sys.Action false t.1,
        sys.probAfter pe hpe0 hpe1 σ t
          (fun b ↦ if hb : b = true then hb ▸ hi else (Bool.eq_not_iff.mpr hb) ▸ hj) cPlus =
        (channelTraceWeight pe cPlus * sys.localWeightAfter true (σ true) t hi cPlus) *
          sys.localWeightAfter false (σ false) t hj cPlus := by
      intro hj
      rw [sys.probAfter_eq_mul_weights]
      have hd0 : (if hb : false = true then hb ▸ hi else (Bool.eq_not_iff.mpr hb) ▸ hj) = hj := by
        simp
      have hd1 : (if hb : true = true then hb ▸ hi else (Bool.eq_not_iff.mpr hb) ▸ hj) = hi := by
        simp
      rw [hd0, hd1]
      ring
    simp_rw [hfun]
    rw [← Finset.mul_sum]
    rfl

/-- Explicit normalized local-weight formula for `condMarginalBefore`: when $P(C_t = c_t) > 0$,
$P(x^i_{1:t}, u^i_{1:t-1} \mid c_t) = W^i_t(h^i, c_t) / \sum_{\hat{h}^i} W^i_t(\hat{h}^i, c_t)$,
in which both `channelTraceWeight` and agent $-i$'s sum cancel out completely. -/
theorem condMarginalBefore_eq_div_sumLocalWeight (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (i : Bool) (hi : LocalHistBefore sys.State sys.Action i k)
    (c : CommonInfoBefore sys.State k)
    (hpos : 0 < sys.probCommonBefore pe hpe0 hpe1 σ hk c) :
    sys.condMarginalBefore pe hpe0 hpe1 σ hk i hi c =
      sys.localWeightBefore i (σ i) hk hi c / sys.sumLocalWeightBefore i (σ i) hk c := by
  have hne : sys.probCommonBefore pe hpe0 hpe1 σ hk c ≠ 0 := ne_of_gt hpos
  rw [sys.probCommonBefore_eq_mul_sums] at hne
  have h0ne : channelTraceWeight pe c ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hfne : sys.sumLocalWeightBefore false (σ false) hk c ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have htne : sys.sumLocalWeightBefore true (σ true) hk c ≠ 0 := fun h0 ↦ hne (by simp [h0])
  rw [condMarginalBefore, sys.probAgentBefore_eq_mul, sys.probCommonBefore_eq_mul_sums]
  cases i
  · change (channelTraceWeight pe c * sys.localWeightBefore false (σ false) hk hi c *
        sys.sumLocalWeightBefore true (σ true) hk c) / _ = _
    field_simp [h0ne, hfne, htne]
  · change (channelTraceWeight pe c * sys.localWeightBefore true (σ true) hk hi c *
        sys.sumLocalWeightBefore false (σ false) hk c) / _ = _
    field_simp [h0ne, hfne, htne]

/-- Explicit normalized local-weight formula for `condMarginalAfter`: when
$P(C_{t^+} = c_{t^+}) > 0$,
$P(x^i_{1:t}, u^i_{1:t} \mid c_{t^+}) = W^i_{t^+}(h^i, c_{t^+}) /
\sum_{\hat{h}^i} W^i_{t^+}(\hat{h}^i, c_{t^+})$. -/
theorem condMarginalAfter_eq_div_sumLocalWeight (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hi : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1)
    (hpos : 0 < sys.probCommonAfter pe hpe0 hpe1 σ t cPlus) :
    sys.condMarginalAfter pe hpe0 hpe1 σ t i hi cPlus =
      sys.localWeightAfter i (σ i) t hi cPlus / sys.sumLocalWeightAfter i (σ i) t cPlus := by
  have hne : sys.probCommonAfter pe hpe0 hpe1 σ t cPlus ≠ 0 := ne_of_gt hpos
  rw [sys.probCommonAfter_eq_mul_sums] at hne
  have h0ne : channelTraceWeight pe cPlus ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hfne : sys.sumLocalWeightAfter false (σ false) t cPlus ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have htne : sys.sumLocalWeightAfter true (σ true) t cPlus ≠ 0 := fun h0 ↦ hne (by simp [h0])
  rw [condMarginalAfter, sys.probAgentAfter_eq_mul, sys.probCommonAfter_eq_mul_sums]
  cases i
  · change (channelTraceWeight pe cPlus * sys.localWeightAfter false (σ false) t hi cPlus *
        sys.sumLocalWeightAfter true (σ true) t cPlus) / _ = _
    field_simp [h0ne, hfne, htne]
  · change (channelTraceWeight pe cPlus * sys.localWeightAfter true (σ true) t hi cPlus *
        sys.sumLocalWeightAfter false (σ false) t cPlus) / _ = _
    field_simp [h0ne, hfne, htne]

/-- Before communication at any step $k \le T$, given any realization $c$ of the common information
$C_{k+1}$ with positive probability $P(C_{k+1} = c) > 0$, the two agents' local state-action
histories are conditionally independent:
$$P(x_{1:k+1}, u_{1:k} \mid c) = \prod_{i \in \{1, 2\}} P(x^i_{1:k+1}, u^i_{1:k} \mid c).$$ -/
theorem condProbBefore_eq_mul (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (h : ∀ i : Bool, LocalHistBefore sys.State sys.Action i k)
    (c : CommonInfoBefore sys.State k)
    (hpos : 0 < sys.probCommonBefore pe hpe0 hpe1 σ hk c) :
    sys.condProbBefore pe hpe0 hpe1 σ hk h c =
      ∏ i : Bool, sys.condMarginalBefore pe hpe0 hpe1 σ hk i (h i) c := by
  have hne : sys.probCommonBefore pe hpe0 hpe1 σ hk c ≠ 0 := ne_of_gt hpos
  rw [sys.probCommonBefore_eq_mul_sums] at hne
  have h0ne : channelTraceWeight pe c ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hfne : sys.sumLocalWeightBefore false (σ false) hk c ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have htne : sys.sumLocalWeightBefore true (σ true) hk c ≠ 0 := fun h0 ↦ hne (by simp [h0])
  rw [Fintype.prod_bool,
    sys.condMarginalBefore_eq_div_sumLocalWeight pe hpe0 hpe1 σ hk true (h true) c hpos,
    sys.condMarginalBefore_eq_div_sumLocalWeight pe hpe0 hpe1 σ hk false (h false) c hpos,
    condProbBefore, sys.probBefore_eq_mul_weights, sys.probCommonBefore_eq_mul_sums]
  field_simp [h0ne, hfne, htne]

/-- After communication and control at any stage $t \in \mathrm{Fin}\,T$, given any realization
$c^+$ of $C_{(t+1)^+}$ with positive probability $P(C_{(t+1)^+} = c^+) > 0$, the two agents' local
state-action histories are conditionally independent:
$$P(x_{1:t+1}, u_{1:t+1} \mid c^+) =
  \prod_{i \in \{1, 2\}} P(x^i_{1:t+1}, u^i_{1:t+1} \mid c^+).$$ -/
theorem condProbAfter_eq_mul (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1)
    (hpos : 0 < sys.probCommonAfter pe hpe0 hpe1 σ t cPlus) :
    sys.condProbAfter pe hpe0 hpe1 σ t h cPlus =
      ∏ i : Bool, sys.condMarginalAfter pe hpe0 hpe1 σ t i (h i) cPlus := by
  have hne : sys.probCommonAfter pe hpe0 hpe1 σ t cPlus ≠ 0 := ne_of_gt hpos
  rw [sys.probCommonAfter_eq_mul_sums] at hne
  have h0ne : channelTraceWeight pe cPlus ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hfne : sys.sumLocalWeightAfter false (σ false) t cPlus ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have htne : sys.sumLocalWeightAfter true (σ true) t cPlus ≠ 0 := fun h0 ↦ hne (by simp [h0])
  rw [Fintype.prod_bool,
    sys.condMarginalAfter_eq_div_sumLocalWeight pe hpe0 hpe1 σ t true (h true) cPlus hpos,
    sys.condMarginalAfter_eq_div_sumLocalWeight pe hpe0 hpe1 σ t false (h false) cPlus hpos,
    condProbAfter, sys.probAfter_eq_mul_weights, sys.probCommonAfter_eq_mul_sums]
  field_simp [h0ne, hfne, htne]

/-- Agent $i$'s conditional local-history probability $P(x^i_{1:k+1}, u^i_{1:k} \mid c)$ depends
only on agent $i$'s strategy $\sigma_i$ and not on agent $-i$'s strategy $\sigma_{-i}$ (whenever $c$
has positive probability under both joint strategy profiles). -/
theorem condMarginalBefore_eq_of_eq_self (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ₁ σ₂ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (i : Bool) (hself : σ₁ i = σ₂ i)
    (hi : LocalHistBefore sys.State sys.Action i k)
    (c : CommonInfoBefore sys.State k)
    (hpos₁ : 0 < sys.probCommonBefore pe hpe0 hpe1 σ₁ hk c)
    (hpos₂ : 0 < sys.probCommonBefore pe hpe0 hpe1 σ₂ hk c) :
    sys.condMarginalBefore pe hpe0 hpe1 σ₁ hk i hi c =
      sys.condMarginalBefore pe hpe0 hpe1 σ₂ hk i hi c := by
  rw [sys.condMarginalBefore_eq_div_sumLocalWeight pe hpe0 hpe1 σ₁ hk i hi c hpos₁,
    sys.condMarginalBefore_eq_div_sumLocalWeight pe hpe0 hpe1 σ₂ hk i hi c hpos₂, hself]

/-- Strategy-independence of agent $i$'s post-communication conditional marginal
$P(x^i_{1:t+1}, u^i_{1:t+1} \mid c^+)$: depends only on $\sigma_i$ and not on $\sigma_{-i}$. -/
theorem condMarginalAfter_eq_of_eq_self (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ₁ σ₂ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (hself : σ₁ i = σ₂ i)
    (hi : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1)
    (hpos₁ : 0 < sys.probCommonAfter pe hpe0 hpe1 σ₁ t cPlus)
    (hpos₂ : 0 < sys.probCommonAfter pe hpe0 hpe1 σ₂ t cPlus) :
    sys.condMarginalAfter pe hpe0 hpe1 σ₁ t i hi cPlus =
      sys.condMarginalAfter pe hpe0 hpe1 σ₂ t i hi cPlus := by
  rw [sys.condMarginalAfter_eq_div_sumLocalWeight pe hpe0 hpe1 σ₁ t i hi cPlus hpos₁,
    sys.condMarginalAfter_eq_div_sumLocalWeight pe hpe0 hpe1 σ₂ t i hi cPlus hpos₂, hself]

/-- Noiseless ($p_e = 0$) specialization of conditional independence before communication. -/
theorem noiseless_condProbBefore_eq_mul
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (h : ∀ i : Bool, LocalHistBefore sys.State sys.Action i k)
    (c : CommonInfoBefore sys.State k)
    (hpos : 0 < sys.probCommonBefore 0 le_rfl zero_le_one σ hk c) :
    sys.condProbBefore 0 le_rfl zero_le_one σ hk h c =
      ∏ i : Bool, sys.condMarginalBefore 0 le_rfl zero_le_one σ hk i (h i) c :=
  sys.condProbBefore_eq_mul 0 le_rfl zero_le_one σ hk h c hpos

/-- Noiseless ($p_e = 0$) specialization of conditional independence after communication and
control. -/
theorem noiseless_condProbAfter_eq_mul
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1)
    (hpos : 0 < sys.probCommonAfter 0 le_rfl zero_le_one σ t cPlus) :
    sys.condProbAfter 0 le_rfl zero_le_one σ t h cPlus =
      ∏ i : Bool, sys.condMarginalAfter 0 le_rfl zero_le_one σ t i (h i) cPlus :=
  sys.condProbAfter_eq_mul 0 le_rfl zero_le_one σ t h cPlus hpos

attribute [irreducible] probCommonAfter

end TwoAgentCommMDP

end Papers.arxiv_2104_10923
