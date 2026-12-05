module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, "Optimal communication and control
   strategies in a multi-agent MDP problem", arXiv:2104.10923 (v1),
   https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2104_10923.CoordinatorBeliefs
public import Papers.arxiv_2104_10923.CoordinatorDP
public import Papers.arxiv_2104_10923.SimplifiedStrategies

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
# Erasure Channel Observation Probabilities and Repaired Coordinator Dynamic Program

This module formalizes the erasure-channel observation probabilities and the repaired centralized
coordinator dynamic program from Section 5 (`Coordinator.tex`, lines 163–240) and Appendix D.3
(`AN_App_erasure.tex`, lines 278–354) of Sudhakara, Kartik, Jain, and Nayyar, "Optimal
communication and control strategies in a multi-agent MDP problem" (`arXiv:2104.10923v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_10923.TwoAgentCommMDP.probErasureObsNone`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.probErasureObsSome`: erasure-channel observation
  probabilities $P(Z^{\mathrm{er}}_t = \phi \mid \Pi_t^{1,2}, \Gamma_t^{1,2})$ and
  $P(Z^{\mathrm{er}}_t = (x^1, x^2) \mid \Pi_t^{1,2}, \Gamma_t^{1,2})$, together with their
  sum-over-$m$ decomposition, normalization, and exact rollout conditional probability matching.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.erasureDPValueBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.erasureDPValueAfter`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.erasureDPQBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.erasureDPQAfter`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.optErasureCoordinatorStrategy`: repaired
  erasure-channel coordinator dynamic program summing over $(Z^{\mathrm{er}}_t, M^{1,2}_t)$ and its
  Bellman-greedy coordinator strategy.
- `TwoAgentCommMDP.coordExpectedStateDepCost_optErasureCoordinatorStrategy_eq`,
  `TwoAgentCommMDP.erasureDPValueBefore_le_coordExpectedStateDepCost`,
  `TwoAgentCommMDP.expectedStateDepTotalCost_optErasureCoordinatorStrategy_le`,
  `TwoAgentCommMDP.expectedTotalCost_optErasureCoordinatorStrategy_le`,
  `TwoAgentCommMDP.erasureDPValueBefore_zero_step`,
  `TwoAgentCommMDP.erasureDPValueAfter_zero`,
  `TwoAgentCommMDP.erasureDPValueBefore_zero`: exact optimality of the repaired erasure dynamic
  program over all coordinator and full-history strategies, constant-$\rho$ specialization, and
  collapse to the noiseless dynamic program at $p_e = 0$.

## Source correspondence

- `Coordinator.tex`:
  - Equations `` and `` (eqs. (33)–(34), lines 193–204):
    `TwoAgentCommMDP.probErasureObsNone`, `TwoAgentCommMDP.probErasureObsSome`,
    `TwoAgentCommMDP.probErasureObsNone_eq_sum_commAct`,
    `TwoAgentCommMDP.probErasureObsNone_add_sum_some_eq_one`,
    `TwoAgentCommMDP.sum_probCommonAfter_none_div_eq_probErasureObsNone`,
    `TwoAgentCommMDP.sum_probCommonAfter_some_div_eq_probErasureObsSome`.
  - Theorem 2 (``, lines 208–225) with state-dependent $\rho$ (lines 226–240):
    repaired dynamic program `TwoAgentCommMDP.erasureDPValueBefore`,
    `TwoAgentCommMDP.erasureDPValueAfter`, `TwoAgentCommMDP.optErasureCoordinatorStrategy`,
    `TwoAgentCommMDP.coordExpectedStateDepCost_optErasureCoordinatorStrategy_eq`,
    `TwoAgentCommMDP.erasureDPValueBefore_le_coordExpectedStateDepCost`,
    `TwoAgentCommMDP.expectedStateDepTotalCost_optErasureCoordinatorStrategy_le`,
    `TwoAgentCommMDP.expectedTotalCost_optErasureCoordinatorStrategy_le`,
    `TwoAgentCommMDP.erasureDPValueBefore_zero_step`,
    `TwoAgentCommMDP.erasureDPValueAfter_zero`,
    `TwoAgentCommMDP.erasureDPValueBefore_zero`.
- `AN_App_erasure.tex`:
  - Appendix D.3 (``, lines 278–354, eq. (132) ``).

## Formalization notes

In `arXiv:2104.10923v1`, Lemma 4 (`Coordinator.tex`, ``, line 181) and the
summary display in Appendix D.3 (`AN_App_erasure.tex`, line 329) omit $M^i_t$ from the arguments of
$\eta^{\mathrm{er}_i}_t(\Pi^i_t, \Gamma^i_t, Z^{\mathrm{er}}_t)$, and Theorem 2
(`Coordinator.tex`, ``, lines 217–220) collapses the $Z^{\mathrm{er}}_t = \phi$
continuation in $V_t(\pi^1, \pi^2)$ to a single term
$P(Z^{\mathrm{er}}_t = \phi \mid \pi^{1,2}, \gamma^{1,2})
V_{t^+}(\eta^{\mathrm{er}}_t(\pi^{1,2}, \gamma^{1,2}, \phi))$ rather than summing over
$m = (m^1, m^2) \in \{0, 1\}^2$. Because the common information
$C_{t^+} = (Z^{\mathrm{er}}_{1:t}, M^{1,2}_{1:t})$ reveals $M^{1,2}_t$ even upon erasure
($Z^{\mathrm{er}}_t = \phi$), the post-communication belief depends on $m^i_t$ (as derived in
Appendix D.3, eq. (132)), and the exact coordinator Bellman recursion sums the `none` branch over
four pairs $m \in \{0, 1\}^2$ weighted by
$(p_e \text{ if } \max(m^1, m^2) = 1 \text{ else } 1) \prod_{i \in \{1, 2\}}
\sum_{x^i : \gamma^i(x^i) = m^i} \pi^i(x^i)$. Compiling counterexamples on concrete multi-state
instances are formalized in `Papers.arxiv_2104_10923.ErasureCounterexamples`, and the repaired
dynamic program optimality theorem is proved below.
-/

@[expose] public section

open scoped BigOperators ENNReal

universe u

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

namespace TwoAgentCommMDP

variable {T : ℕ} (sys : TwoAgentCommMDP.{u} T)

/-- Finite function-space instance for communication prescriptions on `sys.State i`. -/
noncomputable local instance instFintypeErasureCommPresc (i : Bool) :
    Fintype (CommPrescription sys.State i) := by
  classical
  infer_instance

/-- Finite function-space instance for control prescriptions on `sys.State i`. -/
noncomputable local instance instFintypeErasureCtrlPresc (i : Bool) :
    Fintype (CtrlPrescription sys.State sys.Action i) := by
  classical
  infer_instance

/-! ### Erasure Channel Observation Probabilities -/

/-- Erasure-channel probability $P(Z^{\mathrm{er}}_t = \phi \mid \Pi_t^{1,2}, \Gamma_t^{1,2})$
that no state vector is delivered at stage $t$, combining the silent event
$\{\Gamma^1(X^1) = 0, \Gamma^2(X^2) = 0\}$ and erased transmissions with probability $p_e$. -/
noncomputable def probErasureObsNone (pe : ℝ) (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) : ℝ :=
  (∑ x : ∀ i : Bool, sys.State i,
      (if γ false (x false) = 0 then (1 : ℝ) else 0) *
        (if γ true (x true) = 0 then (1 : ℝ) else 0) *
        ((π false (x false)).toReal * (π true (x true)).toReal)) +
    ∑ x : ∀ i : Bool, sys.State i,
      pe * (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
        ((π false (x false)).toReal * (π true (x true)).toReal)

/-- Unfolding formula for `probErasureObsNone`. -/
lemma probErasureObsNone_def (pe : ℝ) (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.probErasureObsNone pe π γ =
      (∑ x : ∀ i : Bool, sys.State i,
          (if γ false (x false) = 0 then (1 : ℝ) else 0) *
            (if γ true (x true) = 0 then (1 : ℝ) else 0) *
            ((π false (x false)).toReal * (π true (x true)).toReal)) +
        ∑ x : ∀ i : Bool, sys.State i,
          pe * (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
            ((π false (x false)).toReal * (π true (x true)).toReal) := rfl

/-- Erasure-channel probability
$P(Z^{\mathrm{er}}_t = (x^1, x^2) \mid \Pi_t^{1,2}, \Gamma_t^{1,2})$ that the joint state `xObs` is
delivered successfully at stage $t$. -/
noncomputable def probErasureObsSome (pe : ℝ) (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) (xObs : ∀ i : Bool, sys.State i) : ℝ :=
  (1 - pe) * (if commOr (fun i ↦ γ i (xObs i)) = 1 then (1 : ℝ) else 0) *
    ((π false (xObs false)).toReal * (π true (xObs true)).toReal)

/-- Unfolding formula for `probErasureObsSome`. -/
lemma probErasureObsSome_def (pe : ℝ) (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) (xObs : ∀ i : Bool, sys.State i) :
    sys.probErasureObsSome pe π γ xObs =
      (1 - pe) * (if commOr (fun i ↦ γ i (xObs i)) = 1 then (1 : ℝ) else 0) *
        ((π false (xObs false)).toReal * (π true (xObs true)).toReal) := rfl

private lemma ite_true_of {α : Sort*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd hp hn

private lemma ite_false_of {α : Sort*} {p : Prop} [Decidable p] {a b : α} (hnp : ¬p) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp hnp

private lemma sum_boolPi_mul_real {α : Bool → Type*} [∀ i, Fintype (α i)]
    (w0 : α false → ℝ) (w1 : α true → ℝ) :
    (∑ h : ∀ i : Bool, α i, w0 (h false) * w1 (h true)) =
      (∑ h0 : α false, w0 h0) * (∑ h1 : α true, w1 h1) := by
  let e : (∀ i : Bool, α i) ≃ α false × α true :=
    { toFun := fun f ↦ (f false, f true)
      invFun := fun p i ↦ Bool.rec p.1 p.2 i
      left_inv := fun f ↦ by ext i; cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]; rfl

/-- Decomposition of `probErasureObsNone` as a sum over all communication decision pairs
$m \in \{0, 1\}^2$, weighted by the channel erasure probability and factorized prescription match
masses. -/
theorem probErasureObsNone_eq_sum_commAct (pe : ℝ) (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.probErasureObsNone pe π γ =
      ∑ m : Bool → CommAct,
        (if commOr m = 1 then pe else 1) *
          ∏ i : Bool, sys.prescMatchMass i (π i) (γ i) (m i) := by
  have hrhs_term : ∀ m : Bool → CommAct,
      (if commOr m = 1 then pe else 1) *
          ∏ i : Bool, sys.prescMatchMass i (π i) (γ i) (m i) =
        ∑ x : ∀ i : Bool, sys.State i,
          (if commOr m = 1 then pe else 1) *
            ((if γ false (x false) = m false then (1 : ℝ) else 0) *
              (if γ true (x true) = m true then (1 : ℝ) else 0) *
              ((π false (x false)).toReal * (π true (x true)).toReal)) := fun m ↦ by
    rw [Fintype.prod_bool, mul_comm (sys.prescMatchMass true _ _ _),
      prescMatchMass_def, prescMatchMass_def, ← sum_boolPi_mul_real, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrhs_term]
  rw [Finset.sum_comm, probErasureObsNone_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (fun i ↦ γ i (x i))]
  · rcases commOr_eq_zero_or_one (fun i ↦ γ i (x i)) with h0 | h1
    · have hboth := commOr_eq_zero_iff.mp h0
      simp [h0, hboth.1, hboth.2]
    · have hnot0 : ¬(γ false (x false) = 0 ∧ γ true (x true) = 0) := fun hb ↦ by
        have h0' : commOr (fun i ↦ γ i (x i)) = 0 := commOr_eq_zero_iff.mpr hb
        rw [h1] at h0'; exact absurd h0' (by decide)
      by_cases hf : γ false (x false) = 0
      · have ht : γ true (x true) ≠ 0 := fun ht ↦ hnot0 ⟨hf, ht⟩
        simp [h1, hf, ht]
      · simp [h1, hf]
  · intro m _ hm
    have hneq : ¬(γ false (x false) = m false ∧ γ true (x true) = m true) := fun ⟨h0, h1⟩ ↦
      hm (funext fun i ↦ by cases i <;> [exact h0.symm; exact h1.symm])
    by_cases h0 : γ false (x false) = m false
    · simp [h0, show γ true (x true) ≠ m true from fun h1 ↦ hneq ⟨h0, h1⟩]
    · simp [h0]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- `probErasureObsNone` is nonnegative for `0 ≤ pe`. -/
lemma probErasureObsNone_nonneg {pe : ℝ} (hpe0 : 0 ≤ pe) (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    0 ≤ sys.probErasureObsNone pe π γ := by
  rw [sys.probErasureObsNone_eq_sum_commAct]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (by split_ifs <;> linarith) ?_
  exact Finset.prod_nonneg fun i _ ↦ sys.prescMatchMass_nonneg i (π i) (γ i) (m i)

/-- `probErasureObsSome` is nonnegative for `pe ≤ 1`. -/
lemma probErasureObsSome_nonneg {pe : ℝ} (hpe1 : pe ≤ 1) (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) (xObs : ∀ i : Bool, sys.State i) :
    0 ≤ sys.probErasureObsSome pe π γ xObs := by
  rw [probErasureObsSome_def]
  refine mul_nonneg (mul_nonneg (sub_nonneg.mpr hpe1) (by split_ifs <;> norm_num)) ?_
  exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Total erasure observation probability sums to $1$ across `none` and all `some xObs`. -/
theorem probErasureObsNone_add_sum_some_eq_one (pe : ℝ) (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.probErasureObsNone pe π γ +
      ∑ xObs : ∀ i : Bool, sys.State i, sys.probErasureObsSome pe π γ xObs = 1 := by
  rw [probErasureObsNone_def, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ x : ∀ i : Bool, sys.State i,
      (if γ false (x false) = 0 then (1 : ℝ) else 0) *
          (if γ true (x true) = 0 then (1 : ℝ) else 0) *
          ((π false (x false)).toReal * (π true (x true)).toReal) +
        (pe * (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
            ((π false (x false)).toReal * (π true (x true)).toReal) +
          sys.probErasureObsSome pe π γ x) =
        (π false (x false)).toReal * (π true (x true)).toReal := fun x ↦ by
    rw [probErasureObsSome_def, ite_both_zero_eq_one_sub_commOr (fun i ↦ γ i (x i)),
      ite_commOr_eq_one (fun i ↦ γ i (x i))]; ring
  simp_rw [hterm]
  rw [sum_boolPi_mul_real (fun x0 ↦ (π false x0).toReal) (fun x1 ↦ (π true x1).toReal),
    PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, mul_one]

private lemma probCommonBefore_nonneg (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (c : CommonInfoBefore sys.State k) :
    0 ≤ sys.probCommonBefore pe hpe0 hpe1 σ hk c := by
  rw [sys.probCommonBefore_def]
  exact Finset.sum_nonneg fun _ _ ↦ by rw [sys.probBefore_def]; exact ENNReal.toReal_nonneg

private lemma probCommonAfter_nonneg (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (cPlus : CommonInfoAfter sys.State t.1) :
    0 ≤ sys.probCommonAfter pe hpe0 hpe1 σ t cPlus := by
  rw [sys.probCommonAfter_def]
  exact Finset.sum_nonneg fun _ _ ↦ by rw [sys.probAfter_def]; exact ENNReal.toReal_nonneg

private lemma probJointStateCommonBefore_eq_mul_coord (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (x : ∀ i : Bool, sys.State i) (c : CommonInfoBefore sys.State k) :
    sys.probJointStateCommonBefore pe hpe0 hpe1 d.toJointStrategy hk x c =
      sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy hk c *
        ((sys.coordBeliefBefore d false k hk c (x false)).toReal *
          (sys.coordBeliefBefore d true k hk c (x true)).toReal) := by
  by_cases hpos : 0 < sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy hk c
  · have hcond := sys.condJointStateProbBefore_eq_prod_coordBelief pe hpe0 hpe1 d hk x c hpos
    rw [sys.condJointStateProbBefore_def, div_eq_iff (ne_of_gt hpos), Fintype.prod_bool] at hcond
    rw [hcond]; ring
  · have hzero : sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy hk c = 0 :=
      le_antisymm (not_lt.mp hpos) (probCommonBefore_nonneg sys pe hpe0 hpe1 _ hk c)
    rw [hzero, zero_mul]
    classical
    rw [sys.probJointStateCommonBefore_def, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun τ _ ↦ by split_ifs; exacts [PMF.apply_ne_top _ _, by simp]),
      Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
    · refine Finset.sum_eq_zero fun h _ ↦ ?_
      split_ifs
      · exact le_antisymm
          ((Finset.single_le_sum
            (f := fun h' ↦ sys.probBefore pe hpe0 hpe1 d.toJointStrategy hk h' c)
            (fun _ _ ↦ by rw [sys.probBefore_def]; exact ENNReal.toReal_nonneg)
            (Finset.mem_univ h)).trans_eq (by rw [← sys.probCommonBefore_def, hzero]))
          ENNReal.toReal_nonneg
      · simp
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      split_ifs with heq
      · exact absurd (Prod.mk.inj heq).2.symm hc'
      · simp
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma probJointStateCommonAfter_eq_mul_coord (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (x : ∀ i : Bool, sys.State i) (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probJointStateCommonAfter pe hpe0 hpe1 d.toJointStrategy t x cPlus =
      sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus *
        ((sys.coordBeliefAfter d false t cPlus (x false)).toReal *
          (sys.coordBeliefAfter d true t cPlus (x true)).toReal) := by
  by_cases hpos : 0 < sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus
  · have hcond := sys.condJointStateProbAfter_eq_prod_coordBelief pe hpe0 hpe1 d t x cPlus hpos
    rw [sys.condJointStateProbAfter_def, div_eq_iff (ne_of_gt hpos), Fintype.prod_bool] at hcond
    rw [hcond]; ring
  · have hzero : sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus = 0 :=
      le_antisymm (not_lt.mp hpos) (probCommonAfter_nonneg sys pe hpe0 hpe1 _ t cPlus)
    rw [hzero, zero_mul]
    classical
    rw [sys.probJointStateCommonAfter_def, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun τ _ ↦ by split_ifs; exacts [PMF.apply_ne_top _ _, by simp]),
      Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single cPlus]
    · refine Finset.sum_eq_zero fun h _ ↦ ?_
      split_ifs
      · exact le_antisymm
          ((Finset.single_le_sum
            (f := fun h' ↦ sys.probAfter pe hpe0 hpe1 d.toJointStrategy t h' cPlus)
            (fun _ _ ↦ by rw [sys.probAfter_def]; exact ENNReal.toReal_nonneg)
            (Finset.mem_univ h)).trans_eq (by rw [← sys.probCommonAfter_def, hzero]))
          ENNReal.toReal_nonneg
      · simp
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      split_ifs with heq
      · exact absurd (Prod.mk.inj heq).2.symm hc'
      · simp
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- Exact rollout transition formula for `probCommonAfter` at any appended pair `(z, m)`:
$P(C_{t^+} = (c, z, m)) = P(C_t = c) \cdot \sum_x \mathbf{1}_{\{\gamma(x) = m\}} P(z \mid x, m)
\Pi^1_t(x^1) \Pi^2_t(x^2)$. -/
private lemma probCommonAfter_append_eq_sum (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) (z : CommMsg sys.State) (m : Bool → CommAct) :
    sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t (appendCommonInfo c z m) =
      sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) c *
        ∑ x : ∀ i : Bool, sys.State i,
          (if (fun i ↦ d.commPresc t i c (x i)) = m then (1 : ℝ) else 0) *
            (channelPMF pe hpe0 hpe1 x m z).toReal *
            ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
              (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal) := by
  classical
  let cPlus := appendCommonInfo c z m
  have hprobAfter :
      sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus =
        ∑ τ₀ : TrajBefore sys.State sys.Action t.1,
          (sys.rolloutBefore pe hpe0 hpe1 d.toJointStrategy t.1 (Nat.le_of_lt t.isLt) τ₀).toReal *
            (if τ₀.2 = c ∧ (fun i ↦ d.commPresc t i c (τ₀.currJointState i)) = m then
              (channelPMF pe hpe0 hpe1 τ₀.currJointState m z).toReal
             else 0) := by
    rw [sys.probCommonAfter_def]
    have hterm : ∀ h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1,
        sys.probAfter pe hpe0 hpe1 d.toJointStrategy t h cPlus =
          ∑ τ₀ : TrajBefore sys.State sys.Action t.1,
            (sys.rolloutBefore pe hpe0 hpe1 d.toJointStrategy t.1 (Nat.le_of_lt t.isLt) τ₀).toReal *
              (sys.stepCommCtrl pe hpe0 hpe1 d.toJointStrategy t τ₀ (h, cPlus)).toReal := fun h ↦ by
      rw [sys.probAfter_def, rolloutAfter_def, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun τ₀ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      simp_rw [ENNReal.toReal_mul]
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    let m₀ : Bool → CommAct := fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i)
    let hOut : CommMsg sys.State → ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1 :=
      fun z' i ↦ ((τ₀.1 i).1, Fin.snoc (τ₀.1 i).2
        (d.ctrlPresc t i (appendCommonInfo τ₀.2 z' m₀) (τ₀.currJointState i)))
    have hstep_sum :
        (∑ h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1,
            (sys.stepCommCtrl pe hpe0 hpe1 d.toJointStrategy t τ₀ (h, cPlus)).toReal) =
          ∑ z' : CommMsg sys.State,
            (channelPMF pe hpe0 hpe1 τ₀.currJointState m₀ z').toReal *
              (if appendCommonInfo τ₀.2 z' m₀ = cPlus then (1 : ℝ) else 0) := by
      have hmap : ∀ h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1,
          (sys.stepCommCtrl pe hpe0 hpe1 d.toJointStrategy t τ₀ (h, cPlus)).toReal =
            ∑ z' : CommMsg sys.State,
              (channelPMF pe hpe0 hpe1 τ₀.currJointState m₀ z').toReal *
                (if (h, cPlus) = (hOut z', appendCommonInfo τ₀.2 z' m₀) then (1 : ℝ) else 0) := by
        intro h
        rw [stepCommCtrl_def, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun z' _ ↦ by split_ifs; exacts [PMF.apply_ne_top _ _, by simp])]
        refine Finset.sum_congr rfl fun z' _ ↦ ?_
        dsimp only
        by_cases heq : (h, cPlus) = (hOut z', appendCommonInfo τ₀.2 z' m₀)
        · rw [ite_true_of heq, mul_one]; split_ifs with h1; exacts [rfl, absurd heq h1]
        · rw [ite_false_of heq, mul_zero]
          split_ifs with h1; exacts [absurd h1 heq, ENNReal.toReal_zero]
      simp_rw [hmap]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z' _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_eq_single (hOut z')]
      · by_cases hc : appendCommonInfo τ₀.2 z' m₀ = cPlus
        · rw [hc, ite_true_of rfl, ite_true_of rfl]
        · rw [ite_false_of (fun h : (hOut z', cPlus) = _ ↦ hc (Prod.mk.inj h).2.symm),
            ite_false_of hc]
      · intro h _ hne
        split_ifs with heq
        · exact absurd (Prod.mk.inj heq).1 hne
        · rfl
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    rw [hstep_sum, Finset.sum_eq_single z]
    · have hiff : appendCommonInfo τ₀.2 z m₀ = cPlus ↔
          τ₀.2 = c ∧ (fun i ↦ d.commPresc t i c (τ₀.currJointState i)) = m := by
        constructor
        · intro heq
          have h1 := congr_arg Fin.init (Prod.mk.inj heq).1
          have h2 := congr_arg Fin.init (Prod.mk.inj heq).2
          simp only [Fin.init_snoc] at h1 h2
          have hτc : τ₀.2 = c := Prod.ext h1 h2
          have hm : m₀ = m := by
            simpa [cPlus] using congr_fun (Prod.mk.inj heq).2 (Fin.last t.1)
          exact ⟨hτc, by simpa [m₀, hτc] using hm⟩
        · rintro ⟨hτc, hm⟩
          have hm0 : m₀ = m := by simpa [m₀, hτc] using hm
          rw [hτc, hm0]
      by_cases hcond : τ₀.2 = c ∧ (fun i ↦ d.commPresc t i c (τ₀.currJointState i)) = m
      · have hm0 : m₀ = m := by simpa [m₀, hcond.1] using hcond.2
        rw [ite_true_of (hiff.mpr hcond), ite_true_of hcond, hm0, mul_one]
      · rw [ite_false_of (fun heq ↦ hcond (hiff.mp heq)), ite_false_of hcond, mul_zero]
    · intro z' _ hzne
      have hNe : appendCommonInfo τ₀.2 z' m₀ ≠ cPlus := fun heq ↦
        hzne (by simpa [cPlus] using congr_fun (Prod.mk.inj heq).1 (Fin.last t.1))
      simp [hNe]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  rw [hprobAfter]
  have hgroup :
      (∑ τ₀ : TrajBefore sys.State sys.Action t.1,
          (sys.rolloutBefore pe hpe0 hpe1 d.toJointStrategy t.1 (Nat.le_of_lt t.isLt) τ₀).toReal *
            (if τ₀.2 = c ∧ (fun i ↦ d.commPresc t i c (τ₀.currJointState i)) = m then
              (channelPMF pe hpe0 hpe1 τ₀.currJointState m z).toReal
             else 0)) =
        ∑ x : ∀ i : Bool, sys.State i,
          sys.probJointStateCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) x c *
            ((if (fun i ↦ d.commPresc t i c (x i)) = m then (1 : ℝ) else 0) *
              (channelPMF pe hpe0 hpe1 x m z).toReal) := by
    have hprobJoint : ∀ x : ∀ i : Bool, sys.State i,
        sys.probJointStateCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) x c =
          ∑ τ₀ : TrajBefore sys.State sys.Action t.1,
            if (x, c) = (τ₀.currJointState, τ₀.2) then
              (sys.rolloutBefore pe hpe0 hpe1 d.toJointStrategy t.1 (Nat.le_of_lt t.isLt) τ₀).toReal
            else 0 := fun x ↦ by
      rw [sys.probJointStateCommonBefore_def, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun τ _ ↦ by split_ifs; exacts [PMF.apply_ne_top _ _, by simp])]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    simp_rw [hprobJoint, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
    rw [Finset.sum_eq_single τ₀.currJointState]
    · by_cases hcEq : τ₀.2 = c
      · have hp : (τ₀.currJointState, c) = (τ₀.currJointState, τ₀.2) := Prod.ext rfl hcEq.symm
        by_cases hmEq : (fun i ↦ d.commPresc t i c (τ₀.currJointState i)) = m
        · rw [ite_true_of ⟨hcEq, hmEq⟩, ite_true_of hp, ite_true_of hmEq, one_mul]
        · rw [ite_false_of (fun h : τ₀.2 = c ∧ _ ↦ hmEq h.2), ite_true_of hp,
            ite_false_of hmEq]; ring
      · rw [ite_false_of (fun h : τ₀.2 = c ∧ _ ↦ hcEq h.1),
          ite_false_of (fun h : (τ₀.currJointState, c) = _ ↦ hcEq (Prod.mk.inj h).2.symm)]; ring
    · intro x _ hxne
      rw [ite_false_of (fun h : (x, c) = _ ↦ hxne (Prod.mk.inj h).1), zero_mul]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  rw [hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [probJointStateCommonBefore_eq_mul_coord sys]; ring

/-- Exact transition probability of an individual `(none, m)` common-information extension under
`rolloutAfter`:
$P(C_{t^+} = (c, \phi, m)) = P(C_t = c) \cdot (p_e \text{ if } M^{\mathrm{or}}(m)=1 \text{ else } 1)
\prod_{i \in \{1, 2\}} \mathrm{prescMatchMass}_i(\Pi^i_t, \Gamma^i_t, m^i)$. -/
theorem probCommonAfter_append_none_eq (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) (m : Bool → CommAct) :
    sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t (appendCommonInfo c none m) =
      sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) c *
        ((if commOr m = 1 then pe else 1) *
          ∏ i : Bool, sys.prescMatchMass i
            (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
            (d.commPresc t i c) (m i)) := by
  classical
  rw [probCommonAfter_append_eq_sum sys]; congr 1
  simp_rw [toReal_channelPMF_none]
  rw [Fintype.prod_bool, mul_comm (sys.prescMatchMass true _ _ _),
    prescMatchMass_def, prescMatchMass_def, ← sum_boolPi_mul_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have heq_iff : (fun i ↦ d.commPresc t i c (x i)) = m ↔
      d.commPresc t false c (x false) = m false ∧ d.commPresc t true c (x true) = m true :=
    ⟨fun h ↦ ⟨congr_fun h false, congr_fun h true⟩,
      fun ⟨h0, h1⟩ ↦ funext fun i ↦ by cases i <;> [exact h0; exact h1]⟩
  by_cases h0 : d.commPresc t false c (x false) = m false <;>
    by_cases h1 : d.commPresc t true c (x true) = m true
  · rw [ite_true_of (heq_iff.mpr ⟨h0, h1⟩), ite_true_of h0, ite_true_of h1]; ring
  · rw [ite_false_of (fun h ↦ h1 (heq_iff.mp h).2), ite_true_of h0, ite_false_of h1]; ring
  · rw [ite_false_of (fun h ↦ h0 (heq_iff.mp h).1), ite_false_of h0]; ring
  · rw [ite_false_of (fun h ↦ h0 (heq_iff.mp h).1), ite_false_of h0]; ring

/-- Exact transition probability of an individual `(some xObs, m)` common-information extension
under `rolloutAfter`. -/
lemma probCommonAfter_append_some_eq (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) (xObs : ∀ i : Bool, sys.State i) (m : Bool → CommAct) :
    sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t (appendCommonInfo c (some xObs) m) =
      sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) c *
        ((if (fun i ↦ d.commPresc t i c (xObs i)) = m then (1 : ℝ) else 0) *
          (if commOr m = 1 then 1 - pe else 0) *
          ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (xObs false)).toReal *
            (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (xObs true)).toReal)) := by
  classical
  rw [probCommonAfter_append_eq_sum sys]; congr 1
  rw [Finset.sum_eq_single xObs]
  · simp [toReal_channelPMF_some]
  · intro x _ hxne; simp [toReal_channelPMF_some, Ne.symm hxne]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- Exact conditional-probability matching for $Z^{\mathrm{er}}_t = \phi$ (`none`): summing
$P(C_{t^+} = (c, \phi, m))$ over $m \in \{0, 1\}^2$ and dividing by $P(C_t = c) > 0$ equals
`probErasureObsNone`. -/
theorem sum_probCommonAfter_none_div_eq_probErasureObsNone (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1)
    (hpos : 0 < sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) c) :
    (∑ m : Bool → CommAct,
        sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t (appendCommonInfo c none m)) /
      sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) c =
      sys.probErasureObsNone pe
        (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
        (fun i ↦ d.commPresc t i c) := by
  simp_rw [sys.probCommonAfter_append_none_eq]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (ne_of_gt hpos),
    sys.probErasureObsNone_eq_sum_commAct]

/-- Exact conditional-probability matching for $Z^{\mathrm{er}}_t = (x^1, x^2)$ (`some xObs`):
summing $P(C_{t^+} = (c, \mathrm{some}\,x_{\mathrm{obs}}, m))$ over $m \in \{0, 1\}^2$ and dividing
by $P(C_t = c) > 0$ equals `probErasureObsSome`. -/
theorem sum_probCommonAfter_some_div_eq_probErasureObsSome (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) (xObs : ∀ i : Bool, sys.State i)
    (hpos : 0 < sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) c) :
    (∑ m : Bool → CommAct,
        sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t (appendCommonInfo c (some xObs) m)) /
      sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) c =
      sys.probErasureObsSome pe
        (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
        (fun i ↦ d.commPresc t i c) xObs := by
  classical
  simp_rw [sys.probCommonAfter_append_some_eq]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (ne_of_gt hpos),
    Finset.sum_eq_single (fun i ↦ d.commPresc t i c (xObs i)), probErasureObsSome_def]
  · rw [ite_true_of rfl, one_mul]
    by_cases hc : commOr (fun i ↦ d.commPresc t i c (xObs i)) = 1
    · rw [ite_true_of hc, ite_true_of hc]; ring
    · rw [ite_false_of hc, ite_false_of hc]; ring
  · intro m _ hm
    rw [ite_false_of (Ne.symm hm)]; ring
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-! ### Repaired Erasure Dynamic Program and Exact Optimality -/

/-- Exact repaired coordinator dynamic program value function $V_k(\pi^1, \pi^2)$ before
communication at 0-indexed stage $k \le T$, defined by backward recursion on remaining horizon
$r = T - k$. At stage $t$, the $Z^{\mathrm{er}}_t = \phi$ (`none`) continuation sums over all
four realized communication-action pairs $m \in \{0, 1\}^2$, each transitioning to the
$m$-dependent post-communication belief $\eta^{\mathrm{er}}_t(\pi, \gamma, \phi, m)$. -/
noncomputable def erasureDPValueBeforeAux (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) :
    ∀ (r k : ℕ), k + r = T → (∀ i : Bool, PMF (sys.State i)) → ℝ
  | 0, _, _, _ => 0
  | r + 1, k, hkr, π =>
      let hk : k < T := by omega
      let t : Fin T := ⟨k, hk⟩
      let VAfter : (∀ i : Bool, PMF (sys.State i)) → ℝ := fun πPlus ↦
        Finset.univ.inf' Finset.univ_nonempty
          fun lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i ↦
            (∑ x : ∀ i : Bool, sys.State i,
                sys.controlCost t x (fun i ↦ lam i (x i)) *
                  ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) +
              erasureDPValueBeforeAux pe hpe0 hpe1 ρ r (k + 1) (by omega)
                (fun i ↦ sys.betaUpdate i t (πPlus i) (lam i))
      Finset.univ.inf' Finset.univ_nonempty
        fun γ : ∀ i : Bool, CommPrescription sys.State i ↦
          (∑ x : ∀ i : Bool, sys.State i,
              ρ x * (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
                ((π false (x false)).toReal * (π true (x true)).toReal)) +
            (∑ m : Bool → CommAct,
                ((if commOr m = 1 then pe else 1) *
                  ∏ i : Bool, sys.prescMatchMass i (π i) (γ i) (m i)) *
                  VAfter (fun i ↦ sys.etaErasure i (π i) (γ i) none (m i))) +
            ∑ xObs : ∀ i : Bool, sys.State i,
              sys.probErasureObsSome pe π γ xObs * VAfter (fun i ↦ PMF.pure (xObs i))

private lemma erasureDPValueBeforeAux_eq_of_eq (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) {r₁ r₂ k : ℕ} (hr : r₁ = r₂)
    (hkr₁ : k + r₁ = T) (hkr₂ : k + r₂ = T) (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.erasureDPValueBeforeAux pe hpe0 hpe1 ρ r₁ k hkr₁ π =
      sys.erasureDPValueBeforeAux pe hpe0 hpe1 ρ r₂ k hkr₂ π := by
  subst hr; rfl

/-- Repaired erasure-channel coordinator value function $V_k(\pi^1, \pi^2)$ before communication at
step $k \le T$ with erasure probability $p_e \in [0, 1]$ and state-dependent communication cost
$\rho$. -/
noncomputable def erasureDPValueBefore (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (k : ℕ) (hk : k ≤ T)
    (π : ∀ i : Bool, PMF (sys.State i)) : ℝ :=
  sys.erasureDPValueBeforeAux pe hpe0 hpe1 ρ (T - k) k (Nat.add_sub_of_le hk) π

/-- Repaired erasure-channel coordinator value function $V_{t^+}(\pi^1, \pi^2)$ after communication
at stage $t \in \mathrm{Fin}\,T$ with erasure probability $p_e \in [0, 1]$ and state-dependent
communication cost $\rho$. -/
noncomputable def erasureDPValueAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i ↦
      (∑ x : ∀ i : Bool, sys.State i,
          sys.controlCost t x (fun i ↦ lam i (x i)) *
            ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) +
        sys.erasureDPValueBefore pe hpe0 hpe1 ρ (t.1 + 1) t.isLt
          (fun i ↦ sys.betaUpdate i t (πPlus i) (lam i))

/-- One-step control Bellman objective $Q_{t^+}(\pi^+, \lambda)$ inside `erasureDPValueAfter`. -/
noncomputable def erasureDPQAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i))
    (lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i) : ℝ :=
  (∑ x : ∀ i : Bool, sys.State i,
      sys.controlCost t x (fun i ↦ lam i (x i)) *
        ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) +
    sys.erasureDPValueBefore pe hpe0 hpe1 ρ (t.1 + 1) t.isLt
      (fun i ↦ sys.betaUpdate i t (πPlus i) (lam i))

/-- Unfolding formula for `erasureDPQAfter`. -/
lemma erasureDPQAfter_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i))
    (lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i) :
    sys.erasureDPQAfter pe hpe0 hpe1 ρ t πPlus lam =
      (∑ x : ∀ i : Bool, sys.State i,
          sys.controlCost t x (fun i ↦ lam i (x i)) *
            ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) +
        sys.erasureDPValueBefore pe hpe0 hpe1 ρ (t.1 + 1) t.isLt
          (fun i ↦ sys.betaUpdate i t (πPlus i) (lam i)) := rfl

/-- One-step communication Bellman objective $Q_t(\pi, \gamma)$ inside `erasureDPValueBefore`,
explicitly summing the `none` continuation over all $m \in \{0, 1\}^2$. -/
noncomputable def erasureDPQBefore (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) : ℝ :=
  (∑ x : ∀ i : Bool, sys.State i,
      ρ x * (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
        ((π false (x false)).toReal * (π true (x true)).toReal)) +
    (∑ m : Bool → CommAct,
        ((if commOr m = 1 then pe else 1) *
          ∏ i : Bool, sys.prescMatchMass i (π i) (γ i) (m i)) *
          sys.erasureDPValueAfter pe hpe0 hpe1 ρ t
            (fun i ↦ sys.etaErasure i (π i) (γ i) none (m i))) +
    ∑ xObs : ∀ i : Bool, sys.State i,
      sys.probErasureObsSome pe π γ xObs *
        sys.erasureDPValueAfter pe hpe0 hpe1 ρ t (fun i ↦ PMF.pure (xObs i))

/-- Unfolding formula for `erasureDPQBefore`. -/
lemma erasureDPQBefore_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.erasureDPQBefore pe hpe0 hpe1 ρ t π γ =
      (∑ x : ∀ i : Bool, sys.State i,
          ρ x * (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
            ((π false (x false)).toReal * (π true (x true)).toReal)) +
        (∑ m : Bool → CommAct,
            ((if commOr m = 1 then pe else 1) *
              ∏ i : Bool, sys.prescMatchMass i (π i) (γ i) (m i)) *
              sys.erasureDPValueAfter pe hpe0 hpe1 ρ t
                (fun i ↦ sys.etaErasure i (π i) (γ i) none (m i))) +
        ∑ xObs : ∀ i : Bool, sys.State i,
          sys.probErasureObsSome pe π γ xObs *
            sys.erasureDPValueAfter pe hpe0 hpe1 ρ t (fun i ↦ PMF.pure (xObs i)) := rfl

/-- Terminal boundary condition $V_{T+1}(\pi^1, \pi^2) = 0$. -/
@[simp, grind =]
lemma erasureDPValueBefore_last (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.erasureDPValueBefore pe hpe0 hpe1 ρ T (le_refl T) π = 0 := by
  unfold erasureDPValueBefore
  rw [erasureDPValueBeforeAux_eq_of_eq sys pe hpe0 hpe1 ρ (Nat.sub_self T)
    (Nat.add_sub_of_le (le_refl T)) (Nat.add_zero T) π]; rfl

/-- Unfolding formula for `erasureDPValueAfter` in terms of `erasureDPQAfter`. -/
lemma erasureDPValueAfter_eq_inf (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) :
    sys.erasureDPValueAfter pe hpe0 hpe1 ρ t πPlus =
      Finset.univ.inf' Finset.univ_nonempty (sys.erasureDPQAfter pe hpe0 hpe1 ρ t πPlus) := rfl

/-- Upper bound `erasureDPValueAfter ≤ erasureDPQAfter` at any control prescription pair. -/
lemma erasureDPValueAfter_le (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i))
    (lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i) :
    sys.erasureDPValueAfter pe hpe0 hpe1 ρ t πPlus ≤
      sys.erasureDPQAfter pe hpe0 hpe1 ρ t πPlus lam := by
  rw [sys.erasureDPValueAfter_eq_inf]; exact Finset.inf'_le _ (Finset.mem_univ lam)

/-- Greatest-lower-bound property of `erasureDPValueAfter` over control prescription pairs. -/
lemma le_erasureDPValueAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) {c : ℝ}
    (h : ∀ lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i,
      c ≤ sys.erasureDPQAfter pe hpe0 hpe1 ρ t πPlus lam) :
    c ≤ sys.erasureDPValueAfter pe hpe0 hpe1 ρ t πPlus := by
  rw [sys.erasureDPValueAfter_eq_inf]; exact Finset.le_inf' _ _ fun lam _ ↦ h lam

/-- One-step Bellman recursion for `erasureDPValueBefore` at step $k < T$ in terms of
`erasureDPQBefore`. -/
lemma erasureDPValueBefore_step (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) {k : ℕ} (hk : k < T)
    (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.erasureDPValueBefore pe hpe0 hpe1 ρ k (Nat.le_of_lt hk) π =
      Finset.univ.inf' Finset.univ_nonempty (sys.erasureDPQBefore pe hpe0 hpe1 ρ ⟨k, hk⟩ π) := by
  unfold erasureDPValueBefore
  rw [erasureDPValueBeforeAux_eq_of_eq sys pe hpe0 hpe1 ρ (r₂ := (T - (k + 1)) + 1) (by omega)
    (Nat.add_sub_of_le (Nat.le_of_lt hk)) (by omega) π]; rfl

/-- Upper bound `erasureDPValueBefore ≤ erasureDPQBefore` at any communication prescription
pair. -/
lemma erasureDPValueBefore_step_le (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) {k : ℕ} (hk : k < T)
    (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.erasureDPValueBefore pe hpe0 hpe1 ρ k (Nat.le_of_lt hk) π ≤
      sys.erasureDPQBefore pe hpe0 hpe1 ρ ⟨k, hk⟩ π γ := by
  rw [sys.erasureDPValueBefore_step pe hpe0 hpe1 ρ hk π]
  exact Finset.inf'_le _ (Finset.mem_univ γ)

/-- Greatest-lower-bound property of `erasureDPValueBefore` over communication prescription
pairs. -/
lemma le_erasureDPValueBefore_step (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) {k : ℕ} (hk : k < T)
    (π : ∀ i : Bool, PMF (sys.State i)) {c : ℝ}
    (h : ∀ γ : ∀ i : Bool, CommPrescription sys.State i,
      c ≤ sys.erasureDPQBefore pe hpe0 hpe1 ρ ⟨k, hk⟩ π γ) :
    c ≤ sys.erasureDPValueBefore pe hpe0 hpe1 ρ k (Nat.le_of_lt hk) π := by
  rw [sys.erasureDPValueBefore_step pe hpe0 hpe1 ρ hk π]
  exact Finset.le_inf' _ _ fun γ _ ↦ h γ

/-- Chosen Bellman-minimizing communication prescription pair at `(t, π)`. -/
noncomputable def optErasureCommRule (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (π : ∀ i : Bool, PMF (sys.State i)) :
    ∀ i : Bool, CommPrescription sys.State i :=
  Classical.choose
    (Finset.exists_mem_eq_inf' Finset.univ_nonempty (sys.erasureDPQBefore pe hpe0 hpe1 ρ t π))

/-- Chosen Bellman-minimizing control prescription pair at `(t, πPlus)`. -/
noncomputable def optErasureCtrlRule (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) :
    ∀ i : Bool, CtrlPrescription sys.State sys.Action i :=
  Classical.choose
    (Finset.exists_mem_eq_inf' Finset.univ_nonempty (sys.erasureDPQAfter pe hpe0 hpe1 ρ t πPlus))

/-- Optimality specification of `optErasureCommRule` achieving `erasureDPValueBefore`. -/
lemma optErasureCommRule_spec (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.erasureDPQBefore pe hpe0 hpe1 ρ t π (sys.optErasureCommRule pe hpe0 hpe1 ρ t π) =
      sys.erasureDPValueBefore pe hpe0 hpe1 ρ t.1 (Nat.le_of_lt t.isLt) π := by
  rw [sys.erasureDPValueBefore_step pe hpe0 hpe1 ρ t.isLt π]
  unfold optErasureCommRule
  exact (Classical.choose_spec
    (Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (sys.erasureDPQBefore pe hpe0 hpe1 ρ t π))).2.symm

/-- Optimality specification of `optErasureCtrlRule` achieving `erasureDPValueAfter`. -/
lemma optErasureCtrlRule_spec (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) :
    sys.erasureDPQAfter pe hpe0 hpe1 ρ t πPlus (sys.optErasureCtrlRule pe hpe0 hpe1 ρ t πPlus) =
      sys.erasureDPValueAfter pe hpe0 hpe1 ρ t πPlus := by
  rw [sys.erasureDPValueAfter_eq_inf]
  unfold optErasureCtrlRule
  exact (Classical.choose_spec
    (Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (sys.erasureDPQAfter pe hpe0 hpe1 ρ t πPlus))).2.symm

/-- Recursive belief trajectory generated by any belief-feedback prescription policy `(γRule,
lamRule)`. -/
noncomputable def feedbackBeliefBefore
    (γRule : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (lamRule : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i) :
    ∀ (k : ℕ), k ≤ T → CommonInfoBefore sys.State k → ∀ i : Bool, PMF (sys.State i)
  | 0, _, _ => sys.initDist
  | k + 1, hk, c =>
      let cPrev : CommonInfoBefore sys.State k := (Fin.init c.1, Fin.init c.2)
      let πPrev := feedbackBeliefBefore γRule lamRule k (Nat.le_of_succ_le hk) cPrev
      let γ := γRule ⟨k, hk⟩ πPrev
      let πPlus : ∀ i : Bool, PMF (sys.State i) :=
        fun i ↦ sys.etaErasure i (πPrev i) (γ i) (c.1 (Fin.last k)) (c.2 (Fin.last k) i)
      let lam := lamRule ⟨k, hk⟩ πPlus
      fun i ↦ sys.betaUpdate i ⟨k, hk⟩ (πPlus i) (lam i)

/-- Post-communication belief generated by `(γRule, lamRule)`. -/
noncomputable def feedbackBeliefAfter
    (γRule : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (lamRule : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) :
    ∀ i : Bool, PMF (sys.State i) :=
  let cPrev : CommonInfoBefore sys.State t.1 := (Fin.init cPlus.1, Fin.init cPlus.2)
  let πPrev := sys.feedbackBeliefBefore γRule lamRule t.1 (Nat.le_of_lt t.isLt) cPrev
  let γ := γRule t πPrev
  fun i ↦ sys.etaErasure i (πPrev i) (γ i) (cPlus.1 (Fin.last t.1)) (cPlus.2 (Fin.last t.1) i)

/-- Coordinator strategy induced by belief-feedback prescription rules `(γRule, lamRule)`. -/
noncomputable def coordinatorStrategyOfFeedback
    (γRule : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (lamRule : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i) :
    CoordinatorStrategy sys.State sys.Action T where
  commPresc t i c :=
    γRule t (sys.feedbackBeliefBefore γRule lamRule t.1 (Nat.le_of_lt t.isLt) c) i
  ctrlPresc t i cPlus :=
    lamRule t (sys.feedbackBeliefAfter γRule lamRule t cPlus) i

private lemma coordBeliefBefore_coordinatorStrategyOfFeedback
    (γRule : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (lamRule : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i) :
    ∀ {k : ℕ} (hk : k ≤ T) (c : CommonInfoBefore sys.State k) (i : Bool),
      sys.coordBeliefBefore (sys.coordinatorStrategyOfFeedback γRule lamRule) i k hk c =
        sys.feedbackBeliefBefore γRule lamRule k hk c i
  | 0, _, _, _ => rfl
  | k + 1, hk, c, i => by
      have ih := coordBeliefBefore_coordinatorStrategyOfFeedback γRule lamRule
        (Nat.le_of_succ_le hk) (Fin.init c.1, Fin.init c.2) i
      change sys.betaUpdate i ⟨k, hk⟩
          (sys.etaErasure i
            (sys.coordBeliefBefore (sys.coordinatorStrategyOfFeedback γRule lamRule) i k
              (Nat.le_of_succ_le hk) (Fin.init c.1, Fin.init c.2))
            (γRule ⟨k, hk⟩ (sys.feedbackBeliefBefore γRule lamRule k (Nat.le_of_succ_le hk)
              (Fin.init c.1, Fin.init c.2)) i)
            (c.1 (Fin.last k)) (c.2 (Fin.last k) i))
          (lamRule ⟨k, hk⟩ (sys.feedbackBeliefAfter γRule lamRule ⟨k, hk⟩ c) i) = _
      rw [ih]; rfl

private lemma coordBeliefAfter_coordinatorStrategyOfFeedback
    (γRule : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (lamRule : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) (i : Bool) :
    sys.coordBeliefAfter (sys.coordinatorStrategyOfFeedback γRule lamRule) i t cPlus =
      sys.feedbackBeliefAfter γRule lamRule t cPlus i := by
  rw [coordBeliefAfter_def, coordBeliefBefore_coordinatorStrategyOfFeedback sys]; rfl

/-- Bellman-greedy optimal coordinator strategy for the erasure channel and state-dependent
communication cost $\rho$, selecting the minimizing prescriptions from `erasureDPValueBefore` and
`erasureDPValueAfter` at the recursive coordinator beliefs. -/
noncomputable def optErasureCoordinatorStrategy (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) :
    CoordinatorStrategy sys.State sys.Action T :=
  sys.coordinatorStrategyOfFeedback
    (sys.optErasureCommRule pe hpe0 hpe1 ρ)
    (sys.optErasureCtrlRule pe hpe0 hpe1 ρ)

/-- Stage expected cost of a coordinator strategy `d` decomposed in terms of common-information
probabilities and coordinator beliefs. -/
private lemma stageExpectedStateDepCost_coord_eq (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T) :
    sys.stageExpectedStateDepCost pe hpe0 hpe1 ρ d.toJointStrategy t =
      (∑ c : CommonInfoBefore sys.State t.1,
          sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) c *
            ∑ x : ∀ i : Bool, sys.State i,
              ρ x * (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then (1 : ℝ) else 0) *
                ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
                  (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal)) +
        ∑ cPlus : CommonInfoAfter sys.State t.1,
          sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus *
            ∑ x : ∀ i : Bool, sys.State i,
              sys.controlCost t x (fun i ↦ d.ctrlPresc t i cPlus (x i)) *
                ((sys.coordBeliefAfter d false t cPlus (x false)).toReal *
                  (sys.coordBeliefAfter d true t cPlus (x true)).toReal) := by
  classical
  rw [stageExpectedStateDepCost_def]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [add_comm]; congr 1
  · have hcomm :
        (∑ τ : TrajAfter sys.State sys.Action t.1,
            (sys.rolloutAfter pe hpe0 hpe1 d.toJointStrategy t τ).toReal *
              (ρ τ.currJointState * (if commOr τ.currCommAct = 1 then 1 else 0))) =
          ∑ τ₀ : TrajBefore sys.State sys.Action t.1,
            (sys.rolloutBefore pe hpe0 hpe1 d.toJointStrategy t.1 (Nat.le_of_lt t.isLt) τ₀).toReal *
              (ρ τ₀.currJointState *
                (if commOr (fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i)) = 1
                 then 1 else 0)) := by
      simp_rw [rolloutAfter_def, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun τ₀ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)), ENNReal.toReal_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
      simp_rw [mul_assoc]; rw [← Finset.mul_sum]; congr 1
      let m₀ : Bool → CommAct := fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i)
      let g : CommMsg sys.State → TrajAfter sys.State sys.Action t.1 := fun z ↦
        (fun i ↦ ((τ₀.1 i).1, Fin.snoc (τ₀.1 i).2
          (d.ctrlPresc t i (appendCommonInfo τ₀.2 z m₀) (τ₀.currJointState i))),
          appendCommonInfo τ₀.2 z m₀)
      have hmap : ∀ τ : TrajAfter sys.State sys.Action t.1,
          (sys.stepCommCtrl pe hpe0 hpe1 d.toJointStrategy t τ₀ τ).toReal *
              (ρ τ.currJointState * (if commOr τ.currCommAct = 1 then 1 else 0)) =
            ∑ z : CommMsg sys.State,
              (if τ = g z then (channelPMF pe hpe0 hpe1 τ₀.currJointState m₀ z).toReal else 0) *
                (ρ τ.currJointState * (if commOr τ.currCommAct = 1 then 1 else 0)) := fun τ ↦ by
        rw [stepCommCtrl_def, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun z _ ↦ by split_ifs; exacts [PMF.apply_ne_top _ _, by simp]),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        congr 1; dsimp only
        by_cases heq : τ = g z
        · rw [ite_true_of heq]; split_ifs with h1; exacts [rfl, absurd heq h1]
        · rw [ite_false_of heq]; split_ifs with h1; exacts [absurd h1 heq, ENNReal.toReal_zero]
      simp_rw [hmap]; rw [Finset.sum_comm]
      have hconst : ∀ z : CommMsg sys.State,
          (∑ τ : TrajAfter sys.State sys.Action t.1,
            (if τ = g z then (channelPMF pe hpe0 hpe1 τ₀.currJointState m₀ z).toReal else 0) *
              (ρ τ.currJointState * (if commOr τ.currCommAct = 1 then 1 else 0))) =
            (channelPMF pe hpe0 hpe1 τ₀.currJointState m₀ z).toReal *
              (ρ τ₀.currJointState * (if commOr m₀ = 1 then 1 else 0)) := fun z ↦ by
        rw [Finset.sum_eq_single (g z)]
        · have hm : (g z).currCommAct = m₀ := funext fun b ↦ by
            simp [g, TrajAfter.currCommAct_apply]
          have hx : (g z).currJointState = τ₀.currJointState := rfl
          rw [ite_true_of rfl, hm, hx]
        · intro τ _ hne; rw [ite_false_of hne, zero_mul]
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      simp_rw [hconst, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rfl
    rw [hcomm]
    have hgroup :
        (∑ τ₀ : TrajBefore sys.State sys.Action t.1,
            (sys.rolloutBefore pe hpe0 hpe1 d.toJointStrategy t.1 (Nat.le_of_lt t.isLt) τ₀).toReal *
              (ρ τ₀.currJointState *
                (if commOr (fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i)) = 1
                 then 1 else 0))) =
          ∑ c : CommonInfoBefore sys.State t.1,
            ∑ x : ∀ i : Bool, sys.State i,
              sys.probJointStateCommonBefore pe hpe0 hpe1 d.toJointStrategy
                  (Nat.le_of_lt t.isLt) x c *
                (ρ x * (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then 1 else 0)) := by
      have hprobJoint : ∀ (c : CommonInfoBefore sys.State t.1) (x : ∀ i : Bool, sys.State i),
          sys.probJointStateCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) x c =
            ∑ τ₀ : TrajBefore sys.State sys.Action t.1,
              if (x, c) = (τ₀.currJointState, τ₀.2) then
                (sys.rolloutBefore pe hpe0 hpe1 d.toJointStrategy t.1
                  (Nat.le_of_lt t.isLt) τ₀).toReal
              else 0 := fun c x ↦ by
        rw [sys.probJointStateCommonBefore_def, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun τ _ ↦ by split_ifs; exacts [PMF.apply_ne_top _ _, by simp])]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      simp_rw [hprobJoint, Finset.sum_mul]
      conv_rhs => enter [2, c]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
      rw [Finset.sum_eq_single τ₀.2]
      · rw [Finset.sum_eq_single τ₀.currJointState]
        · rw [ite_true_of rfl]
        · intro x _ hxne
          rw [ite_false_of (fun h : (x, τ₀.2) = _ ↦ hxne (Prod.mk.inj h).1), zero_mul]
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      · intro c _ hcne
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [ite_false_of (fun h : (x, c) = _ ↦ hcne (Prod.mk.inj h).2), zero_mul]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    rw [hgroup]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [probJointStateCommonBefore_eq_mul_coord sys]; ring
  · have hctrl :
        (∑ τ : TrajAfter sys.State sys.Action t.1,
            (sys.rolloutAfter pe hpe0 hpe1 d.toJointStrategy t τ).toReal *
              sys.controlCost t τ.currJointState τ.currJointAction) =
          ∑ cPlus : CommonInfoAfter sys.State t.1,
            ∑ x : ∀ i : Bool, sys.State i,
              sys.probJointStateCommonAfter pe hpe0 hpe1 d.toJointStrategy t x cPlus *
                sys.controlCost t x (fun i ↦ d.ctrlPresc t i cPlus (x i)) := by
      have hprobJoint : ∀ (cPlus : CommonInfoAfter sys.State t.1) (x : ∀ i : Bool, sys.State i),
          sys.probJointStateCommonAfter pe hpe0 hpe1 d.toJointStrategy t x cPlus =
            ∑ τ : TrajAfter sys.State sys.Action t.1,
              if (x, cPlus) = (τ.currJointState, τ.2) then
                (sys.rolloutAfter pe hpe0 hpe1 d.toJointStrategy t τ).toReal
              else 0 := fun cPlus x ↦ by
        rw [sys.probJointStateCommonAfter_def, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun τ _ ↦ by split_ifs; exacts [PMF.apply_ne_top _ _, by simp])]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      simp_rw [hprobJoint, Finset.sum_mul]
      conv_rhs => enter [2, cPlus]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_eq_single τ.2]
      · rw [Finset.sum_eq_single τ.currJointState]
        · rw [ite_true_of rfl]
          by_cases hact : τ.currJointAction = fun i ↦ d.ctrlPresc t i τ.2 (τ.currJointState i)
          · rw [hact]
          · have hzero : (sys.rolloutAfter pe hpe0 hpe1 d.toJointStrategy t τ).toReal = 0 := by
              change sys.probAfter pe hpe0 hpe1 d.toJointStrategy t τ.1 τ.2 = 0
              rw [sys.probAfter_eq_mul_weights]
              have hex : ∃ i : Bool,
                  τ.currJointAction i ≠ d.ctrlPresc t i τ.2 (τ.currJointState i) := by
                by_contra hall; push Not at hall; exact hact (funext hall)
              rcases hex with ⟨i, hi⟩
              have hl0 : sys.localWeightAfter i (d.toJointStrategy i) t (τ.1 i) τ.2 = 0 := by
                rw [sys.localWeightAfter_eq]; dsimp only
                have hne : (τ.1 i).2 (Fin.last t.1) ≠
                    (d.toJointStrategy i).ctrl t (((τ.1 i).1, Fin.init (τ.1 i).2), τ.2) := by
                  simpa [TrajAfter.currJointAction_apply, TrajAfter.currJointState_apply] using hi
                rw [ite_false_of hne, mul_zero]
              cases i <;> [rw [hl0, mul_zero, zero_mul]; rw [hl0, mul_zero]]
            rw [hzero, zero_mul, zero_mul]
        · intro x _ hxne
          rw [ite_false_of (fun h : (x, τ.2) = _ ↦ hxne (Prod.mk.inj h).1), zero_mul]
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      · intro cPlus _ hcne
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [ite_false_of (fun h : (x, cPlus) = _ ↦ hcne (Prod.mk.inj h).2), zero_mul]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    rw [hctrl]
    refine Finset.sum_congr rfl fun cPlus _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [probJointStateCommonAfter_eq_mul_coord sys]; ring

/-- Conservation of common-information probability across the plant transition step:
$P(C_{t+1} = c^+) = P(C_{t^+} = c^+)$. -/
private lemma probCommonBefore_succ_eq_probCommonAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probCommonBefore pe hpe0 hpe1 σ t.isLt cPlus =
      sys.probCommonAfter pe hpe0 hpe1 σ t cPlus := by
  rw [sys.probCommonBefore_eq_mul_sums, sys.probCommonAfter_eq_mul_sums,
    sys.sumLocalWeightBefore_succ_eq_sumLocalWeightAfter false (σ false) t cPlus,
    sys.sumLocalWeightBefore_succ_eq_sumLocalWeightAfter true (σ true) t cPlus]

/-- Partitioning a sum over `CommonInfoAfter sys.State t.1` into prior common info `c`, message
`z`, and communication action pair `m`. -/
private lemma sum_commonInfoAfter_eq {α : Type*} [AddCommMonoid α] (t : ℕ)
    (f : CommonInfoAfter sys.State t → α) :
    (∑ cPlus : CommonInfoAfter sys.State t, f cPlus) =
      ∑ c : CommonInfoBefore sys.State t,
        ((∑ m : Bool → CommAct, f (appendCommonInfo c none m)) +
          ∑ xObs : ∀ i : Bool, sys.State i,
            ∑ m : Bool → CommAct, f (appendCommonInfo c (some xObs) m)) := by
  let e : (CommonInfoBefore sys.State t × CommMsg sys.State × (Bool → CommAct)) ≃
      CommonInfoAfter sys.State t :=
    { toFun := fun ⟨c, z, m⟩ ↦ appendCommonInfo c z m
      invFun := fun cPlus ↦
        ((Fin.init cPlus.1, Fin.init cPlus.2), cPlus.1 (Fin.last t), cPlus.2 (Fin.last t))
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp [appendCommonInfo_def] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_option]; rfl

/-- One-step weighted evaluation of `erasureDPQBefore` along `probCommonAfter`. -/
private lemma sum_probCommonAfter_valueAfter_eq (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (V : (∀ i : Bool, PMF (sys.State i)) → ℝ) :
    (∑ cPlus : CommonInfoAfter sys.State t.1,
        sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus *
          V (fun i ↦ sys.coordBeliefAfter d i t cPlus)) =
      ∑ c : CommonInfoBefore sys.State t.1,
        sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) c *
          ((∑ m : Bool → CommAct,
              ((if commOr m = 1 then pe else 1) *
                ∏ i : Bool, sys.prescMatchMass i
                  (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
                  (d.commPresc t i c) (m i)) *
                V (fun i ↦ sys.etaErasure i
                  (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
                  (d.commPresc t i c) none (m i))) +
            ∑ xObs : ∀ i : Bool, sys.State i,
              sys.probErasureObsSome pe
                (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
                (fun i ↦ d.commPresc t i c) xObs *
                V (fun i ↦ PMF.pure (xObs i))) := by
  classical
  rw [sum_commonInfoAfter_eq sys]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_add]; congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sys.probCommonAfter_append_none_eq]
    have hbel : (fun i ↦ sys.coordBeliefAfter d i t (appendCommonInfo c none m)) =
        fun i ↦ sys.etaErasure i (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
          (d.commPresc t i c) none (m i) := funext fun i ↦ by simp [coordBeliefAfter_def]
    rw [hbel, mul_assoc]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xObs _ ↦ ?_
    have hbel : ∀ m : Bool → CommAct,
        (fun i ↦ sys.coordBeliefAfter d i t (appendCommonInfo c (some xObs) m)) =
          fun i ↦ PMF.pure (xObs i) := fun m ↦ funext fun i ↦ by simp [coordBeliefAfter_def]
    simp_rw [hbel, sys.probCommonAfter_append_some_eq]
    rw [Finset.sum_eq_single (fun i ↦ d.commPresc t i c (xObs i)), probErasureObsSome_def]
    · rw [ite_true_of rfl, one_mul]
      by_cases hc : commOr (fun i ↦ d.commPresc t i c (xObs i)) = 1
      · rw [ite_true_of hc, ite_true_of hc]; ring
      · rw [ite_false_of hc, ite_false_of hc]; ring
    · intro m _ hm
      rw [ite_false_of (Ne.symm hm)]; ring
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma sum_probCommonBefore_qBefore_eq (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T) :
    (∑ c : CommonInfoBefore sys.State t.1,
        sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) c *
          sys.erasureDPQBefore pe hpe0 hpe1 ρ t
            (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
            (fun i ↦ d.commPresc t i c)) =
      (∑ c : CommonInfoBefore sys.State t.1,
          sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) c *
            ∑ x : ∀ i : Bool, sys.State i,
              ρ x * (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then (1 : ℝ) else 0) *
                ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
                  (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal)) +
        ∑ cPlus : CommonInfoAfter sys.State t.1,
          sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus *
            sys.erasureDPValueAfter pe hpe0 hpe1 ρ t
              (fun i ↦ sys.coordBeliefAfter d i t cPlus) := by
  rw [sum_probCommonAfter_valueAfter_eq sys pe hpe0 hpe1 d t
      (sys.erasureDPValueAfter pe hpe0 hpe1 ρ t), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [← mul_add, erasureDPQBefore, add_assoc]

private lemma sum_probCommonAfter_qAfter_eq (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T) :
    (∑ cPlus : CommonInfoAfter sys.State t.1,
        sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus *
          sys.erasureDPQAfter pe hpe0 hpe1 ρ t
            (fun i ↦ sys.coordBeliefAfter d i t cPlus)
            (fun i ↦ d.ctrlPresc t i cPlus)) =
      (∑ cPlus : CommonInfoAfter sys.State t.1,
          sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus *
            ∑ x : ∀ i : Bool, sys.State i,
              sys.controlCost t x (fun i ↦ d.ctrlPresc t i cPlus (x i)) *
                ((sys.coordBeliefAfter d false t cPlus (x false)).toReal *
                  (sys.coordBeliefAfter d true t cPlus (x true)).toReal)) +
        ∑ cNext : CommonInfoBefore sys.State (t.1 + 1),
          sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy t.isLt cNext *
            sys.erasureDPValueBefore pe hpe0 hpe1 ρ (t.1 + 1) t.isLt
              (fun i ↦ sys.coordBeliefBefore d i (t.1 + 1) t.isLt cNext) := by
  simp_rw [erasureDPQAfter, mul_add, Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun cPlus _ ↦ ?_
  rw [probCommonBefore_succ_eq_probCommonAfter sys pe hpe0 hpe1 d.toJointStrategy t cPlus]
  have hbel : (fun i ↦ sys.betaUpdate i t (sys.coordBeliefAfter d i t cPlus)
      (d.ctrlPresc t i cPlus)) = fun i ↦ sys.coordBeliefBefore d i (t.1 + 1) t.isLt cPlus :=
    funext fun i ↦ (sys.coordBeliefBefore_succ d i t cPlus).symm
  rw [hbel]

/-- Backward induction lower bound: for any coordinator strategy `d` and remaining horizon $r$,
the expected value of `erasureDPValueBefore` at stage $k$ is at most the remaining expected cost
from stage $k$ to $T - 1$. -/
private lemma erasureDPValueBefore_weighted_le_remaining (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) :
    ∀ (r k : ℕ) (hkr : k + r = T),
      (∑ c : CommonInfoBefore sys.State k,
          sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (by omega) c *
            sys.erasureDPValueBefore pe hpe0 hpe1 ρ k (by omega)
              (fun i ↦ sys.coordBeliefBefore d i k (by omega) c)) ≤
        ∑ j : Fin r,
          sys.stageExpectedStateDepCost pe hpe0 hpe1 ρ d.toJointStrategy ⟨k + j.1, by omega⟩
  | 0, k, hkr => by
      have hkT : k = T := by omega
      subst hkT; simp [erasureDPValueBefore_last]
  | r + 1, k, hkr => by
      have hk : k < T := by omega
      let t : Fin T := ⟨k, hk⟩
      have ih := erasureDPValueBefore_weighted_le_remaining pe hpe0 hpe1 ρ d r (k + 1) (by omega)
      have hVBefore_le :
          (∑ c : CommonInfoBefore sys.State k,
              sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt hk) c *
                sys.erasureDPValueBefore pe hpe0 hpe1 ρ k (Nat.le_of_lt hk)
                  (fun i ↦ sys.coordBeliefBefore d i k (Nat.le_of_lt hk) c)) ≤
            ∑ c : CommonInfoBefore sys.State k,
              sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt hk) c *
                sys.erasureDPQBefore pe hpe0 hpe1 ρ t
                  (fun i ↦ sys.coordBeliefBefore d i k (Nat.le_of_lt hk) c)
                  (fun i ↦ d.commPresc t i c) :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
          (sys.erasureDPValueBefore_step_le pe hpe0 hpe1 ρ hk _ _)
          (probCommonBefore_nonneg sys pe hpe0 hpe1 _ _ c)
      have hQBefore := sum_probCommonBefore_qBefore_eq sys pe hpe0 hpe1 ρ d t
      have hVAfter_le :
          (∑ cPlus : CommonInfoAfter sys.State k,
              sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus *
                sys.erasureDPValueAfter pe hpe0 hpe1 ρ t
                  (fun i ↦ sys.coordBeliefAfter d i t cPlus)) ≤
            ∑ cPlus : CommonInfoAfter sys.State k,
              sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus *
                sys.erasureDPQAfter pe hpe0 hpe1 ρ t
                  (fun i ↦ sys.coordBeliefAfter d i t cPlus)
                  (fun i ↦ d.ctrlPresc t i cPlus) :=
        Finset.sum_le_sum fun cPlus _ ↦ mul_le_mul_of_nonneg_left
          (sys.erasureDPValueAfter_le pe hpe0 hpe1 ρ t _ _)
          (probCommonAfter_nonneg sys pe hpe0 hpe1 _ t cPlus)
      have hQAfter := sum_probCommonAfter_qAfter_eq sys pe hpe0 hpe1 ρ d t
      rw [Fin.sum_univ_succ]
      have hstage_shift :
          (∑ j : Fin r,
              sys.stageExpectedStateDepCost pe hpe0 hpe1 ρ d.toJointStrategy
                ⟨k + j.succ.1, by omega⟩) =
            ∑ j : Fin r,
              sys.stageExpectedStateDepCost pe hpe0 hpe1 ρ d.toJointStrategy
                ⟨k + 1 + j.1, by omega⟩ :=
        Finset.sum_congr rfl fun j _ ↦ congr_arg _ (by ext; simp only [Fin.val_succ]; omega)
      have h0 : (⟨k + (0 : Fin (r + 1)).1, by omega⟩ : Fin T) = t := by
        ext; dsimp only [Fin.val_zero, t]; omega
      rw [h0, hstage_shift, stageExpectedStateDepCost_coord_eq sys pe hpe0 hpe1 ρ d t]; linarith

/-- Backward induction equality for `optErasureCoordinatorStrategy`: at every stage $k \le T$, the
expected value of `erasureDPValueBefore` equals the remaining expected cost under
`optErasureCoordinatorStrategy`. -/
private lemma erasureDPValueBefore_weighted_eq_opt_remaining (pe : ℝ) (hpe0 : 0 ≤ pe)
    (hpe1 : pe ≤ 1) (ρ : (∀ i : Bool, sys.State i) → ℝ) :
    ∀ (r k : ℕ) (hkr : k + r = T),
      (∑ c : CommonInfoBefore sys.State k,
          sys.probCommonBefore pe hpe0 hpe1
              (sys.optErasureCoordinatorStrategy pe hpe0 hpe1 ρ).toJointStrategy (by omega) c *
            sys.erasureDPValueBefore pe hpe0 hpe1 ρ k (by omega)
              (fun i ↦ sys.coordBeliefBefore
                (sys.optErasureCoordinatorStrategy pe hpe0 hpe1 ρ) i k (by omega) c)) =
        ∑ j : Fin r,
          sys.stageExpectedStateDepCost pe hpe0 hpe1 ρ
            (sys.optErasureCoordinatorStrategy pe hpe0 hpe1 ρ).toJointStrategy
            ⟨k + j.1, by omega⟩
  | 0, k, hkr => by
      have hkT : k = T := by omega
      subst hkT; simp [erasureDPValueBefore_last]
  | r + 1, k, hkr => by
      let dOpt := sys.optErasureCoordinatorStrategy pe hpe0 hpe1 ρ
      have hk : k < T := by omega
      let t : Fin T := ⟨k, hk⟩
      have ih := erasureDPValueBefore_weighted_eq_opt_remaining pe hpe0 hpe1 ρ r (k + 1) (by omega)
      have hcomm_eq : ∀ c : CommonInfoBefore sys.State k,
          sys.erasureDPValueBefore pe hpe0 hpe1 ρ k (Nat.le_of_lt hk)
              (fun i ↦ sys.coordBeliefBefore dOpt i k (Nat.le_of_lt hk) c) =
            sys.erasureDPQBefore pe hpe0 hpe1 ρ t
              (fun i ↦ sys.coordBeliefBefore dOpt i k (Nat.le_of_lt hk) c)
              (fun i ↦ dOpt.commPresc t i c) := fun c ↦ by
        have hbel : (fun i ↦ sys.coordBeliefBefore dOpt i k (Nat.le_of_lt hk) c) =
            sys.feedbackBeliefBefore
              (sys.optErasureCommRule pe hpe0 hpe1 ρ)
              (sys.optErasureCtrlRule pe hpe0 hpe1 ρ) k (Nat.le_of_lt hk) c :=
          funext fun i ↦ coordBeliefBefore_coordinatorStrategyOfFeedback sys _ _
            (Nat.le_of_lt hk) c i
        have hd : (fun i ↦ dOpt.commPresc t i c) =
            sys.optErasureCommRule pe hpe0 hpe1 ρ t
              (fun i ↦ sys.coordBeliefBefore dOpt i k (Nat.le_of_lt hk) c) := by rw [hbel]; rfl
        rw [hd, sys.optErasureCommRule_spec]
      have hctrl_eq : ∀ cPlus : CommonInfoAfter sys.State k,
          sys.erasureDPValueAfter pe hpe0 hpe1 ρ t (fun i ↦ sys.coordBeliefAfter dOpt i t cPlus) =
            sys.erasureDPQAfter pe hpe0 hpe1 ρ t (fun i ↦ sys.coordBeliefAfter dOpt i t cPlus)
              (fun i ↦ dOpt.ctrlPresc t i cPlus) := fun cPlus ↦ by
        have hbel : (fun i ↦ sys.coordBeliefAfter dOpt i t cPlus) =
            sys.feedbackBeliefAfter
              (sys.optErasureCommRule pe hpe0 hpe1 ρ)
              (sys.optErasureCtrlRule pe hpe0 hpe1 ρ) t cPlus :=
          funext fun i ↦ coordBeliefAfter_coordinatorStrategyOfFeedback sys _ _ t cPlus i
        have hd : (fun i ↦ dOpt.ctrlPresc t i cPlus) =
            sys.optErasureCtrlRule pe hpe0 hpe1 ρ t
              (fun i ↦ sys.coordBeliefAfter dOpt i t cPlus) := by rw [hbel]; rfl
        rw [hd, sys.optErasureCtrlRule_spec]
      rw [Fin.sum_univ_succ]
      have hstage_shift :
          (∑ j : Fin r,
              sys.stageExpectedStateDepCost pe hpe0 hpe1 ρ dOpt.toJointStrategy
                ⟨k + j.succ.1, by omega⟩) =
            ∑ j : Fin r,
              sys.stageExpectedStateDepCost pe hpe0 hpe1 ρ dOpt.toJointStrategy
                ⟨k + 1 + j.1, by omega⟩ :=
        Finset.sum_congr rfl fun j _ ↦ congr_arg _ (by ext; simp only [Fin.val_succ]; omega)
      have h0 : (⟨k + (0 : Fin (r + 1)).1, by omega⟩ : Fin T) = t := by
        ext; dsimp only [Fin.val_zero, t]; omega
      rw [Finset.sum_congr rfl fun c _ ↦ congr_arg _ (hcomm_eq c),
        sum_probCommonBefore_qBefore_eq sys pe hpe0 hpe1 ρ dOpt t]
      simp_rw [hctrl_eq]
      rw [sum_probCommonAfter_qAfter_eq sys pe hpe0 hpe1 ρ dOpt t, h0, hstage_shift,
        stageExpectedStateDepCost_coord_eq sys pe hpe0 hpe1 ρ dOpt t, ← add_assoc, ih]

/-- At initial stage $0$, the unique empty common-information history has probability $1$. -/
lemma probCommonBefore_zero_eq_one (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (c : CommonInfoBefore sys.State 0) :
    sys.probCommonBefore pe hpe0 hpe1 σ (Nat.zero_le T) c = 1 := by
  rw [sys.probCommonBefore_eq_mul_sums, channelTraceWeight_zero, one_mul]
  have hsum : ∀ i : Bool,
      sys.sumLocalWeightBefore i (σ i) (Nat.zero_le T) c = 1 := fun i ↦ by
    rw [sys.sumLocalWeightBefore_eq]
    let e : sys.State i ≃ LocalHistBefore sys.State sys.Action i 0 :=
      { toFun := fun x0 ↦ (fun _ ↦ x0, Fin.elim0)
        invFun := fun hi ↦ hi.1 0
        left_inv := fun _ ↦ rfl
        right_inv := fun hi ↦ Prod.ext (by ext j; fin_cases j; rfl) (by ext j; exact Fin.elim0 j) }
    rw [← Equiv.sum_comp e]; simp_rw [sys.localWeightBefore_zero_eq]
    exact PMF.sum_toReal_eq_one (sys.initDist i)
  rw [hsum false, hsum true, mul_one]

/-- The Bellman-greedy coordinator strategy `optErasureCoordinatorStrategy` achieves exact expected
cost equal to `erasureDPValueBefore ... 0 _ sys.initDist`. -/
theorem coordExpectedStateDepCost_optErasureCoordinatorStrategy_eq
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) :
    sys.coordExpectedStateDepCost pe hpe0 hpe1 ρ
        (sys.optErasureCoordinatorStrategy pe hpe0 hpe1 ρ) =
      sys.erasureDPValueBefore pe hpe0 hpe1 ρ 0 (Nat.zero_le T) sys.initDist := by
  have h0 := erasureDPValueBefore_weighted_eq_opt_remaining sys pe hpe0 hpe1 ρ T 0 (zero_add T)
  have hcUnique : ∀ c : CommonInfoBefore sys.State 0, c = (Fin.elim0, Fin.elim0) :=
    fun c ↦ Prod.ext (by ext x; exact Fin.elim0 x) (by ext x; exact Fin.elim0 x)
  rw [Finset.sum_eq_single (Fin.elim0, Fin.elim0)] at h0
  · rw [sys.probCommonBefore_zero_eq_one, one_mul] at h0
    have hbel : (fun i ↦ sys.coordBeliefBefore
        (sys.optErasureCoordinatorStrategy pe hpe0 hpe1 ρ) i 0 (Nat.zero_le T)
        (Fin.elim0, Fin.elim0)) = sys.initDist := rfl
    rw [hbel] at h0
    rw [coordExpectedStateDepCost_def, ← CoordinatorStrategy.toJointStrategy_def,
      expectedStateDepTotalCost_def, h0]
    exact (Finset.sum_congr rfl fun j _ ↦ congr_arg _ (Fin.ext (Nat.zero_add j.1))).symm
  · intro c _ hcne; exact absurd (hcUnique c) hcne
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- Lower bound of the repaired erasure dynamic program over every `CoordinatorStrategy`:
$V_1(P_{X^1_1}, P_{X^2_1}) \le J(d)$ for all $d$. -/
theorem erasureDPValueBefore_le_coordExpectedStateDepCost
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) :
    sys.erasureDPValueBefore pe hpe0 hpe1 ρ 0 (Nat.zero_le T) sys.initDist ≤
      sys.coordExpectedStateDepCost pe hpe0 hpe1 ρ d := by
  have h0 := erasureDPValueBefore_weighted_le_remaining sys pe hpe0 hpe1 ρ d T 0 (zero_add T)
  have hcUnique : ∀ c : CommonInfoBefore sys.State 0, c = (Fin.elim0, Fin.elim0) :=
    fun c ↦ Prod.ext (by ext x; exact Fin.elim0 x) (by ext x; exact Fin.elim0 x)
  rw [Finset.sum_eq_single (Fin.elim0, Fin.elim0)] at h0
  · rw [sys.probCommonBefore_zero_eq_one, one_mul] at h0
    have hbel : (fun i ↦ sys.coordBeliefBefore d i 0 (Nat.zero_le T) (Fin.elim0, Fin.elim0)) =
        sys.initDist := rfl
    rw [hbel] at h0
    rw [coordExpectedStateDepCost_def, ← CoordinatorStrategy.toJointStrategy_def,
      expectedStateDepTotalCost_def]
    exact h0.trans_eq (Finset.sum_congr rfl fun j _ ↦ congr_arg _ (Fin.ext (Nat.zero_add j.1)))
  · intro c _ hcne; exact absurd (hcUnique c) hcne
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- **Global Optimality of the Repaired Erasure Dynamic Program**: for every erasure probability
$p_e \in [0, 1]$, every state-dependent communication cost $\rho$, and every full-history joint
strategy $\sigma$, the Bellman-greedy coordinator strategy `optErasureCoordinatorStrategy` achieves
expected cumulative cost at most that of $\sigma$. -/
theorem expectedStateDepTotalCost_optErasureCoordinatorStrategy_le
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (σ : JointStrategy sys.State sys.Action T) :
    sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ
        (sys.optErasureCoordinatorStrategy pe hpe0 hpe1 ρ).toJointStrategy ≤
      sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ σ := by
  obtain ⟨s, hs⟩ := sys.exists_simplifiedJointStrategy_le_stateDep pe hpe0 hpe1 ρ σ
  let d : CoordinatorStrategy sys.State sys.Action T := coordinatorEquivSimplified.symm s
  have hd_eq : sys.coordExpectedStateDepCost pe hpe0 hpe1 ρ d =
      sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ s.toJointStrategy := by
    simp [coordExpectedStateDepCost_def, d]
  have hopt := sys.coordExpectedStateDepCost_optErasureCoordinatorStrategy_eq pe hpe0 hpe1 ρ
  have hle := sys.erasureDPValueBefore_le_coordExpectedStateDepCost pe hpe0 hpe1 ρ d
  change sys.coordExpectedStateDepCost pe hpe0 hpe1 ρ
      (sys.optErasureCoordinatorStrategy pe hpe0 hpe1 ρ) ≤ _
  linarith

/-- Constant-$\rho$ specialization of the repaired erasure dynamic program value function before
communication. -/
noncomputable def erasureConstDPValueBefore (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1) (ρ : ℝ)
    (k : ℕ) (hk : k ≤ T) (π : ∀ i : Bool, PMF (sys.State i)) : ℝ :=
  sys.erasureDPValueBefore pe hpe0 hpe1 (fun _ ↦ ρ) k hk π

/-- Constant-$\rho$ global optimality of `optErasureCoordinatorStrategy` over all full-history
joint strategies. -/
theorem expectedTotalCost_optErasureCoordinatorStrategy_le
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1) (ρ : ℝ)
    (σ : JointStrategy sys.State sys.Action T) :
    sys.expectedTotalCost pe hpe0 hpe1 ρ
        (sys.optErasureCoordinatorStrategy pe hpe0 hpe1 (fun _ ↦ ρ)).toJointStrategy ≤
      sys.expectedTotalCost pe hpe0 hpe1 ρ σ :=
  sys.expectedStateDepTotalCost_optErasureCoordinatorStrategy_le pe hpe0 hpe1 (fun _ ↦ ρ) σ

/-- At $p_e = 0$ (noiseless channel), the sum over $m \in \{0, 1\}^2$ in `erasureDPValueBefore`
collapses to the single silent term $m = (0, 0)$ using `etaNoiseless`. -/
theorem erasureDPValueBefore_zero_step (ρ : (∀ i : Bool, sys.State i) → ℝ)
    {k : ℕ} (hk : k < T) (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.erasureDPValueBefore 0 le_rfl zero_le_one ρ k (Nat.le_of_lt hk) π =
      Finset.univ.inf' Finset.univ_nonempty
        fun γ : ∀ i : Bool, CommPrescription sys.State i ↦
          (∑ x : ∀ i : Bool, sys.State i,
              ρ x * (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
                ((π false (x false)).toReal * (π true (x true)).toReal)) +
            ((∏ i : Bool, sys.prescMatchMass i (π i) (γ i) 0) *
              sys.erasureDPValueAfter 0 le_rfl zero_le_one ρ ⟨k, hk⟩
                (fun i ↦ sys.etaNoiseless i (π i) (γ i) none)) +
            ∑ xObs : ∀ i : Bool, sys.State i,
              sys.probErasureObsSome 0 π γ xObs *
                sys.erasureDPValueAfter 0 le_rfl zero_le_one ρ ⟨k, hk⟩
                  (fun i ↦ PMF.pure (xObs i)) := by
  rw [sys.erasureDPValueBefore_step 0 le_rfl zero_le_one ρ hk π]
  refine congr_arg (Finset.univ.inf' Finset.univ_nonempty) (funext fun γ ↦ ?_)
  rw [erasureDPQBefore]; congr 2
  rw [Finset.sum_eq_single (fun _ ↦ (0 : CommAct))]
  · have hm0 : commOr (fun _ : Bool ↦ (0 : CommAct)) = 0 := by decide
    simp [hm0, etaErasure_zero]
  · intro m _ hmne
    have hm1 : commOr m = 1 := by
      rcases commOr_eq_zero_or_one m with h0 | h1
      · exact absurd (funext fun i ↦ by
          cases i <;> [exact (commOr_eq_zero_iff.mp h0).1; exact (commOr_eq_zero_iff.mp h0).2]) hmne
      · exact h1
    simp [hm1]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- At $p_e = 0$ (noiseless channel), the repaired pre-communication erasure DP value function
collapses to the noiseless dynamic program value function `stateDepDPValueBefore`. -/
theorem erasureDPValueBefore_zero (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (k : ℕ) (hk : k ≤ T) (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.erasureDPValueBefore 0 le_rfl zero_le_one ρ k hk π =
      sys.stateDepDPValueBefore ρ k hk π := by
  suffices h : ∀ (r k : ℕ) (hk : k ≤ T), T - k = r → ∀ π : ∀ i : Bool, PMF (sys.State i),
      sys.erasureDPValueBefore 0 le_rfl zero_le_one ρ k hk π =
        sys.stateDepDPValueBefore ρ k hk π from h (T - k) k hk rfl π
  intro r
  induction r with
  | zero =>
    intro k hk hr π; have hkT : k = T := by omega
    subst hkT; rw [erasureDPValueBefore_last, stateDepDPValueBefore_last]
  | succ r ih =>
    intro k hk hr π; have hklt : k < T := by omega
    have hafter : ∀ πPlus : ∀ i : Bool, PMF (sys.State i),
        sys.erasureDPValueAfter 0 le_rfl zero_le_one ρ ⟨k, hklt⟩ πPlus =
          sys.stateDepDPValueAfter ρ ⟨k, hklt⟩ πPlus := fun πPlus ↦ by
      rw [erasureDPValueAfter_eq_inf, stateDepDPValueAfter_eq]
      refine congr_arg (Finset.univ.inf' Finset.univ_nonempty) (funext fun lam ↦ ?_)
      rw [erasureDPQAfter_def, ih (k + 1) hklt (by omega)]
    rw [sys.erasureDPValueBefore_zero_step ρ hklt π, sys.stateDepDPValueBefore_lt ρ hklt π]
    refine congr_arg (Finset.univ.inf' Finset.univ_nonempty) (funext fun γ ↦ ?_)
    have hsome : ∀ xObs : ∀ i : Bool, sys.State i,
        sys.probErasureObsSome 0 π γ xObs = sys.probNoiselessObsSome π γ xObs := fun xObs ↦ by
      simp only [probErasureObsSome_def, probNoiselessObsSome_def, sub_zero, one_mul]
    simp_rw [← probNoiselessObsNone_eq_prod_prescMatchMass, hafter, hsome]

/-- At $p_e = 0$ (noiseless channel), the repaired post-communication erasure DP value function
collapses to the noiseless dynamic program value function `stateDepDPValueAfter`. -/
theorem erasureDPValueAfter_zero (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) :
    sys.erasureDPValueAfter 0 le_rfl zero_le_one ρ t πPlus =
      sys.stateDepDPValueAfter ρ t πPlus := by
  rw [erasureDPValueAfter_eq_inf, stateDepDPValueAfter_eq]
  refine congr_arg (Finset.univ.inf' Finset.univ_nonempty) (funext fun lam ↦ ?_)
  rw [erasureDPQAfter_def, sys.erasureDPValueBefore_zero ρ (t.1 + 1) t.isLt]

end TwoAgentCommMDP

end Papers.arxiv_2104_10923
