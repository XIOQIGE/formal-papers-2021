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
public import Papers.arxiv_2104_10923.ErasureDP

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
# Counterexamples to Omitting Communication Actions from the Erasure Update and Dynamic Program

This module formalizes two concrete multi-state counterexamples accompanying Section 5
(`Coordinator.tex`, lines 178–225) and Appendix D.3 (`AN_App_erasure.tex`, lines 278–354) of
Sudhakara, Kartik, Jain, and Nayyar, "Optimal communication and control strategies in a multi-agent
MDP problem" (`arXiv:2104.10923v1`), under standard Lean axioms. Every state, action, and
disturbance carrier in both counterexamples has cardinality at least $2$, with full-support uniform
initial priors and disturbances and nontrivial controlled stochastic transitions.

## Main declarations

- `Papers.arxiv_2104_10923.erasureBeliefCounterexampleMDP`,
  `Papers.arxiv_2104_10923.erasureBeliefCounterexampleStrategy`,
  `Papers.arxiv_2104_10923.erasure_beliefUpdate_without_commAct_counterexample`: concrete
  two-agent MDP with binary state, action, and disturbance spaces showing that for $p_e = 1/2 > 0$,
  the post-communication posterior $\Pi^1_{t^+}$ given $C_{t^+} = (Z^{\mathrm{er}}_{1:t},
  M^{1,2}_{1:t})$ cannot be expressed as any function of $(\Pi^1_t, \Gamma^1_t, Z^{\mathrm{er}}_t)$
  alone without $M^1_t$.
- `Papers.arxiv_2104_10923.erasureSinglePosteriorMDP`,
  `Papers.arxiv_2104_10923.erasureZOnlyPosterior`,
  `Papers.arxiv_2104_10923.singlePosteriorNoneDPValue`,
  `Papers.arxiv_2104_10923.erasure_singlePosteriorDP_counterexample`: concrete two-agent MDP
  (with state spaces $\mathrm{Fin}\,3$ and $\mathrm{Fin}\,2$, action spaces $\mathrm{Fin}\,2$ and
  $\mathrm{Fin}\,3$, and disturbance spaces $\mathrm{Fin}\,2$) showing that the true minimum
  expected total cost over all full-history strategies is $1 / 6$, whereas both single-posterior
  readings of the $Z^{\mathrm{er}}_t = \phi$ continuation (using `etaNoiseless` or marginalizing
  out $M^{1,2}_t$ via `erasureZOnlyPosterior`) yield strictly different values ($0$ and $1 / 3$,
  respectively).

## Source correspondence

- `Coordinator.tex`:
  - Lemma 4 (``, lines 178–188):
    `erasure_beliefUpdate_without_commAct_counterexample`.
  - Theorem 2 (``, lines 208–225):
    `erasure_singlePosteriorDP_counterexample`.
- `AN_App_erasure.tex`:
  - Appendix D.3 (``, eq. (132) on line 323 vs. summary display on line 329).

## Formalization notes

In `arXiv:2104.10923v1`, Lemma 4 (`Coordinator.tex`, ``, line 181) and the
summary display in Appendix D.3 (`AN_App_erasure.tex`, line 329) write the erasure belief update as
$\eta^{\mathrm{er}_i}_t(\Pi^i_t, \Gamma^i_t, Z^{\mathrm{er}}_t)$ without $M^i_t$, and Theorem 2
(`Coordinator.tex`, ``, lines 217–220) writes a single $Z^{\mathrm{er}}_t = \phi$
continuation term in $V_t(\pi^1, \pi^2)$ rather than summing over $m \in \{0, 1\}^2$. Because
$C_{t^+} = (Z^{\mathrm{er}}_{1:t}, M^{1,2}_{1:t})$ contains $M^{1,2}_t$, the post-communication
posterior depends on $M^i_t$ when $Z^{\mathrm{er}}_t = \phi$ and $p_e > 0$ (matching eq. (132) of
Appendix D.3), and collapsing the $Z^{\mathrm{er}}_t = \phi$ branch to a single posterior alters
the dynamic program value, as verified below.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

/-! ### Uniform Finite Priors -/

/-- Uniform probability mass function on `Fin 2`. -/
noncomputable def unifFin2PMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private lemma toReal_unifFin2PMF (x : Fin 2) : (unifFin2PMF x).toReal = 1 / 2 := by
  rw [unifFin2PMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num)]

/-- Uniform probability mass function on `Fin 3`. -/
noncomputable def unifFin3PMF : PMF (Fin 3) :=
  PMF.ofFintype (fun _ : Fin 3 ↦ ENNReal.ofReal (1 / 3)) (by
    rw [Fin.sum_univ_three, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private lemma toReal_unifFin3PMF (x : Fin 3) : (unifFin3PMF x).toReal = 1 / 3 := by
  rw [unifFin3PMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num)]

/-! ### First Counterexample: Post-Communication Belief Depends on Communication Actions -/

/-- Binary local state spaces `Fin 2` for both agents in `erasureBeliefCounterexampleMDP`. -/
abbrev ErasureBeliefState (_ : Bool) : Type := Fin 2

/-- Binary local control action spaces `Fin 2` for both agents in
`erasureBeliefCounterexampleMDP`. -/
abbrev ErasureBeliefAction (_ : Bool) : Type := Fin 2

/-- Concrete 1-stage `TwoAgentCommMDP` where both agents have binary state, action, and disturbance
spaces `Fin 2`, uniform initial state and disturbance distributions `unifFin2PMF`, additive mod-$2$
controlled stochastic dynamics `x + u + w`, and state-matching stage control cost. -/
noncomputable def erasureBeliefCounterexampleMDP : TwoAgentCommMDP.{0} 1 where
  State := ErasureBeliefState
  Action := ErasureBeliefAction
  Disturb _ := Fin 2
  stateFintype _ := inferInstance
  stateNonempty _ := ⟨0⟩
  actionFintype _ := inferInstance
  actionNonempty _ := ⟨0⟩
  disturbFintype _ := inferInstance
  initDist _ := unifFin2PMF
  disturbDist _ := unifFin2PMF
  dyn _ _ x u w := x + u + w
  controlCost _ x u := if x false = u false ∧ x true = u true then 0 else 1

/-- Coordinator strategy on `erasureBeliefCounterexampleMDP` where agent 1 uses the identity
communication prescription ($\gamma^1(0) = 0, \gamma^1(1) = 1$), agent 2 stays silent
($\gamma^2 \equiv 0$), and both agents apply the identity control prescription. -/
def erasureBeliefCounterexampleStrategy :
    CoordinatorStrategy erasureBeliefCounterexampleMDP.State
      erasureBeliefCounterexampleMDP.Action 1 where
  commPresc _ i _ := Bool.rec id (fun _ ↦ 0) i
  ctrlPresc _ _ _ x := x

/-- On `erasureBeliefCounterexampleMDP` with erasure probability $p_e = 1/2$ and coordinator
strategy `erasureBeliefCounterexampleStrategy`, the two post-communication common-information
histories $c^+_0 = (\phi, (0, 0))$ and $c^+_1 = (\phi, (1, 0))$ both occur with strictly positive
probability ($1/2$ and $1/4$ respectively) and share the same pre-communication belief $\Pi^1_1$,
prescription $\Gamma^1_1$, and erased channel output $Z^{\mathrm{er}}_1 = \phi$, yet induce
distinct posteriors $P(X^1_1 = 0 \mid c^+_0) = 1$ and $P(X^1_1 = 0 \mid c^+_1) = 0$. Consequently,
no update map $\eta(\pi^1, \gamma^1, z)$ omitting $m^1$ can represent the post-communication belief
on all positive-probability realizations. -/
theorem erasure_beliefUpdate_without_commAct_counterexample :
    let sys := erasureBeliefCounterexampleMDP
    let d := erasureBeliefCounterexampleStrategy
    let c0 : CommonInfoBefore sys.State 0 := (Fin.elim0, Fin.elim0)
    let cPlus₀ : CommonInfoAfter sys.State 0 := appendCommonInfo c0 none (Bool.rec 0 0)
    let cPlus₁ : CommonInfoAfter sys.State 0 := appendCommonInfo c0 none (Bool.rec 1 0)
    sys.probCommonAfter (1 / 2) (by norm_num) (by norm_num) d.toJointStrategy 0 cPlus₀ = 1 / 2 ∧
    sys.probCommonAfter (1 / 2) (by norm_num) (by norm_num) d.toJointStrategy 0 cPlus₁ = 1 / 4 ∧
    sys.condAgentStateProbAfter (1 / 2) (by norm_num) (by norm_num)
      d.toJointStrategy 0 false (0 : Fin 2) cPlus₀ = 1 ∧
    sys.condAgentStateProbAfter (1 / 2) (by norm_num) (by norm_num)
      d.toJointStrategy 0 false (0 : Fin 2) cPlus₁ = 0 ∧
    ¬ ∃ η : PMF (Fin 2) → CommPrescription sys.State false → CommMsg sys.State → PMF (Fin 2),
      ∀ cPlus : CommonInfoAfter sys.State 0,
        0 < sys.probCommonAfter (1 / 2) (by norm_num) (by norm_num) d.toJointStrategy 0 cPlus →
        ∀ x : Fin 2,
          sys.condAgentStateProbAfter (1 / 2) (by norm_num) (by norm_num)
            d.toJointStrategy 0 false x cPlus =
          (η (sys.initDist false) (d.commPresc 0 false c0) (cPlus.1 (Fin.last 0)) x).toReal := by
  intro sys d c0 cPlus₀ cPlus₁
  have hmass_f0 : sys.prescMatchMass false (sys.initDist false) (d.commPresc 0 false c0) 0 =
      1 / 2 := by
    rw [TwoAgentCommMDP.prescMatchMass_def]
    change ∑ x : Fin 2, (if x = 0 then (1 : ℝ) else 0) * (unifFin2PMF x).toReal = 1 / 2
    rw [Fin.sum_univ_two]
    simp [toReal_unifFin2PMF]
  have hmass_f1 : sys.prescMatchMass false (sys.initDist false) (d.commPresc 0 false c0) 1 =
      1 / 2 := by
    rw [TwoAgentCommMDP.prescMatchMass_def]
    change ∑ x : Fin 2, (if x = 1 then (1 : ℝ) else 0) * (unifFin2PMF x).toReal = 1 / 2
    rw [Fin.sum_univ_two]
    simp [toReal_unifFin2PMF]
  have hmass_t0 : sys.prescMatchMass true (sys.initDist true) (d.commPresc 0 true c0) 0 = 1 := by
    rw [TwoAgentCommMDP.prescMatchMass_def]
    change ∑ x : Fin 2, (if (0 : CommAct) = 0 then (1 : ℝ) else 0) * (unifFin2PMF x).toReal = 1
    rw [Fin.sum_univ_two]
    simp [toReal_unifFin2PMF]
    norm_num
  have hbel0 : ∀ i : Bool,
      sys.coordBeliefBefore d i (0 : Fin 1).1 (Nat.le_of_lt (0 : Fin 1).isLt) c0 =
        sys.initDist i := fun _ ↦ rfl
  have hp0 : sys.probCommonAfter (1 / 2) (by norm_num) (by norm_num) d.toJointStrategy 0 cPlus₀ =
      1 / 2 := by
    rw [sys.probCommonAfter_append_none_eq, sys.probCommonBefore_zero_eq_one, one_mul,
      Fintype.prod_bool, hbel0 true, hbel0 false, hmass_t0, hmass_f0]
    have hcor : commOr (Bool.rec (0 : CommAct) (0 : CommAct)) = 0 := by decide
    simp only [hcor]
    norm_num
  have hp1 : sys.probCommonAfter (1 / 2) (by norm_num) (by norm_num) d.toJointStrategy 0 cPlus₁ =
      1 / 4 := by
    rw [sys.probCommonAfter_append_none_eq, sys.probCommonBefore_zero_eq_one, one_mul,
      Fintype.prod_bool, hbel0 true, hbel0 false, hmass_t0, hmass_f1]
    have hcor : commOr (Bool.rec (1 : CommAct) (0 : CommAct)) = 1 := by decide
    simp only [hcor, ↓reduceIte]
    norm_num
  have hz0 : cPlus₀.1 (Fin.last 0) = none := by simp [cPlus₀, appendCommonInfo_fst]; rfl
  have hz1 : cPlus₁.1 (Fin.last 0) = none := by simp [cPlus₁, appendCommonInfo_fst]; rfl
  have hm0 : cPlus₀.2 (Fin.last 0) false = 0 := by simp [cPlus₀, appendCommonInfo_snd]; rfl
  have hm1 : cPlus₁.2 (Fin.last 0) false = 1 := by simp [cPlus₁, appendCommonInfo_snd]; rfl
  let z0 : sys.State false := (0 : Fin 2)
  have hcond0 : sys.condAgentStateProbAfter (1 / 2) (by norm_num) (by norm_num)
      d.toJointStrategy 0 false z0 cPlus₀ = 1 := by
    rw [← sys.toReal_coordBeliefAfter_eq_condAgentStateProb (1 / 2) (by norm_num) (by norm_num)
        d 0 false z0 cPlus₀ (by linarith),
      TwoAgentCommMDP.coordBeliefAfter_def]
    have hinit : (Fin.init cPlus₀.1, Fin.init cPlus₀.2) = c0 :=
      Prod.ext (funext fun j ↦ Fin.elim0 j) (funext fun j ↦ Fin.elim0 j)
    change (sys.etaErasure false
        (sys.coordBeliefBefore d false (0 : Fin 1).1 (Nat.le_of_lt (0 : Fin 1).isLt)
          (Fin.init cPlus₀.1, Fin.init cPlus₀.2))
        (d.commPresc 0 false (Fin.init cPlus₀.1, Fin.init cPlus₀.2))
        (cPlus₀.1 (Fin.last 0)) (cPlus₀.2 (Fin.last 0) false) z0).toReal = 1
    rw [hinit, hbel0 false, hz0, hm0,
      sys.toReal_etaErasure_none_of_pos false _ _ 0 (by linarith), hmass_f0]
    change ((if (0 : Fin 2) = 0 then (1 : ℝ) else 0) * (unifFin2PMF 0).toReal) / (1 / 2) = 1
    simp [toReal_unifFin2PMF]
  have hcond1 : sys.condAgentStateProbAfter (1 / 2) (by norm_num) (by norm_num)
      d.toJointStrategy 0 false z0 cPlus₁ = 0 := by
    rw [← sys.toReal_coordBeliefAfter_eq_condAgentStateProb (1 / 2) (by norm_num) (by norm_num)
        d 0 false z0 cPlus₁ (by linarith),
      TwoAgentCommMDP.coordBeliefAfter_def]
    have hinit : (Fin.init cPlus₁.1, Fin.init cPlus₁.2) = c0 :=
      Prod.ext (funext fun j ↦ Fin.elim0 j) (funext fun j ↦ Fin.elim0 j)
    change (sys.etaErasure false
        (sys.coordBeliefBefore d false (0 : Fin 1).1 (Nat.le_of_lt (0 : Fin 1).isLt)
          (Fin.init cPlus₁.1, Fin.init cPlus₁.2))
        (d.commPresc 0 false (Fin.init cPlus₁.1, Fin.init cPlus₁.2))
        (cPlus₁.1 (Fin.last 0)) (cPlus₁.2 (Fin.last 0) false) z0).toReal = 0
    rw [hinit, hbel0 false, hz1, hm1,
      sys.toReal_etaErasure_none_of_pos false _ _ 1 (by linarith), hmass_f1]
    change ((if (0 : Fin 2) = 1 then (1 : ℝ) else 0) * (unifFin2PMF 0).toReal) / (1 / 2) = 0
    simp
  refine ⟨hp0, hp1, hcond0, hcond1, ?_⟩
  rintro ⟨η, hη⟩
  have h0 := hη cPlus₀ (by linarith) z0
  have h1 := hη cPlus₁ (by linarith) z0
  rw [hz0, hcond0] at h0
  rw [hz1, hcond1] at h1
  linarith

/-! ### Second Counterexample: Single-Posterior Erasure Bellman Equation -/

/-- Local state spaces for `erasureSinglePosteriorMDP`: `Fin 3` for agent 1 (`false`) and `Fin 2`
for agent 2 (`true`). -/
abbrev ErasureSingleState (i : Bool) : Type := Bool.rec (Fin 3) (Fin 2) i

/-- Local control action spaces for `erasureSinglePosteriorMDP`: `Fin 2` for agent 1 (`false`) and
`Fin 3` for agent 2 (`true`). -/
abbrev ErasureSingleAction (i : Bool) : Type := Bool.rec (Fin 2) (Fin 3) i

/-- Concrete 1-stage `TwoAgentCommMDP` where agent 1 has state space `Fin 3` with uniform prior
`unifFin3PMF` and action space `Fin 2`, agent 2 has state space `Fin 2` with uniform prior
`unifFin2PMF` and guesses agent 1's state via action $U^2_1 \in \mathrm{Fin}\,3$ (incurring $0$ if
$U^2_1 = X^1_1$ and $1$ otherwise), and both agents experience uniform `Fin 2` disturbances under
modular controlled transitions. -/
noncomputable def erasureSinglePosteriorMDP : TwoAgentCommMDP.{0} 1 where
  State := ErasureSingleState
  Action := ErasureSingleAction
  Disturb _ := Fin 2
  stateFintype i := by cases i <;> dsimp [ErasureSingleState] <;> infer_instance
  stateNonempty i := by cases i; exacts [⟨(0 : Fin 3)⟩, ⟨(0 : Fin 2)⟩]
  actionFintype i := by cases i <;> dsimp [ErasureSingleAction] <;> infer_instance
  actionNonempty i := by cases i; exacts [⟨(0 : Fin 2)⟩, ⟨(0 : Fin 3)⟩]
  disturbFintype _ := inferInstance
  initDist i := Bool.rec unifFin3PMF unifFin2PMF i
  disturbDist _ := unifFin2PMF
  dyn i _ x u w :=
    match i with
    | false => ⟨(x.1 + u.1 + w.1) % 3, Nat.mod_lt _ (by decide)⟩
    | true => ⟨(x.1 + u.1 + w.1) % 2, Nat.mod_lt _ (by decide)⟩
  controlCost _ x u := if u true = x false then 0 else 1

private def erasureSingleStateEquiv :
    (∀ i : Bool, erasureSinglePosteriorMDP.State i) ≃ Fin 3 × Fin 2 where
  toFun x := (x false, x true)
  invFun p i := Bool.rec p.1 p.2 i
  left_inv x := by funext i; cases i <;> rfl
  right_inv _ := rfl

/-- Decidable equality on `ErasureSingleState i` for each agent `i`. -/
local instance instDecidableEqErasureSingleState :
    ∀ i : Bool, DecidableEq (ErasureSingleState i)
  | false => inferInstanceAs (DecidableEq (Fin 3))
  | true => inferInstanceAs (DecidableEq (Fin 2))

/-- Decidable equality on `erasureSinglePosteriorMDP.State i` for each agent `i`. -/
local instance instDecidableEqErasureSingleMDPState (i : Bool) :
    DecidableEq (erasureSinglePosteriorMDP.State i) :=
  instDecidableEqErasureSingleState i

/-- Finite function-space instance for communication prescriptions on `TwoAgentCommMDP` states. -/
noncomputable local instance instFintypeCounterexampleCommPresc {T : ℕ}
    (sys : TwoAgentCommMDP T) (i : Bool) :
    Fintype (CommPrescription sys.State i) := by
  classical
  infer_instance

/-- Exact closed form for the post-communication value function $V_{1^+}(\pi^1, \pi^2)$ on
`erasureSinglePosteriorMDP`: agent 2 selects a most probable state in `Fin 3`, giving
$V_{1^+}(\pi^1, \pi^2) = 1 - \max_{a \in \mathrm{Fin}\,3} \pi^1(a)$ for every belief pair
`πPlus`. -/
private lemma erasureSinglePosteriorMDP_valueAfter_eq
    (πPlus : ∀ i : Bool, PMF (erasureSinglePosteriorMDP.State i)) :
    erasureSinglePosteriorMDP.erasureDPValueAfter (1 / 2) (by norm_num) (by norm_num)
      (fun _ ↦ 0) 0 πPlus =
      1 - max ((πPlus false (0 : Fin 3)).toReal)
            (max ((πPlus false (1 : Fin 3)).toReal) ((πPlus false (2 : Fin 3)).toReal)) := by
  let sys := erasureSinglePosteriorMDP
  have hpt_sum : (πPlus true (0 : Fin 2)).toReal + (πPlus true (1 : Fin 2)).toReal = 1 := by
    have hsum := PMF.sum_toReal_eq_one (πPlus true)
    change (∑ b : Fin 2, (πPlus true b).toReal) = 1 at hsum
    simpa [Fin.sum_univ_two] using hsum
  have hQ : ∀ lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i,
      sys.erasureDPQAfter (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0 πPlus lam =
        1 - ((πPlus true (0 : Fin 2)).toReal *
              (πPlus false (lam true (0 : Fin 2))).toReal +
            (πPlus true (1 : Fin 2)).toReal *
              (πPlus false (lam true (1 : Fin 2))).toReal) := by
    intro lam
    have hlast : sys.erasureDPValueBefore (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0)
        ((0 : Fin 1).1 + 1) (0 : Fin 1).isLt
        (fun i ↦ sys.betaUpdate i 0 (πPlus i) (lam i)) = 0 :=
      sys.erasureDPValueBefore_last (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) _
    rw [sys.erasureDPQAfter_def, hlast, add_zero,
      ← Equiv.sum_comp erasureSingleStateEquiv.symm, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin 2,
        (∑ a : Fin 3,
          sys.controlCost 0 (erasureSingleStateEquiv.symm (a, b))
              (fun i ↦ lam i (erasureSingleStateEquiv.symm (a, b) i)) *
            ((πPlus false (erasureSingleStateEquiv.symm (a, b) false)).toReal *
              (πPlus true (erasureSingleStateEquiv.symm (a, b) true)).toReal)) =
          (πPlus true b).toReal * (1 - (πPlus false (lam true b)).toReal) := by
      intro b
      let u_b : Fin 3 := lam true b
      have hterm : ∀ a : Fin 3,
          sys.controlCost 0 (erasureSingleStateEquiv.symm (a, b))
              (fun i ↦ lam i (erasureSingleStateEquiv.symm (a, b) i)) *
            ((πPlus false (erasureSingleStateEquiv.symm (a, b) false)).toReal *
              (πPlus true (erasureSingleStateEquiv.symm (a, b) true)).toReal) =
          (πPlus true b).toReal *
            ((πPlus false a).toReal - if a = u_b then (πPlus false a).toReal else 0) := by
        intro a
        change (if u_b = a then (0 : ℝ) else 1) *
            ((πPlus false a).toReal * (πPlus true b).toReal) = _
        by_cases ha : a = u_b
        · simp [ha]
        · simp [ha, Ne.symm ha]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hsum3 : (∑ a : Fin 3, (πPlus false a).toReal) = 1 := PMF.sum_toReal_eq_one (πPlus false)
      have hite : (∑ a : Fin 3, if a = u_b then (πPlus false a).toReal else 0) =
          (πPlus false u_b).toReal := by simp
      rw [hsum3, hite]
    simp_rw [hinner]
    change ∑ b : Fin 2, (πPlus true b).toReal * (1 - (πPlus false (lam true b)).toReal) = _
    rw [Fin.sum_univ_two]
    linarith
  refine le_antisymm ?_ ?_
  · have hle_u : ∀ u : Fin 3,
        sys.erasureDPValueAfter (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0 πPlus ≤
          1 - (πPlus false u).toReal := by
      intro u
      let lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i :=
        fun i ↦ Bool.rec (fun _ ↦ (0 : Fin 2)) (fun _ ↦ u) i
      refine (sys.erasureDPValueAfter_le (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0)
        0 πPlus lam).trans_eq ?_
      rw [hQ lam]
      calc
        1 - ((πPlus true (0 : Fin 2)).toReal * (πPlus false u).toReal +
            (πPlus true (1 : Fin 2)).toReal * (πPlus false u).toReal)
          = 1 - ((πPlus true (0 : Fin 2)).toReal + (πPlus true (1 : Fin 2)).toReal) *
              (πPlus false u).toReal := by ring
        _ = 1 - (πPlus false u).toReal := by rw [hpt_sum, one_mul]
    have h0 := hle_u 0
    have h1 := hle_u 1
    have h2 := hle_u 2
    rcases le_total ((πPlus false (1 : Fin 3)).toReal) ((πPlus false (2 : Fin 3)).toReal)
        with h12 | h21 <;>
      rcases le_total ((πPlus false (0 : Fin 3)).toReal)
        (max ((πPlus false (1 : Fin 3)).toReal) ((πPlus false (2 : Fin 3)).toReal))
        with h0m | hm0
    · rw [max_eq_right h0m, max_eq_right h12]; exact h2
    · rw [max_eq_left hm0]; exact h0
    · rw [max_eq_right h0m, max_eq_left h21]; exact h1
    · rw [max_eq_left hm0]; exact h0
  · refine sys.le_erasureDPValueAfter (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0 πPlus
      fun lam ↦ ?_
    rw [hQ lam]
    let M := max ((πPlus false (0 : Fin 3)).toReal)
      (max ((πPlus false (1 : Fin 3)).toReal) ((πPlus false (2 : Fin 3)).toReal))
    have hleM : ∀ u : Fin 3, (πPlus false u).toReal ≤ M := fun u ↦ by
      fin_cases u
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hp0_nn : 0 ≤ (πPlus true (0 : Fin 2)).toReal := ENNReal.toReal_nonneg
    have hp1_nn : 0 ≤ (πPlus true (1 : Fin 2)).toReal := ENNReal.toReal_nonneg
    have hb0 := mul_le_mul_of_nonneg_left (hleM (lam true (0 : Fin 2))) hp0_nn
    have hb1 := mul_le_mul_of_nonneg_left (hleM (lam true (1 : Fin 2))) hp1_nn
    have hsumM : (πPlus true (0 : Fin 2)).toReal * (πPlus false (lam true (0 : Fin 2))).toReal +
        (πPlus true (1 : Fin 2)).toReal * (πPlus false (lam true (1 : Fin 2))).toReal ≤ M :=
      calc
        _ ≤ (πPlus true (0 : Fin 2)).toReal * M + (πPlus true (1 : Fin 2)).toReal * M :=
          add_le_add hb0 hb1
        _ = ((πPlus true (0 : Fin 2)).toReal + (πPlus true (1 : Fin 2)).toReal) * M := by ring
        _ = M := by rw [hpt_sum, one_mul]
    exact sub_le_sub_left hsumM 1

private lemma erasureSinglePosteriorMDP_valueAfter_pure
    (xObs : ∀ i : Bool, erasureSinglePosteriorMDP.State i) :
    erasureSinglePosteriorMDP.erasureDPValueAfter (1 / 2) (by norm_num) (by norm_num)
      (fun _ ↦ 0) 0 (fun i ↦ PMF.pure (xObs i)) = 0 := by
  rw [erasureSinglePosteriorMDP_valueAfter_eq]
  let a : Fin 3 := xObs false
  change 1 - max ((PMF.pure a (0 : Fin 3)).toReal)
      (max ((PMF.pure a (1 : Fin 3)).toReal)
           ((PMF.pure a (2 : Fin 3)).toReal)) = 0
  generalize (a : Fin 3) = a'
  fin_cases a' <;> simp [PMF.pure_apply]

/-- Unnormalized joint probability $P(X_1 = x, Z^{\mathrm{er}}_1 = \phi)$ on
`erasureSinglePosteriorMDP` at erasure probability $p_e = 1/2$. -/
private noncomputable def singleJointNoneWeight
    (γ : ∀ i : Bool, CommPrescription erasureSinglePosteriorMDP.State i)
    (x : ∀ i : Bool, erasureSinglePosteriorMDP.State i) : ℝ :=
  (if commOr (fun j ↦ γ j (x j)) = 1 then (1 / 2 : ℝ) else 1) *
    ((erasureSinglePosteriorMDP.initDist false (x false)).toReal *
      (erasureSinglePosteriorMDP.initDist true (x true)).toReal)

private lemma sum_singleJointNoneWeight_eq
    (γ : ∀ i : Bool, CommPrescription erasureSinglePosteriorMDP.State i) :
    (∑ x : ∀ i : Bool, erasureSinglePosteriorMDP.State i, singleJointNoneWeight γ x) =
      erasureSinglePosteriorMDP.probErasureObsNone (1 / 2)
        erasureSinglePosteriorMDP.initDist γ := by
  rw [TwoAgentCommMDP.probErasureObsNone_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only [singleJointNoneWeight]
  have h01 := ite_both_zero_eq_one_sub_commOr (fun j ↦ γ j (x j))
  rcases commOr_eq_zero_or_one (fun j ↦ γ j (x j)) with h0 | h1
  · have hb := commOr_eq_zero_iff.mp h0
    simp [h0, hb.1, hb.2]
  · have hboth0 :
        (if γ false (x false) = 0 then (1 : ℝ) else 0) *
          (if γ true (x true) = 0 then (1 : ℝ) else 0) = 0 := by
      simpa [h1] using h01
    rw [hboth0]; simp [h1]

private lemma erasureSinglePosteriorMDP_probNone_pos
    (γ : ∀ i : Bool, CommPrescription erasureSinglePosteriorMDP.State i) :
    0 < erasureSinglePosteriorMDP.probErasureObsNone (1 / 2)
      erasureSinglePosteriorMDP.initDist γ := by
  rw [← sum_singleJointNoneWeight_eq, ← Equiv.sum_comp erasureSingleStateEquiv.symm,
    Fintype.sum_prod_type]
  have hterm : ∀ (a : Fin 3) (b : Fin 2),
      (1 / 12 : ℝ) ≤ singleJointNoneWeight γ (erasureSingleStateEquiv.symm (a, b)) := by
    intro a b
    dsimp only [singleJointNoneWeight, erasureSingleStateEquiv, Equiv.coe_fn_symm_mk]
    change (1 / 12 : ℝ) ≤
      (if commOr (fun j ↦ γ j (Bool.rec a b j)) = 1 then (1 / 2 : ℝ) else 1) *
        ((unifFin3PMF a).toReal * (unifFin2PMF b).toReal)
    rw [toReal_unifFin3PMF, toReal_unifFin2PMF]
    split_ifs <;> norm_num
  have hsum : (6 * (1 / 12) : ℝ) ≤
      ∑ a : Fin 3, ∑ b : Fin 2, singleJointNoneWeight γ (erasureSingleStateEquiv.symm (a, b)) := by
    rw [Fin.sum_univ_three]
    simp_rw [Fin.sum_univ_two]
    linarith [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1, hterm 2 0, hterm 2 1]
  linarith

/-- Bayesian marginal posterior of each agent $i$'s state conditioned solely on the event
$Z^{\mathrm{er}}_1 = \phi$ (marginalizing out $M^{1,2}_1$ and agent $-i$'s state) for
`erasureSinglePosteriorMDP` with $p_e = 1/2$. -/
noncomputable def erasureZOnlyPosterior
    (γ : ∀ i : Bool, CommPrescription erasureSinglePosteriorMDP.State i) :
    ∀ i : Bool, PMF (erasureSinglePosteriorMDP.State i) :=
  let sys := erasureSinglePosteriorMDP
  let denom := sys.probErasureObsNone (1 / 2) sys.initDist γ
  fun i ↦
    if hpos : 0 < denom then
      PMF.ofFintype
        (fun xi : sys.State i ↦ ENNReal.ofReal
          ((∑ x : ∀ j : Bool, sys.State j,
              if x i = xi then
                (if commOr (fun j ↦ γ j (x j)) = 1 then (1 / 2 : ℝ) else 1) *
                  ((sys.initDist false (x false)).toReal * (sys.initDist true (x true)).toReal)
              else 0) / denom))
        (by
          have hnn : ∀ xi : sys.State i,
              0 ≤ (∑ x : ∀ j : Bool, sys.State j,
                  if x i = xi then
                    (if commOr (fun j ↦ γ j (x j)) = 1 then (1 / 2 : ℝ) else 1) *
                      ((sys.initDist false (x false)).toReal * (sys.initDist true (x true)).toReal)
                  else 0) / denom := fun xi ↦
            div_nonneg (Finset.sum_nonneg fun x _ ↦ by
              by_cases hxi : x i = xi
              · simp only [hxi, ↓reduceIte]
                exact mul_nonneg (by split_ifs <;> norm_num)
                  (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              · simp only [hxi, ↓reduceIte]; exact le_rfl) (le_of_lt hpos)
          rw [← ENNReal.ofReal_sum_of_nonneg (fun xi _ ↦ hnn xi), ← Finset.sum_div,
            Finset.sum_comm]
          have hcollapse :
              (∑ x : ∀ j : Bool, sys.State j,
                ∑ xi : sys.State i,
                  if x i = xi then
                    (if commOr (fun j ↦ γ j (x j)) = 1 then (1 / 2 : ℝ) else 1) *
                      ((sys.initDist false (x false)).toReal * (sys.initDist true (x true)).toReal)
                  else 0) = denom := by
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            exact sum_singleJointNoneWeight_eq γ
          rw [hcollapse, div_self (ne_of_gt hpos), ENNReal.ofReal_one])
    else
      sys.initDist i

/-- Value of a single-posterior `none`-branch Bellman objective on `erasureSinglePosteriorMDP` with
$p_e = 1/2$ and $\rho = 0$, given any post-`none` belief update `ηNone`. -/
noncomputable def singlePosteriorNoneDPValue
    (ηNone : (∀ i : Bool, CommPrescription erasureSinglePosteriorMDP.State i) →
      ∀ i : Bool, PMF (erasureSinglePosteriorMDP.State i)) : ℝ :=
  let sys := erasureSinglePosteriorMDP
  let VAfter := sys.erasureDPValueAfter (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0
  Finset.univ.inf' Finset.univ_nonempty
    fun γ : ∀ i : Bool, CommPrescription sys.State i ↦
      sys.probErasureObsNone (1 / 2) sys.initDist γ * VAfter (ηNone γ) +
        ∑ xObs : ∀ i : Bool, sys.State i,
          sys.probErasureObsSome (1 / 2) sys.initDist γ xObs *
            VAfter (fun i ↦ PMF.pure (xObs i))

/-- On `erasureSinglePosteriorMDP` with erasure probability $p_e = 1/2$ and communication cost
$\rho = 0$:
1. The minimum expected total cost over all full-history `JointStrategy` profiles (attained by
   `optErasureCoordinatorStrategy`) equals $1 / 6$.
2. Replacing the `none` sum over $m \in \{0, 1\}^2$ by a single term evaluated at `etaNoiseless`
   yields $0 \ne 1 / 6$.
3. Replacing the `none` sum over $m \in \{0, 1\}^2$ by a single term evaluated at the exact
   $Z^{\mathrm{er}}_1 = \phi$-only Bayesian posterior `erasureZOnlyPosterior` yields
   $1 / 3 \ne 1 / 6$. -/
theorem erasure_singlePosteriorDP_counterexample :
    let sys := erasureSinglePosteriorMDP
    (∀ σ : JointStrategy sys.State sys.Action 1,
      (1 / 6 : ℝ) ≤ sys.expectedTotalCost (1 / 2) (by norm_num) (by norm_num) 0 σ) ∧
    (∃ σStar : JointStrategy sys.State sys.Action 1,
      sys.expectedTotalCost (1 / 2) (by norm_num) (by norm_num) 0 σStar = 1 / 6) ∧
    singlePosteriorNoneDPValue
      (fun γ i ↦ sys.etaNoiseless i (sys.initDist i) (γ i) none) = 0 ∧
    singlePosteriorNoneDPValue erasureZOnlyPosterior = 1 / 3 := by
  intro sys
  have hQ_eval : ∀ γ : ∀ i : Bool, CommPrescription sys.State i,
      sys.erasureDPQBefore (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0 sys.initDist γ =
        ∑ m : Bool → CommAct,
          ((if commOr m = 1 then (1 / 2 : ℝ) else 1) *
            ∏ i : Bool, sys.prescMatchMass i (sys.initDist i) (γ i) (m i)) *
            sys.erasureDPValueAfter (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0
              (fun i ↦ sys.etaErasure i (sys.initDist i) (γ i) none (m i)) := by
    intro γ
    rw [sys.erasureDPQBefore_def]
    have h1 : (∑ x : ∀ i : Bool, sys.State i,
        (0 : ℝ) * (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
          ((sys.initDist false (x false)).toReal * (sys.initDist true (x true)).toReal)) = 0 := by
      simp
    have h2 : (∑ xObs : ∀ i : Bool, sys.State i,
        sys.probErasureObsSome (1 / 2) sys.initDist γ xObs *
          sys.erasureDPValueAfter (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0
            (fun i ↦ PMF.pure (xObs i))) = 0 :=
      Finset.sum_eq_zero fun xObs _ ↦ by rw [erasureSinglePosteriorMDP_valueAfter_pure, mul_zero]
    rw [h1, h2, zero_add, add_zero]
  let A : (Fin 3 → CommAct) → CommAct → ℝ := fun gf b ↦
    ((if gf 0 = b then (1 : ℝ) else 0) * (1 / 3) +
     (if gf 1 = b then (1 : ℝ) else 0) * (1 / 3) +
     (if gf 2 = b then (1 : ℝ) else 0) * (1 / 3)) -
    max ((if gf 0 = b then (1 : ℝ) else 0) * (1 / 3))
      (max ((if gf 1 = b then (1 : ℝ) else 0) * (1 / 3))
           ((if gf 2 = b then (1 : ℝ) else 0) * (1 / 3)))
  have hterm_m : ∀ (γ : ∀ i : Bool, CommPrescription sys.State i) (m : Bool → CommAct),
      ((if commOr m = 1 then (1 / 2 : ℝ) else 1) *
          ∏ i : Bool, sys.prescMatchMass i (sys.initDist i) (γ i) (m i)) *
        sys.erasureDPValueAfter (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0
          (fun i ↦ sys.etaErasure i (sys.initDist i) (γ i) none (m i)) =
        (if commOr m = 1 then (1 / 2 : ℝ) else 1) *
          sys.prescMatchMass true (sys.initDist true) (γ true) (m true) *
          A (γ false) (m false) := by
    intro γ m
    rw [erasureSinglePosteriorMDP_valueAfter_eq, Fintype.prod_bool]
    let Mf := sys.prescMatchMass false (sys.initDist false) (γ false) (m false)
    have hMf_nn : 0 ≤ Mf := sys.prescMatchMass_nonneg false (sys.initDist false) (γ false) (m false)
    have hMf_eq : Mf =
        (if γ false (0 : Fin 3) = m false then (1 : ℝ) else 0) * (1 / 3) +
        (if γ false (1 : Fin 3) = m false then (1 : ℝ) else 0) * (1 / 3) +
        (if γ false (2 : Fin 3) = m false then (1 : ℝ) else 0) * (1 / 3) := by
      dsimp only [Mf]
      rw [TwoAgentCommMDP.prescMatchMass_def]
      change (∑ a : Fin 3,
          (if γ false a = m false then (1 : ℝ) else 0) * (unifFin3PMF a).toReal) = _
      rw [Fin.sum_univ_three]
      simp [toReal_unifFin3PMF]
    have hmul_max : Mf * max ((sys.etaErasure false (sys.initDist false) (γ false) none (m false)
          (0 : Fin 3)).toReal)
        (max ((sys.etaErasure false (sys.initDist false) (γ false) none (m false)
            (1 : Fin 3)).toReal)
          ((sys.etaErasure false (sys.initDist false) (γ false) none (m false)
            (2 : Fin 3)).toReal)) =
        max ((if γ false (0 : Fin 3) = m false then (1 : ℝ) else 0) * (1 / 3))
          (max ((if γ false (1 : Fin 3) = m false then (1 : ℝ) else 0) * (1 / 3))
               ((if γ false (2 : Fin 3) = m false then (1 : ℝ) else 0) * (1 / 3))) := by
      rw [mul_max_of_nonneg _ _ hMf_nn, mul_max_of_nonneg _ _ hMf_nn]
      have ha : ∀ a : Fin 3,
          Mf * (sys.etaErasure false (sys.initDist false) (γ false) none (m false) a).toReal =
            (if γ false a = m false then (1 : ℝ) else 0) * (1 / 3) := fun a ↦ by
        have hmul := (mul_comm Mf
          (sys.etaErasure false (sys.initDist false) (γ false) none (m false) a).toReal).trans
          (sys.toReal_etaErasure_none_mul_prescMatchMass false (sys.initDist false)
            (γ false) (m false) a)
        refine hmul.trans ?_
        change (if γ false a = m false then (1 : ℝ) else 0) * (unifFin3PMF a).toReal = _
        rw [toReal_unifFin3PMF]
      rw [ha 0, ha 1, ha 2]
    calc
      ((if commOr m = 1 then (1 / 2 : ℝ) else 1) *
          (sys.prescMatchMass true (sys.initDist true) (γ true) (m true) * Mf)) *
        (1 - max ((sys.etaErasure false (sys.initDist false) (γ false) none (m false)
            (0 : Fin 3)).toReal)
          (max ((sys.etaErasure false (sys.initDist false) (γ false) none (m false)
              (1 : Fin 3)).toReal)
            ((sys.etaErasure false (sys.initDist false) (γ false) none (m false)
              (2 : Fin 3)).toReal)))
        = (if commOr m = 1 then (1 / 2 : ℝ) else 1) *
          sys.prescMatchMass true (sys.initDist true) (γ true) (m true) *
          (Mf - Mf * max ((sys.etaErasure false (sys.initDist false) (γ false) none (m false)
              (0 : Fin 3)).toReal)
            (max ((sys.etaErasure false (sys.initDist false) (γ false) none (m false)
                (1 : Fin 3)).toReal)
              ((sys.etaErasure false (sys.initDist false) (γ false) none (m false)
                (2 : Fin 3)).toReal))) := by ring
      _ = _ := by rw [hmul_max, hMf_eq]
  let eM : (Bool → CommAct) ≃ CommAct × CommAct :=
    { toFun := fun m ↦ (m false, m true)
      invFun := fun p i ↦ Bool.rec p.1 p.2 i
      left_inv := fun m ↦ by funext i; cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have hQ_closed : ∀ γ : ∀ i : Bool, CommPrescription sys.State i,
      sys.erasureDPQBefore (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0 sys.initDist γ =
        (1 / 2) * sys.prescMatchMass true (sys.initDist true) (γ true) 0 * A (γ false) 0 +
          (1 / 2) * (A (γ false) 0 + A (γ false) 1) := by
    intro γ
    have hpt_mass : sys.prescMatchMass true (sys.initDist true) (γ true) 0 +
        sys.prescMatchMass true (sys.initDist true) (γ true) 1 = 1 := by
      rw [TwoAgentCommMDP.prescMatchMass_def, TwoAgentCommMDP.prescMatchMass_def]
      let gt : Fin 2 → CommAct := γ true
      change (∑ b : Fin 2, (if gt b = 0 then (1 : ℝ) else 0) * (unifFin2PMF b).toReal) +
          (∑ b : Fin 2, (if gt b = 1 then (1 : ℝ) else 0) * (unifFin2PMF b).toReal) = 1
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [toReal_unifFin2PMF]
      generalize gt 0 = gt0
      generalize gt 1 = gt1
      fin_cases gt0 <;> fin_cases gt1 <;> norm_num
    have hmt1 : sys.prescMatchMass true (sys.initDist true) (γ true) 1 =
        1 - sys.prescMatchMass true (sys.initDist true) (γ true) 0 := by linarith [hpt_mass]
    rw [hQ_eval]
    simp_rw [hterm_m]
    rw [← Equiv.sum_comp eM.symm, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    have hcor00 : commOr (eM.symm (0, 0)) = 0 := by decide
    have hcor01 : commOr (eM.symm (0, 1)) = 1 := by decide
    have hcor10 : commOr (eM.symm (1, 0)) = 1 := by decide
    have hcor11 : commOr (eM.symm (1, 1)) = 1 := by decide
    rw [hcor00, hcor01, hcor10, hcor11]
    dsimp only [eM, Equiv.coe_fn_symm_mk]
    simp only [show (0 : CommAct) ≠ 1 by decide, ↓reduceIte, hmt1]
    ring
  have hA_gen : ∀ gf : Fin 3 → CommAct,
      0 ≤ A gf 0 ∧ (1 / 6 : ℝ) ≤ (1 / 2) * (A gf 0 + A gf 1) := by
    intro gf
    dsimp only [A]
    generalize gf 0 = g0
    generalize gf 1 = g1
    generalize gf 2 = g2
    fin_cases g0 <;> fin_cases g1 <;> fin_cases g2 <;> constructor <;> norm_num
  have hQ_ge : ∀ γ : ∀ i : Bool, CommPrescription sys.State i,
      (1 / 6 : ℝ) ≤
        sys.erasureDPQBefore (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0 sys.initDist γ := by
    intro γ
    rw [hQ_closed γ]
    have hp0_nn : 0 ≤ sys.prescMatchMass true (sys.initDist true) (γ true) 0 :=
      sys.prescMatchMass_nonneg true (sys.initDist true) (γ true) 0
    have hA := hA_gen (γ false)
    nlinarith [hp0_nn, hA.1, hA.2]
  let γStar : ∀ i : Bool, CommPrescription sys.State i :=
    fun i ↦ Bool.rec (fun a : Fin 3 ↦ if a = 0 then 0 else 1) (fun _ : Fin 2 ↦ 0) i
  have hγStar_eq :
      sys.erasureDPQBefore (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0 sys.initDist γStar =
        1 / 6 := by
    rw [hQ_closed γStar]
    have hA0 : A (γStar false) 0 = 0 := by dsimp [A, γStar]; norm_num
    have hA1 : A (γStar false) 1 = 1 / 3 := by dsimp [A, γStar]; norm_num
    rw [hA0, hA1]
    norm_num
  have hDP_eq : sys.erasureDPValueBefore (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0
      (Nat.zero_le 1) sys.initDist = 1 / 6 :=
    le_antisymm
      ((sys.erasureDPValueBefore_step_le (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0)
        Nat.zero_lt_one sys.initDist γStar).trans_eq hγStar_eq)
      (sys.le_erasureDPValueBefore_step (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0)
        Nat.zero_lt_one sys.initDist hQ_ge)
  have hOptCost : sys.expectedTotalCost (1 / 2) (by norm_num) (by norm_num) 0
      (sys.optErasureCoordinatorStrategy (1 / 2) (by norm_num) (by norm_num)
        (fun _ ↦ 0)).toJointStrategy = 1 / 6 := by
    have heq := sys.coordExpectedStateDepCost_optErasureCoordinatorStrategy_eq (1 / 2)
      (by norm_num) (by norm_num) (fun _ ↦ 0)
    rw [TwoAgentCommMDP.coordExpectedStateDepCost_def,
      ← CoordinatorStrategy.toJointStrategy_def] at heq
    rw [TwoAgentCommMDP.expectedTotalCost_def]
    exact heq.trans hDP_eq
  have hPart1 : ∀ σ : JointStrategy sys.State sys.Action 1,
      (1 / 6 : ℝ) ≤ sys.expectedTotalCost (1 / 2) (by norm_num) (by norm_num) 0 σ :=
    fun σ ↦ hOptCost.symm.le.trans
      (sys.expectedTotalCost_optErasureCoordinatorStrategy_le (1 / 2) (by norm_num)
        (by norm_num) 0 σ)
  have hPart2 : ∃ σStar : JointStrategy sys.State sys.Action 1,
      sys.expectedTotalCost (1 / 2) (by norm_num) (by norm_num) 0 σStar = 1 / 6 :=
    ⟨_, hOptCost⟩
  have hsum_pure : ∀ γ : ∀ i : Bool, CommPrescription sys.State i,
      (∑ xObs : ∀ i : Bool, sys.State i,
          sys.probErasureObsSome (1 / 2) sys.initDist γ xObs *
            sys.erasureDPValueAfter (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0
              (fun i ↦ PMF.pure (xObs i))) = 0 := fun γ ↦
    Finset.sum_eq_zero fun xObs _ ↦ by rw [erasureSinglePosteriorMDP_valueAfter_pure, mul_zero]
  have hPart3 : singlePosteriorNoneDPValue
      (fun γ i ↦ sys.etaNoiseless i (sys.initDist i) (γ i) none) = 0 := by
    rw [singlePosteriorNoneDPValue]
    refine le_antisymm ?_ ?_
    · refine (Finset.inf'_le _ (Finset.mem_univ γStar)).trans_eq ?_
      rw [hsum_pure, add_zero, erasureSinglePosteriorMDP_valueAfter_eq]
      have hmass0 : sys.prescMatchMass false (sys.initDist false) (γStar false) 0 = 1 / 3 := by
        rw [TwoAgentCommMDP.prescMatchMass_def]
        change (∑ a : Fin 3,
            (if γStar false a = 0 then (1 : ℝ) else 0) * (unifFin3PMF a).toReal) = 1 / 3
        rw [Fin.sum_univ_three]
        simp [γStar, toReal_unifFin3PMF]
      have heval : ∀ a : Fin 3,
          (sys.etaNoiseless false (sys.initDist false) (γStar false) none a).toReal =
            ((if γStar false a = 0 then (1 : ℝ) else 0) * (unifFin3PMF a).toReal) / (1 / 3) := by
        intro a
        have h := sys.toReal_etaNoiseless_none_of_pos false (sys.initDist false) (γStar false)
          (by linarith) a
        rw [hmass0] at h
        exact h
      rw [heval 0, heval 1, heval 2]
      dsimp only [γStar]
      simp only [toReal_unifFin3PMF]
      norm_num
    · refine Finset.le_inf' _ _ fun γ _ ↦ ?_
      rw [hsum_pure, add_zero, erasureSinglePosteriorMDP_valueAfter_eq]
      refine mul_nonneg (sys.probErasureObsNone_nonneg (by norm_num) _ _) ?_
      have hle1 : ∀ a : sys.State false,
          (sys.etaNoiseless false (sys.initDist false) (γ false) none a).toReal ≤ 1 := fun a ↦ by
        have hsum : (∑ b : sys.State false,
            (sys.etaNoiseless false (sys.initDist false) (γ false) none b).toReal) = 1 :=
          PMF.sum_toReal_eq_one (sys.etaNoiseless false (sys.initDist false) (γ false) none)
        have hle := Finset.single_le_sum (f := fun b : sys.State false ↦
            (sys.etaNoiseless false (sys.initDist false) (γ false) none b).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
        linarith
      have hmax : max ((sys.etaNoiseless false (sys.initDist false) (γ false) none
            (0 : Fin 3)).toReal)
          (max ((sys.etaNoiseless false (sys.initDist false) (γ false) none (1 : Fin 3)).toReal)
               ((sys.etaNoiseless false (sys.initDist false) (γ false) none
                 (2 : Fin 3)).toReal)) ≤ 1 :=
        max_le (hle1 (0 : Fin 3)) (max_le (hle1 (1 : Fin 3)) (hle1 (2 : Fin 3)))
      linarith
  have hPart4 : singlePosteriorNoneDPValue erasureZOnlyPosterior = 1 / 3 := by
    rw [singlePosteriorNoneDPValue]
    let w : (∀ i : Bool, CommPrescription erasureSinglePosteriorMDP.State i) → Fin 3 → ℝ :=
      fun γ a ↦
        ∑ x : ∀ j : Bool, erasureSinglePosteriorMDP.State j,
          if (x false : Fin 3).1 = a.1 then singleJointNoneWeight γ x else 0
    have hw_sum : ∀ γ : ∀ i : Bool, CommPrescription sys.State i,
        w γ 0 + w γ 1 + w γ 2 = sys.probErasureObsNone (1 / 2) sys.initDist γ := by
      intro γ
      have hsum3 : w γ 0 + w γ 1 + w γ 2 = ∑ a : Fin 3, w γ a := by
        rw [Fin.sum_univ_three]
      rw [hsum3]
      dsimp only [w]
      rw [Finset.sum_comm]
      have hite : ∀ x : ∀ j : Bool, erasureSinglePosteriorMDP.State j,
          (∑ a : Fin 3, if (x false : Fin 3).1 = a.1 then singleJointNoneWeight γ x else 0) =
            singleJointNoneWeight γ x := fun x ↦ by
        obtain ⟨v, hv, hveq⟩ : ∃ v : ℕ, v < 3 ∧ (x false : Fin 3).1 = v :=
          ⟨(x false : Fin 3).1, (x false : Fin 3).2, rfl⟩
        simp_rw [hveq]
        rw [Fin.sum_univ_three]
        rcases v with _ | _ | _ | v
        · simp
        · simp
        · simp
        · omega
      simp_rw [hite]
      exact sum_singleJointNoneWeight_eq γ
    have hw_eval : ∀ (γ : ∀ i : Bool, CommPrescription sys.State i) (a : Fin 3),
        w γ a =
          ((if commOr (Bool.rec (γ false a) (γ true (0 : Fin 2))) = 1 then (1 / 2 : ℝ) else 1) +
           (if commOr (Bool.rec (γ false a) (γ true (1 : Fin 2))) = 1 then (1 / 2 : ℝ) else 1)) *
            (1 / 6) := by
      intro γ a
      dsimp only [w]
      rw [← Equiv.sum_comp erasureSingleStateEquiv.symm, Fintype.sum_prod_type,
        Finset.sum_eq_single a]
      · rw [Fin.sum_univ_two]
        dsimp only [singleJointNoneWeight, erasureSingleStateEquiv, Equiv.coe_fn_symm_mk]
        change (if a.1 = a.1 then
            (if commOr (fun j ↦ γ j (Bool.rec a (0 : Fin 2) j)) = 1 then (1 / 2 : ℝ) else 1) *
              ((unifFin3PMF a).toReal * (unifFin2PMF 0).toReal) else 0) +
          (if a.1 = a.1 then
            (if commOr (fun j ↦ γ j (Bool.rec a (1 : Fin 2) j)) = 1 then (1 / 2 : ℝ) else 1) *
              ((unifFin3PMF a).toReal * (unifFin2PMF 1).toReal) else 0) = _
        have hc0 : (fun j ↦ γ j (Bool.rec a (0 : Fin 2) j)) =
            Bool.rec (γ false a) (γ true (0 : Fin 2)) := by funext j; cases j <;> rfl
        have hc1 : (fun j ↦ γ j (Bool.rec a (1 : Fin 2) j)) =
            Bool.rec (γ false a) (γ true (1 : Fin 2)) := by funext j; cases j <;> rfl
        simp only [↓reduceIte, hc0, hc1, toReal_unifFin3PMF, toReal_unifFin2PMF]
        ring
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : a'.1 ≠ a.1 := Fin.val_ne_of_ne ha'
        change (if a'.1 = a.1 then _ else (0 : ℝ)) = 0
        simp [hne]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    have hZ_eval : ∀ γ : ∀ i : Bool, CommPrescription sys.State i,
        sys.probErasureObsNone (1 / 2) sys.initDist γ *
            sys.erasureDPValueAfter (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 0) 0
              (erasureZOnlyPosterior γ) =
          (w γ 0 + w γ 1 + w γ 2) - max (w γ 0) (max (w γ 1) (w γ 2)) := by
      intro γ
      let D := sys.probErasureObsNone (1 / 2) sys.initDist γ
      have hD_pos : 0 < D := erasureSinglePosteriorMDP_probNone_pos γ
      have hpost : ∀ a : Fin 3, D * (erasureZOnlyPosterior γ false a).toReal = w γ a := by
        intro a
        let a' : erasureSinglePosteriorMDP.State false := a
        have hnn : 0 ≤ w γ a / D := div_nonneg (by
          rw [hw_eval]; refine mul_nonneg (add_nonneg ?_ ?_) (by norm_num) <;>
            (split_ifs <;> norm_num)) (le_of_lt hD_pos)
        have her : (erasureZOnlyPosterior γ false a').toReal = w γ a / D := by
          simp only [erasureZOnlyPosterior,
            show 0 < erasureSinglePosteriorMDP.probErasureObsNone (1 / 2)
              erasureSinglePosteriorMDP.initDist γ from hD_pos,
            ↓reduceDIte]
          rw [PMF.ofFintype_apply]
          have hnum :
              (∑ x : ∀ j : Bool, erasureSinglePosteriorMDP.State j,
                if x false = a' then
                  (if commOr (fun j ↦ γ j (x j)) = 1 then (1 / 2 : ℝ) else 1) *
                    ((erasureSinglePosteriorMDP.initDist false (x false)).toReal *
                      (erasureSinglePosteriorMDP.initDist true (x true)).toReal)
                else 0) = w γ a :=
            Finset.sum_congr rfl fun x _ ↦ by
              by_cases hx : x false = a'
              · have hxv : (x false : Fin 3).1 = a.1 := congr_arg Fin.val hx
                have hR : (if (x false : Fin 3).1 = a.1 then singleJointNoneWeight γ x else 0) =
                    singleJointNoneWeight γ x := by simp only [hxv, ↓reduceIte]
                have hL :
                    (if x false = a' then
                      (if commOr (fun j ↦ γ j (x j)) = 1 then (1 / 2 : ℝ) else 1) *
                        ((erasureSinglePosteriorMDP.initDist false (x false)).toReal *
                          (erasureSinglePosteriorMDP.initDist true (x true)).toReal)
                    else 0) = singleJointNoneWeight γ x := by
                  simp only [hx, ↓reduceIte]
                  rw [← hx]
                  rfl
                exact hL.trans hR.symm
              · have hxv : (x false : Fin 3).1 ≠ a.1 := fun hv ↦ hx (Fin.ext hv)
                simp only [hx, hxv, ↓reduceIte]
          rw [hnum, ENNReal.toReal_ofReal hnn]
        change D * (erasureZOnlyPosterior γ false a').toReal = w γ a
        rw [her, mul_div_cancel₀ _ (ne_of_gt hD_pos)]
      rw [erasureSinglePosteriorMDP_valueAfter_eq]
      have hmax_mul : D * max ((erasureZOnlyPosterior γ false (0 : Fin 3)).toReal)
            (max ((erasureZOnlyPosterior γ false (1 : Fin 3)).toReal)
                 ((erasureZOnlyPosterior γ false (2 : Fin 3)).toReal)) =
          max (w γ 0) (max (w γ 1) (w γ 2)) := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hD_pos), mul_max_of_nonneg _ _ (le_of_lt hD_pos),
          hpost 0, hpost 1, hpost 2]
      rw [mul_sub, mul_one, hmax_mul, ← hw_sum γ]
    refine le_antisymm ?_ ?_
    · let γ1 : ∀ i : Bool, CommPrescription sys.State i :=
        fun i ↦ Bool.rec (fun _ : Fin 3 ↦ (1 : CommAct)) (fun _ : Fin 2 ↦ (0 : CommAct)) i
      refine (Finset.inf'_le _ (Finset.mem_univ γ1)).trans_eq ?_
      rw [hsum_pure, add_zero, hZ_eval]
      have hw1 : ∀ a : Fin 3, w γ1 a = 1 / 6 := fun a ↦ by
        rw [hw_eval]
        change ((if commOr (Bool.rec (1 : CommAct) (0 : CommAct)) = 1 then (1 / 2 : ℝ) else 1) +
            (if commOr (Bool.rec (1 : CommAct) (0 : CommAct)) = 1 then (1 / 2 : ℝ) else 1)) *
          (1 / 6) = 1 / 6
        have hc : commOr (Bool.rec (1 : CommAct) (0 : CommAct)) = 1 := by decide
        rw [hc]
        norm_num
      simp only [hw1, max_self]
      norm_num
    · refine Finset.le_inf' _ _ fun γ _ ↦ ?_
      rw [hsum_pure, add_zero, hZ_eval]
      have hw_ge : ∀ a : Fin 3, (1 / 6 : ℝ) ≤ w γ a := fun a ↦ by
        rw [hw_eval]
        have h0 : (1 / 2 : ℝ) ≤
            if commOr (Bool.rec (γ false a) (γ true (0 : Fin 2))) = 1 then 1 / 2 else 1 := by
          split_ifs <;> norm_num
        have h1 : (1 / 2 : ℝ) ≤
            if commOr (Bool.rec (γ false a) (γ true (1 : Fin 2))) = 1 then 1 / 2 else 1 := by
          split_ifs <;> norm_num
        calc
          (1 / 6 : ℝ) = (1 / 2 + 1 / 2) * (1 / 6) := by norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add h0 h1) (by norm_num)
      have h0 := hw_ge 0
      have h1 := hw_ge 1
      have h2 := hw_ge 2
      generalize w γ 0 = w0 at h0 ⊢
      generalize w γ 1 = w1 at h1 ⊢
      generalize w γ 2 = w2 at h2 ⊢
      clear w hw_sum hw_eval hZ_eval hw_ge
      rcases le_total w1 w2 with h12 | h21 <;>
        rcases le_total w0 (max w1 w2) with h0m | hm0
      · rw [max_eq_right h0m, max_eq_right h12]; linarith
      · rw [max_eq_left hm0]; linarith
      · rw [max_eq_right h0m, max_eq_left h21]; linarith
      · rw [max_eq_left hm0]; linarith
  exact ⟨hPart1, hPart2, hPart3, hPart4⟩

end Papers.arxiv_2104_10923
