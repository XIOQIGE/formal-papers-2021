module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, "Optimal communication and control
   strategies in a multi-agent MDP problem", arXiv:2104.10923 (v1),
   https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2104_10923.InfiniteHorizonDP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite


/-!
# Infinite-Horizon Discounted Optimality and Finite-Horizon Approximation

Formalization of the $n$-stage discounted coordinator reduction, $O(\\vartheta^n)$ finite-horizon
approximation error bound, and global optimality of the stationary Bellman-greedy coordinator
strategy (`optInfiniteHorizonCoordinatorStrategy`) for Remark 1 (`Coordinator.tex`,
`\`, lines 136–138) and Section 7 (`experiments.tex`, lines 54–64) of
Sudhakara, Kartik, Jain, and Nayyar, "Optimal communication and control strategies in a
multi-agent MDP problem" (`arXiv:2104.10923v1`), under standard Lean axioms.

## Main declarations (in `TimeInvariantTwoAgentCommMDP`)

- `toUndiscountedMDP`, `discountedExpectedTotalCost`,
  `exists_coordinatorStrategy_discountedExpectedTotalCost_le`: $n$-stage discounted objective and
  reduction from arbitrary full-history strategies to centralized coordinator strategies via
  time-tagged state lifting.
- `iterate_infiniteHorizonBellmanOp_le_discountedExpectedTotalCost_add`,
  `finiteHorizonDiscountedCoordStrategy`, `iterate_infiniteHorizonBellmanOp_eq_finiteHorizon_add`,
  `optFiniteHorizonDiscountedCoordStrategy`, `discountedExpectedTotalCost_optFiniteHorizon_eq`,
  `discountedExpectedTotalCost_optFiniteHorizon_le`: finite-horizon Bellman-greedy coordinator
  optimality and exact attainment.
- `abs_optFiniteHorizon_sub_infiniteHorizonOptValue_le`: explicit $O(\vartheta^n)$ error bound
  between optimal $n$-stage discounted cost and `infiniteHorizonOptValue`.
- `stageUndiscountedCost`, `summable_stageDiscountedCost`, `infiniteHorizonDiscountedCost`,
  `optInfiniteHorizonCoordinatorStrategy`,
  `infiniteHorizonOptValue_le_infiniteHorizonDiscountedCost`,
  `infiniteHorizonDiscountedCost_optInfiniteHorizonCoordinatorStrategy_eq`,
  `infiniteHorizonDiscountedCost_optInfiniteHorizonCoordinatorStrategy_le`: well-defined
  infinite-horizon discounted objective and global optimality of the stationary Bellman-greedy
  coordinator strategy.

## Source correspondence

- `Coordinator.tex` Remark 1 (``,
  lines 136–138): `infiniteHorizonDiscountedCost`, `optInfiniteHorizonCoordinatorStrategy`,
  `infiniteHorizonDiscountedCost_optInfiniteHorizonCoordinatorStrategy_eq`,
  `infiniteHorizonDiscountedCost_optInfiniteHorizonCoordinatorStrategy_le`.
- `experiments.tex` Section 7 (lines 54–64):
  `discountedExpectedTotalCost`, `optFiniteHorizonDiscountedCoordStrategy`,
  `discountedExpectedTotalCost_optFiniteHorizon_le`,
  `abs_optFiniteHorizon_sub_infiniteHorizonOptValue_le`.

## Formalization notes

None in this module.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

universe u

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

namespace TimeInvariantTwoAgentCommMDP

variable (ti : TimeInvariantTwoAgentCommMDP.{u})

/-! ### Finite-Horizon Discounted Objective and Coordinator Reduction -/

/-- Undiscounted $n$-stage `TwoAgentCommMDP` induced by `ti` (`toDiscountedMDP n 1`). -/
noncomputable def toUndiscountedMDP (n : ℕ) : TwoAgentCommMDP.{u} n := ti.toDiscountedMDP n 1

/-- Finite-horizon $n$-stage discounted expected total cost of $\sigma$, discounting both stage
control cost $c(X_t, U_t)$ and communication cost $\rho \mathbf{1}_{\{M^{\mathrm{or}}_t = 1\}}$ by
$\vartheta^t$. -/
noncomputable def discountedExpectedTotalCost (n : ℕ) (ρ ϑ : ℝ)
    (σ : JointStrategy ti.State ti.Action n) : ℝ :=
  ∑ t : Fin n, ϑ ^ t.1 *
    ((ti.toUndiscountedMDP n).stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ ρ) σ t)

lemma discountedExpectedTotalCost_def (n : ℕ) (ρ ϑ : ℝ)
    (σ : JointStrategy ti.State ti.Action n) :
    ti.discountedExpectedTotalCost n ρ ϑ σ = ∑ t : Fin n, ϑ ^ t.1 *
      ((ti.toUndiscountedMDP n).stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ ρ) σ t) :=
  rfl

private lemma sum_pmf_map_toReal {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF α) (g : α → β) (w : β → ℝ) :
    (∑ b : β, ((P.map g) b).toReal * w b) = ∑ a : α, (P a).toReal * w (g a) := by
  classical
  have ht (b : β) : ((P.map g) b).toReal * w b =
      ∑ a, (if b = g a then (P a).toReal else 0) * w b := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> [rfl; simp]
  simp_rw [ht]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro _ _ hne; simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma sum_pmf_bind_toReal {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF α) (Q : α → PMF β) (w : β → ℝ) :
    (∑ b : β, ((P.bind Q) b).toReal * w b) =
      ∑ a : α, (P a).toReal * ∑ b : β, (Q a b).toReal * w b := by
  simp_rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), ENNReal.toReal_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [mul_assoc,
    ← Finset.mul_sum]

private lemma prodPMF_map {α β : Bool → Type u} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (P : ∀ i : Bool, PMF (α i)) (f : ∀ i : Bool, α i → β i) :
    prodPMF (fun i ↦ (P i).map (f i)) = (prodPMF P).map (fun x i ↦ f i (x i)) := by
  classical
  ext y; rw [prodPMF_apply, Fintype.prod_bool, PMF.map_apply, tsum_fintype]
  simp only [PMF.map_apply, tsum_fintype, prodPMF_apply, Fintype.prod_bool]
  have hite (x : ∀ i : Bool, α i) :
      (if y = (fun i ↦ f i (x i)) then P true (x true) * P false (x false) else 0) =
        (if y true = f true (x true) then P true (x true) else 0) *
          (if y false = f false (x false) then P false (x false) else 0) := by
    by_cases h0 : y false = f false (x false) <;> by_cases h1 : y true = f true (x true)
    · have hy : y = fun i ↦ f i (x i) := by ext i; cases i <;> [exact h0; exact h1]
      simp [hy]
    · simp [show y ≠ fun i ↦ f i (x i) from fun h ↦ h1 (congr_fun h true), h1]
    · simp [show y ≠ fun i ↦ f i (x i) from fun h ↦ h0 (congr_fun h false), h0]
    · simp [show y ≠ fun i ↦ f i (x i) from fun h ↦ h0 (congr_fun h false), h0]
  rw [Finset.sum_congr rfl fun x _ ↦ hite x]
  let e : (∀ i : Bool, α i) ≃ α true × α false :=
    ⟨fun x ↦ (x true, x false), fun p i ↦ Bool.rec p.2 p.1 i,
      fun x ↦ by ext i; cases i <;> rfl, fun _ ↦ rfl⟩
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]; rfl

private noncomputable abbrev timeTaggedMDP (n : ℕ) (ϑ : ℝ) : TwoAgentCommMDP.{u} n where
  State i := ti.State i × ULift.{u, 0} (Fin (n + 1))
  Action := ti.Action; Disturb := ti.Disturb
  stateFintype _ := inferInstance; stateNonempty i :=
    ⟨⟨Classical.arbitrary (ti.State i), ULift.up 0⟩⟩
  actionFintype := ti.actionFintype; actionNonempty := ti.actionNonempty
  disturbFintype := ti.disturbFintype; initDist i := (ti.initDist i).map fun x ↦ (x, ULift.up 0)
  disturbDist := ti.disturbDist
  dyn i t x u w := (ti.dyn i x.1 u w, ULift.up ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩)
  controlCost t x u := ϑ ^ t.1 * ti.controlCost (fun i ↦ (x i).1) u

private noncomputable abbrev rawMDP (n : ℕ) : TwoAgentCommMDP.{u} n where
  State := ti.State; Action := ti.Action; Disturb := ti.Disturb
  stateFintype := ti.stateFintype; stateNonempty := ti.stateNonempty
  actionFintype := ti.actionFintype; actionNonempty := ti.actionNonempty
  disturbFintype := ti.disturbFintype; initDist := ti.initDist; disturbDist := ti.disturbDist
  dyn i _ := ti.dyn i; controlCost t x u := (1 : ℝ) ^ t.1 * ti.controlCost x u

private def untagCommon {n k : ℕ}
    (c : CommonInfoBefore (ti.timeTaggedMDP n 0).State k) : CommonInfoBefore ti.State k :=
  (fun r ↦ (c.1 r).map (fun x i ↦ (x i).1), c.2)

private def tagCommonBefore (n k : ℕ) (hk : k ≤ n) (c : CommonInfoBefore ti.State k) :
    CommonInfoBefore (ti.timeTaggedMDP n 0).State k :=
  (fun r ↦ (c.1 r).map (fun x i ↦ (x i, ULift.up ⟨r.1, by omega⟩)), c.2)

private def liftJointStrategy {n : ℕ} (σ : JointStrategy ti.State ti.Action n) :
    JointStrategy (ti.timeTaggedMDP n 0).State ti.Action n := fun i ↦
  { comm := fun t info ↦ (σ i).comm t ((fun r ↦ (info.1.1 r).1, info.1.2), ti.untagCommon info.2)
    ctrl := fun t info ↦ (σ i).ctrl t ((fun r ↦ (info.1.1 r).1, info.1.2), ti.untagCommon info.2) }

private def tagTrajBefore (n k : ℕ) (hk : k ≤ n) (τ : TrajBefore ti.State ti.Action k) :
    TrajBefore (ti.timeTaggedMDP n 0).State ti.Action k :=
  (fun i ↦ (fun r ↦ ((τ.1 i).1 r, ULift.up ⟨r.1, by omega⟩), (τ.1 i).2),
    ti.tagCommonBefore n k hk τ.2)

private def tagTrajAfter (n : ℕ) (t : Fin n) (τ : TrajAfter ti.State ti.Action t.1) :
    TrajAfter (ti.timeTaggedMDP n 0).State ti.Action t.1 :=
  (fun i ↦ (fun r ↦ ((τ.1 i).1 r, ULift.up ⟨r.1, by omega⟩), (τ.1 i).2),
    ti.tagCommonBefore n (t.1 + 1) t.isLt τ.2)

private def untagJointStrategy (n : ℕ)
    (σ' : JointStrategy (ti.timeTaggedMDP n 0).State ti.Action n) :
    JointStrategy ti.State ti.Action n := fun i ↦
  { comm := fun t info ↦ (σ' i).comm t ((fun r ↦ (info.1.1 r, ULift.up ⟨r.1, by omega⟩),
      info.1.2), ti.tagCommonBefore n t.1 (Nat.le_of_lt t.isLt) info.2)
    ctrl := fun t info ↦ (σ' i).ctrl t ((fun r ↦ (info.1.1 r, ULift.up ⟨r.1, by omega⟩),
      info.1.2), ti.tagCommonBefore n (t.1 + 1) t.isLt info.2) }

private def untagSimplifiedJointStrategy (n : ℕ)
    (s' : SimplifiedJointStrategy (ti.timeTaggedMDP n 0).State ti.Action n) :
    SimplifiedJointStrategy ti.State ti.Action n := fun i ↦
  { comm := fun t xi c ↦ (s' i).comm t (xi, ULift.up ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩)
      (ti.tagCommonBefore n t.1 (Nat.le_of_lt t.isLt) c)
    ctrl := fun t xi cPlus ↦ (s' i).ctrl t (xi, ULift.up ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩)
      (ti.tagCommonBefore n (t.1 + 1) t.isLt cPlus) }

private lemma untagJointStrategy_liftJointStrategy {n : ℕ}
    (σ : JointStrategy ti.State ti.Action n) :
    ti.untagJointStrategy n (ti.liftJointStrategy σ) = σ := by
  funext i; dsimp only [untagJointStrategy, liftJointStrategy]
  have h1 : ∀ t info, (σ i).comm t ((fun r ↦ info.1.1 r, info.1.2),
      ti.untagCommon (ti.tagCommonBefore n t.1 (Nat.le_of_lt t.isLt) info.2)) =
      (σ i).comm t info := fun t info ↦ by
    have h2 : ti.untagCommon (ti.tagCommonBefore n t.1 (Nat.le_of_lt t.isLt) info.2) = info.2 :=
      Prod.ext (funext fun r ↦ by
        cases h : info.2.1 r <;> simp [untagCommon, tagCommonBefore, h]) rfl
    rw [h2]
  have h2' : ∀ t info, (σ i).ctrl t ((fun r ↦ info.1.1 r, info.1.2),
      ti.untagCommon (ti.tagCommonBefore n (t.1 + 1) t.isLt info.2)) =
      (σ i).ctrl t info := fun t info ↦ by
    have h2 : ti.untagCommon (ti.tagCommonBefore n (t.1 + 1) t.isLt info.2) = info.2 :=
      Prod.ext (funext fun r ↦ by
        cases h : info.2.1 r <;> simp [untagCommon, tagCommonBefore, h]) rfl
    rw [h2]
  exact congrArg₂ AgentStrategy.mk (funext fun t ↦ funext fun info ↦ h1 t info)
    (funext fun t ↦ funext fun info ↦ h2' t info)

private lemma appendCommonInfo_tagCommonBefore (n : ℕ) (t : Fin n)
    (c : CommonInfoBefore ti.State t.1) (z : CommMsg ti.State) (m : Bool → CommAct) :
    appendCommonInfo (ti.tagCommonBefore n t.1 (Nat.le_of_lt t.isLt) c)
        (z.map fun x i ↦ (x i, ULift.up ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩)) m =
      ti.tagCommonBefore n (t.1 + 1) t.isLt (appendCommonInfo c z m) := by
  ext r <;> refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;>
    simp [appendCommonInfo_fst, appendCommonInfo_snd, tagCommonBefore]

private lemma timeTagged_stepCommCtrl_map (n : ℕ) (ϑ : ℝ)
    (σ' : JointStrategy (ti.timeTaggedMDP n ϑ).State ti.Action n)
    (t : Fin n) (τ : TrajBefore ti.State ti.Action t.1) :
    (ti.timeTaggedMDP n ϑ).stepCommCtrl 0 le_rfl zero_le_one σ' t
        (ti.tagTrajBefore n t.1 (Nat.le_of_lt t.isLt) τ) =
      ((ti.rawMDP n).stepCommCtrl 0 le_rfl zero_le_one
        (ti.untagJointStrategy n σ') t τ).map (ti.tagTrajAfter n t) := by
  rw [TwoAgentCommMDP.stepCommCtrl_def, TwoAgentCommMDP.stepCommCtrl_def, PMF.map_comp]
  let m : Bool → CommAct := fun i ↦ ((ti.untagJointStrategy n σ') i).comm t (τ.agentInfo i)
  have hch : channelPMF 0 le_rfl zero_le_one
      (ti.tagTrajBefore n t.1 (Nat.le_of_lt t.isLt) τ).currJointState m =
      (channelPMF 0 le_rfl zero_le_one τ.currJointState m).map
        (Option.map fun x i ↦ (x i, ULift.up ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩)) := by
    rw [channelPMF_zero, channelPMF_zero, PMF.pure_map]; congr 1
    by_cases h1 : commOr m = 1
    · simp only [noiselessMsg_def, h1, ↓reduceIte, Option.map_some]
      refine congrArg some (funext fun i ↦ ?_)
      simp [tagTrajBefore, TrajBefore.currJointState_apply]
    · simp [noiselessMsg_def, h1]
  change PMF.map _ (channelPMF 0 le_rfl zero_le_one _ m) = _
  rw [hch, PMF.map_comp]; congr 1; funext z; dsimp only [Function.comp_def]
  have hc := ti.appendCommonInfo_tagCommonBefore n t τ.2 z m
  refine Prod.ext (funext fun i ↦ Prod.ext rfl ?_) hc
  dsimp only [tagTrajAfter]; congr 1
  change (σ' i).ctrl t ((fun r ↦ ((τ.1 i).1 r, ULift.up ⟨r.1, by omega⟩), (τ.1 i).2),
    appendCommonInfo (ti.tagCommonBefore n t.1 (Nat.le_of_lt t.isLt) τ.2) _ m) = _
  rw [hc]; rfl

private lemma timeTagged_stepPlant_map (n : ℕ) (ϑ : ℝ) (t : Fin n)
    (τ : TrajAfter ti.State ti.Action t.1) :
    (ti.timeTaggedMDP n ϑ).stepPlant t (ti.tagTrajAfter n t τ) =
      ((ti.rawMDP n).stepPlant t τ).map (ti.tagTrajBefore n (t.1 + 1) t.isLt) := by
  rw [TwoAgentCommMDP.stepPlant_def, TwoAgentCommMDP.stepPlant_def, PMF.map_comp]
  have hj : (ti.timeTaggedMDP n ϑ).jointStepPMF t (ti.tagTrajAfter n t τ).currJointState
      (ti.tagTrajAfter n t τ).currJointAction =
      ((ti.rawMDP n).jointStepPMF t τ.currJointState τ.currJointAction).map
        (fun xNext i ↦ (xNext i, ULift.up ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩)) := by
    rw [TwoAgentCommMDP.jointStepPMF_def, TwoAgentCommMDP.jointStepPMF_def,
      ← prodPMF_map (fun i ↦ (ti.rawMDP n).localKernel i t
        (τ.currJointState i) (τ.currJointAction i))
      (fun _ x ↦ (x, ULift.up (⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩ : Fin (n + 1))))]
    congr 1; funext i
    rw [TwoAgentCommMDP.localKernel_def, TwoAgentCommMDP.localKernel_def, PMF.map_comp]; rfl
  rw [hj, PMF.map_comp]; congr 1; funext xNext
  refine Prod.ext (funext fun i ↦ Prod.ext ?_ rfl) rfl
  ext r : 1; refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;> simp [tagTrajBefore, tagTrajAfter]

private lemma timeTagged_rolloutBefore_eq (n : ℕ) (ϑ : ℝ)
    (σ' : JointStrategy (ti.timeTaggedMDP n ϑ).State ti.Action n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (ti.timeTaggedMDP n ϑ).rolloutBefore 0 le_rfl zero_le_one σ' k hk =
        ((ti.rawMDP n).rolloutBefore 0 le_rfl zero_le_one
          (ti.untagJointStrategy n σ') k hk).map (ti.tagTrajBefore n k hk)
  | 0, _ => by
      rw [TwoAgentCommMDP.rolloutBefore_zero, TwoAgentCommMDP.rolloutBefore_zero,
        TwoAgentCommMDP.initTrajBefore_def, TwoAgentCommMDP.initTrajBefore_def, PMF.map_comp,
        TwoAgentCommMDP.initJointPMF_def, TwoAgentCommMDP.initJointPMF_def,
        prodPMF_map ti.initDist (fun _ x ↦ (x, ULift.up 0)), PMF.map_comp]
      congr 1; funext x₀
      refine Prod.ext (funext fun i ↦ Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ Fin.elim0 r))
        (Prod.ext (funext fun r ↦ Fin.elim0 r) (funext fun r ↦ Fin.elim0 r))
      fin_cases r; rfl
  | k + 1, hk => by
      have ih := timeTagged_rolloutBefore_eq n ϑ σ' k (Nat.le_of_succ_le hk)
      rw [(ti.timeTaggedMDP n ϑ).rolloutBefore_succ 0 le_rfl zero_le_one σ' ⟨k, hk⟩,
        (ti.rawMDP n).rolloutBefore_succ 0 le_rfl zero_le_one
          (ti.untagJointStrategy n σ') ⟨k, hk⟩,
        TwoAgentCommMDP.rolloutAfter_def, TwoAgentCommMDP.rolloutAfter_def, ih,
        PMF.bind_map, PMF.bind_bind, PMF.bind_bind, PMF.map_bind]
      congr 1; funext τ; dsimp only [Function.comp_def]
      rw [ti.timeTagged_stepCommCtrl_map n ϑ σ' ⟨k, hk⟩ τ, PMF.bind_map, PMF.map_bind]
      congr 1; funext τAfter; exact ti.timeTagged_stepPlant_map n ϑ ⟨k, hk⟩ τAfter

private lemma timeTagged_rolloutAfter_eq (n : ℕ) (ϑ : ℝ)
    (σ' : JointStrategy (ti.timeTaggedMDP n ϑ).State ti.Action n) (t : Fin n) :
    (ti.timeTaggedMDP n ϑ).rolloutAfter 0 le_rfl zero_le_one σ' t =
      ((ti.rawMDP n).rolloutAfter 0 le_rfl zero_le_one
        (ti.untagJointStrategy n σ') t).map (ti.tagTrajAfter n t) := by
  rw [TwoAgentCommMDP.rolloutAfter_def, TwoAgentCommMDP.rolloutAfter_def,
    ti.timeTagged_rolloutBefore_eq n ϑ σ' t.1 (Nat.le_of_lt t.isLt), PMF.bind_map, PMF.map_bind]
  congr 1; funext τ; exact ti.timeTagged_stepCommCtrl_map n ϑ σ' t τ

private lemma timeTagged_expectedStateDepTotalCost_eq (n : ℕ) (ρ ϑ : ℝ)
    (σ' : JointStrategy (ti.timeTaggedMDP n ϑ).State ti.Action n) :
    (ti.timeTaggedMDP n ϑ).expectedStateDepTotalCost 0 le_rfl zero_le_one
        (fun x ↦ ϑ ^ (x false).2.down.1 * ρ) σ' =
      ti.discountedExpectedTotalCost n ρ ϑ (ti.untagJointStrategy n σ') := by
  rw [TwoAgentCommMDP.expectedStateDepTotalCost_def, discountedExpectedTotalCost_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show (ti.toUndiscountedMDP n).stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ ρ)
      (ti.untagJointStrategy n σ') t =
      (ti.rawMDP n).stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ ρ)
        (ti.untagJointStrategy n σ') t from rfl,
    TwoAgentCommMDP.stageExpectedStateDepCost_def, TwoAgentCommMDP.stageExpectedStateDepCost_def,
    ti.timeTagged_rolloutAfter_eq n ϑ σ' t, sum_pmf_map_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have htag : ((ti.tagTrajAfter n t τ).currJointState false).2.down.1 = t.1 := by
    simp [tagTrajAfter, TrajAfter.currJointState_apply]
  have h1 : (ti.rawMDP n).controlCost t τ.currJointState τ.currJointAction =
      ti.controlCost τ.currJointState τ.currJointAction := by simp
  have hs : (fun i ↦ ((ti.tagTrajAfter n t τ).currJointState i).1) = τ.currJointState := rfl
  have ha : (ti.tagTrajAfter n t τ).currJointAction = τ.currJointAction := rfl
  have hm : (ti.tagTrajAfter n t τ).currCommAct = τ.currCommAct := rfl
  change ((ti.rawMDP n).rolloutAfter 0 le_rfl zero_le_one (ti.untagJointStrategy n σ') t τ).toReal *
      (ϑ ^ t.1 * ti.controlCost (fun i ↦ ((ti.tagTrajAfter n t τ).currJointState i).1)
        (ti.tagTrajAfter n t τ).currJointAction +
        ϑ ^ ((ti.tagTrajAfter n t τ).currJointState false).2.down.1 * ρ *
          (if commOr (ti.tagTrajAfter n t τ).currCommAct = 1 then 1 else 0)) = _
  rw [htag, h1, hs, ha, hm]; ring

/-- Without loss of optimality, arbitrary full-history strategies can be reduced to centralized
coordinator strategies for the $n$-stage discounted cost. -/
theorem exists_coordinatorStrategy_discountedExpectedTotalCost_le (n : ℕ) (ρ ϑ : ℝ)
    (σ : JointStrategy ti.State ti.Action n) :
    ∃ d : CoordinatorStrategy ti.State ti.Action n,
      ti.discountedExpectedTotalCost n ρ ϑ d.toJointStrategy ≤
        ti.discountedExpectedTotalCost n ρ ϑ σ := by
  obtain ⟨s', hs'⟩ :=
    (ti.timeTaggedMDP n ϑ).exists_simplifiedJointStrategy_le_stateDep 0 le_rfl zero_le_one
      (fun x ↦ ϑ ^ (x false).2.down.1 * ρ) (ti.liftJointStrategy σ)
  refine ⟨coordinatorEquivSimplified.symm (ti.untagSimplifiedJointStrategy n s'), ?_⟩
  rw [CoordinatorStrategy.toJointStrategy_def, coordinatorEquivSimplified.apply_symm_apply,
    show (ti.untagSimplifiedJointStrategy n s').toJointStrategy =
      ti.untagJointStrategy n s'.toJointStrategy from rfl,
    ← ti.timeTagged_expectedStateDepTotalCost_eq n ρ ϑ s'.toJointStrategy]
  have hσ := ti.timeTagged_expectedStateDepTotalCost_eq n ρ ϑ (ti.liftJointStrategy σ)
  rw [ti.untagJointStrategy_liftJointStrategy] at hσ; exact hs'.trans_eq hσ

/-! ### Finite-Horizon Weighted Bellman Optimality and Approximation Bound -/

private noncomputable abbrev rawProbBefore (n : ℕ) (σ : JointStrategy ti.State ti.Action n)
    {k : ℕ} (hk : k ≤ n) (c : CommonInfoBefore ti.State k) : ℝ :=
  (ti.rawMDP n).probCommonBefore 0 le_rfl zero_le_one σ hk c

private noncomputable abbrev rawProbAfter (n : ℕ) (σ : JointStrategy ti.State ti.Action n)
    (t : Fin n) (cPlus : CommonInfoAfter ti.State t.1) : ℝ :=
  (ti.rawMDP n).probCommonAfter 0 le_rfl zero_le_one σ t cPlus

private noncomputable abbrev rawBelBefore (n : ℕ) (d : CoordinatorStrategy ti.State ti.Action n)
    {k : ℕ} (hk : k ≤ n) (c : CommonInfoBefore ti.State k) (i : Bool) : PMF (ti.State i) :=
  (ti.rawMDP n).coordBeliefBefore d i k hk c

private noncomputable abbrev rawBelAfter (n : ℕ) (d : CoordinatorStrategy ti.State ti.Action n)
    (t : Fin n) (cPlus : CommonInfoAfter ti.State t.1) (i : Bool) : PMF (ti.State i) :=
  (ti.rawMDP n).coordBeliefAfter d i t cPlus

private noncomputable abbrev rawStageCost (n : ℕ) (ρ : ℝ)
    (σ : JointStrategy ti.State ti.Action n) (t : Fin n) : ℝ :=
  (ti.rawMDP n).stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ ρ) σ t

private lemma raw_etaErasure_eq (n : ℕ) (i : Bool) (πi : PMF (ti.State i))
    (γi : CommPrescription ti.State i) (z : CommMsg ti.State) (mi : CommAct) :
    (ti.rawMDP n).etaErasure i πi γi z mi = ti.asOneStage.etaErasure i πi γi z mi := by
  cases z with
  | some xObs =>
      exact ((ti.rawMDP n).etaErasure_some i πi γi xObs mi).trans
        (ti.asOneStage.etaErasure_some i πi γi xObs mi).symm
  | none =>
      have hmass : (ti.rawMDP n).prescMatchMass i πi γi mi =
          ti.asOneStage.prescMatchMass i πi γi mi :=
        ((ti.rawMDP n).prescMatchMass_def i πi γi mi).trans
          (ti.asOneStage.prescMatchMass_def i πi γi mi).symm
      by_cases hpos : 0 < ti.asOneStage.prescMatchMass i πi γi mi
      · have hpos' : 0 < (ti.rawMDP n).prescMatchMass i πi γi mi := hmass ▸ hpos
        refine PMF.ext fun xi ↦ (ENNReal.toReal_eq_toReal_iff'
          (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
        have hL := (ti.rawMDP n).toReal_etaErasure_none_of_pos i πi γi mi hpos' xi
        have hR := ti.asOneStage.toReal_etaErasure_none_of_pos i πi γi mi hpos xi
        exact (hL.trans (congr_arg
          (((if γi xi = mi then (1 : ℝ) else 0) * (πi xi).toReal) / ·) hmass)).trans hR.symm
      · have h0 : ti.asOneStage.prescMatchMass i πi γi mi = 0 :=
          le_antisymm (not_lt.mp hpos) (ti.asOneStage.prescMatchMass_nonneg i πi γi mi)
        have h0' : (ti.rawMDP n).prescMatchMass i πi γi mi = 0 := hmass.trans h0
        exact ((ti.rawMDP n).etaErasure_none_of_eq_zero i πi γi mi h0').trans
          (ti.asOneStage.etaErasure_none_of_eq_zero i πi γi mi h0).symm

private lemma raw_etaNoiseless_eq (n : ℕ) (i : Bool) (πi : PMF (ti.State i))
    (γi : CommPrescription ti.State i) (z : CommMsg ti.State) :
    (ti.rawMDP n).etaNoiseless i πi γi z = ti.etaNoiseless i πi γi z :=
  (((ti.rawMDP n).etaErasure_zero i πi γi z).symm.trans
    (ti.raw_etaErasure_eq n i πi γi z 0)).trans
    ((ti.asOneStage.etaErasure_zero i πi γi z).trans (ti.etaNoiseless_def i πi γi z).symm)

private lemma raw_betaUpdate_eq (n : ℕ) (i : Bool) (t : Fin n) (πiPlus : PMF (ti.State i))
    (lam : CtrlPrescription ti.State ti.Action i) :
    (ti.rawMDP n).betaUpdate i t πiPlus lam = ti.betaUpdate i πiPlus lam := by
  have hL := (ti.rawMDP n).betaUpdate_def i t πiPlus lam
  have hR := (ti.betaUpdate_def i πiPlus lam).trans (ti.asOneStage.betaUpdate_def i 0 πiPlus lam)
  have hk : (fun xi ↦ (ti.rawMDP n).localKernel i t xi (lam xi)) =
      fun xi ↦ ti.asOneStage.localKernel i 0 xi (lam xi) := funext fun xi ↦
    ((ti.rawMDP n).localKernel_def i t xi (lam xi)).trans
      (ti.asOneStage.localKernel_def i 0 xi (lam xi)).symm
  exact (hL.trans (congr_arg (PMF.bind πiPlus) hk)).trans hR.symm

private lemma rawProbBefore_nonneg (n : ℕ) (σ : JointStrategy ti.State ti.Action n)
    {k : ℕ} (hk : k ≤ n) (c : CommonInfoBefore ti.State k) :
    0 ≤ ti.rawProbBefore n σ hk c := by
  rw [rawProbBefore, TwoAgentCommMDP.probCommonBefore_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma rawProbAfter_nonneg (n : ℕ) (σ : JointStrategy ti.State ti.Action n)
    (t : Fin n) (cPlus : CommonInfoAfter ti.State t.1) :
    0 ≤ ti.rawProbAfter n σ t cPlus := by
  rw [rawProbAfter, TwoAgentCommMDP.probCommonAfter_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma rawProbBefore_sum_eq_one (n : ℕ) (σ : JointStrategy ti.State ti.Action n)
    {k : ℕ} (hk : k ≤ n) : (∑ c : CommonInfoBefore ti.State k, ti.rawProbBefore n σ hk c) = 1 := by
  simp_rw [rawProbBefore, TwoAgentCommMDP.probCommonBefore_def, TwoAgentCommMDP.probBefore_def]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun τ : TrajBefore ti.State ti.Action k ↦
    ((ti.rawMDP n).rolloutBefore 0 le_rfl zero_le_one σ k hk τ).toReal)]
  exact PMF.sum_toReal_eq_one _

private lemma rawProbBefore_zero_sum_eq (n : ℕ) (σ : JointStrategy ti.State ti.Action n)
    (f : CommonInfoBefore ti.State 0 → ℝ) :
    (∑ c, ti.rawProbBefore n σ (Nat.zero_le n) c * f c) = f (Fin.elim0, Fin.elim0) := by
  have hu : ∀ c : CommonInfoBefore ti.State 0, c = (Fin.elim0, Fin.elim0) :=
    fun _ ↦ Prod.ext (funext fun x ↦ Fin.elim0 x) (funext fun x ↦ Fin.elim0 x)
  rw [show (∑ c, ti.rawProbBefore n σ (Nat.zero_le n) c * f c) =
      (∑ c, ti.rawProbBefore n σ (Nat.zero_le n) c) * f (Fin.elim0, Fin.elim0) from by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by rw [hu c],
    ti.rawProbBefore_sum_eq_one n σ (Nat.zero_le n), one_mul]

private lemma rawProbBefore_succ_eq_after (n : ℕ) (σ : JointStrategy ti.State ti.Action n)
    (t : Fin n) (cPlus : CommonInfoAfter ti.State t.1) :
    ti.rawProbBefore n σ t.isLt cPlus = ti.rawProbAfter n σ t cPlus := by
  classical
  have hb : ti.rawProbBefore n σ t.isLt cPlus =
      ∑ τ : TrajBefore ti.State ti.Action (t.1 + 1),
        ((ti.rawMDP n).rolloutBefore 0 le_rfl zero_le_one σ (t.1 + 1) t.isLt τ).toReal *
          (if τ.2 = cPlus then 1 else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single cPlus]
    · rw [rawProbBefore, TwoAgentCommMDP.probCommonBefore_def]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [TwoAgentCommMDP.probBefore_def]; simp
    · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hb, TwoAgentCommMDP.rolloutBefore_succ, sum_pmf_bind_toReal]
  simp_rw [TwoAgentCommMDP.stepPlant_def, sum_pmf_map_toReal]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single cPlus]
  · rw [rawProbAfter, TwoAgentCommMDP.probCommonAfter_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [TwoAgentCommMDP.probAfter_def, PMF.sum_toReal_eq_one]
  · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma rawProbJointStateCommonBefore_eq_mul (n : ℕ)
    (d : CoordinatorStrategy ti.State ti.Action n) {k : ℕ} (hk : k ≤ n)
    (x : ∀ i : Bool, ti.State i) (c : CommonInfoBefore ti.State k) :
    (ti.rawMDP n).probJointStateCommonBefore 0 le_rfl zero_le_one d.toJointStrategy hk x c =
      ((ti.rawBelBefore n d hk c false (x false)).toReal *
        (ti.rawBelBefore n d hk c true (x true)).toReal) *
        ti.rawProbBefore n d.toJointStrategy hk c := by
  classical
  by_cases hpos : 0 < ti.rawProbBefore n d.toJointStrategy hk c
  · have h := (ti.rawMDP n).condJointStateProbBefore_eq_prod_coordBelief
      0 le_rfl zero_le_one d hk x c hpos
    rw [TwoAgentCommMDP.condJointStateProbBefore_def, div_eq_iff (ne_of_gt hpos),
      Fintype.prod_bool] at h; linarith
  · have h0 := le_antisymm (not_lt.mp hpos) (ti.rawProbBefore_nonneg n _ hk c)
    have hle : (ti.rawMDP n).probJointStateCommonBefore 0 le_rfl zero_le_one
        d.toJointStrategy hk x c ≤ ti.rawProbBefore n d.toJointStrategy hk c := by
      rw [TwoAgentCommMDP.probJointStateCommonBefore_def, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ by split_ifs; exacts [PMF.apply_ne_top _ _, by simp]),
        Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c, rawProbBefore,
        TwoAgentCommMDP.probCommonBefore_def]
      · exact Finset.sum_le_sum fun _ _ ↦ by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hj0 := le_antisymm (hle.trans_eq h0)
      (by rw [TwoAgentCommMDP.probJointStateCommonBefore_def]; exact ENNReal.toReal_nonneg)
    rw [h0, hj0, mul_zero]

private lemma rawProbJointStateCommonAfter_eq_mul (n : ℕ)
    (d : CoordinatorStrategy ti.State ti.Action n) (t : Fin n)
    (x : ∀ i : Bool, ti.State i) (cPlus : CommonInfoAfter ti.State t.1) :
    (ti.rawMDP n).probJointStateCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t x cPlus =
      ((ti.rawBelAfter n d t cPlus false (x false)).toReal *
        (ti.rawBelAfter n d t cPlus true (x true)).toReal) *
        ti.rawProbAfter n d.toJointStrategy t cPlus := by
  classical
  by_cases hpos : 0 < ti.rawProbAfter n d.toJointStrategy t cPlus
  · have h := (ti.rawMDP n).condJointStateProbAfter_eq_prod_coordBelief
      0 le_rfl zero_le_one d t x cPlus hpos
    rw [TwoAgentCommMDP.condJointStateProbAfter_def, div_eq_iff (ne_of_gt hpos),
      Fintype.prod_bool] at h; linarith
  · have h0 := le_antisymm (not_lt.mp hpos) (ti.rawProbAfter_nonneg n _ t cPlus)
    have hle : (ti.rawMDP n).probJointStateCommonAfter 0 le_rfl zero_le_one
        d.toJointStrategy t x cPlus ≤ ti.rawProbAfter n d.toJointStrategy t cPlus := by
      rw [TwoAgentCommMDP.probJointStateCommonAfter_def, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ by split_ifs; exacts [PMF.apply_ne_top _ _, by simp]),
        Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single cPlus, rawProbAfter,
        TwoAgentCommMDP.probCommonAfter_def]
      · exact Finset.sum_le_sum fun _ _ ↦ by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hj0 := le_antisymm (hle.trans_eq h0)
      (by rw [TwoAgentCommMDP.probJointStateCommonAfter_def]; exact ENNReal.toReal_nonneg)
    rw [h0, hj0, mul_zero]

private lemma rawStageCost_coord_eq (n : ℕ) (ρ : ℝ)
    (d : CoordinatorStrategy ti.State ti.Action n) (t : Fin n) :
    ti.rawStageCost n ρ d.toJointStrategy t =
      (∑ c : CommonInfoBefore ti.State t.1,
        ti.rawProbBefore n d.toJointStrategy (Nat.le_of_lt t.isLt) c *
          (ρ * ∑ x : ∀ i : Bool, ti.State i,
            (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then (1 : ℝ) else 0) *
              ((ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c false (x false)).toReal *
                (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c true (x true)).toReal))) +
        ∑ cPlus : CommonInfoAfter ti.State t.1, ti.rawProbAfter n d.toJointStrategy t cPlus *
          ∑ x : ∀ i : Bool, ti.State i,
            ti.controlCost x (fun i ↦ d.ctrlPresc t i cPlus (x i)) *
              ((ti.rawBelAfter n d t cPlus false (x false)).toReal *
                (ti.rawBelAfter n d t cPlus true (x true)).toReal) := by
  let stepDet (τ₀ : TrajBefore ti.State ti.Action t.1) : TrajAfter ti.State ti.Action t.1 :=
    let m := fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i)
    let cPlus := appendCommonInfo τ₀.2 (noiselessMsg τ₀.currJointState m) m
    (fun i ↦ ((τ₀.1 i).1, Fin.snoc (τ₀.1 i).2 (d.ctrlPresc t i cPlus (τ₀.currJointState i))), cPlus)
  have hroll : (ti.rawMDP n).rolloutAfter 0 le_rfl zero_le_one d.toJointStrategy t =
      ((ti.rawMDP n).rolloutBefore 0 le_rfl zero_le_one d.toJointStrategy t.1
        (Nat.le_of_lt t.isLt)).map stepDet := by
    change ((ti.rawMDP n).rolloutBefore 0 le_rfl zero_le_one d.toJointStrategy t.1
        (Nat.le_of_lt t.isLt)).bind _ =
      ((ti.rawMDP n).rolloutBefore 0 le_rfl zero_le_one d.toJointStrategy t.1
        (Nat.le_of_lt t.isLt)).bind (fun τ₀ ↦ PMF.pure (stepDet τ₀))
    congr 1; funext τ₀; rw [TwoAgentCommMDP.stepCommCtrl_def]; dsimp only
    rw [channelPMF_zero, PMF.pure_map]; rfl
  rw [rawStageCost, TwoAgentCommMDP.stageExpectedStateDepCost_def]
  simp_rw [mul_add, Finset.sum_add_distrib]; rw [add_comm]; congr 1
  · have hmap := sum_pmf_map_toReal
      ((ti.rawMDP n).rolloutBefore 0 le_rfl zero_le_one d.toJointStrategy t.1 (Nat.le_of_lt t.isLt))
      (fun τ₀ ↦ (τ₀.currJointState, τ₀.2))
      (fun p ↦ ρ * if commOr (fun i ↦ d.commPresc t i p.2 (p.1 i)) = 1 then 1 else 0)
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hmap
    have hstep : ∀ τ₀ : TrajBefore ti.State ti.Action t.1,
        (stepDet τ₀).currCommAct = fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i) :=
      fun τ₀ ↦ by simp [stepDet, TrajAfter.currCommAct_apply, appendCommonInfo_def]
    rw [hroll, sum_pmf_map_toReal]; simp_rw [hstep, ← hmap]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (ti.rawMDP n).probJointStateCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
        (Nat.le_of_lt t.isLt) x c * _ = _
    rw [ti.rawProbJointStateCommonBefore_eq_mul n d (Nat.le_of_lt t.isLt) x c]; ring
  · have hact : (∑ τ : TrajAfter ti.State ti.Action t.1,
        ((ti.rawMDP n).rolloutAfter 0 le_rfl zero_le_one d.toJointStrategy t τ).toReal *
          (ti.rawMDP n).controlCost t τ.currJointState τ.currJointAction) =
        ∑ τ : TrajAfter ti.State ti.Action t.1,
          ((ti.rawMDP n).rolloutAfter 0 le_rfl zero_le_one d.toJointStrategy t τ).toReal *
            ti.controlCost τ.currJointState (fun i ↦ d.ctrlPresc t i τ.2 (τ.currJointState i)) := by
      rw [hroll, sum_pmf_map_toReal, sum_pmf_map_toReal]
      refine Finset.sum_congr rfl fun τ₀ _ ↦ congr_arg _ ?_
      have hc : (ti.rawMDP n).controlCost t (stepDet τ₀).currJointState
          (stepDet τ₀).currJointAction =
          ti.controlCost (stepDet τ₀).currJointState (stepDet τ₀).currJointAction := by simp
      have ha : (stepDet τ₀).currJointAction =
          fun i ↦ d.ctrlPresc t i (stepDet τ₀).2 ((stepDet τ₀).currJointState i) := by
        funext i; simp [stepDet, TrajAfter.currJointAction_apply, TrajAfter.currJointState_apply]
      rw [hc, ha]
    have hmap := sum_pmf_map_toReal
      ((ti.rawMDP n).rolloutAfter 0 le_rfl zero_le_one d.toJointStrategy t)
      (fun τ ↦ (τ.currJointState, τ.2))
      (fun p ↦ ti.controlCost p.1 (fun i ↦ d.ctrlPresc t i p.2 (p.1 i)))
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hmap; rw [hact, ← hmap]
    refine Finset.sum_congr rfl fun cPlus _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (ti.rawMDP n).probJointStateCommonAfter 0 le_rfl zero_le_one d.toJointStrategy
        t x cPlus * _ = _
    rw [ti.rawProbJointStateCommonAfter_eq_mul n d t x cPlus]; ring

private lemma raw_sum_probCommonAfter_value_eq (n : ℕ)
    (d : CoordinatorStrategy ti.State ti.Action n) (t : Fin n)
    (VAfter : (∀ i : Bool, PMF (ti.State i)) → ℝ) :
    (∑ cPlus : CommonInfoAfter ti.State t.1,
      ti.rawProbAfter n d.toJointStrategy t cPlus * VAfter (ti.rawBelAfter n d t cPlus)) =
      ∑ c : CommonInfoBefore ti.State t.1,
        ti.rawProbBefore n d.toJointStrategy (Nat.le_of_lt t.isLt) c *
          (ti.probNoiselessObsNone (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c)
              (fun i ↦ d.commPresc t i c) *
            VAfter (fun i ↦ ti.etaNoiseless i (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c i)
              (d.commPresc t i c) none) +
            ∑ xObs : ∀ i : Bool, ti.State i,
              ti.probNoiselessObsSome (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c)
                (fun i ↦ d.commPresc t i c) xObs *
              VAfter (fun i ↦ PMF.pure (xObs i))) := by
  let e : CommonInfoBefore ti.State t.1 × CommMsg ti.State × (Bool → CommAct) ≃
      CommonInfoAfter ti.State t.1 :=
    ⟨fun p ↦ appendCommonInfo p.1 p.2.1 p.2.2,
      fun cPlus ↦ ((Fin.init cPlus.1, Fin.init cPlus.2),
        cPlus.1 (Fin.last t.1), cPlus.2 (Fin.last t.1)),
      fun p ↦ by simp [appendCommonInfo_def], fun cPlus ↦ by simp [appendCommonInfo_def]⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Fintype.sum_prod_type]
  have hterm : ∀ z : CommMsg ti.State, ∀ m : Bool → CommAct,
      ti.rawProbAfter n d.toJointStrategy t (appendCommonInfo c z m) *
        VAfter (ti.rawBelAfter n d t (appendCommonInfo c z m)) =
      ti.rawProbAfter n d.toJointStrategy t (appendCommonInfo c z m) *
        VAfter (fun i ↦ (ti.rawMDP n).etaNoiseless i
          (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c i) (d.commPresc t i c) z) := by
    intro z m
    by_cases hpos : 0 < ti.rawProbAfter n d.toJointStrategy t (appendCommonInfo c z m)
    · congr 2; funext i
      simpa [appendCommonInfo_def] using
        (ti.rawMDP n).coordBeliefAfter_eq_etaNoiseless_of_pos d t i (appendCommonInfo c z m) hpos
    · have h0 := le_antisymm (not_lt.mp hpos) (ti.rawProbAfter_nonneg n _ t _)
      rw [h0, zero_mul, zero_mul]
  have hsum : (∑ z : CommMsg ti.State, ∑ m : Bool → CommAct,
      ti.rawProbAfter n d.toJointStrategy t (appendCommonInfo c z m) *
        VAfter (ti.rawBelAfter n d t (appendCommonInfo c z m))) =
      ∑ z : CommMsg ti.State,
        (∑ m : Bool → CommAct,
          (ti.rawMDP n).probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
            (appendCommonInfo c z m)) *
          VAfter (fun i ↦ (ti.rawMDP n).etaNoiseless i
            (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c i) (d.commPresc t i c) z) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ hterm z m
  change (∑ z : CommMsg ti.State, ∑ m : Bool → CommAct,
      ti.rawProbAfter n d.toJointStrategy t (appendCommonInfo c z m) *
        VAfter (ti.rawBelAfter n d t (appendCommonInfo c z m))) = _
  rw [hsum, Fintype.sum_option, (ti.rawMDP n).noiseless_sum_probCommonAfter_none_eq]
  simp_rw [(ti.rawMDP n).noiseless_sum_probCommonAfter_some_eq, TwoAgentCommMDP.etaNoiseless_some,
    ti.raw_etaNoiseless_eq]
  have hfac : ∀ xObs : ∀ i : Bool, ti.State i,
      (ti.probNoiselessObsSome (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c)
          (fun i ↦ d.commPresc t i c) xObs *
        ti.rawProbBefore n d.toJointStrategy (Nat.le_of_lt t.isLt) c) *
        VAfter (fun i ↦ PMF.pure (xObs i)) =
      ti.rawProbBefore n d.toJointStrategy (Nat.le_of_lt t.isLt) c *
        (ti.probNoiselessObsSome (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c)
          (fun i ↦ d.commPresc t i c) xObs * VAfter (fun i ↦ PMF.pure (xObs i))) :=
    fun _ ↦ by ring
  change ((ti.probNoiselessObsNone (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c)
      (fun i ↦ d.commPresc t i c) *
      ti.rawProbBefore n d.toJointStrategy (Nat.le_of_lt t.isLt) c) *
      VAfter (fun i ↦ ti.etaNoiseless i (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c i)
        (d.commPresc t i c) none) +
    ∑ xObs, (ti.probNoiselessObsSome (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c)
      (fun i ↦ d.commPresc t i c) xObs *
      ti.rawProbBefore n d.toJointStrategy (Nat.le_of_lt t.isLt) c) *
      VAfter (fun i ↦ PMF.pure (xObs i))) = _
  simp_rw [hfac, ← Finset.mul_sum]; ring

private lemma raw_bellman_step_core (n : ℕ) (ρ ϑ : ℝ) (W : BeliefValueSpace ti.State)
    (d : CoordinatorStrategy ti.State ti.Action n) (t : Fin n) :
    (∑ c : CommonInfoBefore ti.State t.1,
      ti.rawProbBefore n d.toJointStrategy (Nat.le_of_lt t.isLt) c *
        (ρ * ∑ x : ∀ i : Bool, ti.State i,
          (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then (1 : ℝ) else 0) *
            ((ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c false (x false)).toReal *
              (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c true (x true)).toReal))) +
      (∑ cPlus : CommonInfoAfter ti.State t.1, ti.rawProbAfter n d.toJointStrategy t cPlus *
        ti.ctrlBellmanVal ϑ W (ti.rawBelAfter n d t cPlus) (fun i ↦ d.ctrlPresc t i cPlus)) =
      ti.rawStageCost n ρ d.toJointStrategy t +
        ϑ * ∑ cNext : CommonInfoBefore ti.State (t.1 + 1),
          ti.rawProbBefore n d.toJointStrategy t.isLt cNext *
            W (ti.rawBelBefore n d t.isLt cNext) := by
  simp_rw [ctrlBellmanVal_def, mul_add, Finset.sum_add_distrib, ← add_assoc]
  rw [← ti.rawStageCost_coord_eq n ρ d t]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun cPlus _ ↦ ?_
  rw [ti.rawProbBefore_succ_eq_after n _ t cPlus,
    show ti.rawBelBefore n d t.isLt cPlus =
      fun i ↦ ti.betaUpdate i (ti.rawBelAfter n d t cPlus i) (d.ctrlPresc t i cPlus)
    from funext fun i ↦ by
      rw [rawBelBefore, (ti.rawMDP n).coordBeliefBefore_succ d i t cPlus, ti.raw_betaUpdate_eq]]
  ring

private lemma raw_fin_succ_sum (n r k : ℕ) (hkr : k + (r + 1) = n) (ρ ϑ : ℝ)
    (σ : JointStrategy ti.State ti.Action n) :
    (∑ j : Fin (r + 1), ϑ ^ j.1 * ti.rawStageCost n ρ σ ⟨k + j.1, by omega⟩) =
      ti.rawStageCost n ρ σ ⟨k, by omega⟩ +
        ϑ * ∑ j : Fin r, ϑ ^ j.1 * ti.rawStageCost n ρ σ ⟨k + 1 + j.1, by omega⟩ := by
  simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, add_zero, Fin.val_succ,
    pow_succ', mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congr_arg (fun s : Fin n ↦ ϑ * (ϑ ^ j.1 * ti.rawStageCost n ρ σ s))
    (Fin.ext (by simp; omega))

private lemma weighted_bellman_le (n : ℕ) (ρ : ℝ) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ)
    (V : BeliefValueSpace ti.State) (d : CoordinatorStrategy ti.State ti.Action n) :
    ∀ (r k : ℕ) (hkr : k + r = n),
      (∑ c : CommonInfoBefore ti.State k,
        ti.rawProbBefore n d.toJointStrategy (by omega) c *
          ((ti.infiniteHorizonBellmanOp ρ ϑ)^[r] V) (ti.rawBelBefore n d (by omega) c)) ≤
        (∑ j : Fin r, ϑ ^ j.1 * ti.rawStageCost n ρ d.toJointStrategy ⟨k + j.1, by omega⟩) +
          ϑ ^ r * ∑ c : CommonInfoBefore ti.State n,
            ti.rawProbBefore n d.toJointStrategy le_rfl c * V (ti.rawBelBefore n d le_rfl c)
  | 0, k, hkr => by
      have hk : k = n := by omega
      subst hk; simp
  | r + 1, k, hkr => by
      have hk : k < n := by omega
      let t : Fin n := ⟨k, hk⟩
      let W := (ti.infiniteHorizonBellmanOp ρ ϑ)^[r] V
      have ih := mul_le_mul_of_nonneg_left
        (weighted_bellman_le n ρ hϑ0 V d r (k + 1) (by omega)) hϑ0
      rw [mul_add, ← mul_assoc, ← pow_succ'] at ih
      have h1 : (∑ c, ti.rawProbBefore n d.toJointStrategy (Nat.le_of_lt t.isLt) c *
            (ti.infiniteHorizonBellmanOp ρ ϑ W) (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c)) ≤
          (∑ c, ti.rawProbBefore n d.toJointStrategy (Nat.le_of_lt t.isLt) c *
              (ρ * ∑ x : ∀ i : Bool, ti.State i,
                (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then (1 : ℝ) else 0) *
                  ((ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c false (x false)).toReal *
                    (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c true (x true)).toReal))) +
            ∑ cPlus, ti.rawProbAfter n d.toJointStrategy t cPlus *
              ti.infiniteHorizonCtrlBellmanOp ϑ W (ti.rawBelAfter n d t cPlus) := by
        rw [ti.raw_sum_probCommonAfter_value_eq n d t (ti.infiniteHorizonCtrlBellmanOp ϑ W),
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun c _ ↦ ?_; rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (ti.rawProbBefore_nonneg n _ _ c)
        rw [infiniteHorizonBellmanOp_apply, ← add_assoc]
        exact Finset.inf'_le (ti.commBellmanVal ρ ϑ W (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c))
          (Finset.mem_univ (fun i ↦ d.commPresc t i c))
      have h2 : (∑ cPlus, ti.rawProbAfter n d.toJointStrategy t cPlus *
            ti.infiniteHorizonCtrlBellmanOp ϑ W (ti.rawBelAfter n d t cPlus)) ≤
          ∑ cPlus, ti.rawProbAfter n d.toJointStrategy t cPlus *
            ti.ctrlBellmanVal ϑ W (ti.rawBelAfter n d t cPlus) (fun i ↦ d.ctrlPresc t i cPlus) := by
        refine Finset.sum_le_sum fun cPlus _ ↦
          mul_le_mul_of_nonneg_left ?_ (ti.rawProbAfter_nonneg n _ t cPlus)
        rw [infiniteHorizonCtrlBellmanOp_apply]
        exact Finset.inf'_le _ (Finset.mem_univ (fun i ↦ d.ctrlPresc t i cPlus))
      calc
        (∑ c, ti.rawProbBefore n d.toJointStrategy (by omega) c *
            ((ti.infiniteHorizonBellmanOp ρ ϑ)^[r + 1] V) (ti.rawBelBefore n d (by omega) c))
          = ∑ c, ti.rawProbBefore n d.toJointStrategy (Nat.le_of_lt t.isLt) c *
              (ti.infiniteHorizonBellmanOp ρ ϑ W) (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c)
                := by
              simp [Function.iterate_succ_apply', W, t]
        _ ≤ _ := h1.trans ((add_le_add le_rfl h2).trans_eq (ti.raw_bellman_step_core n ρ ϑ W d t))
        _ ≤ (∑ j : Fin (r + 1), ϑ ^ j.1 * ti.rawStageCost n ρ d.toJointStrategy ⟨k +
          j.1, by omega⟩) +
              ϑ ^ (r + 1) * ∑ c, ti.rawProbBefore n d.toJointStrategy le_rfl c *
                V (ti.rawBelBefore n d le_rfl c) := by
              rw [ti.raw_fin_succ_sum n r k hkr ρ ϑ d.toJointStrategy, add_assoc]
              exact add_le_add le_rfl ih

/-- For $\vartheta \ge 0$, `((infiniteHorizonBellmanOp ρ ϑ)^[n] V) ti.initDist` lower-bounds the
$n$-stage discounted cost plus $\vartheta^n$ times the expected terminal value $V(\Pi_n)$. -/
theorem iterate_infiniteHorizonBellmanOp_le_discountedExpectedTotalCost_add
    (n : ℕ) (ρ : ℝ) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (V : BeliefValueSpace ti.State)
    (d : CoordinatorStrategy ti.State ti.Action n) :
    ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n] V) ti.initDist ≤
      ti.discountedExpectedTotalCost n ρ ϑ d.toJointStrategy +
        ϑ ^ n * ∑ c : CommonInfoBefore ti.State n,
          (ti.toUndiscountedMDP n).probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
            le_rfl c *
            V (fun i ↦ (ti.toUndiscountedMDP n).coordBeliefBefore d i n le_rfl c) := by
  have h := ti.weighted_bellman_le n ρ hϑ0 V d n 0 (Nat.zero_add n)
  rw [ti.rawProbBefore_zero_sum_eq] at h
  exact h.trans_eq (by
    congr 1; rw [discountedExpectedTotalCost_def]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 2; ext; simp)

private lemma raw_coordBeliefBefore_coordStrategyOfBeliefPolicy (n : ℕ)
    (commPol : Fin n → (∀ i : Bool, PMF (ti.State i)) → ∀ i : Bool, CommPrescription ti.State i)
    (ctrlPol : Fin n → (∀ i : Bool, PMF (ti.State i)) →
      ∀ i : Bool, CtrlPrescription ti.State ti.Action i) :
    ∀ (k : ℕ) (hk : k ≤ n) (c : CommonInfoBefore ti.State k),
      ti.rawBelBefore n ((ti.rawMDP n).coordStrategyOfBeliefPolicy commPol ctrlPol) hk c =
        (ti.rawMDP n).policyBeliefBefore commPol ctrlPol k hk c
  | 0, _, _ => rfl
  | k + 1, hk, c => by
      let d := (ti.rawMDP n).coordStrategyOfBeliefPolicy commPol ctrlPol
      let cPrev : CommonInfoBefore ti.State k := (Fin.init c.1, Fin.init c.2)
      have ih := raw_coordBeliefBefore_coordStrategyOfBeliefPolicy n commPol ctrlPol
        k (Nat.le_of_succ_le hk) cPrev
      funext i
      change (ti.rawMDP n).coordBeliefBefore d i (k + 1) hk c = _
      rw [TwoAgentCommMDP.coordBeliefBefore_succ _ d i ⟨k, hk⟩ c]
      have hafter : ti.rawBelAfter n d ⟨k, hk⟩ c =
          (ti.rawMDP n).policyBeliefAfter commPol ctrlPol ⟨k, hk⟩ c := by
        funext j; rw [rawBelAfter, TwoAgentCommMDP.coordBeliefAfter_def]
        rw [show d.commPresc ⟨k, hk⟩ j cPrev = commPol ⟨k, hk⟩
          ((ti.rawMDP n).policyBeliefBefore commPol ctrlPol k (Nat.le_of_succ_le hk) cPrev) j
          from rfl]
        change (ti.rawMDP n).etaErasure j (ti.rawBelBefore n d (Nat.le_of_succ_le hk) cPrev j) _
          (c.1 (Fin.last k)) (c.2 (Fin.last k) j) = _
        rw [ih]; rfl
      rw [show d.ctrlPresc ⟨k, hk⟩ i c =
        ctrlPol ⟨k, hk⟩ ((ti.rawMDP n).policyBeliefAfter commPol ctrlPol ⟨k, hk⟩ c) i from rfl]
      exact congr_arg (fun πP ↦ (ti.rawMDP n).betaUpdate i ⟨k, hk⟩ (πP i)
        (ctrlPol ⟨k, hk⟩ ((ti.rawMDP n).policyBeliefAfter commPol ctrlPol ⟨k, hk⟩ c) i)) hafter

private lemma raw_coordBeliefAfter_coordStrategyOfBeliefPolicy (n : ℕ)
    (commPol : Fin n → (∀ i : Bool, PMF (ti.State i)) → ∀ i : Bool, CommPrescription ti.State i)
    (ctrlPol : Fin n → (∀ i : Bool, PMF (ti.State i)) →
      ∀ i : Bool, CtrlPrescription ti.State ti.Action i)
    (t : Fin n) (cPlus : CommonInfoAfter ti.State t.1) :
    ti.rawBelAfter n ((ti.rawMDP n).coordStrategyOfBeliefPolicy commPol ctrlPol) t cPlus =
      (ti.rawMDP n).policyBeliefAfter commPol ctrlPol t cPlus := by
  let cPrev : CommonInfoBefore ti.State t.1 := (Fin.init cPlus.1, Fin.init cPlus.2)
  have ih := ti.raw_coordBeliefBefore_coordStrategyOfBeliefPolicy n commPol ctrlPol
    t.1 (Nat.le_of_lt t.isLt) cPrev
  funext i; rw [rawBelAfter, TwoAgentCommMDP.coordBeliefAfter_def]
  rw [show (((ti.rawMDP n).coordStrategyOfBeliefPolicy commPol ctrlPol).commPresc t i cPrev) =
    commPol t ((ti.rawMDP n).policyBeliefBefore commPol ctrlPol t.1
      (Nat.le_of_lt t.isLt) cPrev) i from rfl]
  exact congr_arg (fun πP ↦ (ti.rawMDP n).etaErasure i (πP i)
    (commPol t ((ti.rawMDP n).policyBeliefBefore commPol ctrlPol t.1
      (Nat.le_of_lt t.isLt) cPrev) i)
    (cPlus.1 (Fin.last t.1)) (cPlus.2 (Fin.last t.1) i)) ih

private lemma weighted_bellman_eq_of_greedy (n : ℕ) (ρ ϑ : ℝ) (V : BeliefValueSpace ti.State)
    (d : CoordinatorStrategy ti.State ti.Action n)
    (hcomm : ∀ (t : Fin n) (c : CommonInfoBefore ti.State t.1),
      let π := ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c
      let W := (ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - t.1] V
      ti.commBellmanVal ρ ϑ W π (fun i ↦ d.commPresc t i c) = ti.infiniteHorizonBellmanOp ρ ϑ W π)
    (hctrl : ∀ (t : Fin n) (cPlus : CommonInfoAfter ti.State t.1),
      let πPlus := ti.rawBelAfter n d t cPlus
      let W := (ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - t.1] V
      ti.ctrlBellmanVal ϑ W πPlus (fun i ↦ d.ctrlPresc t i cPlus) =
        ti.infiniteHorizonCtrlBellmanOp ϑ W πPlus) :
    ∀ (r k : ℕ) (hkr : k + r = n),
      (∑ c : CommonInfoBefore ti.State k,
        ti.rawProbBefore n d.toJointStrategy (by omega) c *
          ((ti.infiniteHorizonBellmanOp ρ ϑ)^[r] V) (ti.rawBelBefore n d (by omega) c)) =
        (∑ j : Fin r, ϑ ^ j.1 * ti.rawStageCost n ρ d.toJointStrategy ⟨k + j.1, by omega⟩) +
          ϑ ^ r * ∑ c : CommonInfoBefore ti.State n,
            ti.rawProbBefore n d.toJointStrategy le_rfl c * V (ti.rawBelBefore n d le_rfl c)
  | 0, k, hkr => by
      have hk : k = n := by omega
      subst hk; simp
  | r + 1, k, hkr => by
      have hk : k < n := by omega
      let t : Fin n := ⟨k, hk⟩
      have hr : r = n - 1 - k := by omega
      let W := (ti.infiniteHorizonBellmanOp ρ ϑ)^[r] V
      have ih := congr_arg (ϑ * ·)
        (weighted_bellman_eq_of_greedy n ρ ϑ V d hcomm hctrl r (k + 1) (by omega))
      rw [mul_add, ← mul_assoc, ← pow_succ'] at ih
      have h1 : (∑ c, ti.rawProbBefore n d.toJointStrategy (Nat.le_of_lt t.isLt) c *
            (ti.infiniteHorizonBellmanOp ρ ϑ W) (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c)) =
          (∑ c, ti.rawProbBefore n d.toJointStrategy (Nat.le_of_lt t.isLt) c *
              (ρ * ∑ x : ∀ i : Bool, ti.State i,
                (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then (1 : ℝ) else 0) *
                  ((ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c false (x false)).toReal *
                    (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c true (x true)).toReal))) +
            ∑ cPlus, ti.rawProbAfter n d.toJointStrategy t cPlus *
              ti.infiniteHorizonCtrlBellmanOp ϑ W (ti.rawBelAfter n d t cPlus) := by
        rw [ti.raw_sum_probCommonAfter_value_eq n d t (ti.infiniteHorizonCtrlBellmanOp ϑ W),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [← mul_add]; congr 1
        simpa [W, hr, t, commBellmanVal_def, add_assoc] using (hcomm t c).symm
      have h2 : (∑ cPlus, ti.rawProbAfter n d.toJointStrategy t cPlus *
            ti.infiniteHorizonCtrlBellmanOp ϑ W (ti.rawBelAfter n d t cPlus)) =
          ∑ cPlus, ti.rawProbAfter n d.toJointStrategy t cPlus *
            ti.ctrlBellmanVal ϑ W (ti.rawBelAfter n d t cPlus) (fun i ↦ d.ctrlPresc t i cPlus) := by
        refine Finset.sum_congr rfl fun cPlus _ ↦ congr_arg _ ?_
        simpa [W, hr, t] using (hctrl t cPlus).symm
      calc
        (∑ c, ti.rawProbBefore n d.toJointStrategy (by omega) c *
            ((ti.infiniteHorizonBellmanOp ρ ϑ)^[r + 1] V) (ti.rawBelBefore n d (by omega) c))
          = ∑ c, ti.rawProbBefore n d.toJointStrategy (Nat.le_of_lt t.isLt) c *
              (ti.infiniteHorizonBellmanOp ρ ϑ W) (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c)
                := by
              simp [Function.iterate_succ_apply', W, t]
        _ = ti.rawStageCost n ρ d.toJointStrategy t +
              ϑ * ∑ cNext, ti.rawProbBefore n d.toJointStrategy t.isLt cNext *
                W (ti.rawBelBefore n d t.isLt cNext) := by
              rw [h1, h2, ti.raw_bellman_step_core n ρ ϑ W d t]
        _ = _ := by
              dsimp only [W] at ih; rw [ih, ti.raw_fin_succ_sum n r k hkr ρ ϑ d.toJointStrategy]
              ring

/-- Finite-horizon Bellman-greedy coordinator strategy parameterized by terminal value `V`. -/
noncomputable def finiteHorizonDiscountedCoordStrategy (n : ℕ) (ρ ϑ : ℝ)
    (V : BeliefValueSpace ti.State) : CoordinatorStrategy ti.State ti.Action n :=
  (ti.toUndiscountedMDP n).coordStrategyOfBeliefPolicy
    (fun t ↦ ti.optCommPolicyFor ρ ϑ ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - t.1] V))
    (fun t ↦ ti.optCtrlPolicyFor ϑ ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - t.1] V))

/-- Exact attainment equality for `finiteHorizonDiscountedCoordStrategy n ρ ϑ V`. -/
theorem iterate_infiniteHorizonBellmanOp_eq_finiteHorizon_add (n : ℕ) (ρ ϑ : ℝ)
    (V : BeliefValueSpace ti.State) :
    ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n] V) ti.initDist =
      ti.discountedExpectedTotalCost n ρ ϑ
          (ti.finiteHorizonDiscountedCoordStrategy n ρ ϑ V).toJointStrategy +
        ϑ ^ n * ∑ c : CommonInfoBefore ti.State n,
          (ti.toUndiscountedMDP n).probCommonBefore 0 le_rfl zero_le_one
              (ti.finiteHorizonDiscountedCoordStrategy n ρ ϑ V).toJointStrategy le_rfl c *
            V (fun i ↦ (ti.toUndiscountedMDP n).coordBeliefBefore
              (ti.finiteHorizonDiscountedCoordStrategy n ρ ϑ V) i n le_rfl c) := by
  let commPol : Fin n → (∀ i : Bool, PMF (ti.State i)) → ∀ i : Bool, CommPrescription ti.State i :=
    fun t ↦ ti.optCommPolicyFor ρ ϑ ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - t.1] V)
  let ctrlPol : Fin n → (∀ i : Bool, PMF (ti.State i)) →
      ∀ i : Bool, CtrlPrescription ti.State ti.Action i :=
    fun t ↦ ti.optCtrlPolicyFor ϑ ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - t.1] V)
  let d : CoordinatorStrategy ti.State ti.Action n :=
    (ti.rawMDP n).coordStrategyOfBeliefPolicy commPol ctrlPol
  have hcomm : ∀ (t : Fin n) (c : CommonInfoBefore ti.State t.1),
      ti.commBellmanVal ρ ϑ ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - t.1] V)
          (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c) (fun i ↦ d.commPresc t i c) =
        ti.infiniteHorizonBellmanOp ρ ϑ ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - t.1] V)
          (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c) := fun t c ↦ by
    have hbel := ti.raw_coordBeliefBefore_coordStrategyOfBeliefPolicy n commPol ctrlPol
      t.1 (Nat.le_of_lt t.isLt) c
    have hd : (fun i ↦ d.commPresc t i c) =
        commPol t (ti.rawBelBefore n d (Nat.le_of_lt t.isLt) c) := by
      change commPol t ((ti.rawMDP n).policyBeliefBefore commPol ctrlPol t.1
        (Nat.le_of_lt t.isLt) c) = _
      rw [← hbel]
    exact (congr_arg _ hd).trans (ti.infiniteHorizonBellmanOp_optCommPolicyFor_eq ρ ϑ _ _)
  have hctrl : ∀ (t : Fin n) (cPlus : CommonInfoAfter ti.State t.1),
      ti.ctrlBellmanVal ϑ ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - t.1] V)
          (ti.rawBelAfter n d t cPlus) (fun i ↦ d.ctrlPresc t i cPlus) =
        ti.infiniteHorizonCtrlBellmanOp ϑ ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - t.1] V)
          (ti.rawBelAfter n d t cPlus) := fun t cPlus ↦ by
    have hbel := ti.raw_coordBeliefAfter_coordStrategyOfBeliefPolicy n commPol ctrlPol t cPlus
    have hd : (fun i ↦ d.ctrlPresc t i cPlus) = ctrlPol t (ti.rawBelAfter n d t cPlus) := by
      change ctrlPol t ((ti.rawMDP n).policyBeliefAfter commPol ctrlPol t cPlus) = _
      rw [← hbel]
    exact (congr_arg _ hd).trans (ti.infiniteHorizonCtrlBellmanOp_optCtrlPolicyFor_eq ϑ _ _)
  have h := ti.weighted_bellman_eq_of_greedy n ρ ϑ V d hcomm hctrl n 0 (Nat.zero_add n)
  rw [ti.rawProbBefore_zero_sum_eq] at h
  refine h.trans ?_
  change _ = ti.discountedExpectedTotalCost n ρ ϑ d.toJointStrategy +
    ϑ ^ n * ∑ c : CommonInfoBefore ti.State n,
      (ti.rawMDP n).probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy le_rfl c *
        V (fun i ↦ (ti.rawMDP n).coordBeliefBefore d i n le_rfl c)
  congr 1; rw [discountedExpectedTotalCost_def]
  exact Finset.sum_congr rfl fun j _ ↦ by congr 2; ext; simp

/-- Optimal $n$-stage discounted coordinator strategy (`finiteHorizonDiscountedCoordStrategy`
with $V = 0$). -/
noncomputable def optFiniteHorizonDiscountedCoordStrategy (n : ℕ) (ρ ϑ : ℝ) :
    CoordinatorStrategy ti.State ti.Action n :=
  ti.finiteHorizonDiscountedCoordStrategy n ρ ϑ 0

/-- For $\vartheta \ge 0$, `((infiniteHorizonBellmanOp ρ ϑ)^[n] 0) ti.initDist` lower-bounds the
$n$-stage discounted expected total cost of **every** `JointStrategy`. -/
theorem iterate_infiniteHorizonBellmanOp_zero_le_discountedExpectedTotalCost
    (n : ℕ) (ρ : ℝ) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (σ : JointStrategy ti.State ti.Action n) :
    ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n] 0) ti.initDist ≤
      ti.discountedExpectedTotalCost n ρ ϑ σ := by
  obtain ⟨d, hd⟩ := ti.exists_coordinatorStrategy_discountedExpectedTotalCost_le n ρ ϑ σ
  have hlow := ti.iterate_infiniteHorizonBellmanOp_le_discountedExpectedTotalCost_add n ρ hϑ0 0 d
  have hsum0 : (∑ c : CommonInfoBefore ti.State n,
      (ti.toUndiscountedMDP n).probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy le_rfl c *
        (0 : BeliefValueSpace ti.State)
          (fun i ↦ (ti.toUndiscountedMDP n).coordBeliefBefore d i n le_rfl c)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ mul_zero _
  rw [hsum0, mul_zero, add_zero] at hlow; exact hlow.trans hd

/-- `optFiniteHorizonDiscountedCoordStrategy` achieves `((infiniteHorizonBellmanOp ρ ϑ)^[n] 0)
ti.initDist`. -/
theorem discountedExpectedTotalCost_optFiniteHorizon_eq (n : ℕ) (ρ ϑ : ℝ) :
    ti.discountedExpectedTotalCost n ρ ϑ
        (ti.optFiniteHorizonDiscountedCoordStrategy n ρ ϑ).toJointStrategy =
      ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n] 0) ti.initDist := by
  have heq := ti.iterate_infiniteHorizonBellmanOp_eq_finiteHorizon_add n ρ ϑ 0
  have hsum0 : (∑ c : CommonInfoBefore ti.State n,
      (ti.toUndiscountedMDP n).probCommonBefore 0 le_rfl zero_le_one
          (ti.finiteHorizonDiscountedCoordStrategy n ρ ϑ 0).toJointStrategy le_rfl c *
        (0 : BeliefValueSpace ti.State)
          (fun i ↦ (ti.toUndiscountedMDP n).coordBeliefBefore
            (ti.finiteHorizonDiscountedCoordStrategy n ρ ϑ 0) i n le_rfl c)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ mul_zero _
  rw [hsum0, mul_zero, add_zero] at heq; exact heq.symm

/-- Global $n$-stage discounted optimality of `optFiniteHorizonDiscountedCoordStrategy`. -/
theorem discountedExpectedTotalCost_optFiniteHorizon_le (n : ℕ) (ρ : ℝ) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ)
    (σ : JointStrategy ti.State ti.Action n) :
    ti.discountedExpectedTotalCost n ρ ϑ
        (ti.optFiniteHorizonDiscountedCoordStrategy n ρ ϑ).toJointStrategy ≤
      ti.discountedExpectedTotalCost n ρ ϑ σ := by
  rw [ti.discountedExpectedTotalCost_optFiniteHorizon_eq]
  exact ti.iterate_infiniteHorizonBellmanOp_zero_le_discountedExpectedTotalCost n ρ hϑ0 σ

/-- Finite-horizon approximation error bound (`experiments.tex`, Section 7). -/
theorem abs_optFiniteHorizon_sub_infiniteHorizonOptValue_le (n : ℕ) (ρ ϑ : ℝ)
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    |ti.discountedExpectedTotalCost n ρ ϑ
        (ti.optFiniteHorizonDiscountedCoordStrategy n ρ ϑ).toJointStrategy -
        (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) ti.initDist| ≤
      (|ρ| + ti.maxControlCostNorm) * ϑ ^ n / (1 - ϑ) := by
  rw [ti.discountedExpectedTotalCost_optFiniteHorizon_eq]
  have hpt : |((ti.infiniteHorizonBellmanOp ρ ϑ)^[n] 0) ti.initDist -
      (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) ti.initDist| ≤
      dist ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n] 0) (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) := by
    rw [dist_eq_norm, ← Pi.sub_apply, ← lp.coeFn_sub, ← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ ti.initDist
  exact hpt.trans (ti.dist_iterate_zero_infiniteHorizonBellmanOp_le ρ ϑ hϑ0 hϑ1 n)

/-! ### Infinite-Horizon Discounted Objective and Stationary Greedy Optimality -/

/-- Instantaneous undiscounted stage expected cost at 0-indexed time $t \in \mathbb{N}$. -/
noncomputable def stageUndiscountedCost (ρ : ℝ)
    (σ : InfiniteJointStrategy ti.State ti.Action) (t : ℕ) : ℝ :=
  (ti.toUndiscountedMDP (t + 1)).stageExpectedStateDepCost 0 le_rfl zero_le_one
    (fun _ ↦ ρ) (σ.take (t + 1)) (Fin.last t)

private lemma raw_rolloutBefore_take_eq
    (σ : InfiniteJointStrategy ti.State ti.Action) (n₁ n₂ : ℕ) :
    ∀ (k : ℕ) (h₁ : k ≤ n₁) (h₂ : k ≤ n₂),
      (ti.rawMDP n₁).rolloutBefore 0 le_rfl zero_le_one (σ.take n₁) k h₁ =
        (ti.rawMDP n₂).rolloutBefore 0 le_rfl zero_le_one (σ.take n₂) k h₂
  | 0, _, _ => rfl
  | k + 1, h₁, h₂ => by
      have ih := raw_rolloutBefore_take_eq σ n₁ n₂ k (Nat.le_of_succ_le h₁) (Nat.le_of_succ_le h₂)
      rw [(ti.rawMDP n₁).rolloutBefore_succ 0 le_rfl zero_le_one (σ.take n₁) ⟨k, h₁⟩,
        (ti.rawMDP n₂).rolloutBefore_succ 0 le_rfl zero_le_one (σ.take n₂) ⟨k, h₂⟩,
        TwoAgentCommMDP.rolloutAfter_def, TwoAgentCommMDP.rolloutAfter_def, ih]
      rfl

private lemma stageExpectedStateDepCost_take_eq (ρ : ℝ)
    (σ : InfiniteJointStrategy ti.State ti.Action) {n : ℕ} (t : Fin n) :
    (ti.toUndiscountedMDP n).stageExpectedStateDepCost 0 le_rfl zero_le_one
        (fun _ ↦ ρ) (σ.take n) t = ti.stageUndiscountedCost ρ σ t.1 := by
  change ti.rawStageCost n ρ (σ.take n) t =
    ti.rawStageCost (t.1 + 1) ρ (σ.take (t.1 + 1)) (Fin.last t.1)
  rw [rawStageCost, rawStageCost, TwoAgentCommMDP.stageExpectedStateDepCost_def,
    TwoAgentCommMDP.stageExpectedStateDepCost_def]
  have hroll : (ti.rawMDP n).rolloutAfter 0 le_rfl zero_le_one (σ.take n) t =
      (ti.rawMDP (t.1 + 1)).rolloutAfter 0 le_rfl zero_le_one (σ.take (t.1 +
        1)) (Fin.last t.1) := by
    simp only [TwoAgentCommMDP.rolloutAfter_def]
    rw [ti.raw_rolloutBefore_take_eq σ n (t.1 + 1) t.1 (Nat.le_of_lt t.isLt)
      (Nat.le_of_lt (Fin.last t.1).isLt)]; rfl
  rw [hroll]; refine Finset.sum_congr rfl fun τ _ ↦ ?_; simp

private lemma discountedExpectedTotalCost_take_eq (n : ℕ) (ρ ϑ : ℝ)
    (σ : InfiniteJointStrategy ti.State ti.Action) :
    ti.discountedExpectedTotalCost n ρ ϑ (σ.take n) =
      ∑ t ∈ Finset.range n, ϑ ^ t * ti.stageUndiscountedCost ρ σ t := by
  rw [discountedExpectedTotalCost_def]; simp_rw [ti.stageExpectedStateDepCost_take_eq ρ σ]
  exact Fin.sum_univ_eq_sum_range (fun t ↦ ϑ ^ t * ti.stageUndiscountedCost ρ σ t) n

private lemma abs_stageUndiscountedCost_le (ρ : ℝ)
    (σ : InfiniteJointStrategy ti.State ti.Action) (t : ℕ) :
    |ti.stageUndiscountedCost ρ σ t| ≤ |ρ| + ti.maxControlCostNorm := by
  change |ti.rawStageCost (t + 1) ρ (σ.take (t + 1)) (Fin.last t)| ≤ _
  rw [rawStageCost, TwoAgentCommMDP.stageExpectedStateDepCost_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (τ : TrajAfter ti.State ti.Action t) :
      |((ti.rawMDP (t + 1)).rolloutAfter 0 le_rfl zero_le_one
          (σ.take (t + 1)) (Fin.last t) τ).toReal *
        ((ti.rawMDP (t + 1)).controlCost (Fin.last t) τ.currJointState τ.currJointAction +
          ρ * (if commOr τ.currCommAct = 1 then 1 else 0))| ≤
        ((ti.rawMDP (t + 1)).rolloutAfter 0 le_rfl zero_le_one
          (σ.take (t + 1)) (Fin.last t) τ).toReal * (|ρ| + ti.maxControlCostNorm) := by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hc : |(ti.rawMDP (t + 1)).controlCost (Fin.last t)
        τ.currJointState τ.currJointAction| ≤ ti.maxControlCostNorm := by
      simp only [one_pow, one_mul]
      exact Finset.le_sup' (fun p : (∀ i : Bool, ti.State i) × (∀ i : Bool, ti.Action i) ↦
        |ti.controlCost p.1 p.2|) (Finset.mem_univ (τ.currJointState, τ.currJointAction))
    have hρ : |ρ * (if commOr τ.currCommAct = 1 then (1 : ℝ) else 0)| ≤ |ρ| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (abs_nonneg ρ)).trans_eq
        (mul_one |ρ|)
    exact (abs_add_le _ _).trans ((add_le_add hc hρ).trans_eq (add_comm _ _))
  refine (Finset.sum_le_sum fun τ _ ↦ hterm τ).trans_eq ?_
  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Absolute summability of discounted stage costs whenever $|\vartheta| < 1$. -/
theorem summable_stageDiscountedCost (ρ : ℝ) {ϑ : ℝ} (hϑ : |ϑ| < 1)
    (σ : InfiniteJointStrategy ti.State ti.Action) :
    Summable fun t : ℕ ↦ ϑ ^ t * ti.stageUndiscountedCost ρ σ t := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg ϑ) hϑ).mul_left
    (|ρ| + ti.maxControlCostNorm)) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_left (ti.abs_stageUndiscountedCost_le ρ σ t)
    (pow_nonneg (abs_nonneg ϑ) t)).trans_eq (mul_comm _ _)

/-- Infinite-horizon discounted expected total cost of $\sigma$:
$\sum_{t=0}^\infty \vartheta^t \mathbb{E}[c(X_t, U_t) +
\rho \mathbf{1}_{\{M^{\mathrm{or}}_t = 1\}}]$. -/
noncomputable def infiniteHorizonDiscountedCost (ρ ϑ : ℝ)
    (σ : InfiniteJointStrategy ti.State ti.Action) : ℝ :=
  ∑' t : ℕ, ϑ ^ t * ti.stageUndiscountedCost ρ σ t

/-- Recursive pre-communication coordinator belief trajectory induced by stationary policies. -/
noncomputable def infPolicyBeliefBefore
    (commPol : (∀ i : Bool, PMF (ti.State i)) → ∀ i : Bool, CommPrescription ti.State i)
    (ctrlPol : (∀ i : Bool, PMF (ti.State i)) → ∀ i : Bool, CtrlPrescription ti.State ti.Action i) :
    ∀ (k : ℕ), CommonInfoBefore ti.State k → ∀ i : Bool, PMF (ti.State i)
  | 0, _ => ti.initDist
  | k + 1, c =>
      let cPrev : CommonInfoBefore ti.State k := (Fin.init c.1, Fin.init c.2)
      let πPrev := infPolicyBeliefBefore commPol ctrlPol k cPrev
      let γ := commPol πPrev
      let πPlus : ∀ i : Bool, PMF (ti.State i) :=
        fun i ↦ ti.asOneStage.etaErasure i (πPrev i) (γ i) (c.1 (Fin.last k)) (c.2 (Fin.last k) i)
      fun i ↦ ti.betaUpdate i (πPlus i) (ctrlPol πPlus i)

/-- Post-communication coordinator belief induced by stationary policies. -/
noncomputable def infPolicyBeliefAfter
    (commPol : (∀ i : Bool, PMF (ti.State i)) → ∀ i : Bool, CommPrescription ti.State i)
    (ctrlPol : (∀ i : Bool, PMF (ti.State i)) → ∀ i : Bool, CtrlPrescription ti.State ti.Action i)
    (t : ℕ) (cPlus : CommonInfoAfter ti.State t) : ∀ i : Bool, PMF (ti.State i) :=
  let cPrev : CommonInfoBefore ti.State t := (Fin.init cPlus.1, Fin.init cPlus.2)
  let πPrev := ti.infPolicyBeliefBefore commPol ctrlPol t cPrev
  let γ := commPol πPrev
  fun i ↦ ti.asOneStage.etaErasure i (πPrev i) (γ i) (cPlus.1 (Fin.last t)) (cPlus.2 (Fin.last t) i)

/-- Stationary Bellman-greedy infinite-horizon coordinator strategy (`Coordinator.tex` Remark 1). -/
noncomputable def optInfiniteHorizonCoordinatorStrategy (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    InfiniteCoordinatorStrategy ti.State ti.Action where
  commPresc t i c := ti.optInfiniteHorizonCommPolicy ρ ϑ hϑ0 hϑ1
    (ti.infPolicyBeliefBefore (ti.optInfiniteHorizonCommPolicy ρ ϑ hϑ0 hϑ1)
      (ti.optInfiniteHorizonCtrlPolicy ρ ϑ hϑ0 hϑ1) t c) i
  ctrlPresc t i cPlus := ti.optInfiniteHorizonCtrlPolicy ρ ϑ hϑ0 hϑ1
    (ti.infPolicyBeliefAfter (ti.optInfiniteHorizonCommPolicy ρ ϑ hϑ0 hϑ1)
      (ti.optInfiniteHorizonCtrlPolicy ρ ϑ hϑ0 hϑ1) t cPlus) i

private lemma policyBeliefBefore_succ {T : ℕ} (sys : TwoAgentCommMDP.{u} T)
    (commPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (ctrlPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i)
    (k : ℕ) (hk : k + 1 ≤ T) (c : CommonInfoBefore sys.State (k + 1)) (i : Bool) :
    sys.policyBeliefBefore commPol ctrlPol (k + 1) hk c i =
      let cPrev : CommonInfoBefore sys.State k := (Fin.init c.1, Fin.init c.2)
      let πPrev := sys.policyBeliefBefore commPol ctrlPol k (Nat.le_of_succ_le hk) cPrev
      let πPlus : ∀ j : Bool, PMF (sys.State j) :=
        fun j ↦ sys.etaErasure j (πPrev j) (commPol ⟨k, hk⟩ πPrev j)
          (c.1 (Fin.last k)) (c.2 (Fin.last k) j)
      sys.betaUpdate i ⟨k, hk⟩ (πPlus i) (ctrlPol ⟨k, hk⟩ πPlus i) := rfl

private lemma policyBeliefAfter_eq {T : ℕ} (sys : TwoAgentCommMDP.{u} T)
    (commPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (ctrlPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) :
    sys.policyBeliefAfter commPol ctrlPol t cPlus = fun i ↦
      let cPrev : CommonInfoBefore sys.State t.1 := (Fin.init cPlus.1, Fin.init cPlus.2)
      let πPrev := sys.policyBeliefBefore commPol ctrlPol t.1 (Nat.le_of_lt t.isLt) cPrev
      sys.etaErasure i (πPrev i) (commPol t πPrev i)
        (cPlus.1 (Fin.last t.1)) (cPlus.2 (Fin.last t.1) i) := rfl

private lemma coordStrategyOfBeliefPolicy_commPresc {T : ℕ} (sys : TwoAgentCommMDP.{u} T)
    (commPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (ctrlPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i)
    (t : Fin T) (i : Bool) (c : CommonInfoBefore sys.State t.1) :
    (sys.coordStrategyOfBeliefPolicy commPol ctrlPol).commPresc t i c =
      commPol t (sys.policyBeliefBefore commPol ctrlPol t.1 (Nat.le_of_lt t.isLt) c) i := rfl

private lemma coordStrategyOfBeliefPolicy_ctrlPresc {T : ℕ} (sys : TwoAgentCommMDP.{u} T)
    (commPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (ctrlPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i)
    (t : Fin T) (i : Bool) (cPlus : CommonInfoAfter sys.State t.1) :
    (sys.coordStrategyOfBeliefPolicy commPol ctrlPol).ctrlPresc t i cPlus =
      ctrlPol t (sys.policyBeliefAfter commPol ctrlPol t cPlus) i := rfl

private lemma infPolicyBeliefBefore_eq_policyBeliefBefore (n : ℕ)
    (commPol : (∀ i : Bool, PMF (ti.State i)) → ∀ i : Bool, CommPrescription ti.State i)
    (ctrlPol : (∀ i : Bool, PMF (ti.State i)) → ∀ i : Bool, CtrlPrescription ti.State ti.Action i) :
    ∀ (k : ℕ) (hk : k ≤ n) (c : CommonInfoBefore ti.State k),
      ti.infPolicyBeliefBefore commPol ctrlPol k c =
        (ti.rawMDP n).policyBeliefBefore (fun _ ↦ commPol) (fun _ ↦ ctrlPol) k hk c
  | 0, _, _ => rfl
  | k + 1, hk, c => by
      let cPrev : CommonInfoBefore ti.State k := (Fin.init c.1, Fin.init c.2)
      have ih := infPolicyBeliefBefore_eq_policyBeliefBefore n commPol ctrlPol
        k (Nat.le_of_succ_le hk) cPrev
      funext i
      have hπ : (fun j ↦ ti.asOneStage.etaErasure j
          (ti.infPolicyBeliefBefore commPol ctrlPol k cPrev j)
          (commPol (ti.infPolicyBeliefBefore commPol ctrlPol k cPrev) j)
          (c.1 (Fin.last k)) (c.2 (Fin.last k) j)) =
          (fun j ↦ (ti.rawMDP n).etaErasure j
            ((ti.rawMDP n).policyBeliefBefore (fun _ ↦ commPol) (fun _ ↦ ctrlPol) k
              (Nat.le_of_succ_le hk) cPrev j)
            (commPol ((ti.rawMDP n).policyBeliefBefore (fun _ ↦ commPol)
              (fun _ ↦ ctrlPol) k (Nat.le_of_succ_le hk) cPrev) j)
            (c.1 (Fin.last k)) (c.2 (Fin.last k) j)) := funext fun j ↦ by
        rw [ih, ti.raw_etaErasure_eq]
      dsimp only [infPolicyBeliefBefore]
      rw [policyBeliefBefore_succ]
      exact (congr_arg (fun πP ↦ ti.betaUpdate i (πP i) (ctrlPol πP i)) hπ).trans
        (ti.raw_betaUpdate_eq n i ⟨k, hk⟩ _ _).symm

private lemma take_optInfiniteHorizonCoordinatorStrategy_eq_finiteHorizon
    (n : ℕ) (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    (ti.optInfiniteHorizonCoordinatorStrategy ρ ϑ hϑ0 hϑ1).take n =
      ti.finiteHorizonDiscountedCoordStrategy n ρ ϑ (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) := by
  let commPol := ti.optInfiniteHorizonCommPolicy ρ ϑ hϑ0 hϑ1
  let ctrlPol := ti.optInfiniteHorizonCtrlPolicy ρ ϑ hϑ0 hϑ1
  have hfix : ∀ m : ℕ,
      (ti.infiniteHorizonBellmanOp ρ ϑ)^[m] (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) =
        ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1 :=
    fun m ↦ (ti.infiniteHorizonOptValue_isFixedPt ρ ϑ hϑ0 hϑ1).iterate m
  have hc : (fun s : Fin n ↦ ti.optCommPolicyFor ρ ϑ
      ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - s.1]
        (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1))) = fun _ ↦ commPol :=
    funext fun s ↦ by rw [hfix]; rfl
  have hl : (fun s : Fin n ↦ ti.optCtrlPolicyFor ϑ
      ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - s.1]
        (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1))) = fun _ ↦ ctrlPol :=
    funext fun s ↦ by rw [hfix]; rfl
  have hraw : ti.finiteHorizonDiscountedCoordStrategy n ρ ϑ
      (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) =
      (ti.rawMDP n).coordStrategyOfBeliefPolicy
        (fun t ↦ ti.optCommPolicyFor ρ ϑ ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - t.1]
          (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1)))
        (fun t ↦ ti.optCtrlPolicyFor ϑ ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n - 1 - t.1]
          (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1))) := rfl
  refine CoordinatorStrategy.ext
    (funext fun t ↦ funext fun i ↦ funext fun c ↦ ?_)
    (funext fun t ↦ funext fun i ↦ funext fun c ↦ ?_)
  · rw [InfiniteCoordinatorStrategy.take_commPresc, hraw, coordStrategyOfBeliefPolicy_commPresc]
    dsimp only [optInfiniteHorizonCoordinatorStrategy]
    rw [hc, hl, hfix,
      ti.infPolicyBeliefBefore_eq_policyBeliefBefore n _ _ t.1 (Nat.le_of_lt t.isLt) c]
    rfl
  · rw [InfiniteCoordinatorStrategy.take_ctrlPresc, hraw, coordStrategyOfBeliefPolicy_ctrlPresc]
    dsimp only [optInfiniteHorizonCoordinatorStrategy]
    have ha : ti.infPolicyBeliefAfter commPol ctrlPol t.1 c =
        (ti.rawMDP n).policyBeliefAfter (fun _ ↦ commPol) (fun _ ↦ ctrlPol) t c := by
      dsimp only [infPolicyBeliefAfter]
      rw [policyBeliefAfter_eq, ti.infPolicyBeliefBefore_eq_policyBeliefBefore n _ _
        t.1 (Nat.le_of_lt t.isLt)]
      funext j
      exact (ti.raw_etaErasure_eq n j _ _ _ _).symm
    rw [hc, hl, hfix]
    exact congr_arg (fun πP ↦ ctrlPol πP i) ha

/-- For $\vartheta \in [0, 1)$, `(ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) ti.initDist` lower-bounds
`ti.infiniteHorizonDiscountedCost ρ ϑ σ` for every `InfiniteJointStrategy` $\sigma$. -/
theorem infiniteHorizonOptValue_le_infiniteHorizonDiscountedCost (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ)
    (hϑ1 : ϑ < 1) (σ : InfiniteJointStrategy ti.State ti.Action) :
    (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) ti.initDist ≤
      ti.infiniteHorizonDiscountedCost ρ ϑ σ := by
  have hϑ : |ϑ| < 1 := abs_lt.mpr ⟨by linarith, hϑ1⟩
  have hLimL : Filter.Tendsto (fun n ↦ ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n] 0) ti.initDist)
      Filter.atTop (𝓝 ((ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) ti.initDist)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (ti.tendsto_iterate_infiniteHorizonBellmanOp ρ ϑ hϑ0 hϑ1 0) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, ← Pi.sub_apply, ← lp.coeFn_sub, ← Real.norm_eq_abs]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ ti.initDist).trans_lt
      (by simpa [dist_eq_norm] using hN n hn)
  have hLimR : Filter.Tendsto (fun n ↦ ti.discountedExpectedTotalCost n ρ ϑ (σ.take n))
      Filter.atTop (𝓝 (ti.infiniteHorizonDiscountedCost ρ ϑ σ)) := by
    simp_rw [ti.discountedExpectedTotalCost_take_eq]
    exact (ti.summable_stageDiscountedCost ρ hϑ σ).hasSum.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto' hLimL hLimR
    (fun n ↦ ti.iterate_infiniteHorizonBellmanOp_zero_le_discountedExpectedTotalCost n ρ hϑ0 _)

/-- The stationary Bellman-greedy coordinator strategy `optInfiniteHorizonCoordinatorStrategy`
attains `infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1` at `ti.initDist`. -/
theorem infiniteHorizonDiscountedCost_optInfiniteHorizonCoordinatorStrategy_eq
    (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    ti.infiniteHorizonDiscountedCost ρ ϑ
        (ti.optInfiniteHorizonCoordinatorStrategy ρ ϑ hϑ0 hϑ1).toInfiniteJointStrategy =
      (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) ti.initDist := by
  let VStar := ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1
  let dInf := ti.optInfiniteHorizonCoordinatorStrategy ρ ϑ hϑ0 hϑ1
  have hfix : ∀ m : ℕ, (ti.infiniteHorizonBellmanOp ρ ϑ)^[m] VStar = VStar :=
    fun m ↦ (ti.infiniteHorizonOptValue_isFixedPt ρ ϑ hϑ0 hϑ1).iterate m
  have hEqN : ∀ n : ℕ, VStar ti.initDist =
      ti.discountedExpectedTotalCost n ρ ϑ (dInf.toInfiniteJointStrategy.take n) +
        ϑ ^ n * ∑ c : CommonInfoBefore ti.State n,
          ti.rawProbBefore n (dInf.take n).toJointStrategy le_rfl c *
            VStar (ti.rawBelBefore n (dInf.take n) le_rfl c) := fun n ↦ by
    have heq := ti.iterate_infiniteHorizonBellmanOp_eq_finiteHorizon_add n ρ ϑ VStar
    rw [hfix n, ← ti.take_optInfiniteHorizonCoordinatorStrategy_eq_finiteHorizon n ρ ϑ hϑ0 hϑ1]
      at heq
    rw [InfiniteCoordinatorStrategy.toInfiniteJointStrategy_take]; exact heq
  have hϑ : |ϑ| < 1 := abs_lt.mpr ⟨by linarith, hϑ1⟩
  have hMain : Filter.Tendsto
      (fun n ↦ ti.discountedExpectedTotalCost n ρ ϑ (dInf.toInfiniteJointStrategy.take n))
      Filter.atTop (𝓝 (ti.infiniteHorizonDiscountedCost ρ ϑ dInf.toInfiniteJointStrategy)) := by
    simp_rw [ti.discountedExpectedTotalCost_take_eq]
    exact (ti.summable_stageDiscountedCost ρ hϑ dInf.toInfiniteJointStrategy).hasSum.tendsto_sum_nat
  have hRem : Filter.Tendsto (fun n ↦ ϑ ^ n * ∑ c : CommonInfoBefore ti.State n,
        ti.rawProbBefore n (dInf.take n).toJointStrategy le_rfl c *
          VStar (ti.rawBelBefore n (dInf.take n) le_rfl c)) Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun n ↦ ϑ ^ n * ‖VStar‖) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hϑ0 hϑ1).mul_const ‖VStar‖
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ ?_) hpow
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hϑ0 n)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (pow_nonneg hϑ0 n)
    calc
      _ ≤ ∑ c : CommonInfoBefore ti.State n,
            ti.rawProbBefore n (dInf.take n).toJointStrategy le_rfl c * ‖VStar‖ := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (ti.rawProbBefore_nonneg n _ le_rfl c)]
          exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero VStar _)
            (ti.rawProbBefore_nonneg n _ le_rfl c)
      _ = ‖VStar‖ := by
          rw [← Finset.sum_mul, ti.rawProbBefore_sum_eq_one n _ le_rfl, one_mul]
  have hSum := hMain.add hRem
  rw [show (fun n ↦ ti.discountedExpectedTotalCost n ρ ϑ (dInf.toInfiniteJointStrategy.take n) +
      ϑ ^ n * ∑ c : CommonInfoBefore ti.State n,
        ti.rawProbBefore n (dInf.take n).toJointStrategy le_rfl c *
          VStar (ti.rawBelBefore n (dInf.take n) le_rfl c)) =
      fun _ ↦ VStar ti.initDist from funext fun n ↦ (hEqN n).symm] at hSum
  simpa using tendsto_nhds_unique hSum tendsto_const_nhds

/-- Global infinite-horizon optimality of `optInfiniteHorizonCoordinatorStrategy` (`Coordinator.tex`
Remark 1, `experiments.tex` Remark 1). -/
theorem infiniteHorizonDiscountedCost_optInfiniteHorizonCoordinatorStrategy_le
    (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (σ : InfiniteJointStrategy ti.State ti.Action) :
    ti.infiniteHorizonDiscountedCost ρ ϑ
        (ti.optInfiniteHorizonCoordinatorStrategy ρ ϑ hϑ0 hϑ1).toInfiniteJointStrategy ≤
      ti.infiniteHorizonDiscountedCost ρ ϑ σ := by
  rw [ti.infiniteHorizonDiscountedCost_optInfiniteHorizonCoordinatorStrategy_eq]
  exact ti.infiniteHorizonOptValue_le_infiniteHorizonDiscountedCost ρ ϑ hϑ0 hϑ1 σ

end TimeInvariantTwoAgentCommMDP

end Papers.arxiv_2104_10923
