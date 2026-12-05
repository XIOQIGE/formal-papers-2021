module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Nan Li, Robert A. E. Zidek,
   Ilya Kolmanovsky, "Continuous Optimization-Based Drift Counteraction Optimal Control: A
   Spacecraft Attitude Control Case Study", arXiv:2112.11611, https://arxiv.org/abs/2112.11611.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11611.TheoreticalResults

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Joint Non-Vacuity Witness for Section 3 Theoretical Results

Constructs a concrete, non-degenerate affine 1-D DCOC system in `Papers.arxiv_2112_11611` on
canonical `EuclideanSpace` and `Optimization.NonlinearProgram` carriers under standard Lean
axioms:
- horizon $N = 2$, state dimension $n_x = 1$, control dimension $n_u = 1$, $M = 1$, $x_0 = 0$;
- compact convex control set $U = [-2, 2]$;
- dynamics $f_d(x, u) = x + u + 1$ and state constraints yielding $\kappa^*(x_0) = 1 \in (0, N)$,
  so both pre-exit steps $\{0, 1\}$ and post-exit step $\{2\}$ are nonempty;
- active inequality constraints with strictly positive multipliers $\lambda_3 = \lambda_5 =
  \lambda_6 = 1$ and nonzero equality multiplier $\mu_1 = -1$;
- jointly satisfies all standing hypotheses of Section 3 together with `AssumptionSSC`,
  `AssumptionSens` ($L = 1$), `ExactOcpRayFeasible`, `NLPRayFeasible`, and `AssumptionConvex`.

## Main declarations

- `Papers.arxiv_2112_11611.exists_joint_nonvacuity_dcoc_system`
-/

public section

open Set Filter Optimization
open scoped Topology BigOperators

namespace Papers.arxiv_2112_11611

noncomputable section

private def witVec1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

private lemma witVec1_apply (r : ℝ) (i : Fin 1) : (witVec1 r).ofLp i = r := rfl

private def witUCoord (k : Fin 2) : StrongDual ℝ (NLPDecision 1 2) :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
    ((EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) k).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → EuclideanSpace ℝ (Fin 1)) (Fin 3 → ℝ))))

private lemma witUCoord_apply (k : Fin 2) (z : NLPDecision 1 2) :
    witUCoord k z = (z.1 k).ofLp 0 := rfl

private def witEpsCoord (k : Fin 3) : StrongDual ℝ (NLPDecision 1 2) :=
  (ContinuousLinearMap.proj (R := ℝ) k).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → EuclideanSpace ℝ (Fin 1)) (Fin 3 → ℝ))

private lemma witEpsCoord_apply (k : Fin 3) (z : NLPDecision 1 2) :
    witEpsCoord k z = z.2 k := rfl

private def witToVec1CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)

private def witFd (x u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  witVec1 (x.ofLp 0 + u.ofLp 0 + 1)

private def witU : Set (EuclideanSpace ℝ (Fin 1)) :=
  {u | -2 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 2}

private def witH (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  if k = 1 then witVec1 (-x.ofLp 0) else witVec1 (x.ofLp 0)

private def witHBound (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  if k = 0 then witVec1 1 else if k = 1 then witVec1 (-2) else witVec1 (-1)

private def witX0 : EuclideanSpace ℝ (Fin 1) := witVec1 0

private lemma witTraj_zero (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    (stateTrajectory witFd witX0 u 0).ofLp 0 = 0 := by
  simp [stateTrajectory_zero, witX0, witVec1]

private lemma witTraj_one (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    (stateTrajectory witFd witX0 u 1).ofLp 0 = (u 0).ofLp 0 + 1 := by
  have h0 : (0 : ℕ) < 2 := by omega
  change (stateTrajectory witFd witX0 u (0 + 1)).ofLp 0 = _
  rw [stateTrajectory_succ_of_lt witFd witX0 u h0]
  simp [witFd, witX0, witVec1]

private lemma witTraj_two (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    (stateTrajectory witFd witX0 u 2).ofLp 0 = (u 0).ofLp 0 + (u 1).ofLp 0 + 2 := by
  have h1 : (1 : ℕ) < 2 := by omega
  change (stateTrajectory witFd witX0 u (1 + 1)).ofLp 0 = _
  rw [stateTrajectory_succ_of_lt witFd witX0 u h1]
  simp only [witFd, witVec1_apply, witTraj_one]
  change (u 0).ofLp 0 + 1 + (u 1).ofLp 0 + 1 = _
  ring

private lemma witH_state_zero (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    (witH 0 (stateTrajectory witFd witX0 u 0)).ofLp 0 = 0 ∧
      (witHBound 0).ofLp 0 = 1 := by
  simp [witH, witHBound, witX0, witVec1]

private lemma witH_state_one (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    (witH 1 (stateTrajectory witFd witX0 u 1)).ofLp 0 = -((u 0).ofLp 0 + 1) ∧
      (witHBound 1).ofLp 0 = -2 := by
  simp [witH, witHBound, witFd, witX0, witVec1]

private lemma witH_state_two (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    (witH 2 (stateTrajectory witFd witX0 u 2)).ofLp 0 = (u 0).ofLp 0 + (u 1).ofLp 0 + 2 ∧
      (witHBound 2).ofLp 0 = -1 := by
  simp [witH, witHBound, witFd, witX0, witVec1]
  ring

private lemma wit_maxTimeBeforeExit :
    maxTimeBeforeExit 2 witFd witU witH witHBound witX0 = 1 := by
  let u0 : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![witVec1 1, witVec1 (-2)]
  have hu0_adm : IsAdmissibleControl witU u0 := by
    rw [isAdmissibleControl_iff]
    intro k; fin_cases k <;> simp [u0, witU, witVec1]; norm_num
  have hx0_init : witX0 ∈ stateConstraintSet witH witHBound 0 := by
    rw [mem_stateConstraintSet_iff]
    intro j; fin_cases j
    change (witH 0 witX0).ofLp 0 ≤ (witHBound 0).ofLp 0
    simp [witH, witHBound, witX0, witVec1]
  have hx0_0 : stateTrajectory witFd witX0 u0 0 ∈ stateConstraintSet witH witHBound 0 := by
    simpa [stateTrajectory_zero] using hx0_init
  have hx0_1 : stateTrajectory witFd witX0 u0 1 ∈ stateConstraintSet witH witHBound 1 := by
    rw [mem_stateConstraintSet_iff]
    intro j; fin_cases j
    change (witH 1 (stateTrajectory witFd witX0 u0 1)).ofLp 0 ≤ (witHBound 1).ofLp 0
    rw [(witH_state_one u0).1, (witH_state_one u0).2]
    simp [u0, witVec1]; norm_num
  have hx0_2 : stateTrajectory witFd witX0 u0 2 ∉ stateConstraintSet witH witHBound 2 := by
    rw [mem_stateConstraintSet_iff]
    intro hmem
    have hle : (witH 2 (stateTrajectory witFd witX0 u0 2)).ofLp 0 ≤ (witHBound 2).ofLp 0 := hmem 0
    rw [(witH_state_two u0).1, (witH_state_two u0).2] at hle
    simp [u0, witVec1] at hle
    linarith
  have hkappa_u0 : timeBeforeExit witFd witH witHBound witX0 u0 = 1 := by
    apply le_antisymm
    · by_contra hgt
      have h2 : 2 ≤ timeBeforeExit witFd witH witHBound witX0 u0 := by omega
      exact hx0_2 (mem_stateConstraintSet_of_le_timeBeforeExit witFd witH witHBound hx0_init u0 h2)
    · refine le_timeBeforeExit_of_forall_mem witFd witH witHBound witX0 u0 (by omega) ?_
      intro i hi
      interval_cases i
      · exact hx0_0
      · exact hx0_1
  have hle_all : ∀ u : Fin 2 → EuclideanSpace ℝ (Fin 1),
      IsAdmissibleControl witU u → timeBeforeExit witFd witH witHBound witX0 u ≤ 1 := by
    intro u hu
    rw [isAdmissibleControl_iff] at hu
    by_contra hgt
    have h2 : 2 ≤ timeBeforeExit witFd witH witHBound witX0 u := by omega
    have h1 : (witH 1 (stateTrajectory witFd witX0 u 1)).ofLp 0 ≤ (witHBound 1).ofLp 0 :=
      (mem_stateConstraintSet_iff witH witHBound 1 _).1
        (mem_stateConstraintSet_of_le_timeBeforeExit witFd witH witHBound hx0_init u
          (show 1 ≤ timeBeforeExit witFd witH witHBound witX0 u by omega)) 0
    have h2' : (witH 2 (stateTrajectory witFd witX0 u 2)).ofLp 0 ≤ (witHBound 2).ofLp 0 :=
      (mem_stateConstraintSet_iff witH witHBound 2 _).1
        (mem_stateConstraintSet_of_le_timeBeforeExit witFd witH witHBound hx0_init u h2) 0
    rw [(witH_state_one u).1, (witH_state_one u).2] at h1
    rw [(witH_state_two u).1, (witH_state_two u).2] at h2'
    have hu1 : -2 ≤ (u 1).ofLp 0 := (hu 1).1
    linarith
  apply le_antisymm
  · rw [maxTimeBeforeExit_def]
    exact csSup_le' fun _ ⟨u, hu, heq⟩ ↦ heq ▸ hle_all u hu
  · calc
      (1 : ℕ) = timeBeforeExit witFd witH witHBound witX0 u0 := hkappa_u0.symm
      _ ≤ maxTimeBeforeExit 2 witFd witU witH witHBound witX0 :=
        timeBeforeExit_le_maxTimeBeforeExit witFd witU witH witHBound witX0 hu0_adm

private def witIneq (j : Fin 8) (z : NLPDecision 1 2) : ℝ :=
  match (j : ℕ) with
  | 0 => 2 - witUCoord 0 z
  | 1 => witUCoord 0 z + 2
  | 2 => 2 - witUCoord 1 z
  | 3 => witUCoord 1 z + 2
  | 4 => 1 + witEpsCoord 0 z
  | 5 => witUCoord 0 z + witEpsCoord 1 z - 1
  | 6 => witEpsCoord 2 z - witUCoord 0 z - witUCoord 1 z - 3
  | _ => witEpsCoord 2 z - witEpsCoord 1 z

private def witP (θ : ℝ) : NonlinearProgram (NLPDecision 1 2) Empty (Fin 8) where
  obj := eqconsCost 1 θ
  eqCon := Empty.elim
  ineqCon := witIneq

private def witZParam (_θ : ℝ) (η : Fin 2 → ℝ) : NLPDecision 1 2 :=
  (![witVec1 (1 - η 1), witVec1 (-2)], ![η 0, η 1, 2 - η 1])

private def witMu (_θ : ℝ) : Empty ⊕ Fin 2 → ℝ
  | Sum.inl e => Empty.elim e
  | Sum.inr k => if (k : ℕ) = 0 then 0 else -1

private def witLam (_θ : ℝ) : Fin 8 ⊕ Empty → ℝ
  | Sum.inr e => Empty.elim e
  | Sum.inl j => if (j : ℕ) = 3 ∨ (j : ℕ) = 5 ∨ (j : ℕ) = 6 then 1 else 0

private lemma witP_eqconsCost (θ : ℝ) (z : NLPDecision 1 2) :
    eqconsCost 1 θ z = witEpsCoord 2 z := by
  rw [eqconsCost_apply, phiCost_apply]
  have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ 1 < (i : ℕ)) = {(2 : Fin 3)} := by
    decide
  rw [hfilt, Finset.sum_singleton]
  simp [witEpsCoord_apply]

private lemma witP_feasibleSet (θ : ℝ) :
    (witP θ).feasibleSet = exactOcpFeasibleSet 2 witFd witU witH witHBound 1 witX0 1 := by
  ext z
  rw [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff,
    mem_exactOcpFeasibleSet_iff, isExactOcpFeasible_iff, isAdmissibleControl_iff]
  constructor
  · rintro ⟨_, hineq⟩
    have h0 : 0 ≤ 2 - (z.1 0).ofLp 0 := hineq 0
    have h1 : 0 ≤ (z.1 0).ofLp 0 + 2 := hineq 1
    have h2 : 0 ≤ 2 - (z.1 1).ofLp 0 := hineq 2
    have h3 : 0 ≤ (z.1 1).ofLp 0 + 2 := hineq 3
    have h4 : 0 ≤ 1 + z.2 0 := hineq 4
    have h5 : 0 ≤ (z.1 0).ofLp 0 + z.2 1 - 1 := hineq 5
    have h6 : 0 ≤ z.2 2 - (z.1 0).ofLp 0 - (z.1 1).ofLp 0 - 3 := hineq 6
    have h7 : 0 ≤ z.2 2 - z.2 1 := hineq 7
    refine ⟨?_, ?_, ?_⟩
    · intro k; fin_cases k <;> simp [witU] <;> constructor <;> linarith
    · intro k₁ k₂ hk₁ hk₁₂
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hk₁ hk₁₂ ⊢; linarith
    · intro k j; fin_cases j; fin_cases k <;> dsimp only
      · change (witH 0 (stateTrajectory witFd witX0 z.1 0)).ofLp 0 ≤
          (witHBound 0).ofLp 0 + 1 * z.2 0
        rw [(witH_state_zero z.1).1, (witH_state_zero z.1).2]; linarith
      · change (witH 1 (stateTrajectory witFd witX0 z.1 1)).ofLp 0 ≤
          (witHBound 1).ofLp 0 + 1 * z.2 1
        rw [(witH_state_one z.1).1, (witH_state_one z.1).2]; linarith
      · change (witH 2 (stateTrajectory witFd witX0 z.1 2)).ofLp 0 ≤
          (witHBound 2).ofLp 0 + 1 * z.2 2
        rw [(witH_state_two z.1).1, (witH_state_two z.1).2]; linarith
  · rintro ⟨hu, hmono, hst⟩
    refine ⟨fun e ↦ Empty.elim e, fun j ↦ ?_⟩
    have hu0 := hu 0; have hu1 := hu 1
    have hm12 : z.2 1 ≤ z.2 2 := hmono 1 2 (by decide) (by decide)
    have hs0 : (witH 0 (stateTrajectory witFd witX0 z.1 0)).ofLp 0 ≤
        (witHBound 0).ofLp 0 + 1 * z.2 0 := hst 0 0
    have hs1 : (witH 1 (stateTrajectory witFd witX0 z.1 1)).ofLp 0 ≤
        (witHBound 1).ofLp 0 + 1 * z.2 1 := hst 1 0
    have hs2 : (witH 2 (stateTrajectory witFd witX0 z.1 2)).ofLp 0 ≤
        (witHBound 2).ofLp 0 + 1 * z.2 2 := hst 2 0
    simp only [witU, Set.mem_ofPred_eq] at hu0 hu1
    rw [(witH_state_zero z.1).1, (witH_state_zero z.1).2] at hs0
    rw [(witH_state_one z.1).1, (witH_state_one z.1).2] at hs1
    rw [(witH_state_two z.1).1, (witH_state_two z.1).2] at hs2
    fin_cases j <;> simp [witP, witIneq, witUCoord_apply, witEpsCoord_apply] <;> linarith

private lemma wit_fderiv_ineq (j : Fin 8) (z : NLPDecision 1 2) :
    fderiv ℝ (witIneq j) z = match (j : ℕ) with
      | 0 => -(witUCoord 0)
      | 1 => witUCoord 0
      | 2 => -(witUCoord 1)
      | 3 => witUCoord 1
      | 4 => witEpsCoord 0
      | 5 => witUCoord 0 + witEpsCoord 1
      | 6 => witEpsCoord 2 - witUCoord 0 - witUCoord 1
      | _ => witEpsCoord 2 - witEpsCoord 1 := by
  fin_cases j
  · exact ((hasFDerivAt_const (2 : ℝ) z).sub (witUCoord 0).hasFDerivAt).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · exact ((witUCoord 0).hasFDerivAt.add (hasFDerivAt_const (2 : ℝ) z)).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · exact ((hasFDerivAt_const (2 : ℝ) z).sub (witUCoord 1).hasFDerivAt).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · exact ((witUCoord 1).hasFDerivAt.add (hasFDerivAt_const (2 : ℝ) z)).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · exact ((hasFDerivAt_const (1 : ℝ) z).add (witEpsCoord 0).hasFDerivAt).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · exact (((witUCoord 0).hasFDerivAt.add (witEpsCoord 1).hasFDerivAt).sub
      (hasFDerivAt_const (1 : ℝ) z)).fderiv.trans (ContinuousLinearMap.ext fun d ↦ by simp)
  · exact ((((witEpsCoord 2).hasFDerivAt.sub (witUCoord 0).hasFDerivAt).sub
      (witUCoord 1).hasFDerivAt).sub (hasFDerivAt_const (3 : ℝ) z)).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · exact ((witEpsCoord 2).hasFDerivAt.sub (witEpsCoord 1).hasFDerivAt).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)

private lemma wit_contDiff_ineq (j : Fin 8) : ContDiff ℝ 2 (witIneq j) := by
  fin_cases j
  · exact contDiff_const.sub (witUCoord 0).contDiff
  · exact (witUCoord 0).contDiff.add contDiff_const
  · exact contDiff_const.sub (witUCoord 1).contDiff
  · exact (witUCoord 1).contDiff.add contDiff_const
  · exact contDiff_const.add (witEpsCoord 0).contDiff
  · exact ((witUCoord 0).contDiff.add (witEpsCoord 1).contDiff).sub contDiff_const
  · exact (((witEpsCoord 2).contDiff.sub (witUCoord 0).contDiff).sub
      (witUCoord 1).contDiff).sub contDiff_const
  · exact (witEpsCoord 2).contDiff.sub (witEpsCoord 1).contDiff

private lemma wit_assumptionSSC :
    AssumptionSSC 2 (show (1 : ℕ) ≤ 2 by omega)
      witFd witU witH witHBound 1 witX0 witP witZParam witMu witLam := by
  rw [assumptionSSC_def]
  dsimp only
  intro θ _hθ
  let hPen : Fin 2 → NLPDecision 1 2 → ℝ :=
    fun k w ↦ w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) (by omega))⟩
  let Q := (witP θ).combine hPen Empty.elim
  let z₀ := witZParam θ 0
  have hQobj : Q.obj = witEpsCoord 2 := funext (witP_eqconsCost θ)
  have hQeq_fderiv : ∀ k : Fin 2, fderiv ℝ (Q.eqCon (Sum.inr k)) z₀ =
      witEpsCoord ⟨(k : ℕ), by omega⟩ := fun k ↦ by
    have hfun : Q.eqCon (Sum.inr k) = witEpsCoord ⟨(k : ℕ), by omega⟩ := rfl
    rw [hfun]
    exact (witEpsCoord _).hasFDerivAt.fderiv
  have hQineq_fderiv : ∀ j : Fin 8, fderiv ℝ (Q.ineqCon (Sum.inl j)) z₀ =
      fderiv ℝ (witIneq j) z₀ := fun j ↦ rfl
  have hz₀_val : witUCoord 0 z₀ = 1 ∧ witUCoord 1 z₀ = -2 ∧
      witEpsCoord 0 z₀ = 0 ∧ witEpsCoord 1 z₀ = 0 ∧ witEpsCoord 2 z₀ = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [z₀, witZParam, witUCoord_apply, witEpsCoord_apply,
      witVec1]
  have hfeasQ : Q.IsFeasible z₀ := by
    rw [NonlinearProgram.isFeasible_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · cases i with
      | inl e => exact Empty.elim e
      | inr k => fin_cases k <;> simp [Q, hPen, z₀, witZParam]
    · cases j with
      | inr e => exact Empty.elim e
      | inl j => fin_cases j <;> simp [Q, witP, witIneq, hz₀_val] <;> norm_num
  have hkkt : Q.IsKKTPoint z₀ (witMu θ) (witLam θ) := by
    rw [NonlinearProgram.isKKTPoint_iff]
    refine ⟨hfeasQ, ?_, ?_, ?_⟩
    · intro j; cases j with
      | inr e => exact Empty.elim e
      | inl j => fin_cases j <;> simp [witLam]
    · intro j; cases j with
      | inr e => exact Empty.elim e
      | inl j => fin_cases j <;> simp [Q, witP, witIneq, witLam, hz₀_val]; norm_num
    · refine ContinuousLinearMap.ext fun d ↦ ?_
      simp [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_eight, hQobj,
        (witEpsCoord 2).hasFDerivAt.fderiv, hQeq_fderiv, hQineq_fderiv, wit_fderiv_ineq,
        witMu, witLam]
      ring
  have hstrict : Q.HasStrictComplementarity z₀ (witLam θ) := by
    rw [NonlinearProgram.hasStrictComplementarity_iff_ineqCon]
    intro j hj
    cases j with
    | inr e => exact Empty.elim e
    | inl j => fin_cases j <;> simp [Q, witP, witIneq, witLam, hz₀_val] at hj ⊢ <;> linarith
  have hlicq : Q.HasLICQ z₀ := by
    rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
    intro μ lam hinact hsum
    have h0 : lam (Sum.inl 0) = 0 := hinact (Sum.inl 0) (by
      simp [Q, NonlinearProgram.mem_activeSet_iff, witP, witIneq, hz₀_val]; norm_num)
    have h1 : lam (Sum.inl 1) = 0 := hinact (Sum.inl 1) (by
      simp [Q, NonlinearProgram.mem_activeSet_iff, witP, witIneq, hz₀_val]; norm_num)
    have h2 : lam (Sum.inl 2) = 0 := hinact (Sum.inl 2) (by
      simp [Q, NonlinearProgram.mem_activeSet_iff, witP, witIneq, hz₀_val])
    have h4 : lam (Sum.inl 4) = 0 := hinact (Sum.inl 4) (by
      simp [Q, NonlinearProgram.mem_activeSet_iff, witP, witIneq, hz₀_val])
    have h7 : lam (Sum.inl 7) = 0 := hinact (Sum.inl 7) (by
      simp [Q, NonlinearProgram.mem_activeSet_iff, witP, witIneq, hz₀_val])
    have heval : ∀ d : NLPDecision 1 2,
        μ (Sum.inr 0) * witEpsCoord 0 d + μ (Sum.inr 1) * witEpsCoord 1 d +
          lam (Sum.inl 3) * witUCoord 1 d +
          lam (Sum.inl 5) * (witUCoord 0 d + witEpsCoord 1 d) +
          lam (Sum.inl 6) * (witEpsCoord 2 d - witUCoord 0 d - witUCoord 1 d) = 0 := by
      intro d
      have hd := congr_arg (fun L : StrongDual ℝ (NLPDecision 1 2) ↦ L d) hsum
      simp [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_eight, hQeq_fderiv,
        hQineq_fderiv, wit_fderiv_ineq, h0, h1, h2, h4, h7] at hd
      linarith
    have he2 := heval ((![witVec1 0, witVec1 0], ![0, 0, 1]))
    have hu0 := heval ((![witVec1 1, witVec1 0], ![0, 0, 0]))
    have hu1 := heval ((![witVec1 0, witVec1 1], ![0, 0, 0]))
    have he0 := heval ((![witVec1 0, witVec1 0], ![1, 0, 0]))
    have he1 := heval ((![witVec1 0, witVec1 0], ![0, 1, 0]))
    simp [witUCoord_apply, witEpsCoord_apply, witVec1] at he2 hu0 hu1 he0 he1
    refine ⟨?_, ?_⟩
    · ext i; cases i with
      | inl e => exact Empty.elim e
      | inr k => fin_cases k <;> simp <;> linarith
    · ext j; cases j with
      | inr e => exact Empty.elim e
      | inl j => fin_cases j <;> simp [h0, h1, h2, h4, h7] <;> linarith
  have hssosc : Q.HasSSOSC z₀ (witMu θ) (witLam θ) := by
    rw [NonlinearProgram.hasSSOSC_iff]
    intro p hp hne
    rw [NonlinearProgram.mem_activeKernel_iff] at hp
    have he0' : witEpsCoord 0 p = 0 := by
      simpa [hQeq_fderiv] using hp.1 (Sum.inr 0)
    have he1' : witEpsCoord 1 p = 0 := by
      simpa [hQeq_fderiv] using hp.1 (Sum.inr 1)
    have ha3 : witUCoord 1 p = 0 := by
      simpa [hQineq_fderiv, wit_fderiv_ineq] using hp.2 (Sum.inl 3) (by
        simp [Q, NonlinearProgram.mem_activeSet_iff, witP, witIneq, hz₀_val])
    have ha5 : witUCoord 0 p + witEpsCoord 1 p = 0 := by
      simpa [hQineq_fderiv, wit_fderiv_ineq] using hp.2 (Sum.inl 5) (by
        simp [Q, NonlinearProgram.mem_activeSet_iff, witP, witIneq, hz₀_val])
    have ha6 : witEpsCoord 2 p - witUCoord 0 p - witUCoord 1 p = 0 := by
      simpa [hQineq_fderiv, wit_fderiv_ineq] using hp.2 (Sum.inl 6) (by
        simp [Q, NonlinearProgram.mem_activeSet_iff, witP, witIneq, hz₀_val]; norm_num)
    exfalso
    apply hne
    refine Prod.ext ?_ ?_
    · ext k j; fin_cases j; fin_cases k
      · change witUCoord 0 p = 0; linarith
      · change witUCoord 1 p = 0; linarith
    · ext k; fin_cases k
      · change witEpsCoord 0 p = 0; linarith
      · change witEpsCoord 1 p = 0; linarith
      · change witEpsCoord 2 p = 0; linarith
  have hcont : ContinuousAt (witZParam θ) 0 := by
    apply Continuous.continuousAt
    refine Continuous.prodMk (continuous_pi fun k ↦ ?_) (continuous_pi fun k ↦ ?_)
    · fin_cases k
      · exact witToVec1CLM.continuous.comp (continuous_const.sub (continuous_apply 1))
      · exact continuous_const
    · fin_cases k
      · exact continuous_apply 0
      · exact continuous_apply 1
      · exact continuous_const.sub (continuous_apply 1)
  have hloc : ∀ᶠ η in 𝓝 (0 : Fin 2 → ℝ),
      IsEqconsLocalMinimizer witFd witU witH witHBound 1 θ witX0 1 η (witZParam θ η) := by
    have hball : {η : Fin 2 → ℝ | |η 0| < 1 ∧ |η 1| < 1} ∈ 𝓝 (0 : Fin 2 → ℝ) := by
      have hopen : IsOpen {η : Fin 2 → ℝ | |η 0| < 1 ∧ |η 1| < 1} :=
        (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
          (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)
      exact hopen.mem_nhds (by simp)
    filter_upwards [hball] with η hη
    have hη0 := abs_lt.1 hη.1
    have hη1 := abs_lt.1 hη.2
    have hglob : IsEqconsGlobalMinimizer witFd witU witH witHBound 1 θ witX0 1 η
        (witZParam θ η) := by
      rw [isEqconsGlobalMinimizer_iff]
      refine ⟨?_, ?_⟩
      · rw [mem_eqconsFeasibleSet_iff, isEqconsFeasible_iff, isAdmissibleControl_iff]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro k; fin_cases k <;> simp [witZParam, witU, witVec1]; constructor <;> linarith
        · intro k₁ k₂ hk₁ hk₁₂
          fin_cases k₁ <;> fin_cases k₂ <;> simp [witZParam] at hk₁ hk₁₂ ⊢; linarith
        · intro k j; fin_cases j; fin_cases k <;> dsimp only
          · change (witH 0 (stateTrajectory witFd witX0 (witZParam θ η).1 0)).ofLp 0 ≤
              (witHBound 0).ofLp 0 + 1 * (witZParam θ η).2 0
            rw [(witH_state_zero (witZParam θ η).1).1, (witH_state_zero (witZParam θ η).1).2]
            simp [witZParam]; linarith
          · change (witH 1 (stateTrajectory witFd witX0 (witZParam θ η).1 1)).ofLp 0 ≤
              (witHBound 1).ofLp 0 + 1 * (witZParam θ η).2 1
            rw [(witH_state_one (witZParam θ η).1).1, (witH_state_one (witZParam θ η).1).2]
            simp [witZParam, witVec1]; linarith
          · change (witH 2 (stateTrajectory witFd witX0 (witZParam θ η).1 2)).ofLp 0 ≤
              (witHBound 2).ofLp 0 + 1 * (witZParam θ η).2 2
            rw [(witH_state_two (witZParam θ η).1).1, (witH_state_two (witZParam θ η).1).2]
            simp [witZParam, witVec1]; linarith
        · intro k hk; fin_cases k <;> simp [witZParam] at hk ⊢
      · intro w hw
        rw [mem_eqconsFeasibleSet_iff, isEqconsFeasible_iff, isAdmissibleControl_iff] at hw
        have hu1 : -2 ≤ (w.1 1).ofLp 0 := (hw.1 1).1
        have he1 : w.2 1 = η 1 := hw.2.2.2 1 (by decide)
        have hs1 : (witH 1 (stateTrajectory witFd witX0 w.1 1)).ofLp 0 ≤
            (witHBound 1).ofLp 0 + 1 * w.2 1 := hw.2.2.1 1 0
        have hs2 : (witH 2 (stateTrajectory witFd witX0 w.1 2)).ofLp 0 ≤
            (witHBound 2).ofLp 0 + 1 * w.2 2 := hw.2.2.1 2 0
        rw [(witH_state_one w.1).1, (witH_state_one w.1).2] at hs1
        rw [(witH_state_two w.1).1, (witH_state_two w.1).2] at hs2
        change eqconsCost 1 θ (witZParam θ η) ≤ eqconsCost 1 θ w
        rw [witP_eqconsCost, witP_eqconsCost]
        simp only [witEpsCoord_apply, witZParam, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        linarith
    rw [isEqconsGlobalMinimizer_iff] at hglob
    exact (isEqconsLocalMinimizer_iff witFd witU witH witHBound 1 θ witX0 1 η _).2
      ⟨hglob.1, hglob.2.isLocalMinOn⟩
  refine ⟨rfl, witP_feasibleSet θ, ?_, ?_, ?_, hkkt, hstrict, hlicq, hssosc, hcont, hloc⟩
  · rw [hQobj]; exact (witEpsCoord 2).contDiff.contDiffAt
  · intro i; cases i with
    | inl e => exact Empty.elim e
    | inr k => exact (witEpsCoord ⟨(k : ℕ), by omega⟩).contDiff.contDiffAt
  · intro j; cases j with
    | inr e => exact Empty.elim e
    | inl j => exact (wit_contDiff_ineq j).contDiffAt

private lemma wit_assumptionSens : AssumptionSens 2 1 witZParam 1 := by
  rw [assumptionSens_def]
  refine ⟨zero_lt_one, fun θ _hθ i hi k ↦ ?_⟩
  have hi2 : i = 2 := by
    fin_cases i
    · simp at hi
    · simp at hi
    · rfl
  subst hi2
  fin_cases k
  · refine ⟨0, ?_, by norm_num⟩
    have hfun : (fun s : ℝ ↦ (witZParam θ (etaCoord ⟨0, by decide⟩ s)).2 2) = fun _ ↦ 2 := by
      ext s; simp [witZParam, etaCoord_apply]
    change HasDerivWithinAt (fun s : ℝ ↦ (witZParam θ (etaCoord ⟨0, by decide⟩ s)).2 2) _ _ _
    rw [hfun]
    exact hasDerivWithinAt_const 0 (Set.Ioi 0) (2 : ℝ)
  · refine ⟨-1, ?_, by norm_num⟩
    have hfun : (fun s : ℝ ↦ (witZParam θ (etaCoord ⟨1, by decide⟩ s)).2 2) = fun s ↦ 2 - s := by
      ext s; simp [witZParam, etaCoord_apply]
    change HasDerivWithinAt (fun s : ℝ ↦ (witZParam θ (etaCoord ⟨1, by decide⟩ s)).2 2) _ _ _
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 2
    exact hd.hasDerivWithinAt

private lemma exists_joint_nonvacuity_dcoc_system_aux {κ : ℕ} (hκ : κ = 1) (hle : κ ≤ 2) :
    ∃ (zParam : ℝ → (Fin (κ + 1) → ℝ) → NLPDecision 1 2)
      (μParam : ℝ → Empty ⊕ Fin (κ + 1) → ℝ)
      (lamIneqParam : ℝ → Fin 8 ⊕ Empty → ℝ)
      (L : ℝ),
      AssumptionSSC 2 hle witFd witU witH witHBound 1 witX0 witP zParam μParam lamIneqParam ∧
      AssumptionSens 2 κ zParam L ∧
      (∀ θ > 1, ExactOcpRayFeasible 2 witFd witU witH witHBound 1 witX0 κ (zParam θ 0)) ∧
      (∀ θ > 1, NLPRayFeasible 2 witFd witU witH witHBound 1 witX0 (zParam θ 0)) ∧
      (∀ θ ≥ L + 1, AssumptionConvex 2 witFd witU witH witHBound 1 θ witX0) := by
  subst hκ
  have hU_convex : Convex ℝ witU := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    simp only [witU, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu₁ hu₂ ⊢
    constructor <;> nlinarith
  have hf_affine : ∀ x₁ x₂ u₁ u₂ (a b : ℝ), a + b = 1 →
      witFd (a • x₁ + b • x₂) (a • u₁ + b • u₂) = a • witFd x₁ u₁ + b • witFd x₂ u₂ := by
    intro x₁ x₂ u₁ u₂ a b hab
    ext j; fin_cases j
    simp only [witFd, witVec1_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have hH_convex : ∀ k (j : Fin 1), ConvexOn ℝ Set.univ (fun x ↦ witH k x j) := by
    intro k j; fin_cases j
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    by_cases hk : k = 1 <;>
      simp [witH, hk, witVec1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hconv8 : Convex ℝ (exactOcpFeasibleSet 2 witFd witU witH witHBound 1 witX0 1) :=
    convex_exactOcpFeasibleSet_of_affine_convex hf_affine hU_convex hH_convex witHBound 1 witX0 1
  have hconv6 : Convex ℝ (nlpFeasibleSet 2 witFd witU witH witHBound 1 witX0) :=
    convex_nlpFeasibleSet_of_affine_convex hf_affine hU_convex hH_convex witHBound 1 witX0
  refine ⟨witZParam, witMu, witLam, 1, wit_assumptionSSC, wit_assumptionSens, ?_, ?_, ?_⟩
  · intro θ hθ
    have hz7 := isEqconsFeasible_zero_of_assumptionSSC (show (1 : ℕ) ≤ 2 by omega)
      wit_assumptionSSC hθ
    have hz8 := eqconsFeasibleSet_subset_exactOcpFeasibleSet 2 witFd witU witH witHBound 1 witX0
      1 0 ((mem_eqconsFeasibleSet_iff witFd witU witH witHBound 1 witX0 1 0 _).2 hz7)
    exact exactOcpRayFeasible_of_convex hz8 hconv8
  · intro θ hθ
    have hz7 := isEqconsFeasible_zero_of_assumptionSSC (show (1 : ℕ) ≤ 2 by omega)
      wit_assumptionSSC hθ
    have hz6 := eqconsFeasibleSet_zero_subset_nlpFeasibleSet 2 witFd witU witH witHBound 1 witX0
      (show (1 : ℕ) ≤ 2 by omega)
      ((mem_eqconsFeasibleSet_iff witFd witU witH witHBound 1 witX0 1 0 _).2 hz7)
    exact nlpRayFeasible_of_convex hz6 hconv6
  · intro θ hθ
    have hθ1 : 1 < θ := by linarith
    have hglob6 : IsNLPGlobalMinimizer witFd witU witH witHBound 1 θ witX0 (witZParam θ 0) := by
      rw [isNLPGlobalMinimizer_iff]
      have hz7 := isEqconsFeasible_zero_of_assumptionSSC (show (1 : ℕ) ≤ 2 by omega)
        wit_assumptionSSC hθ1
      have hz6 := eqconsFeasibleSet_zero_subset_nlpFeasibleSet 2 witFd witU witH witHBound 1 witX0
        (show (1 : ℕ) ≤ 2 by omega)
        ((mem_eqconsFeasibleSet_iff witFd witU witH witHBound 1 witX0 1 0 _).2 hz7)
      refine ⟨hz6, fun w hw ↦ ?_⟩
      rw [mem_nlpFeasibleSet_iff, isNLPFeasible_iff, isAdmissibleControl_iff] at hw
      have hu1 : -2 ≤ (w.1 1).ofLp 0 := (hw.1 1).1
      have he0 : 0 ≤ w.2 0 := hw.2.1 0
      have he1 : 0 ≤ w.2 1 := hw.2.1 1
      have hs1 : (witH 1 (stateTrajectory witFd witX0 w.1 1)).ofLp 0 ≤
          (witHBound 1).ofLp 0 + 1 * w.2 1 := hw.2.2.2 1 0
      have hs2 : (witH 2 (stateTrajectory witFd witX0 w.1 2)).ofLp 0 ≤
          (witHBound 2).ofLp 0 + 1 * w.2 2 := hw.2.2.2 2 0
      rw [(witH_state_one w.1).1, (witH_state_one w.1).2] at hs1
      rw [(witH_state_two w.1).1, (witH_state_two w.1).2] at hs2
      change nlpCost θ (witZParam θ 0) ≤ nlpCost θ w
      rw [nlpCost_apply, nlpCost_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [witZParam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, sub_zero, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      have hpow0 : θ ^ (2 - 2) = 1 := by norm_num
      have hpow1 : θ ^ (2 - 1) = θ := by norm_num
      have hpow2 : 0 ≤ θ ^ (2 - 0) := pow_nonneg (by linarith) _
      rw [hpow0, hpow1, one_mul, one_mul]
      nlinarith
    exact assumptionConvex_of_convex hglob6 hconv6

/-- **Joint Non-Vacuity Witness**: There exists a concrete non-degenerate affine DCOC system
($N = 2$, $n_x = 1$, $n_u = 1$, $M = 1$, compact convex $U = [-2, 2]$, $x_0 = 0 \in X(0)$,
$f_d, H_k \in C^\infty \subset C^2$) with $\kappa^*(x_0) = 1 \in (0, N)$ that jointly satisfies
all standing hypotheses of Section 2–3 (`main_v2.tex:120-142, 272`) together with `AssumptionSSC`,
`AssumptionSens` ($L = 1$), `ExactOcpRayFeasible`, `NLPRayFeasible`, and `AssumptionConvex` for
every $\theta \ge L + 1$. -/
theorem exists_joint_nonvacuity_dcoc_system :
    ∃ (f_d : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (U : Set (EuclideanSpace ℝ (Fin 1)))
      (H : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (h : ℕ → EuclideanSpace ℝ (Fin 1))
      (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1))
      (P : ℝ → NonlinearProgram (NLPDecision 1 2) Empty (Fin 8))
      (zParam : ℝ → (Fin (maxTimeBeforeExit 2 f_d U H h x₀ + 1) → ℝ) → NLPDecision 1 2)
      (μParam : ℝ → Empty ⊕ Fin (maxTimeBeforeExit 2 f_d U H h x₀ + 1) → ℝ)
      (lamIneqParam : ℝ → Fin 8 ⊕ Empty → ℝ)
      (L : ℝ),
      ContDiff ℝ ⊤ (Function.uncurry f_d) ∧
      (∀ k, ContDiff ℝ ⊤ (H k)) ∧
      x₀ ∈ stateConstraintSet H h 0 ∧
      0 < M ∧ U.Nonempty ∧ IsCompact U ∧ Convex ℝ U ∧
      maxTimeBeforeExit 2 f_d U H h x₀ = 1 ∧
      AssumptionSSC 2 (maxTimeBeforeExit_le_horizon 2 f_d U H h x₀)
        f_d U H h M x₀ P zParam μParam lamIneqParam ∧
      AssumptionSens 2 (maxTimeBeforeExit 2 f_d U H h x₀) zParam L ∧
      (∀ θ > 1, ExactOcpRayFeasible 2 f_d U H h M x₀
        (maxTimeBeforeExit 2 f_d U H h x₀) (zParam θ 0)) ∧
      (∀ θ > 1, NLPRayFeasible 2 f_d U H h M x₀ (zParam θ 0)) ∧
      (∀ θ ≥ L + 1, AssumptionConvex 2 f_d U H h M θ x₀) := by
  have hFd_smooth : ContDiff ℝ ⊤ (Function.uncurry witFd) := by
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
    have hfun : Function.uncurry witFd =
        fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          witToVec1CLM (p0 p.1 + p0 p.2 + 1) := by
      ext ⟨x, u⟩ i; rfl
    rw [hfun]
    exact witToVec1CLM.contDiff.comp
      (((p0.contDiff.comp contDiff_fst).add (p0.contDiff.comp contDiff_snd)).add contDiff_const)
  have hH_smooth : ∀ k, ContDiff ℝ ⊤ (witH k) := by
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
    intro k
    by_cases hk : k = 1
    · have hfun : witH k = fun x ↦ witToVec1CLM (-p0 x) := by
        ext x i; simp [witH, hk, witToVec1CLM, witVec1, p0]
      rw [hfun]
      exact witToVec1CLM.contDiff.comp p0.contDiff.neg
    · have hfun : witH k = fun x ↦ witToVec1CLM (p0 x) := by
        ext x i; simp [witH, hk, witToVec1CLM, witVec1, p0]
      rw [hfun]
      exact witToVec1CLM.contDiff.comp p0.contDiff
  have hx0_mem : witX0 ∈ stateConstraintSet witH witHBound 0 := by
    rw [mem_stateConstraintSet_iff]
    intro j; fin_cases j
    change (witH 0 witX0).ofLp 0 ≤ (witHBound 0).ofLp 0
    simp [witH, witHBound, witX0, witVec1]
  have hU_nonempty : witU.Nonempty := ⟨witVec1 0, by simp [witU, witVec1]⟩
  have hU_compact : IsCompact witU := by
    have hset : witU = witToVec1CLM '' Set.Icc (-2 : ℝ) 2 := by
      ext u
      constructor
      · intro hu
        refine ⟨u.ofLp 0, hu, ?_⟩
        ext i; fin_cases i; rfl
      · rintro ⟨r, hr, rfl⟩; exact hr
    rw [hset]
    exact isCompact_Icc.image witToVec1CLM.continuous
  have hU_convex : Convex ℝ witU := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    simp only [witU, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu₁ hu₂ ⊢
    constructor <;> nlinarith
  obtain ⟨zParam, μParam, lamIneqParam, L, h1, h2, h3, h4, h5⟩ :=
    exists_joint_nonvacuity_dcoc_system_aux wit_maxTimeBeforeExit
      (maxTimeBeforeExit_le_horizon 2 witFd witU witH witHBound witX0)
  exact ⟨witFd, witU, witH, witHBound, 1, witX0, witP, zParam, μParam, lamIneqParam, L,
    hFd_smooth, hH_smooth, hx0_mem, zero_lt_one, hU_nonempty, hU_compact, hU_convex,
    wit_maxTimeBeforeExit, h1, h2, h3, h4, h5⟩

end

end Papers.arxiv_2112_11611
