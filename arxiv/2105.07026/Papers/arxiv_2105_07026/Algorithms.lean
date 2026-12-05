module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Asadi, Sarah Nurre Pinkley, "A
   Monotone Approximate Dynamic Programming Approach for the Stochastic Scheduling, Allocation,
   and Inventory Replenishment Problem: Applications to Drone and Electric Vehicle Battery Swap
   Stations", arXiv:2105.07026, https://arxiv.org/abs/2105.07026, DOI:
   https://doi.org/10.1287/trsc.2021.1108. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07026.AlgorithmsBase
public import Papers.arxiv_2105_07026.MonotoneValue
public import Papers.arxiv_2105_07026.RegressionInit
public import PaperLib.Probability.Decision.FiniteHorizonMDP.MonotoneProjection

import Mathlib.Tactic.Positivity

/-!
# MADP and MADP-RB Algorithm Loop and Stability (Sections 5.2 & 6.2)

Formalization of the MADP / MADP-RB algorithm loop, sample-path sweep, and Jiang–Powell
projection stability (`\label{sec:Sol}`, Equations `(14)`–`(16)`,
`TS_Manuscript.tex:546–595, 746–840`) of Asadi and Nurre Pinkley (`arXiv:2105.07026v1`),
building on `AlgorithmsBase.lean`, `MonotoneValue.lean`, and `RegressionInit.lean`.

Main declarations: `madpSmoothedVal`, `madpSampleActionVal`, `madpBestActionOn`, `madpBestAction`,
`madpSampleVal`, `madpObservedValOn`, `madpObservedVal`,
`madpObservedVal_le_expected_madpSampleVal`, `madpEpochUpdate`, `madpSamplePathOn`,
`madpSamplePath`, `madpRunOn`, `madpRun`, `madpRunOn_monotone`, `madpRun_monotone*`,
`madpRun_monotone_rbInit_nondegenerate_witness`,
`madpRunOn_error_le`, `madpRun_error_le`, `madpRun_optValue_error_le`,
`madpRunOn_upwardFeas_error_le`, `madpRunOn_dischargeOnly_error_le`,
`madpRun_dischargeOnly_error_le`, and `madpRun_dominating_optValue_error_le`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2105_07026

private lemma optValue_eq_fhOptValue (st : BatterySwapStation) (t : ℕ) :
    st.optValue t = ProbabilityTheory.fhOptValue (fun _ s ↦ st.feasActions s)
      (fun _ s ↦ st.feasActions_nonempty s) st.transitionPMF st.expectedReward
      st.terminalReward st.horizon t := rfl

/-! ### 1. Smoothing and Sample-Path Bellman Operators (Equations 14–16) -/

/-- Stepsize smoothing operator (`\label{eq:Smoothing}`, Equation `(14)`):
$z = (1 - \alpha) v_{\mathrm{old}} + \alpha \hat{v}$. -/
def madpSmoothedVal (α vOld vHat : ℝ) : ℝ := (1 - α) * vOld + α * vHat

lemma madpSmoothedVal_def (α vOld vHat : ℝ) :
    madpSmoothedVal α vOld vHat = (1 - α) * vOld + α * vHat := rfl

lemma abs_madpSmoothedVal_sub_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (vOld vHat target : ℝ) :
    |madpSmoothedVal α vOld vHat - target| ≤
      (1 - α) * |vOld - target| + α * |vHat - target| := by
  rw [madpSmoothedVal_def, show (1 - α) * vOld + α * vHat - target =
    (1 - α) * (vOld - target) + α * (vHat - target) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hα0]

namespace BatterySwapStation

variable (st : BatterySwapStation)

/-- Sample-path Bellman action objective $r_t(s_t, a_t) + \overline{V}_{t+1}(s_{t+1})$ under
realized demand `d`. -/
def madpSampleActionVal (t : ℕ) (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (d : ℕ) (a : ℤ × ℕ) : ℝ :=
  st.expectedReward t s a + vNext (st.nextCharge s a d, st.nextCap s.2 a)

lemma madpSampleActionVal_def (t : ℕ)
    (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (d : ℕ) (a : ℤ × ℕ) :
    st.madpSampleActionVal t vNext s d a =
      st.expectedReward t s a + vNext (st.nextCharge s a d, st.nextCap s.2 a) := rfl

section FeasAction

variable (feas' : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
  (hfeas' : ∀ t s, (feas' t s).Nonempty)

/-- Sample-path greedy action selection $a^n_{s_t, t}$ over an arbitrary nonempty action-set
family `feas'`. -/
def madpBestActionOn (t : ℕ) (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (d : ℕ) : ℤ × ℕ :=
  (Finset.exists_mem_eq_sup' (hfeas' t s) (fun a ↦ st.madpSampleActionVal t vNext s d a)).choose

lemma madpBestActionOn_def (t : ℕ) (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (d : ℕ) :
    st.madpBestActionOn feas' hfeas' t vNext s d =
      (Finset.exists_mem_eq_sup' (hfeas' t s)
        (fun a ↦ st.madpSampleActionVal t vNext s d a)).choose := rfl

lemma madpBestActionOn_mem (t : ℕ) (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (d : ℕ) :
    st.madpBestActionOn feas' hfeas' t vNext s d ∈ feas' t s :=
  (Finset.exists_mem_eq_sup' (hfeas' t s)
    (fun a ↦ st.madpSampleActionVal t vNext s d a)).choose_spec.1

lemma madpSampleActionVal_madpBestActionOn (t : ℕ)
    (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (d : ℕ) :
    st.madpSampleActionVal t vNext s d (st.madpBestActionOn feas' hfeas' t vNext s d) =
      (feas' t s).sup' (hfeas' t s) (fun a ↦ st.madpSampleActionVal t vNext s d a) :=
  (Finset.exists_mem_eq_sup' (hfeas' t s)
    (fun a ↦ st.madpSampleActionVal t vNext s d a)).choose_spec.2.symm

end FeasAction

/-- Sample-path greedy action selection $a^n_{s_t, t}$ over `st.feasActions s`. -/
def madpBestAction (t : ℕ) (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (d : ℕ) : ℤ × ℕ :=
  st.madpBestActionOn (fun _ s ↦ st.feasActions s) (fun _ s ↦ st.feasActions_nonempty s)
    t vNext s d

lemma madpBestAction_def :
    st.madpBestAction = st.madpBestActionOn (fun _ s ↦ st.feasActions s)
      (fun _ s ↦ st.feasActions_nonempty s) := rfl

lemma madpBestAction_mem (t : ℕ) (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (d : ℕ) :
    st.madpBestAction t vNext s d ∈ st.feasActions s :=
  st.madpBestActionOn_mem (fun _ s ↦ st.feasActions s) (fun _ s ↦ st.feasActions_nonempty s)
    t vNext s d

/-- Attained sample-path value $\max_{a \in A_s} \{r_t(s, a) + \overline{V}_{t+1}(s')\}$. -/
def madpSampleVal (t : ℕ) (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (d : ℕ) : ℝ :=
  (st.feasActions s).sup' (st.feasActions_nonempty s)
    (fun a ↦ st.madpSampleActionVal t vNext s d a)

lemma madpSampleVal_def (t : ℕ) (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (d : ℕ) :
    st.madpSampleVal t vNext s d = (st.feasActions s).sup' (st.feasActions_nonempty s)
      (fun a ↦ st.madpSampleActionVal t vNext s d a) := rfl

lemma madpSampleActionVal_madpBestAction (t : ℕ)
    (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (d : ℕ) :
    st.madpSampleActionVal t vNext s d (st.madpBestAction t vNext s d) =
      st.madpSampleVal t vNext s d :=
  st.madpSampleActionVal_madpBestActionOn (fun _ s ↦ st.feasActions s)
    (fun _ s ↦ st.feasActions_nonempty s) t vNext s d

lemma madpSampleActionVal_le_madpSampleVal (t : ℕ)
    (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (d : ℕ)
    {a : ℤ × ℕ} (ha : a ∈ st.feasActions s) :
    st.madpSampleActionVal t vNext s d a ≤ st.madpSampleVal t vNext s d :=
  Finset.le_sup' (fun b ↦ st.madpSampleActionVal t vNext s d b) ha

/-- Observed Bellman value $\hat{\upsilon}_t^n(s)$ on an arbitrary nonempty action-set family
`feas'`. -/
def madpObservedValOn
    (feas' : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
    (hfeas' : ∀ t s, (feas' t s).Nonempty) (t : ℕ)
    (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ) :
    Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ :=
  ProbabilityTheory.fhOptBellmanOp feas' hfeas' st.transitionPMF st.expectedReward t vNext

/-- Observed Bellman value $\hat{\upsilon}_t^n(s)$ on `st.feasActions`. -/
def madpObservedVal (t : ℕ) (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ) :
    Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ :=
  st.madpObservedValOn (fun _ s ↦ st.feasActions s) (fun _ s ↦ st.feasActions_nonempty s) t vNext

lemma madpObservedValOn_def
    (feas' : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
    (hfeas' : ∀ t s, (feas' t s).Nonempty) (t : ℕ)
    (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ) :
    st.madpObservedValOn feas' hfeas' t vNext = ProbabilityTheory.fhOptBellmanOp feas' hfeas'
      st.transitionPMF st.expectedReward t vNext := rfl

lemma madpObservedVal_def (t : ℕ) (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ) :
    st.madpObservedVal t vNext = ProbabilityTheory.fhOptBellmanOp (fun _ s ↦ st.feasActions s)
      (fun _ s ↦ st.feasActions_nonempty s) st.transitionPMF st.expectedReward t vNext := rfl

/-- Jensen upper bound relating Equations `(15)` and `(16)`: the Bellman observation
`madpObservedVal` never exceeds the expected sample-path optimum `madpSampleVal`. -/
theorem madpObservedVal_le_expected_madpSampleVal (t : ℕ)
    (vNext : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    st.madpObservedVal t vNext s ≤
      ∑ d : Fin (st.batteries + 1), (st.cappedDemand t d).toReal *
        st.madpSampleVal t vNext s d.1 := by
  rw [madpObservedVal_def, ProbabilityTheory.fhOptBellmanOp_apply]
  refine Finset.sup'_le (st.feasActions_nonempty s) _ fun a ha ↦ ?_
  have hdist := ProbabilityTheory.fhActionVal_disturbance_eq st.cappedDemand
    (fun _ ↦ st.transitionMap) (fun k x act _ ↦ st.expectedReward k x act) t vNext s a
  have hrew : (fun k x act ↦ ProbabilityTheory.fhDisturbanceReward (st.cappedDemand k)
      (fun x' act' (_ : Fin (st.batteries + 1)) ↦ st.expectedReward k x' act') x act) =
      st.expectedReward := by
    ext k x act
    have hsum1 : ∑ d : Fin (st.batteries + 1), (st.cappedDemand k d).toReal = 1 := by
      simpa [ProbabilityTheory.fhActionVal_def] using ProbabilityTheory.fhActionVal_add_const
        (fun j (_ : Fin (st.batteries + 1)) (_ : Unit) ↦ st.cappedDemand j)
        (fun _ _ _ ↦ 0) k 0 1 0 ()
    rw [ProbabilityTheory.fhDisturbanceReward_def, ← Finset.sum_mul, hsum1, one_mul]
  rw [show (fun k ↦ ProbabilityTheory.fhDisturbanceKernel (st.cappedDemand k)
    (fun x act d ↦ st.transitionMap x act d)) = st.transitionPMF from rfl, hrew] at hdist
  rw [hdist]
  exact Finset.sum_le_sum fun d _ ↦
    mul_le_mul_of_nonneg_left (st.madpSampleActionVal_le_madpSampleVal t vNext s d.1 ha)
      ENNReal.toReal_nonneg

/-! ### 2. MADP / MADP-RB Algorithm Loop and Projection Stability (Algorithm 1) -/

/-- Single-epoch Jiang–Powell monotonicity projection update (`\label{alg:Amin}` lines 13–14):
$\Pi_M(V, s_0, (1 - \alpha) V(s_0) + \alpha \hat{v})$. -/
def madpEpochUpdate (V : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s₀ : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (α vHat : ℝ) :
    Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ :=
  ProbabilityTheory.monotoneProj V s₀ (madpSmoothedVal α (V s₀) vHat)

lemma madpEpochUpdate_def (V : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s₀ : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (α vHat : ℝ) :
    st.madpEpochUpdate V s₀ α vHat =
      ProbabilityTheory.monotoneProj V s₀ (madpSmoothedVal α (V s₀) vHat) := rfl

lemma madpEpochUpdate_monotone {V : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ}
    (hV : Monotone V) (s₀ : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (α vHat : ℝ) :
    Monotone (st.madpEpochUpdate V s₀ α vHat) := ProbabilityTheory.monotone_monotoneProj hV s₀ _

/-- Non-expansiveness of `madpEpochUpdate` toward any monotone target `VStar`. -/
theorem madpEpochUpdate_nonexpansive (V : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    {VStar : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ} (hStar : Monotone VStar)
    (s₀ : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (α vHat : ℝ) :
    ‖st.madpEpochUpdate V s₀ α vHat - VStar‖ ≤
      max ‖V - VStar‖ |madpSmoothedVal α (V s₀) vHat - VStar s₀| :=
  ProbabilityTheory.norm_monotoneProj_sub_le V hStar s₀ _

/-- Smoothed error bound for `madpEpochUpdate` when $\alpha \in [0, 1]$ and $V^*$ is monotone. -/
theorem madpEpochUpdate_error_le (V : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    {VStar : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ} (hStar : Monotone VStar)
    (s₀ : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (α vHat : ℝ) {η : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : 0 ≤ η) (hObs : |vHat - VStar s₀| ≤ ‖V - VStar‖ + η) :
    ‖st.madpEpochUpdate V s₀ α vHat - VStar‖ ≤ ‖V - VStar‖ + α * η := by
  refine (st.madpEpochUpdate_nonexpansive V hStar s₀ α vHat).trans (max_le ?_ ?_)
  · exact le_add_of_nonneg_right (mul_nonneg hα0 hη)
  · have hpt : |V s₀ - VStar s₀| ≤ ‖V - VStar‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (V - VStar) s₀
    refine (abs_madpSmoothedVal_sub_le hα0 hα1 (V s₀) vHat (VStar s₀)).trans ?_
    calc (1 - α) * |V s₀ - VStar s₀| + α * |vHat - VStar s₀|
        ≤ (1 - α) * ‖V - VStar‖ + α * (‖V - VStar‖ + η) := by gcongr
      _ = ‖V - VStar‖ + α * η := by ring

section FeasPath

variable (feas' : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
  (hfeas' : ∀ t s, (feas' t s).Nonempty)

/-- Sample path of visited states generated during one MADP forward sweep over an arbitrary
nonempty action-set family `feas'` (`\label{alg:Amin}` lines 10–16). -/
def madpSamplePathOn (VPrev : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) :
    ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2)
  | 0 => sStart
  | t + 1 =>
    let s := madpSamplePathOn VPrev sStart dPath t
    let a := st.madpBestActionOn feas' hfeas' t (VPrev (t + 1)) s (dPath t)
    (st.nextCharge s a (dPath t), st.nextCap s.2 a)

@[simp, grind =]
lemma madpSamplePathOn_zero (VPrev : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) :
    st.madpSamplePathOn feas' hfeas' VPrev sStart dPath 0 = sStart := rfl

lemma madpSamplePathOn_succ (VPrev : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) (t : ℕ) :
    st.madpSamplePathOn feas' hfeas' VPrev sStart dPath (t + 1) =
      let s := st.madpSamplePathOn feas' hfeas' VPrev sStart dPath t
      let a := st.madpBestActionOn feas' hfeas' t (VPrev (t + 1)) s (dPath t)
      (st.nextCharge s a (dPath t), st.nextCap s.2 a) := rfl

end FeasPath

/-- Sample path of visited states generated during one MADP forward sweep over `st.feasActions`
(`\label{alg:Amin}` lines 10–16). -/
def madpSamplePath (VPrev : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) :
    ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) :=
  st.madpSamplePathOn (fun _ s ↦ st.feasActions s) (fun _ s ↦ st.feasActions_nonempty s)
    VPrev sStart dPath

lemma madpSamplePath_def :
    st.madpSamplePath = st.madpSamplePathOn (fun _ s ↦ st.feasActions s)
      (fun _ s ↦ st.feasActions_nonempty s) := rfl

@[simp, grind =]
lemma madpSamplePath_zero (VPrev : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) :
    st.madpSamplePath VPrev sStart dPath 0 = sStart := rfl

lemma madpSamplePath_succ (VPrev : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) (t : ℕ) :
    st.madpSamplePath VPrev sStart dPath (t + 1) =
      let s := st.madpSamplePath VPrev sStart dPath t
      let a := st.madpBestAction t (VPrev (t + 1)) s (dPath t)
      (st.nextCharge s a (dPath t), st.nextCap s.2 a) := rfl

/-- Generalized MADP / MADP-RB iteration (`\label{alg:Amin}` lines 7–18) over a nonempty action
family `feas'`, using 1-based stepsizes `α (n + 1)` at iteration step `n ↦ n + 1` and rolling
visited states via `madpSamplePathOn feas' hfeas'`. -/
def madpRunOn
    (feas' : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
    (hfeas' : ∀ t s, (feas' t s).Nonempty)
    (V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) :
    ℕ → ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ
  | 0 => fun t ↦ if t < st.horizon then V₀ t else st.terminalReward
  | n + 1 => fun t ↦
    if t < st.horizon then
      let VPrev := madpRunOn feas' hfeas' V₀ initState demands α n
      let s := st.madpSamplePathOn feas' hfeas' VPrev (initState n) (demands n) t
      st.madpEpochUpdate (VPrev t) s (α (n + 1))
        (st.madpObservedValOn feas' hfeas' t (VPrev (t + 1)) s)
    else st.terminalReward

/-- Standard MADP / MADP-RB algorithm loop on `st.feasActions`. -/
def madpRun (V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) :
    ℕ → ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ :=
  st.madpRunOn (fun _ s ↦ st.feasActions s) (fun _ s ↦ st.feasActions_nonempty s)
    V₀ initState demands α

lemma madpRunOn_zero
    (feas' : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
    (hfeas' : ∀ t s, (feas' t s).Nonempty)
    (V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ) :
    st.madpRunOn feas' hfeas' V₀ initState demands α 0 t =
      if t < st.horizon then V₀ t else st.terminalReward := rfl

lemma madpRunOn_succ
    (feas' : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
    (hfeas' : ∀ t s, (feas' t s).Nonempty)
    (V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (n t : ℕ) :
    st.madpRunOn feas' hfeas' V₀ initState demands α (n + 1) t =
      if t < st.horizon then
        let VPrev := st.madpRunOn feas' hfeas' V₀ initState demands α n
        let s := st.madpSamplePathOn feas' hfeas' VPrev (initState n) (demands n) t
        st.madpEpochUpdate (VPrev t) s (α (n + 1))
          (st.madpObservedValOn feas' hfeas' t (VPrev (t + 1)) s)
      else st.terminalReward := rfl

lemma madpRun_zero (V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ) :
    st.madpRun V₀ initState demands α 0 t =
      if t < st.horizon then V₀ t else st.terminalReward := rfl

lemma madpRun_succ (V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (n t : ℕ) :
    st.madpRun V₀ initState demands α (n + 1) t =
      if t < st.horizon then
        let VPrev := st.madpRun V₀ initState demands α n
        let s := st.madpSamplePath VPrev (initState n) (demands n) t
        st.madpEpochUpdate (VPrev t) s (α (n + 1)) (st.madpObservedVal t (VPrev (t + 1)) s)
      else st.terminalReward := rfl

/-- Monotonicity preservation for `madpRunOn`: if every initial approximation `V₀ t` ($t < N$)
is monotone on $S^1 \times S^2$, then every iterate `madpRunOn ... n t` is monotone. -/
theorem madpRunOn_monotone
    (feas' : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
    (hfeas' : ∀ t s, (feas' t s).Nonempty)
    {V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ}
    (hV₀ : ∀ t < st.horizon, Monotone (V₀ t))
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (n t : ℕ) :
    Monotone (st.madpRunOn feas' hfeas' V₀ initState demands α n t) := by
  induction n generalizing t with
  | zero =>
    rw [madpRunOn_zero]; split_ifs with ht
    · exact hV₀ t ht
    · exact thm5_cond3_terminalReward st
  | succ n ih =>
    rw [madpRunOn_succ]; split_ifs with ht
    · exact st.madpEpochUpdate_monotone (ih t) _ _ _
    · exact thm5_cond3_terminalReward st

/-- Monotonicity preservation for `madpRun`: every iterate remains `Monotone` on
$S^1 \times S^2$ whenever `V₀ t` is monotone for each $t < N$. -/
theorem madpRun_monotone {V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ}
    (hV₀ : ∀ t < st.horizon, Monotone (V₀ t))
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (n t : ℕ) :
    Monotone (st.madpRun V₀ initState demands α n t) :=
  st.madpRunOn_monotone _ _ hV₀ initState demands α n t

/-- Monotonicity preservation of MADP initialized with `madpZeroInit`. -/
theorem madpRun_monotone_zeroInit (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (n t : ℕ) :
    Monotone (st.madpRun st.madpZeroInit initState demands α n t) :=
  st.madpRun_monotone (fun k _ ↦ st.madpZeroInit_monotone k) initState demands α n t

/-- Monotonicity preservation of MADP-M initialized with `madpMInit k`. -/
theorem madpRun_monotone_mInit (k : ℝ)
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (n t : ℕ) :
    Monotone (st.madpRun (st.madpMInit k) initState demands α n t) :=
  st.madpRun_monotone (fun m _ ↦ st.madpMInit_monotone k m) initState demands α n t

/-- Monotonicity preservation of MADP-RB initialized with `regInitValue h` for nonnegative state
slopes $0 \le h_2$ and $0 \le h_3$. -/
theorem madpRun_monotone_regInit {h : Fin 5 → ℝ} (hh2 : 0 ≤ h 2) (hh3 : 0 ≤ h 3)
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (n t : ℕ) :
    Monotone (st.madpRun (st.regInitValue h) initState demands α n t) :=
  st.madpRun_monotone (fun m _ ↦ st.regInitValue_monotone hh2 hh3 m) initState demands α n t

/-- Monotonicity preservation of end-to-end MADP-RB initialized with `st.madpRbInit subSt`
whenever the fitted state slopes `madpRbCoeffs subSt 2` and `madpRbCoeffs subSt 3` are
nonnegative. -/
theorem madpRun_monotone_rbInit {maxIterations : ℕ}
    (subSt : Fin (maxIterations + 1) → BatterySwapStation)
    (hh2 : 0 ≤ madpRbCoeffs subSt 2) (hh3 : 0 ≤ madpRbCoeffs subSt 3)
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (n t : ℕ) :
    Monotone (st.madpRun (st.madpRbInit subSt) initState demands α n t) :=
  st.madpRun_monotone (fun m _ ↦ st.madpRbInit_monotone subSt hh2 hh3 m) initState demands α n t

/-- Iterated stability bound for `madpRunOn` at epoch $t < N$ toward any monotone target `VStar`,
via `ProbabilityTheory.iterated_monotoneProj_error_le`. -/
theorem madpRunOn_error_le
    (feas' : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
    (hfeas' : ∀ t s, (feas' t s).Nonempty)
    {V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ}
    (hV₀ : ∀ t < st.horizon, Monotone (V₀ t))
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (hα : ∀ k, 0 ≤ α (k + 1) ∧ α (k + 1) ≤ 1)
    {t : ℕ} (ht : t < st.horizon)
    {VStar : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ} (hStar : Monotone VStar)
    {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k)
    (hObs : ∀ k,
      let V := st.madpRunOn feas' hfeas' V₀ initState demands α
      let s := st.madpSamplePathOn feas' hfeas' (V k) (initState k) (demands k) t
      |st.madpObservedValOn feas' hfeas' t (V k (t + 1)) s - VStar s| ≤ ‖V k t - VStar‖ + η k) :
    (∀ k, Monotone (st.madpRunOn feas' hfeas' V₀ initState demands α k t)) ∧
      ∀ k, ‖st.madpRunOn feas' hfeas' V₀ initState demands α (k + 1) t - VStar‖ ≤
        ‖st.madpRunOn feas' hfeas' V₀ initState demands α k t - VStar‖ + α (k + 1) * η k := by
  let V := st.madpRunOn feas' hfeas' V₀ initState demands α
  let seq := fun k ↦ st.madpSamplePathOn feas' hfeas' (V k) (initState k) (demands k) t
  let vHat := fun k ↦ st.madpObservedValOn feas' hfeas' t (V k (t + 1)) (seq k)
  refine ProbabilityTheory.iterated_monotoneProj_error_le seq (fun k ↦ α (k + 1)) vHat η
    (V₀ t) VStar (hV₀ t ht) hStar hα hη (fun k ↦ V k t) ?_ ?_ hObs
  · simp [V, madpRunOn_zero, ht]
  · intro k; simp [V, madpRunOn_succ, ht, madpEpochUpdate_def, madpSmoothedVal_def, seq, vHat]

/-- Iterated stability bound for `madpRun` at epoch $t < N$ toward any monotone target `VStar`. -/
theorem madpRun_error_le {V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ}
    (hV₀ : ∀ t < st.horizon, Monotone (V₀ t))
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (hα : ∀ k, 0 ≤ α (k + 1) ∧ α (k + 1) ≤ 1)
    {t : ℕ} (ht : t < st.horizon)
    {VStar : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ} (hStar : Monotone VStar)
    {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k)
    (hObs : ∀ k,
      let V := st.madpRun V₀ initState demands α
      let s := st.madpSamplePath (V k) (initState k) (demands k) t
      |st.madpObservedVal t (V k (t + 1)) s - VStar s| ≤ ‖V k t - VStar‖ + η k) :
    (∀ k, Monotone (st.madpRun V₀ initState demands α k t)) ∧
      ∀ k, ‖st.madpRun V₀ initState demands α (k + 1) t - VStar‖ ≤
        ‖st.madpRun V₀ initState demands α k t - VStar‖ + α (k + 1) * η k :=
  st.madpRunOn_error_le _ _ hV₀ initState demands α hα ht hStar hη hObs

private lemma madpRunOn_bellman_stability
    (feas' : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
    (hfeas' : ∀ t s, (feas' t s).Nonempty)
    (V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (hα : ∀ k, 0 ≤ α (k + 1) ∧ α (k + 1) ≤ 1)
    (VStar : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (hStarMono : ∀ t, Monotone (VStar t))
    (hStarStep : ∀ t < st.horizon, VStar t = ProbabilityTheory.fhOptBellmanOp feas' hfeas'
      st.transitionPMF st.expectedReward t (VStar (t + 1)))
    (hStarTerm : ∀ t, st.horizon ≤ t → VStar t = st.terminalReward) :
    (∀ k, ∀ t < st.horizon,
      ‖st.madpRunOn feas' hfeas' V₀ initState demands α (k + 1) t - VStar t‖ ≤
        max ‖st.madpRunOn feas' hfeas' V₀ initState demands α k t - VStar t‖
          ‖st.madpRunOn feas' hfeas' V₀ initState demands α k (t + 1) - VStar (t + 1)‖) ∧
      (∀ k t, ‖st.madpRunOn feas' hfeas' V₀ initState demands α k t - VStar t‖ ≤
        (Finset.range st.horizon).sup' ⟨0, Finset.mem_range.mpr st.horizon_pos⟩
          (fun u ↦ ‖V₀ u - VStar u‖)) := by
  let V := st.madpRunOn feas' hfeas' V₀ initState demands α
  have hstep : ∀ k, ∀ t < st.horizon,
      ‖V (k + 1) t - VStar t‖ ≤ max ‖V k t - VStar t‖ ‖V k (t + 1) - VStar (t + 1)‖ := by
    intro k t ht
    let s := st.madpSamplePathOn feas' hfeas' (V k) (initState k) (demands k) t
    have hVsucc : V (k + 1) t = st.madpEpochUpdate (V k t) s (α (k + 1))
        (st.madpObservedValOn feas' hfeas' t (V k (t + 1)) s) := by
      dsimp only [V, s]; rw [madpRunOn_succ]; simp only [ht, ↓reduceIte]
    rw [hVsucc]
    refine (st.madpEpochUpdate_nonexpansive (V k t) (hStarMono t) s (α (k + 1)) _).trans
      (max_le (le_max_left _ _) ?_)
    have hobs : |st.madpObservedValOn feas' hfeas' t (V k (t + 1)) s - VStar t s| ≤
        ‖V k (t + 1) - VStar (t + 1)‖ := by
      rw [madpObservedValOn_def, hStarStep t ht]
      simpa [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm _ s).trans
        (ProbabilityTheory.norm_fhOptBellmanOp_sub_le feas' hfeas' st.transitionPMF
          st.expectedReward t (V k (t + 1)) (VStar (t + 1)))
    have hpt0 : |V k t s - VStar t s| ≤ ‖V k t - VStar t‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (V k t - VStar t) s
    refine (abs_madpSmoothedVal_sub_le (hα k).1 (hα k).2 (V k t s) _ (VStar t s)).trans ?_
    have h1 : (1 - α (k + 1)) * |V k t s - VStar t s| +
        α (k + 1) * |st.madpObservedValOn feas' hfeas' t (V k (t + 1)) s - VStar t s| ≤
        (1 - α (k + 1)) * max ‖V k t - VStar t‖ ‖V k (t + 1) - VStar (t + 1)‖ +
        α (k + 1) * max ‖V k t - VStar t‖ ‖V k (t + 1) - VStar (t + 1)‖ := by
      gcongr; exacts [by linarith [(hα k).2], hpt0.trans (le_max_left _ _), (hα k).1,
        hobs.trans (le_max_right _ _)]
    linarith
  have hterm : ∀ k t, st.horizon ≤ t → ‖V k t - VStar t‖ = 0 := fun k t hle ↦ by
    have ht : ¬ t < st.horizon := by omega
    have hVk : V k t = st.terminalReward := by
      cases k <;> simp [V, madpRunOn_zero, madpRunOn_succ, ht]
    rw [hVk, hStarTerm t hle, sub_self, norm_zero]
  have hsup : ∀ k t, ‖V k t - VStar t‖ ≤ (Finset.range st.horizon).sup'
      ⟨0, Finset.mem_range.mpr st.horizon_pos⟩ (fun u ↦ ‖V₀ u - VStar u‖) := by
    intro k; induction k with
    | zero =>
      intro t; by_cases ht : t < st.horizon
      · simpa [V, madpRunOn_zero, ht] using Finset.le_sup' (fun u ↦ ‖V₀ u - VStar u‖)
          (Finset.mem_range.mpr ht)
      · rw [hterm 0 t (by omega)]
        exact le_trans (norm_nonneg (V₀ 0 - VStar 0))
          (Finset.le_sup' (fun u ↦ ‖V₀ u - VStar u‖) (Finset.mem_range.mpr st.horizon_pos))
    | succ k ih =>
      intro t; by_cases ht : t < st.horizon
      · exact (hstep k t ht).trans (max_le (ih t) (ih (t + 1)))
      · rw [hterm (k + 1) t (by omega)]
        exact le_trans (norm_nonneg (V₀ 0 - VStar 0))
          (Finset.le_sup' (fun u ↦ ‖V₀ u - VStar u‖) (Finset.mem_range.mpr st.horizon_pos))
  exact ⟨hstep, hsup⟩

/-- Non-expansive uniform horizon stability for `madpRun` toward `st.optValue` whenever
`st.optValue` is jointly monotone (e.g. via `thm5_repaired_of_dominating`). -/
theorem madpRun_optValue_error_le {V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ}
    (hV₀ : ∀ t < st.horizon, Monotone (V₀ t))
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (hα : ∀ k, 0 ≤ α (k + 1) ∧ α (k + 1) ≤ 1)
    (hOptMono : ∀ t, Monotone (st.optValue t)) :
    let V := st.madpRun V₀ initState demands α
    (∀ k t, Monotone (V k t)) ∧
      (∀ k, ∀ t < st.horizon,
        ‖V (k + 1) t - st.optValue t‖ ≤
          max ‖V k t - st.optValue t‖ ‖V k (t + 1) - st.optValue (t + 1)‖) ∧
      (∀ k t, ‖V k t - st.optValue t‖ ≤ (Finset.range st.horizon).sup'
        ⟨0, Finset.mem_range.mpr st.horizon_pos⟩ (fun u ↦ ‖V₀ u - st.optValue u‖)) := by
  have h := st.madpRunOn_bellman_stability (fun _ s ↦ st.feasActions s)
    (fun _ s ↦ st.feasActions_nonempty s) V₀ initState demands α hα st.optValue hOptMono
    (fun t ht ↦ by
      rw [optValue_eq_fhOptValue, ProbabilityTheory.fhOptValue_step _ _ _ _ _ _ ht]; rfl)
    (fun t ht ↦ by rw [optValue_eq_fhOptValue, ProbabilityTheory.fhOptValue_of_le _ _ _ _ _ _ ht])
  exact ⟨st.madpRun_monotone hV₀ initState demands α, h.1, h.2⟩

/-- Non-expansive uniform horizon stability for `madpRunOn`: whenever `feas'` yields a monotone
value function `VStar` via `thm5_repaired_upwardFeas`, `madpRunOn` remains uniformly bounded by
the initial horizon error. -/
theorem madpRunOn_upwardFeas_error_le
    (feas' : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
    (hfeas' : ∀ t s, (feas' t s).Nonempty)
    (hsub : ∀ t < st.horizon, ∀ s, feas' t s ⊆ st.feasActions s)
    (hup : ∀ t < st.horizon, ∀ ⦃s s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)⦄,
      s ≤ s' → feas' t s ⊆ feas' t s')
    {V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ}
    (hV₀ : ∀ t < st.horizon, Monotone (V₀ t))
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (hα : ∀ k, 0 ≤ α (k + 1) ∧ α (k + 1) ≤ 1) :
    let V := st.madpRunOn feas' hfeas' V₀ initState demands α
    let VStar := ProbabilityTheory.fhOptValue feas' hfeas'
      st.transitionPMF st.expectedReward st.terminalReward st.horizon
    (∀ k t, Monotone (V k t) ∧ Monotone (VStar t)) ∧
      (∀ k, ∀ t < st.horizon,
        ‖V (k + 1) t - VStar t‖ ≤
          max ‖V k t - VStar t‖ ‖V k (t + 1) - VStar (t + 1)‖) ∧
      (∀ k t, ‖V k t - VStar t‖ ≤ (Finset.range st.horizon).sup'
        ⟨0, Finset.mem_range.mpr st.horizon_pos⟩ (fun u ↦ ‖V₀ u - VStar u‖)) := by
  have hStarMono : ∀ t, Monotone (ProbabilityTheory.fhOptValue feas' hfeas'
      st.transitionPMF st.expectedReward st.terminalReward st.horizon t) := fun t ↦
    thm5_repaired_upwardFeas st feas' hfeas' hsub hup t
  have h := st.madpRunOn_bellman_stability feas' hfeas' V₀ initState demands α hα _ hStarMono
    (fun t ht ↦ ProbabilityTheory.fhOptValue_step feas' hfeas' _ _ _ _ ht)
    (fun t ht ↦ ProbabilityTheory.fhOptValue_of_le feas' hfeas' _ _ _ _ ht)
  exact ⟨fun k t ↦ ⟨st.madpRunOn_monotone feas' hfeas' hV₀ initState demands α k t,
    hStarMono t⟩, h.1, h.2⟩

/-- Unconditional concrete instantiation of `madpRunOn_upwardFeas_error_le` against
`dischargeOnly_optValue_monotone` on every `BatterySwapStation`, demonstrating joint non-vacuity
and bounded error propagation against a genuine monotone SAIRP value function. -/
theorem madpRunOn_dischargeOnly_error_le
    {V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ}
    (hV₀ : ∀ t < st.horizon, Monotone (V₀ t))
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (hα : ∀ k, 0 ≤ α (k + 1) ∧ α (k + 1) ≤ 1) :
    ∀ k t,
      Monotone (st.madpRunOn (fun _ s ↦ dischargeOnlyActions st s)
        (fun _ s ↦ dischargeOnlyActions_nonempty st s) V₀ initState demands α k t) ∧
      Monotone (ProbabilityTheory.fhOptValue (fun _ s ↦ dischargeOnlyActions st s)
        (fun _ s ↦ dischargeOnlyActions_nonempty st s)
        st.transitionPMF st.expectedReward st.terminalReward st.horizon t) ∧
      ‖st.madpRunOn (fun _ s ↦ dischargeOnlyActions st s)
          (fun _ s ↦ dischargeOnlyActions_nonempty st s) V₀ initState demands α k t -
        ProbabilityTheory.fhOptValue (fun _ s ↦ dischargeOnlyActions st s)
          (fun _ s ↦ dischargeOnlyActions_nonempty st s)
          st.transitionPMF st.expectedReward st.terminalReward st.horizon t‖ ≤
        (Finset.range st.horizon).sup' ⟨0, Finset.mem_range.mpr st.horizon_pos⟩
          (fun u ↦ ‖V₀ u - ProbabilityTheory.fhOptValue (fun _ s ↦ dischargeOnlyActions st s)
            (fun _ s ↦ dischargeOnlyActions_nonempty st s)
            st.transitionPMF st.expectedReward st.terminalReward st.horizon u‖) := by
  have h := st.madpRunOn_upwardFeas_error_le (fun _ s ↦ dischargeOnlyActions st s)
    (fun _ s ↦ dischargeOnlyActions_nonempty st s) (fun _ _ s ↦ dischargeOnlyActions_sub st s)
    (fun _ _ _ _ hs ↦ dischargeOnlyActions_upward st hs) hV₀ initState demands α hα
  exact fun k t ↦ ⟨(h.1 k t).1, (h.1 k t).2, h.2.2 k t⟩

/-- Unconditional instantiation of `madpRun_error_le` against `dischargeOnly_optValue_monotone`
for full `madpRun`: every iterate at epoch $t < N$ stays monotone and satisfies the
`iterated_monotoneProj_error_le` stability bound toward the discharge-only monotone optimal value
function. -/
theorem madpRun_dischargeOnly_error_le
    {V₀ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ}
    (hV₀ : ∀ t < st.horizon, Monotone (V₀ t))
    (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (hα : ∀ k, 0 ≤ α (k + 1) ∧ α (k + 1) ≤ 1)
    {t : ℕ} (ht : t < st.horizon) :
    let V := st.madpRun V₀ initState demands α
    let VDisch := ProbabilityTheory.fhOptValue (fun _ s ↦ dischargeOnlyActions st s)
      (fun _ s ↦ dischargeOnlyActions_nonempty st s)
      st.transitionPMF st.expectedReward st.terminalReward st.horizon t
    let η : ℕ → ℝ := fun k ↦
      let s := st.madpSamplePath (V k) (initState k) (demands k) t
      |st.madpObservedVal t (V k (t + 1)) s - VDisch s|
    (∀ k, Monotone (V k t)) ∧
      ∀ k, ‖V (k + 1) t - VDisch‖ ≤ ‖V k t - VDisch‖ + α (k + 1) * η k := by
  intro V VDisch η
  refine st.madpRun_error_le hV₀ initState demands α hα ht
    (dischargeOnly_optValue_monotone st t) (fun _ ↦ abs_nonneg _) fun k ↦ ?_
  dsimp only [V, η]; exact le_add_of_nonneg_left (norm_nonneg _)

end BatterySwapStation

/-- Unconditional uniform horizon stability for `madpRun` on `dominatingStation` toward
`dominatingStation.optValue`, via `dominatingStation_optValue_monotone`. -/
theorem madpRun_dominating_optValue_error_le
    {V₀ : ℕ → Fin (dominatingStation.batteries + 1) × Fin (dominatingStation.gridSteps + 2) → ℝ}
    (hV₀ : ∀ t < dominatingStation.horizon, Monotone (V₀ t))
    (initState : ℕ → Fin (dominatingStation.batteries + 1) × Fin (dominatingStation.gridSteps + 2))
    (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (hα : ∀ k, 0 ≤ α (k + 1) ∧ α (k + 1) ≤ 1) :
    let V := dominatingStation.madpRun V₀ initState demands α
    (∀ k t, Monotone (V k t)) ∧
      (∀ k, ∀ t < dominatingStation.horizon,
        ‖V (k + 1) t - dominatingStation.optValue t‖ ≤
          max ‖V k t - dominatingStation.optValue t‖
            ‖V k (t + 1) - dominatingStation.optValue (t + 1)‖) ∧
      (∀ k t, ‖V k t - dominatingStation.optValue t‖ ≤ (Finset.range dominatingStation.horizon).sup'
        ⟨0, Finset.mem_range.mpr dominatingStation.horizon_pos⟩
        (fun u ↦ ‖V₀ u - dominatingStation.optValue u‖)) :=
  dominatingStation.madpRun_optValue_error_le hV₀ initState demands α hα
    dominatingStation_optValue_monotone.1

/-- Non-degenerate end-to-end MADP-RB monotonicity witness: via
`madpRb_nondegenerate_coeffs_witness`, there exists a full-rank, strictly positive 3-instance
training family `subSt` with strictly positive fitted state slopes `madpRbCoeffs subSt 2` and
`madpRbCoeffs subSt 3`, for which every iterate `st.madpRun (st.madpRbInit subSt) initState
demands α n t` is unconditionally monotone on $S^1 \times S^2$ for every `BatterySwapStation`. -/
theorem madpRun_monotone_rbInit_nondegenerate_witness :
    ∃ subSt : Fin 3 → BatterySwapStation,
      (∀ iter, 0 < (subSt iter).plugins ∧
        0 < (subSt iter).degradation ∧ (subSt iter).degradation < 1 ∧ 0 < (subSt iter).beta ∧
        ∀ t, 0 < (subSt iter).chargeCost t ∧ 0 < (subSt iter).dischargeRev t ∧
          (subSt iter).dischargeRev t ≤ (subSt iter).beta ∧ 0 < (subSt iter).replaceCost t ∧
          (subSt iter).demand t 0 = 1 / 2 ∧ (subSt iter).demand t 1 = 1 / 2) ∧
      IsUnit (ProbabilityTheory.gramMatrix (madpRbDesignMatrix subSt)).det ∧
      0 < madpRbCoeffs subSt 2 ∧ 0 < madpRbCoeffs subSt 3 ∧
      ∀ (st : BatterySwapStation)
        (initState : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
        (demands : ℕ → ℕ → ℕ) (α : ℕ → ℝ) (n t : ℕ),
        Monotone (st.madpRun (st.madpRbInit subSt) initState demands α n t) := by
  obtain ⟨subSt, hpos, hunit, _, hh2, hh3⟩ := madpRb_nondegenerate_coeffs_witness
  exact ⟨subSt, hpos, hunit, hh2, hh3, fun st initState demands α n t ↦
    st.madpRun_monotone_rbInit subSt hh2.le hh3.le initState demands α n t⟩

end Papers.arxiv_2105_07026

end
end
