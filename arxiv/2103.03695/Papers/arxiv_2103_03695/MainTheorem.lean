module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Garg, Ryan K. Cosner, Ugo Rosolia,
   Aaron D. Ames, Dimitra Panagou, "Multi-rate Control Design under Input Constraints via
   Fixed-Time Barrier Functions", arXiv:2103.03695 (v1), https://arxiv.org/abs/2103.03695, DOI:
   https://doi.org/10.1109/LCSYS.2021.3084322. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03695.Controllers

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Closed-Loop Multi-Rate Periodic Safety and Segway Instantiation

Main closed-loop theorem (`Theorem 1`, ``), canonical multi-rate policy
construction, non-vacuity witness, and Section V Segway parameter instantiation for the multi-rate
control architecture of Garg, Cosner, Rosolia, Ames, and Panagou (`arXiv:2103.03695v1`):

1. **Multi-rate closed-loop realization (`IsMultiRateClosedLoop`)**: conditionally couples the
   discrete-time MPC FTOCP optimizer `(zSeq i, vSeq i)` at each feasible sampling instant
   $t_i = i T$ with the zero-order hold reference target $z_{\mathrm{next}}(i+1)$ and the low-level
   FxT-CBF QP optimizer `(ulStar t, δStar t)` on each interval $\mathcal{T}_{i+1} = [i T, (i+1)T)$,
   together with the canonical deterministic policy (`mpcOptZSeq`, `mpcOptVSeq`, `mpcOptZNextSeq`,
   `multiRateUl`, `multiRateDelta`, `multiRateInput`, `isMultiRateClosedLoop_canonical`).
2. **Recursive MPC feasibility and closed-loop constraint satisfaction (`theorem_main_result_step`,
   `theorem_main_result_canonical`, `theorem_main_result`, `theorem_main_result_feasibleSet`,
   `theorem_main_result_conditionallyInvariant`)**: under `AssumQPFeasBd`, `AssumLowLevelRepaired`,
   `AssumInvarianceRepaired`, and initial MPC feasibility at $t_0 = 0$, establishes recursive MPC
   feasibility and optimality for all $i \in \mathbb{N}$ by induction via `mpc_shifted_feasible`,
   tube invariance $x(t) \in \mathcal{D}_{i+1}$, terminal ball entry $x((i+1)T) \in
   \mathcal{C}_{i+1}$,
   input constraint satisfaction $u(t) \in \mathcal{U}$, periodic target visitation
   $x(iT) \in \mathcal{X}_T$, continuous-time safety $x(t) \in \mathcal{X}$, periodic safety
   `IsPeriodicallySafe`, and conditional flow-invariance `IsConditionallyInvariant`.
3. **Non-vacuity and Section V Segway instantiation (`theorem_main_result_nonvacuous`,
   `segway_periodic_safety_instantiation`)**: provides an unconditional non-degenerate closed-loop
   witness instantiating `theorem_main_result` on a 2D nonlinear plant, and verifies joint
   satisfiability of the Section V 4-state Segway parameter regime (`nx = 4`, `nu = 1`, `d = 0.6`,
   `c = 0.005`, `T = 0.2`).

## Source correspondence

- Multi-rate policy and canonical coupling: `IsMultiRateClosedLoop`, `isMultiRateClosedLoop_def`,
  `isMultiRateClosedLoop_iff`, `mpcOptZSeq`, `mpcOptVSeq`, `mpcOptZNextSeq`, `multiRateUl`,
  `multiRateDelta`, `multiRateInput`, `isMultiRateClosedLoop_canonical`.
- Theorem 1 (``): `theorem_main_result_step`,
  `theorem_main_result_canonical`, `theorem_main_result`, `theorem_main_result_feasibleSet`,
  `theorem_main_result_conditionallyInvariant`.
- Non-vacuity and Section V Segway parameter regime: `theorem_main_result_nonvacuous`,
  `segway_periodic_safety_instantiation`.
-/

@[expose] public section

namespace Papers.arxiv_2103_03695

open scoped InnerProductSpace Matrix Pointwise RealInnerProductSpace

/-! ## 1. Multi-Rate Closed-Loop Realization and Canonical Policy -/

section MultiRateRealization

/-- Multi-rate closed-loop policy realization: whenever the discrete-time MPC FTOCP is feasible at
sampling instant `i * P.T`, `(zSeq i, vSeq i)` is an MPC optimizer and, on the sampling interval
`[i * P.T, (i + 1) * P.T)`, `(ulStar t, δStar t)` solves the low-level FxT-CBF QP toward the
one-step ZOH reference target `zNext` with closed-loop control `u t (x t) = ulStar t + vSeq i 0`. -/
def IsMultiRateClosedLoop {nx nu m N : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (P : MpcProblem nx nu N) (hN : 0 < N) (cPen α μ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (zSeq : ℕ → EuclideanSpace ℝ (Fin nx))
    (vSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin nu))
    (ulStar : ℝ → EuclideanSpace ℝ (Fin nu)) (δStar : ℝ → ℝ) : Prop :=
  ∀ i : ℕ,
    (∃ z0 v, IsMpcFeasible P (x ((i : ℝ) * P.T)) z0 v) →
      IsMpcOptimal P (x ((i : ℝ) * P.T)) (zSeq i) (vSeq i) ∧
      let zNext := mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (zSeq i) (vSeq i)
        ⟨1, Nat.succ_lt_succ hN⟩
      ∀ t ∈ Set.Ico ((i : ℝ) * P.T) (((i + 1 : ℕ) : ℝ) * P.T),
        IsLowLevelQPOpt plant Au bu zNext (x t) (vSeq i ⟨0, hN⟩) P.c cPen α μ
          (ulStar t) (δStar t) ∧
        u t (x t) = ulStar t + vSeq i ⟨0, hN⟩

theorem isMultiRateClosedLoop_def {nx nu m N : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (P : MpcProblem nx nu N) (hN : 0 < N) (cPen α μ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (zSeq : ℕ → EuclideanSpace ℝ (Fin nx))
    (vSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin nu))
    (ulStar : ℝ → EuclideanSpace ℝ (Fin nu)) (δStar : ℝ → ℝ) :
    IsMultiRateClosedLoop plant Au bu P hN cPen α μ u x zSeq vSeq ulStar δStar =
      (∀ i : ℕ,
        (∃ z0 v, IsMpcFeasible P (x ((i : ℝ) * P.T)) z0 v) →
          IsMpcOptimal P (x ((i : ℝ) * P.T)) (zSeq i) (vSeq i) ∧
          let zNext := mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (zSeq i) (vSeq i)
            ⟨1, Nat.succ_lt_succ hN⟩
          ∀ t ∈ Set.Ico ((i : ℝ) * P.T) (((i + 1 : ℕ) : ℝ) * P.T),
            IsLowLevelQPOpt plant Au bu zNext (x t) (vSeq i ⟨0, hN⟩) P.c cPen α μ
              (ulStar t) (δStar t) ∧
            u t (x t) = ulStar t + vSeq i ⟨0, hN⟩) := rfl

@[simp, grind =] theorem isMultiRateClosedLoop_iff {nx nu m N : ℕ}
    {plant : ControlAffinePlant nx nu} {Au : Matrix (Fin m) (Fin nu) ℝ} {bu : Fin m → ℝ}
    {P : MpcProblem nx nu N} {hN : 0 < N} {cPen α μ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)}
    {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    {zSeq : ℕ → EuclideanSpace ℝ (Fin nx)}
    {vSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin nu)}
    {ulStar : ℝ → EuclideanSpace ℝ (Fin nu)} {δStar : ℝ → ℝ} :
    IsMultiRateClosedLoop plant Au bu P hN cPen α μ u x zSeq vSeq ulStar δStar ↔
      ∀ i : ℕ,
        (∃ z0 v, IsMpcFeasible P (x ((i : ℝ) * P.T)) z0 v) →
          IsMpcOptimal P (x ((i : ℝ) * P.T)) (zSeq i) (vSeq i) ∧
          let zNext := mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (zSeq i) (vSeq i)
            ⟨1, Nat.succ_lt_succ hN⟩
          ∀ t ∈ Set.Ico ((i : ℝ) * P.T) (((i + 1 : ℕ) : ℝ) * P.T),
            IsLowLevelQPOpt plant Au bu zNext (x t) (vSeq i ⟨0, hN⟩) P.c cPen α μ
              (ulStar t) (δStar t) ∧
            u t (x t) = ulStar t + vSeq i ⟨0, hN⟩ := Iff.rfl

/-- Canonical optimal MPC initial reference state sequence sampled at `i * P.T`. -/
noncomputable def mpcOptZSeq {nx nu N : ℕ} (P : MpcProblem nx nu N)
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (i : ℕ) : EuclideanSpace ℝ (Fin nx) :=
  (optMpcPair P (x ((i : ℝ) * P.T))).1

theorem mpcOptZSeq_def {nx nu N : ℕ} (P : MpcProblem nx nu N)
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (i : ℕ) :
    mpcOptZSeq P x i = (optMpcPair P (x ((i : ℝ) * P.T))).1 := rfl

/-- Canonical optimal MPC control sequence sampled at `i * P.T`. -/
noncomputable def mpcOptVSeq {nx nu N : ℕ} (P : MpcProblem nx nu N)
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (i : ℕ) : Fin N → EuclideanSpace ℝ (Fin nu) :=
  (optMpcPair P (x ((i : ℝ) * P.T))).2

theorem mpcOptVSeq_def {nx nu N : ℕ} (P : MpcProblem nx nu N)
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (i : ℕ) :
    mpcOptVSeq P x i = (optMpcPair P (x ((i : ℝ) * P.T))).2 := rfl

/-- Canonical one-step-ahead ZOH reference target sequence `zNext (i + 1)` produced by
`optMpcPair`. -/
noncomputable def mpcOptZNextSeq {nx nu N : ℕ} (P : MpcProblem nx nu N) (hN : 0 < N)
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (j : ℕ) : EuclideanSpace ℝ (Fin nx) :=
  match j with
  | 0 => 0
  | i + 1 => mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (mpcOptZSeq P x i) (mpcOptVSeq P x i)
      ⟨1, Nat.succ_lt_succ hN⟩

theorem mpcOptZNextSeq_def {nx nu N : ℕ} (P : MpcProblem nx nu N) (hN : 0 < N)
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (j : ℕ) :
    mpcOptZNextSeq P hN x j =
      match j with
      | 0 => 0
      | i + 1 => mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (mpcOptZSeq P x i)
          (mpcOptVSeq P x i) ⟨1, Nat.succ_lt_succ hN⟩ := rfl

/-- Canonical low-level QP optimal control signal `u_l*(t)` along trajectory `x`. -/
noncomputable def multiRateUl {nx nu m N : ℕ} (P : MpcProblem nx nu N) (hN : 0 < N)
    (plant : ControlAffinePlant nx nu) (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (cPen α μ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx)) (t : ℝ) : EuclideanSpace ℝ (Fin nu) :=
  optLowLevelUl plant Au bu (mpcOptZNextSeq P hN x (⌊t / P.T⌋₊ + 1)) (x t)
    (mpcOptVSeq P x ⌊t / P.T⌋₊ ⟨0, hN⟩) P.c cPen α μ

theorem multiRateUl_def {nx nu m N : ℕ} (P : MpcProblem nx nu N) (hN : 0 < N)
    (plant : ControlAffinePlant nx nu) (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (cPen α μ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx)) (t : ℝ) :
    multiRateUl P hN plant Au bu cPen α μ x t =
      optLowLevelUl plant Au bu (mpcOptZNextSeq P hN x (⌊t / P.T⌋₊ + 1)) (x t)
        (mpcOptVSeq P x ⌊t / P.T⌋₊ ⟨0, hN⟩) P.c cPen α μ := rfl

/-- Canonical low-level QP optimal slack signal `δ*(t)` along trajectory `x`. -/
noncomputable def multiRateDelta {nx nu m N : ℕ} (P : MpcProblem nx nu N) (hN : 0 < N)
    (plant : ControlAffinePlant nx nu) (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (cPen α μ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx)) (t : ℝ) : ℝ :=
  optLowLevelDelta plant Au bu (mpcOptZNextSeq P hN x (⌊t / P.T⌋₊ + 1)) (x t)
    (mpcOptVSeq P x ⌊t / P.T⌋₊ ⟨0, hN⟩) P.c cPen α μ

theorem multiRateDelta_def {nx nu m N : ℕ} (P : MpcProblem nx nu N) (hN : 0 < N)
    (plant : ControlAffinePlant nx nu) (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (cPen α μ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx)) (t : ℝ) :
    multiRateDelta P hN plant Au bu cPen α μ x t =
      optLowLevelDelta plant Au bu (mpcOptZNextSeq P hN x (⌊t / P.T⌋₊ + 1)) (x t)
        (mpcOptVSeq P x ⌊t / P.T⌋₊ ⟨0, hN⟩) P.c cPen α μ := rfl

/-- Canonical multi-rate feedback control law `u(t, y) = u_l*(y) + u_m(⌊t / T⌋)` driven by the
sampled MPC trajectory `x`. -/
noncomputable def multiRateInput {nx nu m N : ℕ} (P : MpcProblem nx nu N) (hN : 0 < N)
    (plant : ControlAffinePlant nx nu) (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (cPen α μ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nu) :=
  optLowLevelUl plant Au bu (mpcOptZNextSeq P hN x (⌊t / P.T⌋₊ + 1)) y
    (mpcOptVSeq P x ⌊t / P.T⌋₊ ⟨0, hN⟩) P.c cPen α μ + mpcOptVSeq P x ⌊t / P.T⌋₊ ⟨0, hN⟩

theorem multiRateInput_def {nx nu m N : ℕ} (P : MpcProblem nx nu N) (hN : 0 < N)
    (plant : ControlAffinePlant nx nu) (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (cPen α μ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin nx)) :
    multiRateInput P hN plant Au bu cPen α μ x t y =
      optLowLevelUl plant Au bu (mpcOptZNextSeq P hN x (⌊t / P.T⌋₊ + 1)) y
        (mpcOptVSeq P x ⌊t / P.T⌋₊ ⟨0, hN⟩) P.c cPen α μ +
        mpcOptVSeq P x ⌊t / P.T⌋₊ ⟨0, hN⟩ := rfl

private lemma floor_div_eq_of_mem_Ico {T t : ℝ} {i : ℕ} (hT : 0 < T)
    (ht : t ∈ Set.Ico ((i : ℝ) * T) (((i + 1 : ℕ) : ℝ) * T)) :
    ⌊t / T⌋₊ = i := by
  have hdiv_nn : 0 ≤ t / T := div_nonneg (le_trans (by positivity) ht.1) hT.le
  rw [Nat.floor_eq_iff hdiv_nn]
  refine ⟨(le_div_iff₀ hT).mpr ht.1, ?_⟩
  have ht2 : t < ((i : ℝ) + 1) * T := by simpa [Nat.cast_add, Nat.cast_one] using ht.2
  exact (div_lt_iff₀ hT).mpr ht2

/-- The canonical deterministic multi-rate policy (`mpcOptZSeq`, `mpcOptVSeq`, `multiRateUl`,
`multiRateDelta`, `multiRateInput`) automatically satisfies `IsMultiRateClosedLoop` under closed
MPC constraint sets, PSD/PD weights, and boundary QP feasibility `AssumQPFeasBd`. -/
theorem isMultiRateClosedLoop_canonical {nx nu m N : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (P : MpcProblem nx nu N) (hN : 0 < N) (cPen α μ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (hT : 0 < P.T) (hc : 0 < P.c) (hμ : 1 < μ)
    (hXT : IsClosed P.XT) (hXF : IsClosed P.XF) (hUm : IsClosed P.Um)
    (hQ : P.Q.PosSemidef) (hQf : P.Qf.PosSemidef) (hR : P.R.PosDef)
    (hUm_sub : P.Um ⊆ polytopicInputSet Au bu)
    (hbd : AssumQPFeasBd plant Au bu P.Um (mpcOptZNextSeq P hN x) P.c) :
    IsMultiRateClosedLoop plant Au bu P hN cPen α μ
      (multiRateInput P hN plant Au bu cPen α μ x) x
      (mpcOptZSeq P x) (mpcOptVSeq P x)
      (multiRateUl P hN plant Au bu cPen α μ x)
      (multiRateDelta P hN plant Au bu cPen α μ x) := by
  intro i hfeas
  have hopt_mpc : IsMpcOptimal P (x ((i : ℝ) * P.T)) (mpcOptZSeq P x i) (mpcOptVSeq P x i) :=
    optMpcPair_isOptimal hXT hXF hUm hQ hQf hR hfeas
  have hum_mem : mpcOptVSeq P x i ⟨0, hN⟩ ∈ P.Um :=
    (isMpcFeasible_iff.mp hopt_mpc.feasible).2.2.1 ⟨0, hN⟩
  refine ⟨hopt_mpc, fun t ht ↦ ?_⟩
  have hfl : ⌊t / P.T⌋₊ = i := floor_div_eq_of_mem_Ico hT ht
  refine ⟨?_, ?_⟩
  · rw [multiRateUl_def, multiRateDelta_def, hfl]
    exact optLowLevelPair_isOpt plant Au bu (mpcOptZNextSeq P hN x (i + 1)) (x t)
      (mpcOptVSeq P x i ⟨0, hN⟩) (α := α) cPen hc hμ (hUm_sub hum_mem)
      (fun y hy ↦ hbd (i + 1) (Nat.succ_pos i) y hy _ hum_mem)
  · rw [multiRateInput_def, multiRateUl_def, hfl]

end MultiRateRealization

/-! ## 2. Closed-Loop Recursive Feasibility and Periodic Safety (Theorem 1) -/

section MainClosedLoopTheorem

private lemma mem_Ico_floor_interval {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) :
    t ∈ Set.Ico ((⌊t / T⌋₊ : ℝ) * T) (((⌊t / T⌋₊ + 1 : ℕ) : ℝ) * T) := by
  have hdiv_nn : 0 ≤ t / T := div_nonneg ht hT.le
  refine ⟨(le_div_iff₀ hT).mp (Nat.floor_le hdiv_nn), ?_⟩
  push_cast
  exact (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))

private lemma mpc_zNext_mem_XT_erosion {nx nu N : ℕ} {P : MpcProblem nx nu N}
    (hN : 0 < N) (hinv : AssumInvarianceRepaired P)
    {xCur z0 : EuclideanSpace ℝ (Fin nx)} {v : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hfeas : IsMpcFeasible P xCur z0 v) :
    mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) z0 v ⟨1, Nat.succ_lt_succ hN⟩ ∈
      P.XT.pontryaginDiff (Metric.closedBall 0 P.c) := by
  rw [isMpcFeasible_iff] at hfeas
  by_cases h1 : 1 < N
  · have hcast : (⟨1, Nat.succ_lt_succ hN⟩ : Fin (N + 1)) = (⟨1, h1⟩ : Fin N).castSucc := rfl
    rw [hcast]
    exact hfeas.2.1 ⟨1, h1⟩
  · have hNeq : N = 1 := by omega
    subst hNeq
    have hlast : (⟨1, Nat.succ_lt_succ hN⟩ : Fin 2) = Fin.last 1 := rfl
    rw [hlast]
    exact hinv.1.1 hfeas.2.2.2.2

private lemma mpc_feasible_point_mem_XT {nx nu N : ℕ} {P : MpcProblem nx nu N}
    (hN : 0 < N)
    {xCur z0 : EuclideanSpace ℝ (Fin nx)} {v : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hfeas : IsMpcFeasible P xCur z0 v) : xCur ∈ P.XT := by
  rw [isMpcFeasible_iff] at hfeas
  have hz0 : z0 ∈ P.XT.pontryaginDiff (Metric.closedBall 0 P.c) := by
    simpa [Fin.castSucc_zero, mpcStateSeq_zero] using hfeas.2.1 ⟨0, hN⟩
  have hdiff : xCur - z0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin nx)) P.c := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]
    simpa [Metric.mem_closedBall, dist_zero_right] using hfeas.2.2.2.1
  have hsum : z0 + (xCur - z0) = xCur := add_sub_cancel z0 xCur
  rw [← hsum]
  exact Set.pontryaginDiff_add_subset (X := P.XT) (Y := Metric.closedBall 0 P.c)
    (Set.add_mem_add hz0 hdiff)

private lemma tubeD_subset_safe_of_mem_XT_erosion {nx : ℕ}
    {XT X : Set (EuclideanSpace ℝ (Fin nx))} {c d : ℝ}
    (hc : 0 ≤ c) (hXT_sub : XT ⊆ X.pontryaginDiff (Metric.closedBall 0 d))
    {z : EuclideanSpace ℝ (Fin nx)} (hz : z ∈ XT.pontryaginDiff (Metric.closedBall 0 c)) :
    tubeD z d ⊆ X := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin nx)) ∈ Metric.closedBall 0 c := by
    simp [Metric.mem_closedBall, hc]
  have hz_XT : z ∈ XT := Set.pontryaginDiff_subset_self_of_zero_mem h0_mem hz
  have hz_X : z ∈ X.pontryaginDiff (Metric.closedBall 0 d) := hXT_sub hz_XT
  intro x hx
  rw [mem_tubeD_iff] at hx
  have hx_ball : x - z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin nx)) d := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx
  have hsum : z + (x - z) = x := add_sub_cancel z x
  rw [← hsum]
  exact Set.pontryaginDiff_add_subset (X := X) (Y := Metric.closedBall 0 d)
    (Set.add_mem_add hz_X hx_ball)

/-- Stepwise closed-loop invariance, recursive MPC feasibility and optimality, input satisfaction,
and periodic safety (`Theorem 1`, ``) along any closed-loop trajectory `x`
starting from an initially MPC-feasible state `x₀`. -/
theorem theorem_main_result_step {nx nu m N : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (P : MpcProblem nx nu N) (X : Set (EuclideanSpace ℝ (Fin nx)))
    (hN : 0 < N) (hXT_sub : P.XT ⊆ X.pontryaginDiff (Metric.closedBall 0 P.d))
    (hUm_sub : P.Um ⊆ polytopicInputSet Au bu)
    (cPen α μ k : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (zSeq : ℕ → EuclideanSpace ℝ (Fin nx))
    (vSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin nu))
    (ulStar : ℝ → EuclideanSpace ℝ (Fin nu)) (δStar : ℝ → ℝ)
    (hbd : AssumQPFeasBd plant Au bu P.Um
      (fun j ↦ match j with
        | 0 => 0
        | i + 1 => mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (zSeq i) (vSeq i)
            ⟨1, Nat.succ_lt_succ hN⟩) P.c)
    (hLow : AssumLowLevelRepaired P.T P.c P.d α μ k ulStar δStar)
    (hinv : AssumInvarianceRepaired P)
    {x₀ : EuclideanSpace ℝ (Fin nx)}
    {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    (hfeas0 : ∃ z0 v, IsMpcFeasible P x₀ z0 v)
    (hsol : IsClosedLoopSol (closedLoopField plant u) x₀ x)
    (hmr : IsMultiRateClosedLoop plant Au bu P hN cPen α μ u x zSeq vSeq ulStar δStar) :
    (∀ i : ℕ, IsMpcOptimal P (x ((i : ℝ) * P.T)) (zSeq i) (vSeq i)) ∧
    (∀ i : ℕ, ∀ t ∈ Set.Icc ((i : ℝ) * P.T) (((i + 1 : ℕ) : ℝ) * P.T),
      x t ∈ tubeD (mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (zSeq i) (vSeq i)
        ⟨1, Nat.succ_lt_succ hN⟩) P.d) ∧
    (∀ i : ℕ, x (((i + 1 : ℕ) : ℝ) * P.T) ∈
      tubeC (mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (zSeq i) (vSeq i)
        ⟨1, Nat.succ_lt_succ hN⟩) P.c) ∧
    (∀ t, 0 ≤ t → u t (x t) ∈ polytopicInputSet Au bu) ∧
    (∀ i : ℕ, x ((i : ℝ) * P.T) ∈ P.XT) ∧
    (∀ t, 0 ≤ t → x t ∈ X) := by
  have ⟨hT, hc, _hcd, hμ, _hk₀, _hk₁, _hα, _hα_lb, _hv_le, _hInt⟩ := hLow
  let Abar := zohA P.A P.T
  let Bbar := zohB P.A P.B P.T
  let zNextSeq : ℕ → EuclideanSpace ℝ (Fin nx) := fun j ↦ match j with
    | 0 => 0
    | i + 1 => mpcStateSeq Abar Bbar (zSeq i) (vSeq i) ⟨1, Nat.succ_lt_succ hN⟩
  let umSeq : ℕ → EuclideanSpace ℝ (Fin nu) := fun j ↦ match j with
    | 0 => 0
    | i + 1 => vSeq i ⟨0, hN⟩
  have hStepAt : ∀ i : ℕ, (∃ z0 v, IsMpcFeasible P (x ((i : ℝ) * P.T)) z0 v) →
      IsMpcOptimal P (x ((i : ℝ) * P.T)) (zSeq i) (vSeq i) ∧
      (∀ t ∈ Set.Icc ((i : ℝ) * P.T) (((i + 1 : ℕ) : ℝ) * P.T),
        x t ∈ tubeD (zNextSeq (i + 1)) P.d) ∧
      x (((i + 1 : ℕ) : ℝ) * P.T) ∈ tubeC (zNextSeq (i + 1)) P.c := by
    intro i hfeas_ex
    obtain ⟨hopt_i, hlow_i⟩ := hmr i hfeas_ex
    have hfeas_i : IsMpcFeasible P (x ((i : ℝ) * P.T)) (zSeq i) (vSeq i) := hopt_i.feasible
    have hx_in_D : x ((i : ℝ) * P.T) ∈ tubeD (zNextSeq (i + 1)) P.d :=
      lemma_mpc_feasibility_implications hN hfeas_i rfl
    have ha_eq : (((i + 1 : ℕ) : ℝ) - 1) * P.T = (i : ℝ) * P.T := by push_cast; ring
    have hb_eq : ((i + 1 : ℕ) : ℝ) * P.T = (((i + 1 : ℕ) : ℝ) * P.T) := rfl
    have hIntSol : IsIntervalSol
        (closedLoopField plant (fun t _ ↦ ulStar t + umSeq (i + 1)))
        ((((i + 1 : ℕ) : ℝ) - 1) * P.T) (((i + 1 : ℕ) : ℝ) * P.T)
        (x ((((i + 1 : ℕ) : ℝ) - 1) * P.T)) x := by
      rw [ha_eq, hb_eq]
      refine ⟨rfl, (hsol.isIntervalSol (by positivity)).2.1, fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
      have hd := hsol.hasDerivWithinAt ht0
      have hu_eq : u t (x t) = ulStar t + umSeq (i + 1) := (hlow_i t ht).2
      simpa [closedLoopField_def, hu_eq, umSeq] using hd
    have hum_i : umSeq (i + 1) ∈ P.Um := (isMpcFeasible_iff.mp hfeas_i).2.2.1 ⟨0, hN⟩
    have hAgree : ∀ t ∈ Set.Ico ((((i + 1 : ℕ) : ℝ) - 1) * P.T) (((i + 1 : ℕ) : ℝ) * P.T),
        ulStar t = optLowLevelUl plant Au bu (zNextSeq (i + 1)) (x t)
            (umSeq (i + 1)) P.c cPen α μ ∧
          δStar t = optLowLevelDelta plant Au bu (zNextSeq (i + 1)) (x t)
            (umSeq (i + 1)) P.c cPen α μ := by
      intro t ht
      rw [ha_eq, hb_eq] at ht
      have hopt := (hlow_i t ht).1
      obtain ⟨_, _, huniq⟩ := lowLevelQP_existsUnique_pair plant Au bu
        (zNextSeq (i + 1)) (umSeq (i + 1)) (α := α) cPen hc hμ (hUm_sub hum_i)
        (fun y hy ↦ hbd (i + 1) (Nat.succ_pos i) y hy (umSeq (i + 1)) hum_i) (x t)
      have hopt_canon := optLowLevelPair_isOpt plant Au bu
        (zNextSeq (i + 1)) (x t) (umSeq (i + 1)) (α := α) cPen hc hμ (hUm_sub hum_i)
        (fun y hy ↦ hbd (i + 1) (Nat.succ_pos i) y hy (umSeq (i + 1)) hum_i)
      have heq1 := huniq (ulStar t, δStar t) hopt
      have heq2 := huniq
        (optLowLevelUl plant Au bu (zNextSeq (i + 1)) (x t) (umSeq (i + 1)) P.c cPen α μ,
         optLowLevelDelta plant Au bu (zNextSeq (i + 1)) (x t)
           (umSeq (i + 1)) P.c cPen α μ) hopt_canon
      exact ⟨congrArg Prod.fst (heq1.trans heq2.symm),
        congrArg Prod.snd (heq1.trans heq2.symm)⟩
    have hDoA := lemma_doa_rM_of_assumLowLevelRepaired plant Au bu P.Um P.T P.c P.d cPen α μ k
      zNextSeq umSeq ulStar δStar (i + 1) (Nat.succ_pos i)
      (x ((((i + 1 : ℕ) : ℝ) - 1) * P.T)) x
      hLow hum_i hUm_sub hbd (ha_eq ▸ hx_in_D) hIntSol hAgree
    rw [ha_eq, hb_eq] at hDoA
    exact ⟨hopt_i, hDoA.1, hDoA.2.1⟩
  have hStep : ∀ i : ℕ,
      IsMpcOptimal P (x ((i : ℝ) * P.T)) (zSeq i) (vSeq i) ∧
      (∀ t ∈ Set.Icc ((i : ℝ) * P.T) (((i + 1 : ℕ) : ℝ) * P.T),
        x t ∈ tubeD (zNextSeq (i + 1)) P.d) ∧
      x (((i + 1 : ℕ) : ℝ) * P.T) ∈ tubeC (zNextSeq (i + 1)) P.c := by
    intro i
    induction i with
    | zero =>
      have hfeas0_ex : ∃ z0 v, IsMpcFeasible P (x ((0 : ℕ) * P.T)) z0 v := by
        simpa [hsol.apply_zero] using hfeas0
      exact hStepAt 0 hfeas0_ex
    | succ i ih =>
      obtain ⟨hopt_i, _, hx_in_C⟩ := ih
      have hfeas_succ_ex : ∃ z0 v, IsMpcFeasible P (x (((i + 1 : ℕ) : ℝ) * P.T)) z0 v :=
        ⟨zNextSeq (i + 1), _, mpc_shifted_feasible hN hinv hopt_i.feasible hx_in_C⟩
      exact hStepAt (i + 1) hfeas_succ_ex
  refine ⟨fun i ↦ (hStep i).1, fun i t ht ↦ (hStep i).2.1 t ht, fun i ↦ (hStep i).2.2,
    fun t ht ↦ ?_, fun i ↦ mpc_feasible_point_mem_XT hN (hStep i).1.feasible, fun t ht ↦ ?_⟩
  · let i : ℕ := ⌊t / P.T⌋₊
    have ht_mem : t ∈ Set.Ico ((i : ℝ) * P.T) (((i + 1 : ℕ) : ℝ) * P.T) :=
      mem_Ico_floor_interval hT ht
    have hfeas_i : ∃ z0 v, IsMpcFeasible P (x ((i : ℝ) * P.T)) z0 v :=
      ⟨zSeq i, vSeq i, (hStep i).1.feasible⟩
    have hopt := ((hmr i hfeas_i).2 t ht_mem).1
    have hu_eq : u t (x t) = ulStar t + vSeq i ⟨0, hN⟩ := ((hmr i hfeas_i).2 t ht_mem).2
    rw [hu_eq]
    exact (isLowLevelQPFeasible_iff.mp hopt.feasible).1
  · let i : ℕ := ⌊t / P.T⌋₊
    have ht_mem : t ∈ Set.Ico ((i : ℝ) * P.T) (((i + 1 : ℕ) : ℝ) * P.T) :=
      mem_Ico_floor_interval hT ht
    have hx_D : x t ∈ tubeD (zNextSeq (i + 1)) P.d :=
      (hStep i).2.1 t ⟨ht_mem.1, ht_mem.2.le⟩
    have hz_erosion := mpc_zNext_mem_XT_erosion hN hinv (hStep i).1.feasible
    exact tubeD_subset_safe_of_mem_XT_erosion hc.le hXT_sub hz_erosion hx_D

/-- Canonical-policy form of `Theorem 1` (``): eliminates any external
`IsMultiRateClosedLoop` realization hypothesis by instantiating the deterministic optimal MPC and
low-level QP policies (`mpcOptZSeq`, `mpcOptVSeq`, `multiRateInput`). -/
theorem theorem_main_result_canonical {nx nu m N : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (P : MpcProblem nx nu N) (X : Set (EuclideanSpace ℝ (Fin nx)))
    (hN : 0 < N) (hXT_sub : P.XT ⊆ X.pontryaginDiff (Metric.closedBall 0 P.d))
    (hUm_sub : P.Um ⊆ polytopicInputSet Au bu)
    (hXT_closed : IsClosed P.XT) (hXF_closed : IsClosed P.XF) (hUm_closed : IsClosed P.Um)
    (hQ : P.Q.PosSemidef) (hQf : P.Qf.PosSemidef) (hR : P.R.PosDef)
    (cPen α μ k : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin nx)}
    {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    (hbd : AssumQPFeasBd plant Au bu P.Um (mpcOptZNextSeq P hN x) P.c)
    (hLow : AssumLowLevelRepaired P.T P.c P.d α μ k
      (multiRateUl P hN plant Au bu cPen α μ x)
      (multiRateDelta P hN plant Au bu cPen α μ x))
    (hinv : AssumInvarianceRepaired P)
    (hfeas0 : ∃ z0 v, IsMpcFeasible P x₀ z0 v)
    (hsol : IsClosedLoopSol
      (closedLoopField plant (multiRateInput P hN plant Au bu cPen α μ x)) x₀ x) :
    (∀ i : ℕ, IsMpcOptimal P (x ((i : ℝ) * P.T)) (mpcOptZSeq P x i) (mpcOptVSeq P x i)) ∧
    (∀ i : ℕ, ∀ t ∈ Set.Icc ((i : ℝ) * P.T) (((i + 1 : ℕ) : ℝ) * P.T),
      x t ∈ tubeD (mpcOptZNextSeq P hN x (i + 1)) P.d) ∧
    (∀ i : ℕ, x (((i + 1 : ℕ) : ℝ) * P.T) ∈ tubeC (mpcOptZNextSeq P hN x (i + 1)) P.c) ∧
    (∀ t, 0 ≤ t → multiRateInput P hN plant Au bu cPen α μ x t (x t) ∈ polytopicInputSet Au bu) ∧
    (∀ i : ℕ, x ((i : ℝ) * P.T) ∈ P.XT) ∧
    (∀ t, 0 ≤ t → x t ∈ X) := by
  have ⟨hT, hc, _, hμ, _, _, _, _, _, _⟩ := hLow
  have hmr := isMultiRateClosedLoop_canonical plant Au bu P hN cPen α μ x
    hT hc hμ hXT_closed hXF_closed hUm_closed hQ hQf hR hUm_sub hbd
  exact theorem_main_result_step plant Au bu P X hN hXT_sub hUm_sub cPen α μ k
    (multiRateInput P hN plant Au bu cPen α μ x)
    (mpcOptZSeq P x) (mpcOptVSeq P x)
    (multiRateUl P hN plant Au bu cPen α μ x)
    (multiRateDelta P hN plant Au bu cPen α μ x)
    hbd hLow hinv hfeas0 hsol hmr

/-- **Theorem 1 (``)**: Under `AssumQPFeasBd`, `AssumLowLevelRepaired`,
`AssumInvarianceRepaired`, and initial MPC feasibility for every `x₀ ∈ P.XT`, the closed-loop
multi-rate system satisfies `IsPeriodicallySafe (closedLoopField plant u) P.XT X P.T`. -/
theorem theorem_main_result {nx nu m N : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (P : MpcProblem nx nu N) (X : Set (EuclideanSpace ℝ (Fin nx)))
    (hN : 0 < N) (hT : 0 < P.T) (hc : 0 < P.c) (hcd : P.c < P.d)
    (hXT_sub : P.XT ⊆ X.pontryaginDiff (Metric.closedBall 0 P.d))
    (hUm_sub : P.Um ⊆ polytopicInputSet Au bu)
    (cPen α μ k : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (hinv : AssumInvarianceRepaired P)
    (hinit : ∀ x₀ ∈ P.XT, ∃ z0 v, IsMpcFeasible P x₀ z0 v)
    (hreal : ∀ x₀ ∈ P.XT, ∀ x, IsClosedLoopSol (closedLoopField plant u) x₀ x →
      ∃ zSeq vSeq ulStar δStar,
        AssumQPFeasBd plant Au bu P.Um
          (fun j ↦ match j with
            | 0 => 0
            | i + 1 => mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (zSeq i) (vSeq i)
                ⟨1, Nat.succ_lt_succ hN⟩) P.c ∧
        AssumLowLevelRepaired P.T P.c P.d α μ k ulStar δStar ∧
        IsMultiRateClosedLoop plant Au bu P hN cPen α μ u x zSeq vSeq ulStar δStar) :
    IsPeriodicallySafe (closedLoopField plant u) P.XT X P.T := by
  have hd_nn : 0 ≤ P.d := (hc.trans hcd).le
  have h0_mem : (0 : EuclideanSpace ℝ (Fin nx)) ∈ Metric.closedBall 0 P.d := by
    simp [Metric.mem_closedBall, hd_nn]
  refine ⟨fun x₀ hx₀ ↦ Set.pontryaginDiff_subset_self_of_zero_mem h0_mem (hXT_sub hx₀),
    hT, fun x₀ hx₀ x hx ↦ ?_⟩
  obtain ⟨zSeq, vSeq, ulStar, δStar, hbd, hLow_x, hmr⟩ := hreal x₀ hx₀ x hx
  have hstep := theorem_main_result_step plant Au bu P X hN hXT_sub hUm_sub cPen α μ k u
    zSeq vSeq ulStar δStar hbd hLow_x hinv (hinit x₀ hx₀) hx hmr
  exact ⟨fun i _ ↦ hstep.2.2.2.2.1 i, hstep.2.2.2.2.2⟩

/-- Feasible-set variant of `Theorem 1`: establishes `IsPeriodicallySafe` directly on the MPC
feasible set `{x₀ | ∃ z0 v, IsMpcFeasible P x₀ z0 v}` without assuming feasibility on all of
`P.XT`. -/
theorem theorem_main_result_feasibleSet {nx nu m N : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (P : MpcProblem nx nu N) (X : Set (EuclideanSpace ℝ (Fin nx)))
    (hN : 0 < N) (hT : 0 < P.T) (hc : 0 < P.c) (hcd : P.c < P.d)
    (hXT_sub : P.XT ⊆ X.pontryaginDiff (Metric.closedBall 0 P.d))
    (hUm_sub : P.Um ⊆ polytopicInputSet Au bu)
    (cPen α μ k : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (hinv : AssumInvarianceRepaired P)
    (hreal : ∀ x₀ ∈ {x₀ | ∃ z0 v, IsMpcFeasible P x₀ z0 v},
      ∀ x, IsClosedLoopSol (closedLoopField plant u) x₀ x →
        ∃ zSeq vSeq ulStar δStar,
          AssumQPFeasBd plant Au bu P.Um
            (fun j ↦ match j with
              | 0 => 0
              | i + 1 => mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (zSeq i) (vSeq i)
                  ⟨1, Nat.succ_lt_succ hN⟩) P.c ∧
          AssumLowLevelRepaired P.T P.c P.d α μ k ulStar δStar ∧
          IsMultiRateClosedLoop plant Au bu P hN cPen α μ u x zSeq vSeq ulStar δStar) :
    IsPeriodicallySafe (closedLoopField plant u) {x₀ | ∃ z0 v, IsMpcFeasible P x₀ z0 v} X P.T := by
  have hd_nn : 0 ≤ P.d := (hc.trans hcd).le
  have h0_mem : (0 : EuclideanSpace ℝ (Fin nx)) ∈ Metric.closedBall 0 P.d := by
    simp [Metric.mem_closedBall, hd_nn]
  refine ⟨fun x₀ hx₀ ↦ ?_, hT, fun x₀ hx₀ x hx ↦ ?_⟩
  · obtain ⟨_, _, hfeas⟩ := hx₀
    exact Set.pontryaginDiff_subset_self_of_zero_mem h0_mem
      (hXT_sub (mpc_feasible_point_mem_XT hN hfeas))
  · obtain ⟨zSeq, vSeq, ulStar, δStar, hbd, hLow_x, hmr⟩ := hreal x₀ hx₀ x hx
    have hstep := theorem_main_result_step plant Au bu P X hN hXT_sub hUm_sub cPen α μ k u
      zSeq vSeq ulStar δStar hbd hLow_x hinv hx₀ hx hmr
    exact ⟨fun i _ ↦ ⟨zSeq i, vSeq i, (hstep.1 i).feasible⟩, hstep.2.2.2.2.2⟩

/-- Corollary of Theorem 1: under the same hypotheses, the safe set `X` is conditionally
flow-invariant from `P.XT`. -/
theorem theorem_main_result_conditionallyInvariant {nx nu m N : ℕ}
    (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (P : MpcProblem nx nu N) (X : Set (EuclideanSpace ℝ (Fin nx)))
    (hN : 0 < N) (hT : 0 < P.T) (hc : 0 < P.c) (hcd : P.c < P.d)
    (hXT_sub : P.XT ⊆ X.pontryaginDiff (Metric.closedBall 0 P.d))
    (hUm_sub : P.Um ⊆ polytopicInputSet Au bu)
    (cPen α μ k : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (hinv : AssumInvarianceRepaired P)
    (hinit : ∀ x₀ ∈ P.XT, ∃ z0 v, IsMpcFeasible P x₀ z0 v)
    (hreal : ∀ x₀ ∈ P.XT, ∀ x, IsClosedLoopSol (closedLoopField plant u) x₀ x →
      ∃ zSeq vSeq ulStar δStar,
        AssumQPFeasBd plant Au bu P.Um
          (fun j ↦ match j with
            | 0 => 0
            | i + 1 => mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (zSeq i) (vSeq i)
                ⟨1, Nat.succ_lt_succ hN⟩) P.c ∧
        AssumLowLevelRepaired P.T P.c P.d α μ k ulStar δStar ∧
        IsMultiRateClosedLoop plant Au bu P hN cPen α μ u x zSeq vSeq ulStar δStar) :
    IsConditionallyInvariant (closedLoopField plant u) P.XT X :=
  (theorem_main_result plant Au bu P X hN hT hc hcd hXT_sub hUm_sub cPen α μ k u hinv hinit
    hreal).isConditionallyInvariant

end MainClosedLoopTheorem

/-! ## 3. Non-Degenerate Witness and Section V Segway Instantiation -/

section NonvacuousAndSegway

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private lemma le_of_rightDeriv_neg {g : ℝ → ℝ} {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (hcont : ContinuousOn g (Set.Icc 0 t))
    (hderiv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt g (-ε) (Set.Ici s) s)
    (hg0 : g 0 ≤ 0) : g t ≤ 0 := by
  by_contra hpos
  push Not at hpos
  let S : Set ℝ := {s ∈ Set.Icc 0 t | g s ≤ 0}
  have hS_closed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, hg0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  have hgt : ∀ s ∈ Set.Ioc tstar t, 0 < g s := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩)
  have hge : 0 ≤ g tstar := by
    have hc : ContinuousWithinAt g (Set.Ioc tstar t) tstar :=
      (hcont tstar hmem.1).mono fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
    have hne : (nhdsWithin tstar (Set.Ioc tstar t)).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt s hs).le)
  have hd := hderiv tstar ⟨hmem.1.1, hlt⟩
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hIoi : Set.Ici tstar \ {tstar} = Set.Ioi tstar := by ext s; simp
  rw [hIoi] at hd
  have hev0 : ∀ᶠ s in nhdsWithin tstar (Set.Ioi tstar), slope g tstar s < 0 :=
    hd (Iio_mem_nhds (neg_lt_zero.mpr hε))
  have hle_nhds : nhdsWithin tstar (Set.Ioc tstar t) ≤ nhdsWithin tstar (Set.Ioi tstar) :=
    nhdsWithin_mono tstar fun _ hs ↦ hs.1
  have hev : ∀ᶠ s in nhdsWithin tstar (Set.Ioc tstar t), slope g tstar s < 0 :=
    hev0.filter_mono hle_nhds
  have hne : (nhdsWithin tstar (Set.Ioc tstar t)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
  obtain ⟨s, hs_neg, hs_ioc⟩ := (hev.and self_mem_nhdsWithin).exists
  have hgs : g s < g tstar := by
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hs_ioc.1), zero_mul] at hs_neg
    linarith
  linarith [hgt s hs_ioc, hmem.2]

private lemma le_of_rightDeriv_zero {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn g (Set.Icc 0 t))
    (hderiv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt g 0 (Set.Ici s) s) :
    g t ≤ g 0 := by
  by_contra hlt
  push Not at hlt
  have ht_pos : 0 < t := lt_of_le_of_ne ht (fun h ↦ by subst h; linarith)
  let ε : ℝ := (g t - g 0) / (2 * t)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hle0 : g t - g 0 - ε * t ≤ 0 := le_of_rightDeriv_neg (g := fun s ↦ g s - g 0 - ε * s)
    ht hε ((hcont.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ (((hderiv s hs).sub_const (g 0)).sub
      ((hasDerivWithinAt_id s (Set.Ici s)).const_mul ε)).congr_deriv (by ring))
    (by simp)
  have hval : g t - g 0 - ε * t = (g t - g 0) / 2 := by dsimp [ε]; field_simp [ht_pos.ne']; ring
  linarith

private lemma eq_zero_of_rightDeriv_zero {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn g (Set.Icc 0 t))
    (hderiv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt g 0 (Set.Ici s) s) :
    g t = g 0 :=
  le_antisymm (le_of_rightDeriv_zero ht hcont hderiv) <| by
    have hneg := le_of_rightDeriv_zero ht hcont.neg
      (fun s hs ↦ (hderiv s hs).neg.congr_deriv (by ring))
    simp only [Pi.neg_apply] at hneg
    linarith

private lemma exp_neg_sol_unique {x₀ : E2} {x : ℝ → E2}
    (hx0 : x 0 = x₀) (hcont : ContinuousOn x (Set.Ici 0))
    (hderiv : ∀ t, 0 ≤ t → HasDerivWithinAt x ((-1 : ℝ) • x t) (Set.Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = Real.exp (-t) • x₀ := by
  have hprod : Real.exp t • x t = x₀ := by
    ext j
    let gj : ℝ → ℝ := fun s ↦ Real.exp s * x s j
    have hj_cont : ContinuousOn (fun s ↦ x s j) (Set.Icc 0 t) :=
      ((continuous_apply j).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp_continuousOn
        (hcont.mono fun _ hs ↦ hs.1)
    have hgj_cont : ContinuousOn gj (Set.Icc 0 t) :=
      Real.continuous_exp.continuousOn.mul hj_cont
    have hgj_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt gj 0 (Set.Ici s) s := by
      intro s hs
      let coordL : E2 →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
      have hxj : HasDerivWithinAt (fun r ↦ x r j) (-(x s j)) (Set.Ici s) s :=
        (coordL.hasFDerivAt.comp_hasDerivWithinAt s (hderiv s hs.1)).congr_deriv (by simp [coordL])
      have hm := (Real.hasDerivAt_exp s).hasDerivWithinAt.mul hxj
      exact hm.congr_deriv (by ring)
    have heq := eq_zero_of_rightDeriv_zero ht hgj_cont hgj_deriv
    simpa [gj, hx0] using heq
  calc x t = Real.exp (-t) • (Real.exp t • x t) := by
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (-t) • x₀ := by rw [hprod]

open scoped Matrix.Norms.L2Operator in
private lemma locallyLipschitz_witness_inputMat :
    LocallyLipschitz (fun y : E2 ↦ max 0 (‖y‖ ^ 2 - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro y₀
  let L : NNReal := ⟨2 * (‖y₀‖ + 1) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖, by positivity⟩
  refine ⟨L, Metric.ball y₀ 1, Metric.ball_mem_nhds y₀ zero_lt_one, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  have ha_le : ‖a‖ ≤ ‖y₀‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at ha
    have htri := norm_add_le (a - y₀) y₀
    rw [sub_add_cancel] at htri
    linarith
  have hb_le : ‖b‖ ≤ ‖y₀‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hb
    have htri := norm_add_le (b - y₀) y₀
    rw [sub_add_cancel] at htri
    linarith
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, dist_eq_norm]
  have hmax : |max (0 : ℝ) (‖a‖ ^ 2 - 1) - max 0 (‖b‖ ^ 2 - 1)| ≤ |‖a‖ ^ 2 - ‖b‖ ^ 2| := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    convert abs_max_sub_max_le_abs (‖a‖ ^ 2 - 1) (‖b‖ ^ 2 - 1) (0 : ℝ) using 2
    ring
  have hsq : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * (‖y₀‖ + 1) * ‖a - b‖ := by
    have hfac : |‖a‖ ^ 2 - ‖b‖ ^ 2| = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
      rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
    rw [hfac]
    have hrev : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
    have hsum : ‖a‖ + ‖b‖ ≤ 2 * (‖y₀‖ + 1) := by linarith
    exact (mul_le_mul hrev hsum (by positivity) (by positivity)).trans_eq (mul_comm _ _)
  have hM_nn : 0 ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := norm_nonneg _
  calc |max (0 : ℝ) (‖a‖ ^ 2 - 1) - max 0 (‖b‖ ^ 2 - 1)| * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖
      ≤ (2 * (‖y₀‖ + 1) * ‖a - b‖) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ :=
        mul_le_mul_of_nonneg_right (hmax.trans hsq) hM_nn
    _ = (L : ℝ) * ‖a - b‖ := by
        change _ = (2 * (‖y₀‖ + 1) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖) * ‖a - b‖
        ring

private lemma witness_qpObj_eq {cPen : ℝ} (ul : E2) (δ : ℝ) :
    Optimization.qpObj (1 : Matrix (Sum (Fin 2) Unit) (Sum (Fin 2) Unit) ℝ)
      (lowLevelQPGrad cPen) (qpVarPack ul δ) =
      cPen * δ + (1 / 2 : ℝ) * (‖ul‖ ^ 2 + δ ^ 2) := by
  rw [Optimization.qpObj_def, Matrix.one_mulVec]
  have hlin : lowLevelQPGrad (nu := 2) cPen ⬝ᵥ qpVarPack ul δ = cPen * δ := by
    simp [dotProduct, Fintype.sum_sum_type, lowLevelQPGrad_def, qpVarPack_def]
  have hquad : qpVarPack ul δ ⬝ᵥ qpVarPack ul δ = ‖ul‖ ^ 2 + δ ^ 2 := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, qpVarPack_def, Sum.elim_inl,
      Sum.elim_inr]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [sq]
  rw [hlin, hquad]

/-- Unconditional non-degenerate joint-hypothesis witness instantiating `theorem_main_result` on a
2D nonlinear control-affine plant (`plant.drift ≠ 0`, `plant.inputMat ≠ 0`), explicitly exposing
all joint hypotheses together with a non-constant trajectory `x t = Real.exp (-t) • x₀` from
`x₀ = ![1/4, 0] ∈ P.XT`. -/
theorem theorem_main_result_nonvacuous :
    ∃ (plant : ControlAffinePlant 2 2) (Au : Matrix (Fin 4) (Fin 2) ℝ) (bu : Fin 4 → ℝ)
      (P : MpcProblem 2 2 1) (X : Set (EuclideanSpace ℝ (Fin 2)))
      (cPen α μ k : ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      plant.drift ≠ 0 ∧ plant.inputMat ≠ 0 ∧
      P.T = 1 ∧ P.c = 1 / 2 ∧ P.d = 1 ∧
      cPen = P.c ∧ 0 < cPen ∧
      P.XT ⊆ X.pontryaginDiff (Metric.closedBall 0 P.d) ∧
      P.Um ⊆ polytopicInputSet Au bu ∧
      AssumInvarianceRepaired P ∧
      (∀ y ∈ P.XT, ∃ z0 v, IsMpcFeasible P y z0 v) ∧
      (∀ y₀ ∈ P.XT, ∀ y, IsClosedLoopSol (closedLoopField plant u) y₀ y →
        ∃ zSeq vSeq ulStar δStar,
          AssumQPFeasBd plant Au bu P.Um
            (fun j ↦ match j with
              | 0 => 0
              | i + 1 => mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (zSeq i) (vSeq i)
                  ⟨1, Nat.succ_lt_succ Nat.one_pos⟩) P.c ∧
          AssumLowLevelRepaired P.T P.c P.d α μ k ulStar δStar ∧
          IsMultiRateClosedLoop plant Au bu P Nat.one_pos cPen α μ u y zSeq vSeq ulStar δStar) ∧
      IsPeriodicallySafe (closedLoopField plant u) P.XT X P.T ∧
      (∀ t, 0 ≤ t → u t (x t) ∈ polytopicInputSet Au bu) ∧
      x₀ ∈ P.XT ∧ x₀ ≠ 0 ∧ IsClosedLoopSol (closedLoopField plant u) x₀ x ∧ x 1 ≠ x₀ := by
  let plant : ControlAffinePlant 2 2 :=
    { drift := fun y ↦ (-1 : ℝ) • y
      inputMat := fun y ↦ max 0 (‖y‖ ^ 2 - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      drift_locLip := by
        have hlip : LipschitzWith 1 (fun y : E2 ↦ (-1 : ℝ) • y) := by
          rw [lipschitzWith_iff_dist_le_mul]
          intro a b
          rw [dist_eq_norm, dist_eq_norm,
            show (-1 : ℝ) • a - (-1 : ℝ) • b = -(a - b) by simp [sub_eq_add_neg]; abel, norm_neg]
          simp
        exact hlip.locallyLipschitz
      inputMat_locLip := locallyLipschitz_witness_inputMat
      drift_zero := by simp
      inputMat_zero := by norm_num }
  let Au : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
  let bu : Fin 4 → ℝ := ![2, 2, 2, 2]
  let P : MpcProblem 2 2 1 :=
    { A := 0, B := 1, T := 1, c := 1 / 2, d := 1
      Q := 1, Qf := 1, R := 1
      XT := Metric.closedBall 0 (1 / 2), XF := {0}, Um := Metric.closedBall 0 1 }
  let X : Set E2 := Metric.closedBall 0 (3 / 2)
  let u : ℝ → E2 → E2 := fun _ _ ↦ 0
  let cPen : ℝ := 1 / 2
  let α : ℝ := 6
  let μ : ℝ := 2
  let k : ℝ := 3 / 4
  have hXT_sub : P.XT ⊆ X.pontryaginDiff (Metric.closedBall 0 P.d) := by
    intro z hz y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hz hy ⊢
    calc ‖z + y‖ ≤ ‖z‖ + ‖y‖ := norm_add_le z y
      _ ≤ 3 / 2 := by dsimp [P] at hz hy; linarith
  have hUm_sub : P.Um ⊆ polytopicInputSet Au bu := by
    intro v hv j
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hv0 : |v 0| ≤ 1 := (PiLp.norm_apply_le v 0).trans hv
    have hv1 : |v 1| ≤ 1 := (PiLp.norm_apply_le v 1).trans hv
    rw [abs_le] at hv0 hv1
    fin_cases j <;> simp [Au, bu, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  have h0_mem_poly : (0 : E2) ∈ polytopicInputSet Au bu :=
    hUm_sub (by simp [P, Metric.mem_closedBall])
  have h0_erosion : (0 : E2) ∈ P.XT.pontryaginDiff (Metric.closedBall 0 P.c) := by
    intro y hy; simpa [P] using hy
  have hinv : AssumInvarianceRepaired P := by
    refine ⟨⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩, fun z hz ↦ ?_, by simp [P, Metric.mem_closedBall]⟩
    · dsimp [P] at hz ⊢; rw [Set.mem_singleton_iff] at hz; subst hz; exact h0_erosion
    · dsimp [P] at hz ⊢; rw [Set.mem_singleton_iff] at hz; subst hz; simp [Matrix.mulVec_zero]
    · dsimp [P] at hz ⊢; rw [Set.mem_singleton_iff] at hz; subst hz
      simp [Matrix.mulVec_zero]; norm_num
  have hdot_nn : ∀ w : Fin 2 → ℝ, 0 ≤ w ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w) := fun w ↦ by
    simp only [Matrix.one_mulVec, dotProduct]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hmpc_opt : ∀ y ∈ P.XT, IsMpcOptimal P y 0 (fun _ ↦ 0) := by
    intro y hy
    have hz_zero : ∀ j : Fin 2,
        mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) 0 (fun _ ↦ 0) j = 0 := by
      intro j; fin_cases j <;> dsimp
      · exact mpcStateSeq_zero _ _ _ _
      · rw [show (1 : Fin 2) = Fin.succ 0 by decide, mpcStateSeq_succ, Fin.castSucc_zero,
          mpcStateSeq_zero]
        simp [Matrix.mulVec_zero]
    refine ⟨?_, fun z0' v' _ ↦ ?_⟩
    · rw [isMpcFeasible_iff]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun _ ↦ by simp [P, Metric.mem_closedBall], ?_, ?_⟩
      · rw [hz_zero j.succ, hz_zero j.castSucc]; simp [P]; norm_num
      · rw [hz_zero j.castSucc]; exact h0_erosion
      · rw [Metric.mem_closedBall, dist_zero_right, zero_sub, norm_neg]
        simpa [P, Metric.mem_closedBall, dist_zero_right] using hy
      · rw [hz_zero (Fin.last 1)]; simp [P]
    · have hcost0 : mpcCost P 0 (fun _ ↦ 0) = 0 := by
        rw [mpcCost_def]; simp [hz_zero, Matrix.mulVec_zero]
      rw [hcost0, mpcCost_def]
      exact add_nonneg
        (Finset.sum_nonneg fun j _ ↦ add_nonneg (hdot_nn _) (hdot_nn _)) (hdot_nn _)
  have hinit : ∀ y ∈ P.XT, ∃ z0 v, IsMpcFeasible P y z0 v :=
    fun y hy ↦ ⟨0, fun _ ↦ 0, (hmpc_opt y hy).feasible⟩
  have hinput_zero : ∀ y : E2, ‖y‖ ≤ 1 / 2 → plant.inputMat y = 0 := by
    intro y hy
    have hsq : ‖y‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg y]
    simp [plant, max_eq_left hsq]
  have hlie_drift : ∀ y : E2, lieDerivDrift plant 0 y = ‖y‖ ^ 2 := by
    intro y; rw [lieDerivDrift_def, sub_zero]; simp [plant]
  have hbd_zero : AssumQPFeasBd plant Au bu P.Um (fun _ ↦ (0 : E2)) P.c := by
    intro _ _ y hy um hum
    rw [Metric.mem_sphere, dist_zero_right] at hy
    refine ⟨0, by simpa using hUm_sub hum, ?_⟩
    rw [hlie_drift y, hinput_zero y (by dsimp [P] at hy; linarith), gMulVec_zero_mat,
      inner_zero_right, neg_zero, add_zero]
    positivity
  have hreal : ∀ y₀ ∈ P.XT, ∀ y, IsClosedLoopSol (closedLoopField plant u) y₀ y →
      ∃ zSeq vSeq ulStar δStar,
        AssumQPFeasBd plant Au bu P.Um
          (fun j ↦ match j with
            | 0 => 0
            | i + 1 => mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (zSeq i) (vSeq i)
                ⟨1, Nat.succ_lt_succ Nat.one_pos⟩) P.c ∧
        AssumLowLevelRepaired P.T P.c P.d α μ k ulStar δStar ∧
        IsMultiRateClosedLoop plant Au bu P Nat.one_pos cPen α μ u y zSeq vSeq ulStar δStar := by
    intro y₀ hy₀ y hy
    have hy_eq : ∀ t, 0 ≤ t → y t = Real.exp (-t) • y₀ := fun t ht ↦
      exp_neg_sol_unique hy.apply_zero hy.continuousOn
        (fun s hs ↦ by simpa [closedLoopField_def, u, plant] using hy.hasDerivWithinAt hs) ht
    have hy_norm : ∀ t, 0 ≤ t → ‖y t‖ ≤ 1 / 2 := by
      intro t ht
      rw [hy_eq t ht, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hy0_le : ‖y₀‖ ≤ 1 / 2 := by simpa [P, Metric.mem_closedBall, dist_zero_right] using hy₀
      nlinarith [norm_nonneg y₀]
    let δStar : ℝ → ℝ := fun t ↦
      if candidateBarrierH (1 / 2) 0 (y t) = 0 then -(1 / 2)
      else max (-(1 / 2)) (-‖y t‖ ^ 2 / candidateBarrierH (1 / 2) 0 (y t))
    have hδ_le0 : ∀ t, 0 ≤ t → δStar t ≤ 0 := by
      intro t ht
      have hnn : 0 ≤ candidateBarrierH (1 / 2) 0 (y t) := by
        rw [candidateBarrierH_def, sub_zero]
        nlinarith [hy_norm t ht, norm_nonneg (y t)]
      dsimp only [δStar]
      split_ifs with h0
      · norm_num
      · refine max_le (by norm_num) ?_
        have hpos : 0 < candidateBarrierH (1 / 2) 0 (y t) := lt_of_le_of_ne hnn (Ne.symm h0)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg ‖y t‖]) hpos.le
    have hδ_cont : ContinuousOn δStar (Set.Ici 0) := by
      have hh_cont : ContinuousOn (fun t ↦ candidateBarrierH (1 / 2) 0 (y t)) (Set.Ici 0) :=
        (contDiff_candidateBarrierH (1 / 2) 0).continuous.comp_continuousOn hy.continuousOn
      have hhy0 : ‖y₀‖ ≤ 1 / 2 := by simpa [P, Metric.mem_closedBall, dist_zero_right] using hy₀
      rcases lt_or_eq_of_le hhy0 with hlt | heq_norm
      · have hh_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < candidateBarrierH (1 / 2) 0 (y t) := by
          intro t ht
          have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
          rw [candidateBarrierH_def, sub_zero, hy_eq t ht0, norm_smul, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have h1 : Real.exp (-t) * ‖y₀‖ < 1 / 2 := by nlinarith [norm_nonneg y₀, Real.exp_pos (-t)]
          nlinarith [mul_nonneg (Real.exp_pos (-t)).le (norm_nonneg y₀)]
        have hcont_rhs : ContinuousOn
            (fun t ↦ max (-(1 / 2 : ℝ)) (-‖y t‖ ^ 2 / candidateBarrierH (1 / 2) 0 (y t)))
            (Set.Ici 0) :=
          continuousOn_const.sup
            ((hy.continuousOn.norm.pow 2).neg.div hh_cont fun t ht ↦ (hh_pos t ht).ne')
        refine hcont_rhs.congr fun t ht ↦ ?_
        dsimp only [δStar]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (hh_pos t ht).ne'
      · have hh_formula : ∀ t, 0 ≤ t →
            candidateBarrierH (1 / 2) 0 (y t) = (1 / 8 : ℝ) * (1 - Real.exp (-2 * t)) := by
          intro t ht
          rw [candidateBarrierH_def, sub_zero, hy_eq t ht, norm_smul, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), heq_norm, mul_pow, ← Real.exp_nat_mul]
          ring_nf
        have hconst_small : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), δStar t = -(1 / 2) := by
          intro t ht
          dsimp only [δStar]
          split_ifs with h0
          · rfl
          · have ht_pos : 0 < t :=
              lt_of_le_of_ne ht.1 fun h ↦ h0 (by rw [hh_formula t ht.1, ← h]; norm_num)
            have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
            have hh_pos : 0 < candidateBarrierH (1 / 2) 0 (y t) := by
              rw [hh_formula t ht.1]; linarith
            have hexp_le : Real.exp (2 * t) ≤ 5 := by
              have h1 : Real.exp (2 * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [ht.2])
              linarith [Real.exp_one_lt_three]
            have hmul_inv : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
              rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
            have hnorm_sq : ‖y t‖ ^ 2 = (1 / 4 : ℝ) * Real.exp (-2 * t) := by
              rw [hy_eq t ht.1, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
                heq_norm, mul_pow, ← Real.exp_nat_mul]
              ring_nf
            have hle_half : -‖y t‖ ^ 2 / candidateBarrierH (1 / 2) 0 (y t) ≤ -(1 / 2) := by
              rw [div_le_iff₀ hh_pos, hh_formula t ht.1, hnorm_sq]
              nlinarith [Real.exp_pos (-2 * t)]
            exact max_eq_left hle_half
        intro t ht
        by_cases ht_small : t < 1 / 2
        · have hmem : Set.Ico (0 : ℝ) (1 / 2) ∈ nhdsWithin t (Set.Ici 0) :=
            mem_nhdsWithin.mpr ⟨Set.Iio (1 / 2), isOpen_Iio, ht_small, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
          have hev : δStar =ᶠ[nhdsWithin t (Set.Ici 0)] fun _ ↦ -(1 / 2 : ℝ) := by
            filter_upwards [hmem] with s hs
            exact hconst_small s ⟨hs.1, hs.2.le⟩
          exact continuousWithinAt_const.congr_of_eventuallyEq hev (hconst_small t ⟨ht,
            ht_small.le⟩)
        · have ht_pos : 0 < t := by linarith
          have hh_pos_oi : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < candidateBarrierH (1 / 2) 0 (y s) := by
            intro s hs
            rw [hh_formula s hs.le]
            have : Real.exp (-2 * s) < 1 :=
              Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hs])
            linarith
          have hcont_oi : ContinuousOn
              (fun s ↦ max (-(1 / 2 : ℝ)) (-‖y s‖ ^ 2 / candidateBarrierH (1 / 2) 0 (y s)))
              (Set.Ioi 0) :=
            continuousOn_const.sup
              (((hy.continuousOn.mono Set.Ioi_subset_Ici_self).norm.pow 2).neg.div
                (hh_cont.mono Set.Ioi_subset_Ici_self) fun s hs ↦ (hh_pos_oi s hs).ne')
          have hmem : Set.Ioi (0 : ℝ) ∈ nhdsWithin t (Set.Ici 0) :=
            nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_pos)
          have hev : δStar =ᶠ[nhdsWithin t (Set.Ici 0)]
              fun s ↦ max (-(1 / 2 : ℝ)) (-‖y s‖ ^ 2 / candidateBarrierH (1 / 2) 0 (y s)) := by
            filter_upwards [hmem] with s hs
            dsimp only [δStar]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (hh_pos_oi s hs).ne'
          exact ((hcont_oi t ht_pos).continuousAt (isOpen_Ioi.mem_nhds ht_pos)).continuousWithinAt
            |>.congr_of_eventuallyEq hev
              (ite_eq_right_iff.mpr fun h ↦ absurd h (hh_pos_oi t ht_pos).ne')
    refine ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, δStar, ?_, ?_, ?_⟩
    · convert hbd_zero using 1
      ext j; cases j with
      | zero => rfl
      | succ i =>
        dsimp only
        rw [show (⟨1, Nat.succ_lt_succ Nat.one_pos⟩ : Fin 2) = Fin.succ 0 by decide,
          mpcStateSeq_succ, Fin.castSucc_zero, mpcStateSeq_zero]
        simp [Matrix.mulVec_zero]
    · refine ⟨by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [μ],
        by norm_num [k], by norm_num [k], by norm_num [α], by norm_num [P, α, μ, k], ?_,
        fun i hi ↦ ⟨continuousOn_const, ?_, fun t ht ↦ ?_⟩⟩
      · dsimp [P, k, μ]; rw [Real.rpow_two]; norm_num
      · exact hδ_cont.mono fun t ht ↦ by
          have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
          change 0 ≤ t; dsimp [P] at ht; linarith [ht.1]
      · have ht0 : 0 ≤ t := by
          have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
          dsimp [P] at ht; linarith [ht.1]
        have hr1 : 1 ≤ ODE.fxtBarR ((P.d ^ 2 - P.c ^ 2) / 2) k μ :=
          ODE.fxtBarR_ge_one (by norm_num [P]) (by norm_num [k]) (by norm_num [μ])
        have hneg : δStar t / (2 * α) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (hδ_le0 t ht0) (by norm_num [α])
        linarith
    · intro i _
      have hy_i : y ((i : ℝ) * P.T) ∈ P.XT := by
        rw [show P.XT = Metric.closedBall 0 (1 / 2) from rfl, Metric.mem_closedBall,
          dist_zero_right]
        exact hy_norm _ (by dsimp [P]; positivity)
      refine ⟨hmpc_opt _ hy_i, fun t ht ↦ ⟨?_, by simp [u]⟩⟩
      have hz1 : mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) 0 (fun _ ↦ 0)
          ⟨1, Nat.succ_lt_succ Nat.one_pos⟩ = 0 := by
        rw [show (⟨1, Nat.succ_lt_succ Nat.one_pos⟩ : Fin 2) = Fin.succ 0 by decide,
          mpcStateSeq_succ, Fin.castSucc_zero, mpcStateSeq_zero]
        simp [Matrix.mulVec_zero]
      rw [hz1]
      have ht0 : 0 ≤ t := le_trans (by dsimp [P]; positivity) ht.1
      have hnn : 0 ≤ candidateBarrierH (1 / 2) 0 (y t) := by
        rw [candidateBarrierH_def, sub_zero]
        nlinarith [hy_norm t ht0, norm_nonneg (y t)]
      have hfxt_eq : ∀ δ : ℝ,
          ODE.fxtBarrierRHS δ α μ (candidateBarrierH (1 / 2) 0 (y t)) =
            -δ * candidateBarrierH (1 / 2) 0 (y t) := by
        intro δ
        rw [ODE.fxtBarrierRHS_def, abs_of_nonneg hnn, max_eq_left (by linarith)]
        have hp1 : (0 : ℝ) ^ (1 + 1 / μ) = 0 := Real.zero_rpow (by norm_num [μ])
        have hp2 : (0 : ℝ) ^ (1 - 1 / μ) = 0 := Real.zero_rpow (by norm_num [μ])
        rw [hp1, hp2]; ring
      have hfeas_iff : ∀ (ul : E2) (δ : ℝ),
          IsLowLevelQPFeasible plant Au bu 0 (y t) 0 P.c α μ ul δ ↔
            ul ∈ polytopicInputSet Au bu ∧
              -δ * candidateBarrierH (1 / 2) 0 (y t) ≤ ‖y t‖ ^ 2 := by
        intro ul δ
        rw [isLowLevelQPFeasible_iff, add_zero, zero_add, hlie_drift (y t),
          hinput_zero (y t) (hy_norm t ht0), gMulVec_zero_mat, inner_zero_right, neg_zero, add_zero,
          show P.c = 1 / 2 from rfl, hfxt_eq δ]
      rw [isLowLevelQPOpt_def, Optimization.isQPPrimalOpt_iff]
      refine ⟨?_, fun η hη ↦ ?_⟩
      · rw [← isLowLevelQPFeasible_def, hfeas_iff]
        refine ⟨h0_mem_poly, ?_⟩
        dsimp only [δStar]
        split_ifs with h0
        · rw [h0, mul_zero]; positivity
        · have hpos : 0 < candidateBarrierH (1 / 2) 0 (y t) := lt_of_le_of_ne hnn (Ne.symm h0)
          have hge : -‖y t‖ ^ 2 / candidateBarrierH (1 / 2) 0 (y t) ≤
              max (-(1 / 2)) (-‖y t‖ ^ 2 / candidateBarrierH (1 / 2) 0 (y t)) := le_max_right _ _
          have hmul := mul_le_mul_of_nonneg_right hge hpos.le
          rw [div_mul_cancel₀ _ hpos.ne'] at hmul
          linarith
      · rw [← qpVarPack_eta η] at hη ⊢
        rw [← isLowLevelQPFeasible_def, hfeas_iff] at hη
        rw [witness_qpObj_eq, witness_qpObj_eq, norm_zero]
        dsimp only [cPen, δStar]
        split_ifs with h0
        · nlinarith [sq_nonneg (qpVarDelta η + 1 / 2), sq_nonneg ‖qpVarInput η‖]
        · have hpos : 0 < candidateBarrierH (1 / 2) 0 (y t) := lt_of_le_of_ne hnn (Ne.symm h0)
          have hδ'_ge : -‖y t‖ ^ 2 / candidateBarrierH (1 / 2) 0 (y t) ≤ qpVarDelta η := by
            rw [div_le_iff₀ hpos]; linarith [hη.2]
          by_cases hcase : -(1 / 2) ≤ -‖y t‖ ^ 2 / candidateBarrierH (1 / 2) 0 (y t)
          · rw [max_eq_right hcase]
            nlinarith [sq_nonneg ‖qpVarInput η‖]
          · rw [max_eq_left (le_of_not_ge hcase)]
            nlinarith [sq_nonneg (qpVarDelta η + 1 / 2), sq_nonneg ‖qpVarInput η‖]
  have hsafe : IsPeriodicallySafe (closedLoopField plant u) P.XT X P.T :=
    theorem_main_result plant Au bu P X Nat.one_pos (by norm_num [P]) (by norm_num [P])
      (by norm_num [P]) hXT_sub hUm_sub cPen α μ k u hinv hinit hreal
  let x₀ : E2 := WithLp.toLp 2 ![1 / 4, 0]
  let x : ℝ → E2 := fun t ↦ Real.exp (-t) • x₀
  have hdrift_ne : plant.drift ≠ 0 := by
    intro h
    have h1 := congrFun h (WithLp.toLp 2 ![2, 0])
    have h0 := congrArg (fun v : E2 ↦ v 0) h1
    simp [plant] at h0
  have hinput_ne : plant.inputMat ≠ 0 := by
    intro h
    have h1 := congrFun h (WithLp.toLp 2 ![2, 0])
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h1
    have hnorm : ‖(WithLp.toLp 2 ![2, 0] : E2)‖ ^ 2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    simp [plant, hnorm] at h0
    norm_num at h0
  have hx0_mem : x₀ ∈ P.XT := by
    rw [show P.XT = Metric.closedBall 0 (1 / 2) from rfl, Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x₀‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x₀]; norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hx0_ne : x₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : E2 ↦ v 0) h
    simp [x₀] at h0
  have hx_sol : IsClosedLoopSol (closedLoopField plant u) x₀ x := by
    refine ⟨by simp [x],
      ((Real.continuous_exp.comp continuous_neg).smul continuous_const).continuousOn,
      fun t _ ↦ ?_⟩
    have hd : HasDerivAt x (-(Real.exp (-t)) • x₀) t := by
      have h1 := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).smul_const x₀
      simpa using h1
    have hrhs : closedLoopField plant u t (x t) = -(Real.exp (-t)) • x₀ := by
      simp [closedLoopField_def, plant, u, x]
    rw [hrhs]
    exact hd.hasDerivWithinAt
  have hx1_ne : x 1 ≠ x₀ := by
    intro h
    have h0 := congrArg (fun v : E2 ↦ v 0) h
    simp only [x, x₀, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact ⟨plant, Au, bu, P, X, cPen, α, μ, k, u, x₀, x, hdrift_ne, hinput_ne, rfl, rfl, rfl,
    rfl, by norm_num [cPen], hXT_sub, hUm_sub, hinv, hinit, hreal, hsafe,
    fun _ _ ↦ h0_mem_poly, hx0_mem, hx0_ne, hx_sol, hx1_ne⟩

private lemma e4_norm_sq (x : E4) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

private lemma e1_norm_sq (u : E1) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]

/-- Verification of the Section V 4-state Segway parameter regime (`nx = 4`, `nu = 1`, `d = 0.6`,
`c = 0.005`, `T = 0.2`, `x₀ = ![-1, 0, 0.1, 0.3]`, `segwayTargetSet`, `segwayTerminalSet`,
`segwayInputSet`, `segwayHighLevelInputSet`), demonstrating joint satisfiability of the structural,
tube, invariance, gain, and initial MPC feasibility hypotheses. -/
theorem segway_periodic_safety_instantiation :
    ∃ (P : MpcProblem 4 1 3) (X : Set (EuclideanSpace ℝ (Fin 4)))
      (Au : Matrix (Fin 2) (Fin 1) ℝ) (bu : Fin 2 → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 4)) (α μ k : ℝ),
      P.T = 1 / 5 ∧ P.c = 1 / 200 ∧ P.d = 3 / 5 ∧
      P.XT = segwayTargetSet ∧ P.XF = segwayTerminalSet ∧
      P.Um = segwayHighLevelInputSet ∧
      polytopicInputSet Au bu = segwayInputSet ∧
      P.Um ⊆ polytopicInputSet Au bu ∧
      P.XT ⊆ X.pontryaginDiff (Metric.closedBall 0 P.d) ∧
      AssumInvarianceRepaired P ∧
      1 < μ ∧ 0 < k ∧ k < 1 ∧ 0 < α ∧
      μ * k / ((1 - k) * P.T) ≤ α ∧
      (P.d ^ 2 - P.c ^ 2) / 2 ≤ k ^ μ ∧
      x₀ = WithLp.toLp 2 ![-1, 0, 1 / 10, 3 / 10] ∧
      x₀ ∈ P.XT ∧
      ∃ z0 v, IsMpcFeasible P x₀ z0 v := by
  let Bmat : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![-(1 / 10)], ![-(3 / 10)]]
  let X : Set E4 :=
    {x | |x 0| ≤ 11 ∧ |x 1| ≤ 6 ∧ |x 2| ≤ 1 ∧ |x 3| ≤ 10 * Real.pi + 1}
  let P : MpcProblem 4 1 3 :=
    { A := 0, B := Bmat, T := 1 / 5, c := 1 / 200, d := 3 / 5
      Q := 1, Qf := 1, R := 1
      XT := segwayTargetSet, XF := segwayTerminalSet, Um := segwayHighLevelInputSet }
  let Au : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  let bu : Fin 2 → ℝ := ![25, 25]
  let x₀ : E4 := WithLp.toLp 2 ![-1, 0, 1 / 10, 3 / 10]
  let α : ℝ := 10 * Real.pi
  let μ : ℝ := 2
  let k : ℝ := 1 / 2
  have hAbar : zohA P.A P.T = 1 := by
    rw [zohA_def, Dynamics.zohStateMat_zero_mat]
  have hBbar : zohB P.A P.B P.T = (1 / 5 : ℝ) • Bmat := by
    rw [zohB_def]
    open scoped Matrix.Norms.L2Operator in
    rw [Dynamics.zohInputMat_eq_integral_exp_mul]
    have hint :
        (∫ τ in (0 : ℝ)..(1 / 5 : ℝ),
          NormedSpace.exp (τ • (0 : Matrix (Fin 4) (Fin 4) ℝ))) =
        (1 / 5 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      have heq : (fun τ : ℝ ↦ NormedSpace.exp (τ • (0 : Matrix (Fin 4) (Fin 4) ℝ))) =
          fun _ ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
        ext τ i j; simp [smul_zero, NormedSpace.exp_zero]
      rw [heq, intervalIntegral.integral_const, sub_zero]
    rw [hint, Matrix.smul_mul, Matrix.one_mul]
  have hXT_sub : P.XT ⊆ X.pontryaginDiff (Metric.closedBall 0 P.d) := by
    intro z hz y hy
    rw [mem_segwayTargetSet_iff] at hz
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hyj : ∀ j : Fin 4, |y j| ≤ 3 / 5 := fun j ↦
      (PiLp.norm_apply_le y j).trans (by simpa [P] using hy)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := abs_add_le (z 0) (y 0); have := hyj 0; simp only [PiLp.add_apply]; linarith [hz.1]
    · have := abs_add_le (z 1) (y 1); have := hyj 1; simp only [PiLp.add_apply]; linarith [hz.2.1]
    · have := abs_add_le (z 2) (y 2); have := hyj 2; simp only [PiLp.add_apply]; linarith [hz.2.2.1]
    · have := abs_add_le (z 3) (y 3); have := hyj 3; simp only [PiLp.add_apply]; linarith [hz.2.2.2]
  have h0_erosion : (0 : E4) ∈ P.XT.pontryaginDiff (Metric.closedBall 0 P.c) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hyj : ∀ j : Fin 4, |y j| ≤ 1 / 200 := fun j ↦
      (PiLp.norm_apply_le y j).trans (by simpa [P] using hy)
    rw [mem_segwayTargetSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using (hyj 0).trans (by norm_num)
    · simpa using (hyj 1).trans (by norm_num)
    · simpa using (hyj 2).trans (by norm_num)
    · have hpi := Real.two_le_pi
      simpa using (hyj 3).trans (by linarith)
  have hinv : AssumInvarianceRepaired P := by
    refine ⟨⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩, fun z hz ↦ ?_, ?_⟩
    · dsimp [P] at hz ⊢; rw [mem_segwayTerminalSet_iff] at hz; subst hz
      exact h0_erosion
    · dsimp [P] at hz ⊢; rw [mem_segwayTerminalSet_iff] at hz; subst hz
      simp [Matrix.mulVec_zero]
    · dsimp [P] at hz ⊢; rw [mem_segwayTerminalSet_iff] at hz; subst hz
      simp [Matrix.mulVec_zero]; norm_num [P]
    · rw [mem_segwayHighLevelInputSet_iff]; simp
  have hx0_in : x₀ ∈ P.XT := by
    rw [mem_segwayTargetSet_iff]
    have hpi := Real.two_le_pi
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [x₀] <;> linarith
  let v0 : E1 := WithLp.toLp 2 ![5 / 3]
  let v : Fin 3 → E1 := fun _ ↦ v0
  have hv0_norm : ‖v0‖ = 5 / 3 := by
    have hsq : ‖v0‖ ^ 2 = (5 / 3 : ℝ) ^ 2 := by rw [e1_norm_sq]; simp [v0]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hz1 : mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) x₀ v 1 =
      WithLp.toLp 2 ![-(2 / 3), 0, 2 / 30, 2 / 10] := by
    rw [show (1 : Fin 4) = Fin.succ 0 by decide, mpcStateSeq_succ, Fin.castSucc_zero,
      mpcStateSeq_zero, hAbar, hBbar]
    ext j; fin_cases j <;> simp [x₀, Bmat, v, v0] <;> norm_num
  have hz2 : mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) x₀ v 2 =
      WithLp.toLp 2 ![-(1 / 3), 0, 1 / 30, 1 / 10] := by
    rw [show (2 : Fin 4) = Fin.succ 1 by decide, mpcStateSeq_succ, Fin.castSucc_one,
      hz1, hAbar, hBbar]
    ext j; fin_cases j <;> simp [Bmat, v, v0] <;> norm_num
  have hz3 : mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) x₀ v (Fin.last 3) = 0 := by
    rw [show Fin.last 3 = Fin.succ 2 by decide, mpcStateSeq_succ,
      show (2 : Fin 3).castSucc = (2 : Fin 4) by rfl, hz2, hAbar, hBbar]
    ext j; fin_cases j <;> simp [Bmat, v, v0] <;> norm_num
  have hfeas : IsMpcFeasible P x₀ x₀ v := by
    rw [isMpcFeasible_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, by simp [P], ?_⟩
    · have hdiff_eq : mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) x₀ v j.succ -
          mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) x₀ v j.castSucc =
          WithLp.toLp 2 ![1 / 3, 0, -(1 / 30), -(1 / 10)] := by
        fin_cases j <;> dsimp
        · rw [mpcStateSeq_zero, hz1]
          ext i; fin_cases i <;> simp [x₀] <;> norm_num
        · rw [hz1, hz2]
          ext i; fin_cases i <;> simp <;> norm_num
        · rw [show (3 : Fin 4) = Fin.last 3 by rfl, hz2, hz3]
          ext i; fin_cases i <;> simp
      rw [hdiff_eq, ← sq_le_sq₀ (norm_nonneg _) (by norm_num [P]), e4_norm_sq]
      simp [P]; norm_num
    · have hzk : ∀ y ∈ Metric.closedBall (0 : E4) P.c,
          mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) x₀ v j.castSucc + y ∈ P.XT := by
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        have hyi : ∀ i : Fin 4, |y i| ≤ 1 / 200 := fun i ↦
          (PiLp.norm_apply_le y i).trans (by simpa [P] using hy)
        have hpi := Real.two_le_pi
        rw [mem_segwayTargetSet_iff]
        fin_cases j <;> dsimp
        · rw [mpcStateSeq_zero]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [x₀]
          · have := abs_add_le (-1 : ℝ) (y 0); have := hyi 0; norm_num at *; linarith
          · have := hyi 1; simpa using this.trans (by norm_num)
          · have := abs_add_le (1 / 10 : ℝ) (y 2); have := hyi 2; norm_num at *; linarith
          · have := abs_add_le (3 / 10 : ℝ) (y 3); have := hyi 3; norm_num at *; linarith
        · rw [hz1]
          refine ⟨?_, ?_, ?_, ?_⟩
          · have := abs_add_le (-(2 / 3) : ℝ) (y 0); have := hyi 0; norm_num at *; linarith
          · have := hyi 1; simpa using this.trans (by norm_num)
          · have := abs_add_le (2 / 30 : ℝ) (y 2); have := hyi 2; norm_num at *; linarith
          · have := abs_add_le (2 / 10 : ℝ) (y 3); have := hyi 3; norm_num at *; linarith
        · rw [hz2]
          refine ⟨?_, ?_, ?_, ?_⟩
          · have := abs_add_le (-(1 / 3) : ℝ) (y 0); have := hyi 0; norm_num at *; linarith
          · have := hyi 1; simpa using this.trans (by norm_num)
          · have := abs_add_le (1 / 30 : ℝ) (y 2); have := hyi 2; norm_num at *; linarith
          · have := abs_add_le (1 / 10 : ℝ) (y 3); have := hyi 3; norm_num at *; linarith
      exact hzk
    · rw [mem_segwayHighLevelInputSet_iff, show v k = v0 by rfl, hv0_norm]; norm_num
    · rw [hz3]; simp [P]
  refine ⟨P, X, Au, bu, x₀, α, μ, k, rfl, rfl, rfl, rfl, rfl, rfl,
    segwayInputSet_eq_polytopic.symm,
    segwayInputSet_eq_polytopic ▸ segwayHighLevelInputSet_subset_segwayInputSet, hXT_sub,
    hinv, by norm_num [μ], by norm_num [k], by norm_num [k], by positivity [Real.pi_pos],
    ?_, by norm_num [P, k, μ], rfl, hx0_in, ⟨x₀, v, hfeas⟩⟩
  dsimp [P, α, μ, k]
  have hpi := Real.two_le_pi
  linarith

end NonvacuousAndSegway

end Papers.arxiv_2103_03695
