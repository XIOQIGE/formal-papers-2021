module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghana Bande, Akshayaa Magesh, Venugopal
   V. Veeravalli, "Dynamic Spectrum Access using Stochastic Multi-User Bandits",
   arXiv:2101.04388 (v1), https://arxiv.org/abs/2101.04388. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2101_04388.BroadcastPolicy
public import Papers.arxiv_2101_04388.DynamicAsymptotics
public import Papers.arxiv_2101_04388.DynamicRegret
public import Papers.arxiv_2101_04388.DynamicSchedule
public import Papers.arxiv_2101_04388.EpochSchedule
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Papers.arxiv_2101_04388.BroadcastRegret

/-!
# Infinite-Horizon Product Probability Space and Joint Non-Vacuity for Theorem 2

This module constructs a genuine infinite-horizon product probability space
`(ℕ → Fin (2 * 1) × Fin 2 × Fin 1 → Bool, dynNonvacuousMeasure)` built via `Measure.infinitePi` of
per-slot `Measure.pi` fair-coin (`Bernoulli(1/2)`) measures, where every active reward observation
at every slot $t \in \mathbb{N}$ has strictly positive variance $1 / 4 > 0$, and proves that all
hypotheses of `theorem2_dynamicStochasticExpectedRegret_any_horizon` and
`theorem2_epochBroadcast_dynamicStochasticExpectedRegret_any_horizon` hold simultaneously on a
dynamic multi-user trajectory ($M = 2$, $N = 1$, $\tau_{\mathrm{Nat}} = 4096$, $S_0 = 32$,
$T_x = 1$, $r = 2$, changing super-epoch $\mathcal{E}_2 = \{1\}$, stationary second super-epoch with
$K = 1$ and length $8192 > 66 = \mathrm{epochOffset}(\mathrm{activeEstSlots}, 1)$, Section V
duration condition $\frac{(MN)^3}{2\Delta^2}\log_2 \tau < \tau$ and $\frac{(MN)^3}{2\Delta^2}
\log \tau < \tau$, and horizon $T = 12300$ inside the partial third super-epoch $[12288, 24576)$),
yielding both non-negative expected regret and the Theorem 2 upper bound for both
`dynamicPolicyReward` and `epochBroadcastDynamicReward`.

## Main declarations

* `Papers.«arxiv-2101.04388».fairCoinMeasure`,
  `Papers.«arxiv-2101.04388».dynNonvacuousSlotMeasure`,
  `Papers.«arxiv-2101.04388».dynNonvacuousMeasure`, and
  `Papers.«arxiv-2101.04388».dynNonvacuousProcess`:
  infinite-horizon `Measure.infinitePi` i.i.d. `Bernoulli(1/2)` bandit reward process.
* `Papers.«arxiv-2101.04388».variance_dynNonvacuousProcess`: proof that every slot $t$ and user
  $j$ has genuine positive reward variance $1 / 4$ on channel $0$ at occupancy $1$.
* `Papers.«arxiv-2101.04388».theorem2_nonvacuous`: joint non-vacuity theorem asserting all
  hypotheses of `theorem2_dynamicStochasticExpectedRegret_any_horizon` and
  `theorem2_epochBroadcast_dynamicStochasticExpectedRegret_any_horizon` simultaneously alongside
  positive per-slot variance, the Section V super-epoch duration bounds, allocation-phase entry
  inside super-epoch $2$, non-negativity of expected dynamic regret, and the Theorem 2 upper bound
  for both `dynamicPolicyReward` and `epochBroadcastDynamicReward`.

## Source correspondence

* Section V (`ref.tex`, `\label{sec:dynm}`, Algorithm 4 and Theorem 2, lines 191–248).
-/

public section

namespace Papers.arxiv_2101_04388

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Fair-coin `Bernoulli(1/2)` probability measure on `Bool` via
`ProbabilityTheory.bernoulliMeasure`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure (true : Bool) false ⟨1 / 2, by norm_num, by norm_num⟩

lemma fairCoinMeasure_def :
    fairCoinMeasure =
      ProbabilityTheory.bernoulliMeasure (true : Bool) false ⟨1 / 2, by norm_num, by norm_num⟩ :=
  by rfl

/-- `fairCoinMeasure` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  rw [fairCoinMeasure_def]
  infer_instance

private def coinBitToReal (b : Bool) : ℝ :=
  if b then 1 else 0

private lemma measurable_coinBitToReal : Measurable coinBitToReal :=
  measurable_of_countable _

private lemma integral_coinBitToReal : ∫ b, coinBitToReal b ∂fairCoinMeasure = 1 / 2 := by
  rw [fairCoinMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]
  simp [coinBitToReal]

private lemma variance_coinBitToReal :
    ProbabilityTheory.variance coinBitToReal fairCoinMeasure = 1 / 4 := by
  rw [ProbabilityTheory.variance_eq_integral measurable_coinBitToReal.aemeasurable,
    integral_coinBitToReal, fairCoinMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]
  simp [coinBitToReal]
  norm_num

/-- Single-slot product measure on `Fin (2 * 1) × Fin 2 × Fin 1 → Bool` with independent fair-coin
coordinates. -/
noncomputable def dynNonvacuousSlotMeasure :
    Measure (Fin (2 * 1) × Fin 2 × Fin 1 → Bool) :=
  Measure.pi (fun _ : Fin (2 * 1) × Fin 2 × Fin 1 ↦ fairCoinMeasure)

lemma dynNonvacuousSlotMeasure_def :
    dynNonvacuousSlotMeasure =
      Measure.pi (fun _ : Fin (2 * 1) × Fin 2 × Fin 1 ↦ fairCoinMeasure) := by rfl

/-- `dynNonvacuousSlotMeasure` is a probability measure. -/
instance isProbabilityMeasure_dynNonvacuousSlotMeasure :
    IsProbabilityMeasure dynNonvacuousSlotMeasure := by
  rw [dynNonvacuousSlotMeasure_def]
  infer_instance

/-- Infinite-horizon product probability measure `Measure.infinitePi` over `ℕ` independent slots for
the Section V Theorem 2 non-vacuity witness. -/
noncomputable def dynNonvacuousMeasure :
    Measure (ℕ → Fin (2 * 1) × Fin 2 × Fin 1 → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ dynNonvacuousSlotMeasure)

lemma dynNonvacuousMeasure_def :
    dynNonvacuousMeasure = Measure.infinitePi (fun _ : ℕ ↦ dynNonvacuousSlotMeasure) := by rfl

/-- `dynNonvacuousMeasure` is a probability measure. -/
instance isProbabilityMeasure_dynNonvacuousMeasure :
    IsProbabilityMeasure dynNonvacuousMeasure := by
  rw [dynNonvacuousMeasure_def]
  infer_instance

/-- Mean reward table $\mu(0, 1) = 1 / 2$ and $\mu(m, n) = 0$ otherwise ($M = 2$, $N = 1$). -/
noncomputable def nonvacuousMean (m : Fin 2) (n : ℕ) : ℝ :=
  if m = 0 ∧ n ≤ 1 then 1 / 2 else 0

lemma nonvacuousMean_def (m : Fin 2) (n : ℕ) :
    nonvacuousMean m n = if m = 0 ∧ n ≤ 1 then 1 / 2 else 0 := by rfl

lemma isChannelMeanReward_nonvacuousMean : IsChannelMeanReward 1 nonvacuousMean := by
  rw [isChannelMeanReward_iff]
  refine ⟨fun m n ↦ ?_, fun m n₁ n₂ _ hle ↦ ?_, fun m n hn ↦ ?_⟩
  · rw [nonvacuousMean_def]; split_ifs <;> norm_num
  · rw [nonvacuousMean_def, nonvacuousMean_def]
    split_ifs with h1 h2
    · norm_num
    · exact False.elim (h2 ⟨h1.1, hle.trans h1.2⟩)
    · norm_num
    · norm_num
  · rw [nonvacuousMean_def]; exact ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))

/-- Genuine i.i.d. `Bernoulli(1/2)` stochastic reward process on `dynNonvacuousMeasure`: at every
slot $t \in \mathbb{N}$ and user $j$, channel $0$ at occupancy $1$ yields an independent fair-coin
reward in $\{0, 1\}$ with mean $1 / 2$ and variance $1 / 4$. -/
def dynNonvacuousProcess (t : ℕ) (j : Fin (2 * 1)) (m : Fin 2) (n : ℕ)
    (ω : ℕ → Fin (2 * 1) × Fin 2 × Fin 1 → Bool) : ℝ :=
  if m = 0 ∧ n = 1 then
    coinBitToReal (ω t (j, m, ⟨0, by decide⟩))
  else
    0

lemma dynNonvacuousProcess_def (t : ℕ) (j : Fin (2 * 1)) (m : Fin 2) (n : ℕ)
    (ω : ℕ → Fin (2 * 1) × Fin 2 × Fin 1 → Bool) :
    dynNonvacuousProcess t j m n ω =
      if m = 0 ∧ n = 1 then
        if ω t (j, m, ⟨0, by decide⟩) then 1 else 0
      else
        0 := by rfl

lemma measurable_dynNonvacuousProcess (t : ℕ) (j : Fin (2 * 1)) (m : Fin 2) (n : ℕ) :
    Measurable (dynNonvacuousProcess t j m n) := by
  have hEq : dynNonvacuousProcess t j m n =
      if m = 0 ∧ n = 1 then
        fun ω ↦ coinBitToReal (ω t (j, m, ⟨0, by decide⟩))
      else
        fun _ ↦ (0 : ℝ) := by
    ext ω; dsimp [dynNonvacuousProcess]; split_ifs <;> rfl
  rw [hEq]
  split_ifs
  · exact measurable_coinBitToReal.comp
      ((measurable_pi_apply (j, m, (⟨0, by decide⟩ : Fin 1))).comp (measurable_pi_apply t))
  · exact measurable_const

lemma dynNonvacuousProcess_mem_Icc (t : ℕ) (j : Fin (2 * 1)) (m : Fin 2) (n : ℕ)
    (ω : ℕ → Fin (2 * 1) × Fin 2 × Fin 1 → Bool) :
    dynNonvacuousProcess t j m n ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [dynNonvacuousProcess_def]
  split_ifs <;> constructor <;> norm_num

lemma iIndepFun_dynNonvacuousProcess :
    ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin (2 * 1)) (m : Fin 2) (n : Fin 1) ↦
        dynNonvacuousProcess t j m (n.1 + 1) ω) dynNonvacuousMeasure := by
  let proj : (Fin (2 * 1) × Fin 2 × Fin 1 → Bool) → Fin (2 * 1) → Fin 2 → Fin 1 → ℝ :=
    fun slot j m n ↦
      if m = 0 then coinBitToReal (slot (j, m, n)) else 0
  have hProjMeas : Measurable proj :=
    Measurable.of_eval (fun j ↦ Measurable.of_eval (fun m ↦ Measurable.of_eval (fun n ↦ by
      dsimp [proj]
      split_ifs
      · exact measurable_coinBitToReal.comp (measurable_pi_apply (j, m, n))
      · exact measurable_const)))
  have hIndep := ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ dynNonvacuousSlotMeasure) (X := fun _ ↦ proj) (fun _ ↦ hProjMeas)
  have hEq : (fun t ω (j : Fin (2 * 1)) (m : Fin 2) (n : Fin 1) ↦
        dynNonvacuousProcess t j m (n.1 + 1) ω) =
      fun t ω ↦ proj (ω t) := by
    funext t ω j m n
    have hn0 : n = ⟨0, by decide⟩ := Subsingleton.elim _ _
    subst hn0
    dsimp [dynNonvacuousProcess, proj]
    by_cases hm : m = 0 <;> simp [hm]
  rw [hEq, dynNonvacuousMeasure_def]
  exact hIndep

private lemma measurePreserving_dynCoord (t : ℕ) (j : Fin (2 * 1)) (m : Fin 2) :
    MeasurePreserving
      (fun ω : ℕ → Fin (2 * 1) × Fin 2 × Fin 1 → Bool ↦ ω t (j, m, ⟨0, by decide⟩))
      dynNonvacuousMeasure fairCoinMeasure := by
  have h1 : MeasurePreserving (Function.eval t) dynNonvacuousMeasure dynNonvacuousSlotMeasure := by
    rw [dynNonvacuousMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ dynNonvacuousSlotMeasure) t
  have h2 : MeasurePreserving
      (Function.eval (j, m, (⟨0, by decide⟩ : Fin 1)))
      dynNonvacuousSlotMeasure fairCoinMeasure := by
    rw [dynNonvacuousSlotMeasure_def]
    exact measurePreserving_eval (fun _ : Fin (2 * 1) × Fin 2 × Fin 1 ↦ fairCoinMeasure)
      (j, m, ⟨0, by decide⟩)
  exact h2.comp h1

/-- At every slot $t \in \mathbb{N}$ and user $j$, `dynNonvacuousProcess t j 0 1` has strictly
positive variance $1 / 4$ under `dynNonvacuousMeasure`. -/
theorem variance_dynNonvacuousProcess (t : ℕ) (j : Fin (2 * 1)) :
    ProbabilityTheory.variance (dynNonvacuousProcess t j 0 1) dynNonvacuousMeasure = 1 / 4 := by
  have hMP := measurePreserving_dynCoord t j 0
  have hEq : dynNonvacuousProcess t j 0 1 =
      fun ω : ℕ → Fin (2 * 1) × Fin 2 × Fin 1 → Bool ↦
        coinBitToReal (ω t (j, 0, ⟨0, by decide⟩)) := by
    ext ω; simp [dynNonvacuousProcess]
  rw [hEq, hMP.variance_fun_comp measurable_coinBitToReal.aemeasurable, variance_coinBitToReal]

/-- Expected reward identity $\mathbb{E}[Y_{t, j, m, n}] = \mu(m, n)$ for every $t \in \mathbb{N}$,
user $j$, channel $m$, and occupancy $n \ge 1$. -/
theorem integral_dynNonvacuousProcess (t : ℕ) (j : Fin (2 * 1)) (m : Fin 2) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, dynNonvacuousProcess t j m n ω ∂dynNonvacuousMeasure = nonvacuousMean m n := by
  by_cases hc : m = 0 ∧ n = 1
  · rcases hc with ⟨rfl, rfl⟩
    have hMP := measurePreserving_dynCoord t j 0
    have hEq : ∀ ω, dynNonvacuousProcess t j 0 1 ω =
        coinBitToReal (ω t (j, 0, ⟨0, by decide⟩)) := fun ω ↦ by simp [dynNonvacuousProcess]
    have hInt : ∫ ω, coinBitToReal (ω t (j, 0, ⟨0, by decide⟩)) ∂dynNonvacuousMeasure =
        ∫ b, coinBitToReal b ∂fairCoinMeasure := by
      have hMeasCoord : Measurable
          (fun ω : ℕ → Fin (2 * 1) × Fin 2 × Fin 1 → Bool ↦ ω t (j, 0, ⟨0, by decide⟩)) :=
        (measurable_pi_apply (j, (0 : Fin 2), (⟨0, by decide⟩ : Fin 1))).comp
          (measurable_pi_apply t)
      rw [← hMP.map_eq, integral_map hMeasCoord.aemeasurable
        measurable_coinBitToReal.aestronglyMeasurable]
    simp_rw [hEq]
    rw [hInt, integral_coinBitToReal, nonvacuousMean_def]
    norm_num
  · have hEq0 : dynNonvacuousProcess t j m n = fun _ ↦ 0 := by
      ext ω; simp [dynNonvacuousProcess, hc]
    have hMean0 : nonvacuousMean m n = 0 := by
      rw [nonvacuousMean_def]
      exact ite_eq_right_iff.mpr (fun ⟨hm, hn1⟩ ↦ False.elim (hc ⟨hm, by omega⟩))
    rw [hEq0, integral_zero, hMean0]

/-- **Concrete joint non-vacuity of Theorem 2**: on the infinite-horizon product probability space
`(ℕ → Fin (2 * 1) × Fin 2 × Fin 1 → Bool, dynNonvacuousMeasure)` with positive reward variance
$1 / 4$ at every time slot $t \in \mathbb{N}$, all hypotheses of
`theorem2_dynamicStochasticExpectedRegret_any_horizon` and
`theorem2_epochBroadcast_dynamicStochasticExpectedRegret_any_horizon` hold simultaneously ($M = 2$,
$N = 1$, $\tau_{\mathrm{Nat}} = 4096$, $S_0 = 32$, $T_x = 1$, $r = 2$, $\mathcal{E}_2 = \{1\}$,
$\kappa_T = 1$, active stationary second super-epoch with $K = 1$, Section V duration bounds
$\frac{(MN)^3}{2\Delta^2}\log_2 \tau < \tau$ and $\frac{(MN)^3}{2\Delta^2}\log \tau < \tau$,
allocation-phase entry $\mathrm{epochOffset}(\mathrm{activeEstSlots}\,1\,2\,1\,32, 1) < 2 \tau$,
and horizon $T = 12300$ strictly inside the partial third super-epoch $[12288, 24576)$), yielding
both non-negative expected regret and the Theorem 2 upper bound for both `dynamicPolicyReward` and
`epochBroadcastDynamicReward`. -/
theorem theorem2_nonvacuous :
    ∃ (K_seq : ℕ → ℕ) (hK_seq : ∀ t, K_seq t ≤ 2 * 1)
      (kStar_seq : ℕ → Fin 2 → ℕ) (Er : Finset ℕ) (K_sup : ℕ → ℕ)
      (kStar_sup : ℕ → Fin 2 → ℕ) (J2_sup : ℕ → ℝ),
      let P := dynNonvacuousMeasure
      let μ := nonvacuousMean
      let Y := dynNonvacuousProcess
      let hM : 2 ≤ 2 := by decide
      let hS0 : 1 ≤ 32 := by decide
      let rPol := dynamicPolicyReward Y K_seq hK_seq 4096 32 1 hM hS0
      let rBc := epochBroadcastDynamicReward Y K_seq hK_seq 4096 32 1 hM hS0
      IsProbabilityMeasure P ∧
      (∀ (t : ℕ) (j : Fin (2 * 1)), ProbabilityTheory.variance (Y t j 0 1) P = 1 / 4) ∧
      superEpochOffsetNat 4096 2 ≤ 12300 ∧
      12300 < superEpochOffsetNat 4096 (2 + 1) ∧
      IsChannelMeanReward 1 μ ∧
      (∀ t, IsOptimalConfig (K_seq t) μ (kStar_seq t)) ∧
      K_seq 0 = 0 ∧ K_seq 4096 = 1 ∧
      Er ⊆ Finset.Icc 1 2 ∧
      (Er.card : ℝ) ≤ 1 ∧
      2 ∉ Er ∧
      (∀ i ∈ (Finset.Icc 1 2) \ Er, ∀ t ∈ superEpochSlotsSet 4096 i, K_seq t = K_sup i) ∧
      (∀ i ∈ (Finset.Icc 1 2) \ Er, 1 ≤ K_sup i → IsOptimalConfig (K_sup i) μ (kStar_sup i)) ∧
      (∀ i ∈ (Finset.Icc 1 2) \ Er, 1 ≤ K_sup i →
        ∀ k : Fin 2 → ℕ, IsOptimalConfig (K_sup i) μ k → k = kStar_sup i) ∧
      (∀ i ∈ (Finset.Icc 1 2) \ Er, 1 ≤ K_sup i → J2_sup i < systemReward μ (kStar_sup i)) ∧
      (∀ i ∈ (Finset.Icc 1 2) \ Er, 1 ≤ K_sup i →
        ∀ k : Fin 2 → ℕ, IsFeasibleConfig (K_sup i) k → ¬IsOptimalConfig (K_sup i) μ k →
          systemReward μ k ≤ J2_sup i) ∧
      (∀ i ∈ (Finset.Icc 1 2) \ Er, 1 ≤ K_sup i →
        estimationSampleSize (rewardGapDelta 2 1 (systemReward μ (kStar_sup i)) (J2_sup i)) ≤
          (32 : ℝ)) ∧
      (∀ i ∈ (Finset.Icc 1 2) \ Er, 1 ≤ K_sup i →
        superEpochEstimationBoundLog2 2 1 4096
          (rewardGapDelta 2 1 (systemReward μ (kStar_sup i)) (J2_sup i)) < 4096 ∧
        superEpochEstimationBound 2 1 4096
          (rewardGapDelta 2 1 (systemReward μ (kStar_sup i)) (J2_sup i)) < 4096) ∧
      activeEstSlots (K_sup 2) 2 1 32 < 2 * 4096 ∧
      epochOffset (activeEstSlots (K_sup 2) 2 1 32) 1 < 2 * 4096 ∧
      ProbabilityTheory.iIndepFun
        (fun t ω (j : Fin (2 * 1)) (m : Fin 2) (n : Fin 1) ↦ Y t j m (n.1 + 1) ω) P ∧
      (∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P) ∧
      (∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ (t : ℕ) (j : Fin (2 * 1)) (m : Fin 2) (n : ℕ), 1 ≤ n →
        ∫ ω, Y t j m n ω ∂P = μ m n) ∧
      0 ≤ dynamicStochasticExpectedRegret P μ K_seq kStar_seq 12300 rPol ∧
      dynamicStochasticExpectedRegret P μ K_seq kStar_seq 12300 rPol ≤
        dynamicRegretBoundTwoSidedLog2 2 1 4096 32 12300 1 +
          (2 : ℝ) * (1 : ℝ) * (Real.sqrt (2 * 12300) + 1) * 4096 ∧
      0 ≤ dynamicStochasticExpectedRegret P μ K_seq kStar_seq 12300 rBc ∧
      dynamicStochasticExpectedRegret P μ K_seq kStar_seq 12300 rBc ≤
        dynamicRegretBoundTwoSidedLog2 2 1 4096 32 12300 1 +
          (2 : ℝ) * (1 : ℝ) * (Real.sqrt (2 * 12300) + 1) * 4096 := by
  let K_seq : ℕ → ℕ := fun t ↦ if t = 0 then 0 else 1
  have hK_seq : ∀ t, K_seq t ≤ 2 * 1 := fun t ↦ by dsimp [K_seq]; split_ifs <;> omega
  let kOpt1 : Fin 2 → ℕ := fun m ↦ if m = 0 then 1 else 0
  let kStar_seq : ℕ → Fin 2 → ℕ := fun t ↦ if t = 0 then (fun _ ↦ 0) else kOpt1
  have hμ := isChannelMeanReward_nonvacuousMean
  have hRew1 : systemReward nonvacuousMean kOpt1 = 1 / 2 := by
    simp [systemReward_def, Fin.sum_univ_two, kOpt1, nonvacuousMean_def]
  have hRewNe : ∀ k : Fin 2 → ℕ, IsFeasibleConfig 1 k → k ≠ kOpt1 →
      systemReward nonvacuousMean k = 0 := by
    intro k hk hne
    have hkSum : k 0 + k 1 = 1 := by simpa [isFeasibleConfig_iff, Fin.sum_univ_two] using hk
    have hk0 : k 0 = 0 := by
      by_contra hpos
      apply hne; ext m; fin_cases m <;> simp [kOpt1] <;> omega
    simp [systemReward_def, Fin.sum_univ_two, hk0, nonvacuousMean_def]
  have hkOpt1 : IsOptimalConfig 1 nonvacuousMean kOpt1 := by
    rw [isOptimalConfig_iff, hRew1]
    refine ⟨by rw [isFeasibleConfig_iff]; decide, fun k hk ↦ ?_⟩
    by_cases hEq : k = kOpt1
    · subst hEq; rw [hRew1]
    · rw [hRewNe k hk hEq]; norm_num
  have hkStar_seq : ∀ t, IsOptimalConfig (K_seq t) nonvacuousMean (kStar_seq t) := by
    intro t; by_cases ht : t = 0
    · subst ht; rw [isOptimalConfig_iff]
      refine ⟨by rw [isFeasibleConfig_iff]; decide, fun k hk ↦ ?_⟩
      have hle := systemReward_le_users hμ hk
      simpa [systemReward_def, kStar_seq] using hle
    · simpa [K_seq, kStar_seq, ht] using hkOpt1
  have hSdiff : (Finset.Icc 1 2 : Finset ℕ) \ ({1} : Finset ℕ) = {2} := by decide
  have hT_low : superEpochOffsetNat 4096 2 ≤ 12300 := by rw [superEpochOffsetNat_def]; decide
  have hT_high_lt : 12300 < superEpochOffsetNat 4096 (2 + 1) := by
    rw [superEpochOffsetNat_def]; decide
  have hStat : ∀ i ∈ (Finset.Icc 1 2 : Finset ℕ) \ ({1} : Finset ℕ),
      ∀ t ∈ superEpochSlotsSet 4096 i, K_seq t = 1 := by
    intro i hi t ht
    rw [hSdiff, Finset.mem_singleton] at hi; subst hi
    have hOff1 : superEpochOffsetNat 4096 (2 - 1) = 4096 := by rw [superEpochOffsetNat_def]; decide
    have ht0 : t ≠ 0 := by rw [superEpochSlotsSet_def, hOff1, Finset.mem_Ico] at ht; omega
    simp [K_seq, ht0]
  have hUnique1 : ∀ k : Fin 2 → ℕ, IsOptimalConfig 1 nonvacuousMean k → k = kOpt1 := by
    intro k hkOpt
    by_contra hne
    have hEq := hkOpt.systemReward_eq hkOpt1
    rw [hRewNe k hkOpt.isFeasibleConfig hne, hRew1] at hEq; norm_num at hEq
  have hJ1 : (0 : ℝ) < systemReward nonvacuousMean kOpt1 := by rw [hRew1]; norm_num
  have hGap1 : ∀ k : Fin 2 → ℕ, IsFeasibleConfig 1 k → ¬IsOptimalConfig 1 nonvacuousMean k →
      systemReward nonvacuousMean k ≤ 0 :=
    fun k hk hnot ↦ (hRewNe k hk (fun h ↦ hnot (h ▸ hkOpt1))).le
  have hDelta1 : rewardGapDelta 2 1 (systemReward nonvacuousMean kOpt1) 0 = 1 / 8 := by
    rw [hRew1, rewardGapDelta_def]; norm_num
  have hSample1 : estimationSampleSize
      (rewardGapDelta 2 1 (systemReward nonvacuousMean kOpt1) 0) ≤ (32 : ℝ) := by
    rw [hDelta1, estimationSampleSize_def]; norm_num
  have hEstLog2 : superEpochEstimationBoundLog2 2 1 4096
      (rewardGapDelta 2 1 (systemReward nonvacuousMean kOpt1) 0) < 4096 := by
    rw [superEpochEstimationBoundLog2_def, hDelta1,
      show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  have hEstLn : superEpochEstimationBound 2 1 4096
      (rewardGapDelta 2 1 (systemReward nonvacuousMean kOpt1) 0) < 4096 := by
    have hlog2_lt : Real.log 2 < 1 := by
      simpa using Real.log_lt_log (by norm_num) Real.exp_one_gt_two
    have hlog4096 : Real.log 4096 = 12 * Real.log 2 := by
      rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [superEpochEstimationBound_def, hDelta1, hlog4096]
    norm_num
    linarith
  have hActiveLen : (activeEstBlocks 1 2 1).length = 2 := by
    have hle := activeEstBlocks_length_le 1 2 1
    have hge := mul_le_activeEstBlocks_length (K := 1) (M := 2) (N := 1) le_rfl le_rfl
    omega
  have hActiveSlots : activeEstSlots 1 2 1 32 < 2 * 4096 := by
    rw [activeEstSlots_def, hActiveLen]
    decide
  have hEp1 : epochOffset (activeEstSlots 1 2 1 32) 1 < 2 * 4096 := by
    rw [epochOffset_eq, activeEstSlots_def, hActiveLen]
    decide
  have hMeas : ∀ t' j' m' n', AEMeasurable (dynNonvacuousProcess t' j' m' n')
      dynNonvacuousMeasure :=
    fun t' j' m' n' ↦ (measurable_dynNonvacuousProcess t' j' m' n').aemeasurable
  have hMean : ∀ (t : ℕ) (j : Fin (2 * 1)) (m : Fin 2) (n : ℕ), 1 ≤ n →
      ∫ ω, dynNonvacuousProcess t j m n ω ∂dynNonvacuousMeasure = nonvacuousMean m n :=
    fun t j m _ hn ↦ integral_dynNonvacuousProcess t j m hn
  have hNonneg := dynamicStochasticExpectedRegret_dynamicPolicyReward_nonneg
    dynNonvacuousMeasure 4096 32 1 12300 (by decide) (by decide) hμ hK_seq hkStar_seq
    dynNonvacuousProcess iIndepFun_dynNonvacuousProcess hMeas dynNonvacuousProcess_mem_Icc
    (fun t _ ↦ hMean t)
  have hUpper := theorem2_dynamicStochasticExpectedRegret_any_horizon
    dynNonvacuousMeasure 32 1 4096 2 12300 (κT := 1) (Er := {1}) (K_sup := fun _ ↦ 1)
    (kStar_sup := fun _ ↦ kOpt1) (J2_sup := fun _ ↦ 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hT_low hT_high_lt.le hμ hK_seq hkStar_seq (by decide) (by norm_num) hStat
    (fun _ _ _ ↦ hkOpt1) (fun _ _ _ ↦ hUnique1) (fun _ _ _ ↦ hJ1) (fun _ _ _ ↦ hGap1)
    (fun _ _ _ ↦ hSample1) dynNonvacuousProcess iIndepFun_dynNonvacuousProcess hMeas
    dynNonvacuousProcess_mem_Icc (fun t _ ↦ hMean t)
  have hNonnegBc := dynamicStochasticExpectedRegret_epochBroadcastDynamicReward_nonneg
    dynNonvacuousMeasure 4096 32 1 12300 (by decide) (by decide) hμ hK_seq hkStar_seq
    dynNonvacuousProcess iIndepFun_dynNonvacuousProcess hMeas dynNonvacuousProcess_mem_Icc
    (fun t _ ↦ hMean t)
  have hUpperBc := theorem2_epochBroadcast_dynamicStochasticExpectedRegret_any_horizon
    dynNonvacuousMeasure 32 1 4096 2 12300 (κT := 1) (Er := {1}) (K_sup := fun _ ↦ 1)
    (kStar_sup := fun _ ↦ kOpt1) (J2_sup := fun _ ↦ 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hT_low hT_high_lt.le hμ hK_seq hkStar_seq (by decide) (by norm_num) hStat
    (fun _ _ _ ↦ hkOpt1) (fun _ _ _ ↦ hUnique1) (fun _ _ _ ↦ hJ1) (fun _ _ _ ↦ hGap1)
    (fun _ _ _ ↦ hSample1) dynNonvacuousProcess iIndepFun_dynNonvacuousProcess hMeas
    dynNonvacuousProcess_mem_Icc (fun t _ ↦ hMean t)
  exact ⟨K_seq, hK_seq, kStar_seq, {1}, fun _ ↦ 1, fun _ ↦ kOpt1, fun _ ↦ 0,
    isProbabilityMeasure_dynNonvacuousMeasure, variance_dynNonvacuousProcess,
    hT_low, hT_high_lt, hμ, hkStar_seq, rfl, rfl, by decide, by norm_num, by decide, hStat,
    fun _ _ _ ↦ hkOpt1, fun _ _ _ ↦ hUnique1, fun _ _ _ ↦ hJ1, fun _ _ _ ↦ hGap1,
    fun _ _ _ ↦ hSample1, fun _ _ _ ↦ ⟨hEstLog2, hEstLn⟩, hActiveSlots, hEp1,
    iIndepFun_dynNonvacuousProcess, hMeas, dynNonvacuousProcess_mem_Icc,
    hMean, hNonneg, by simpa using hUpper, hNonnegBc, by simpa using hUpperBc⟩

end Papers.arxiv_2101_04388
