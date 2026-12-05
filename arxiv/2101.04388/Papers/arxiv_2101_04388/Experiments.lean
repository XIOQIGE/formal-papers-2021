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

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2101_04388.BenchmarkSystem
public import Papers.arxiv_2101_04388.EpochSchedule
public import Papers.arxiv_2101_04388.StaticRegret
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Section VI Random Baseline and End-to-End Benchmark Non-Vacuity

This module formalizes the uniform-at-random multi-user channel selection baseline comparison and
the infinite-horizon product-measure instantiation of Theorem 1 on the $K = 10$, $M = 6$, $N = 3$
uniform-reward benchmark from Section VI of Meghana Bande, Akshayaa Magesh, and Venugopal V.
Veeravalli, *Dynamic Spectrum Access using Stochastic Multi-User Bandits* (`arXiv:2101.04388v1`),
in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04388».randomActionMeasure`,
  `Papers.«arxiv-2101.04388».randomPolicyPerSlotRegret`,
  `Papers.«arxiv-2101.04388».randomPolicyPerSlotRegret_pos`,
  `Papers.«arxiv-2101.04388».randomPolicyCumulativeRegret`, and
  `Papers.«arxiv-2101.04388».tendsto_staticBound_div_randomPolicyCumulativeRegret_zero`:
  uniform-at-random channel selection baseline with strictly positive per-slot regret, linear
  cumulative regret, and asymptotic dominance by Algorithm 1.
* `Papers.«arxiv-2101.04388».clampUnit`,
  `Papers.«arxiv-2101.04388».experimentSlotMeasure`,
  `Papers.«arxiv-2101.04388».experimentProbabilityMeasure`,
  `Papers.«arxiv-2101.04388».experimentRewardProcess`, and
  `Papers.«arxiv-2101.04388».experiment_joint_nonvacuity`: infinite-horizon i.i.d. uniform reward
  product space unconditionally instantiating `theorem1_stochasticExpectedRegret_le_two_sided_logb2`
  and `tendsto_decentralizedPolicy_regret_div_atTop_zero`.

## Source correspondence

* Section VI (`ref.tex`, lines 250–253) and Fig. 1 (`ref.tex`, `\label{fig:regret}`, lines 210–215):
  benchmark parameters $K = 10$, $M = 6$, $N = 3$, uniform reward distributions with variance
  $0.01$ and means in $[0, 1]$, linear regret of uniform random selection, and sub-linear regret of
  Algorithm 1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_04388

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Uniform-at-Random Multi-User Baseline Policy (Section VI, Fig. 1) -/

private noncomputable def uniformFin6Measure : Measure (Fin 6) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin 6))

private instance : IsProbabilityMeasure uniformFin6Measure := by
  constructor
  rw [uniformFin6Measure, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Product uniform distribution over action profiles `Fin 10 → Fin 6`, modeling the Section VI
naive baseline where each of the $K = 10$ users independently chooses a channel uniformly at random
from $M = 6$ channels. -/
noncomputable def randomActionMeasure : Measure (Fin 10 → Fin 6) :=
  Measure.pi (fun _ : Fin 10 ↦ uniformFin6Measure)

lemma randomActionMeasure_def :
    randomActionMeasure =
      Measure.pi (fun _ : Fin 10 ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 6))) := by
  rfl

private lemma randomActionMeasure_eq_pi :
    randomActionMeasure = Measure.pi (fun _ : Fin 10 ↦ uniformFin6Measure) := by
  rfl

/-- `randomActionMeasure` is a probability measure on `Fin 10 → Fin 6`. -/
instance isProbabilityMeasure_randomActionMeasure :
    IsProbabilityMeasure randomActionMeasure := by
  rw [randomActionMeasure_eq_pi]
  infer_instance

/-- Expected per-slot system regret incurred by the uniform-at-random baseline policy on the
Section VI benchmark. -/
noncomputable def randomPolicyPerSlotRegret : ℝ :=
  systemReward experimentMeanReward experimentOptimalConfig -
    ∫ a, systemReward experimentMeanReward (channelOccupancy a) ∂randomActionMeasure

lemma randomPolicyPerSlotRegret_def :
    randomPolicyPerSlotRegret =
      systemReward experimentMeanReward experimentOptimalConfig -
        ∫ a, systemReward experimentMeanReward (channelOccupancy a) ∂randomActionMeasure := by
  rfl

/-- Cumulative expected regret of the stationary uniform-at-random baseline over horizon $T$. -/
noncomputable def randomPolicyCumulativeRegret (T : ℕ) : ℝ :=
  ∑ _t ∈ Finset.range T, randomPolicyPerSlotRegret

lemma randomPolicyCumulativeRegret_eq_mul (T : ℕ) :
    randomPolicyCumulativeRegret T = randomPolicyPerSlotRegret * (T : ℝ) := by
  rw [randomPolicyCumulativeRegret, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- The uniform-at-random baseline incurs strictly positive expected per-slot regret. -/
theorem randomPolicyPerSlotRegret_pos : 0 < randomPolicyPerSlotRegret := by
  let a₀ : Fin 10 → Fin 6 := fun _ ↦ 0
  have hOcc0 : channelOccupancy a₀ 0 = 10 := by
    rw [channelOccupancy_def]
    simp [a₀]
  have hOccNe : ∀ m : Fin 6, m ≠ 0 → channelOccupancy a₀ m = 0 := by
    intro m hm
    rw [channelOccupancy_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    exact hm.symm
  have hRew0 : systemReward experimentMeanReward (channelOccupancy a₀) = 0 := by
    rw [systemReward_def]
    refine Finset.sum_eq_zero (fun m _ ↦ ?_)
    by_cases hm : m = 0
    · subst hm
      rw [hOcc0, isChannelMeanReward_experimentMeanReward.eq_zero_of_ge 0 (by omega), mul_zero]
    · rw [hOccNe m hm, Nat.cast_zero, zero_mul]
  have hOpt := isOptimalConfig_experimentOptimalConfig
  have hGapLe : ∀ a : Fin 10 → Fin 6,
      0 ≤ systemReward experimentMeanReward experimentOptimalConfig -
        systemReward experimentMeanReward (channelOccupancy a) :=
    fun a ↦ sub_nonneg.mpr (hOpt.systemReward_le (isFeasibleConfig_channelOccupancy a))
  have hSubInt : randomPolicyPerSlotRegret =
      ∫ a, (systemReward experimentMeanReward experimentOptimalConfig -
        systemReward experimentMeanReward (channelOccupancy a)) ∂randomActionMeasure := by
    rw [randomPolicyPerSlotRegret_def,
      integral_sub (integrable_const _) (Integrable.of_finite),
      integral_const, probReal_univ, one_smul]
  rw [hSubInt, integral_fintype Integrable.of_finite]
  have hTerm0 : 0 < randomActionMeasure.real {a₀} •
      (systemReward experimentMeanReward experimentOptimalConfig -
        systemReward experimentMeanReward (channelOccupancy a₀)) := by
    rw [smul_eq_mul, hRew0, sub_zero, systemReward_experimentOptimalConfig]
    have hSingle0 : uniformFin6Measure ({0} : Set (Fin 6)) = (6 : ℝ≥0∞)⁻¹ := by
      rw [uniformFin6Measure, Measure.uniformOfFinset_apply]
      simp only [Set.mem_singleton_iff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
        Finset.card_singleton, Nat.cast_one, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
        one_div]
    have hMass : randomActionMeasure {a₀} = ((6 : ℝ≥0∞)⁻¹) ^ 10 := by
      rw [randomActionMeasure_eq_pi, ← Set.univ_pi_singleton, Measure.pi_pi]
      simp only [a₀, hSingle0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hMassReal : randomActionMeasure.real {a₀} = (1 / 6 : ℝ) ^ 10 := by
      rw [Measure.real, hMass, ENNReal.toReal_pow, ENNReal.toReal_inv]
      norm_num
    rw [hMassReal]
    positivity
  have hAllNonneg : ∀ a ∈ (Finset.univ : Finset (Fin 10 → Fin 6)),
      0 ≤ randomActionMeasure.real {a} •
        (systemReward experimentMeanReward experimentOptimalConfig -
          systemReward experimentMeanReward (channelOccupancy a)) := by
    intro a _
    rw [smul_eq_mul]
    exact mul_nonneg measureReal_nonneg (hGapLe a)
  exact lt_of_lt_of_le hTerm0 (Finset.single_le_sum hAllNonneg (Finset.mem_univ a₀))

/-- Asymptotic dominance of Algorithm 1 over the uniform-at-random baseline (Section VI, Fig. 1):
the ratio of `staticTotalRegretBoundTwoSidedLog2` to `randomPolicyCumulativeRegret T` tends to $0$
as $T \to \infty$. -/
theorem tendsto_staticBound_div_randomPolicyCumulativeRegret_zero :
    Tendsto (fun T : ℕ ↦
      staticTotalRegretBoundTwoSidedLog2 10 6 3 64800 (T : ℝ) /
        randomPolicyCumulativeRegret T) atTop (𝓝 0) := by
  have hSub :=
    (tendsto_staticTotalRegretBoundTwoSidedLog2_div_atTop 10 6 3 64800).comp
      tendsto_natCast_atTop_atTop
  have hScaled := hSub.div_const randomPolicyPerSlotRegret
  rw [zero_div] at hScaled
  refine hScaled.congr (fun T ↦ ?_)
  rw [randomPolicyCumulativeRegret_eq_mul]
  dsimp only [Function.comp_apply]
  rw [div_div, mul_comm (T : ℝ) randomPolicyPerSlotRegret]

/-! ### Infinite-Horizon Product Space and End-to-End Joint Non-Vacuity -/

/-- Clamping map projecting `ℝ` onto `[0, 1]`, equal to the identity on `[0, 1]`. -/
def clampUnit (x : ℝ) : ℝ :=
  max 0 (min 1 x)

lemma clampUnit_def (x : ℝ) : clampUnit x = max 0 (min 1 x) := by rfl

lemma measurable_clampUnit : Measurable clampUnit := by
  have hEq : clampUnit = fun x : ℝ ↦ max 0 (min 1 x) := rfl
  rw [hEq]
  fun_prop

lemma clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [clampUnit_def, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clampUnit_eq_self {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clampUnit x = x := by
  rw [clampUnit_def, min_eq_right hx.2, max_eq_right hx.1]

private lemma clampUnit_ae_eq_id {μ : ℝ} (hlo : 1 / 5 ≤ μ) (hhi : μ ≤ 4 / 5) :
    clampUnit =ᵐ[uniformRewardMeasure μ] (id : ℝ → ℝ) := by
  have hMem : ∀ᵐ x ∂(uniformRewardMeasure μ), x ∈ uniformRewardSupport μ := by
    rw [uniformRewardMeasure_def, uniformRewardSupport_def]
    exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  filter_upwards [hMem] with x hx
  exact clampUnit_eq_self (uniformRewardSupport_subset_Icc hlo hhi hx)

/-- Single-slot product measure on `Fin 10 × Fin 6 × Fin 3 → ℝ` assigning independent continuous
uniform distributions of variance $0.01$ and mean `experimentMeanReward m (n + 1)` to every
user-channel-occupancy coordinate. -/
noncomputable def experimentSlotMeasure : Measure (Fin 10 × Fin 6 × Fin 3 → ℝ) :=
  Measure.pi (fun idx : Fin 10 × Fin 6 × Fin 3 ↦
    uniformRewardMeasure (experimentMeanReward idx.2.1 (idx.2.2.1 + 1)))

lemma experimentSlotMeasure_def :
    experimentSlotMeasure =
      Measure.pi (fun idx : Fin 10 × Fin 6 × Fin 3 ↦
        uniformRewardMeasure (experimentMeanReward idx.2.1 (idx.2.2.1 + 1))) := by
  rfl

/-- `experimentSlotMeasure` is a probability measure. -/
instance isProbabilityMeasure_experimentSlotMeasure :
    IsProbabilityMeasure experimentSlotMeasure := by
  rw [experimentSlotMeasure_def]
  infer_instance

/-- Infinite-horizon product probability measure `Measure.infinitePi` over `ℕ` independent time
slots, each distributed according to `experimentSlotMeasure`. -/
noncomputable def experimentProbabilityMeasure :
    Measure (ℕ → Fin 10 × Fin 6 × Fin 3 → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ experimentSlotMeasure)

lemma experimentProbabilityMeasure_def :
    experimentProbabilityMeasure =
      Measure.infinitePi (fun _ : ℕ ↦ experimentSlotMeasure) := by
  rfl

/-- `experimentProbabilityMeasure` is a probability measure. -/
instance isProbabilityMeasure_experimentProbabilityMeasure :
    IsProbabilityMeasure experimentProbabilityMeasure := by
  rw [experimentProbabilityMeasure_def]
  infer_instance

/-- Stochastic reward process `Y : ℕ → Fin 10 → Fin 6 → ℕ → Ω → ℝ` on the infinite-horizon product
space, clamping active draws $1 \le n \le 3$ to $[0, 1]$ (almost everywhere equal to the raw
uniform draws) and returning $0$ for $n = 0$ or $n \ge 4$. -/
def experimentRewardProcess (t : ℕ) (j : Fin 10) (m : Fin 6) (n : ℕ)
    (ω : ℕ → Fin 10 × Fin 6 × Fin 3 → ℝ) : ℝ :=
  if hn : 1 ≤ n ∧ n ≤ 3 then
    clampUnit (ω t (j, m, ⟨n - 1, by omega⟩))
  else
    0

lemma experimentRewardProcess_def (t : ℕ) (j : Fin 10) (m : Fin 6) (n : ℕ)
    (ω : ℕ → Fin 10 × Fin 6 × Fin 3 → ℝ) :
    experimentRewardProcess t j m n ω =
      if hn : 1 ≤ n ∧ n ≤ 3 then
        clampUnit (ω t (j, m, ⟨n - 1, by omega⟩))
      else
        0 := by
  rfl

lemma experimentRewardProcess_mem_Icc (t : ℕ) (j : Fin 10) (m : Fin 6) (n : ℕ)
    (ω : ℕ → Fin 10 × Fin 6 × Fin 3 → ℝ) :
    experimentRewardProcess t j m n ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [experimentRewardProcess_def]
  split_ifs
  · exact clampUnit_mem_Icc _
  · exact ⟨le_rfl, zero_le_one⟩

lemma measurable_experimentRewardProcess (t : ℕ) (j : Fin 10) (m : Fin 6) (n : ℕ) :
    Measurable (experimentRewardProcess t j m n) := by
  have hEq : experimentRewardProcess t j m n =
      if hn : 1 ≤ n ∧ n ≤ 3 then
        fun ω ↦ clampUnit (ω t (j, m, ⟨n - 1, by omega⟩))
      else
        fun _ ↦ (0 : ℝ) := by
    ext ω
    rw [experimentRewardProcess_def]
    split_ifs <;> rfl
  rw [hEq]
  split_ifs
  · exact measurable_clampUnit.comp
      ((measurable_pi_apply (j, m, (⟨n - 1, by omega⟩ : Fin 3))).comp (measurable_pi_apply t))
  · exact measurable_const

lemma iIndepFun_experimentRewardProcess :
    ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin 10) (m : Fin 6) (n : Fin 3) ↦
        experimentRewardProcess t j m (n.1 + 1) ω) experimentProbabilityMeasure := by
  let proj : (Fin 10 × Fin 6 × Fin 3 → ℝ) → Fin 10 → Fin 6 → Fin 3 → ℝ :=
    fun slot j m n ↦ clampUnit (slot (j, m, n))
  have hProjMeas : Measurable proj :=
    measurable_pi_iff.mpr (fun j ↦ measurable_pi_iff.mpr (fun m ↦
      measurable_pi_iff.mpr (fun n ↦
        measurable_clampUnit.comp (measurable_pi_apply (j, m, n)))))
  have hIndep := ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ experimentSlotMeasure) (X := fun _ ↦ proj) (fun _ ↦ hProjMeas)
  have hEq : (fun t ω (j : Fin 10) (m : Fin 6) (n : Fin 3) ↦
        experimentRewardProcess t j m (n.1 + 1) ω) =
      fun t ω ↦ proj (ω t) := by
    funext t ω j m n
    rw [experimentRewardProcess_def]
    have hCond : 1 ≤ n.1 + 1 ∧ n.1 + 1 ≤ 3 := ⟨Nat.succ_pos _, Nat.succ_le_of_lt n.2⟩
    dsimp only [proj]
    split_ifs
    have hFin : (⟨n.1 + 1 - 1, by omega⟩ : Fin 3) = n := by ext; simp
    rw [hFin]
  rw [hEq, experimentProbabilityMeasure_def]
  exact hIndep

private lemma hasLaw_rawCoord (t : ℕ) (j : Fin 10) (m : Fin 6) (n : Fin 3) :
    HasLaw (fun ω : ℕ → Fin 10 × Fin 6 × Fin 3 → ℝ ↦ ω t (j, m, n))
      (uniformRewardMeasure (experimentMeanReward m (n.1 + 1)))
      experimentProbabilityMeasure := by
  have h1 : MeasurePreserving (Function.eval t) experimentProbabilityMeasure
      experimentSlotMeasure := by
    rw [experimentProbabilityMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ experimentSlotMeasure) t
  have h2 : MeasurePreserving (Function.eval (j, m, n)) experimentSlotMeasure
      (uniformRewardMeasure (experimentMeanReward m (n.1 + 1))) := by
    rw [experimentSlotMeasure_def]
    exact measurePreserving_eval
      (fun idx : Fin 10 × Fin 6 × Fin 3 ↦
        uniformRewardMeasure (experimentMeanReward idx.2.1 (idx.2.2.1 + 1))) (j, m, n)
  exact (h2.comp h1).hasLaw

private lemma hasLaw_experimentRewardProcess (t : ℕ) (j : Fin 10) (m : Fin 6) {n : ℕ}
    (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    HasLaw (experimentRewardProcess t j m n)
      (uniformRewardMeasure (experimentMeanReward m n)) experimentProbabilityMeasure := by
  let nFin : Fin 3 := ⟨n - 1, by omega⟩
  have hnEq : nFin.1 + 1 = n := by dsimp [nFin]; omega
  have hLawRaw := hasLaw_rawCoord t j m nFin
  rw [hnEq] at hLawRaw
  have hBnd := experimentMeanReward_mem_Icc_of_le_three m hn1 hn3
  have hClampLaw : HasLaw (clampUnit ∘ fun ω : ℕ → Fin 10 × Fin 6 × Fin 3 → ℝ ↦ ω t (j, m, nFin))
      (uniformRewardMeasure (experimentMeanReward m n)) experimentProbabilityMeasure := by
    have hIdLaw : HasLaw clampUnit (uniformRewardMeasure (experimentMeanReward m n))
        (uniformRewardMeasure (experimentMeanReward m n)) :=
      HasLaw.id.congr (clampUnit_ae_eq_id hBnd.1 hBnd.2)
    exact hIdLaw.comp hLawRaw
  have hFunEq : experimentRewardProcess t j m n =
      clampUnit ∘ fun ω : ℕ → Fin 10 × Fin 6 × Fin 3 → ℝ ↦ ω t (j, m, nFin) := by
    ext ω
    rw [experimentRewardProcess_def, Function.comp_apply]
    have hCond : 1 ≤ n ∧ n ≤ 3 := ⟨hn1, hn3⟩
    split_ifs
    rfl
  rwa [hFunEq]

/-- For every slot $t$, user $j$, channel $m$, and active occupancy $1 \le n \le 3$, the clamped
reward `experimentRewardProcess t j m n` has the continuous uniform distribution on
`uniformRewardSupport (experimentMeanReward m n)` with variance $0.01$. -/
theorem isUniform_experimentRewardProcess (t : ℕ) (j : Fin 10) (m : Fin 6) {n : ℕ}
    (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    MeasureTheory.pdf.IsUniform (experimentRewardProcess t j m n)
      (uniformRewardSupport (experimentMeanReward m n))
      experimentProbabilityMeasure volume := by
  rw [uniformRewardSupport_def]
  have hLaw := hasLaw_experimentRewardProcess t j m hn1 hn3
  rw [uniformRewardMeasure_def] at hLaw
  exact TauCeti.Probability.isUniform_of_hasLaw_uniformMeasure hLaw

/-- Every active reward `experimentRewardProcess t j m n` ($1 \le n \le 3$) has variance
$1 / 100 = 0.01$ under `experimentProbabilityMeasure`. -/
theorem variance_experimentRewardProcess (t : ℕ) (j : Fin 10) (m : Fin 6) {n : ℕ}
    (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    ProbabilityTheory.variance (experimentRewardProcess t j m n)
      experimentProbabilityMeasure = 1 / 100 := by
  rw [(hasLaw_experimentRewardProcess t j m hn1 hn3).variance_eq,
    variance_id_uniformRewardMeasure]

/-- For every slot $t$, user $j$, channel $m$, and occupancy $n \ge 1$, the expected reward under
`experimentProbabilityMeasure` equals `experimentMeanReward m n`. -/
theorem integral_experimentRewardProcess (t : ℕ) (j : Fin 10) (m : Fin 6) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, experimentRewardProcess t j m n ω ∂experimentProbabilityMeasure =
      experimentMeanReward m n := by
  by_cases hn3 : n ≤ 3
  · rw [(hasLaw_experimentRewardProcess t j m hn hn3).integral_eq,
      integral_id_uniformRewardMeasure]
  · have hEq0 : experimentRewardProcess t j m n = fun _ ↦ 0 := by
      ext ω
      rw [experimentRewardProcess_def]
      exact dite_eq_right_iff.mpr (fun h ↦ False.elim (hn3 h.2))
    rw [hEq0, integral_zero,
      isChannelMeanReward_experimentMeanReward.eq_zero_of_ge m (by omega)]

/-- **End-to-end joint non-vacuity on the Section VI benchmark**: on the concrete infinite-horizon
product probability space `(ℕ → Fin 10 × Fin 6 × Fin 3 → ℝ, experimentProbabilityMeasure)` with
i.i.d. uniform rewards of variance $0.01$ and means `experimentMeanReward`, all hypotheses of
Theorem 1 hold jointly, yielding the explicit logarithmic expected regret upper bound for every
horizon $T \in \mathbb{N}$ and sub-linear time-averaged expected regret as $T \to \infty$, while
the uniform-at-random baseline incurs strictly positive linear regret. -/
theorem experiment_joint_nonvacuity (Tx : ℕ) :
    IsProbabilityMeasure experimentProbabilityMeasure ∧
      (∀ (t : ℕ) (j : Fin 10) (m : Fin 6) (n : ℕ), 1 ≤ n → n ≤ 3 →
        MeasureTheory.pdf.IsUniform (experimentRewardProcess t j m n)
          (uniformRewardSupport (experimentMeanReward m n))
          experimentProbabilityMeasure volume ∧
        ProbabilityTheory.variance (experimentRewardProcess t j m n)
          experimentProbabilityMeasure = 1 / 100) ∧
      0 < randomPolicyPerSlotRegret ∧
      (∀ T : ℕ,
        0 ≤ stochasticExpectedRegret experimentProbabilityMeasure experimentMeanReward
            experimentOptimalConfig T
            (decentralizedPolicyReward experimentRewardProcess 0 3 64800 Tx
              (by decide) (by decide) (by decide)) ∧
        stochasticExpectedRegret experimentProbabilityMeasure experimentMeanReward
            experimentOptimalConfig T
            (decentralizedPolicyReward experimentRewardProcess 0 3 64800 Tx
              (by decide) (by decide) (by decide)) ≤
          staticTotalRegretBoundTwoSidedLog2 10 6 3 64800 (T : ℝ)) ∧
      Tendsto (fun T : ℕ ↦
        stochasticExpectedRegret experimentProbabilityMeasure experimentMeanReward
          experimentOptimalConfig T
          (decentralizedPolicyReward experimentRewardProcess 0 3 64800 Tx
            (by decide) (by decide) (by decide)) / (T : ℝ)) atTop (𝓝 0) := by
  have hOpt := isOptimalConfig_experimentOptimalConfig
  have hGap : ∀ k : Fin 6 → ℕ, IsFeasibleConfig 10 k →
      ¬IsOptimalConfig 10 experimentMeanReward k →
        systemReward experimentMeanReward k ≤ 71 / 10 := by
    intro k hk hnot
    refine systemReward_le_of_ne_experimentOptimalConfig hk (fun hEq ↦ hnot (hEq ▸ hOpt))
  have hJ : (71 / 10 : ℝ) < systemReward experimentMeanReward experimentOptimalConfig := by
    rw [systemReward_experimentOptimalConfig]
    norm_num
  have hSample :
      estimationSampleSize (rewardGapDelta 6 3
        (systemReward experimentMeanReward experimentOptimalConfig) (71 / 10)) ≤
        ((64800 : ℕ) : ℝ) := by
    rw [systemReward_experimentOptimalConfig, rewardGapDelta_experiment,
      estimationSampleSize_experiment]
    norm_num
  refine ⟨isProbabilityMeasure_experimentProbabilityMeasure, fun t j m n hn1 hn3 ↦
      ⟨isUniform_experimentRewardProcess t j m hn1 hn3,
        variance_experimentRewardProcess t j m hn1 hn3⟩,
    randomPolicyPerSlotRegret_pos, ?_, ?_⟩
  · intro T
    exact ⟨stochasticExpectedRegret_decentralizedPolicyReward_nonneg experimentProbabilityMeasure
        64800 Tx T (by decide) (by decide) (by decide)
        isChannelMeanReward_experimentMeanReward hOpt experimentRewardProcess
        iIndepFun_experimentRewardProcess
        (fun t' j' m' n' ↦ (measurable_experimentRewardProcess t' j' m' n').aemeasurable)
        experimentRewardProcess_mem_Icc
        (fun t _ j m n hn ↦ integral_experimentRewardProcess t j m hn),
      theorem1_stochasticExpectedRegret_le_two_sided_logb2 experimentProbabilityMeasure
        64800 Tx T (by decide) (by decide) (by decide) (by decide) (by decide)
        isChannelMeanReward_experimentMeanReward hOpt
        (fun k hk ↦ eq_experimentOptimalConfig_of_isOptimalConfig hk)
        hJ hGap hSample experimentRewardProcess iIndepFun_experimentRewardProcess
        (fun t' j' m' n' ↦ (measurable_experimentRewardProcess t' j' m' n').aemeasurable)
        experimentRewardProcess_mem_Icc
        (fun t _ j m n hn ↦ integral_experimentRewardProcess t j m hn)⟩
  · exact tendsto_decentralizedPolicy_regret_div_atTop_zero experimentProbabilityMeasure
      64800 Tx (by decide) (by decide) (by decide) (by decide) (by decide)
      isChannelMeanReward_experimentMeanReward hOpt
      (fun k hk ↦ eq_experimentOptimalConfig_of_isOptimalConfig hk)
      hJ hGap hSample experimentRewardProcess iIndepFun_experimentRewardProcess
      (fun t' j' m' n' ↦ (measurable_experimentRewardProcess t' j' m' n').aemeasurable)
      experimentRewardProcess_mem_Icc
      (fun t j m n hn ↦ integral_experimentRewardProcess t j m hn)

end Papers.arxiv_2101_04388
