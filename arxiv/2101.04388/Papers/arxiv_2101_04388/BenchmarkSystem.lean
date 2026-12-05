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
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2101_04388.SystemModel
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Tactic

/-!
# Section VI Benchmark System and Continuous Uniform Reward Distributions

This module formalizes the continuous uniform reward distribution with variance $0.01$ and the
concrete $K = 10$ users, $M = 6$ channels, $N = 3$ capacity experimental benchmark system from
Section VI of Meghana Bande, Akshayaa Magesh, and Venugopal V. Veeravalli, *Dynamic Spectrum Access
using Stochastic Multi-User Bandits* (`arXiv:2101.04388v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04388».uniformHalfWidth`,
  `Papers.«arxiv-2101.04388».uniformRewardSupport`,
  `Papers.«arxiv-2101.04388».uniformRewardMeasure`,
  `Papers.«arxiv-2101.04388».isProbabilityMeasure_uniformRewardMeasure`,
  `Papers.«arxiv-2101.04388».isUniform_uniformRewardMeasure`,
  `Papers.«arxiv-2101.04388».integral_id_uniformRewardMeasure`, and
  `Papers.«arxiv-2101.04388».variance_id_uniformRewardMeasure`: canonical continuous uniform
  distribution `TauCeti.Probability.uniformMeasure` on
  $(\mu - \sqrt{3/100}, \mu + \sqrt{3/100}]$ with mean $\mu$, variance $1/100$, and support
  contained in $[0, 1]$ whenever $\mu \in [1/5, 4/5]$.
* `Papers.«arxiv-2101.04388».experimentMeanReward`,
  `Papers.«arxiv-2101.04388».isChannelMeanReward_experimentMeanReward`,
  `Papers.«arxiv-2101.04388».experimentOptimalConfig`,
  `Papers.«arxiv-2101.04388».isOptimalConfig_experimentOptimalConfig`,
  `Papers.«arxiv-2101.04388».systemReward_le_of_ne_experimentOptimalConfig`,
  `Papers.«arxiv-2101.04388».eq_experimentOptimalConfig_of_isOptimalConfig`,
  `Papers.«arxiv-2101.04388».rewardGapDelta_experiment`, and
  `Papers.«arxiv-2101.04388».estimationSampleSize_experiment`: exact Section VI system with
  $K = 10$, $M = 6$, $N = 3$, unique optimal occupancy $k^* = (2, 2, 2, 2, 1, 1)$ achieving
  $J_1 = 36/5$, second-best upper bound $J_2 = 71/10$, gap $\Delta = 1/360$, and $T_0 = 64800$.

## Source correspondence

* Section VI (`ref.tex`, lines 250–253) and Fig. 1 (`ref.tex`, `\label{fig:regret}`, lines
  210–215): benchmark parameters $K = 10$, $M = 6$, $N = 3$, and continuous uniform reward
  distributions with variance $0.01$ and means in $[0, 1]$. Note that `ref.tex` does not publish the
  exact numerical table of channel means; `experimentMeanReward` instantiates a concrete table
  satisfying all published specifications (means in $[1/5, 4/5]$ so uniform supports lie in
  $[0, 1]$, strictly decreasing in active occupancy $n \in \{1, 2, 3\}$, and zero for $n \ge 4$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_04388

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Continuous Uniform Reward Distribution with Variance $0.01$ -/

/-- Half-width $w = \sqrt{3 / 100}$ of the symmetric uniform distribution with variance $0.01$. -/
noncomputable def uniformHalfWidth : ℝ :=
  Real.sqrt (3 / 100)

lemma uniformHalfWidth_def : uniformHalfWidth = Real.sqrt (3 / 100) := by rfl

lemma uniformHalfWidth_pos : 0 < uniformHalfWidth := by
  rw [uniformHalfWidth_def]
  exact Real.sqrt_pos.mpr (by norm_num)

lemma uniformHalfWidth_sq : uniformHalfWidth ^ 2 = 3 / 100 := by
  rw [uniformHalfWidth_def]
  exact Real.sq_sqrt (by norm_num)

lemma uniformHalfWidth_lt_one_fifth : uniformHalfWidth < 1 / 5 := by
  rw [uniformHalfWidth_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 5)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Support interval $(\mu - w, \mu + w]$ of the variance-$0.01$ uniform reward distribution with
mean $\mu$ (matching `TauCeti.Probability.uniformMeasure`). -/
noncomputable def uniformRewardSupport (μ : ℝ) : Set ℝ :=
  Set.Ioc (μ - uniformHalfWidth) (μ + uniformHalfWidth)

lemma uniformRewardSupport_def (μ : ℝ) :
    uniformRewardSupport μ = Set.Ioc (μ - uniformHalfWidth) (μ + uniformHalfWidth) := by
  rfl

/-- Whenever $\mu \in [1/5, 4/5]$, the support $(\mu - \sqrt{3/100}, \mu + \sqrt{3/100}]$ lies
inside $[0, 1]$. -/
theorem uniformRewardSupport_subset_Icc {μ : ℝ} (hlo : 1 / 5 ≤ μ) (hhi : μ ≤ 4 / 5) :
    uniformRewardSupport μ ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  rw [uniformRewardSupport_def, Set.mem_Ioc] at hx
  have hw := uniformHalfWidth_lt_one_fifth
  exact ⟨by linarith, by linarith⟩

/-- Canonical continuous uniform probability distribution on $(\mu - \sqrt{3/100}, \mu +
\sqrt{3/100}]$ via `TauCeti.Probability.uniformMeasure`. -/
noncomputable def uniformRewardMeasure (μ : ℝ) : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (μ - uniformHalfWidth) (μ + uniformHalfWidth)

lemma uniformRewardMeasure_def (μ : ℝ) :
    uniformRewardMeasure μ =
      TauCeti.Probability.uniformMeasure (μ - uniformHalfWidth) (μ + uniformHalfWidth) := by
  rfl

/-- `uniformRewardMeasure μ` is a probability measure on `ℝ` for every `μ : ℝ`. -/
instance isProbabilityMeasure_uniformRewardMeasure (μ : ℝ) :
    IsProbabilityMeasure (uniformRewardMeasure μ) := by
  rw [uniformRewardMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [uniformHalfWidth_pos])

/-- The identity random variable under `uniformRewardMeasure μ` has the continuous uniform
distribution on `uniformRewardSupport μ` with respect to Lebesgue measure. -/
theorem isUniform_uniformRewardMeasure (μ : ℝ) :
    MeasureTheory.pdf.IsUniform (id : ℝ → ℝ) (uniformRewardSupport μ)
      (uniformRewardMeasure μ) volume := by
  rw [uniformRewardMeasure_def, uniformRewardSupport_def]
  exact TauCeti.Probability.isUniform_of_hasLaw_uniformMeasure
    (HasLaw.id (μ := TauCeti.Probability.uniformMeasure
      (μ - uniformHalfWidth) (μ + uniformHalfWidth)))

/-- The mean of `uniformRewardMeasure μ` equals $\mu$. -/
theorem integral_id_uniformRewardMeasure (μ : ℝ) :
    ∫ x, x ∂(uniformRewardMeasure μ) = μ := by
  rw [uniformRewardMeasure_def,
    TauCeti.Probability.integral_id_uniformMeasure (by linarith [uniformHalfWidth_pos])]
  ring

/-- The variance of `uniformRewardMeasure μ` equals $1 / 100 = 0.01$. -/
theorem variance_id_uniformRewardMeasure (μ : ℝ) :
    ProbabilityTheory.variance (id : ℝ → ℝ) (uniformRewardMeasure μ) = 1 / 100 := by
  rw [uniformRewardMeasure_def,
    TauCeti.Probability.variance_id_uniformMeasure (by linarith [uniformHalfWidth_pos]),
    show μ + uniformHalfWidth - (μ - uniformHalfWidth) = 2 * uniformHalfWidth by ring,
    mul_pow, uniformHalfWidth_sq]
  norm_num

/-! ### Section VI Benchmark System ($K = 10$, $M = 6$, $N = 3$) -/

/-- Concrete mean reward table $\mu : \mathrm{Fin}\,6 \to \mathbb{N} \to \mathbb{R}$ for the
Section VI experimental system ($K = 10$ users, $M = 6$ channels, capacity $N = 3$). Every active
entry ($1 \le n \le 3$) lies in $[1/5, 4/5]$, is strictly decreasing in $n \in \{1, 2, 3\}$, and
vanishes for $n \ge 4$. -/
noncomputable def experimentMeanReward (m : Fin 6) (n : ℕ) : ℝ :=
  if m.1 < 4 then
    match n with
    | 0 => 4 / 5
    | 1 => 4 / 5
    | 2 => 3 / 4
    | 3 => 11 / 20
    | _ + 4 => 0
  else
    match n with
    | 0 => 3 / 5
    | 1 => 3 / 5
    | 2 => 7 / 20
    | 3 => 1 / 5
    | _ + 4 => 0

lemma experimentMeanReward_def (m : Fin 6) (n : ℕ) :
    experimentMeanReward m n =
      if m.1 < 4 then
        match n with
        | 0 => 4 / 5
        | 1 => 4 / 5
        | 2 => 3 / 4
        | 3 => 11 / 20
        | _ + 4 => 0
      else
        match n with
        | 0 => 3 / 5
        | 1 => 3 / 5
        | 2 => 7 / 20
        | 3 => 1 / 5
        | _ + 4 => 0 := by
  rfl

/-- Every active entry ($1 \le n \le 3$) of `experimentMeanReward` lies in $[1/5, 4/5]$. -/
theorem experimentMeanReward_mem_Icc_of_le_three (m : Fin 6) {n : ℕ}
    (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    1 / 5 ≤ experimentMeanReward m n ∧ experimentMeanReward m n ≤ 4 / 5 := by
  rw [experimentMeanReward_def]
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  split_ifs <;> (rcases hcases with rfl | rfl | rfl <;> norm_num)

/-- On every channel $m \in \mathrm{Fin}\,6$, `experimentMeanReward m` is strictly decreasing across
$n \in \{1, 2, 3\}$. -/
theorem experimentMeanReward_strictAnti_on_active (m : Fin 6) :
    experimentMeanReward m 3 < experimentMeanReward m 2 ∧
      experimentMeanReward m 2 < experimentMeanReward m 1 := by
  simp only [experimentMeanReward_def]
  split_ifs <;> norm_num

/-- `experimentMeanReward` satisfies `IsChannelMeanReward 3`. -/
theorem isChannelMeanReward_experimentMeanReward :
    IsChannelMeanReward 3 experimentMeanReward := by
  rw [isChannelMeanReward_iff]
  refine ⟨fun m n ↦ ?_, fun m n₁ n₂ hn₁ hle ↦ ?_, fun m n hn ↦ ?_⟩
  · rw [experimentMeanReward_def]
    split_ifs <;>
      (match n with
      | 0 => norm_num
      | 1 => norm_num
      | 2 => norm_num
      | 3 => norm_num
      | _ + 4 => norm_num)
  · simp only [experimentMeanReward_def]
    split_ifs <;>
      (match n₁, n₂ with
      | 0, _ => omega
      | 1, 0 => omega
      | 1, 1 => norm_num
      | 1, 2 => norm_num
      | 1, 3 => norm_num
      | 1, _ + 4 => norm_num
      | 2, 0 => omega
      | 2, 1 => omega
      | 2, 2 => norm_num
      | 2, 3 => norm_num
      | 2, _ + 4 => norm_num
      | 3, 0 => omega
      | 3, 1 => omega
      | 3, 2 => omega
      | 3, 3 => norm_num
      | 3, _ + 4 => norm_num
      | _ + 4, 0 => omega
      | _ + 4, 1 => omega
      | _ + 4, 2 => omega
      | _ + 4, 3 => omega
      | _ + 4, _ + 4 => norm_num)
  · rw [experimentMeanReward_def]
    rcases Nat.exists_eq_add_of_le hn with ⟨d, rfl⟩
    have hd : 3 + 1 + d = d + 4 := by omega
    rw [hd]
    split_ifs <;> rfl

/-- Unique optimal channel occupancy configuration $k^* = (2, 2, 2, 2, 1, 1)$ for the Section VI
benchmark system ($K = 10$, $M = 6$, $N = 3$). -/
def experimentOptimalConfig (m : Fin 6) : ℕ :=
  if m.1 < 4 then 2 else 1

lemma experimentOptimalConfig_def (m : Fin 6) :
    experimentOptimalConfig m = if m.1 < 4 then 2 else 1 := by
  rfl

@[simp]
lemma experimentOptimalConfig_apply (m : Fin 6) :
    experimentOptimalConfig m = if m.1 < 4 then 2 else 1 := by
  rfl

/-- `experimentOptimalConfig` is a feasible configuration for $K = 10$ users. -/
theorem isFeasibleConfig_experimentOptimalConfig :
    IsFeasibleConfig 10 experimentOptimalConfig := by
  rw [isFeasibleConfig_iff]
  decide

/-- The optimal configuration `experimentOptimalConfig` achieves system reward $36 / 5 = 7.2$. -/
theorem systemReward_experimentOptimalConfig :
    systemReward experimentMeanReward experimentOptimalConfig = 36 / 5 := by
  rw [systemReward_def]
  simp [Fin.sum_univ_six, experimentMeanReward_def]
  norm_num

private lemma experimentChannelReward_le_dual (m : Fin 6) (n : ℕ) :
    (n : ℝ) * experimentMeanReward m n ≤
      (if m.1 < 4 then (1 / 2 : ℝ) else 1 / 10) + (1 / 2 : ℝ) * (n : ℝ) := by
  by_cases hn : n ≤ 3
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rw [experimentMeanReward_def]
    split_ifs <;> (rcases hcases with rfl | rfl | rfl | rfl <;> norm_num)
  · have hzero : experimentMeanReward m n = 0 :=
      isChannelMeanReward_experimentMeanReward.eq_zero_of_ge m (by omega)
    rw [hzero, mul_zero]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    split_ifs <;> linarith

private lemma experimentChannelReward_lt_dual_of_ne (m : Fin 6) (n : ℕ)
    (hne : n ≠ experimentOptimalConfig m) :
    (n : ℝ) * experimentMeanReward m n ≤
      (if m.1 < 4 then (1 / 2 : ℝ) else 1 / 10) + (1 / 2 : ℝ) * (n : ℝ) - 1 / 10 := by
  by_cases hn : n ≤ 3
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rw [experimentMeanReward_def]
    rw [experimentOptimalConfig_def] at hne
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte] at hne
      rcases hcases with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact False.elim (hne rfl)
      · norm_num
    · simp only [hlt, ↓reduceIte] at hne
      rcases hcases with rfl | rfl | rfl | rfl
      · norm_num
      · exact False.elim (hne rfl)
      · norm_num
      · norm_num
  · have hzero : experimentMeanReward m n = 0 :=
      isChannelMeanReward_experimentMeanReward.eq_zero_of_ge m (by omega)
    rw [hzero, mul_zero]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
    split_ifs <;> linarith

/-- `experimentOptimalConfig` is optimal among all `IsFeasibleConfig 10 k` configurations. -/
theorem isOptimalConfig_experimentOptimalConfig :
    IsOptimalConfig 10 experimentMeanReward experimentOptimalConfig := by
  rw [isOptimalConfig_iff]
  refine ⟨isFeasibleConfig_experimentOptimalConfig, fun k hk ↦ ?_⟩
  have hcast : ∑ m : Fin 6, (k m : ℝ) = 10 := hk.cast_sum_eq
  rw [systemReward_experimentOptimalConfig, systemReward_def]
  calc
    ∑ m : Fin 6, (k m : ℝ) * experimentMeanReward m (k m)
        ≤ ∑ m : Fin 6,
            ((if m.1 < 4 then (1 / 2 : ℝ) else 1 / 10) + (1 / 2 : ℝ) * (k m : ℝ)) :=
          Finset.sum_le_sum (fun m _ ↦ experimentChannelReward_le_dual m (k m))
    _ = (∑ m : Fin 6, (if m.1 < 4 then (1 / 2 : ℝ) else 1 / 10)) +
          (1 / 2 : ℝ) * ∑ m : Fin 6, (k m : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 36 / 5 := by
          rw [hcast]
          simp [Fin.sum_univ_six]
          norm_num

/-- Every feasible configuration $k \ne \mathrm{experimentOptimalConfig}$ achieves system reward at
most $71 / 10 = 7.1 < 36 / 5 = 7.2$. -/
theorem systemReward_le_of_ne_experimentOptimalConfig {k : Fin 6 → ℕ}
    (hk : IsFeasibleConfig 10 k) (hne : k ≠ experimentOptimalConfig) :
    systemReward experimentMeanReward k ≤ 71 / 10 := by
  have hexists : ∃ m₀ : Fin 6, k m₀ ≠ experimentOptimalConfig m₀ := by
    by_contra hAll
    push Not at hAll
    exact hne (funext hAll)
  rcases hexists with ⟨m₀, hm₀⟩
  have hcast : ∑ m : Fin 6, (k m : ℝ) = 10 := hk.cast_sum_eq
  let dual (m : Fin 6) : ℝ :=
    (if m.1 < 4 then (1 / 2 : ℝ) else 1 / 10) + (1 / 2 : ℝ) * (k m : ℝ)
  have hsum_dual : ∑ m : Fin 6, dual m = 36 / 5 := by
    dsimp only [dual]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcast]
    simp [Fin.sum_univ_six]
    norm_num
  rw [systemReward_def]
  have hsplit1 :
      ∑ m : Fin 6, (k m : ℝ) * experimentMeanReward m (k m) =
        (k m₀ : ℝ) * experimentMeanReward m₀ (k m₀) +
          ∑ m ∈ Finset.univ.erase m₀, (k m : ℝ) * experimentMeanReward m (k m) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)).symm
  have hsplit2 :
      ∑ m : Fin 6, dual m = dual m₀ + ∑ m ∈ Finset.univ.erase m₀, dual m :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)).symm
  have hm₀_le : (k m₀ : ℝ) * experimentMeanReward m₀ (k m₀) ≤ dual m₀ - 1 / 10 :=
    experimentChannelReward_lt_dual_of_ne m₀ (k m₀) hm₀
  have herase_le :
      ∑ m ∈ Finset.univ.erase m₀, (k m : ℝ) * experimentMeanReward m (k m) ≤
        ∑ m ∈ Finset.univ.erase m₀, dual m :=
    Finset.sum_le_sum (fun m _ ↦ experimentChannelReward_le_dual m (k m))
  linarith

/-- `experimentOptimalConfig` is the unique optimal feasible configuration for
`experimentMeanReward` and $K = 10$. -/
theorem eq_experimentOptimalConfig_of_isOptimalConfig {k : Fin 6 → ℕ}
    (hk : IsOptimalConfig 10 experimentMeanReward k) :
    k = experimentOptimalConfig := by
  by_contra hne
  have hle := systemReward_le_of_ne_experimentOptimalConfig hk.isFeasibleConfig hne
  have heq := hk.systemReward_eq isOptimalConfig_experimentOptimalConfig
  rw [systemReward_experimentOptimalConfig] at heq
  linarith

/-- Normalized reward gap $\Delta = \frac{36/5 - 71/10}{2 \cdot 6 \cdot 3} = \frac{1}{360}$ for the
Section VI benchmark. -/
theorem rewardGapDelta_experiment :
    rewardGapDelta 6 3 (36 / 5) (71 / 10) = 1 / 360 := by
  rw [rewardGapDelta_def]
  norm_num

/-- Per-block exploration sample budget $T_0 = \frac{1}{2 (1/360)^2} = 64800$ for the Section VI
benchmark. -/
theorem estimationSampleSize_experiment :
    estimationSampleSize (1 / 360) = 64800 := by
  rw [estimationSampleSize_def]
  norm_num

end Papers.arxiv_2101_04388
