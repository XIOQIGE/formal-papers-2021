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

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2101_04388.Concentration
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# Counterexample to Unscaled Single-Epoch Concentration in Lemma 1

This module constructs a standing-assumption-compliant multi-user bandit instance ($K = 1$,
$M = 2$, $N = 1$, $\mu(0, 1) = 8 / 9$, $\mu(1, 1) = 2 / 9$, $\Delta = 1 / 6$, $T_0 = 18$) and a
concrete product probability space on `Fin 18 → Bool` refuting the unscaled single-epoch
concentration formula $\mathbb{P}(|\hat{\mu}^j(m, n) - \mu(m, n)| \le \Delta) \ge 1 - e^{-\ell}$
at epoch $\ell = 5$ in Section IV of Meghana Bande, Akshayaa Magesh, and Venugopal V. Veeravalli,
*Dynamic Spectrum Access using Stochastic Multi-User Bandits* (`arXiv:2101.04388v1`), in Lean with
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04388».counterexampleMeanReward`,
  `Papers.«arxiv-2101.04388».isChannelMeanReward_counterexampleMeanReward`,
  `Papers.«arxiv-2101.04388».isOptimalConfig_counterexample_opt`,
  `Papers.«arxiv-2101.04388».rewardGapDelta_counterexample`, and
  `Papers.«arxiv-2101.04388».estimationSampleSize_counterexample`: $2$-channel, capacity-$1$
  mean reward table with unique optimal allocation $![1, 0]$, $\Delta = 1 / 6$, and $T_0 = 18$.
* `Papers.«arxiv-2101.04388».exp_neg_five_lt_seven_ninths_pow_18`,
  `Papers.«arxiv-2101.04388».one_sub_seven_ninths_pow_18_lt_one_sub_exp_neg_five`,
  `Papers.«arxiv-2101.04388».counterexampleMeasure`,
  `Papers.«arxiv-2101.04388».counterexampleBernoulliProcess`,
  `Papers.«arxiv-2101.04388».iIndepFun_counterexampleBernoulliProcess`, and
  `Papers.«arxiv-2101.04388».integral_counterexampleBernoulliProcess_eq`: concrete
  $\mathrm{Bernoulli}(2 / 9)$ product space satisfying measurability, $[0, 1]$-bounds, mutual
  independence, expectation $\mu(1, 1) = 2 / 9$, and $1 - (7 / 9)^{18} < 1 - e^{-5}$.
* `Papers.«arxiv-2101.04388».lemma1_single_epoch_counterexample`,
  `Papers.«arxiv-2101.04388».counterexampleMeasure_empiricalMeanReward_le_delta_lt`, and
  `Papers.«arxiv-2101.04388».one_sub_two_mul_exp_neg_one_le_counterexampleMeasure`: general and
  concrete refutations of $1 - e^{-5}$ alongside the repaired lower bound $1 - 2 e^{-1}$.

## Source correspondence

* Section IV (`ref.tex`, `\label{sto:mu}`, lines 158–161): `counterexampleMeanReward`,
  `lemma1_single_epoch_counterexample`, `counterexampleMeasure_empiricalMeanReward_le_delta_lt`,
  `one_sub_two_mul_exp_neg_one_le_counterexampleMeasure`.

## Formalization notes

* In Section IV (`ref.tex`, `\label{sto:mu}`, lines 158–161) of `arXiv:2101.04388v1`, Lemma 1
  states $\mathbb{P}(|\hat{\mu}^j(m, n) - \mu(m, n)| \le \Delta) \ge 1 - e^{-\ell}$ for a single
  epoch of $T_0 = \frac{1}{2\Delta^2}$ samples; at $\ell = 5$,
  `counterexampleMeasure_empiricalMeanReward_le_delta_lt` shows this probability is at most
  $1 - (7 / 9)^{18} < 1 - e^{-5}$ under all standing model and independence hypotheses.
-/

public section

namespace Papers.arxiv_2101_04388

open MeasureTheory
open scoped ENNReal NNReal

/-! ### Two-Channel Mean Reward Table and Optimal Allocation -/

/-- Concrete mean reward table for $M = 2$ channels and per-channel capacity $N = 1$ with $K = 1$
active user: $\mu(0, 1) = 8 / 9$, $\mu(1, 1) = 2 / 9$, and rewards vanish for $n \ge 2$. -/
noncomputable def counterexampleMeanReward (m : Fin 2) (n : ℕ) : ℝ :=
  if n = 0 then 1 else if n = 1 then (if m.1 = 0 then 8 / 9 else 2 / 9) else 0

lemma counterexampleMeanReward_def (m : Fin 2) (n : ℕ) :
    counterexampleMeanReward m n =
      if n = 0 then 1 else if n = 1 then (if m.1 = 0 then 8 / 9 else 2 / 9) else 0 := by rfl

@[simp]
lemma counterexampleMeanReward_apply (m : Fin 2) (n : ℕ) :
    counterexampleMeanReward m n =
      if n = 0 then 1 else if n = 1 then (if m.1 = 0 then 8 / 9 else 2 / 9) else 0 := by rfl

/-- `counterexampleMeanReward` satisfies all standing channel mean reward assumptions
(`IsChannelMeanReward 1`) for $M = 2$ channels and capacity $N = 1$. -/
theorem isChannelMeanReward_counterexampleMeanReward :
    IsChannelMeanReward 1 counterexampleMeanReward := by
  rw [isChannelMeanReward_iff]
  refine ⟨fun m n ↦ by rw [counterexampleMeanReward_def]; split_ifs <;> norm_num, ?_, ?_⟩
  · intro m n₁ n₂ hn₁ hle
    rw [counterexampleMeanReward_def, counterexampleMeanReward_def]
    have hn₁0 : n₁ ≠ 0 := by omega
    have hn₂0 : n₂ ≠ 0 := by omega
    split_ifs <;> try omega
    all_goals norm_num
  · intro m n hn
    rw [counterexampleMeanReward_def]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- Classification of feasible configurations for $M = 2$ channels and $K = 1$ active user: the
only feasible configurations are $![1, 0]$ and $![0, 1]$. -/
theorem isFeasibleConfig_counterexample_iff (k : Fin 2 → ℕ) :
    IsFeasibleConfig 1 k ↔ k = ![1, 0] ∨ k = ![0, 1] := by
  rw [isFeasibleConfig_iff, Fin.sum_univ_two]
  refine ⟨?_, by rintro (rfl | rfl) <;> simp⟩
  intro hsum
  rcases (by omega : (k 0 = 1 ∧ k 1 = 0) ∨ (k 0 = 0 ∧ k 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; ext i; fin_cases i <;> simp [h0, h1]

/-- System reward of the optimal configuration $![1, 0]$ under `counterexampleMeanReward`. -/
theorem systemReward_counterexample_opt :
    systemReward counterexampleMeanReward ![1, 0] = 8 / 9 := by
  rw [systemReward_def, Fin.sum_univ_two, counterexampleMeanReward_def,
    counterexampleMeanReward_def]; norm_num

/-- System reward of the suboptimal configuration $![0, 1]$ under `counterexampleMeanReward`. -/
theorem systemReward_counterexample_sub :
    systemReward counterexampleMeanReward ![0, 1] = 2 / 9 := by
  rw [systemReward_def, Fin.sum_univ_two, counterexampleMeanReward_def,
    counterexampleMeanReward_def]; norm_num

/-- The configuration $![1, 0]$ is optimal for `counterexampleMeanReward` with $K = 1$. -/
theorem isOptimalConfig_counterexample_opt :
    IsOptimalConfig 1 counterexampleMeanReward ![1, 0] := by
  rw [isOptimalConfig_iff]
  refine ⟨(isFeasibleConfig_counterexample_iff ![1, 0]).mpr (Or.inl rfl), fun k hk ↦ ?_⟩
  rcases (isFeasibleConfig_counterexample_iff k).mp hk with rfl | rfl
  · exact le_rfl
  · rw [systemReward_counterexample_sub, systemReward_counterexample_opt]; norm_num

/-- Every optimal configuration for `counterexampleMeanReward` with $K = 1$ equals $![1, 0]$,
confirming strict uniqueness of the optimal allocation. -/
theorem eq_opt_of_isOptimalConfig_counterexample {k : Fin 2 → ℕ}
    (hk : IsOptimalConfig 1 counterexampleMeanReward k) : k = ![1, 0] := by
  rw [isOptimalConfig_iff] at hk
  rcases (isFeasibleConfig_counterexample_iff k).mp hk.1 with rfl | rfl
  · rfl
  · have hle := hk.2 ![1, 0] ((isFeasibleConfig_counterexample_iff ![1, 0]).mpr (Or.inl rfl))
    rw [systemReward_counterexample_opt, systemReward_counterexample_sub] at hle; norm_num at hle

/-- Normalized reward gap $\Delta = 1 / 6$ for $M = 2$, $N = 1$, $J_1 = 8 / 9$, $J_2 = 2 / 9$. -/
theorem rewardGapDelta_counterexample : rewardGapDelta 2 1 (8 / 9) (2 / 9) = 1 / 6 := by
  rw [rewardGapDelta_def]; norm_num

/-- For $\Delta = 1 / 6$, the per-arm sample budget $T_0 = \frac{1}{2\Delta^2}$ equals $18$. -/
theorem estimationSampleSize_counterexample : estimationSampleSize (1 / 6) = 18 := by
  rw [estimationSampleSize_def]; norm_num

/-! ### Numerical Comparison of Bernoulli Zero-Run Probability and Exponential Tail -/

/-- Numerical verification that $e^{-5} < (7 / 9)^{18}$. -/
theorem exp_neg_five_lt_seven_ninths_pow_18 : Real.exp (-5) < (7 / 9 : ℝ) ^ 18 := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he5 : (27 / 10 : ℝ) ^ 5 < Real.exp 5 := by
    have hpow : (27 / 10 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rwa [show (Real.exp 1) ^ 5 = Real.exp 5 by rw [← Real.exp_nat_mul]; norm_num] at hpow
  have hlt : (9 / 7 : ℝ) ^ 18 < Real.exp 5 := lt_trans (by norm_num) he5
  have hinv := inv_lt_inv₀ (Real.exp_pos 5) (by positivity : (0 : ℝ) < (9 / 7 : ℝ) ^ 18) |>.mpr hlt
  rwa [show (Real.exp 5)⁻¹ = Real.exp (-5) from (Real.exp_neg 5).symm,
    show ((9 / 7 : ℝ) ^ 18)⁻¹ = (7 / 9 : ℝ) ^ 18 by norm_num] at hinv

/-- Consequently, $1 - (7 / 9)^{18} < 1 - e^{-5}$. -/
theorem one_sub_seven_ninths_pow_18_lt_one_sub_exp_neg_five :
    1 - (7 / 9 : ℝ) ^ 18 < 1 - Real.exp (-(5 : ℝ)) := by
  linarith [exp_neg_five_lt_seven_ninths_pow_18]

/-! ### General Single-Epoch Concentration Counterexample -/

/-- In the $1$-user, $2$-channel, capacity-$1$ system `counterexampleMeanReward` ($\Delta = 1 / 6$,
$T_0 = 18$, $\mu(1, 1) = 2 / 9$), for any sequence of mutually independent reward observations
$X_0, X_1, \dots$ on channel $1$ whose first $18$ coordinates are almost everywhere measurable with
zero-outcome probability $\mathbb{P}(X_s = 0) = 7 / 9$, the $18$-sample empirical mean
$\hat{\mu}_{18}$ satisfies
$$\mathbb{P}(|\hat{\mu}_{18} - \mu(1, 1)| \le \Delta) \le 1 - (7 / 9)^{18} < 1 - e^{-5}.$$ -/
theorem lemma1_single_epoch_counterexample
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hMeas : ∀ s < 18, AEMeasurable (X s) P)
    (hZero : ∀ s < 18, P.real {ω | X s ω = 0} = 7 / 9) :
    P.real {ω | |empiricalMeanReward X 18 ω - counterexampleMeanReward 1 1| ≤
        rewardGapDelta 2 1 (8 / 9) (2 / 9)} ≤ 1 - (7 / 9 : ℝ) ^ 18 ∧
      P.real {ω | |empiricalMeanReward X 18 ω - counterexampleMeanReward 1 1| ≤
        rewardGapDelta 2 1 (8 / 9) (2 / 9)} < 1 - Real.exp (-(5 : ℝ)) := by
  let A : Set Ω := ⋂ s ∈ Finset.range 18, (X s) ⁻¹' ({0} : Set ℝ)
  let B : Set Ω :=
    {ω | |empiricalMeanReward X 18 ω - counterexampleMeanReward 1 1| ≤
      rewardGapDelta 2 1 (8 / 9) (2 / 9)}
  have hA_nullMeas : NullMeasurableSet A P := by
    refine NullMeasurableSet.biInter (Finset.countable_toSet (Finset.range 18)) (fun s hs ↦ ?_)
    exact (hMeas s (Finset.mem_range.mp hs)).nullMeasurable (measurableSet_singleton (0 : ℝ))
  have hA_prob : P.real A = (7 / 9 : ℝ) ^ 18 := by
    have hProd :=
      hIndep.measure_inter_preimage_eq_mul (Finset.range 18) (sets := fun _ ↦ ({0} : Set ℝ))
        (fun _ _ ↦ measurableSet_singleton (0 : ℝ))
    change P A = ∏ s ∈ Finset.range 18, P ((X s) ⁻¹' ({0} : Set ℝ)) at hProd
    rw [Measure.real, hProd, ENNReal.toReal_prod]
    calc
      ∏ s ∈ Finset.range 18, (P ((X s) ⁻¹' ({0} : Set ℝ))).toReal
          = ∏ s ∈ Finset.range 18, P.real {ω | X s ω = 0} := rfl
      _ = ∏ _s ∈ Finset.range 18, (7 / 9 : ℝ) :=
          Finset.prod_congr rfl (fun s hs ↦ hZero s (Finset.mem_range.mp hs))
      _ = (7 / 9 : ℝ) ^ 18 := by rw [Finset.prod_const, Finset.card_range]
  have hDisj : Disjoint B A := by
    rw [Set.disjoint_iff]
    rintro ω ⟨hωB, hωA⟩
    have hAllZero : ∀ s ∈ Finset.range 18, X s ω = 0 :=
      fun s hs ↦ by simpa using Set.mem_iInter₂.mp hωA s hs
    have hEmpZero : empiricalMeanReward X 18 ω = 0 := by
      rw [empiricalMeanReward_def, Finset.sum_eq_zero hAllZero, mul_zero]
    have hB_ineq : |empiricalMeanReward X 18 ω - counterexampleMeanReward 1 1| ≤
        rewardGapDelta 2 1 (8 / 9) (2 / 9) := hωB
    rw [hEmpZero, counterexampleMeanReward_apply, rewardGapDelta_counterexample] at hB_ineq
    norm_num at hB_ineq
  have hB_le : P.real B ≤ 1 - (7 / 9 : ℝ) ^ 18 := by
    have hUnion : P.real (B ∪ A) = P.real B + P.real A :=
      measureReal_union₀ hA_nullMeas hDisj.aedisjoint
    have hLeUniv : P.real (B ∪ A) ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
    rw [hUnion, hA_prob, probReal_univ] at hLeUniv
    linarith
  exact ⟨hB_le, lt_of_le_of_lt hB_le one_sub_seven_ninths_pow_18_lt_one_sub_exp_neg_five⟩

/-! ### Concrete Bernoulli Product Space and Hypothesis Verification -/

/-- Concrete $\mathrm{Bernoulli}(2 / 9)$ probability measure on `Bool` via
`ProbabilityTheory.bernoulliMeasure`, assigning mass $7 / 9$ to `false` (reward $0$) and mass
$2 / 9$ to `true` (reward $1$). -/
noncomputable def bernoulliTwoNinthsMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure (true : Bool) false ⟨2 / 9, by norm_num, by norm_num⟩

lemma bernoulliTwoNinthsMeasure_def :
    bernoulliTwoNinthsMeasure =
      ProbabilityTheory.bernoulliMeasure (true : Bool) false ⟨2 / 9, by norm_num, by norm_num⟩ :=
  by rfl

/-- `bernoulliTwoNinthsMeasure` has total mass $(7 / 9) + (2 / 9) = 1$. -/
instance isProbabilityMeasure_bernoulliTwoNinthsMeasure :
    IsProbabilityMeasure bernoulliTwoNinthsMeasure := by
  rw [bernoulliTwoNinthsMeasure_def]
  infer_instance

private lemma bernoulliTwoNinthsMeasure_real_false :
    bernoulliTwoNinthsMeasure.real ({false} : Set Bool) = 7 / 9 := by
  rw [bernoulliTwoNinthsMeasure_def,
    ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by decide) rfl]
  norm_num

private lemma integral_bernoulliTwoNinthsMeasure_indicator :
    ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂bernoulliTwoNinthsMeasure = 2 / 9 := by
  rw [bernoulliTwoNinthsMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]
  norm_num

/-- Concrete product probability measure on `Fin 18 → Bool` realizing $18$ mutually independent
$\mathrm{Bernoulli}(2 / 9)$ channel-$1$ reward observations. -/
noncomputable def counterexampleMeasure : Measure (Fin 18 → Bool) :=
  Measure.pi (fun _ : Fin 18 ↦ bernoulliTwoNinthsMeasure)

lemma counterexampleMeasure_def :
    counterexampleMeasure = Measure.pi (fun _ : Fin 18 ↦ bernoulliTwoNinthsMeasure) := by rfl

/-- As a finite product of probability measures, `counterexampleMeasure` is a probability
measure. -/
instance isProbabilityMeasure_counterexampleMeasure :
    IsProbabilityMeasure counterexampleMeasure := by
  rw [counterexampleMeasure_def]; infer_instance

/-- Coordinate reward random variables on `Fin 18 → Bool`: for $s < 18$, $X_s(\omega) \in \{0, 1\}$
indicates whether the $s$-th $\mathrm{Bernoulli}(2 / 9)$ trial succeeded, and for $s \ge 18$,
$X_s(\omega)$ takes the constant mean value $2 / 9$. -/
noncomputable def counterexampleBernoulliProcess (s : ℕ) (ω : Fin 18 → Bool) : ℝ :=
  if h : s < 18 then (if ω ⟨s, h⟩ then 1 else 0) else 2 / 9

lemma counterexampleBernoulliProcess_def (s : ℕ) (ω : Fin 18 → Bool) :
    counterexampleBernoulliProcess s ω =
      if h : s < 18 then (if ω ⟨s, h⟩ then 1 else 0) else 2 / 9 := by rfl

@[simp]
lemma counterexampleBernoulliProcess_apply (s : ℕ) (ω : Fin 18 → Bool) :
    counterexampleBernoulliProcess s ω =
      if h : s < 18 then (if ω ⟨s, h⟩ then 1 else 0) else 2 / 9 := by rfl

/-- Every observation of `counterexampleBernoulliProcess` lies in $[0, 1]$. -/
theorem counterexampleBernoulliProcess_mem_Icc (s : ℕ) (ω : Fin 18 → Bool) :
    counterexampleBernoulliProcess s ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [counterexampleBernoulliProcess_def]; split_ifs <;> constructor <;> norm_num

/-- Every coordinate $X_s$ of `counterexampleBernoulliProcess` is measurable. -/
theorem measurable_counterexampleBernoulliProcess :
    ∀ s, Measurable (counterexampleBernoulliProcess s) := fun s ↦ by
  by_cases hs : s < 18
  · rw [show counterexampleBernoulliProcess s =
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ Function.eval (⟨s, hs⟩ : Fin 18) by
      ext ω; simp [counterexampleBernoulliProcess_apply, hs]]
    exact (measurable_of_countable _).comp (measurable_pi_apply (⟨s, hs⟩ : Fin 18))
  · rw [show counterexampleBernoulliProcess s = fun _ ↦ (2 / 9 : ℝ) by
      ext ω; simp [counterexampleBernoulliProcess_apply, hs]]
    exact measurable_const

/-- The first $18$ coordinate variables `(i : Fin 18) ↦ counterexampleBernoulliProcess i.1` are
mutually independent under `counterexampleMeasure`. -/
theorem iIndepFun_counterexampleBernoulliProcess_fin :
    ProbabilityTheory.iIndepFun
      (fun i : Fin 18 ↦ fun ω : Fin 18 → Bool ↦ counterexampleBernoulliProcess i.1 ω)
      counterexampleMeasure := by
  rw [show (fun i : Fin 18 ↦ fun ω : Fin 18 → Bool ↦ counterexampleBernoulliProcess i.1 ω) =
        (fun i : Fin 18 ↦ fun ω : Fin 18 → Bool ↦ if ω i then (1 : ℝ) else 0) by
      ext i ω; simp [counterexampleBernoulliProcess_apply, i.isLt],
    counterexampleMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi
    (fun _ ↦ (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).aemeasurable)

/-- The entire sequence `counterexampleBernoulliProcess : ℕ → (Fin 18 → Bool) → ℝ` is mutually
independent under `counterexampleMeasure`. -/
theorem iIndepFun_counterexampleBernoulliProcess :
    ProbabilityTheory.iIndepFun counterexampleBernoulliProcess counterexampleMeasure := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hSets
  by_cases hEmpty : ∃ s ∈ S, ¬s < 18 ∧ (2 / 9 : ℝ) ∉ sets s
  · rcases hEmpty with ⟨s₀, hs₀, hge, hnotmem⟩
    have hPreEmpty : counterexampleBernoulliProcess s₀ ⁻¹' sets s₀ = ∅ := by
      ext ω; simp [counterexampleBernoulliProcess_apply, hge, hnotmem]
    have hInterEmpty : (⋂ s ∈ S, counterexampleBernoulliProcess s ⁻¹' sets s) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun ω hω ↦ by
        have hmem := Set.mem_iInter₂.mp hω s₀ hs₀; rwa [hPreEmpty] at hmem)
    rw [hInterEmpty, measure_empty]
    exact (Finset.prod_eq_zero hs₀ (by rw [hPreEmpty, measure_empty])).symm
  · push Not at hEmpty
    let S_fin : Finset (Fin 18) := Finset.univ.filter (fun i : Fin 18 ↦ i.1 ∈ S)
    have hInterEq :
        (⋂ s ∈ S, counterexampleBernoulliProcess s ⁻¹' sets s) =
          ⋂ i ∈ S_fin,
            (fun ω : Fin 18 → Bool ↦ counterexampleBernoulliProcess i.1 ω) ⁻¹' sets i.1 := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_filter, Finset.mem_univ, true_and,
        S_fin]
      refine ⟨fun h i hi ↦ h i.1 hi, fun h s hs ↦ ?_⟩
      by_cases hlt : s < 18
      · exact h ⟨s, hlt⟩ hs
      · simp [counterexampleBernoulliProcess_apply, hlt, hEmpty s hs (Nat.le_of_not_lt hlt)]
    have hFinProd :=
      iIndepFun_counterexampleBernoulliProcess_fin.measure_inter_preimage_eq_mul S_fin
        (sets := fun i : Fin 18 ↦ sets i.1)
        (fun i hi ↦ hSets i.1 (Finset.mem_filter.mp hi).2)
    rw [hInterEq, hFinProd, ← Finset.prod_filter_mul_prod_filter_not S (· < 18)]
    have hTailOne :
        ∏ s ∈ S.filter (fun s ↦ ¬s < 18),
            counterexampleMeasure (counterexampleBernoulliProcess s ⁻¹' sets s) = 1 := by
      refine Finset.prod_eq_one (fun s hs ↦ ?_)
      rw [Finset.mem_filter] at hs
      have hPreUniv : counterexampleBernoulliProcess s ⁻¹' sets s = Set.univ := by
        ext ω
        simp [counterexampleBernoulliProcess_apply, hs.2,
          hEmpty s hs.1 (Nat.le_of_not_lt hs.2)]
      rw [hPreUniv, measure_univ]
    rw [hTailOne, mul_one]
    refine Finset.prod_bij (fun (i : Fin 18) _ ↦ i.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.2, i.isLt⟩
    · intro i₁ _ i₂ _ hEq; exact Fin.ext hEq
    · intro s hs
      rw [Finset.mem_filter] at hs
      exact ⟨⟨s, hs.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩, rfl⟩

/-- Each of the first $18$ observations of `counterexampleBernoulliProcess` has expectation equal
to the channel-$1$ single-user mean reward $\mu(1, 1) = 2 / 9$. -/
theorem integral_counterexampleBernoulliProcess_eq :
    ∀ s < 18,
      ∫ ω, counterexampleBernoulliProcess s ω ∂counterexampleMeasure =
        counterexampleMeanReward 1 1 := by
  intro s hs
  let i : Fin 18 := ⟨s, hs⟩
  let g : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hmp : MeasurePreserving (Function.eval i) counterexampleMeasure bernoulliTwoNinthsMeasure :=
    by rw [counterexampleMeasure_def]; exact measurePreserving_eval _ i
  have hEq : counterexampleBernoulliProcess s = fun ω ↦ g (Function.eval i ω) := by
    ext ω; simp [counterexampleBernoulliProcess_apply, hs, i, g]
  have hg_meas : AEStronglyMeasurable g (Measure.map (Function.eval i) counterexampleMeasure) :=
    (measurable_of_countable g).aestronglyMeasurable
  rw [hEq, ← integral_map hmp.measurable.aemeasurable hg_meas, hmp.map_eq,
    integral_bernoulliTwoNinthsMeasure_indicator, counterexampleMeanReward_apply]
  norm_num

/-- Each of the first $18$ observations of `counterexampleBernoulliProcess` vanishes with exact
probability $7 / 9$ under `counterexampleMeasure`. -/
theorem counterexampleMeasure_zero_eq :
    ∀ s < 18,
      counterexampleMeasure.real {ω | counterexampleBernoulliProcess s ω = 0} = 7 / 9 := by
  intro s hs
  let i : Fin 18 := ⟨s, hs⟩
  have hmp : MeasurePreserving (Function.eval i) counterexampleMeasure bernoulliTwoNinthsMeasure :=
    by rw [counterexampleMeasure_def]; exact measurePreserving_eval _ i
  have hSet : {ω : Fin 18 → Bool | counterexampleBernoulliProcess s ω = 0} =
      Function.eval i ⁻¹' ({false} : Set Bool) := by
    ext ω; simp [counterexampleBernoulliProcess_apply, hs, i]
  rw [Measure.real, hSet, ← Measure.map_apply hmp.measurable (measurableSet_singleton false),
    hmp.map_eq]
  exact bernoulliTwoNinthsMeasure_real_false

/-! ### Unconditional Instantiation and Repaired Single-Epoch Sandwich -/

/-- Unconditional verification on `(Fin 18 → Bool, counterexampleMeasure)` via
`lemma1_single_epoch_counterexample` that the $18$-sample empirical mean of
`counterexampleBernoulliProcess` satisfies
$$\mathbb{P}(|\hat{\mu}_{18} - \mu(1, 1)| \le \Delta) \le 1 - (7 / 9)^{18} < 1 - e^{-5}.$$ -/
theorem counterexampleMeasure_empiricalMeanReward_le_delta_lt :
    counterexampleMeasure.real
        {ω | |empiricalMeanReward counterexampleBernoulliProcess 18 ω -
          counterexampleMeanReward 1 1| ≤ rewardGapDelta 2 1 (8 / 9) (2 / 9)} ≤
      1 - (7 / 9 : ℝ) ^ 18 ∧
    counterexampleMeasure.real
        {ω | |empiricalMeanReward counterexampleBernoulliProcess 18 ω -
          counterexampleMeanReward 1 1| ≤ rewardGapDelta 2 1 (8 / 9) (2 / 9)} <
      1 - Real.exp (-(5 : ℝ)) :=
  lemma1_single_epoch_counterexample counterexampleMeasure
    iIndepFun_counterexampleBernoulliProcess
    (fun s _ ↦ (measurable_counterexampleBernoulliProcess s).aemeasurable)
    counterexampleMeasure_zero_eq

/-- Instantiating `lemma1_single_epoch_bound` on `(counterexampleMeasure,
counterexampleBernoulliProcess)` confirms that all single-epoch concentration hypotheses hold on
this concrete product space and yield $1 - 2 e^{-1} \le \mathbb{P}(|\hat{\mu}_{18} - \mu(1, 1)|
\le \Delta)$. -/
theorem one_sub_two_mul_exp_neg_one_le_counterexampleMeasure :
    1 - 2 * Real.exp (-1) ≤
      counterexampleMeasure.real
        {ω | |empiricalMeanReward counterexampleBernoulliProcess 18 ω -
          counterexampleMeanReward 1 1| ≤ rewardGapDelta 2 1 (8 / 9) (2 / 9)} := by
  have hΔ : 0 < rewardGapDelta 2 1 (8 / 9) (2 / 9) := by
    rw [rewardGapDelta_counterexample]; norm_num
  have hSamples : estimationSampleSize (rewardGapDelta 2 1 (8 / 9) (2 / 9)) ≤ (18 : ℝ) := by
    rw [rewardGapDelta_counterexample, estimationSampleSize_counterexample]
  exact lemma1_single_epoch_bound counterexampleMeasure (by norm_num : 0 < 18) hΔ hSamples
    iIndepFun_counterexampleBernoulliProcess
    (fun s _ ↦ (measurable_counterexampleBernoulliProcess s).aemeasurable)
    (fun s _ ↦ Filter.Eventually.of_forall (counterexampleBernoulliProcess_mem_Icc s))
    integral_counterexampleBernoulliProcess_eq

end Papers.arxiv_2101_04388
