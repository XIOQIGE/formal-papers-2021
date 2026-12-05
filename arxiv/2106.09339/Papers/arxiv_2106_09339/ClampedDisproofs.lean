module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Assyr Abdulle, Lia Gander, and Giacomo Rosilho de Souza, "Optimal explicit stabilized postprocessed
tau-leap method for the simulation of chemical kinetics", arXiv:2106.09339 (v1),
https://arxiv.org/abs/2106.09339. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2106_09339.PskMarkovAnalysis

import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Clamped-chain asymptotic variance disproofs for SK-tau-ROCK and PSK-tau-ROCK

Constructive standard-Lean-axioms disproofs showing that the nonnegative-rate clamped Poisson
Markov chains `skTauRockIsomChain` and `pskTauRockIsomChain` on the reversible isomerization system
strictly violate the unconditioned asymptotic variance amplification equalities of Theorems 4.3 and
4.5 (``, ``, Section 4 of `arXiv:2106.09339v1`).

## Main declarations

* `Papers.arxiv_2106_09339.counterex_params_valid`:
  non-vacuity witness confirming that the counterexample parameters
  `c₁ = 1, c₂ = 1, XT = 2, s = 2, ε = 1 / 20, τ = 1 / 4`, `ν = Measure.dirac 1` satisfy all
  positivity, stage-count, stability, and initial-support hypotheses.
* `Papers.arxiv_2106_09339.skTauRockIsomChain_not_tendsto_varianceAmpC`,
  `Papers.arxiv_2106_09339.pskTauRockIsomChain_not_tendsto_postVarianceAmpCBar`:
  explicit counterexamples refuting the unconditioned asymptotic variance limits of Theorems 4.3
  and 4.5 on the clamped Poisson chains.

## Formalization notes

* Theorems 4.3 and 4.5 (``, ``, `arXiv:2106.09339v1`,
  Section 4): on the nonnegative-rate clamped Poisson chains `skTauRockIsomChain` and
  `pskTauRockIsomChain`, excursions outside `[0, X^T]` occur with uniformly positive two-step
  probability and add strictly positive excess clamped propensity `max(c₁ X_n τ, 0) +
  max(c₂ (X^T - X_n) τ, 0) - (c₁ X_n τ + c₂ (X^T - X_n) τ)`, forcing `liminf_{n → ∞} Var(X_n) >
  c_s(τ λ) Var(X_∞)` and `liminf_{n → ∞} Var(X̄_n) > c̄_s(τ λ) Var(X_∞)`. All proofs use standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory NumericalAnalysis Polynomial Polynomial.Chebyshev ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2106_09339

/-! ### Counterexample parameters and stability bounds -/

private noncomputable def counterexChain : Measure (ℕ → ℝ) :=
  skTauRockIsomChain (Measure.dirac 1) 1 1 2 2 (1 / 20) (1 / 4)

private instance instIsProbabilityMeasureCounterexChain : IsProbabilityMeasure counterexChain := by
  rw [counterexChain]; infer_instance

private instance instIsProbabilityMeasureCounterexMap (n : ℕ) :
    IsProbabilityMeasure (counterexChain.map fun ω ↦ ω n) :=
  ⟨by rw [Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

private noncomputable def counterexA : ℝ := stabA 2 (1 / 20) (-1 / 2)

private noncomputable def counterexB : ℝ := stabB 2 (1 / 20) (-1 / 2)

private noncomputable def counterexL : ℝ :=
  varianceAmpC 2 (1 / 20) ((1 / 4) * reversibleIsomerizationLambda 1 1) *
    stationaryVariance 1 1 2

private noncomputable def counterexLBar : ℝ :=
  postVarianceAmpCBar 2 (1 / 20) (pskAlpha 2 (1 / 20))
    ((1 / 4) * reversibleIsomerizationLambda 1 1) * stationaryVariance 1 1 2

private noncomputable def counterexExitProb : ℝ :=
  Real.exp (-1) * (1 / 4 : ℝ) ^ 7 / (Nat.factorial 7 : ℝ)

private noncomputable def counterexDelta : ℝ := min (1 / 8 : ℝ) (counterexExitProb / 8)

private noncomputable def counterexEta : ℝ := counterexB ^ 2 * (counterexA ^ 2 * counterexDelta)

private noncomputable def counterexExcess (x : ℝ) : ℝ :=
  max (1 * x * (1 / 4)) 0 + max (1 * (2 - x) * (1 / 4)) 0 - 1 / 2

private noncomputable def counterexDiff (n : ℕ) : ℝ :=
  ProbabilityTheory.variance (fun ω : ℕ → ℝ ↦ ω n) counterexChain - counterexL

private noncomputable def counterexLower (k : ℕ) : ℝ :=
  (counterexA ^ 4) ^ k * counterexDiff 0 +
    counterexEta * (1 - (counterexA ^ 4) ^ k) / (1 - counterexA ^ 4)

private lemma counterex_z_eq : (1 / 4 : ℝ) * reversibleIsomerizationLambda 1 1 = -1 / 2 := by
  rw [reversibleIsomerizationLambda_def]; norm_num

private lemma stab_cond_counterex :
    (1 / 4 : ℝ) * |reversibleIsomerizationLambda 1 1| ≤ rkcBeta (1 / 20) * (2 : ℝ) ^ 2 := by
  rw [reversibleIsomerizationLambda_def, rkcBeta_def]; norm_num

/-- Non-vacuity witness verifying that the counterexample parameters
`(c₁, c₂, XT, s, ε, τ, ν) = (1, 1, 2, 2, 1 / 20, 1 / 4, Measure.dirac 1)` satisfy all standing
positivity, stage-count, stability, and initial-support hypotheses. -/
theorem counterex_params_valid :
    0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (2 : ℝ) ∧ 1 ≤ (2 : ℕ) ∧
      0 < (1 / 20 : ℝ) ∧ 0 < (1 / 4 : ℝ) ∧
      (1 / 4 : ℝ) * |reversibleIsomerizationLambda 1 1| ≤ rkcBeta (1 / 20) * (2 : ℝ) ^ 2 ∧
      ∀ᵐ x ∂(Measure.dirac (1 : ℝ)), 0 ≤ x ∧ x ≤ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num,
    stab_cond_counterex, ?_⟩
  rw [ae_dirac_iff (measurableSet_Icc : MeasurableSet {x : ℝ | 0 ≤ x ∧ x ≤ 2})]; norm_num

private lemma rkcOmegaZero_two_counterex : rkcOmegaZero 2 (1 / 20) = 81 / 80 := by
  rw [rkcOmegaZero_def]; norm_num

private lemma rkcOmegaOne_two_counterex : rkcOmegaOne 2 (1 / 20) = 3361 / 12960 := by
  rw [rkcOmegaOne_eq_div_U (by decide : 1 ≤ 2), rkcOmegaZero_two_counterex]
  simp only [Polynomial.Chebyshev.T_two, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X,
    eval_one, Nat.cast_ofNat]
  norm_num

private lemma counterexA_eq : counterexA = 187708489 / 352824336 := by
  rw [counterexA, stabA_apply, rkcOmegaZero_two_counterex, rkcOmegaOne_two_counterex]
  simp only [Nat.cast_ofNat, Polynomial.Chebyshev.T_two, eval_sub, eval_mul, eval_ofNat, eval_pow,
    eval_X, eval_one]
  norm_num

private lemma counterexB_eq : counterexB = 1124173141 / 1377495072 := by
  rw [counterexB, stabB_def, rkcOmegaZero_two_counterex, rkcOmegaOne_two_counterex]
  simp only [Nat.reduceSub, Nat.cast_one, Polynomial.Chebyshev.U_one, eval_mul, eval_ofNat, eval_X]
  norm_num

private lemma counterexA_bounds : 1 / 2 < counterexA ∧ counterexA < 1 := by
  rw [counterexA_eq]; constructor <;> norm_num

private lemma counterexA_sq_lt : counterexA ^ 2 < 1 := by
  obtain ⟨hA_lo, hA_hi⟩ := counterexA_bounds; nlinarith

private lemma counterexA_pow_four_lt : counterexA ^ 4 < 1 := by
  have hA2 := counterexA_sq_lt; nlinarith [sq_nonneg counterexA]

private lemma counterexB_bounds : 2 / 3 < counterexB := by
  rw [counterexB_eq]; norm_num

private lemma counterexExitProb_pos : 0 < counterexExitProb := by
  rw [counterexExitProb]; positivity

private lemma counterex_limit_pos : 0 < counterexEta / (1 - counterexA ^ 4) := by
  have hA_pos : 0 < counterexA := by linarith [counterexA_bounds.1]
  have hB_pos : 0 < counterexB := by linarith [counterexB_bounds]
  have hδ_pos : 0 < counterexDelta := lt_min (by norm_num) (by linarith [counterexExitProb_pos])
  have hη_pos : 0 < counterexEta := by rw [counterexEta]; positivity
  exact div_pos hη_pos (by linarith [counterexA_pow_four_lt])

/-! ### One-step exit probability and excess clamped propensity -/

private lemma counterexExcess_nonneg (x : ℝ) : 0 ≤ counterexExcess x := by
  rw [counterexExcess]
  linarith [le_max_left (1 * x * (1 / 4)) 0, le_max_left (1 * (2 - x) * (1 / 4)) 0]

private lemma counterexExcess_ge_quarter_of_not_mem {x : ℝ} (hx : x ∉ Set.Icc (-1 : ℝ) 3) :
    1 / 4 ≤ counterexExcess x := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rw [counterexExcess]
  rcases hx with hlt | hgt
  · linarith [le_max_right (1 * x * (1 / 4)) 0, le_max_left (1 * (2 - x) * (1 / 4)) 0]
  · linarith [le_max_left (1 * x * (1 / 4)) 0, le_max_right (1 * (2 - x) * (1 / 4)) 0]

private lemma measurable_counterexExcess : Measurable counterexExcess :=
  (measurable_clampedRates 1 1 2 (1 / 4)).sub measurable_const

private lemma skTauRockIsomUpdate_counterex_eq (x : ℝ) (c : Fin 2 → ℕ) :
    skTauRockIsomUpdate 1 1 2 2 (1 / 20) (1 / 4) x c =
      1 + counterexA * (x - 1) + counterexB * isomClampedNoise 1 1 2 (1 / 4) x c := by
  rw [skTauRockIsomUpdate_def, skTauRockStep_isom_lin (by norm_num) (by decide) (by norm_num)]
  have hm : stationaryMean 1 1 2 = 1 := by
    rw [stationaryMean_def, reversibleIsomerizationLambda_def]; norm_num
  have hz : (1 / 4 : ℝ) * reversibleIsomerizationLambda 1 1 = -1 / 2 := by
    rw [reversibleIsomerizationLambda_def]; norm_num
  rw [hm, hz, counterexA, counterexB]

private lemma update_exit_right {x : ℝ} (hx1 : 1 ≤ x) (hx3 : x ≤ 3) :
    skTauRockIsomUpdate 1 1 2 2 (1 / 20) (1 / 4) x ![7, 0] ∉ Set.Icc (-1 : ℝ) 3 := by
  rw [skTauRockIsomUpdate_counterex_eq, Set.mem_Icc, not_and_or]
  left; push Not
  have hnoise : isomClampedNoise 1 1 2 (1 / 4) x ![7, 0] ≤ -25 / 4 := by
    rw [isomClampedNoise_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Nat.cast_ofNat]
    linarith [le_max_right (1 * (2 - x) * (1 / 4)) 0,
      max_eq_left (show 0 ≤ 1 * x * (1 / 4) by linarith)]
  obtain ⟨_, hA1⟩ := counterexA_bounds
  have hB := counterexB_bounds
  nlinarith

private lemma update_exit_left {x : ℝ} (hxm1 : -1 ≤ x) (hx1 : x < 1) :
    skTauRockIsomUpdate 1 1 2 2 (1 / 20) (1 / 4) x ![0, 7] ∉ Set.Icc (-1 : ℝ) 3 := by
  rw [skTauRockIsomUpdate_counterex_eq, Set.mem_Icc, not_and_or]
  right; push Not
  have hnoise : 25 / 4 ≤ isomClampedNoise 1 1 2 (1 / 4) x ![0, 7] := by
    rw [isomClampedNoise_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Nat.cast_ofNat]
    linarith [le_max_right (1 * x * (1 / 4)) 0,
      max_eq_left (show 0 ≤ 1 * (2 - x) * (1 / 4) by linarith)]
  obtain ⟨hA0, hA1⟩ := counterexA_bounds
  have hB := counterexB_bounds
  nlinarith

private lemma pi_poisson_singleton_two (r : Fin 2 → ℝ≥0) (c : Fin 2 → ℕ) :
    (Measure.pi fun j ↦ ProbabilityTheory.poissonMeasure (r j)) {c} =
      ProbabilityTheory.poissonMeasure (r 0) {c 0} *
        ProbabilityTheory.poissonMeasure (r 1) {c 1} := by
  have hset : ({c} : Set (Fin 2 → ℕ)) = Set.pi Set.univ fun j : Fin 2 ↦ {c j} := by
    ext d; simp [funext_iff]
  rw [hset, Measure.pi_pi, Fin.prod_univ_two]

private lemma exitProb_le_poisson_prod {u v : ℝ} (hu : 1 / 4 ≤ u) (hsum : u + v ≤ 1) :
    counterexExitProb ≤
      Real.exp (-u) * u ^ 7 / (Nat.factorial 7 : ℝ) * Real.exp (-v) := by
  have hexp : Real.exp (-1) ≤ Real.exp (-(u + v)) := Real.exp_le_exp.mpr (by linarith)
  have hpow : (1 / 4 : ℝ) ^ 7 ≤ u ^ 7 := by gcongr
  calc counterexExitProb = Real.exp (-1) * (1 / 4 : ℝ) ^ 7 / (Nat.factorial 7 : ℝ) := rfl
    _ ≤ Real.exp (-(u + v)) * u ^ 7 / (Nat.factorial 7 : ℝ) := by gcongr
    _ = Real.exp (-u) * u ^ 7 / (Nat.factorial 7 : ℝ) * Real.exp (-v) := by
        rw [neg_add, Real.exp_add]; ring

private lemma isomPoissonKernel_exit_ge {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 3) :
    ∃ c : Fin 2 → ℕ,
      skTauRockIsomUpdate 1 1 2 2 (1 / 20) (1 / 4) x c ∉ Set.Icc (-1 : ℝ) 3 ∧
        ENNReal.ofReal counterexExitProb ≤ isomPoissonKernel 1 1 2 (1 / 4) x {c} := by
  rw [Set.mem_Icc] at hx
  set r0 : ℝ := (Real.toNNReal (1 * x * (1 / 4)) : ℝ)
  set r1 : ℝ := (Real.toNNReal (1 * (2 - x) * (1 / 4)) : ℝ)
  have hr0_def : r0 = max (1 * x * (1 / 4)) 0 := by simp [r0, Real.coe_toNNReal']
  have hr1_def : r1 = max (1 * (2 - x) * (1 / 4)) 0 := by simp [r1, Real.coe_toNNReal']
  rcases le_or_gt 1 x with hx1 | hx1
  · refine ⟨![7, 0], update_exit_right hx1 hx.2, ?_⟩
    rw [isomPoissonKernel_apply, ChemicalReactionNetwork.poissonCountsMeasure_def,
      pi_poisson_singleton_two]
    simp only [reversibleIsomerizationNetwork_propensity_zero,
      reversibleIsomerizationNetwork_propensity_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      ProbabilityTheory.poissonMeasure_singleton, Nat.factorial_zero, Nat.cast_one, pow_zero,
      mul_one, div_one]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr0 : r0 = x / 4 := by rw [hr0_def, max_eq_left (by linarith)]; ring
    have hr1 : r1 ≤ 1 / 4 := by rw [hr1_def]; exact max_le (by linarith) (by norm_num)
    exact exitProb_le_poisson_prod (by linarith) (by linarith [hx.2])
  · refine ⟨![0, 7], update_exit_left hx.1 hx1, ?_⟩
    rw [isomPoissonKernel_apply, ChemicalReactionNetwork.poissonCountsMeasure_def,
      pi_poisson_singleton_two]
    simp only [reversibleIsomerizationNetwork_propensity_zero,
      reversibleIsomerizationNetwork_propensity_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      ProbabilityTheory.poissonMeasure_singleton, Nat.factorial_zero, Nat.cast_one, pow_zero,
      mul_one, div_one]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr1 : r1 = (2 - x) / 4 := by rw [hr1_def, max_eq_left (by linarith)]; ring
    have hr0 : r0 ≤ 1 / 4 := by rw [hr0_def]; exact max_le (by linarith) (by norm_num)
    have hle := exitProb_le_poisson_prod (u := r1) (v := r0) (by linarith) (by linarith [hx.1])
    linarith

private lemma skTauRockIsomKernel_exit_ge {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 3) :
    ENNReal.ofReal counterexExitProb ≤
      skTauRockIsomKernel 1 1 2 2 (1 / 20) (1 / 4) x (Set.Icc (-1 : ℝ) 3)ᶜ := by
  obtain ⟨c, hc_out, hc_prob⟩ := isomPoissonKernel_exit_ge hx
  have hup : Measurable (skTauRockIsomUpdate 1 1 2 2 (1 / 20) (1 / 4) x) :=
    (measurable_skTauRockIsomUpdate 1 1 2 2 (1 / 20) (1 / 4)).comp measurable_prodMk_left
  rw [skTauRockIsomKernel_apply, Measure.map_apply hup measurableSet_Icc.compl]
  exact hc_prob.trans (measure_mono (Set.singleton_subset_iff.mpr hc_out))

private lemma integral_counterexExcess_ge_quarter_mul_compl (n : ℕ) :
    (1 / 4 : ℝ) * (counterexChain.map fun ω ↦ ω n).real (Set.Icc (-1 : ℝ) 3)ᶜ ≤
      ∫ ω, counterexExcess (ω n) ∂counterexChain := by
  set μn := counterexChain.map fun ω ↦ ω n
  have hν : MemLp id 2 (Measure.dirac (1 : ℝ)) := memLp_dirac (by norm_num)
  have hμn : MemLp id 2 μn :=
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply n).aemeasurable).mpr
      (skTauRockIsomChain_memLp_two (c₁ := 1) (c₂ := 1) 2 (by norm_num) (s := 2) (by decide)
        (ε := 1 / 20) (by norm_num) (1 / 4) hν n)
  have hint_ex : Integrable counterexExcess μn :=
    (integrable_clampedRates 1 1 2 (1 / 4) (hμn.integrable one_le_two)).sub (integrable_const _)
  have hint_ind : Integrable ((Set.Icc (-1 : ℝ) 3)ᶜ.indicator fun _ ↦ (1 / 4 : ℝ)) μn :=
    (integrable_const _).indicator measurableSet_Icc.compl
  have hmono : ∀ x : ℝ, ((Set.Icc (-1 : ℝ) 3)ᶜ.indicator fun _ ↦ (1 / 4 : ℝ)) x ≤
      counterexExcess x := fun x ↦ by
    by_cases hx : x ∈ (Set.Icc (-1 : ℝ) 3)ᶜ
    · rw [Set.indicator_of_mem hx]; exact counterexExcess_ge_quarter_of_not_mem hx
    · rw [Set.indicator_of_notMem hx]; exact counterexExcess_nonneg x
  have hmap_int : ∫ ω, counterexExcess (ω n) ∂counterexChain = ∫ x, counterexExcess x ∂μn :=
    (integral_map (measurable_pi_apply n).aemeasurable
      measurable_counterexExcess.aestronglyMeasurable).symm
  rw [hmap_int]
  calc (1 / 4 : ℝ) * μn.real (Set.Icc (-1 : ℝ) 3)ᶜ
      = ∫ x, ((Set.Icc (-1 : ℝ) 3)ᶜ.indicator fun _ ↦ (1 / 4 : ℝ)) x ∂μn := by
        rw [integral_indicator_const _ measurableSet_Icc.compl, smul_eq_mul]; ring
    _ ≤ ∫ x, counterexExcess x ∂μn := integral_mono hint_ind hint_ex hmono

private lemma real_compl_succ_ge_of_real_mem_ge (n : ℕ)
    (h : 1 / 2 ≤ (counterexChain.map fun ω ↦ ω n).real (Set.Icc (-1 : ℝ) 3)) :
    counterexExitProb / 2 ≤
      (counterexChain.map fun ω ↦ ω (n + 1)).real (Set.Icc (-1 : ℝ) 3)ᶜ := by
  set μn := counterexChain.map fun ω ↦ ω n
  set κ := skTauRockIsomKernel 1 1 2 2 (1 / 20) (1 / 4)
  have hbind : (counterexChain.map fun ω ↦ ω (n + 1)) (Set.Icc (-1 : ℝ) 3)ᶜ =
      ∫⁻ x, κ x (Set.Icc (-1 : ℝ) 3)ᶜ ∂μn := by
    rw [counterexChain, skTauRockIsomChain_def, TauCeti.Probability.markovChainLaw_map_eval_succ,
      ← skTauRockIsomChain_def, ← counterexChain,
      Measure.bind_apply measurableSet_Icc.compl (Kernel.aemeasurable _)]
  have hlow : ENNReal.ofReal (counterexExitProb / 2) ≤
      (counterexChain.map fun ω ↦ ω (n + 1)) (Set.Icc (-1 : ℝ) 3)ᶜ := by
    rw [hbind]
    calc ENNReal.ofReal (counterexExitProb / 2)
        = ENNReal.ofReal counterexExitProb * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul counterexExitProb_pos.le]; ring_nf
      _ ≤ ENNReal.ofReal counterexExitProb * μn (Set.Icc (-1 : ℝ) 3) := by
          gcongr
          rw [← ENNReal.ofReal_toReal (measure_ne_top μn _)]
          exact ENNReal.ofReal_le_ofReal h
      _ = ∫⁻ _ in Set.Icc (-1 : ℝ) 3, ENNReal.ofReal counterexExitProb ∂μn := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Set.Icc (-1 : ℝ) 3, κ x (Set.Icc (-1 : ℝ) 3)ᶜ ∂μn :=
          setLIntegral_mono' measurableSet_Icc fun x hx ↦ skTauRockIsomKernel_exit_ge hx
      _ ≤ ∫⁻ x, κ x (Set.Icc (-1 : ℝ) 3)ᶜ ∂μn := setLIntegral_le_lintegral _ _
  have htop : (counterexChain.map fun ω ↦ ω (n + 1)) (Set.Icc (-1 : ℝ) 3)ᶜ ≠ ⊤ :=
    measure_ne_top _ _
  have hreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top htop).mpr hlow
  rwa [ENNReal.toReal_ofReal (div_nonneg counterexExitProb_pos.le zero_le_two)] at hreal

private lemma counterexExcess_pair_lower_bound (n : ℕ) :
    counterexDelta ≤ ∫ ω, counterexExcess (ω n) ∂counterexChain ∨
      counterexDelta ≤ ∫ ω, counterexExcess (ω (n + 1)) ∂counterexChain := by
  set μn := counterexChain.map fun ω ↦ ω n
  have hsum_prob : μn.real (Set.Icc (-1 : ℝ) 3) + μn.real (Set.Icc (-1 : ℝ) 3)ᶜ = 1 :=
    probReal_add_probReal_compl measurableSet_Icc
  rcases le_or_gt (1 / 2 : ℝ) (μn.real (Set.Icc (-1 : ℝ) 3)ᶜ) with hcompl | hmem
  · refine Or.inl ((min_le_left _ _).trans ?_)
    have hge := integral_counterexExcess_ge_quarter_mul_compl n
    linarith
  · have hsucc := real_compl_succ_ge_of_real_mem_ge n (by linarith)
    refine Or.inr ((min_le_right _ _).trans ?_)
    have hge := integral_counterexExcess_ge_quarter_mul_compl (n + 1)
    linarith

/-! ### Two-step variance lower bound and main disproofs -/

private lemma integral_clampedRates_counterex_eq (n : ℕ) :
    ∫ ω, (max (1 * ω n * (1 / 4)) 0 + max (1 * (2 - ω n) * (1 / 4)) 0) ∂counterexChain =
      ∫ ω, counterexExcess (ω n) ∂counterexChain + 1 / 2 := by
  have hν : MemLp id 2 (Measure.dirac (1 : ℝ)) := memLp_dirac (by norm_num)
  have hint_n := (skTauRockIsomChain_memLp_two (c₁ := 1) (c₂ := 1) 2 (by norm_num) (s := 2)
    (by decide) (ε := 1 / 20) (by norm_num) (1 / 4) hν n).integrable one_le_two
  have h1 : Integrable (fun ω : ℕ → ℝ ↦
      max (1 * ω n * (1 / 4)) 0 + max (1 * (2 - ω n) * (1 / 4)) 0) counterexChain :=
    integrable_clampedRates 1 1 2 (1 / 4) hint_n
  simp only [counterexExcess]
  rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul]; ring

private lemma skTauRockIsomChain_counterex_two_step_lower (k : ℕ) :
    counterexLower k ≤ counterexDiff (2 * k) := by
  have hB_lo := counterexB_bounds
  have hA2_lt := counterexA_sq_lt
  have h1mA4 : 0 < 1 - counterexA ^ 4 := by linarith [counterexA_pow_four_lt]
  have hB2_pos : 0 < counterexB ^ 2 := by nlinarith
  have hν : MemLp id 2 (Measure.dirac (1 : ℝ)) := memLp_dirac (by norm_num)
  have hL_eq : counterexL = counterexA ^ 2 * counterexL + counterexB ^ 2 * (1 / 2) := by
    have hsv : stationaryVariance 1 1 2 = 1 / 2 := by
      rw [stationaryVariance_def, reversibleIsomerizationLambda_def]; norm_num
    have h1mA2 : 1 - counterexA ^ 2 ≠ 0 := by linarith
    rw [counterexL, counterex_z_eq, hsv, varianceAmpC_def, ← counterexA, ← counterexB]
    field_simp [h1mA2]; ring
  have hd_step : ∀ n, counterexDiff (n + 1) =
      counterexA ^ 2 * counterexDiff n +
        counterexB ^ 2 * ∫ ω, counterexExcess (ω n) ∂counterexChain := fun n ↦ by
    have hv := skTauRockIsomChain_variance_step (c₁ := 1) (c₂ := 1) (XT := 2) (by norm_num)
      (s := 2) (by decide) (ε := 1 / 20) (by norm_num) (1 / 4) hν n
    have he_eq := integral_clampedRates_counterex_eq n
    rw [counterexDiff, counterexDiff, counterexChain] at *
    rw [hv, counterex_z_eq, ← counterexA, ← counterexB, he_eq]
    linear_combination -hL_eq
  have hd_two : ∀ n, counterexA ^ 4 * counterexDiff n + counterexEta ≤ counterexDiff (n + 2) :=
    fun n ↦ by
      set e0 := ∫ ω, counterexExcess (ω n) ∂counterexChain
      set e1 := ∫ ω, counterexExcess (ω (n + 1)) ∂counterexChain
      have h2 : counterexDiff (n + 2) =
          counterexA ^ 4 * counterexDiff n + counterexB ^ 2 * (counterexA ^ 2 * e0 + e1) := by
        rw [hd_step (n + 1), hd_step n]; ring
      have he0 : 0 ≤ e0 := integral_nonneg fun ω ↦ counterexExcess_nonneg (ω n)
      have he1 : 0 ≤ e1 := integral_nonneg fun ω ↦ counterexExcess_nonneg (ω (n + 1))
      have hδ0 : 0 ≤ counterexDelta :=
        le_min (by norm_num) (by linarith [counterexExitProb_pos])
      have hpair : counterexA ^ 2 * counterexDelta ≤ counterexA ^ 2 * e0 + e1 := by
        rcases counterexExcess_pair_lower_bound n with h0 | h1
        · linarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg counterexA)]
        · linarith [mul_le_mul_of_nonneg_right hA2_lt.le hδ0,
            mul_nonneg (sq_nonneg counterexA) he0]
      rw [h2]
      have hmul : counterexEta ≤ counterexB ^ 2 * (counterexA ^ 2 * e0 + e1) :=
        mul_le_mul_of_nonneg_left hpair hB2_pos.le
      linarith
  induction k with
  | zero => simp [counterexLower]
  | succ m ih =>
    have hstep := hd_two (2 * m)
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    have hmul : counterexA ^ 4 * counterexLower m ≤ counterexA ^ 4 * counterexDiff (2 * m) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have halg : counterexA ^ 4 * counterexLower m + counterexEta = counterexLower (m + 1) := by
      simp only [counterexLower]
      rw [pow_succ']
      field_simp [h1mA4.ne']
      ring
    linarith

private lemma tendsto_counterex_lower_bound :
    Tendsto counterexLower atTop (𝓝 (counterexEta / (1 - counterexA ^ 4))) := by
  have hA4_nonneg : 0 ≤ counterexA ^ 4 := by positivity
  have hpow : Tendsto (fun k : ℕ ↦ (counterexA ^ 4) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hA4_nonneg counterexA_pow_four_lt
  have hlim : Tendsto counterexLower atTop
      (𝓝 (0 * counterexDiff 0 + counterexEta * (1 - 0) / (1 - counterexA ^ 4))) :=
    (hpow.mul_const (counterexDiff 0)).add
      (((tendsto_const_nhds.sub hpow).const_mul counterexEta).div_const _)
  simpa using hlim

private lemma not_tendsto_of_two_step_lower {f : ℕ → ℝ} {L : ℝ}
    (hle : ∀ k, counterexLower k ≤ f (2 * k) - L) : ¬ Tendsto f atTop (𝓝 L) := by
  intro ht
  have hd_tend : Tendsto (fun n ↦ f n - L) atTop (𝓝 0) := by simpa using ht.sub_const L
  have htwo : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hd_even : Tendsto (fun k : ℕ ↦ f (2 * k) - L) atTop (𝓝 0) := hd_tend.comp htwo
  have hle0 : counterexEta / (1 - counterexA ^ 4) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_counterex_lower_bound hd_even (Filter.Eventually.of_forall hle)
  linarith [counterex_limit_pos]

/-- Disproof of the unconditioned asymptotic variance equality of Theorem 4.3
(``) for the clamped Poisson chain `skTauRockIsomChain`: for
`c₁ = 1, c₂ = 1, XT = 2, s = 2, ε = 1 / 20, τ = 1 / 4`, and `ν = Measure.dirac 1`, the stability
condition `τ |λ| ≤ β(ε) s²` holds, yet `Var(X_n)` does not converge to
`c_s(τ λ) Var(X_∞)`. -/
theorem skTauRockIsomChain_not_tendsto_varianceAmpC :
    (1 / 4 : ℝ) * |reversibleIsomerizationLambda 1 1| ≤ rkcBeta (1 / 20) * (2 : ℝ) ^ 2 ∧
      ¬ Tendsto (fun n ↦ ProbabilityTheory.variance (fun ω : ℕ → ℝ ↦ ω n)
            (skTauRockIsomChain (Measure.dirac 1) 1 1 2 2 (1 / 20) (1 / 4)))
          atTop
          (𝓝 (varianceAmpC 2 (1 / 20) ((1 / 4) * reversibleIsomerizationLambda 1 1) *
            stationaryVariance 1 1 2)) :=
  ⟨stab_cond_counterex,
    not_tendsto_of_two_step_lower skTauRockIsomChain_counterex_two_step_lower⟩

/-- Disproof of the unconditioned asymptotic postprocessed variance equality of Theorem 4.5
(``) for the clamped Poisson chain `pskTauRockIsomChain`: for
`c₁ = 1, c₂ = 1, XT = 2, s = 2, ε = 1 / 20, τ = 1 / 4`, and `ν = Measure.dirac 1`, the stability
condition `τ |λ| ≤ β(ε) s²` holds, yet `Var(X̄_n)` does not converge to
`c̄_s(τ λ) Var(X_∞)`. -/
theorem pskTauRockIsomChain_not_tendsto_postVarianceAmpCBar :
    let P := pskTauRockIsomChain (Measure.dirac 1) 1 1 2 2 (1 / 20) (1 / 4)
    let XBar : ℕ → (ℕ → ℝ × (Fin 2 → ℕ)) → ℝ := fun n ω ↦
      pskScalarPostprocess 2 (1 / 20) (ω n).1
        (isomClampedNoise 1 1 2 (1 / 4) (ω n).1 (ω n).2)
    (1 / 4 : ℝ) * |reversibleIsomerizationLambda 1 1| ≤ rkcBeta (1 / 20) * (2 : ℝ) ^ 2 ∧
      ¬ Tendsto (fun n ↦ ProbabilityTheory.variance (XBar n) P)
          atTop
          (𝓝 (postVarianceAmpCBar 2 (1 / 20) (pskAlpha 2 (1 / 20))
              ((1 / 4) * reversibleIsomerizationLambda 1 1) *
            stationaryVariance 1 1 2)) := by
  dsimp only
  refine ⟨stab_cond_counterex, not_tendsto_of_two_step_lower fun k ↦ ?_⟩
  have hν : MemLp id 2 (Measure.dirac (1 : ℝ)) := memLp_dirac (by norm_num)
  have hLbar_eq : counterexLBar = counterexL + pskAlpha 2 (1 / 20) ^ 2 * (1 / 2) := by
    have hsv : stationaryVariance 1 1 2 = 1 / 2 := by
      rw [stationaryVariance_def, reversibleIsomerizationLambda_def]; norm_num
    rw [counterexLBar, counterexL, counterex_z_eq, hsv, postVarianceAmpCBar_def]; ring
  have hveq := pskTauRockIsomChain_variance_eq (c₁ := 1) (c₂ := 1) (XT := 2) (by norm_num)
    (s := 2) (by decide) (ε := 1 / 20) (by norm_num) (1 / 4) hν (2 * k)
  have hmul_nonneg :
      0 ≤ pskAlpha 2 (1 / 20) ^ 2 * ∫ ω, counterexExcess (ω (2 * k)) ∂counterexChain :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun ω ↦ counterexExcess_nonneg (ω (2 * k)))
  have hlow := skTauRockIsomChain_counterex_two_step_lower k
  rw [counterexDiff] at hlow
  rw [hveq, ← counterexChain, integral_clampedRates_counterex_eq (2 * k), ← counterexLBar, hLbar_eq]
  linarith

end Papers.arxiv_2106_09339
