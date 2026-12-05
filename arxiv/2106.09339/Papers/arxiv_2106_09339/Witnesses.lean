module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Assyr Abdulle, Lia Gander, and Giacomo Rosilho de Souza, "Optimal explicit stabilized postprocessed
tau-leap method for the simulation of chemical kinetics", arXiv:2106.09339 (v1),
https://arxiv.org/abs/2106.09339. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2106_09339.ErgodicConvergence

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Non-degenerate Poisson-process witnesses for SK-tau-ROCK and PSK-tau-ROCK

Unconditional, non-degenerate `Measure.infinitePi` time-inhomogeneous Poisson-difference process
constructions jointly inhabiting the hypotheses and conclusions of the headline process convergence
and stability theorems in `Papers.arxiv_2106_09339.ErgodicConvergence` (`thm_sktaurock`,
`cor_sktaurock_mean_square_stable`, `thm_post`, `thm_post_pskAlpha`, and
`skTauRock_process_variance_closed_form`). All results in this module are proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2106_09339.exists_nondegenerate_sktaurock_witness`: symmetric reversible
  isomerization witness (`c₁ = 1`, `c₂ = 1`, `XT = 2`, `s = 2`, `ε = 1 / 20`, `τ = 1 / 4`,
  `x₀ = 2`) jointly inhabiting `thm_sktaurock` and `thm_post_pskAlpha` with strictly positive
  stationary variance, limiting variances, noise variances, and non-stationary initial mean.
* `Papers.arxiv_2106_09339.exists_nondegenerate_asymmetric_sktaurock_witness`: asymmetric
  reversible isomerization witness (`c₁ = 2`, `c₂ = 1`, `XT = 3`, `s = 2`, `ε = 1 / 20`,
  `τ = 1 / 4`, `x₀ = 2`) with strictly time-varying mean jointly inhabiting `thm_sktaurock`,
  `thm_post`, `thm_post_pskAlpha`, and `skTauRock_process_variance_closed_form`.
* `Papers.arxiv_2106_09339.exists_nondegenerate_irrev_witness`: irreversible decay witness
  (`c₁ = 1`, `c₂ = 0`, `XT = 2`, `s = 2`, `ε = 1 / 20`, `τ = 1 / 4`, `x₀ = 2`) inhabiting
  `cor_sktaurock_mean_square_stable` with strictly positive noise variances and `Var(X₁) > 0`.
-/

public section

open Filter MeasureTheory NumericalAnalysis ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2106_09339

/-! ### Shared time-inhomogeneous Poisson-difference process construction -/

private noncomputable def witnessMean (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ x₀ : ℝ) (n : ℕ) : ℝ :=
  stationaryMean c₁ c₂ XT +
    stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ n * (x₀ - stationaryMean c₁ c₂ XT)

private noncomputable def witnessNoise (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ x₀ : ℝ) (n : ℕ)
    (c : Fin 2 → ℕ) : ℝ :=
  (reversibleIsomerizationNetwork c₁ c₂ XT).compensatedNoise
    (fun _ ↦ witnessMean c₁ c₂ XT s ε τ x₀ n) τ c 0

private noncomputable def witnessStepMeasure (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ x₀ : ℝ) (n : ℕ) :
    Measure (Fin 2 → ℕ) :=
  (reversibleIsomerizationNetwork c₁ c₂ XT).poissonCountsMeasure
    (fun _ ↦ witnessMean c₁ c₂ XT s ε τ x₀ n) τ

private noncomputable def witnessMeasure (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ x₀ : ℝ) :
    Measure (ℕ → Fin 2 → ℕ) := Measure.infinitePi (witnessStepMeasure c₁ c₂ XT s ε τ x₀)

private noncomputable def witnessPrefix (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ x₀ : ℝ) :
    ∀ n : ℕ, (Set.Iio n → Fin 2 → ℕ) → ℝ
  | 0, _ => x₀
  | k + 1, v => skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ
      (fun _ ↦ witnessPrefix c₁ c₂ XT s ε τ x₀ k (fun i ↦ v ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      (fun _ ↦ witnessNoise c₁ c₂ XT s ε τ x₀ k (v ⟨k, Nat.lt_succ_self k⟩)) 0

private noncomputable def witnessX (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ x₀ : ℝ) (n : ℕ)
    (ω : ℕ → Fin 2 → ℕ) : ℝ := witnessPrefix c₁ c₂ XT s ε τ x₀ n (fun i ↦ ω i.1)

private noncomputable def witnessQ (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ x₀ : ℝ) (n : ℕ)
    (ω : ℕ → Fin 2 → ℕ) : ℝ := witnessNoise c₁ c₂ XT s ε τ x₀ n (ω n)

private lemma witnessMean_bounds {c₁ c₂ XT : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : 0 < c₁ + c₂) (hXT : 0 ≤ XT) {s : ℕ} {ε τ x₀ : ℝ}
    (hA0 : 0 ≤ stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂))
    (hA1 : stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) ≤ 1)
    (hx₀0 : 0 ≤ x₀) (hx₀XT : x₀ ≤ XT) (n : ℕ) :
    0 ≤ witnessMean c₁ c₂ XT s ε τ x₀ n ∧ witnessMean c₁ c₂ XT s ε τ x₀ n ≤ XT := by
  set A := stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂); set μ := stationaryMean c₁ c₂ XT
  have hμ0 : 0 ≤ μ := by
    rw [show μ = c₂ / |reversibleIsomerizationLambda c₁ c₂| * XT from stationaryMean_def _ _ _]
    exact mul_nonneg (div_nonneg hc₂ (abs_nonneg _)) hXT
  have hμXT : μ ≤ XT := by
    rw [show μ = c₂ / |reversibleIsomerizationLambda c₁ c₂| * XT from stationaryMean_def _ _ _,
      reversibleIsomerizationLambda_def, abs_neg, abs_of_pos hsum]
    nlinarith [(div_le_one hsum).2 (by linarith : c₂ ≤ c₁ + c₂)]
  have hAn0 : 0 ≤ A ^ n := pow_nonneg hA0 n; have hAn1 : A ^ n ≤ 1 := pow_le_one₀ hA0 hA1
  rw [show witnessMean c₁ c₂ XT s ε τ x₀ n = (1 - A ^ n) * μ + A ^ n * x₀ by
    simp only [witnessMean, A, μ]; ring]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma measurable_witnessNoise (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ x₀ : ℝ) (n : ℕ) :
    Measurable (witnessNoise c₁ c₂ XT s ε τ x₀ n) := by
  rw [show witnessNoise c₁ c₂ XT s ε τ x₀ n = fun c : Fin 2 → ℕ ↦
      ((c 1 : ℝ) - c₂ * (XT - witnessMean c₁ c₂ XT s ε τ x₀ n) * τ) -
        ((c 0 : ℝ) - c₁ * witnessMean c₁ c₂ XT s ε τ x₀ n * τ) from
    funext (reversibleIsomerizationNetwork_compensatedNoise_eq _ _ _ _ _)]
  exact ((Measurable.of_discrete.comp (measurable_pi_apply 1)).sub measurable_const).sub
    ((Measurable.of_discrete.comp (measurable_pi_apply 0)).sub measurable_const)

private lemma measurable_witnessPrefix {c₁ c₂ XT : ℝ} (hsum : c₁ + c₂ ≠ 0) {s : ℕ} (hs : 1 ≤ s)
    {ε : ℝ} (hε : 0 ≤ ε) (τ x₀ : ℝ) (n : ℕ) :
    Measurable (witnessPrefix c₁ c₂ XT s ε τ x₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ k ih =>
    let lam := reversibleIsomerizationLambda c₁ c₂; let z := τ * lam
    rw [show witnessPrefix c₁ c₂ XT s ε τ x₀ (k + 1) = fun v : Set.Iio (k + 1) → Fin 2 → ℕ ↦
        stabA s ε z * (witnessPrefix c₁ c₂ XT s ε τ x₀ k
          (fun i ↦ v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + c₂ * XT / lam) +
          stabB s ε z * witnessNoise c₁ c₂ XT s ε τ x₀ k (v ⟨k, Nat.lt_succ_self k⟩) -
          c₂ * XT / lam from funext fun v ↦ by
      have hred := skTauRockStep_reversibleIsomerization (XT := XT) hsum hs hε τ
        (witnessPrefix c₁ c₂ XT s ε τ x₀ k (fun i ↦ v ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
        (witnessNoise c₁ c₂ XT s ε τ x₀ k (v ⟨k, Nat.lt_succ_self k⟩))
      dsimp only at hred
      rw [witnessPrefix]; linarith]
    have hprev : Measurable fun v : Set.Iio (k + 1) → Fin 2 → ℕ ↦
        witnessPrefix c₁ c₂ XT s ε τ x₀ k (fun i ↦ v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) :=
      ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
    have hnoise : Measurable fun v : Set.Iio (k + 1) → Fin 2 → ℕ ↦
        witnessNoise c₁ c₂ XT s ε τ x₀ k (v ⟨k, Nat.lt_succ_self k⟩) :=
      (measurable_witnessNoise c₁ c₂ XT s ε τ x₀ k).comp (measurable_pi_apply _)
    exact (((hprev.add measurable_const).const_mul _).add (hnoise.const_mul _)).sub measurable_const

private lemma memLp_natCast_eval_poissonCounts (net : ChemicalReactionNetwork 1 2)
    (x : Fin 1 → ℝ) (τ : ℝ) (j : Fin 2) :
    MemLp (fun c : Fin 2 → ℕ ↦ (c j : ℝ)) 2 (net.poissonCountsMeasure x τ) := by
  let r : Fin 2 → ℝ≥0 := fun k ↦ Real.toNNReal (net.propensity k x * τ)
  have hmem := TauCeti.Probability.memLp_id_map_cast_poissonMeasure (r j) 2
  have hnat : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (ProbabilityTheory.poissonMeasure (r j)) := by
    simpa [Function.comp_def] using (memLp_map_measure_iff hmem.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).1 hmem
  rw [ChemicalReactionNetwork.poissonCountsMeasure_def]
  exact hnat.comp_measurePreserving
    (MeasureTheory.measurePreserving_eval (fun k ↦ ProbabilityTheory.poissonMeasure (r k)) j)

private lemma witness_process_properties {c₁ c₂ XT : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : 0 < c₁ + c₂) {s : ℕ} (hs : 1 ≤ s) {ε τ x₀ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hm_bounds : ∀ n,
      0 ≤ witnessMean c₁ c₂ XT s ε τ x₀ n ∧ witnessMean c₁ c₂ XT s ε τ x₀ n ≤ XT) :
    let P := witnessMeasure c₁ c₂ XT s ε τ x₀
    let X := witnessX c₁ c₂ XT s ε τ x₀; let Q := witnessQ c₁ c₂ XT s ε τ x₀
    IsProbabilityMeasure P ∧ MemLp (X 0) 2 P ∧
      (∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ
        (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0) ∧
      (∀ n, MemLp (Q n) 2 P) ∧ (∀ n, ∫ ω, Q n ω ∂P = 0) ∧ (∀ n, ∫ ω, X n ω * Q n ω ∂P = 0) ∧
      (∀ n, ∫ ω, X n ω ∂P = witnessMean c₁ c₂ XT s ε τ x₀ n) ∧
      (∀ n, ProbabilityTheory.variance (Q n) P =
        c₁ * (∫ ω, X n ω ∂P) * τ + c₂ * (XT - ∫ ω, X n ω ∂P) * τ) := by
  dsimp only; set P := witnessMeasure c₁ c₂ XT s ε τ x₀
  set X := witnessX c₁ c₂ XT s ε τ x₀; set Q := witnessQ c₁ c₂ XT s ε τ x₀
  have hstepProb : ∀ i, IsProbabilityMeasure (witnessStepMeasure c₁ c₂ XT s ε τ x₀ i) := fun i ↦ by
    dsimp only [witnessStepMeasure]; infer_instance
  have hP : IsProbabilityMeasure P := by dsimp only [P, witnessMeasure]; infer_instance
  have hX0 : MemLp (X 0) 2 P := by
    have hfun : X 0 = fun _ ↦ x₀ := rfl
    rw [hfun]; exact memLp_const x₀
  have hstep : ∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ
      (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0 := fun _ _ ↦ rfl
  have hmp : ∀ n, MeasurePreserving (fun ω : ℕ → Fin 2 → ℕ ↦ ω n) P
      (witnessStepMeasure c₁ c₂ XT s ε τ x₀ n) := fun n ↦
    measurePreserving_eval_infinitePi (witnessStepMeasure c₁ c₂ XT s ε τ x₀) n
  have hQ_mem_step : ∀ n, MemLp (witnessNoise c₁ c₂ XT s ε τ x₀ n) 2
      (witnessStepMeasure c₁ c₂ XT s ε τ x₀ n) := fun n ↦ by
    rw [show witnessNoise c₁ c₂ XT s ε τ x₀ n = fun c : Fin 2 → ℕ ↦
        ((c 1 : ℝ) - c₂ * (XT - witnessMean c₁ c₂ XT s ε τ x₀ n) * τ) -
          ((c 0 : ℝ) - c₁ * witnessMean c₁ c₂ XT s ε τ x₀ n * τ) from
      funext (reversibleIsomerizationNetwork_compensatedNoise_eq _ _ _ _ _)]
    exact ((memLp_natCast_eval_poissonCounts _ _ _ 1).sub (memLp_const _)).sub
      ((memLp_natCast_eval_poissonCounts _ _ _ 0).sub (memLp_const _))
  have hQ_mem : ∀ n, MemLp (Q n) 2 P := fun n ↦ (hQ_mem_step n).comp_measurePreserving (hmp n)
  have hQ_zero : ∀ n, ∫ ω, Q n ω ∂P = 0 := fun n ↦ by
    have hnonneg : ∀ j : Fin 2, 0 ≤ (reversibleIsomerizationNetwork c₁ c₂ XT).propensity j
        (fun _ ↦ witnessMean c₁ c₂ XT s ε τ x₀ n) * τ := fun j ↦ by
      obtain ⟨hm0, hmXT⟩ := hm_bounds n
      fin_cases j
      · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
          reversibleIsomerizationNetwork_propensity_zero]
        exact mul_nonneg (mul_nonneg hc₁ hm0) hτ.le
      · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
          reversibleIsomerizationNetwork_propensity_one]
        exact mul_nonneg (mul_nonneg hc₂ (sub_nonneg.mpr hmXT)) hτ.le
    have hcomp : ∫ ω, Q n ω ∂P =
        ∫ c, witnessNoise c₁ c₂ XT s ε τ x₀ n c ∂(P.map fun ω ↦ ω n) := by
      simpa only [Q, witnessQ] using (integral_map (μ := P) (measurable_pi_apply n).aemeasurable
        (measurable_witnessNoise c₁ c₂ XT s ε τ x₀ n).aestronglyMeasurable).symm
    rw [hcomp, (hmp n).map_eq]
    exact (reversibleIsomerizationNetwork c₁ c₂ XT).integral_compensatedNoise_coord_eq_zero
      (fun _ ↦ witnessMean c₁ c₂ XT s ε τ x₀ n) τ hnonneg 0
  have hQ_orth : ∀ n, ∫ ω, X n ω * Q n ω ∂P = 0 := fun n ↦ by
    have hind : iIndepFun (fun i (ω : ℕ → Fin 2 → ℕ) ↦ ω i) P :=
      iIndepFun_infinitePi (X := fun _ (c : Fin 2 → ℕ) ↦ c) fun _ ↦ measurable_id
    have hind_set := hind.indepFun_set (Set.Iio n) {n} (by simp) (fun i ↦ measurable_pi_apply i)
    have hX_pref := measurable_witnessPrefix (XT := XT) hsum.ne' hs hε.le τ x₀ n
    have hQ_fac : Measurable fun f : ({n} : Set ℕ) → Fin 2 → ℕ ↦
        witnessNoise c₁ c₂ XT s ε τ x₀ n (f ⟨n, Set.mem_singleton n⟩) :=
      (measurable_witnessNoise c₁ c₂ XT s ε τ x₀ n).comp (measurable_pi_apply _)
    have hind_XQ : IndepFun (X n) (Q n) P := hind_set.comp hX_pref hQ_fac
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_XQ
        (hX_pref.comp (measurable_pi_iff.mpr fun i ↦
          measurable_pi_apply i.1)).aestronglyMeasurable
        (hQ_mem n).aestronglyMeasurable, hQ_zero n, mul_zero]
  have hX_mean : ∀ n, ∫ ω, X n ω ∂P = witnessMean c₁ c₂ XT s ε τ x₀ n := fun n ↦ by
    have hclosed := m_recurrence_closed_form (m := fun k ↦ ∫ ω, X k ω ∂P)
      (skTauRock_process_mean_recurrence hs hε.le hsum hX0 hstep hQ_mem hQ_zero) n
    have h0 : ∫ ω, X 0 ω ∂P = x₀ := by
      have hfun : X 0 = fun _ ↦ x₀ := rfl
      rw [hfun, integral_const, probReal_univ, one_smul]
    rw [h0] at hclosed; dsimp only [witnessMean]; linarith
  have hQ_var : ∀ n, ProbabilityTheory.variance (Q n) P =
      c₁ * (∫ ω, X n ω ∂P) * τ + c₂ * (XT - ∫ ω, X n ω ∂P) * τ := fun n ↦ by
    obtain ⟨hm0, hmXT⟩ := hm_bounds n
    have hvar_eq : ProbabilityTheory.variance (Q n) P =
        ProbabilityTheory.variance (witnessNoise c₁ c₂ XT s ε τ x₀ n)
          (witnessStepMeasure c₁ c₂ XT s ε τ x₀ n) :=
      (hmp n).variance_fun_comp (hQ_mem_step n).aestronglyMeasurable.aemeasurable
    have hvar_noise : ProbabilityTheory.variance (witnessNoise c₁ c₂ XT s ε τ x₀ n)
        (witnessStepMeasure c₁ c₂ XT s ε τ x₀ n) =
        c₁ * witnessMean c₁ c₂ XT s ε τ x₀ n * τ +
          c₂ * (XT - witnessMean c₁ c₂ XT s ε τ x₀ n) * τ :=
      reversibleIsomerizationNetwork_variance_compensatedNoise_eq c₁ c₂ XT
        (witnessMean c₁ c₂ XT s ε τ x₀ n) τ
        (mul_nonneg (mul_nonneg hc₁ hm0) hτ.le)
        (mul_nonneg (mul_nonneg hc₂ (sub_nonneg.mpr hmXT)) hτ.le)
    rw [hvar_eq, hvar_noise, hX_mean n]
  exact ⟨hP, hX0, hstep, hQ_mem, hQ_zero, hQ_orth, hX_mean, hQ_var⟩

private lemma witness_s2_params {c₁ c₂ XT : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : 0 < c₁ + c₂) (hsum_le : c₁ + c₂ ≤ 3) (hXT : 2 ≤ XT) :
    let z := (1 / 4 : ℝ) * reversibleIsomerizationLambda c₁ c₂
    ((1 / 4 : ℝ) * |reversibleIsomerizationLambda c₁ c₂| ≤ rkcBeta (1 / 20) * (2 : ℝ) ^ 2) ∧
      |stabA 2 (1 / 20) z| < 1 ∧ 0 < stabA 2 (1 / 20) z ∧ 0 < stabB 2 (1 / 20) z ∧
      0 < varianceAmpC 2 (1 / 20) z ∧
      0 < postVarianceAmpCBar 2 (1 / 20) (pskAlpha 2 (1 / 20)) z ∧
      (∀ n, 0 ≤ witnessMean c₁ c₂ XT 2 (1 / 20) (1 / 4) 2 n ∧
        witnessMean c₁ c₂ XT 2 (1 / 20) (1 / 4) 2 n ≤ XT) := by
  dsimp only; set z := (1 / 4 : ℝ) * reversibleIsomerizationLambda c₁ c₂
  have hz_eq : z = -(c₁ + c₂) / 4 := by simp only [z, reversibleIsomerizationLambda_def]; ring
  have hstab : (1 / 4 : ℝ) * |reversibleIsomerizationLambda c₁ c₂| ≤
      rkcBeta (1 / 20) * (2 : ℝ) ^ 2 := by
    rw [reversibleIsomerizationLambda_def, abs_neg, abs_of_pos hsum, rkcBeta_def]; linarith
  have hA_abs := abs_stabA_lt_one_of_tau_rho_le (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 20)
    hsum (by norm_num : (0 : ℝ) < 1 / 4) hstab
  have hω0 : rkcOmegaZero 2 (1 / 20) = 81 / 80 := by rw [rkcOmegaZero_def]; norm_num
  have hT2 : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval x = 2 * x ^ 2 - 1 := fun x ↦ by
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, Polynomial.Chebyshev.T_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  have hU1 : ∀ x : ℝ, (Polynomial.Chebyshev.U ℝ (2 - 1 : ℕ)).eval x = 2 * x := fun x ↦ by
    rw [show (((2 - 1 : ℕ) : ℤ)) = 1 from rfl, Polynomial.Chebyshev.U_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  have hω1 : rkcOmegaOne 2 (1 / 20) = 3361 / 12960 := by
    rw [rkcOmegaOne_def, hT2, Polynomial.Chebyshev.T_derivative_eq_U,
      show (((2 : ℕ) : ℤ) - 1) = 1 from rfl, Polynomial.Chebyshev.U_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_intCast, Nat.cast_ofNat,
      Polynomial.eval_ofNat, Polynomial.eval_X, hω0]; norm_num
  have hx_gt : 4 / 5 < rkcOmegaZero 2 (1 / 20) + rkcOmegaOne 2 (1 / 20) * z := by
    rw [hω0, hω1]; linarith
  have hA_pos : 0 < stabA 2 (1 / 20) z := by
    rw [stabA_apply, hT2, hT2, hω0]; exact div_pos (by nlinarith) (by norm_num)
  have hB_pos : 0 < stabB 2 (1 / 20) z := by
    rw [stabB_def, hU1, hU1, hω0, hω1]
    exact mul_pos (div_pos (by linarith) (by norm_num)) (by linarith)
  have hden : 0 < 1 - stabA 2 (1 / 20) z ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (stabA 2 (1 / 20) z)]
  have hC : 0 < varianceAmpC 2 (1 / 20) z := by
    rw [varianceAmpC_def]; exact div_pos (mul_pos (by linarith) (pow_pos hB_pos 2)) hden
  refine ⟨hstab, hA_abs, hA_pos, hB_pos, hC, ?_, witnessMean_bounds hc₁ hc₂ hsum (by linarith)
    hA_pos.le (abs_lt.mp hA_abs).2.le (by norm_num) hXT⟩
  rw [postVarianceAmpCBar_def]; nlinarith [sq_nonneg (pskAlpha 2 (1 / 20))]

/-! ### Public non-degenerate witnesses -/

/-- Unconditional, non-degenerate Poisson-process witness for symmetric reversible isomerization
(`c₁ = 1`, `c₂ = 1`, `XT = 2`, `s = 2`, `ε = 1 / 20`, `τ = 1 / 4`, `x₀ = 2`), jointly inhabiting
`thm_sktaurock` and `thm_post_pskAlpha` with strictly positive stationary variance, limiting
variances, noise variances, and non-stationary initial expectation. -/
theorem exists_nondegenerate_sktaurock_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Q : ℕ → Ω → ℝ),
      MemLp (X 0) 2 P ∧
      (∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork 1 1 2) 2 (1 / 20) (1 / 4)
        (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0) ∧
      (∀ n, MemLp (Q n) 2 P) ∧ (∀ n, ∫ ω, Q n ω ∂P = 0) ∧ (∀ n, ∫ ω, X n ω * Q n ω ∂P = 0) ∧
      (∀ n, ProbabilityTheory.variance (Q n) P =
        1 * (∫ ω, X n ω ∂P) * (1 / 4) + 1 * (2 - ∫ ω, X n ω ∂P) * (1 / 4)) ∧
      IsAbsStableMeanAndVar X P ∧
      Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 (stationaryMean 1 1 2)) ∧
      Tendsto (fun n ↦ ProbabilityTheory.variance (X n) P) atTop
        (𝓝 (varianceAmpC 2 (1 / 20) ((1 / 4) * reversibleIsomerizationLambda 1 1) *
          stationaryVariance 1 1 2)) ∧
      IsAbsStableMeanAndVar (fun n ω ↦ pskScalarPostprocess 2 (1 / 20) (X n ω) (Q n ω)) P ∧
      Tendsto (fun n ↦ ∫ ω, pskScalarPostprocess 2 (1 / 20) (X n ω) (Q n ω) ∂P) atTop
        (𝓝 (stationaryMean 1 1 2)) ∧
      Tendsto (fun n ↦ ProbabilityTheory.variance
          (fun ω ↦ pskScalarPostprocess 2 (1 / 20) (X n ω) (Q n ω)) P) atTop
        (𝓝 (postVarianceAmpCBar 2 (1 / 20) (pskAlpha 2 (1 / 20))
            ((1 / 4) * reversibleIsomerizationLambda 1 1) *
          stationaryVariance 1 1 2)) ∧
      0 < stationaryVariance 1 1 2 ∧
      0 < varianceAmpC 2 (1 / 20) ((1 / 4) * reversibleIsomerizationLambda 1 1) *
        stationaryVariance 1 1 2 ∧
      0 < postVarianceAmpCBar 2 (1 / 20) (pskAlpha 2 (1 / 20))
        ((1 / 4) * reversibleIsomerizationLambda 1 1) * stationaryVariance 1 1 2 ∧
      ∫ ω, X 0 ω ∂P ≠ stationaryMean 1 1 2 ∧
      (∀ n, 0 < ProbabilityTheory.variance (Q n) P) := by
  obtain ⟨hstab, _, _, _, hC, hCbar, hm⟩ := witness_s2_params (c₁ := 1) (c₂ := 1) (XT := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hP, hX0, hstep, hQ_mem, hQ_zero, hQ_orth, hX_mean, hQ_var⟩ :=
    witness_process_properties (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 + 1)
      (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (0 : ℝ) < 1 / 4) hm
  have hthm := thm_sktaurock (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 + 1) hstab
    hX0 hstep hQ_mem hQ_zero hQ_orth hQ_var
  have hpost := thm_post_pskAlpha (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 + 1) hstab
    hX0 hstep hQ_mem hQ_zero hQ_orth hQ_var
  dsimp only at hpost
  have hstat : 0 < stationaryVariance 1 1 2 := by
    rw [stationaryVariance_def, reversibleIsomerizationLambda_def]; norm_num
  refine ⟨ℕ → Fin 2 → ℕ, inferInstance, witnessMeasure 1 1 2 2 (1 / 20) (1 / 4) 2, hP,
    witnessX 1 1 2 2 (1 / 20) (1 / 4) 2, witnessQ 1 1 2 2 (1 / 20) (1 / 4) 2,
    hX0, hstep, hQ_mem, hQ_zero, hQ_orth, hQ_var, hthm.1, hthm.2.1, hthm.2.2,
    hpost.1, hpost.2.1, hpost.2.2, hstat, mul_pos hC hstat, mul_pos hCbar hstat, ?_,
    fun n ↦ by rw [hQ_var n]; linarith⟩
  rw [hX_mean 0, witnessMean, pow_zero, one_mul, stationaryMean_def,
    reversibleIsomerizationLambda_def]; norm_num

/-- Unconditional, non-degenerate asymmetric Poisson-process witness (`c₁ = 2`, `c₂ = 1`, `XT = 3`,
`s = 2`, `ε = 1 / 20`, `τ = 1 / 4`, `x₀ = 2`) with strictly time-varying expectation
`E[X₀] ≠ E[X₁]`, jointly inhabiting `thm_sktaurock`, `thm_post`, `thm_post_pskAlpha`, and
`skTauRock_process_variance_closed_form` with strictly positive stationary, limiting, and noise
variances. -/
theorem exists_nondegenerate_asymmetric_sktaurock_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Q : ℕ → Ω → ℝ),
      MemLp (X 0) 2 P ∧
      (∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork 2 1 3) 2 (1 / 20) (1 / 4)
        (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0) ∧
      (∀ n, MemLp (Q n) 2 P) ∧ (∀ n, ∫ ω, Q n ω ∂P = 0) ∧ (∀ n, ∫ ω, X n ω * Q n ω ∂P = 0) ∧
      (∀ n, ProbabilityTheory.variance (Q n) P =
        2 * (∫ ω, X n ω ∂P) * (1 / 4) + 1 * (3 - ∫ ω, X n ω ∂P) * (1 / 4)) ∧
      IsAbsStableMeanAndVar X P ∧
      Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 (stationaryMean 2 1 3)) ∧
      Tendsto (fun n ↦ ProbabilityTheory.variance (X n) P) atTop
        (𝓝 (varianceAmpC 2 (1 / 20) ((1 / 4) * reversibleIsomerizationLambda 2 1) *
          stationaryVariance 2 1 3)) ∧
      (∀ α : ℝ,
        let XBar : ℕ → Ω → ℝ := fun n ω ↦ X n ω + α * Q n ω
        IsAbsStableMeanAndVar XBar P ∧
          Tendsto (fun n ↦ ∫ ω, XBar n ω ∂P) atTop (𝓝 (stationaryMean 2 1 3)) ∧
          Tendsto (fun n ↦ ProbabilityTheory.variance (XBar n) P) atTop
            (𝓝 (postVarianceAmpCBar 2 (1 / 20) α ((1 / 4) * reversibleIsomerizationLambda 2 1) *
              stationaryVariance 2 1 3))) ∧
      IsAbsStableMeanAndVar (fun n ω ↦ pskScalarPostprocess 2 (1 / 20) (X n ω) (Q n ω)) P ∧
      Tendsto (fun n ↦ ∫ ω, pskScalarPostprocess 2 (1 / 20) (X n ω) (Q n ω) ∂P) atTop
        (𝓝 (stationaryMean 2 1 3)) ∧
      Tendsto (fun n ↦ ProbabilityTheory.variance
          (fun ω ↦ pskScalarPostprocess 2 (1 / 20) (X n ω) (Q n ω)) P) atTop
        (𝓝 (postVarianceAmpCBar 2 (1 / 20) (pskAlpha 2 (1 / 20))
            ((1 / 4) * reversibleIsomerizationLambda 2 1) *
          stationaryVariance 2 1 3)) ∧
      (∀ n,
        let z := (1 / 4 : ℝ) * reversibleIsomerizationLambda 2 1
        let A := stabA 2 (1 / 20) z; let B := stabB 2 (1 / 20) z
        ProbabilityTheory.variance (X (n + 1)) P =
          A ^ (2 * (n + 1)) * ProbabilityTheory.variance (X 0) P +
            (2 - 1) * (1 / 4) * (∫ ω, X 0 ω ∂P - stationaryMean 2 1 3) * B ^ 2 * A ^ n *
              (1 - A ^ (n + 1)) / (1 - A) +
            (-2 * z * stationaryVariance 2 1 3) * B ^ 2 * (1 - A ^ (2 * (n + 1))) /
              (1 - A ^ 2)) ∧
      ∫ ω, X 0 ω ∂P ≠ ∫ ω, X 1 ω ∂P ∧
      0 < stationaryVariance 2 1 3 ∧
      0 < varianceAmpC 2 (1 / 20) ((1 / 4) * reversibleIsomerizationLambda 2 1) *
        stationaryVariance 2 1 3 ∧
      0 < postVarianceAmpCBar 2 (1 / 20) (pskAlpha 2 (1 / 20))
        ((1 / 4) * reversibleIsomerizationLambda 2 1) * stationaryVariance 2 1 3 ∧
      (∀ n, 0 < ProbabilityTheory.variance (Q n) P) := by
  obtain ⟨hstab, hA_abs, hA_pos, _, hC, hCbar, hm⟩ := witness_s2_params (c₁ := 2) (c₂ := 1)
    (XT := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs : 1 ≤ 2 := (by decide); have hε : (0 : ℝ) < 1 / 20 := (by norm_num)
  have hτ : (0 : ℝ) < 1 / 4 := (by norm_num); have hsum : (0 : ℝ) < 2 + 1 := (by norm_num)
  obtain ⟨hP, hX0, hstep, hQ_mem, hQ_zero, hQ_orth, hX_mean, hQ_var⟩ :=
    witness_process_properties (by norm_num) (by norm_num) hsum hs hε hτ hm
  have hA_lt := (abs_lt.mp hA_abs).2
  have hthm := thm_sktaurock hs hε hτ hsum hstab hX0 hstep hQ_mem hQ_zero hQ_orth hQ_var
  have hpost_all := fun α ↦ thm_post hs α hε hτ hsum hstab hX0 hstep hQ_mem hQ_zero hQ_orth hQ_var
  have hpost := thm_post_pskAlpha hs hε hτ hsum hstab hX0 hstep hQ_mem hQ_zero hQ_orth hQ_var
  dsimp only at hpost
  have hclosed := fun n ↦ skTauRock_process_variance_closed_form hs hε.le hsum (ne_of_lt hA_lt)
    (ne_of_gt (by linarith)) hX0 hstep hQ_mem hQ_zero hQ_orth hQ_var n
  have hstat : 0 < stationaryVariance 2 1 3 := by
    rw [stationaryVariance_def, reversibleIsomerizationLambda_def]; norm_num
  refine ⟨ℕ → Fin 2 → ℕ, inferInstance, witnessMeasure 2 1 3 2 (1 / 20) (1 / 4) 2, hP,
    witnessX 2 1 3 2 (1 / 20) (1 / 4) 2, witnessQ 2 1 3 2 (1 / 20) (1 / 4) 2,
    hX0, hstep, hQ_mem, hQ_zero, hQ_orth, hQ_var, hthm.1, hthm.2.1, hthm.2.2,
    hpost_all, hpost.1, hpost.2.1, hpost.2.2, hclosed, ?_, hstat,
    mul_pos hC hstat, mul_pos hCbar hstat,
    fun n ↦ by rw [hQ_var n, hX_mean n]; obtain ⟨hm0, hmXT⟩ := hm n; linarith⟩
  rw [hX_mean 0, hX_mean 1, witnessMean, witnessMean, pow_zero, pow_one, one_mul,
    show stationaryMean 2 1 3 = 1 by
      rw [stationaryMean_def, reversibleIsomerizationLambda_def]; norm_num]; linarith

/-- Unconditional, non-degenerate Poisson-process witness for irreversible decay (`c₁ = 1`,
`c₂ = 0`, `XT = 2`, `s = 2`, `ε = 1 / 20`, `τ = 1 / 4`, `x₀ = 2`), inhabiting
`cor_sktaurock_mean_square_stable` with initial expectation `2`, strictly positive noise variances
at every step, and strictly positive first-step state variance `Var(X₁) > 0`. -/
theorem exists_nondegenerate_irrev_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Q : ℕ → Ω → ℝ),
      MemLp (X 0) 2 P ∧
      (∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork 1 0 2) 2 (1 / 20) (1 / 4)
        (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0) ∧
      (∀ n, MemLp (Q n) 2 P) ∧ (∀ n, ∫ ω, Q n ω ∂P = 0) ∧ (∀ n, ∫ ω, X n ω * Q n ω ∂P = 0) ∧
      (∀ n, ProbabilityTheory.variance (Q n) P = 1 * (∫ ω, X n ω ∂P) * (1 / 4)) ∧
      IsMeanSquareStable X P ∧
      ∫ ω, X 0 ω ∂P = 2 ∧
      (∀ n, 0 < ProbabilityTheory.variance (Q n) P) ∧
      0 < ProbabilityTheory.variance (X 1) P := by
  obtain ⟨hstab, _, hA_pos, hB_pos, _, _, hm⟩ := witness_s2_params (c₁ := 1) (c₂ := 0) (XT := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hP, hX0, hstep, hQ_mem, hQ_zero, hQ_orth, hX_mean, hQ_var0⟩ :=
    witness_process_properties (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 + 0)
      (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (0 : ℝ) < 1 / 4) hm
  let P := witnessMeasure 1 0 2 2 (1 / 20) (1 / 4) 2
  let X := witnessX 1 0 2 2 (1 / 20) (1 / 4) 2; let Q := witnessQ 1 0 2 2 (1 / 20) (1 / 4) 2
  have hQ_var : ∀ n, ProbabilityTheory.variance (Q n) P = 1 * (∫ ω, X n ω ∂P) * (1 / 4) :=
    fun n ↦ by rw [hQ_var0 n]; ring
  have hmss := cor_sktaurock_mean_square_stable (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1) hstab
    hX0 hstep hQ_mem hQ_zero hQ_orth hQ_var
  have hQvar_pos : ∀ n, 0 < ProbabilityTheory.variance (Q n) P := fun n ↦ by
    rw [hQ_var n, hX_mean n, witnessMean, stationaryMean_c2_zero]; linarith [pow_pos hA_pos n]
  have hX1_var_pos : 0 < ProbabilityTheory.variance (X 1) P := by
    rw [skTauRock_process_variance_recurrence (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 20)
      (by norm_num : (0 : ℝ) < 1 + 0) hX0 hstep hQ_mem hQ_zero hQ_orth 0]
    have hv0 := ProbabilityTheory.variance_nonneg (X 0) P
    have hA2 : 0 ≤ stabA 2 (1 / 20) ((1 / 4) * reversibleIsomerizationLambda 1 0) ^ 2 := sq_nonneg _
    have hB2Q0 := mul_pos (pow_pos hB_pos 2) (hQvar_pos 0); nlinarith
  exact ⟨ℕ → Fin 2 → ℕ, inferInstance, P, hP, X, Q, hX0, hstep, hQ_mem, hQ_zero, hQ_orth, hQ_var,
    hmss, by rw [hX_mean 0, witnessMean, pow_zero, one_mul]; ring, hQvar_pos, hX1_var_pos⟩

end Papers.arxiv_2106_09339
