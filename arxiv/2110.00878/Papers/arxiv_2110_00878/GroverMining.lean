module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert R. Nerem, Daya R. Gaur, "Conditions
   for Advantageous Quantum Bitcoin Mining", arXiv:2110.00878, https://arxiv.org/abs/2110.00878.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential

import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grover Search, Mining Model, and Transition Probabilities (`arXiv:2110.00878`)

This module formalizes the Bitcoin mining problem (Section 3.1, Problem 2), the exact Grover
search success probability after `K` iterations (Section 2.3, Theorem 1 / `thm:prob`), and the
exact and approximate Markov-chain transition probabilities `ν`, `μ`, and `φ` (Section 3.2 and
Section 4.1.1) from Robert R. Nerem and Daya R. Gaur, *"Conditions for Advantageous Quantum
Bitcoin Mining"* (`arXiv:2110.00878`).

## Main definitions

* `Papers.arxiv_2110_00878.BlockHeader`, `IsFeasibleHeader`, `IsValidHeader`, `miningDifficulty`:
  block headers, feasibility, validity, and difficulty `D = 2 ^ 256 / τ` (Problem 2,
  `pro:mining`).
* `Papers.arxiv_2110_00878.groverAngleFromRatio`, `groverSingleSuccessProb`,
  `groverParallelSuccessProb`, `approxNu`: exact and small-power-regime quantum success
  probabilities (`eq:q success m=1`, `eq:q success`).
* `Papers.arxiv_2110_00878.classicalArrivalProb`: exponential classical arrival probability `μ`.
* `Papers.arxiv_2110_00878.aggressiveNormFactor`, `groverTimeSuccessProb`,
  `aggressiveSuccessProb`, `approxPhiIntegral`, `approxPhi`: exact and approximate aggressive
  mining transition probabilities (`eq:phi`).

## Main results

* `Papers.arxiv_2110_00878.grover_search_marked_prob`: Theorem 1 (`thm:prob`, Eq. (26) in
  Gingrich et al.), proved directly from `Cslib.Quantum.sum_regProb_run_grover`.
* `Papers.arxiv_2110_00878.classicalArrivalProb_eq_integral`,
  `Papers.arxiv_2110_00878.classicalArrivalProb_eq_cdf_expMeasure`,
  `Papers.arxiv_2110_00878.expMeasure_memoryless`: integral, CDF, and memorylessness identities
  for exponential inter-block arrival times.
* `Papers.arxiv_2110_00878.approxPhiIntegral_eq_approxPhi`: closed-form evaluation of the
  approximate aggressive mining integral.
-/

public section

namespace Papers.arxiv_2110_00878

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-! ### Bitcoin Block Headers and Mining Problem (Section 2.1, Section 3.1 / `pro:mining`) -/

/-- A simplified Bitcoin block header `(N, P, R, T)` consisting of a 32-bit nonce, 256-bit
previous block hash, 256-bit transaction Merkle root, and timestamp (Section 2.1 and Problem 2,
`pro:mining`). -/
@[ext]
structure BlockHeader where
  /-- The 32-bit block-header nonce `N ∈ 𝔹^{32}`. -/
  nonce : Fin 32 → Bool
  /-- The 256-bit previous block hash `P ∈ 𝔹^{256}`. -/
  prevHash : Fin 256 → Bool
  /-- The 256-bit Merkle root `R ∈ 𝔹^{256}` of the transaction list. -/
  merkleRoot : Fin 256 → Bool
  /-- The block timestamp `T`. -/
  timestamp : ℝ

/-- A block header is *feasible* for a fixed previous block hash `prevHash`, transaction Merkle
root `merkleRoot`, and valid timestamp window `(t₀, t₁)` when its fields match the constraints of
Problem 2 (`pro:mining`). -/
def IsFeasibleHeader (prevHash merkleRoot : Fin 256 → Bool) (t₀ t₁ : ℝ)
    (h : BlockHeader) : Prop :=
  h.prevHash = prevHash ∧ h.merkleRoot = merkleRoot ∧ t₀ < h.timestamp ∧ h.timestamp < t₁

/-- Characterization of feasible block headers (Problem 2). -/
theorem isFeasibleHeader_iff (prevHash merkleRoot : Fin 256 → Bool) (t₀ t₁ : ℝ)
    (h : BlockHeader) :
    IsFeasibleHeader prevHash merkleRoot t₀ t₁ h ↔
      h.prevHash = prevHash ∧ h.merkleRoot = merkleRoot ∧ t₀ < h.timestamp ∧ h.timestamp < t₁ :=
  Iff.rfl

/-- A block header is *valid* when it is feasible and its hash satisfies `f(H) < τ` (Problem 2,
`pro:mining`, `eq:satisfies`). -/
def IsValidHeader (hashFn : BlockHeader → ℕ) (τ : ℕ) (prevHash merkleRoot : Fin 256 → Bool)
    (t₀ t₁ : ℝ) (h : BlockHeader) : Prop :=
  IsFeasibleHeader prevHash merkleRoot t₀ t₁ h ∧ hashFn h < τ

/-- Characterization of valid block headers (`eq:satisfies`). -/
theorem isValidHeader_iff (hashFn : BlockHeader → ℕ) (τ : ℕ)
    (prevHash merkleRoot : Fin 256 → Bool) (t₀ t₁ : ℝ) (h : BlockHeader) :
    IsValidHeader hashFn τ prevHash merkleRoot t₀ t₁ h ↔
      IsFeasibleHeader prevHash merkleRoot t₀ t₁ h ∧ hashFn h < τ :=
  Iff.rfl

/-- Mining difficulty `D = 2 ^ 256 / τ` corresponding to a target hash threshold `τ`
(Section 3.1). -/
noncomputable def miningDifficulty (τ : ℝ) : ℝ :=
  (2 : ℝ) ^ 256 / τ

/-- Closed-form formula `D = 2 ^ 256 / τ` for mining difficulty. -/
theorem miningDifficulty_eq (τ : ℝ) : miningDifficulty τ = (2 : ℝ) ^ 256 / τ := by rfl

/-! ### Grover's Search Success Probability (Section 2.3 / `thm:prob`, Section 4.1.1) -/

/-- The Grover rotation angle `θ = arcsin(1 / √D)` for search ratio `D = N / M` (`thm:prob`). -/
noncomputable def groverAngleFromRatio (D : ℝ) : ℝ :=
  Real.arcsin (1 / Real.sqrt D)

/-- Closed-form formula for the Grover rotation angle `θ = arcsin(1 / √D)`. -/
theorem groverAngleFromRatio_eq (D : ℝ) :
    groverAngleFromRatio D = Real.arcsin (1 / Real.sqrt D) := by rfl

/-- The exact probability `sin²(2(K + 1/2)θ)` that measuring a single quantum register after `K`
Grover iterations yields a marked item, where `θ = arcsin(1 / √D)` (`thm:prob`,
`eq:q success m=1`). -/
noncomputable def groverSingleSuccessProb (D : ℝ) (K : ℕ) : ℝ :=
  Real.sin (2 * ((K : ℝ) + 1 / 2) * groverAngleFromRatio D) ^ 2

/-- Closed-form trigonometric formula for `groverSingleSuccessProb` (`eq:q success m=1`). -/
theorem groverSingleSuccessProb_eq (D : ℝ) (K : ℕ) :
    groverSingleSuccessProb D K =
      Real.sin (2 * ((K : ℝ) + 1 / 2) * groverAngleFromRatio D) ^ 2 := by rfl

/-- The Grover angle `searchAngle N M = arcsin(√(M / N))` from `Cslib.Quantum` equals
`groverAngleFromRatio (N / M) = arcsin(1 / √(N / M))` for all `N, M : ℕ`. -/
theorem searchAngle_eq_groverAngleFromRatio (N M : ℕ) :
    Cslib.Quantum.searchAngle N M = groverAngleFromRatio ((N : ℝ) / (M : ℝ)) := by
  rw [Cslib.Quantum.searchAngle, groverAngleFromRatio]
  congr 1
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [Real.sqrt_div (Nat.cast_nonneg M), Real.sqrt_div (Nat.cast_nonneg N), one_div_div]

/-- General-size Grover search success probability for `N > 0` items and oracle `x : Fin N → Bool`
after `K` Grover iterations, proved directly from `Cslib.Quantum.sum_regProb_run_grover`. -/
theorem grover_search_marked_prob_general {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (K : ℕ) :
    ∑ i with x i = true,
      Cslib.Quantum.regProb
        (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N) x K) i =
      groverSingleSuccessProb ((N : ℝ) / (Cslib.BitString.weight x : ℝ)) K := by
  rw [Cslib.Quantum.sum_regProb_run_grover hN x K, groverSingleSuccessProb,
    searchAngle_eq_groverAngleFromRatio]
  have harg : (2 * (K : ℝ) + 1) = 2 * ((K : ℝ) + 1 / 2) := by ring
  rw [harg]

/-- **Theorem 1** (`thm:prob`, Eq. (26) in Gingrich et al.): for a size `2 ^ n` unstructured
search problem with marked predicate `x : Fin (2 ^ n) → Bool` (having `M = weight x` marked
items), measuring after `K` Grover iterations yields a marked item with probability
`sin²(2(K + 1/2)θ)` where `θ = arcsin(1 / √(2 ^ n / M))`. -/
theorem grover_search_marked_prob (n : ℕ) (x : Fin (2 ^ n) → Bool) (K : ℕ) :
    ∑ i with x i = true,
      Cslib.Quantum.regProb
        (Cslib.Quantum.run (Cslib.Quantum.grover (2 ^ n)) (Cslib.Quantum.uniform (2 ^ n)) x K) i =
      groverSingleSuccessProb (((2 ^ n : ℕ) : ℝ) / (Cslib.BitString.weight x : ℝ)) K :=
  grover_search_marked_prob_general (by positivity) x K

/-- The single-register Grover success probability lies in `[0, 1]`. -/
theorem groverSingleSuccessProb_mem_Icc (D : ℝ) (K : ℕ) :
    groverSingleSuccessProb D K ∈ Set.Icc 0 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  simpa [groverSingleSuccessProb] using Real.sin_sq_le_one _

/-- The probability `ν = 1 - (1 - sin²(2(K + 1/2)θ))^m` that measuring `m` independent registers
after `K` Grover iterations yields at least one valid block (`eq:q success`). -/
noncomputable def groverParallelSuccessProb (D : ℝ) (m K : ℕ) : ℝ :=
  1 - (1 - groverSingleSuccessProb D K) ^ m

/-- Closed-form formula for `groverParallelSuccessProb` (`eq:q success`). -/
theorem groverParallelSuccessProb_eq (D : ℝ) (m K : ℕ) :
    groverParallelSuccessProb D m K = 1 - (1 - groverSingleSuccessProb D K) ^ m := by rfl

/-- The parallel Grover success probability `ν` lies in `[0, 1]`. -/
theorem groverParallelSuccessProb_mem_Icc (D : ℝ) (m K : ℕ) :
    groverParallelSuccessProb D m K ∈ Set.Icc 0 1 := by
  have hmem := groverSingleSuccessProb_mem_Icc D K
  have h0 : 0 ≤ 1 - groverSingleSuccessProb D K := sub_nonneg.mpr hmem.2
  have h1 : 1 - groverSingleSuccessProb D K ≤ 1 := sub_le_self 1 hmem.1
  refine ⟨?_, ?_⟩
  · exact sub_nonneg.mpr (pow_le_one₀ h0 h1)
  · exact sub_le_self 1 (pow_nonneg h0 m)

/-- The small-computational-power approximation `ν̃ = 4 m K² / D` to the parallel Grover
measurement success probability (Section 4.1.1). -/
noncomputable def approxNu (D m K : ℝ) : ℝ :=
  4 * m * K ^ 2 / D

/-- Explicit rational formula for `approxNu`. -/
theorem approxNu_eq_div (D m K : ℝ) : approxNu D m K = 4 * m * K ^ 2 / D := by rfl

/-- Upper Bernoulli bound `1 - (1 - u)^m ≤ m * u` for `u ∈ [0, 1]`, justifying the first-order
binomial approximation in Section 4.1.1. -/
theorem one_sub_one_sub_pow_le_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (m : ℕ) :
    1 - (1 - u) ^ m ≤ (m : ℝ) * u := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 0 ≤ (1 - u) ^ m := pow_nonneg (sub_nonneg.mpr hu1) m
    have hpow1 : (1 - u) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hu1) (sub_le_self 1 hu0)
    push_cast
    rw [pow_succ (1 - u) m]
    nlinarith

/-- Second-order Bonferroni/binomial lower bound `m * u - m(m - 1)/2 * u² ≤ 1 - (1 - u)^m` for
`u ∈ [0, 1]`. -/
theorem mul_sub_sq_le_one_sub_one_sub_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (m : ℕ) :
    (m : ℝ) * u - (m : ℝ) * ((m : ℝ) - 1) / 2 * u ^ 2 ≤ 1 - (1 - u) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 - (1 - u) ^ m ≤ (m : ℝ) * u := one_sub_one_sub_pow_le_mul hu0 hu1 m
    have h2 : u * (1 - (m : ℝ) * u) ≤ u * (1 - u) ^ m :=
      mul_le_mul_of_nonneg_left (by linarith) hu0
    push_cast
    rw [pow_succ (1 - u) m]
    nlinarith

/-- The parallel Grover success probability is bounded above by `m` times the single-register
success probability. -/
theorem groverParallelSuccessProb_le_mul (D : ℝ) (m K : ℕ) :
    groverParallelSuccessProb D m K ≤ (m : ℝ) * groverSingleSuccessProb D K := by
  have hmem := groverSingleSuccessProb_mem_Icc D K
  exact one_sub_one_sub_pow_le_mul hmem.1 hmem.2 m

/-- Small-angle upper bound `sin²(2(K + 1/2)θ) ≤ (2K + 1)² θ²`. -/
theorem groverSingleSuccessProb_le_sq_angle (D : ℝ) (K : ℕ) :
    groverSingleSuccessProb D K ≤ (2 * (K : ℝ) + 1) ^ 2 * groverAngleFromRatio D ^ 2 := by
  have hθ : 0 ≤ groverAngleFromRatio D := by
    rw [groverAngleFromRatio]
    exact Real.arcsin_nonneg.mpr (by positivity)
  have harg : 0 ≤ 2 * ((K : ℝ) + 1 / 2) * groverAngleFromRatio D := by positivity
  have hsin : |Real.sin (2 * ((K : ℝ) + 1 / 2) * groverAngleFromRatio D)| ≤
      2 * ((K : ℝ) + 1 / 2) * groverAngleFromRatio D :=
    (Real.abs_sin_le_abs).trans_eq (abs_of_nonneg harg)
  have hsq : Real.sin (2 * ((K : ℝ) + 1 / 2) * groverAngleFromRatio D) ^ 2 ≤
      (2 * ((K : ℝ) + 1 / 2) * groverAngleFromRatio D) ^ 2 := by
    nlinarith [sq_abs (Real.sin (2 * ((K : ℝ) + 1 / 2) * groverAngleFromRatio D)),
      abs_nonneg (Real.sin (2 * ((K : ℝ) + 1 / 2) * groverAngleFromRatio D))]
  refine hsq.trans_eq ?_
  ring

/-! ### Classical Exponential Block Arrival Time (Section 3.2, Section 4.1.1) -/

/-- The probability `μ = 1 - e^{-λ T}` that some classical miner finds a valid block before
time `T` when classical blocks arrive at rate `λ` (Section 4.1.1). -/
noncomputable def classicalArrivalProb (lam T : ℝ) : ℝ :=
  1 - Real.exp (-(lam * T))

/-- Exponential formula for `classicalArrivalProb`. -/
theorem classicalArrivalProb_eq_sub_exp (lam T : ℝ) :
    classicalArrivalProb lam T = 1 - Real.exp (-(lam * T)) := by rfl

/-- Survival probability `1 - μ = e^{-λ T}` that no classical miner finds a block by time `T`. -/
theorem one_sub_classicalArrivalProb (lam T : ℝ) :
    1 - classicalArrivalProb lam T = Real.exp (-(lam * T)) := by
  rw [classicalArrivalProb]
  ring

/-- Integral derivation of the classical arrival probability:
`∫_{0}^{T} λ e^{-λ t} dt = 1 - e^{-λ T}` (Section 4.1.1). -/
theorem classicalArrivalProb_eq_integral (lam T : ℝ) :
    ∫ t in (0 : ℝ)..T, lam * Real.exp (-(lam * t)) = classicalArrivalProb lam T := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-(lam * s))) (lam * Real.exp (-(lam * t))) t := by
    intro t _
    exact ProbabilityTheory.hasDerivAt_neg_exp_mul_exp
  have hint : IntervalIntegrable (fun t : ℝ ↦ lam * Real.exp (-(lam * t))) volume 0 T := by
    exact (Continuous.intervalIntegrable (by fun_prop) 0 T)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, neg_zero, Real.exp_zero, sub_neg_eq_add, classicalArrivalProb]
  ring

/-- The classical arrival probability `μ = 1 - e^{-λ T}` coincides with the CDF of Mathlib's
exponential probability distribution `ProbabilityTheory.expMeasure λ` for `λ > 0` and `T ≥ 0`. -/
theorem classicalArrivalProb_eq_cdf_expMeasure {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    ProbabilityTheory.cdf (ProbabilityTheory.expMeasure lam) T = classicalArrivalProb lam T := by
  rw [ProbabilityTheory.cdf_expMeasure_eq hlam T, classicalArrivalProb]
  simp only [hT, ite_true]

/-- For `λ ≥ 0` and `T ≥ 0`, the classical arrival probability `μ` lies in `[0, 1]`. -/
theorem classicalArrivalProb_mem_Icc {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 ≤ T) :
    classicalArrivalProb lam T ∈ Set.Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [classicalArrivalProb, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · rw [classicalArrivalProb]
    linarith [Real.exp_pos (-(lam * T))]

/-- For `λ > 0` and `T > 0`, the classical arrival probability `μ` is strictly positive. -/
theorem classicalArrivalProb_pos {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    0 < classicalArrivalProb lam T := by
  rw [classicalArrivalProb, sub_pos]
  exact Real.exp_lt_one_iff.mpr (by nlinarith)

/-- The classical arrival probability `μ = 1 - e^{-λ T}` is always strictly less than `1`. -/
theorem classicalArrivalProb_lt_one (lam T : ℝ) : classicalArrivalProb lam T < 1 := by
  rw [classicalArrivalProb]
  linarith [Real.exp_pos (-(lam * T))]

/-- Survival probability of the exponential distribution:
`(expMeasure λ)(Ioi t) = ENNReal.ofReal (exp (-(λ * t)))` for `λ > 0` and `t ≥ 0`. -/
theorem expMeasure_Ioi_eq {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ProbabilityTheory.expMeasure lam (Ioi t) = ENNReal.ofReal (Real.exp (-(lam * t))) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have hcdf : ProbabilityTheory.expMeasure lam (Iic t) =
      ENNReal.ofReal (1 - Real.exp (-(lam * t))) := by
    have h1 := ProbabilityTheory.cdf_eq_real (ProbabilityTheory.expMeasure lam) t
    have h2 := ProbabilityTheory.cdf_expMeasure_eq hlam t
    simp only [ht, ite_true] at h2
    have hreal : (ProbabilityTheory.expMeasure lam (Iic t)).toReal =
        1 - Real.exp (-(lam * t)) := by
      simpa [Measure.real] using h1.symm.trans h2
    rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hcompl : (Ioi t : Set ℝ) = (Iic t)ᶜ := by
    ext x
    simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic, hcdf]
  have hexp_le : Real.exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hexp_le)]
  congr 1
  ring

/-- Memorylessness of the exponential inter-block arrival distribution (Section 3.2):
conditioned on no classical block arriving by time `T`, the probability no block arrives for an
additional `ΔT ≥ 0` is `expMeasure λ (Ioi ΔT) = e^{-λ ΔT}`. -/
theorem expMeasure_memoryless {lam T dT : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) (hdT : 0 ≤ dT) :
    ProbabilityTheory.expMeasure lam (Ioi (T + dT)) /
        ProbabilityTheory.expMeasure lam (Ioi T) =
      ProbabilityTheory.expMeasure lam (Ioi dT) := by
  rw [expMeasure_Ioi_eq hlam (add_nonneg hT hdT), expMeasure_Ioi_eq hlam hT,
    expMeasure_Ioi_eq hlam hdT]
  have hmul : Real.exp (-(lam * (T + dT))) =
      Real.exp (-(lam * T)) * Real.exp (-(lam * dT)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hmul, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm,
    ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top]

/-! ### Aggressive Mining Conditional Probability `φ` and `φ̃` (Section 4.1.1, `eq:phi`) -/

/-- The normalization constant `A = 1 / (1 - e^{-λ T})` for the exponential density conditioned
on `t < T` (Section 4.1.1). -/
noncomputable def aggressiveNormFactor (lam T : ℝ) : ℝ :=
  1 / (1 - Real.exp (-(lam * T)))

/-- Formula `A = 1 / (1 - e^{-λ T})` for `aggressiveNormFactor`. -/
theorem aggressiveNormFactor_eq (lam T : ℝ) :
    aggressiveNormFactor lam T = 1 / (1 - Real.exp (-(lam * T))) := by rfl

/-- The normalization constant `A` satisfies `A * ∫_0^T λ e^{-λ t} dt = 1` for `λ > 0` and
`T > 0` (Section 4.1.1). -/
theorem aggressiveNormFactor_mul_integral {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    aggressiveNormFactor lam T * ∫ t in (0 : ℝ)..T, lam * Real.exp (-(lam * t)) = 1 := by
  rw [classicalArrivalProb_eq_integral, classicalArrivalProb, aggressiveNormFactor]
  have hpos : 0 < 1 - Real.exp (-(lam * T)) := classicalArrivalProb_pos hlam hT
  exact one_div_mul_cancel hpos.ne'

/-- Continuous-time parallel Grover measurement success probability `q(t)` after `r * t` Grover
iterations across `m` registers (Section 4.1.1, using Grover angle `θ = arcsin(1 / √D)`). -/
noncomputable def groverTimeSuccessProb (D r : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  1 - (1 - Real.sin (2 * (r * t + 1 / 2) * groverAngleFromRatio D) ^ 2) ^ m

/-- Closed-form formula for `groverTimeSuccessProb`. -/
theorem groverTimeSuccessProb_eq (D r : ℝ) (m : ℕ) (t : ℝ) :
    groverTimeSuccessProb D r m t =
      1 - (1 - Real.sin (2 * (r * t + 1 / 2) * groverAngleFromRatio D) ^ 2) ^ m := by rfl

/-- Exact aggressive mining success probability `φ` conditioned on a classical miner finding a
block before time `T` (`eq:phi`, Section 4.1.1). -/
noncomputable def aggressiveSuccessProb (D r lam T : ℝ) (m : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (lam / (1 - Real.exp (-(lam * T)))) * Real.exp (-(lam * t)) *
      groverTimeSuccessProb D r m t

/-- Integral representation of `aggressiveSuccessProb` (`eq:phi`). -/
theorem aggressiveSuccessProb_eq (D r lam T : ℝ) (m : ℕ) :
    aggressiveSuccessProb D r lam T m =
      ∫ t in (0 : ℝ)..T,
        (lam / (1 - Real.exp (-(lam * T)))) * Real.exp (-(lam * t)) *
          groverTimeSuccessProb D r m t := by rfl

/-- Integral definition of the small-computational-power approximation `φ̃` for aggressive mining
(Section 4.1.1). -/
noncomputable def approxPhiIntegral (D m r lam T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (lam / (1 - Real.exp (-(lam * T)))) * Real.exp (-(lam * t)) *
      (4 * m * (r * t) ^ 2 / D)

/-- Closed-form expression for the small-computational-power aggressive mining approximation `φ̃`
(Section 4.1.1). -/
noncomputable def approxPhi (D m r lam T : ℝ) : ℝ :=
  (4 * m * r ^ 2 / (D * (1 - Real.exp (-(lam * T))))) *
    ((Real.exp (-(T * lam)) * (-(T * lam) * (T * lam + 2) - 2) + 2) / lam ^ 2)

/-- Explicit closed-form algebraic expression for `approxPhi`. -/
theorem approxPhi_eq_closed_form (D m r lam T : ℝ) :
    approxPhi D m r lam T =
      (4 * m * r ^ 2 / (D * (1 - Real.exp (-(lam * T))))) *
        ((Real.exp (-(T * lam)) * (-(T * lam) * (T * lam + 2) - 2) + 2) / lam ^ 2) := by rfl

/-- Elementary integral `∫_0^T e^{-λ t} t² dt = (e^{-Tλ}(-Tλ(Tλ + 2) - 2) + 2) / λ³` for
`λ ≠ 0`. -/
theorem integral_exp_neg_mul_sq {lam : ℝ} (hlam : lam ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.exp (-(lam * t)) * t ^ 2 =
      (Real.exp (-(T * lam)) * (-(T * lam) * (T * lam + 2) - 2) + 2) / lam ^ 3 := by
  let F : ℝ → ℝ := fun t ↦
    -Real.exp (-(lam * t)) * (t ^ 2 / lam + 2 * t / lam ^ 2 + 2 / lam ^ 3)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt F (Real.exp (-(lam * t)) * t ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-(lam * s))) (lam * Real.exp (-(lam * t))) t :=
      ProbabilityTheory.hasDerivAt_neg_exp_mul_exp
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / lam + 2 * s / lam ^ 2 + 2 / lam ^ 3)
        (2 * t / lam + 2 / lam ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ s ^ 2 / lam) ((2 * t ^ (2 - 1)) / lam) t :=
        (hasDerivAt_pow 2 t).div_const lam
      have hb : HasDerivAt (fun s : ℝ ↦ 2 * s / lam ^ 2) (2 * 1 / lam ^ 2) t :=
        ((hasDerivAt_id t).const_mul 2).div_const (lam ^ 2)
      have hc : HasDerivAt (fun _ : ℝ ↦ 2 / lam ^ 3) 0 t := hasDerivAt_const t _
      convert (ha.add hb).add hc using 1
      ring
    convert h1.mul h2 using 1
    field_simp [hlam]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(lam * t)) * t ^ 2) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, neg_zero, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
    zero_add]
  have hexp : -(lam * T) = -(T * lam) := by ring
  rw [hexp]
  field_simp [hlam]
  ring

/-- Exact closed-form evaluation of `φ̃` from its defining integral (Section 4.1.1). -/
theorem approxPhiIntegral_eq_approxPhi {lam : ℝ} (hlam : lam ≠ 0) (D m r T : ℝ) :
    approxPhiIntegral D m r lam T = approxPhi D m r lam T := by
  have hcongr : ∀ t : ℝ,
      (lam / (1 - Real.exp (-(lam * T)))) * Real.exp (-(lam * t)) * (4 * m * (r * t) ^ 2 / D) =
        (4 * m * r ^ 2 * lam / (D * (1 - Real.exp (-(lam * T))))) *
          (Real.exp (-(lam * t)) * t ^ 2) := by
    intro t
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [approxPhiIntegral, hcongr, intervalIntegral.integral_const_mul,
    integral_exp_neg_mul_sq hlam T, approxPhi]
  field_simp [hlam]

/-- Nonnegativity of `φ̃` for nonnegative `D, m` and positive `λ, T`. -/
theorem approxPhi_nonneg {D m r lam T : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m)
    (hlam : 0 < lam) (hT : 0 < T) : 0 ≤ approxPhi D m r lam T := by
  rw [← approxPhiIntegral_eq_approxPhi hlam.ne', approxPhiIntegral]
  refine intervalIntegral.integral_nonneg hT.le fun t _ ↦ ?_
  have hden : 0 < 1 - Real.exp (-(lam * T)) := classicalArrivalProb_pos hlam hT
  have hexp : 0 ≤ Real.exp (-(lam * t)) := (Real.exp_pos _).le
  positivity

/-- Upper probability bound `φ̃ ≤ 1` in the small-power regime `4 m (r T)² ≤ D`. -/
theorem approxPhi_le_one {D m r lam T : ℝ} (hD : 0 < D) (hm : 0 ≤ m)
    (hlam : 0 < lam) (hT : 0 < T) (hsmall : 4 * m * (r * T) ^ 2 ≤ D) :
    approxPhi D m r lam T ≤ 1 := by
  rw [← approxPhiIntegral_eq_approxPhi hlam.ne', approxPhiIntegral]
  have hden : 0 < 1 - Real.exp (-(lam * T)) := classicalArrivalProb_pos hlam hT
  have hint1 : IntervalIntegrable (fun t : ℝ ↦
      (lam / (1 - Real.exp (-(lam * T)))) * Real.exp (-(lam * t)) * (4 * m * (r * t) ^ 2 / D))
      volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  have hint2 : IntervalIntegrable (fun t : ℝ ↦
      (lam / (1 - Real.exp (-(lam * T)))) * Real.exp (-(lam * t))) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  have hmono := intervalIntegral.integral_mono_on hT.le hint1 hint2 fun t ht ↦ ?_
  · have hnorm : ∫ t in (0 : ℝ)..T,
        (lam / (1 - Real.exp (-(lam * T)))) * Real.exp (-(lam * t)) = 1 := by
      have hcongr : ∀ t : ℝ,
          (lam / (1 - Real.exp (-(lam * T)))) * Real.exp (-(lam * t)) =
          aggressiveNormFactor lam T * (lam * Real.exp (-(lam * t))) := by
        intro t
        rw [aggressiveNormFactor]
        ring
      simp_rw [hcongr]
      rw [intervalIntegral.integral_const_mul]
      exact aggressiveNormFactor_mul_integral hlam hT
    linarith
  · have hfac : 0 ≤ (lam / (1 - Real.exp (-(lam * T)))) * Real.exp (-(lam * t)) := by
      have := (Real.exp_pos (-(lam * t))).le
      positivity
    have hq : 4 * m * (r * t) ^ 2 / D ≤ 1 := by
      rw [div_le_one hD]
      have ht2 : t ^ 2 ≤ T ^ 2 := by nlinarith [ht.1, ht.2]
      have hrt2 : (r * t) ^ 2 ≤ (r * T) ^ 2 := by
        have : (r * t) ^ 2 = r ^ 2 * t ^ 2 := by ring
        have : (r * T) ^ 2 = r ^ 2 * T ^ 2 := by ring
        nlinarith [sq_nonneg r]
      nlinarith
    nlinarith

end Papers.arxiv_2110_00878
