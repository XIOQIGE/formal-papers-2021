module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Herbert, "The Problem with
   Grover-Rudolph State Preparation for Quantum Monte-Carlo", arXiv:2101.02240,
   https://arxiv.org/abs/2101.02240, DOI: https://doi.org/10.1103/PhysRevE.103.063302. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2101_02240.GroverRudolph
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Main Theorem: No Quantum Speed-Up for Grover-Rudolph Quantum Monte-Carlo

This module formalizes Section 3 (Main Result, Theorem at `main.tex:213-215`, Eqs.
`\label{eqn40}`, `\label{eqn155}`–`\label{eqn160}`, and `\label{eqn260}`) of Steven Herbert,
*The Problem with Grover-Rudolph State Preparation for Quantum Monte-Carlo* (`arXiv:2101.02240`).

## Main definitions

* `Papers.arxiv_2101_02240.mse` and `Papers.arxiv_2101_02240.rmse`: mean squared error and
  root mean squared error.
* `Papers.arxiv_2101_02240.IsSoftBigO` and `Papers.arxiv_2101_02240.IsSoftBigOmega`:
  poly-logarithmic asymptotic notation `Õ` and `Ω̃` as `ε → 0⁺`.

## Main results

* `Papers.arxiv_2101_02240.mse_decomp_of_condExp_zero`: bias–variance decomposition
  `𝔼[(μ - μ̂)²] = 𝔼[(μ' - μ̂)²] + k² 𝔼[ε_l²]` under conditional unbiasedness.
* `Papers.arxiv_2101_02240.binomial_proportion_secondMoment` and
  `Papers.arxiv_2101_02240.bernoulli_samples_proportion_secondMoment`: exact MSE
  `𝔼[(p_l - p̂_l)²] = p_l (1 - p_l) / N'_s` of binomial sampling in the first Grover-Rudolph
  iteration (`\label{eqn155}`–`\label{eqn160}`).
* `Papers.arxiv_2101_02240.main_theorem_mse_exact` and
  `Papers.arxiv_2101_02240.main_theorem_sample_lower_bound`: exact non-asymptotic sample
  lower bound `N'_s ≥ k² p_l (1 - p_l) / ε̂² ≥ p_l (1 - p_l) / ε̂²`.
* `Papers.arxiv_2101_02240.main_theorem_omega`,
  `Papers.arxiv_2101_02240.main_theorem_softOmega`, and
  `Papers.arxiv_2101_02240.main_theorem_polylog_overhead`: asymptotic `Ω(1 / ε̂²)` and
  `Ω̃(1 / ε̂²)` operational lower bounds (Theorem at `main.tex:213-215`).
* `Papers.arxiv_2101_02240.main_theorem_nonvacuous_logConcave`: non-degenerate intended-domain
  joint-hypothesis witness on a log-concave distribution with strictly positive quantum variance.
-/

public section

namespace Papers.arxiv_2101_02240

open scoped BigOperators ProbabilityTheory
open Asymptotics Filter Finset MeasureTheory ProbabilityTheory

/-! ### MSE and RMSE -/

/-- Mean squared error `𝔼[(μ - μ̂)²]` of an estimator `μHat` for target mean `μ`. -/
noncomputable def mse {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ) (μHat : Ω → ℝ) (P : Measure Ω) : ℝ :=
  ∫ ω, (μ - μHat ω) ^ 2 ∂P

/-- Integral expression for `mse`. -/
theorem mse_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ) (μHat : Ω → ℝ) (P : Measure Ω) :
    mse μ μHat P = ∫ ω, (μ - μHat ω) ^ 2 ∂P := by
  rfl

/-- Root mean squared error `ε̂ = √(𝔼[(μ̂ - μ)²])`. -/
noncomputable def rmse {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ) (μHat : Ω → ℝ) (P : Measure Ω) : ℝ :=
  Real.sqrt (mse μ μHat P)

/-- `mse` is always nonnegative. -/
theorem mse_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ) (μHat : Ω → ℝ) (P : Measure Ω) : 0 ≤ mse μ μHat P :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- `rmse` is symmetric in `μ` and `μHat`, matching `\label{eqn40}`. -/
theorem rmse_eq_sqrt_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ) (μHat : Ω → ℝ) (P : Measure Ω) :
    rmse μ μHat P = Real.sqrt (∫ ω, (μHat ω - μ) ^ 2 ∂P) := by
  unfold rmse mse
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  ring

/-- `rmse` is nonnegative. -/
theorem rmse_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ) (μHat : Ω → ℝ) (P : Measure Ω) : 0 ≤ rmse μ μHat P :=
  Real.sqrt_nonneg _

/-- Squaring `rmse` recovers `mse`. -/
theorem sq_rmse {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ) (μHat : Ω → ℝ) (P : Measure Ω) : rmse μ μHat P ^ 2 = mse μ μHat P :=
  Real.sq_sqrt (mse_nonneg μ μHat P)

/-- An upper bound `rmse ≤ ε` with `0 ≤ ε` implies `mse ≤ ε²`. -/
theorem mse_le_sq_of_rmse_le {Ω : Type*} [MeasurableSpace Ω]
    {μ ε : ℝ} {μHat : Ω → ℝ} {P : Measure Ω}
    (hε : 0 ≤ ε) (h : rmse μ μHat P ≤ ε) : mse μ μHat P ≤ ε ^ 2 := by
  rw [← sq_rmse]
  nlinarith [rmse_nonneg μ μHat P]

/-! ### Conditional-unbiasedness MSE decomposition -/

/-- **MSE separation identity**: if `εL` is measurable with respect to a
sub-σ-algebra `m ≤ m₀` and the estimator `μHat` is conditionally unbiased for the shifted mean
`μ'(ω) = μ - k * εL ω` given `m`, then the overall MSE splits orthogonally into the quantum
estimation MSE around `μ'` plus `k² * 𝔼[εL²]`. -/
theorem mse_decomp_of_condExp_zero {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ m₀)
    (μ k : ℝ) {εL μHat : Ω → ℝ}
    (hεL_meas : StronglyMeasurable[m] εL)
    (hεL_L2 : MemLp εL 2 P)
    (hdiff_L2 : MemLp (fun ω ↦ (μ - k * εL ω) - μHat ω) 2 P)
    (hunbiased : P[fun ω ↦ (μ - k * εL ω) - μHat ω | m] =ᵐ[P] 0) :
    mse μ μHat P =
      (∫ ω, ((μ - k * εL ω) - μHat ω) ^ 2 ∂P) + k ^ 2 * ∫ ω, εL ω ^ 2 ∂P := by
  let g : Ω → ℝ := fun ω ↦ (μ - k * εL ω) - μHat ω
  have hdiff_sq_int : Integrable (fun ω ↦ g ω ^ 2) P := hdiff_L2.integrable_sq
  have hεL_sq_int : Integrable (fun ω ↦ k ^ 2 * εL ω ^ 2) P :=
    hεL_L2.integrable_sq.const_mul (k ^ 2)
  have hmul_int : Integrable (εL * g) P := hεL_L2.integrable_mul hdiff_L2
  have hg_int : Integrable g P := hdiff_L2.integrable one_le_two
  have hcross_int : Integrable (fun ω ↦ 2 * k * (εL ω * g ω)) P :=
    hmul_int.const_mul (2 * k)
  have hcross_zero : ∫ ω, εL ω * g ω ∂P = 0 := by
    have hpull : P[εL * g | m] =ᵐ[P] εL * P[g | m] :=
      condExp_mul_of_stronglyMeasurable_left hεL_meas hmul_int hg_int
    have hunb' : P[g | m] =ᵐ[P] 0 := hunbiased
    have hzero_ae : P[εL * g | m] =ᵐ[P] 0 := by
      filter_upwards [hpull, hunb'] with ω h1 h2
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    calc ∫ ω, εL ω * g ω ∂P
        = ∫ ω, (εL * g) ω ∂P := rfl
      _ = ∫ ω, P[εL * g | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ ω, (0 : ℝ) ∂P := integral_congr_ae hzero_ae
      _ = 0 := integral_zero _ _
  have hexpand : ∀ ω, (μ - μHat ω) ^ 2 =
      (g ω ^ 2 + k ^ 2 * εL ω ^ 2) + 2 * k * (εL ω * g ω) := by
    intro ω
    dsimp only [g]
    ring
  have hsum_int : Integrable (fun ω ↦ g ω ^ 2 + k ^ 2 * εL ω ^ 2) P :=
    hdiff_sq_int.add hεL_sq_int
  unfold mse
  simp_rw [hexpand]
  rw [integral_add hsum_int hcross_int, integral_add hdiff_sq_int hεL_sq_int,
    integral_const_mul (k ^ 2), integral_const_mul (2 * k), hcross_zero, mul_zero, add_zero]

/-- Lower bound from `\label{eqn250}`: the overall MSE is at least `k² * 𝔼[εL²]`. -/
theorem sq_mul_secondMoment_le_mse {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ m₀)
    (μ k : ℝ) {εL μHat : Ω → ℝ}
    (hεL_meas : StronglyMeasurable[m] εL)
    (hεL_L2 : MemLp εL 2 P)
    (hdiff_L2 : MemLp (fun ω ↦ (μ - k * εL ω) - μHat ω) 2 P)
    (hunbiased : P[fun ω ↦ (μ - k * εL ω) - μHat ω | m] =ᵐ[P] 0) :
    k ^ 2 * ∫ ω, εL ω ^ 2 ∂P ≤ mse μ μHat P := by
  rw [mse_decomp_of_condExp_zero P hm μ k hεL_meas hεL_L2 hdiff_L2 hunbiased]
  have hnonneg : 0 ≤ ∫ ω, ((μ - k * εL ω) - μHat ω) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-! ### Binomial sampling in the first Grover-Rudolph step (`\label{eqn155}`–`\label{eqn160}`) -/

/-- **Binomial proportion MSE (`\label{eqn155}`–`\label{eqn160}`)**: if `S ~ Bin(N'_s, p_l)` with
`N'_s > 0`, then `𝔼[(S / N'_s - p_l)²] = p_l (1 - p_l) / N'_s`. -/
theorem binomial_err_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N's : ℕ} (hN : 0 < N's) {pL : unitInterval} {S : Ω → ℝ}
    (hS : HasLaw S Bin(ℝ, N's, pL) P) :
    ∫ ω, (S ω / (N's : ℝ) - (pL : ℝ)) ^ 2 ∂P = (pL : ℝ) * (1 - pL) / (N's : ℝ) := by
  have hNpos : (0 : ℝ) < (N's : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N's : ℝ) ≠ 0 := hNpos.ne'
  have hmean : P[S] = (pL : ℝ) * (N's : ℝ) := integral_of_hasLaw_binomial hS
  have hvar : Var[S; P] = (pL : ℝ) * (1 - pL) * (N's : ℝ) :=
    TauCeti.Probability.variance_of_hasLaw_binomial hS
  have hvar_int :
      ∫ ω, (S ω - (pL : ℝ) * (N's : ℝ)) ^ 2 ∂P = (pL : ℝ) * (1 - pL) * (N's : ℝ) := by
    rw [← hmean, ← variance_eq_integral hS.aemeasurable, hvar]
  have hpoint : ∀ ω, (S ω / (N's : ℝ) - (pL : ℝ)) ^ 2 =
      ((N's : ℝ) ^ 2)⁻¹ * (S ω - (pL : ℝ) * (N's : ℝ)) ^ 2 := by
    intro ω
    field_simp [hNne]
  simp_rw [hpoint]
  rw [integral_const_mul, hvar_int]
  field_simp [hNne]

/-- Equivalent form matching `\label{eqn160}`: `𝔼[(p_l - S / N'_s)²] = p_l (1 - p_l) / N'_s`. -/
theorem binomial_proportion_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N's : ℕ} (hN : 0 < N's) {pL : unitInterval} {S : Ω → ℝ}
    (hS : HasLaw S Bin(ℝ, N's, pL) P) :
    ∫ ω, ((pL : ℝ) - S ω / (N's : ℝ)) ^ 2 ∂P = (pL : ℝ) * (1 - pL) / (N's : ℝ) := by
  have hsymm : ∀ ω, ((pL : ℝ) - S ω / (N's : ℝ)) ^ 2 = (S ω / (N's : ℝ) - (pL : ℝ)) ^ 2 :=
    fun ω ↦ by ring
  simp_rw [hsymm]
  exact binomial_err_secondMoment hN hS

/-- **Direct i.i.d. Bernoulli form of `\label{eqn160}` (`main.tex:261-265`)**: if
`I_1, ..., I_{N'_s}` are independent `{0, 1}`-valued indicators of `X_j ∈ ℒ` with success
probability `p_l`, then `𝔼[(p_l - (1 / N'_s) ∑ I_j)²] = p_l (1 - p_l) / N'_s`. -/
theorem bernoulli_samples_proportion_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N's : ℕ} (hN : 0 < N's) {pL : unitInterval} {I : Fin N's → Ω → ℕ}
    (hindep : iIndepFun I P) (hI : ∀ j, HasLaw (I j) Ber((1 : ℕ), 0, pL) P) :
    ∫ ω, ((pL : ℝ) - (∑ j : Fin N's, (I j ω : ℝ)) / (N's : ℝ)) ^ 2 ∂P =
      (pL : ℝ) * (1 - pL) / (N's : ℝ) := by
  have hsum_nat : HasLaw (fun ω ↦ ∑ j : Fin N's, I j ω) Bin(N's, pL) P := by
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hI
  have hsum_real : HasLaw (fun ω ↦ ∑ j : Fin N's, (I j ω : ℝ)) Bin(ℝ, N's, pL) P := by
    have hcast_eq : (fun ω ↦ ∑ j : Fin N's, (I j ω : ℝ)) =
        (Nat.cast : ℕ → ℝ) ∘ (fun ω ↦ ∑ j : Fin N's, I j ω) := by
      funext ω
      simp [Function.comp]
    rw [hcast_eq]
    have hmp : MeasurePreserving (Nat.cast : ℕ → ℝ) Bin(N's, pL) Bin(ℝ, N's, pL) :=
      ⟨measurable_from_top, rfl⟩
    exact hmp.comp_hasLaw hsum_nat
  exact binomial_proportion_secondMoment hN hsum_real

/-- Any real binomial random variable `S ~ Bin(ℝ, N'_s, p_l)` lies in `L²(P)`. -/
theorem memLp_two_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N's : ℕ} {pL : unitInterval} {S : Ω → ℝ}
    (hS : HasLaw S Bin(ℝ, N's, pL) P) : MemLp S 2 P := by
  rw [memLp_two_iff_integrable_sq hS.aemeasurable.aestronglyMeasurable]
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (P.map S) := by
    rw [hS.map_eq]
    exact integrable_map_cast_binomial (fun x : ℝ ↦ x ^ 2)
  exact (integrable_map_measure
    (continuous_pow 2).aestronglyMeasurable hS.aemeasurable).mp hint

/-! ### Main Theorem: Non-asymptotic and asymptotic lower bounds -/

/-- Soft-O notation `f = Õ(g)` as `ε → 0⁺`: `f` is bounded up to a poly-logarithmic factor
`|log (1 / ε)| ^ d` by `g` near `0⁺`. -/
def IsSoftBigO (f g : ℝ → ℝ) : Prop :=
  ∃ d : ℕ, f =O[nhdsWithin 0 (Set.Ioi 0)] fun ε ↦ g ε * |Real.log (1 / ε)| ^ d

/-- Construct `IsSoftBigO f g` from an explicit poly-logarithmic degree `d`. -/
theorem isSoftBigO_of_isBigO {f g : ℝ → ℝ} (d : ℕ)
    (h : f =O[nhdsWithin 0 (Set.Ioi 0)] fun ε ↦ g ε * |Real.log (1 / ε)| ^ d) :
    IsSoftBigO f g :=
  ⟨d, h⟩

/-- Soft-Omega notation `f = Ω̃(g)` as `ε → 0⁺`: `g / |log (1 / ε)| ^ d = O(f)` near `0⁺`. -/
def IsSoftBigOmega (f g : ℝ → ℝ) : Prop :=
  ∃ d : ℕ, (fun ε ↦ g ε / |Real.log (1 / ε)| ^ d) =O[nhdsWithin 0 (Set.Ioi 0)] f

/-- An ordinary `Ω` lower bound (`g = O(f)` near `0⁺`) immediately implies `f = Ω̃(g)`. -/
theorem isSoftBigOmega_of_isBigO {f g : ℝ → ℝ}
    (h : g =O[nhdsWithin 0 (Set.Ioi 0)] f) : IsSoftBigOmega f g :=
  ⟨0, by simpa using h⟩

/-- **Exact MSE decomposition for Grover-Rudolph quantum Monte-Carlo (`\label{eqn250}` +
`\label{eqn160}`)**: combining the first-iteration state-preparation mean shift `μ' = μ - k ε_l`
with binomial estimation of `p_l` from `N'_s` classical samples gives
`𝔼[(μ - μ̂)²] = 𝔼[(μ' - μ̂)²] + k² p_l (1 - p_l) / N'_s`. -/
theorem main_theorem_mse_exact {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {n N's : ℕ} (hN : 0 < N's) (p : DiscreteDist (n + 1))
    {S μHat : Ω → ℝ}
    (hS : HasLaw S Bin(ℝ, N's, ⟨p.leftMass, p.leftMass_nonneg, p.leftMass_le_one⟩) P)
    (hS_meas : StronglyMeasurable[m] S)
    (hdiff_L2 :
      MemLp (fun ω ↦ (p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) - μHat ω)
        2 P)
    (hunbiased :
      P[fun ω ↦ (p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) - μHat ω | m]
        =ᵐ[P] 0) :
    mse p.discreteMean μHat P =
      (∫ ω, ((p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) - μHat ω) ^ 2 ∂P) +
        p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass) / (N's : ℝ)) := by
  let εL : Ω → ℝ := fun ω ↦ S ω / (N's : ℝ) - p.leftMass
  have hεL_meas : StronglyMeasurable[m] εL :=
    StronglyMeasurable.sub
      (StronglyMeasurable.div hS_meas stronglyMeasurable_const)
      stronglyMeasurable_const
  have hS_L2 : MemLp S 2 P := memLp_two_of_hasLaw_binomial hS
  have hεL_L2 : MemLp εL 2 P := by
    have hdiv : MemLp (fun ω ↦ S ω / (N's : ℝ)) 2 P := by
      simpa [div_eq_mul_inv, mul_comm] using hS_L2.const_mul (N's : ℝ)⁻¹
    exact hdiv.sub (memLp_const p.leftMass)
  rw [mse_decomp_of_condExp_zero P hm p.discreteMean p.meanGap hεL_meas hεL_L2 hdiff_L2 hunbiased]
  congr 2
  exact binomial_err_secondMoment hN hS

/-- **Main Theorem (non-asymptotic sample lower bound, `main.tex:213-215`)**:
achieving RMSE `≤ ε̂` (`ε̂ > 0`) using an unbiased quantum Monte-Carlo estimator on a
Grover-Rudolph state prepared with `N'_s` classical samples in the first iteration requires
`N'_s ≥ k² p_l (1 - p_l) / ε̂² ≥ p_l (1 - p_l) / ε̂²`. -/
theorem main_theorem_sample_lower_bound {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {n N's : ℕ} (hN : 0 < N's) (p : DiscreteDist (n + 1))
    (hl : 0 < p.leftMass) (hr : p.leftMass < 1)
    {S μHat : Ω → ℝ}
    (hS : HasLaw S Bin(ℝ, N's, ⟨p.leftMass, p.leftMass_nonneg, p.leftMass_le_one⟩) P)
    (hS_meas : StronglyMeasurable[m] S)
    (hdiff_L2 :
      MemLp (fun ω ↦ (p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) - μHat ω)
        2 P)
    (hunbiased :
      P[fun ω ↦ (p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) - μHat ω | m]
        =ᵐ[P] 0)
    {εHat : ℝ} (hε : 0 < εHat) (hrmse : rmse p.discreteMean μHat P ≤ εHat) :
    p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass)) / εHat ^ 2 ≤ (N's : ℝ) ∧
      p.leftMass * (1 - p.leftMass) / εHat ^ 2 ≤ (N's : ℝ) := by
  have hmse_le : mse p.discreteMean μHat P ≤ εHat ^ 2 := mse_le_sq_of_rmse_le hε.le hrmse
  have hdecomp := main_theorem_mse_exact P hm hN p hS hS_meas hdiff_L2 hunbiased
  have hqmc_nonneg :
      0 ≤ ∫ ω, ((p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) - μHat ω) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hbound : p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass) / (N's : ℝ)) ≤ εHat ^ 2 := by
    linarith
  have hNpos : (0 : ℝ) < (N's : ℝ) := Nat.cast_pos.mpr hN
  have hε2 : 0 < εHat ^ 2 := sq_pos_of_pos hε
  have h1 : p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass)) / εHat ^ 2 ≤ (N's : ℝ) := by
    rw [div_le_iff₀ hε2]
    have hmul : p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass)) ≤ εHat ^ 2 * (N's : ℝ) := by
      have := mul_le_mul_of_nonneg_right hbound hNpos.le
      rw [mul_div_assoc', div_mul_cancel₀ _ hNpos.ne'] at this
      exact this
    linarith
  have hgap1 : 1 ≤ p.meanGap ^ 2 := by
    have hg := p.one_le_meanGap hl hr
    nlinarith
  have hpl_pos : 0 ≤ p.leftMass * (1 - p.leftMass) := mul_nonneg hl.le (sub_pos.mpr hr).le
  have h2 : p.leftMass * (1 - p.leftMass) / εHat ^ 2 ≤ (N's : ℝ) := by
    calc p.leftMass * (1 - p.leftMass) / εHat ^ 2
        = 1 * (p.leftMass * (1 - p.leftMass)) / εHat ^ 2 := by ring
      _ ≤ p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass)) / εHat ^ 2 := by gcongr
      _ ≤ (N's : ℝ) := h1
  exact ⟨h1, h2⟩

/-- **Main Theorem (`main.tex:213-215`, Eq. `\label{eqn260}` — `Ω(1 / ε̂²)` bound)**:
for any fixed distribution `p` with `0 < p_l < 1`, any family of unbiased Grover-Rudolph quantum
Monte-Carlo estimators achieving RMSE `≤ ε` using `N'_s(ε)` classical first-step samples and
total operation count `ops(ε) ≥ c₀ * N'_s(ε)` (`c₀ > 0`) satisfies `ops = Ω(1 / ε²)` as
`ε → 0⁺`. -/
theorem main_theorem_omega {n : ℕ} (p : DiscreteDist (n + 1))
    (hl : 0 < p.leftMass) (hr : p.leftMass < 1)
    {Ω : ℝ → Type*} (m : ∀ ε, MeasurableSpace (Ω ε))
    [m₀ : ∀ ε, MeasurableSpace (Ω ε)] (hm : ∀ ε, m ε ≤ m₀ ε)
    (P : ∀ ε, Measure (Ω ε)) [∀ ε, IsProbabilityMeasure (P ε)]
    (N's : ℝ → ℕ) (S μHat : ∀ ε, Ω ε → ℝ) (ops : ℝ → ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hN : ∀ ε > 0, 0 < N's ε)
    (hS : ∀ ε > 0,
      HasLaw (S ε) Bin(ℝ, N's ε, ⟨p.leftMass, p.leftMass_nonneg, p.leftMass_le_one⟩) (P ε))
    (hS_meas : ∀ ε > 0, StronglyMeasurable[m ε] (S ε))
    (hdiff_L2 : ∀ ε > 0,
      MemLp (fun ω ↦
        (p.discreteMean - p.meanGap * (S ε ω / (N's ε : ℝ) - p.leftMass)) - μHat ε ω) 2 (P ε))
    (hunbiased : ∀ ε > 0,
      (P ε)[fun ω ↦
        (p.discreteMean - p.meanGap * (S ε ω / (N's ε : ℝ) - p.leftMass)) - μHat ε ω | m ε]
        =ᵐ[P ε] 0)
    (hrmse : ∀ ε > 0, rmse p.discreteMean (μHat ε) (P ε) ≤ ε)
    (hops : ∀ ε > 0, c₀ * (N's ε : ℝ) ≤ ops ε) :
    (fun ε : ℝ ↦ 1 / ε ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)] ops := by
  have hconst_pos : 0 < c₀ * (p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass))) := by
    have hg := p.meanGap_pos hl hr
    have h1 := sub_pos.mpr hr
    positivity
  rw [isBigO_iff]
  refine ⟨(c₀ * (p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass))))⁻¹, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  have hlb := (main_theorem_sample_lower_bound (P ε) (hm ε) (hN ε hεpos) p hl hr
    (hS ε hεpos) (hS_meas ε hεpos) (hdiff_L2 ε hεpos) (hunbiased ε hεpos) hεpos
    (hrmse ε hεpos)).1
  have hops_lb : c₀ * (p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass)) / ε ^ 2) ≤ ops ε :=
    le_trans (mul_le_mul_of_nonneg_left hlb hc₀.le) (hops ε hεpos)
  have hops_nonneg : 0 ≤ ops ε := by
    have hnum : 0 ≤ c₀ * (p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass)) / ε ^ 2) := by
      have h1 := sub_pos.mpr hr
      positivity
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hops_nonneg]
  rw [inv_mul_eq_div, le_div_iff₀ hconst_pos]
  calc 1 / ε ^ 2 * (c₀ * (p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass))))
      = c₀ * (p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass)) / ε ^ 2) := by ring
    _ ≤ ops ε := hops_lb

/-- **Main Theorem (`main.tex:213-215`, Eq. `\label{eqn260}` — `Ω̃(1 / ε̂²)` bound)**:
under the hypotheses of `main_theorem_omega`, `ops = Ω̃(1 / ε²)` as `ε → 0⁺`. -/
theorem main_theorem_softOmega {n : ℕ} (p : DiscreteDist (n + 1))
    (hl : 0 < p.leftMass) (hr : p.leftMass < 1)
    {Ω : ℝ → Type*} (m : ∀ ε, MeasurableSpace (Ω ε))
    [m₀ : ∀ ε, MeasurableSpace (Ω ε)] (hm : ∀ ε, m ε ≤ m₀ ε)
    (P : ∀ ε, Measure (Ω ε)) [∀ ε, IsProbabilityMeasure (P ε)]
    (N's : ℝ → ℕ) (S μHat : ∀ ε, Ω ε → ℝ) (ops : ℝ → ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hN : ∀ ε > 0, 0 < N's ε)
    (hS : ∀ ε > 0,
      HasLaw (S ε) Bin(ℝ, N's ε, ⟨p.leftMass, p.leftMass_nonneg, p.leftMass_le_one⟩) (P ε))
    (hS_meas : ∀ ε > 0, StronglyMeasurable[m ε] (S ε))
    (hdiff_L2 : ∀ ε > 0,
      MemLp (fun ω ↦
        (p.discreteMean - p.meanGap * (S ε ω / (N's ε : ℝ) - p.leftMass)) - μHat ε ω) 2 (P ε))
    (hunbiased : ∀ ε > 0,
      (P ε)[fun ω ↦
        (p.discreteMean - p.meanGap * (S ε ω / (N's ε : ℝ) - p.leftMass)) - μHat ε ω | m ε]
        =ᵐ[P ε] 0)
    (hrmse : ∀ ε > 0, rmse p.discreteMean (μHat ε) (P ε) ≤ ε)
    (hops : ∀ ε > 0, c₀ * (N's ε : ℝ) ≤ ops ε) :
    IsSoftBigOmega ops (fun ε ↦ 1 / ε ^ 2) :=
  isSoftBigOmega_of_isBigO <|
    main_theorem_omega p hl hr m hm P N's S μHat ops hc₀ hN hS hS_meas hdiff_L2 hunbiased
      hrmse hops

/-- **Main Theorem with poly-logarithmic digital per-sample overhead (`main.tex:272`,
Appendix A)**: if each classical sample incurs poly-logarithmic bit complexity
`c₀ * |log (1 / ε)| ^ d`, then total operations grow at least as
`Ω((1 / ε²) * |log (1 / ε)| ^ d)`. -/
theorem main_theorem_polylog_overhead {n d : ℕ} (p : DiscreteDist (n + 1))
    (hl : 0 < p.leftMass) (hr : p.leftMass < 1)
    {Ω : ℝ → Type*} (m : ∀ ε, MeasurableSpace (Ω ε))
    [m₀ : ∀ ε, MeasurableSpace (Ω ε)] (hm : ∀ ε, m ε ≤ m₀ ε)
    (P : ∀ ε, Measure (Ω ε)) [∀ ε, IsProbabilityMeasure (P ε)]
    (N's : ℝ → ℕ) (S μHat : ∀ ε, Ω ε → ℝ) (ops : ℝ → ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hN : ∀ ε > 0, 0 < N's ε)
    (hS : ∀ ε > 0,
      HasLaw (S ε) Bin(ℝ, N's ε, ⟨p.leftMass, p.leftMass_nonneg, p.leftMass_le_one⟩) (P ε))
    (hS_meas : ∀ ε > 0, StronglyMeasurable[m ε] (S ε))
    (hdiff_L2 : ∀ ε > 0,
      MemLp (fun ω ↦
        (p.discreteMean - p.meanGap * (S ε ω / (N's ε : ℝ) - p.leftMass)) - μHat ε ω) 2 (P ε))
    (hunbiased : ∀ ε > 0,
      (P ε)[fun ω ↦
        (p.discreteMean - p.meanGap * (S ε ω / (N's ε : ℝ) - p.leftMass)) - μHat ε ω | m ε]
        =ᵐ[P ε] 0)
    (hrmse : ∀ ε > 0, rmse p.discreteMean (μHat ε) (P ε) ≤ ε)
    (hops : ∀ ε > 0, c₀ * |Real.log (1 / ε)| ^ d * (N's ε : ℝ) ≤ ops ε) :
    (fun ε : ℝ ↦ (1 / ε ^ 2) * |Real.log (1 / ε)| ^ d) =O[nhdsWithin 0 (Set.Ioi 0)] ops := by
  have hconst_pos : 0 < c₀ * (p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass))) := by
    have hg := p.meanGap_pos hl hr
    have h1 := sub_pos.mpr hr
    positivity
  rw [isBigO_iff]
  refine ⟨(c₀ * (p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass))))⁻¹, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  have hlb := (main_theorem_sample_lower_bound (P ε) (hm ε) (hN ε hεpos) p hl hr
    (hS ε hεpos) (hS_meas ε hεpos) (hdiff_L2 ε hεpos) (hunbiased ε hεpos) hεpos
    (hrmse ε hεpos)).1
  have hfactor : 0 ≤ c₀ * |Real.log (1 / ε)| ^ d := by positivity
  have hops_lb :
      c₀ * |Real.log (1 / ε)| ^ d *
          (p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass)) / ε ^ 2) ≤ ops ε :=
    le_trans (mul_le_mul_of_nonneg_left hlb hfactor) (hops ε hεpos)
  have hops_nonneg : 0 ≤ ops ε := by
    have hnum :
        0 ≤ c₀ * |Real.log (1 / ε)| ^ d *
          (p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass)) / ε ^ 2) := by
      have h1 := sub_pos.mpr hr
      positivity
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hops_nonneg]
  rw [inv_mul_eq_div, le_div_iff₀ hconst_pos]
  calc (1 / ε ^ 2) * |Real.log (1 / ε)| ^ d *
          (c₀ * (p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass))))
      = c₀ * |Real.log (1 / ε)| ^ d *
          (p.meanGap ^ 2 * (p.leftMass * (1 - p.leftMass)) / ε ^ 2) := by ring
    _ ≤ ops ε := hops_lb

/-! ### Joint non-vacuity on a concrete log-concave distribution -/

/-- The 4-point (`2 ^ 2`) dyadic discretization of the log-concave uniform density on `[0, 1]`. -/
noncomputable def uniform4Dist : DiscreteDist 2 :=
  DiscreteDist.ofDensity (fun _ ↦ 1) 0 1 2 zero_le_one (fun _ _ ↦ zero_le_one)
    intervalIntegrable_const (by simp)

/-- Every point mass of `uniform4Dist` equals `1 / 4`. -/
theorem uniform4Dist_prob (i : Fin 4) : uniform4Dist.prob i = 1 / 4 := by
  rw [uniform4Dist, DiscreteDist.ofDensity_prob]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  push_cast
  ring

/-- `uniform4Dist` has left-half mass `1 / 2`. -/
theorem uniform4Dist_leftMass : uniform4Dist.leftMass = 1 / 2 := by
  rw [DiscreteDist.leftMass_eq_sum]
  simp [uniform4Dist_prob]
  norm_num

/-- `uniform4Dist` has `meanGap = 2`. -/
theorem uniform4Dist_meanGap : uniform4Dist.meanGap = 2 := by
  rw [DiscreteDist.meanGap_eq_sub]
  simp [uniform4Dist_prob, uniform4Dist_leftMass, Fin.sum_univ_two]
  norm_num

/-- **Joint non-vacuity of the Main Theorem on an intended-domain log-concave distribution**:
for the 4-point discretization `uniform4Dist` of the log-concave uniform density on `[0, 1]`
(`uniformDensity01_logConcave`), any sample count `N's > 0`, and any quantum query count `Nq > 0`,
on the product probability space `(ℝ × ℝ, Bin(ℝ, N's, 1/2) × Ber(1, -1, 1/2))` with the strictly
coarser first-coordinate σ-algebra `comap Prod.fst`, the binomial sample count `S = Prod.fst`
and the noisy QMC estimator `μHat (s, r) = μ'(s) + r / Nq` satisfy EVERY hypothesis of
`main_theorem_mse_exact` and `main_theorem_sample_lower_bound`, with strictly positive quantum
estimation variance `1 / Nq²` and exact total MSE `1 / Nq² + 1 / N's`. -/
theorem main_theorem_nonvacuous_logConcave {N's Nq : ℕ} (hN : 0 < N's) (hNq : 0 < Nq) :
    let p := uniform4Dist
    let pL : unitInterval := ⟨p.leftMass, p.leftMass_nonneg, p.leftMass_le_one⟩
    let ν : Measure ℝ := Ber((1 : ℝ), (-1 : ℝ), ⟨1 / 2, by norm_num, by norm_num⟩)
    let P : Measure (ℝ × ℝ) := Bin(ℝ, N's, pL).prod ν
    let S : ℝ × ℝ → ℝ := Prod.fst
    let μHat : ℝ × ℝ → ℝ := fun ω ↦
      (p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) + ω.2 / (Nq : ℝ)
    TauCeti.LogConcave
      (fun x : ℝ ↦ ENNReal.ofReal ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x)) ∧
    0 < p.leftMass ∧ p.leftMass < 1 ∧
    HasLaw S Bin(ℝ, N's, pL) P ∧
    StronglyMeasurable[MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance] S ∧
    MemLp (fun ω ↦ (p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) - μHat ω)
      2 P ∧
    P[fun ω ↦ (p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) - μHat ω |
        MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance]
      =ᵐ[P] 0 ∧
    0 < 1 / (Nq : ℝ) ^ 2 ∧
    mse p.discreteMean μHat P = 1 / (Nq : ℝ) ^ 2 + 1 / (N's : ℝ) := by
  intro p pL ν P S μHat
  have hhl : 0 < p.leftMass := by rw [uniform4Dist_leftMass]; norm_num
  have hhr : p.leftMass < 1 := by rw [uniform4Dist_leftMass]; norm_num
  have hm :
      MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance ≤
        (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
    measurable_fst.comap_le
  have hS_law : HasLaw S Bin(ℝ, N's, pL) P := measurePreserving_fst.hasLaw
  have hS_meas : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance] S :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hdiff_eq :
      (fun ω : ℝ × ℝ ↦
        (p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) - μHat ω) =
      fun ω ↦ -(ω.2 / (Nq : ℝ)) := by
    funext ω
    dsimp only [μHat]
    ring
  have hν_ae : ∀ᵐ y ∂ν, y = (1 : ℝ) ∨ y = (-1 : ℝ) := by
    rw [ae_iff]
    refine bernoulliMeasure_apply_of_notMem_of_notMem _ ?_ (by simp) (by simp)
    exact ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1 : ℝ))).compl
  have hP_ae : ∀ᵐ ω : ℝ × ℝ ∂P, ω.2 = (1 : ℝ) ∨ ω.2 = (-1 : ℝ) :=
    measurePreserving_snd.quasiMeasurePreserving.ae hν_ae
  have hdiff_L2 :
      MemLp (fun ω ↦ (p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) - μHat ω)
        2 P := by
    rw [hdiff_eq]
    have hmeas : Measurable (fun ω : ℝ × ℝ ↦ -(ω.2 / (Nq : ℝ))) :=
      (measurable_snd.div_const _).neg
    refine MemLp.of_bound hmeas.aestronglyMeasurable (1 / (Nq : ℝ)) ?_
    filter_upwards [hP_ae] with ω hω
    rcases hω with h | h <;> rw [h] <;> simp
  have hunbiased :
      P[fun ω ↦ (p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) - μHat ω |
          MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance] =ᵐ[P] 0 := by
    rw [hdiff_eq]
    let g : ℝ → ℝ := fun y ↦ -(y / (Nq : ℝ))
    have hg_int : ∫ y : ℝ, g y ∂ν = 0 := by
      dsimp only [ν]
      rw [integral_bernoulliMeasure]
      dsimp only [g]
      simp only [smul_eq_mul]
      ring
    have hset : ∀ s : Set (ℝ × ℝ),
        MeasurableSet[MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance] s →
        ∫ ω in s, g ω.2 ∂P = ∫ ω in s, (0 : ℝ) ∂P := by
      intro s hs
      rcases hs with ⟨A, _, rfl⟩
      rw [integral_zero]
      have hprod : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set ℝ) := by ext ⟨a, b⟩; simp
      rw [hprod]
      dsimp only [P]
      rw [← Measure.prod_restrict, Measure.restrict_univ]
      simpa [hg_int] using
        integral_prod_mul (μ := Bin(ℝ, N's, pL).restrict A) (ν := ν) (fun _ : ℝ ↦ (1 : ℝ)) g
    have hg_L1 : Integrable (fun ω : ℝ × ℝ ↦ g ω.2) P := by
      have hL2' : MemLp (fun ω : ℝ × ℝ ↦ g ω.2) 2 P := by
        simpa [hdiff_eq, g] using hdiff_L2
      exact hL2'.integrable one_le_two
    exact (ae_eq_condExp_of_forall_setIntegral_eq hm hg_L1 (fun _ _ _ ↦ integrableOn_zero)
      (fun s hs _ ↦ (hset s hs).symm) stronglyMeasurable_const.aestronglyMeasurable).symm
  have hmse : mse p.discreteMean μHat P = 1 / (Nq : ℝ) ^ 2 + 1 / (N's : ℝ) := by
    rw [main_theorem_mse_exact P hm hN p hS_law hS_meas hdiff_L2 hunbiased]
    have hqmc :
        ∫ ω, ((p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) - μHat ω) ^ 2 ∂P =
          1 / (Nq : ℝ) ^ 2 := by
      have hsq : ∀ᵐ ω : ℝ × ℝ ∂P,
          ((p.discreteMean - p.meanGap * (S ω / (N's : ℝ) - p.leftMass)) - μHat ω) ^ 2 =
            1 / (Nq : ℝ) ^ 2 := by
        filter_upwards [hP_ae] with ω hω
        have h := congr_fun hdiff_eq ω
        rw [h]
        rcases hω with h' | h' <;> rw [h'] <;> ring
      rw [integral_congr_ae hsq]
      simp [P]
    rw [hqmc, uniform4Dist_meanGap, uniform4Dist_leftMass]
    ring
  have hqmc_pos : 0 < 1 / (Nq : ℝ) ^ 2 := by
    have : (0 : ℝ) < (Nq : ℝ) := Nat.cast_pos.mpr hNq
    positivity
  exact ⟨uniformDensity01_logConcave, hhl, hhr, hS_law, hS_meas, hdiff_L2, hunbiased,
    hqmc_pos, hmse⟩

end Papers.arxiv_2101_02240

end
