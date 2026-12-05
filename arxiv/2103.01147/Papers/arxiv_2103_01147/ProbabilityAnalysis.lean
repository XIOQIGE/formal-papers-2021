module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Budroni, Igor Semaev, "New
   Public-Key Crypto-System EHT", arXiv:2103.01147, https://arxiv.org/abs/2103.01147. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2103_01147.Defs
public import Papers.arxiv_2103_01147.MatrixConstructions
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Decryption Failure Probability, KL Divergence, and Asymptotics (`arXiv:2103.01147`)

This module formalizes Section 4.8 (Decryption Failure Probability) and Appendix 1 (Asymptotic
value of `k`, KL divergence, and covariance of `C e`) of Alessandro Budroni and Igor Semaev,
*New Public-Key Crypto-System EHT* (`arXiv:2103.01147`).

## Main results

* `acceptProb_eq_chiSquared` (`main.tex:209`): under i.i.d. `N(0, (σλ)²)` errors, the ball-test
  acceptance probability `β = Pr(∑_{j=1}^k X_j² < δ²)` equals
  `chiSquaredMeasure k (Set.Iio (δ² / (σλ)²))`.
* `allCorrectProb_eq_pow` (`main.tex:210`): across `n` independent blocks, the probability to
  accept all `b_i` is `β₁ = β^n`.
* `euclideanBall_volume_formula`, `euclideanBall_volume_div_q_pow` (`main.tex:216`): exact
  `k`-ball volume `Vol_k(δ) = π^{k/2} δ^k / Γ(k/2 + 1)` and false-accept density `Vol_k(δ) / q^k`.
* `wrongAccept_union_bound`, `totalDecryptionFailure_union_bound`, `linearCode_codim_two_fraction`
  (`main.tex:175, 217`): union bounds `α₁ = n q α`, total failure bound
  `(1 - β₁) + Pr(accept incorrect)`, and `q⁻²` codeword fraction for codimension-2 linear codes.
* `klDiv_uniform_eq_sum_log` (`main.tex:646`): discrete KL divergence
  `Div(P || U) = ∑_a p[a] ln(q p[a]) = 𝔼[ln(q p[a])]` against the uniform distribution on `ZMod q`.
* `gaussian_expected_log_q_density` (`main.tex:648`): continuous normal expectation
  `𝔼_{N(0,(σλ)²)}[ln(q f_{σλ}(X))] = ln(q / (σλ√(2π))) - 1/2 = ln(q / (σλ√(2πe)))`.
* `asymptoticKRatio_tendsto`, `asymptoticKRatio_isBigO_one` (`main.tex:649-652`): when
  `q = n^{c_q}`, `σ = n^{c_σ}`, `λ = n^{c_λ}` with `c_σ + c_λ < c_q`,
  `ln q / ln(q / (σλ√(2πe))) → c_q / (c_q - c_σ - c_λ)`, hence `k = O(1)`.
* `law_C_mulVec_gaussian`, `covMatrix_C_mulVec_gaussian`, `hadamardC_mulVec_indep_gaussian`
  (`main.tex:653`): for `e ~ N(0, σ² I)`, `C e ~ N(0, σ² C Cᵀ)` with covariance matrix
  `σ² C Cᵀ`, off-diagonal entries bounded by `σ² γ`, and exact coordinate independence for
  Method 3's Walsh–Hadamard matrix `C = P (I_r ⊗ H) Q`.
-/

public section

namespace Papers.arxiv_2103_01147

open scoped BigOperators Matrix NNReal ENNReal Topology
open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory

/-! ### Section 4.8: Decryption Failure Probability -/

/-- Exact `χ²_k` acceptance probability (`main.tex:209`): for `k` independent centered Gaussians
with standard deviation `σ λ > 0`,
`Pr(∑_{j=1}^k X_j² < δ²) = chiSquaredMeasure k (Set.Iio (δ² / (σλ)²))`. -/
theorem acceptProb_eq_chiSquared (k : ℕ) {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (δsq : ℝ) :
    (Measure.pi fun _ : Fin k ↦ gaussianReal 0 ((σ * lam) ^ 2).toNNReal)
        {x : Fin k → ℝ | ∑ j : Fin k, x j ^ 2 < δsq} =
      TauCeti.Probability.chiSquaredMeasure (k : ℝ) (Set.Iio (δsq / (σ * lam) ^ 2)) := by
  have hsl : 0 < (σ * lam) ^ 2 := by positivity
  let v : ℝ≥0 := ((σ * lam) ^ 2).toNNReal
  have hv_coe : (v : ℝ) = (σ * lam) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hmeas_sum : Measurable (fun x : Fin k → ℝ ↦ ∑ j : Fin k, x j ^ 2) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).pow_const 2
  have hmap := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin k) v
  have hcard : (Fintype.card (Fin k) : ℝ) = (k : ℝ) := by simp
  rw [hcard] at hmap
  have h1 :
      (Measure.pi fun _ : Fin k ↦ gaussianReal 0 v)
          {x : Fin k → ℝ | ∑ j : Fin k, x j ^ 2 < δsq} =
        ((Measure.pi fun _ : Fin k ↦ gaussianReal 0 v).map (fun x ↦ ∑ j : Fin k, x j ^ 2))
          (Set.Iio δsq) := by
    rw [Measure.map_apply hmeas_sum measurableSet_Iio]
    rfl
  rw [h1, hmap, Measure.map_apply (measurable_const_mul (v : ℝ)) measurableSet_Iio]
  congr 1
  ext t
  simp only [Set.mem_preimage, Set.mem_Iio, hv_coe]
  exact ⟨fun h ↦ (lt_div_iff₀ hsl).mpr (by linarith), fun h ↦ by
    have := (lt_div_iff₀ hsl).mp h; linarith⟩

/-- Product probability across `n` independent blocks (`main.tex:210`): if `E : Fin n → Set Ω`
are mutually independent events each of probability `β`, then `P (⋂ i, E i) = β ^ n`. -/
theorem allCorrectProb_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {E : Fin n → Set Ω} {β : ℝ≥0∞}
    (hindep : iIndepSet E P) (hprob : ∀ i, P (E i) = β) :
    P (⋂ i : Fin n, E i) = β ^ n := by
  have hbi : (⋂ i : Fin n, E i) = ⋂ i ∈ (Finset.univ : Finset (Fin n)), E i := by simp
  rw [hbi, ProbabilityTheory.iIndepSet.meas_biInter hindep Finset.univ]
  simp [hprob]

/-- Exact volume of the `k`-dimensional Euclidean ball of radius `δ ≥ 0` (`main.tex:216`):
for `k > 0`, `Vol_k(δ) = π^{k/2} δ^k / Γ(k/2 + 1)`. -/
theorem euclideanBall_volume_formula {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 ≤ δ) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) δ)).toReal =
      Real.pi ^ ((k : ℝ) / 2) * δ ^ k / Real.Gamma ((k : ℝ) / 2 + 1) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hpi : Real.sqrt Real.pi ^ k = Real.pi ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  have hgam : 0 < Real.Gamma ((k : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hfac_nonneg : 0 ≤ Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1) := by
    positivity
  rw [← ENNReal.ofReal_pow hδ, ← ENNReal.ofReal_mul (pow_nonneg hδ k),
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hδ k) hfac_nonneg), hpi]
  ring

/-- Exact false-acceptance volume ratio (`main.tex:216`):
for `k > 0`, `α_est = Vol_k(δ) / q^k = π^{k/2} δ^k / (Γ(k/2 + 1) q^k)`. -/
theorem euclideanBall_volume_div_q_pow {k : ℕ} (hk : 0 < k) (q : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) δ)).toReal / (q : ℝ) ^ k =
      Real.pi ^ ((k : ℝ) / 2) * δ ^ k / (Real.Gamma ((k : ℝ) / 2 + 1) * (q : ℝ) ^ k) := by
  rw [euclideanBall_volume_formula hk hδ, div_div]

/-- Union bound for accepting at least one incorrect `b_i = a` (`main.tex:217`):
if each incorrect `(i, a)` (`a ≠ b i`) is accepted with probability at most `α`, then the
probability of accepting at least one incorrect residue is at most `n · q · α = α₁`. -/
theorem wrongAccept_union_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n q : ℕ} [NeZero q] (b : Fin n → ZMod q)
    (accept : Fin n → ZMod q → Set Ω) {α : ℝ≥0∞}
    (hbound : ∀ i a, a ≠ b i → P (accept i a) ≤ α) :
    P (⋃ i : Fin n, ⋃ a ∈ (Finset.univ.erase (b i) : Finset (ZMod q)), accept i a) ≤
      (n : ℝ≥0∞) * (q : ℝ≥0∞) * α := by
  calc
    P (⋃ i : Fin n, ⋃ a ∈ (Finset.univ.erase (b i) : Finset (ZMod q)), accept i a)
        ≤ ∑ i : Fin n, P (⋃ a ∈ (Finset.univ.erase (b i) : Finset (ZMod q)), accept i a) :=
          measure_iUnion_fintype_le P _
    _ ≤ ∑ i : Fin n, ∑ a ∈ Finset.univ.erase (b i), P (accept i a) :=
          Finset.sum_le_sum fun i _ ↦ measure_biUnion_finset_le _ _
    _ ≤ ∑ i : Fin n, ∑ _a ∈ Finset.univ.erase (b i), α := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a ha ↦ ?_
          exact hbound i a (Finset.ne_of_mem_erase ha)
    _ ≤ ∑ _i : Fin n, ∑ _a : ZMod q, α := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.sum_le_sum_of_subset (Finset.erase_subset (b i) Finset.univ)
    _ = (n : ℝ≥0∞) * (q : ℝ≥0∞) * α := by
          simp [ZMod.card, mul_assoc]

/-- Union bound on total decryption failure (`main.tex:217`):
if the correct plaintext is accepted on a measurable event `acceptCorrect` of probability `β₁`
and an incorrect plaintext is accepted with probability at most `α_err`, then
`Pr(reject correct x ∨ accept incorrect x) ≤ (1 - β₁) + α_err`. -/
theorem totalDecryptionFailure_union_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {acceptCorrect acceptIncorrect : Set Ω}
    (hm : MeasurableSet acceptCorrect) {β₁ α_err : ℝ≥0∞}
    (hβ : P acceptCorrect = β₁) (hα : P acceptIncorrect ≤ α_err) :
    P (acceptCorrectᶜ ∪ acceptIncorrect) ≤ (1 - β₁) + α_err := by
  calc
    P (acceptCorrectᶜ ∪ acceptIncorrect)
        ≤ P acceptCorrectᶜ + P acceptIncorrect := measure_union_le _ _
    _ = (1 - β₁) + P acceptIncorrect := by
        rw [prob_compl_eq_one_sub hm, hβ]
    _ ≤ (1 - β₁) + α_err := add_le_add le_rfl hα

/-- Redundancy factor of a linear `𝔽_q`-code of length `n` and dimension `n - 2`
(`main.tex:175, 217`): reusing `TauCeti.LinearCode`, the fraction of codewords in `𝔽_q^n` is
exactly `q⁻²`. -/
theorem linearCode_codim_two_fraction {n q : ℕ} [Fact (Nat.Prime q)]
    (hn : 2 ≤ n) (C : TauCeti.LinearCode (ZMod q) (Fin n))
    (hdim : Module.finrank (ZMod q) C = n - 2) :
    (Nat.card C : ℝ) / (Fintype.card (Fin n → ZMod q) : ℝ) = ((q : ℝ) ^ 2)⁻¹ := by
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hcardC : Nat.card C = q ^ (n - 2) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod q) (V := C), hdim, Nat.card_eq_fintype_card,
      ZMod.card]
  have hcardAmb : Fintype.card (Fin n → ZMod q) = q ^ n := by
    simp [ZMod.card]
  rw [hcardC, hcardAmb]
  have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (n - 2) * (q : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  push_cast
  rw [hpow]
  field_simp

/-! ### Appendix 1: Discrete KL Divergence and Continuous Normal Approximation -/

/-- Discrete Kullback–Leibler divergence identity against the uniform distribution on `ZMod q`
(`main.tex:646`): reusing Mathlib's `InformationTheory.klDiv`,
`Div(P || U) = ∑_{a ∈ ZMod q} P({a}) ln(q P({a})) = 𝔼_{a ~ P}[ln(q P({a}))]`. -/
theorem klDiv_uniform_eq_sum_log {q : ℕ} [NeZero q]
    (μ : Measure (ZMod q)) [IsProbabilityMeasure μ] :
    InformationTheory.klDiv μ (uniformOn (Set.univ : Set (ZMod q))) =
        ENNReal.ofReal (∑ a : ZMod q, μ.real {a} * Real.log ((q : ℝ) * μ.real {a})) ∧
      ∫ a : ZMod q, Real.log ((q : ℝ) * μ.real {a}) ∂μ =
        ∑ a : ZMod q, μ.real {a} * Real.log ((q : ℝ) * μ.real {a}) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let U : Measure (ZMod q) := uniformOn (Set.univ : Set (ZMod q))
  have hU_sing : ∀ a : ZMod q, U {a} = (q : ℝ≥0∞)⁻¹ := by
    intro a
    have h := Finset.uniformOn_coe_finset_apply_singleton (Finset.univ : Finset (ZMod q)) a
    simpa [U, ZMod.card] using h
  have hU_ne : ∀ a : ZMod q, U {a} ≠ 0 := by
    intro a
    rw [hU_sing]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top q)
  have hU_real : ∀ a : ZMod q, U.real {a} = (q : ℝ)⁻¹ := by
    intro a
    simp [Measure.real, hU_sing a]
  have hU_prob : IsProbabilityMeasure U := by
    rw [show U = Measure.uniformOfFinset (Finset.univ : Finset (ZMod q)) by
      simpa [U] using Finset.uniformOn_coe_finset_eq_uniformOfFinset
        (Finset.univ : Finset (ZMod q))]
    exact TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  constructor
  · rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hU_ne]
    simp only [probReal_univ, add_sub_cancel_right]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hU_real a, div_inv_eq_mul, mul_comm (μ.real {a}) (q : ℝ)]
  · rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [smul_eq_mul]

/-- Continuous normal KL-to-uniform integral (`main.tex:648`): for `q > 0`, `σ > 0`, `λ > 0`,
`𝔼_{X ~ N(0, (σλ)²)}[ln(q · f_{σλ}(X))] = ln(q / (σλ√(2π))) - 1/2 = ln(q / (σλ√(2πe)))`. -/
theorem gaussian_expected_log_q_density {q : ℕ} (hq : 0 < q)
    {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    let ν := gaussianReal 0 ((σ * lam) ^ 2).toNNReal
    ∫ x : ℝ, contNormalLogTerm q σ lam x ∂ν =
        Real.log ((q : ℝ) / (σ * lam * Real.sqrt (2 * Real.pi))) - 1 / 2 ∧
      Real.log ((q : ℝ) / (σ * lam * Real.sqrt (2 * Real.pi))) - 1 / 2 =
        Real.log ((q : ℝ) / (σ * lam * Real.sqrt (2 * Real.pi * Real.exp 1))) := by
  intro ν
  have hsl : 0 < σ * lam := mul_pos hσ hlam
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h2sl : 0 < 2 * (σ * lam) ^ 2 := by positivity
  have hmem : MemLp (id : ℝ → ℝ) 2 ν := memLp_id_gaussianReal 2
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) ν := hmem.integrable_sq
  have hval_sq : ∫ x : ℝ, x ^ 2 ∂ν = (σ * lam) ^ 2 := by
    have hvar : Var[id; ν] = (σ * lam) ^ 2 := by
      rw [variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
    have hmean : ∫ x : ℝ, x ∂ν = 0 := integral_id_gaussianReal
    rw [variance_eq_sub hmem] at hvar
    simp only [Pi.pow_apply, id_eq, hmean, zero_pow two_ne_zero, sub_zero] at hvar
    exact hvar
  constructor
  · simp_rw [contNormalLogTerm_eq hq hσ hlam]
    rw [integral_sub (integrable_const _) (hint_sq.div_const _), integral_const,
      probReal_univ, one_smul, integral_div, hval_sq]
    have hcancel : (σ * lam) ^ 2 / (2 * (σ * lam) ^ 2) = 1 / 2 := by field_simp
    rw [hcancel]
  · have hsqrt_e : Real.sqrt (2 * Real.pi * Real.exp 1) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (Real.exp 1) :=
      Real.sqrt_mul (by positivity) _
    have hden1 : 0 < σ * lam * Real.sqrt (2 * Real.pi) := by positivity
    have hden2 : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
    conv_rhs =>
      rw [hsqrt_e, ← mul_assoc, ← div_div,
        Real.log_div (div_pos hqR hden1).ne' hden2.ne',
        Real.log_sqrt (Real.exp_pos 1).le, Real.log_exp]

/-! ### Appendix 1: Asymptotic Constancy of `k` (`main.tex:649-652`) -/

/-- The asymptotic ratio `ln q / ln(q / (σ λ √(2πe)))` from Appendix 1 (`main.tex:650`)
with polynomial parameter scaling `q = n^{c_q}`, `σ = n^{c_σ}`, `λ = n^{c_λ}`. -/
noncomputable def asymptoticKRatio (c_q c_sigma c_lam : ℝ) (n : ℕ) : ℝ :=
  Real.log ((n : ℝ) ^ c_q) /
    Real.log ((n : ℝ) ^ c_q /
      ((n : ℝ) ^ c_sigma * (n : ℝ) ^ c_lam * Real.sqrt (2 * Real.pi * Real.exp 1)))

/-- Exact limit of the Appendix 1 ratio (`main.tex:650-652`):
if `c_σ + c_λ < c_q`, then
`ln q / ln(q / (σ λ √(2πe))) → c_q / (c_q - c_σ - c_λ)` as `n → ∞`. -/
theorem asymptoticKRatio_tendsto {c_q c_sigma c_lam : ℝ}
    (hlt : c_sigma + c_lam < c_q) :
    Tendsto (asymptoticKRatio c_q c_sigma c_lam) atTop
      (𝓝 (c_q / (c_q - c_sigma - c_lam))) := by
  let C : ℝ := Real.log (Real.sqrt (2 * Real.pi * Real.exp 1))
  let δ : ℝ := c_q - c_sigma - c_lam
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv_zero : Tendsto (fun n : ℕ ↦ C / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hden_lim : Tendsto (fun n : ℕ ↦ δ - C / Real.log (n : ℝ)) atTop (𝓝 δ) := by
    simpa [sub_zero] using tendsto_const_nhds.sub hdiv_zero
  have hlim : Tendsto (fun n : ℕ ↦ c_q / (δ - C / Real.log (n : ℝ))) atTop (𝓝 (c_q / δ)) :=
    tendsto_const_nhds.div hden_lim hδ.ne'
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * Real.exp 1) := by positivity
  have hnum : Real.log ((n : ℝ) ^ c_q) = c_q * Real.log (n : ℝ) := by
    rw [Real.log_rpow hn_pos]
  have hden :
      Real.log ((n : ℝ) ^ c_q /
        ((n : ℝ) ^ c_sigma * (n : ℝ) ^ c_lam * Real.sqrt (2 * Real.pi * Real.exp 1))) =
      δ * Real.log (n : ℝ) - C := by
    rw [Real.log_div (Real.rpow_pos_of_pos hn_pos _).ne' (by positivity),
      Real.log_mul (by positivity) hsqrt_pos.ne',
      Real.log_mul (Real.rpow_pos_of_pos hn_pos _).ne' (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos, Real.log_rpow hn_pos, Real.log_rpow hn_pos]
    dsimp [δ, C]
    ring
  unfold asymptoticKRatio
  rw [hnum, hden]
  have hfact : δ * Real.log (n : ℝ) - C = (δ - C / Real.log (n : ℝ)) * Real.log (n : ℝ) := by
    field_simp
  rw [hfact, mul_div_mul_right _ _ hlog_ne]

/-- Asymptotic constancy (`main.tex:652`): when `c_σ + c_λ < c_q`,
`asymptoticKRatio c_q c_σ c_λ = O(1)` as `n → ∞`. -/
theorem asymptoticKRatio_isBigO_one {c_q c_sigma c_lam : ℝ}
    (hlt : c_sigma + c_lam < c_q) :
    asymptoticKRatio c_q c_sigma c_lam =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  (asymptoticKRatio_tendsto hlt).isBigO_one ℝ

/-! ### Appendix 1: Multivariate Gaussian Law and Covariance Matrix of `C e` (`main.tex:653`) -/

/-- Exact multivariate Gaussian law of `C e` (`main.tex:653`):
if `e ~ N(0, σ² I)`, then `C e ~ N(0, σ² C Cᵀ)`. -/
theorem law_C_mulVec_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (σ : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) (σ ^ 2 • (1 : Matrix ι ι ℝ))).map
        C.toEuclideanLin =
      multivariateGaussian 0 (σ ^ 2 • (C * Cᵀ)) := by
  have hS : (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.smul Matrix.PosSemidef.one (sq_nonneg σ)
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hS C 0
  simp only [map_zero, add_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at haff
  exact haff

/-- Covariance matrix of `C e` (`main.tex:653`): for `e ~ N(0, σ² I)`, the covariance matrix of
`C e` is `σ² C Cᵀ`, with diagonal entries `σ² ‖C_u‖²` and off-diagonal entries `σ² (C_u · C_v)`,
bounded in absolute value by `σ² γ` whenever `|C_u · C_v| ≤ γ`. -/
theorem covMatrix_C_mulVec_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (σ : ℝ) :
    let ν := (multivariateGaussian (0 : EuclideanSpace ℝ ι) (σ ^ 2 • (1 : Matrix ι ι ℝ))).map
      C.toEuclideanLin
    TauCeti.covMatrix ν = σ ^ 2 • (C * Cᵀ) ∧
      (∀ u, TauCeti.covMatrix ν u u = σ ^ 2 * (C u ⬝ᵥ C u)) ∧
      (∀ u v, TauCeti.covMatrix ν u v = σ ^ 2 * (C u ⬝ᵥ C v)) ∧
      (∀ γ : ℝ, (∀ u v, u ≠ v → |C u ⬝ᵥ C v| ≤ γ) →
        ∀ u v, u ≠ v → |TauCeti.covMatrix ν u v| ≤ σ ^ 2 * γ) := by
  intro ν
  have hlaw : ν = multivariateGaussian 0 (σ ^ 2 • (C * Cᵀ)) := law_C_mulVec_gaussian C σ
  have hCC : (C * Cᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose C
  have hpsd : (σ ^ 2 • (C * Cᵀ)).PosSemidef := hCC.smul (sq_nonneg σ)
  have hcov : TauCeti.covMatrix ν = σ ^ 2 • (C * Cᵀ) := by
    rw [hlaw, TauCeti.Probability.covMatrix_multivariateGaussian 0 hpsd]
  have hentry : ∀ u v, TauCeti.covMatrix ν u v = σ ^ 2 * (C u ⬝ᵥ C v) := by
    intro u v
    rw [hcov, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, dotProduct]
    rfl
  refine ⟨hcov, fun u ↦ hentry u u, hentry, fun γ hγ u v huv ↦ ?_⟩
  rw [hentry u v, abs_mul, abs_of_nonneg (sq_nonneg σ)]
  exact mul_le_mul_of_nonneg_left (hγ u v huv) (sq_nonneg σ)

/-- Exact independence and zero off-diagonal covariances for Method 3's Walsh–Hadamard matrix
`C = P (I_r ⊗ H) Q` (`main.tex:653`): if `e ~ N(0, σ² I)`, then `C e ~ N(0, (σ² · 2^s) I)` has
zero off-diagonal covariances and mutually independent `N(0, σ² · 2^s)` coordinates. -/
theorem hadamardC_mulVec_indep_gaussian {r s : ℕ}
    (p q : Equiv.Perm (Fin r × (Fin s → ZMod 2))) (σ : ℝ) :
    let ι := Fin r × (Fin s → ZMod 2)
    let C : Matrix ι ι ℝ := (hadamardC p q).map (Int.castRingHom ℝ)
    let ν := (multivariateGaussian (0 : EuclideanSpace ℝ ι) (σ ^ 2 • (1 : Matrix ι ι ℝ))).map
      C.toEuclideanLin
    ν = multivariateGaussian 0 ((σ ^ 2 * (2 : ℝ) ^ s) • (1 : Matrix ι ι ℝ)) ∧
      (∀ u v, u ≠ v → TauCeti.covMatrix ν u v = 0) ∧
      iIndepFun (fun u (x : EuclideanSpace ℝ ι) ↦ x u) ν := by
  intro ι C ν
  have hCC_int := hadamardC_mul_transpose p q
  have hCC : C * Cᵀ = ((2 : ℝ) ^ s) • (1 : Matrix ι ι ℝ) := by
    have htr : Cᵀ = (hadamardC p q)ᵀ.map (Int.castRingHom ℝ) := by
      ext u v; simp [C]
    rw [htr, ← Matrix.map_mul, hCC_int]
    ext u v
    by_cases h : u = v
    · subst h
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, map_pow, map_ofNat]
    · simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul,
        mul_zero, map_zero]
  have hlaw : ν = multivariateGaussian 0 ((σ ^ 2 * (2 : ℝ) ^ s) • (1 : Matrix ι ι ℝ)) := by
    rw [show ν = multivariateGaussian 0 (σ ^ 2 • (C * Cᵀ)) from law_C_mulVec_gaussian C σ,
      hCC, smul_smul]
  have hpsd : ((σ ^ 2 * (2 : ℝ) ^ s) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have hcov_zero : ∀ u v, u ≠ v → TauCeti.covMatrix ν u v = 0 := by
    intro u v huv
    rw [hlaw, TauCeti.Probability.covMatrix_multivariateGaussian 0 hpsd, Matrix.smul_apply,
      Matrix.one_apply_ne huv, smul_zero]
  refine ⟨hlaw, hcov_zero, ?_⟩
  have hG : IsGaussian ν := by
    rw [hlaw]
    exact isGaussian_multivariateGaussian
  let L : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := (EuclideanSpace.equiv ι ℝ).toContinuousLinearEquiv
  have hGL : HasGaussianLaw (fun (x : EuclideanSpace ℝ ι) u ↦ x u) ν :=
    ⟨L.continuous.measurable.aemeasurable, (isGaussian_map_equiv_iff L).mpr hG⟩
  refine hGL.iIndepFun_of_covariance_eq_zero fun u v huv ↦ ?_
  have hcv := hcov_zero u v huv
  rwa [TauCeti.covMatrix_apply] at hcv

end Papers.arxiv_2103_01147
