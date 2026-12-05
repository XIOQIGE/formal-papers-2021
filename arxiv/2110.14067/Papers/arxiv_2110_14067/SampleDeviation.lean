/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14067.ExponentConditions
public import Papers.arxiv_2110_14067.MediumRangeDependence
public import Papers.arxiv_2110_14067.OrderInProbability
public import Papers.arxiv_2110_14067.YuleWalker

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sample Autocovariance, Autocorrelation, and Yule–Walker Linearization Bounds

Proves polynomial autocovariance decay, canonical quadratic-functional weight representations,
uniform $L^{m/2}$ and $O_p$ sample autocovariance boundary-truncation and estimation bounds,
sample autocorrelation linearization, and sample Yule–Walker Toeplitz matrix, Moore–Penrose
pseudoinverse, linearization-column, and AR($p$) coefficient deviation bounds for
`arXiv:2110.14067`.

## Main declarations

* `Papers.«arxiv-2110.14067».autocovariance_decay_of_shortRangeDependent`
* `Papers.«arxiv-2110.14067».autocovSingleWeight`,
  `Papers.«arxiv-2110.14067».autocorrLinWeight`, `Papers.«arxiv-2110.14067».arLinWeight`
* `Papers.«arxiv-2110.14067».eLpNorm_sampleAutocov_root_sub_sum_le`,
  `Papers.«arxiv-2110.14067».isBigOProb_sup'_sampleAutocov_root_sub_sum`,
  `Papers.«arxiv-2110.14067».eLpNorm_sampleAutocovLag_sub_le`,
  `Papers.«arxiv-2110.14067».isBigOProb_sup'_sampleAutocovLag_sub`
* `Papers.«arxiv-2110.14067».isBigOProb_sup'_sampleAutocorr_root_sub_lin`
* `Papers.«arxiv-2110.14067».isBigOProb_opNorm_toeplitzCovMatrix_sub`,
  `Papers.«arxiv-2110.14067».isBigOProb_norm_lagCovVec_sub`,
  `Papers.«arxiv-2110.14067».isBigOProb_opNorm_matrixMoorePenrose_sub_inv`,
  `Papers.«arxiv-2110.14067».isBigOProb_sup'_norm_arLinearizationCol_sub`,
  `Papers.«arxiv-2110.14067».isBigOProb_sup'_norm_sample_arLinearizationCol`,
  `Papers.«arxiv-2110.14067».isBigOProb_sup'_sampleARCoeffs_root_sub_lin`

## Source correspondence

Corresponds to `Arxiv.tex` (`arXiv:2110.14067`):
* `\eqref{eq.size_sigma}` (`Arxiv.tex:1647-1655`), `\eqref{eq.deviation}` (`1603-1627`),
  `\eqref{eq.maxAUTO}` and autocorrelation linearization (`1663-1690`),
  `\eqref{eq.conditionB}`–`\eqref{eq.delta_beta}` and AR($p$) linearization (`1708-1758`,
  `2004-2019`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

variable {E : Type*} [MeasurableSpace E]

/-! ### Section 1: Stationary Autocovariance Decay and Canonical Weights -/

/-- Polynomial autocovariance decay `(1 + j)^αX * |σ_j| ≤ C` eventually in `T` for weakly
stationary `(m, αX)`-short range dependent scalar triangular arrays (`\eqref{eq.size_sigma}`). -/
theorem autocovariance_decay_of_shortRangeDependent
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m αX : ℝ} (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T))) :
    ∃ C ≥ 0, ∀ᶠ T in atTop, ∀ j : ℕ, (1 + (j : ℝ)) ^ αX *
      |autocovariance (fun i ↦ causalProcess (g T i) i)
        (Measure.infinitePi (μ T)) (j : ℤ)| ≤ C := by
  have hmrd := isShortRangeDependentScalar_iff.mp hX
  obtain ⟨_, _, _, _, hmem_all, hmean_all, _, ⟨C₁, hC₁, hC₁_ev⟩, _⟩ :=
    isMediumRangeDependent_iff.mp hmrd
  obtain ⟨Ccov, hCcov, hcov_ev⟩ := mediumRangeDependent_cov_decay hmrd
  refine ⟨C₁ ^ 2 + Ccov, add_nonneg (sq_nonneg C₁) hCcov, ?_⟩
  filter_upwards [hC₁_ev, hcov_ev] with T hle hcov j
  set P : Measure (ℤ → E) := Measure.infinitePi (μ T)
  have hauto : autocovariance (fun i ↦ causalProcess (g T i) i) P (j : ℤ) =
      ∫ ω, causalProcess (g T (j : ℤ)) (j : ℤ) ω * causalProcess (g T 0) 0 ω ∂P := by
    simpa only [sub_self] using (autocovariance_eq_integral_mul_of_integral_zero (hstat T)
      (hmean_all T 0 ()) (j : ℤ) (j : ℤ)).symm
  cases j with
  | zero =>
    rw [hauto]; simp only [Nat.cast_zero, add_zero, Real.one_rpow, one_mul]
    have hm21 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (m / 2) := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m / 2)
    have h0 := eLpNorm_mul_half_le (by linarith : 0 < m) (hmem_all T 0 ()) (hmem_all T 0 ())
    have h1 := (integral_rpow_eq_eLpNorm_toReal_rpow one_pos (show MemLp _ (ENNReal.ofReal 1) P by
      rw [ENNReal.ofReal_one]; exact h0.1.mono_exponent hm21)).2
    simp only [Real.rpow_one, ENNReal.ofReal_one] at h1
    have hmono := ENNReal.toReal_mono h0.1.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hm21
      (f := fun ω ↦ causalProcess (g T 0) 0 ω * causalProcess (g T 0) 0 ω))
    have hsq : |∫ ω, causalProcess (g T 0) 0 ω * causalProcess (g T 0) 0 ω ∂P| ≤ C₁ ^ 2 :=
      (abs_integral_le_integral_abs.trans_eq h1).trans ((hmono.trans h0.2).trans
        ((mul_le_mul (hle 0 ()) (hle 0 ()) ENNReal.toReal_nonneg hC₁).trans_eq (sq C₁).symm))
    linarith
  | succ k =>
    have hc := hcov 0 ((k + 1 : ℕ) : ℤ) () () (by omega)
    simp only [sub_zero, Int.cast_natCast, Real.rpow_zero, mul_one] at hc
    rw [hauto, integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)]
    linarith [sq_nonneg C₁]

private lemma abs_and_mul_le_of_decay {α C y : ℝ} (hα : 1 ≤ α) {j : ℕ}
    (h : (1 + (j : ℝ)) ^ α * |y| ≤ C) : |y| ≤ C ∧ (j : ℝ) * |y| ≤ C := by
  have h1 : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ α :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)
  have hj : (j : ℝ) ≤ (1 + (j : ℝ)) ^ α :=
    (show (j : ℝ) ≤ (1 + (j : ℝ)) ^ (1 : ℝ) by rw [Real.rpow_one]; linarith).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) hα)
  exact ⟨(le_mul_of_one_le_left (abs_nonneg y) h1).trans h,
    (mul_le_mul_of_nonneg_right hj (abs_nonneg y)).trans h⟩

private lemma causalProcess_quadraticCombFunctional_stationary
    {g : ℤ → (ℕ → E) → ℝ} {μ : ℤ → Measure E} (d : ℕ) (a : Fin (d + 1) → ℝ)
    (hstat : IsWeaklyStationary (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ))
    (hmean : ∫ ω, causalProcess (g 0) 0 ω ∂Measure.infinitePi μ = 0) (i : ℤ) (ω : ℤ → E) :
    causalProcess (quadraticCombFunctional g μ d a i) i ω =
      ∑ l : Fin (d + 1), a l *
        (causalProcess (g i) i ω * causalProcess (g (i - (l.1 : ℤ))) (i - (l.1 : ℤ)) ω -
          autocovariance (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ) (l.1 : ℤ)) := by
  rw [causalProcess_quadraticCombFunctional]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [autocovariance_eq_integral_mul_of_integral_zero hstat hmean i (l.1 : ℤ)]

/-- Single-lag weight indicator `1_{l = j}` on `Fin (d + 1)`. -/
def autocovSingleWeight (d j : ℕ) : Fin (d + 1) → ℝ := fun l ↦ if l.1 = j then 1 else 0
lemma autocovSingleWeight_def (d j : ℕ) :
    autocovSingleWeight d j = fun l ↦ if l.1 = j then 1 else 0 := by rfl
@[simp, grind =] lemma autocovSingleWeight_apply (d j : ℕ) (l : Fin (d + 1)) :
    autocovSingleWeight d j l = if l.1 = j then 1 else 0 := by rfl

/-- Uniform unit $\ell^2$ bound on `autocovSingleWeight`. -/
theorem sum_sq_autocovSingleWeight_le_one (d j : ℕ) :
    ∑ l : Fin (d + 1), (autocovSingleWeight d j l) ^ 2 ≤ 1 := by
  by_cases hj : j ≤ d
  · rw [Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩
      (fun l _ hne ↦ by simp [show l.1 ≠ j from fun h ↦ hne (Fin.ext h)])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]; simp
  · rw [Finset.sum_eq_zero fun l _ ↦ by have := l.isLt; simp [show l.1 ≠ j by omega]]; norm_num

/-- Evaluation of `quadraticCombFunctional` at `autocovSingleWeight d j` for `j ≤ d`. -/
theorem causalProcess_quadraticCombFunctional_autocovSingleWeight
    {g : ℤ → (ℕ → E) → ℝ} {μ : ℤ → Measure E} {d j : ℕ} (hj : j ≤ d)
    (hstat : IsWeaklyStationary (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ))
    (hmean : ∫ ω, causalProcess (g 0) 0 ω ∂Measure.infinitePi μ = 0) (i : ℤ) (ω : ℤ → E) :
    causalProcess (quadraticCombFunctional g μ d (autocovSingleWeight d j) i) i ω =
      causalProcess (g i) i ω * causalProcess (g (i - (j : ℤ))) (i - (j : ℤ)) ω -
        autocovariance (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ) (j : ℤ) := by
  rw [causalProcess_quadraticCombFunctional_stationary d _ hstat hmean,
    Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩
      (fun l _ hne ↦ by simp [show l.1 ≠ j from fun h ↦ hne (Fin.ext h)])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]; simp

/-- Linearization weight vector on `Fin (d + 1)` for lag-`j` sample autocorrelations. -/
noncomputable def autocorrLinWeight (d : ℕ) (σ : ℕ → ℝ) (j : ℕ) : Fin (d + 1) → ℝ :=
  fun l ↦ (if l.1 = 0 then -σ j / (σ 0) ^ 2 else 0) + (if l.1 = j then 1 / σ 0 else 0)
lemma autocorrLinWeight_def (d : ℕ) (σ : ℕ → ℝ) (j : ℕ) :
    autocorrLinWeight d σ j = fun l ↦
      (if l.1 = 0 then -σ j / (σ 0) ^ 2 else 0) + (if l.1 = j then 1 / σ 0 else 0) := by rfl
@[simp, grind =] lemma autocorrLinWeight_apply (d : ℕ) (σ : ℕ → ℝ) (j : ℕ) (l : Fin (d + 1)) :
    autocorrLinWeight d σ j l =
      (if l.1 = 0 then -σ j / (σ 0) ^ 2 else 0) + (if l.1 = j then 1 / σ 0 else 0) := by rfl

/-- Uniform $\ell^2$ norm-square bound on `autocorrLinWeight` (`\eqref{eq.size_sigma}`). -/
theorem sum_sq_autocorrLinWeight_le (d : ℕ) {σ : ℕ → ℝ} (j : ℕ) {c C : ℝ}
    (hc : 0 < c) (hσ0 : c ≤ σ 0) (hσj : |σ j| ≤ C) :
    ∑ l : Fin (d + 1), (autocorrLinWeight d σ j l) ^ 2 ≤ C ^ 2 / c ^ 4 + 1 / c ^ 2 := by
  have hσ0_pos : 0 < σ 0 := hc.trans_le hσ0
  have hraw : ∑ l : Fin (d + 1), (autocorrLinWeight d σ j l) ^ 2 ≤
      (σ j / (σ 0) ^ 2) ^ 2 + (1 / σ 0) ^ 2 := by
    by_cases hj0 : j = 0
    · subst hj0
      have hzero : ∀ l : Fin (d + 1), autocorrLinWeight d σ 0 l = 0 := fun l ↦ by
        simp only [autocorrLinWeight_apply]; split_ifs
        · field_simp [hσ0_pos.ne']; ring
        · ring
      simp only [hzero, zero_pow two_ne_zero, Finset.sum_const_zero]; positivity
    · have hsq_eq : ∀ l : Fin (d + 1), (autocorrLinWeight d σ j l) ^ 2 =
          (σ j / (σ 0) ^ 2) ^ 2 * (autocovSingleWeight d 0 l) ^ 2 +
            (1 / σ 0) ^ 2 * (autocovSingleWeight d j l) ^ 2 := fun l ↦ by
        simp only [autocorrLinWeight_apply, autocovSingleWeight_apply]
        by_cases hl0 : l.1 = 0
        · simp only [hl0, ↓reduceIte, ite_eq_right (by omega : 0 ≠ j)]; ring
        · by_cases hlj : l.1 = j
          · simp only [hlj, ↓reduceIte, ite_eq_right hj0]; ring
          · simp only [hl0, hlj, ↓reduceIte]; ring
      simp_rw [hsq_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add
        (mul_le_of_le_one_right (sq_nonneg _) (sum_sq_autocovSingleWeight_le_one d 0))
        (mul_le_of_le_one_right (sq_nonneg _) (sum_sq_autocovSingleWeight_le_one d j))
  have h1 : (σ j / (σ 0) ^ 2) ^ 2 ≤ C ^ 2 / c ^ 4 := by
    rw [div_pow, ← pow_mul, ← sq_abs (σ j)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hσj 2) (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg C) (by positivity) (pow_le_pow_left₀ hc.le hσ0 4))
  have h2 : (1 / σ 0) ^ 2 ≤ 1 / c ^ 2 := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hc.le hσ0 2)
  exact hraw.trans (add_le_add h1 h2)

/-- Evaluation of `quadraticCombFunctional` at `autocorrLinWeight d σ j` for `j ≤ d`. -/
theorem causalProcess_quadraticCombFunctional_autocorrLinWeight
    {g : ℤ → (ℕ → E) → ℝ} {μ : ℤ → Measure E} {d j : ℕ} (hj : j ≤ d) (σ : ℕ → ℝ)
    (hstat : IsWeaklyStationary (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ))
    (hmean : ∫ ω, causalProcess (g 0) 0 ω ∂Measure.infinitePi μ = 0) (i : ℤ) (ω : ℤ → E) :
    causalProcess (quadraticCombFunctional g μ d (autocorrLinWeight d σ j) i) i ω =
      -(σ j / (σ 0) ^ 2) * ((causalProcess (g i) i ω) ^ 2 -
          autocovariance (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ) 0) +
        (1 / σ 0) * (causalProcess (g i) i ω * causalProcess (g (i - (j : ℤ))) (i - (j : ℤ)) ω -
          autocovariance (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ) (j : ℤ)) := by
  have hlin : ∀ l : Fin (d + 1), autocorrLinWeight d σ j l =
      -(σ j / (σ 0) ^ 2) * autocovSingleWeight d 0 l + (1 / σ 0) * autocovSingleWeight d j l :=
    fun l ↦ by simp only [autocorrLinWeight_apply, autocovSingleWeight_apply]; split_ifs <;> ring
  have h0 :=
    causalProcess_quadraticCombFunctional_autocovSingleWeight (Nat.zero_le d) hstat hmean i ω
  have hj' := causalProcess_quadraticCombFunctional_autocovSingleWeight hj hstat hmean i ω
  rw [causalProcess_quadraticCombFunctional_stationary d _ hstat hmean] at h0 hj' ⊢
  simp only [Nat.cast_zero, sub_zero, ← sq] at h0
  rw [← h0, ← hj', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hlin l]; ring

/-- Row `j` of the AR($p$) linearization matrix `B = (b_0, ..., b_p)` on `Fin (p + 1)`. -/
noncomputable def arLinWeight (p : ℕ) (σ : ℕ → ℝ) (j : Fin p) : Fin (p + 1) → ℝ :=
  fun k ↦ arLinearizationCol p (toeplitzCovMatrix p σ)⁻¹ (lagCovVec p σ) k j
lemma arLinWeight_def (p : ℕ) (σ : ℕ → ℝ) (j : Fin p) :
    arLinWeight p σ j =
      fun k ↦ arLinearizationCol p (toeplitzCovMatrix p σ)⁻¹ (lagCovVec p σ) k j := by rfl
@[simp, grind =] lemma arLinWeight_apply (p : ℕ) (σ : ℕ → ℝ) (j : Fin p) (k : Fin (p + 1)) :
    arLinWeight p σ j k =
      arLinearizationCol p (toeplitzCovMatrix p σ)⁻¹ (lagCovVec p σ) k j := by rfl

private lemma norm_arLinearizationCol_le {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (γ : Fin p → ℝ) (k : Fin (p + 1)) :
    ‖WithLp.toLp 2 (arLinearizationCol p M γ k)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ +
        2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 * ‖WithLp.toLp 2 γ‖ := by
  have h0 : arLinearizationCol p 0 0 k = 0 := by
    rw [arLinearizationCol_def]; split_ifs
    · simp
    · simp only [Matrix.zero_mulVec, Matrix.zero_mul, sub_zero]
    · exact Matrix.zero_mulVec _
  have h := norm_arLinearizationCol_sub_le M 0 γ 0 k
  rw [h0, sub_zero, sub_zero, sub_zero, map_zero, norm_zero, WithLp.toLp_zero, norm_zero,
    zero_add, zero_add] at h
  exact h.trans_eq (by ring)

private lemma norm_toLp_lagCovVec_le {p : ℕ} {σ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hσ : ∀ k : ℕ, k ≤ p → |σ k| ≤ C) :
    ‖WithLp.toLp 2 (lagCovVec p σ)‖ ≤ Real.sqrt (p : ℝ) * C := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  exact (Finset.sum_le_sum fun i _ ↦ by
    simp only [lagCovVec_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hσ (i.1 + 1) (by omega)) 2).trans_eq (by simp)

private lemma norm_arLinearizationCol_pop_le {p : ℕ} {σ : ℕ → ℝ} {c G : ℝ} (hc : 0 < c)
    (hinv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (toeplitzCovMatrix p σ)⁻¹‖ ≤ c⁻¹)
    (hγ : ‖WithLp.toLp 2 (lagCovVec p σ)‖ ≤ G) (k : Fin (p + 1)) :
    ‖WithLp.toLp 2 (arLinearizationCol p (toeplitzCovMatrix p σ)⁻¹ (lagCovVec p σ) k)‖ ≤
      c⁻¹ + 2 * c⁻¹ ^ 2 * G := by
  refine (norm_arLinearizationCol_le _ _ k).trans ?_
  have := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hinv 2) hγ (norm_nonneg _) (by positivity)
  linarith

private lemma abs_arLinCol_apply_le {p : ℕ} {σ : ℕ → ℝ} {c G : ℝ} (hc : 0 < c)
    (hinv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (toeplitzCovMatrix p σ)⁻¹‖ ≤ c⁻¹)
    (hγ : ‖WithLp.toLp 2 (lagCovVec p σ)‖ ≤ G) (k : Fin (p + 1)) (j : Fin p) :
    |arLinearizationCol p (toeplitzCovMatrix p σ)⁻¹ (lagCovVec p σ) k j| ≤
      c⁻¹ + 2 * c⁻¹ ^ 2 * G := by
  have h1 : |arLinearizationCol p (toeplitzCovMatrix p σ)⁻¹ (lagCovVec p σ) k j| ≤
      ‖WithLp.toLp 2 (arLinearizationCol p (toeplitzCovMatrix p σ)⁻¹ (lagCovVec p σ) k)‖ := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp 2
        (arLinearizationCol p (toeplitzCovMatrix p σ)⁻¹ (lagCovVec p σ) k)) j
  exact h1.trans (norm_arLinearizationCol_pop_le hc hinv hγ k)

/-- Uniform $\ell^2$ norm-square bound on `arLinWeight` (`\eqref{eq.conditionB}`). -/
theorem sum_sq_arLinWeight_le {p : ℕ} {σ : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hσ : ∀ k : ℕ, k ≤ p → |σ k| ≤ C)
    (heig : ∀ i : Fin p, c ≤ (isHermitian_toeplitzCovMatrix p σ).eigenvalues i) (j : Fin p) :
    ∑ k : Fin (p + 1), (arLinWeight p σ j k) ^ 2 ≤
      ((p : ℝ) + 1) * (c⁻¹ + 2 * c⁻¹ ^ 2 * (Real.sqrt (p : ℝ) * C)) ^ 2 := by
  have hinv := (posDef_isUnit_opNorm_inv_le_of_coercive (isHermitian_toeplitzCovMatrix p σ) hc
    (inner_toEuclideanCLM_ge_of_eigenvalues_ge (isHermitian_toeplitzCovMatrix p σ) heig)).2.2
  exact (Finset.sum_le_sum fun k _ ↦ by
    simpa only [sq_abs, arLinWeight_apply] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_arLinCol_apply_le hc hinv (norm_toLp_lagCovVec_le hC hσ) k j) 2).trans_eq
    (by simp [Nat.cast_add, Nat.cast_one])

/-- Evaluation of `quadraticCombFunctional` at `arLinWeight p σ j` (`\eqref{eq.def_ARcoef}`). -/
theorem causalProcess_quadraticCombFunctional_arLinWeight
    {g : ℤ → (ℕ → E) → ℝ} {μ : ℤ → Measure E} (p : ℕ) (σ : ℕ → ℝ) (j : Fin p)
    (hstat : IsWeaklyStationary (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ))
    (hmean : ∫ ω, causalProcess (g 0) 0 ω ∂Measure.infinitePi μ = 0) (i : ℤ) (ω : ℤ → E) :
    causalProcess (quadraticCombFunctional g μ p (arLinWeight p σ j) i) i ω =
      ∑ k : Fin (p + 1), arLinearizationCol p (toeplitzCovMatrix p σ)⁻¹ (lagCovVec p σ) k j *
        (causalProcess (g i) i ω * causalProcess (g (i - (k.1 : ℤ))) (i - (k.1 : ℤ)) ω -
          autocovariance (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ) (k.1 : ℤ)) :=
  causalProcess_quadraticCombFunctional_stationary p (arLinWeight p σ j) hstat hmean i ω

/-! ### Section 2: Sample Autocovariance Boundary Truncation and Uniform Deviation Bounds -/

private noncomputable abbrev popCov (μ : ℕ → ℤ → Measure E) (g : ℕ → ℤ → (ℕ → E) → ℝ)
    (T k : ℕ) : ℝ :=
  autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)

private noncomputable abbrev empCov (g : ℕ → ℤ → (ℕ → E) → ℝ) (T : ℕ) (ω : ℤ → E)
    (k : ℕ) : ℝ :=
  sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T k

private noncomputable abbrev truncDiff (μ : ℕ → ℤ → Measure E) (g : ℕ → ℤ → (ℕ → E) → ℝ)
    (T : ℕ) (ω : ℤ → E) (k : ℕ) : ℝ :=
  Real.sqrt (T : ℝ) * (empCov g T ω k - popCov μ g T k) -
    (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
      (causalProcess (g T i) i ω * causalProcess (g T (i - (k : ℤ))) (i - (k : ℤ)) ω -
        popCov μ g T k)

private lemma sum_Icc_nat_eq_sum_Icc_int (a b : ℕ) (f : ℤ → ℝ) :
    ∑ r ∈ Finset.Icc a b, f (r : ℤ) = ∑ i ∈ Finset.Icc (a : ℤ) (b : ℤ), f i :=
  Finset.sum_bij (fun r _ ↦ (r : ℤ))
    (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; exact ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact ⟨i.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩)
    (fun _ _ ↦ rfl)

private lemma sampleAutocovLag_sub_eq {Y : ℤ → ℝ} {T : ℕ} (hT : 1 ≤ T) (j : ℕ) (σj : ℝ) :
    sampleAutocovLag Y T j - σj =
      (T : ℝ)⁻¹ * (∑ i ∈ Finset.Icc (((min j T : ℕ) : ℤ) + 1) (T : ℤ),
          (Y i * Y (i - (j : ℤ)) - σj)) - ((min j T : ℕ) : ℝ) / (T : ℝ) * σj := by
  set k : ℕ := min j T
  have hkT : k ≤ T := Nat.min_le_right j T
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hIcc : Finset.Icc (j + 1) T = Finset.Icc (k + 1) T := by
    ext r; simp only [Finset.mem_Icc, k]; omega
  rw [sampleAutocovLag_apply, hIcc,
    sum_Icc_nat_eq_sum_Icc_int (k + 1) T (fun i ↦ Y i * Y (i - (j : ℤ))),
    Nat.cast_add, Nat.cast_one]
  have hsum : ∑ i ∈ Finset.Icc ((k : ℤ) + 1) (T : ℤ), (Y i * Y (i - (j : ℤ)) - σj) =
      (∑ i ∈ Finset.Icc ((k : ℤ) + 1) (T : ℤ), Y i * Y (i - (j : ℤ))) -
        (((T : ℝ) - (k : ℝ)) * σj) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]; congr 2
    rw [show (T : ℤ) + 1 - ((k : ℤ) + 1) = ((T - k : ℕ) : ℤ) by omega, Int.toNat_natCast,
      Nat.cast_sub hkT]
  rw [hsum]; field_simp [hT_ne]; ring

private lemma sampleAutocovLag_root_sub_sum_eq {Y : ℤ → ℝ} {T : ℕ} (hT : 1 ≤ T) (j : ℕ) (σj : ℝ) :
    Real.sqrt (T : ℝ) * (sampleAutocovLag Y T j - σj) -
      (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (Y i * Y (i - (j : ℤ)) - σj) =
      -(Real.sqrt (T : ℝ))⁻¹ *
          (∑ i ∈ Finset.Icc (1 : ℤ) ((min j T : ℕ) : ℤ), (Y i * Y (i - (j : ℤ)) - σj)) -
        ((min j T : ℕ) : ℝ) / Real.sqrt (T : ℝ) * σj := by
  set k : ℕ := min j T
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqrt_inv : Real.sqrt (T : ℝ) * (T : ℝ)⁻¹ = (Real.sqrt (T : ℝ))⁻¹ := by
    field_simp [hT_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne']; exact Real.sq_sqrt hT_pos.le
  have hsplit : ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (Y i * Y (i - (j : ℤ)) - σj) =
      (∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), (Y i * Y (i - (j : ℤ)) - σj)) +
        ∑ i ∈ Finset.Icc ((k : ℤ) + 1) (T : ℤ), (Y i * Y (i - (j : ℤ)) - σj) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
    congr 1; ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [sampleAutocovLag_sub_eq hT j σj, hsplit]
  calc _ = (Real.sqrt (T : ℝ) * (T : ℝ)⁻¹) *
            (∑ i ∈ Finset.Icc ((k : ℤ) + 1) (T : ℤ), (Y i * Y (i - (j : ℤ)) - σj)) -
          ((k : ℝ) * (Real.sqrt (T : ℝ) * (T : ℝ)⁻¹)) * σj -
          (Real.sqrt (T : ℝ))⁻¹ *
            ((∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), (Y i * Y (i - (j : ℤ)) - σj)) +
              ∑ i ∈ Finset.Icc ((k : ℤ) + 1) (T : ℤ), (Y i * Y (i - (j : ℤ)) - σj)) := by ring
    _ = _ := by rw [hsqrt_inv]; ring

private lemma isBigOProb_of_const_mul_rate {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : ∀ T, Measure (Ω T)} {X : ∀ T, Ω T → ℝ} {r₁ r₂ : ℕ → ℝ} (hX : IsBigOProb P X r₁)
    {K : ℝ} (hK : 0 < K) (hr : ∀ᶠ T in atTop, |r₁ T| ≤ K * |r₂ T|) : IsBigOProb P X r₂ := by
  rw [isBigOProb_iff] at hX ⊢; intro ε hε; obtain ⟨C, hC, hEv⟩ := hX ε hε
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  filter_upwards [hEv, hr] with T hT hle
  exact (measure_mono fun _ hω ↦
    ((mul_le_mul_of_nonneg_left hle hC.le).trans_eq (mul_assoc C K |r₂ T|).symm).trans_lt hω).trans
    hT

private lemma measurable_sampleAutocovLag {g : ℤ → (ℕ → E) → ℝ} (hg : ∀ i, Measurable (g i))
    (T j : ℕ) :
    Measurable (fun ω : ℤ → E ↦ sampleAutocovLag (fun i ↦ causalProcess (g i) i ω) T j) := by
  simp_rw [sampleAutocovLag_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    (measurable_causalProcess (hg (i : ℤ)) (i : ℤ)).mul
      (measurable_causalProcess (hg ((i : ℤ) - (j : ℤ))) ((i : ℤ) - (j : ℤ))))

private lemma measurable_sup'_abs {α ι : Type*} [MeasurableSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ j ∈ s, Measurable (f j)) :
    Measurable (fun ω ↦ s.sup' hs (fun j ↦ |f j ω|)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simpa using (hf j (Finset.mem_singleton_self j)).norm
  | cons j t hjt ht ih =>
    rw [show (fun ω ↦ (Finset.cons j t hjt).sup' _ (fun k ↦ |f k ω|)) =
        (fun ω ↦ |f j ω|) ⊔ (fun ω ↦ t.sup' ht (fun k ↦ |f k ω|)) from
      funext fun ω ↦ Finset.sup'_cons ht (fun k ↦ |f k ω|)]
    exact (hf j (Finset.mem_cons_self j t)).norm.sup
      (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

private lemma measurable_autocov_trunc_err {g : ℤ → (ℕ → E) → ℝ} (hg : ∀ i, Measurable (g i))
    (T : ℕ) (σ : ℕ → ℝ) (H : Finset ℕ) (hH : H.Nonempty) :
    Measurable (fun ω : ℤ → E ↦ H.sup' hH fun j ↦
      |Real.sqrt (T : ℝ) * (sampleAutocovLag (fun i ↦ causalProcess (g i) i ω) T j - σ j) -
        (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          (causalProcess (g i) i ω * causalProcess (g (i - (j : ℤ))) (i - (j : ℤ)) ω - σ j)|) :=
  measurable_sup'_abs hH fun j _ ↦
    (measurable_const.mul ((measurable_sampleAutocovLag hg T j).sub measurable_const)).sub
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        ((measurable_causalProcess (hg i) i).mul
          (measurable_causalProcess (hg (i - (j : ℤ))) (i - (j : ℤ)))).sub measurable_const))

private lemma eLpNorm_autocov_lin_add_bias {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {g : ℕ → ℤ → (ℕ → E) → ℝ}
    {m αX βX γ Ca : ℝ} (hm : 8 ≤ m) (hαX : 2 < αX) (hβX : 0 ≤ βX) (hCa : 0 ≤ Ca)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (F : ∀ T, Fin (d T + 1) → (ℤ → E) → ℝ) (a : ∀ T, Fin (d T + 1) → ℤ → ℝ)
    (bias : ∀ T, Fin (d T + 1) → ℝ)
    (hF : ∀ᶠ T in atTop, ∀ j : Fin (d T + 1), ∀ ω, F T j ω =
      (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), a T j i *
        (causalProcess (g T i) i ω * causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω -
          popCov μ g T j.1)) + bias T j)
    (ha : ∀ᶠ T in atTop, ∀ j : Fin (d T + 1),
      Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (a T j i) ^ 2) ≤ Ca * (T : ℝ) ^ (γ - αX * βX))
    (hb : ∃ Cb ≥ 0, ∀ᶠ T in atTop, ∀ j : Fin (d T + 1), |bias T j| ≤ Cb * (T : ℝ) ^ γ) :
    ∃ C ≥ 0, ∀ᶠ T in atTop, ∀ j : Fin (d T + 1),
      eLpNorm (F T j) (ENNReal.ofReal (m / 2)) (Measure.infinitePi (μ T)) ≤
        ENNReal.ofReal (C * (T : ℝ) ^ γ) := by
  obtain ⟨_, _, _, _, _, hmean_all, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  obtain ⟨Cb, hCb, hb_ev⟩ := hb
  have hmrd_Z := isMediumRangeDependent_quadraticLinearComb (ι := fun T ↦ Fin (d T + 1))
    hm hαX hβX hX d hd (fun T j ↦ autocovSingleWeight (d T) j.1)
    ⟨1, zero_le_one, Eventually.of_forall fun T j ↦
      (sum_sq_autocovSingleWeight_le_one (d T) j.1).trans_eq (one_pow 2).symm⟩
  obtain ⟨_, _, _, _, hZ_mem, _, _, _, _⟩ := isMediumRangeDependent_iff.mp hmrd_Z
  obtain ⟨Clin, hClin, hlin_ev⟩ := mediumRangeDependent_linearComb_bound hmrd_Z
  have hm21 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (m / 2) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m / 2)
  refine ⟨Clin * Ca + Cb, add_nonneg (mul_nonneg hClin hCa) hCb, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hF, ha, hb_ev, hlin_ev] with T hT1 hFT haT hbT hlinT j
  set P : Measure (ℤ → E) := Measure.infinitePi (μ T)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  let S : (ℤ → E) → ℝ := ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), fun ω ↦ a T j i *
    causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (autocovSingleWeight (d T) j.1) i) i ω
  have hS_mem : MemLp S (ENNReal.ofReal (m / 2)) P :=
    memLp_finsetSum' _ fun i _ ↦ (hZ_mem T i j).const_mul (a T j i)
  have hrew : F T j = S + fun _ ↦ bias T j := by
    ext ω; rw [hFT j ω]; simp only [Pi.add_apply, S, Finset.sum_apply]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [causalProcess_quadraticCombFunctional_autocovSingleWeight (Nat.lt_succ_iff.mp j.isLt)
        (hstat T) (hmean_all T 0 ()) i ω]
  have hS_le : (eLpNorm S (ENNReal.ofReal (m / 2)) P).toReal ≤ Clin * Ca * (T : ℝ) ^ γ :=
    (hlinT j (a T j)).trans ((mul_le_mul_of_nonneg_left (haT j)
      (mul_nonneg hClin (by positivity))).trans_eq (by
        rw [show Clin * (T : ℝ) ^ (αX * βX) * (Ca * (T : ℝ) ^ (γ - αX * βX)) =
            Clin * Ca * ((T : ℝ) ^ (αX * βX) * (T : ℝ) ^ (γ - αX * βX)) by ring,
          ← Real.rpow_add hT_pos, add_sub_cancel]))
  have hb_norm : (eLpNorm (fun _ : ℤ → E ↦ bias T j) (ENNReal.ofReal (m / 2)) P).toReal =
      |bias T j| := by
    rw [eLpNorm_const _ (ENNReal.ofReal_ne_zero_iff.mpr (by linarith))
      (IsProbabilityMeasure.ne_zero P)]; simp [Real.eNorm_eq_ofReal_abs]
  rw [hrew, ← ENNReal.ofReal_toReal (hS_mem.add (memLp_const _)).eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal ((eLpNorm_toReal_add_le hm21 hS_mem (memLp_const _)).trans
    (by rw [hb_norm]; linarith [hbT j]))

private lemma isBigOProb_sup'_of_eLpNorm_card_le {ι : ℕ → Type*} {μ : ℕ → ℤ → Measure E}
    {m βX γ : ℝ} (hm : 8 ≤ m) (hβX : 0 ≤ βX)
    {s : ∀ T, Finset (ι T)} (hs : ∀ T, (s T).Nonempty) {X : ∀ T, ι T → (ℤ → E) → ℝ}
    {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hcard_ev : ∀ᶠ T in atTop, ((s T).card : ℝ) ≤ Cd * (T : ℝ) ^ βX + 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hLp : ∀ᶠ T in atTop, ∀ j ∈ s T,
      eLpNorm (X T j) (ENNReal.ofReal (m / 2)) (Measure.infinitePi (μ T)) ≤
        ENNReal.ofReal (C * (T : ℝ) ^ γ)) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ (s T).sup' (hs T) fun j ↦ |X T j ω|)
      (fun T ↦ (T : ℝ) ^ (γ + 2 * βX / m)) := by
  have hsup := isBigOProb_sup'_of_eLpNorm_le (P := fun T ↦ Measure.infinitePi (μ T))
    (s := s) hs (X := X) (r := fun T ↦ (T : ℝ) ^ γ) (p := ENNReal.ofReal (m / 2))
    (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)) ENNReal.ofReal_ne_top hC
    (by
      filter_upwards [eventually_ge_atTop 1, hLp] with T hT1 hT j hj
      rw [abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast hT1 : (0 : ℝ) < (T : ℝ)) _)]
      exact hT j hj)
  refine isBigOProb_of_const_mul_rate hsup (K := (Cd + 1) ^ (2 / m))
    (Real.rpow_pos_of_pos (by linarith) _) ?_
  filter_upwards [eventually_ge_atTop 1, hcard_ev] with T hT1 hcT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have h1leT : (1 : ℝ) ≤ (T : ℝ) ^ βX := Real.one_le_rpow (by exact_mod_cast hT1) hβX
  have hcard : ((s T).card : ℝ) ≤ (Cd + 1) * (T : ℝ) ^ βX := by nlinarith
  have hexp : 1 / (ENNReal.ofReal (m / 2)).toReal = 2 / m := by
    rw [ENNReal.toReal_ofReal (by linarith), one_div_div]
  rw [hexp, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg hT_pos.le _)), abs_of_pos (Real.rpow_pos_of_pos hT_pos _)]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by positivity))
    (Real.rpow_nonneg hT_pos.le _)).trans_eq (by
      rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hT_pos.le _),
        ← Real.rpow_mul hT_pos.le, mul_assoc, ← Real.rpow_add hT_pos]; congr 2; ring)

section StationaryArray

variable {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
  {g : ℕ → ℤ → (ℕ → E) → ℝ}

/-- Uniform $L^{m/2}$ boundary-truncation bound for $\sqrt{T}(\widehat{\sigma}_j - \sigma_j)$
(`\eqref{eq.deviation}`, `Arxiv.tex:1619-1622`). -/
theorem eLpNorm_sampleAutocov_root_sub_sum_le {m αX βX : ℝ}
    (hm : 8 ≤ m) (hαX : 2 < αX) (hβX : 0 ≤ βX) (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX) :
    ∃ C ≥ 0, ∀ᶠ T in atTop, ∀ j : Fin (d T + 1),
      eLpNorm (fun ω ↦
        Real.sqrt (T : ℝ) * (sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T j.1 -
            autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) (j.1 : ℤ)) -
        (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          (causalProcess (g T i) i ω * causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω -
            autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) (j.1 : ℤ)))
        (ENNReal.ofReal (m / 2)) (Measure.infinitePi (μ T)) ≤
          ENNReal.ofReal (C * (T : ℝ) ^ (αX * βX - 1 / 2 + βX / 2)) := by
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := autocovariance_decay_of_shortRangeDependent hX hstat
  obtain ⟨Cd, hCd, hd_ev⟩ := hd
  refine eLpNorm_autocov_lin_add_bias hm hαX hβX (Real.sqrt_nonneg Cd) hX hstat d ⟨Cd, hCd, hd_ev⟩
    _ (fun T j i ↦ if i ≤ ((min j.1 T : ℕ) : ℤ) then -(Real.sqrt (T : ℝ))⁻¹ else 0)
    (fun T j ↦ -(((min j.1 T : ℕ) : ℝ) / Real.sqrt (T : ℝ) * popCov μ g T j.1))
    ((eventually_ge_atTop 1).mono fun T hT1 j ω ↦ ?_)
    (by
      filter_upwards [eventually_ge_atTop 1, hd_ev] with T hT1 hdT j
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      set k : ℕ := min j.1 T
      have hsub : (Finset.Icc (1 : ℤ) (T : ℤ)).filter (fun i ↦ i ≤ (k : ℤ)) =
          Finset.Icc (1 : ℤ) (k : ℤ) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; have := Nat.min_le_right j.1 T; omega
      have hsum : ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          (if i ≤ (k : ℤ) then -(Real.sqrt (T : ℝ))⁻¹ else 0) ^ 2 = (k : ℝ) / (T : ℝ) := by
        have hsq : ∀ i : ℤ, (if i ≤ (k : ℤ) then -(Real.sqrt (T : ℝ))⁻¹ else 0) ^ 2 =
            if i ≤ (k : ℤ) then (T : ℝ)⁻¹ else 0 := fun i ↦ by
          split_ifs
          · rw [neg_sq, inv_pow, Real.sq_sqrt hT_pos.le]
          · ring
        simp_rw [hsq, ← Finset.sum_filter, hsub, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        rw [show (k : ℤ) + 1 - 1 = (k : ℤ) by ring, Int.toNat_natCast, div_eq_mul_inv]
      have hle : (k : ℝ) / (T : ℝ) ≤ Cd * (T : ℝ) ^ (βX - 1) := by
        have hkd : (k : ℝ) ≤ (d T : ℝ) := by
          exact_mod_cast (Nat.min_le_left j.1 T).trans (Nat.lt_succ_iff.mp j.isLt)
        calc (k : ℝ) / (T : ℝ) ≤ (Cd * (T : ℝ) ^ βX) / (T : ℝ) :=
              div_le_div_of_nonneg_right (hkd.trans hdT) hT_pos.le
          _ = Cd * ((T : ℝ) ^ βX / (T : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_div_assoc]
          _ = Cd * (T : ℝ) ^ (βX - 1) := by rw [← Real.rpow_sub hT_pos]
      rw [hsum]
      exact (Real.sqrt_le_sqrt hle).trans_eq (by
        rw [Real.sqrt_mul hCd, Real.sqrt_eq_rpow ((T : ℝ) ^ (βX - 1)), ← Real.rpow_mul hT_pos.le]
        congr 2; ring))
    ⟨Cσ, hCσ, by
      filter_upwards [eventually_ge_atTop 1, hσ_ev] with T hT1 hσT j
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      have hk_σ : ((min j.1 T : ℕ) : ℝ) * |popCov μ g T j.1| ≤ Cσ :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_left j.1 T) (abs_nonneg _)).trans
          (abs_and_mul_le_of_decay (by linarith) (hσT j.1)).2
      have h1 : |-(((min j.1 T : ℕ) : ℝ) / Real.sqrt (T : ℝ) * popCov μ g T j.1)| ≤
          Cσ * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [abs_neg, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (Real.sqrt_pos.mpr hT_pos), div_mul_eq_mul_div, Real.rpow_neg hT_pos.le,
          ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right hk_σ (Real.sqrt_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hT1) (by nlinarith : -(1 / 2 : ℝ) ≤ αX * βX - 1 / 2 + βX / 2)) hCσ)⟩
  rw [sampleAutocovLag_root_sub_sum_eq hT1 j.1, sub_eq_add_neg, Finset.mul_sum]
  have hsub : Finset.Icc (1 : ℤ) ((min j.1 T : ℕ) : ℤ) =
      (Finset.Icc (1 : ℤ) (T : ℤ)).filter (fun i ↦ i ≤ ((min j.1 T : ℕ) : ℤ)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; have := Nat.min_le_right j.1 T; omega
  rw [hsub, Finset.sum_filter]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Uniform $O_p(T^{\alpha_X \beta_X - 1/2 + \beta_X / 2 + 2 \beta_X / m})$ bound on the maximum
sample autocovariance boundary-truncation error (`\eqref{eq.deviation}`, `Arxiv.tex:1623-1626`). -/
theorem isBigOProb_sup'_sampleAutocov_root_sub_sum {m αX βX : ℝ}
    (hm : 8 ≤ m) (hαX : 2 < αX) (hβX : 0 ≤ βX) (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℋ : ℕ → Finset ℕ) (hℋ_le : ∀ T, ∀ j ∈ ℋ T, j ≤ d T) (hℋ_ne : ∀ T, (ℋ T).Nonempty) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ (ℋ T).sup' (hℋ_ne T) fun j ↦
        |Real.sqrt (T : ℝ) * (sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T j -
            autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) (j : ℤ)) -
          (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            (causalProcess (g T i) i ω * causalProcess (g T (i - (j : ℤ))) (i - (j : ℤ)) ω -
              autocovariance (fun i ↦ causalProcess (g T i) i)
                (Measure.infinitePi (μ T)) (j : ℤ))|)
      (fun T ↦ (T : ℝ) ^ (αX * βX - 1 / 2 + βX / 2 + 2 * βX / m)) := by
  obtain ⟨C, hC, hLp⟩ := eLpNorm_sampleAutocov_root_sub_sum_le hm hαX hβX hX hstat d hd
  obtain ⟨Cd, hCd, hd_ev⟩ := hd
  refine isBigOProb_sup'_of_eLpNorm_card_le hm hβX hℋ_ne hCd ?_ hC
    (hLp.mono fun T hT j hj ↦ hT ⟨j, Nat.lt_succ_of_le (hℋ_le T j hj)⟩)
  exact hd_ev.mono fun T hdT ↦ by
    have hcard : ((ℋ T).card : ℝ) ≤ (d T : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card (show ℋ T ⊆ Finset.range (d T + 1) from fun j hj ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hℋ_le T j hj)))).trans_eq (Finset.card_range _)
    linarith

/-- Uniform $L^{m/2}$ sample autocovariance deviation bound (`\eqref{eq.maxAUTO}`). -/
theorem eLpNorm_sampleAutocovLag_sub_le {m αX βX : ℝ}
    (hm : 8 ≤ m) (hαX : 2 < αX) (hβX : 0 ≤ βX) (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX) :
    ∃ C ≥ 0, ∀ᶠ T in atTop, ∀ j : Fin (d T + 1),
      eLpNorm (fun ω ↦ sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T j.1 -
          autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) (j.1 : ℤ))
        (ENNReal.ofReal (m / 2)) (Measure.infinitePi (μ T)) ≤
          ENNReal.ofReal (C * (T : ℝ) ^ (αX * βX - 1 / 2)) := by
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := autocovariance_decay_of_shortRangeDependent hX hstat
  refine eLpNorm_autocov_lin_add_bias hm hαX hβX zero_le_one hX hstat d hd
    _ (fun T j i ↦ if ((min j.1 T : ℕ) : ℤ) + 1 ≤ i then (T : ℝ)⁻¹ else 0)
    (fun T j ↦ -(((min j.1 T : ℕ) : ℝ) / (T : ℝ) * popCov μ g T j.1))
    ((eventually_ge_atTop 1).mono fun T hT1 j ω ↦ ?_)
    ((eventually_ge_atTop 1).mono fun T hT1 j ↦ by
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      have ha_sq : ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          (if ((min j.1 T : ℕ) : ℤ) + 1 ≤ i then (T : ℝ)⁻¹ else 0) ^ 2 ≤ (T : ℝ)⁻¹ :=
        (Finset.sum_le_sum fun _ _ ↦ by
          split_ifs
          · exact le_rfl
          · rw [zero_pow two_ne_zero]; exact sq_nonneg _).trans_eq (by
            rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
              show (T : ℤ) + 1 - 1 = (T : ℤ) by ring, Int.toNat_natCast]
            field_simp [hT_pos.ne'])
      exact (Real.sqrt_le_sqrt ha_sq).trans_eq (by
        rw [one_mul, show αX * βX - 1 / 2 - αX * βX = -(1 / 2 : ℝ) by ring,
          Real.rpow_neg hT_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]))
    ⟨Cσ, hCσ, by
      filter_upwards [eventually_ge_atTop 1, hσ_ev] with T hT1 hσT j
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      have hk_σ : ((min j.1 T : ℕ) : ℝ) * |popCov μ g T j.1| ≤ Cσ :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_left j.1 T) (abs_nonneg _)).trans
          (abs_and_mul_le_of_decay (by linarith) (hσT j.1)).2
      have h1 : |-(((min j.1 T : ℕ) : ℝ) / (T : ℝ) * popCov μ g T j.1)| ≤
          Cσ * (T : ℝ) ^ (-(1 : ℝ)) := by
        rw [abs_neg, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hT_pos,
          div_mul_eq_mul_div, Real.rpow_neg_one, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right hk_σ hT_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hT1) (by nlinarith : -(1 : ℝ) ≤ αX * βX - 1 / 2)) hCσ)⟩
  rw [sampleAutocovLag_sub_eq hT1 j.1, sub_eq_add_neg, Finset.mul_sum]
  have hsub : Finset.Icc (((min j.1 T : ℕ) : ℤ) + 1) (T : ℤ) =
      (Finset.Icc (1 : ℤ) (T : ℤ)).filter (fun i ↦ ((min j.1 T : ℕ) : ℤ) + 1 ≤ i) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [hsub, Finset.sum_filter]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Uniform $O_p(T^{\alpha_X \beta_X + 2 \beta_X / m - 1/2})$ maximum sample autocovariance
estimation error (`\eqref{eq.maxAUTO}`, `Arxiv.tex:1669-1671`). -/
theorem isBigOProb_sup'_sampleAutocovLag_sub {m αX βX : ℝ}
    (hm : 8 ≤ m) (hαX : 2 < αX) (hβX : 0 ≤ βX) (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j : Fin (d T + 1) ↦
        |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T j.1 -
          autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) (j.1 : ℤ)|)
      (fun T ↦ (T : ℝ) ^ (αX * βX + 2 * βX / m - 1 / 2)) := by
  obtain ⟨C, hC, hLp⟩ := eLpNorm_sampleAutocovLag_sub_le hm hαX hβX hX hstat d hd
  obtain ⟨Cd, hCd, hd_ev⟩ := hd
  have h := isBigOProb_sup'_of_eLpNorm_card_le hm hβX
    (s := fun T ↦ (Finset.univ : Finset (Fin (d T + 1)))) (fun _ ↦ Finset.univ_nonempty) hCd
    (hd_ev.mono fun T hdT ↦ by
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]; linarith)
    hC (hLp.mono fun T hT j _ ↦ hT j)
  exact isBigOProb_mono h (Eventually.of_forall fun T ↦ le_of_eq (by congr 2; ring))

end StationaryArray

/-! ### Section 3: Sample Autocorrelation Linearization -/

private lemma ratio_sub_linearization_eq {a b a₀ b₀ : ℝ} (hb₀ : b₀ ≠ 0) (hb : b ≠ 0) :
    a / b - a₀ / b₀ - (-(a₀ / b₀ ^ 2) * (b - b₀) + (1 / b₀) * (a - a₀)) =
      -((a - a₀) * (b - b₀)) / (b₀ * b) + a₀ * (b - b₀) ^ 2 / (b₀ ^ 2 * b) := by
  field_simp [hb₀, hb]; ring

private lemma isBigOProb_of_high_prob_le {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : ∀ T, Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    {X Y : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} {E_good : ∀ T, Set (Ω T)}
    (hY : IsBigOProb P Y r) (hE_nm : ∀ T, NullMeasurableSet (E_good T) (P T))
    (hE_prob : Tendsto (fun T ↦ (P T).real (E_good T)) atTop (𝓝 1))
    (hle : ∀ᶠ T in atTop, ∀ ω ∈ E_good T, |X T ω| ≤ |Y T ω|) : IsBigOProb P X r := by
  rw [isBigOProb_iff] at hY ⊢; intro ε hε
  obtain ⟨C, hC, hEvY⟩ := hY (ε / 2) (half_pos hε)
  have hEvE : ∀ᶠ T in atTop, 1 - ε / 2 ≤ (P T).real (E_good T) :=
    hE_prob.eventually (Ici_mem_nhds (by linarith : 1 - ε / 2 < 1))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEvY, hEvE, hle] with T hTY hTE hXY
  have hsub : {ω | C * |r T| < |X T ω|} ⊆ (E_good T)ᶜ ∪ {ω | C * |r T| < |Y T ω|} :=
    fun ω hω ↦ (em (ω ∈ E_good T)).elim (fun hEω ↦ Or.inr (hω.trans_le (hXY ω hEω))) Or.inl
  have hEc_le : P T (E_good T)ᶜ ≤ ENNReal.ofReal (ε / 2) := by
    have hreal : (P T).real (E_good T)ᶜ ≤ ε / 2 := by
      rw [probReal_compl_eq_one_sub₀ (hE_nm T)]; linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P T) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  exact (((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add hEc_le hTY)).trans_eq
    ((ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le).symm.trans
      (congrArg ENNReal.ofReal (add_halves ε)))

private lemma tendsto_probReal_le_of_isBigOProb_rpow_neg {Ω : ℕ → Type*}
    [∀ T, MeasurableSpace (Ω T)] {P : ∀ T, Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    {X : ∀ T, Ω T → ℝ} {γ δ : ℝ} (hγ : γ < 0) (hδ : 0 < δ)
    (hX : IsBigOProb P X (fun T ↦ (T : ℝ) ^ γ)) (hXm : ∀ T, Measurable (X T)) :
    Tendsto (fun T ↦ (P T).real {ω | |X T ω| ≤ δ}) atTop (𝓝 1) := by
  have hlim : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ γ) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < -γ)).comp tendsto_natCast_atTop_atTop).congr
      fun T ↦ by simp
  have ho : IsLittleOProb P X (fun _ ↦ 1) :=
    isLittleOProb_of_isBigOProb_mul_tendsto_zero (by simpa only [mul_one] using hX) hlim
  have h0 : Tendsto (fun T ↦ 1 - (P T).real {ω | δ * |(1 : ℝ)| < |X T ω|}) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (isLittleOProb_iff_measureReal.mp ho δ hδ)
  rw [sub_zero] at h0
  refine h0.congr fun T ↦ ?_
  have hcompl : {ω | δ * |(1 : ℝ)| < |X T ω|} = {ω | |X T ω| ≤ δ}ᶜ := by
    ext ω; simp [abs_one, mul_one, not_le]
  have hnull : NullMeasurableSet {ω | |X T ω| ≤ δ} (P T) :=
    (hXm T).aemeasurable.norm.nullMeasurableSet_preimage measurableSet_Iic
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull]; ring

private lemma isBigOProb_sqrt_mul_mul {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : ∀ T, Measure (Ω T)} {X Y : ∀ T, Ω T → ℝ} {γ : ℝ}
    (hX : IsBigOProb P X (fun T ↦ (T : ℝ) ^ γ)) (hY : IsBigOProb P Y (fun T ↦ (T : ℝ) ^ γ)) :
    IsBigOProb P (fun T ω ↦ Real.sqrt (T : ℝ) * (X T ω * Y T ω))
      (fun T ↦ (T : ℝ) ^ (2 * γ + 1 / 2)) := by
  have hsqrt : IsBigOProb P (fun (T : ℕ) _ ↦ Real.sqrt (T : ℝ)) (fun T ↦ Real.sqrt (T : ℝ)) :=
    isBigOProb_of_const_bound one_pos (Eventually.of_forall fun _ _ ↦ by simp)
  refine isBigOProb_mono (isBigOProb_mul hsqrt (isBigOProb_mul hX hY))
    ((eventually_ge_atTop 1).mono fun T hT1 ↦ ?_)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.rpow_nonneg hT_pos.le _))),
    abs_of_pos (Real.rpow_pos_of_pos hT_pos _), Real.sqrt_eq_rpow,
    ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
  exact le_of_eq (by congr 1; ring)

private lemma sup'_nonneg_of_abs {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    0 ≤ s.sup' hs fun j ↦ |f j| :=
  let ⟨j, hj⟩ := hs; (abs_nonneg (f j)).trans (Finset.le_sup' (f := fun k ↦ |f k|) hj)

private lemma autocorr_pointwise_le {c Cσ sqT σ0 σj σh0 σhj S0 Sj M B : ℝ}
    (hc : 0 < c) (hCσ : 0 ≤ Cσ) (hsqT : 0 ≤ sqT) (hM_nn : 0 ≤ M) (hM_le : M ≤ c / 2)
    (hσ0 : c ≤ σ0) (hσj : |σj| ≤ Cσ) (hd0 : |σh0 - σ0| ≤ M) (hdj : |σhj - σj| ≤ M)
    (hB0 : |sqT * (σh0 - σ0) - S0| ≤ B) (hBj : |sqT * (σhj - σj) - Sj| ≤ B) :
    |sqT * (σhj / σh0 - σj / σ0) - (-(σj / σ0 ^ 2) * S0 + (1 / σ0) * Sj)| ≤
      (Cσ / c ^ 2 + 1 / c) * B + (2 / c ^ 2 + 2 * Cσ / c ^ 3) * (sqT * (M * M)) := by
  have hσ0_pos : 0 < σ0 := hc.trans_le hσ0
  have hσh0_ge : c / 2 ≤ σh0 := by linarith [(abs_sub_le_iff.mp hd0).2]
  have hσh0_pos : 0 < σh0 := by linarith
  rw [show sqT * (σhj / σh0 - σj / σ0) - (-(σj / σ0 ^ 2) * S0 + (1 / σ0) * Sj) =
      (-(σj / σ0 ^ 2) * (sqT * (σh0 - σ0) - S0) + (1 / σ0) * (sqT * (σhj - σj) - Sj)) +
      sqT * (-((σhj - σj) * (σh0 - σ0)) / (σ0 * σh0) + σj * (σh0 - σ0) ^ 2 / (σ0 ^ 2 * σh0)) by
    rw [← ratio_sub_linearization_eq hσ0_pos.ne' hσh0_pos.ne']; ring]
  have hlin_b : |-(σj / σ0 ^ 2) * (sqT * (σh0 - σ0) - S0) +
      (1 / σ0) * (sqT * (σhj - σj) - Sj)| ≤ (Cσ / c ^ 2 + 1 / c) * B := by
    have h1 : |σj / σ0 ^ 2| ≤ Cσ / c ^ 2 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hσ0_pos)]
      exact (div_le_div_of_nonneg_right hσj (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left hCσ (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hσ0 2))
    have h2 : |1 / σ0| ≤ 1 / c := by
      rw [abs_of_pos (one_div_pos.mpr hσ0_pos)]; exact one_div_le_one_div_of_le hc hσ0
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_neg, abs_mul]
    linarith [mul_le_mul h1 hB0 (abs_nonneg _) (by positivity),
      mul_le_mul h2 hBj (abs_nonneg _) (by positivity)]
  have hrem_b : |sqT * (-((σhj - σj) * (σh0 - σ0)) / (σ0 * σh0) +
      σj * (σh0 - σ0) ^ 2 / (σ0 ^ 2 * σh0))| ≤ (2 / c ^ 2 + 2 * Cσ / c ^ 3) * (sqT * (M * M)) := by
    rw [abs_mul, abs_of_nonneg hsqT]
    have h1 : |-((σhj - σj) * (σh0 - σ0)) / (σ0 * σh0)| ≤ (2 / c ^ 2) * (M * M) := by
      rw [abs_div, abs_neg, abs_mul, abs_of_pos (mul_pos hσ0_pos hσh0_pos)]
      exact ((div_le_div_of_nonneg_right (mul_le_mul hdj hd0 (abs_nonneg _) hM_nn)
        (by positivity)).trans (div_le_div_of_nonneg_left (mul_self_nonneg _) (by positivity)
          (by nlinarith : c ^ 2 / 2 ≤ σ0 * σh0))).trans_eq (by field_simp [hc.ne'])
    have h2 : |σj * (σh0 - σ0) ^ 2 / (σ0 ^ 2 * σh0)| ≤ (2 * Cσ / c ^ 3) * (M * M) := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (mul_pos (sq_pos_of_pos hσ0_pos) hσh0_pos)]
      have hnum : |σj| * |σh0 - σ0| ^ 2 ≤ Cσ * (M * M) := by
        rw [← sq]; exact mul_le_mul hσj (pow_le_pow_left₀ (abs_nonneg _) hd0 2) (sq_nonneg _) hCσ
      have hden : c ^ 3 / 2 ≤ σ0 ^ 2 * σh0 := by
        have := mul_le_mul (pow_le_pow_left₀ hc.le hσ0 2) hσh0_ge (by positivity) (sq_nonneg _)
        linarith
      exact ((div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hCσ (mul_self_nonneg _)) (by positivity)
          hden)).trans_eq (by field_simp [hc.ne'])
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) hsqT).trans_eq
      (by ring)
  exact (abs_add_le _ _).trans (add_le_add hlin_b hrem_b)

/-- Uniform $O_p(T^{2 \alpha_X \beta_X + 4 \beta_X / m - 1/2})$ linearization bound for sample
autocorrelations (`Arxiv.tex:1674-1690`). -/
theorem isBigOProb_sup'_sampleAutocorr_root_sub_lin
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m αX βX αs αl c : ℝ}
    (hm : 8 ≤ m) (hαX : 2 < αX) (hβX : 0 ≤ βX)
    (hcond : GaussianApproxExponentCond m αX βX βX αs αl) (hc : 0 < c)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)))
    (hσ0 : ∀ᶠ T in atTop,
      c ≤ autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) 0)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℐ : ℕ → Finset ℕ) (hℐ_mem : ∀ T, ∀ j ∈ ℐ T, 1 ≤ j ∧ j ≤ d T)
    (hℐ_ne : ∀ T, (ℐ T).Nonempty) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ (ℐ T).sup' (hℐ_ne T) fun j ↦
        |Real.sqrt (T : ℝ) * (sampleAutocorrLag (fun i ↦ causalProcess (g T i) i ω) T j -
              autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) (j : ℤ) /
              autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) 0) -
          (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            causalProcess (quadraticCombFunctional (g T) (μ T) (d T)
              (autocorrLinWeight (d T) (fun k ↦ autocovariance
                (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)) j) i) i ω|)
      (fun T ↦ (T : ℝ) ^ (2 * αX * βX + 4 * βX / m - 1 / 2)) := by
  obtain ⟨_, _, _, hg_meas, _, hmean_all, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := autocovariance_decay_of_shortRangeDependent hX hstat
  let M : ∀ _T : ℕ, (ℤ → E) → ℝ := fun (T : ℕ) ω ↦ Finset.univ.sup' Finset.univ_nonempty
    fun j : Fin (d T + 1) ↦ |empCov g T ω j.1 - popCov μ g T j.1|
  have hM_O := isBigOProb_sup'_sampleAutocovLag_sub hm hαX hβX hX hstat d hd
  have hM_meas : ∀ T, Measurable (M T) := fun T ↦ measurable_sup'_abs Finset.univ_nonempty
    fun j _ ↦ (measurable_sampleAutocovLag (fun i ↦ hg_meas T i ()) T j.1).sub measurable_const
  let H : ℕ → Finset ℕ := fun T ↦ insert 0 (ℐ T)
  have hH_le : ∀ T, ∀ j ∈ H T, j ≤ d T := fun T j hj ↦
    (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ Nat.zero_le _) fun hj' ↦ (hℐ_mem T j hj').2
  have hH_ne : ∀ T, (H T).Nonempty := fun T ↦ Finset.insert_nonempty 0 (ℐ T)
  let B : ∀ _T : ℕ, (ℤ → E) → ℝ := fun (T : ℕ) ω ↦ (H T).sup' (hH_ne T) fun j ↦
    |truncDiff μ g T ω j|
  have hB_O := isBigOProb_sup'_sampleAutocov_root_sub_sum hm hαX hβX hX hstat d hd H hH_le hH_ne
  have hexp_neg : αX * βX + 2 * βX / m - 1 / 2 < 0 := by
    have h16 := hcond.sixteen_sum_lt_one; have hdiv : 0 ≤ βX / m := div_nonneg hβX (by linarith)
    have hprod : 0 ≤ αX * βX := mul_nonneg (by linarith) hβX; rw [mul_div_assoc] at h16 ⊢; linarith
  let r : ℕ → ℝ := fun T ↦ (T : ℝ) ^ (2 * αX * βX + 4 * βX / m - 1 / 2)
  have hB_rate : IsBigOProb (fun T ↦ Measure.infinitePi (μ T)) B r :=
    isBigOProb_mono hB_O ((eventually_ge_atTop 1).mono fun T hT1 ↦ by
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      rw [abs_of_pos (Real.rpow_pos_of_pos hT_pos _), abs_of_pos (Real.rpow_pos_of_pos hT_pos _)]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT1) ?_
      have hdiv : 0 ≤ βX / m := div_nonneg hβX (by linarith)
      have hmul : 2 * βX ≤ αX * βX := mul_le_mul_of_nonneg_right hαX.le hβX
      rw [mul_div_assoc, mul_div_assoc]; linarith)
  have hM2_rate : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) * (M T ω * M T ω)) r :=
    isBigOProb_mono (isBigOProb_sqrt_mul_mul hM_O hM_O)
      (Eventually.of_forall fun _ ↦ le_of_eq (by congr 2; ring))
  set K₁ : ℝ := Cσ / c ^ 2 + 1 / c; set K₂ : ℝ := 2 / c ^ 2 + 2 * Cσ / c ^ 3
  refine isBigOProb_of_high_prob_le (E_good := fun T ↦ {ω | |M T ω| ≤ c / 2})
    (isBigOProb_add (isBigOProb_const_mul K₁ hB_rate) (isBigOProb_const_mul K₂ hM2_rate))
    (fun T ↦ ((hM_meas T).norm measurableSet_Iic).nullMeasurableSet)
    (tendsto_probReal_le_of_isBigOProb_rpow_neg hexp_neg (half_pos hc) hM_O hM_meas) ?_
  filter_upwards [hσ_ev, hσ0] with T hσT hσ0T ω hMω
  have hM_nn : 0 ≤ M T ω := sup'_nonneg_of_abs Finset.univ_nonempty _
  have hB_nn : 0 ≤ B T ω := sup'_nonneg_of_abs (hH_ne T) _
  have hM_le : M T ω ≤ c / 2 := by have h := hMω; rwa [abs_of_nonneg hM_nn] at h
  rw [abs_of_nonneg (sup'_nonneg_of_abs (hℐ_ne T) _),
    abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) hB_nn)
      (mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _))))]
  refine Finset.sup'_le (hℐ_ne T) _ fun j hj ↦ ?_
  have hj_le : j ≤ d T := (hℐ_mem T j hj).2
  set S0 : ℝ := (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
    (causalProcess (g T i) i ω * causalProcess (g T (i - (0 : ℤ))) (i - (0 : ℤ)) ω -
      popCov μ g T 0)
  set Sj : ℝ := (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
    (causalProcess (g T i) i ω * causalProcess (g T (i - (j : ℤ))) (i - (j : ℤ)) ω -
      popCov μ g T j)
  have hZsum : (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
      causalProcess (quadraticCombFunctional (g T) (μ T) (d T)
        (autocorrLinWeight (d T) (popCov μ g T) j) i) i ω =
      -(popCov μ g T j / (popCov μ g T 0) ^ 2) * S0 + (1 / popCov μ g T 0) * Sj := by
    have hpt : ∀ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        causalProcess (quadraticCombFunctional (g T) (μ T) (d T)
          (autocorrLinWeight (d T) (popCov μ g T) j) i) i ω =
        -(popCov μ g T j / (popCov μ g T 0) ^ 2) * (causalProcess (g T i) i ω *
            causalProcess (g T (i - (0 : ℤ))) (i - (0 : ℤ)) ω - popCov μ g T 0) +
          (1 / popCov μ g T 0) * (causalProcess (g T i) i ω *
            causalProcess (g T (i - (j : ℤ))) (i - (j : ℤ)) ω - popCov μ g T j) := fun i _ ↦ by
      rw [causalProcess_quadraticCombFunctional_autocorrLinWeight hj_le (popCov μ g T) (hstat T)
        (hmean_all T 0 ()) i ω]; simp only [Nat.cast_zero, sub_zero, sq, popCov]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [S0, Sj]; ring
  rw [sampleAutocorrLag_apply, hZsum]
  exact autocorr_pointwise_le hc hCσ (Real.sqrt_nonneg _) hM_nn hM_le hσ0T
    (abs_and_mul_le_of_decay (by linarith) (hσT j)).1
    (Finset.le_sup' (f := fun l : Fin (d T + 1) ↦ |empCov g T ω l.1 - popCov μ g T l.1|)
      (Finset.mem_univ (0 : Fin (d T + 1))))
    (Finset.le_sup' (f := fun l : Fin (d T + 1) ↦ |empCov g T ω l.1 - popCov μ g T l.1|)
      (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj_le⟩ : Fin (d T + 1))))
    (Finset.le_sup' (f := fun l ↦ |truncDiff μ g T ω l|) (Finset.mem_insert_self 0 _))
    (Finset.le_sup' (f := fun l ↦ |truncDiff μ g T ω l|) (Finset.mem_insert_of_mem hj))

/-! ### Section 4: Sample Yule–Walker Matrix, Pseudoinverse, and AR($p$) Linearization Bounds -/

private lemma yw_pert_of_opNorm_le {p : ℕ} {σ σh : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (heig : ∀ i : Fin p, c ≤ (isHermitian_toeplitzCovMatrix p σ).eigenvalues i)
    (hE : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (toeplitzCovMatrix p σh - toeplitzCovMatrix p σ)‖ ≤
      c / 2) :
    let covM := toeplitzCovMatrix p σ
    let covH := toeplitzCovMatrix p σh
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) covM⁻¹‖ ≤ c⁻¹ ∧
    matrixMoorePenrose covH = covH⁻¹ ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixMoorePenrose covH - covM⁻¹)‖ ≤
      2 * c⁻¹ ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (covH - covM)‖ ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (matrixMoorePenrose covH - covM⁻¹ + covM⁻¹ * (covH - covM) * covM⁻¹)‖ ≤
      2 * c⁻¹ ^ 3 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (covH - covM)‖ ^ 2 := by
  have hinv := posDef_isUnit_opNorm_inv_le_of_coercive (isHermitian_toeplitzCovMatrix p σ) hc
    (inner_toEuclideanCLM_ge_of_eigenvalues_ge (isHermitian_toeplitzCovMatrix p σ) heig)
  have hpert := isUnit_and_opNorm_inv_perturbation_le hinv.2.1
    ((mul_le_mul hinv.2.2 hE (norm_nonneg _) (inv_nonneg.mpr hc.le)).trans_eq
      (by field_simp [hc.ne']))
  refine ⟨hinv.2.2, hpert.2.1, ?_, ?_⟩
  · rw [hpert.2.1]
    exact hpert.2.2.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hinv.2.2 2) zero_le_two)
      (norm_nonneg _))
  · rw [hpert.2.1]
    exact hpert.2.2.2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hinv.2.2 3) zero_le_two)
      (sq_nonneg _))

private lemma measurable_opNorm_toeplitzCovMatrix_sub {g : ℤ → (ℕ → E) → ℝ}
    (hg : ∀ i, Measurable (g i)) (T p : ℕ) (σ : ℕ → ℝ) :
    Measurable (fun ω : ℤ → E ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (toeplitzCovMatrix p (sampleAutocovLag (fun i ↦ causalProcess (g i) i ω) T) -
        toeplitzCovMatrix p σ)‖) := by
  have hcont : Continuous (fun v : Fin p → ℝ ↦
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun j k : Fin p ↦
        v ⟨Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)), by omega⟩)‖) :=
    (Matrix.continuous_toEuclideanCLM.comp
      (continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _)).norm
  have hvec : Measurable (fun ω : ℤ → E ↦ fun l : Fin p ↦
      sampleAutocovLag (fun i ↦ causalProcess (g i) i ω) T l.1 - σ l.1) :=
    Measurable.of_eval fun l ↦ (measurable_sampleAutocovLag hg T l.1).sub measurable_const
  convert hcont.measurable.comp hvec using 1
  ext ω; dsimp only [Function.comp_def]; congr 2; ext j k
  simp only [Matrix.sub_apply, toeplitzCovMatrix_apply, Matrix.of_apply]

private lemma measurable_norm_lagCovVec_sub {g : ℤ → (ℕ → E) → ℝ}
    (hg : ∀ i, Measurable (g i)) (T p : ℕ) (σ : ℕ → ℝ) :
    Measurable (fun ω : ℤ → E ↦ ‖WithLp.toLp 2
      (lagCovVec p (sampleAutocovLag (fun i ↦ causalProcess (g i) i ω) T) - lagCovVec p σ)‖) := by
  have heq : (fun ω : ℤ → E ↦ ‖WithLp.toLp 2
        (lagCovVec p (sampleAutocovLag (fun i ↦ causalProcess (g i) i ω) T) - lagCovVec p σ)‖) =
      fun ω ↦ Real.sqrt (∑ j : Fin p,
        (sampleAutocovLag (fun i ↦ causalProcess (g i) i ω) T (j.1 + 1) - σ (j.1 + 1)) ^ 2) := by
    ext ω; rw [EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Pi.sub_apply, lagCovVec_apply, Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact (Finset.measurable_sum _ fun j _ ↦
    ((measurable_sampleAutocovLag hg T (j.1 + 1)).sub measurable_const).pow_const 2).sqrt

section YuleWalkerArray

variable {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
  {g : ℕ → ℤ → (ℕ → E) → ℝ}

/-- Operator-norm deviation `‖toEuclideanCLM (Σ̂_T - Σ_T)‖ = O_p(T^{-1/2})`
(`\eqref{eq.diff_Covariance_Matrix}`, `Arxiv.tex:1725-1727`). -/
theorem isBigOProb_opNorm_toeplitzCovMatrix_sub {m α : ℝ} (hm : 8 ≤ m) (hα : 2 < α)
    (hX : IsShortRangeDependentScalar μ g m α)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)))
    (p : ℕ → ℕ) (hp_bdd : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (toeplitzCovMatrix (p T) (sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T) -
          toeplitzCovMatrix (p T) (fun k ↦ autocovariance (fun i ↦ causalProcess (g T i) i)
            (Measure.infinitePi (μ T)) (k : ℤ)))‖)
      (fun T ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨Cp, hCp, hp_ev⟩ := hp_bdd
  have hM := isBigOProb_sup'_sampleAutocovLag_sub hm hα le_rfl hX hstat p
    ⟨Cp, hCp, hp_ev.mono fun T hT ↦ by simpa only [Real.rpow_zero, mul_one] using hT⟩
  simp only [mul_zero, zero_div, add_zero, zero_sub] at hM
  refine isBigOProb_of_le_eventually (isBigOProb_const_mul (2 * (Cp + 1)) hM)
    (hp_ev.mono fun T hpT ↦ Eventually.of_forall fun ω ↦ ?_)
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun j : Fin (p T + 1) ↦ |empCov g T ω j.1 - popCov μ g T j.1|
  have hM_nn : 0 ≤ M := sup'_nonneg_of_abs Finset.univ_nonempty _
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (by linarith) hM_nn),
    ← toeplitzCovMatrix_sub]
  refine (opNorm_toEuclideanCLM_toeplitzCovMatrix_le (p T)
    (fun k ↦ empCov g T ω k - popCov μ g T k)).trans ?_
  have hsum : ∑ l : Fin (p T), |empCov g T ω l.1 - popCov μ g T l.1| ≤ (p T : ℝ) * M := by
    calc ∑ l : Fin (p T), |empCov g T ω l.1 - popCov μ g T l.1|
        ≤ ∑ _l : Fin (p T), M := Finset.sum_le_sum fun l _ ↦
          Finset.le_sup' (f := fun j : Fin (p T + 1) ↦ |empCov g T ω j.1 - popCov μ g T j.1|)
            (Finset.mem_univ (⟨l.1, Nat.lt_succ_of_lt l.isLt⟩ : Fin (p T + 1)))
      _ = (p T : ℝ) * M := by simp
  nlinarith

/-- Euclidean-norm deviation `‖γ̂_T - γ_T‖₂ = O_p(T^{-1/2})`
(`\eqref{eq.diff_Covariance_Matrix}`, `Arxiv.tex:1728`). -/
theorem isBigOProb_norm_lagCovVec_sub {m α : ℝ} (hm : 8 ≤ m) (hα : 2 < α)
    (hX : IsShortRangeDependentScalar μ g m α)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)))
    (p : ℕ → ℕ) (hp_bdd : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ ‖WithLp.toLp 2
        (lagCovVec (p T) (sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T) -
          lagCovVec (p T) (fun k ↦ autocovariance (fun i ↦ causalProcess (g T i) i)
            (Measure.infinitePi (μ T)) (k : ℤ)))‖)
      (fun T ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨Cp, hCp, hp_ev⟩ := hp_bdd
  have hM := isBigOProb_sup'_sampleAutocovLag_sub hm hα le_rfl hX hstat p
    ⟨Cp, hCp, hp_ev.mono fun T hT ↦ by simpa only [Real.rpow_zero, mul_one] using hT⟩
  simp only [mul_zero, zero_div, add_zero, zero_sub] at hM
  refine isBigOProb_of_le_eventually (isBigOProb_const_mul (Real.sqrt (Cp + 1)) hM)
    (hp_ev.mono fun T hpT ↦ Eventually.of_forall fun ω ↦ ?_)
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun j : Fin (p T + 1) ↦ |empCov g T ω j.1 - popCov μ g T j.1|
  have hM_nn : 0 ≤ M := sup'_nonneg_of_abs Finset.univ_nonempty _
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM_nn),
    ← lagCovVec_sub]
  exact (norm_toLp_lagCovVec_le hM_nn (p := p T) (σ := fun k ↦ empCov g T ω k - popCov μ g T k)
    (fun k hk ↦ Finset.le_sup' (f := fun j : Fin (p T + 1) ↦ |empCov g T ω j.1 - popCov μ g T j.1|)
      (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (p T + 1))))).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hM_nn)

/-- Operator-norm deviation `‖toEuclideanCLM (Σ̂_T† - Σ_T⁻¹)‖ = O_p(T^{-1/2})`
(`\eqref{eq.diff_Covariance_Inverse}`, `Arxiv.tex:1737`). -/
theorem isBigOProb_opNorm_matrixMoorePenrose_sub_inv {m α c : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hc : 0 < c) (hX : IsShortRangeDependentScalar μ g m α)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)))
    (p : ℕ → ℕ) (hp_bdd : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp)
    (heig : ∀ᶠ T in atTop, ∀ i : Fin (p T), c ≤ (isHermitian_toeplitzCovMatrix (p T)
      (fun k ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (k : ℤ))).eigenvalues i) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (matrixMoorePenrose (toeplitzCovMatrix (p T)
            (sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T)) -
          (toeplitzCovMatrix (p T) (fun k ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
            (Measure.infinitePi (μ T)) (k : ℤ)))⁻¹)‖)
      (fun T ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨_, _, _, hg_meas, _, _, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  let Eop : ∀ _T : ℕ, (ℤ → E) → ℝ := fun (T : ℕ) ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
    (toeplitzCovMatrix (p T) (empCov g T ω) - toeplitzCovMatrix (p T) (popCov μ g T))‖
  have hEop_O := isBigOProb_opNorm_toeplitzCovMatrix_sub hm hα hX hstat p hp_bdd
  have hEop_meas : ∀ T, Measurable (Eop T) := fun T ↦
    measurable_opNorm_toeplitzCovMatrix_sub (fun i ↦ hg_meas T i ()) T (p T) (popCov μ g T)
  refine isBigOProb_of_high_prob_le (E_good := fun T ↦ {ω | |Eop T ω| ≤ c / 2})
    (isBigOProb_const_mul (2 * c⁻¹ ^ 2) hEop_O)
    (fun T ↦ ((hEop_meas T).norm measurableSet_Iic).nullMeasurableSet)
    (tendsto_probReal_le_of_isBigOProb_rpow_neg (by norm_num : -(1 / 2 : ℝ) < 0)
      (half_pos hc) hEop_O hEop_meas) ?_
  filter_upwards [heig] with T heigT ω hω
  have hE_le : Eop T ω ≤ c / 2 := by
    have h1 : |Eop T ω| ≤ c / 2 := hω; rwa [abs_of_nonneg (norm_nonneg _)] at h1
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  exact (yw_pert_of_opNorm_le hc heigT hE_le).2.2.1

/-- Uniform $O_p(T^{-1/2})$ Euclidean perturbation bound on the sample AR($p$) linearization
columns `max_k ‖b̂_k - b_k‖₂` (`\eqref{eq.delta_beta}`, `Arxiv.tex:2007-2019`). -/
theorem isBigOProb_sup'_norm_arLinearizationCol_sub {m α c : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hc : 0 < c) (hX : IsShortRangeDependentScalar μ g m α)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)))
    (p : ℕ → ℕ) (hp_bdd : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp)
    (heig : ∀ᶠ T in atTop, ∀ i : Fin (p T), c ≤ (isHermitian_toeplitzCovMatrix (p T)
      (fun k ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (k : ℤ))).eigenvalues i) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun k : Fin (p T + 1) ↦
        ‖WithLp.toLp 2 (arLinearizationCol (p T)
            (matrixMoorePenrose (toeplitzCovMatrix (p T)
              (sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T)))
            (lagCovVec (p T) (sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T)) k -
          arLinearizationCol (p T) (toeplitzCovMatrix (p T) (fun l ↦ autocovariance
              (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (l : ℤ)))⁻¹
            (lagCovVec (p T) (fun l ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
              (Measure.infinitePi (μ T)) (l : ℤ))) k)‖)
      (fun T ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨_, _, _, hg_meas, _, _, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := autocovariance_decay_of_shortRangeDependent hX hstat
  obtain ⟨Cp, hCp, hp_ev⟩ := hp_bdd
  let Eop : ∀ _T : ℕ, (ℤ → E) → ℝ := fun (T : ℕ) ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
    (toeplitzCovMatrix (p T) (empCov g T ω) - toeplitzCovMatrix (p T) (popCov μ g T))‖
  let Dγ : ∀ _T : ℕ, (ℤ → E) → ℝ := fun (T : ℕ) ω ↦
    ‖WithLp.toLp 2 (lagCovVec (p T) (empCov g T ω) - lagCovVec (p T) (popCov μ g T))‖
  have hEop_meas : ∀ T, Measurable (Eop T) := fun T ↦
    measurable_opNorm_toeplitzCovMatrix_sub (fun i ↦ hg_meas T i ()) T (p T) (popCov μ g T)
  have hDγ_meas : ∀ T, Measurable (Dγ T) := fun T ↦
    measurable_norm_lagCovVec_sub (fun i ↦ hg_meas T i ()) T (p T) (popCov μ g T)
  let S : ∀ _T : ℕ, (ℤ → E) → ℝ := fun (T : ℕ) ω ↦ Eop T ω + Dγ T ω
  have hS_O := isBigOProb_add
    (isBigOProb_opNorm_toeplitzCovMatrix_sub hm hα hX hstat p ⟨Cp, hCp, hp_ev⟩)
    (isBigOProb_norm_lagCovVec_sub hm hα hX hstat p ⟨Cp, hCp, hp_ev⟩)
  have hS_meas : ∀ T, Measurable (S T) := fun T ↦ (hEop_meas T).add (hDγ_meas T)
  set G : ℝ := Real.sqrt Cp * Cσ
  set K : ℝ := 2 * c⁻¹ ^ 2 + 2 * (6 * c⁻¹ ^ 3 * G + 8 * c⁻¹ ^ 2)
  refine isBigOProb_of_high_prob_le (E_good := fun T ↦ {ω | |S T ω| ≤ c / 2})
    (isBigOProb_const_mul K hS_O)
    (fun T ↦ ((hS_meas T).norm measurableSet_Iic).nullMeasurableSet)
    (tendsto_probReal_le_of_isBigOProb_rpow_neg (by norm_num : -(1 / 2 : ℝ) < 0)
      (half_pos hc) hS_O hS_meas) ?_
  filter_upwards [heig, hσ_ev, hp_ev] with T heigT hσT hpT ω hω
  have hS_le : S T ω ≤ c / 2 := by
    have h1 : |S T ω| ≤ c / 2 := hω
    rwa [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
  have hE_le : Eop T ω ≤ c / 2 := (le_add_of_nonneg_right (norm_nonneg _)).trans hS_le
  obtain ⟨hm0_le, _, hdM_le1, _⟩ := yw_pert_of_opNorm_le hc heigT hE_le
  have hγ_le : ‖WithLp.toLp 2 (lagCovVec (p T) (popCov μ g T))‖ ≤ G :=
    (norm_toLp_lagCovVec_le hCσ fun k _ ↦ (abs_and_mul_le_of_decay (by linarith) (hσT k)).1).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpT) hCσ)
  set dM := ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
    (matrixMoorePenrose (toeplitzCovMatrix (p T) (empCov g T ω)) -
      (toeplitzCovMatrix (p T) (popCov μ g T))⁻¹)‖
  have hdM_le_c : dM ≤ c⁻¹ := hdM_le1.trans
    ((mul_le_mul_of_nonneg_left hE_le (by positivity)).trans_eq (by field_simp [hc.ne']))
  set bh := arLinearizationCol (p T) (matrixMoorePenrose (toeplitzCovMatrix (p T) (empCov g T ω)))
    (lagCovVec (p T) (empCov g T ω))
  set bp := arLinearizationCol (p T) (toeplitzCovMatrix (p T) (popCov μ g T))⁻¹
    (lagCovVec (p T) (popCov μ g T))
  rw [abs_of_nonneg ((norm_nonneg _).trans (Finset.le_sup'
        (f := fun k : Fin (p T + 1) ↦ ‖WithLp.toLp 2 (bh k - bp k)‖)
        (Finset.mem_univ (0 : Fin (p T + 1))))),
    abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
    (norm_arLinearizationCol_sub_le _ _ _ _ k).trans ?_
  set m0 : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (toeplitzCovMatrix (p T) (popCov μ g T))⁻¹‖
  set g0 : ℝ := ‖WithLp.toLp 2 (lagCovVec (p T) (popCov μ g T))‖
  have hpoly : (m0 + dM) ^ 2 * (g0 + Dγ T ω) - m0 ^ 2 * g0 ≤
      6 * c⁻¹ ^ 3 * G * Eop T ω + 4 * c⁻¹ ^ 2 * Dγ T ω := by
    rw [show (m0 + dM) ^ 2 * (g0 + Dγ T ω) - m0 ^ 2 * g0 =
        (2 * m0 + dM) * dM * g0 + (m0 + dM) ^ 2 * Dγ T ω by ring]
    have h1 : (2 * m0 + dM) * dM * g0 ≤ 6 * c⁻¹ ^ 3 * G * Eop T ω :=
      (mul_le_mul (mul_le_mul (by linarith : 2 * m0 + dM ≤ 3 * c⁻¹) hdM_le1
        (norm_nonneg _) (by positivity)) hγ_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : (m0 + dM) ^ 2 * Dγ T ω ≤ 4 * c⁻¹ ^ 2 * Dγ T ω :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (norm_nonneg _)
        (norm_nonneg _)) (by linarith : m0 + dM ≤ 2 * c⁻¹) 2) (norm_nonneg _)).trans_eq (by ring)
    linarith
  have ha := mul_le_mul_of_nonneg_right (show 2 * c⁻¹ ^ 2 + 12 * c⁻¹ ^ 3 * G ≤ K by
    dsimp only [K]; linarith [show (0 : ℝ) ≤ 16 * c⁻¹ ^ 2 by positivity])
    (show 0 ≤ Eop T ω from norm_nonneg _)
  have hb := mul_le_mul_of_nonneg_right (show 8 * c⁻¹ ^ 2 ≤ K by
    dsimp only [K]
    linarith [show (0 : ℝ) ≤ 2 * c⁻¹ ^ 2 + 12 * c⁻¹ ^ 3 * G + 8 * c⁻¹ ^ 2 by positivity])
    (show 0 ≤ Dγ T ω from norm_nonneg _)
  linarith

/-- Uniform $O_p(1)$ Euclidean-norm bound on the sample AR($p$) linearization columns
`max_k ‖b̂_k‖₂` (`Arxiv.tex:2026`). -/
theorem isBigOProb_sup'_norm_sample_arLinearizationCol {m α c : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hc : 0 < c) (hX : IsShortRangeDependentScalar μ g m α)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)))
    (p : ℕ → ℕ) (hp_bdd : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp)
    (heig : ∀ᶠ T in atTop, ∀ i : Fin (p T), c ≤ (isHermitian_toeplitzCovMatrix (p T)
      (fun k ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (k : ℤ))).eigenvalues i) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun k : Fin (p T + 1) ↦
        ‖WithLp.toLp 2 (arLinearizationCol (p T)
          (matrixMoorePenrose (toeplitzCovMatrix (p T)
            (sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T)))
          (lagCovVec (p T) (sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T)) k)‖)
      (fun _ ↦ 1) := by
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := autocovariance_decay_of_shortRangeDependent hX hstat
  obtain ⟨Cp, hCp, hp_ev⟩ := hp_bdd
  have hdiff1 := isBigOProb_mono (r₂ := fun _ ↦ 1)
    (isBigOProb_sup'_norm_arLinearizationCol_sub hm hα hc hX hstat p ⟨Cp, hCp, hp_ev⟩ heig)
    ((eventually_ge_atTop 1).mono fun T hT1 ↦ by
      rw [abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast hT1 : (0 : ℝ) < (T : ℝ)) _), abs_one]
      exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT1)
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _))
  set B₀ : ℝ := c⁻¹ + 2 * c⁻¹ ^ 2 * (Real.sqrt Cp * Cσ)
  have hconst : IsBigOProb (fun T ↦ Measure.infinitePi (μ T)) (fun _ _ ↦ B₀) (fun _ ↦ 1) :=
    isBigOProb_of_const_bound (C := B₀ + 1) (by positivity) (Eventually.of_forall fun _ _ ↦ by
      rw [abs_of_nonneg (by positivity), abs_one]; linarith)
  refine isBigOProb_of_le_eventually (isBigOProb_add hdiff1 hconst) ?_
  filter_upwards [heig, hσ_ev, hp_ev] with T heigT hσT hpT
  refine Eventually.of_forall fun ω ↦ ?_
  have hinv := (posDef_isUnit_opNorm_inv_le_of_coercive
    (isHermitian_toeplitzCovMatrix (p T) (popCov μ g T)) hc
    (inner_toEuclideanCLM_ge_of_eigenvalues_ge
      (isHermitian_toeplitzCovMatrix (p T) (popCov μ g T)) heigT)).2.2
  have hγ_le : ‖WithLp.toLp 2 (lagCovVec (p T) (popCov μ g T))‖ ≤ Real.sqrt Cp * Cσ :=
    (norm_toLp_lagCovVec_le hCσ fun k _ ↦ (abs_and_mul_le_of_decay (by linarith) (hσT k)).1).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpT) hCσ)
  set bh := arLinearizationCol (p T) (matrixMoorePenrose (toeplitzCovMatrix (p T) (empCov g T ω)))
    (lagCovVec (p T) (empCov g T ω))
  set bp := arLinearizationCol (p T) (toeplitzCovMatrix (p T) (popCov μ g T))⁻¹
    (lagCovVec (p T) (popCov μ g T))
  have hnn_d : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin (p T + 1) ↦ ‖WithLp.toLp 2 (bh k - bp k)‖ :=
    (norm_nonneg _).trans (Finset.le_sup'
      (f := fun k : Fin (p T + 1) ↦ ‖WithLp.toLp 2 (bh k - bp k)‖)
      (Finset.mem_univ (0 : Fin (p T + 1))))
  rw [abs_of_nonneg ((norm_nonneg _).trans (Finset.le_sup' (f := fun k : Fin (p T + 1) ↦
        ‖WithLp.toLp 2 (bh k)‖) (Finset.mem_univ (0 : Fin (p T + 1))))),
    abs_of_nonneg (add_nonneg hnn_d (by positivity))]
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  have htri : ‖WithLp.toLp 2 (bh k)‖ ≤ ‖WithLp.toLp 2 (bh k - bp k)‖ + ‖WithLp.toLp 2 (bp k)‖ := by
    have heq : WithLp.toLp 2 (bh k - bp k) + WithLp.toLp 2 (bp k) = WithLp.toLp 2 (bh k) := by
      rw [← WithLp.toLp_add, sub_add_cancel]
    exact heq ▸ norm_add_le _ _
  have hd_le := Finset.le_sup' (f := fun l : Fin (p T + 1) ↦ ‖WithLp.toLp 2 (bh l - bp l)‖)
    (Finset.mem_univ k)
  linarith [norm_arLinearizationCol_pop_le hc hinv hγ_le k]

/-- Uniform $O_p(T^{-1/2})$ AR($p$) coefficient linearization error bound
(`Arxiv.tex:1741-1758`). -/
theorem isBigOProb_sup'_sampleARCoeffs_root_sub_lin {m α c : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hc : 0 < c) (hX : IsShortRangeDependentScalar μ g m α)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)))
    (p : ℕ → ℕ) (hp_pos : ∀ T, 1 ≤ p T) (hp_bdd : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp)
    (heig : ∀ᶠ T in atTop, ∀ i : Fin (p T), c ≤ (isHermitian_toeplitzCovMatrix (p T)
      (fun k ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (k : ℤ))).eigenvalues i) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hp_pos T)))
          fun j : Fin (p T) ↦
            |Real.sqrt (T : ℝ) * (sampleARCoeffs (fun i ↦ causalProcess (g T i) i ω) T (p T) j -
                ((toeplitzCovMatrix (p T) (fun k ↦ autocovariance
                    (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)))⁻¹.mulVec
                  (lagCovVec (p T) (fun k ↦ autocovariance
                    (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)))) j) -
              (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
                causalProcess (quadraticCombFunctional (g T) (μ T) (p T)
                  (arLinWeight (p T) (fun k ↦ autocovariance
                    (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)) j) i)
                  i ω|)
      (fun T ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨_, _, _, hg_meas, _, hmean_all, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := autocovariance_decay_of_shortRangeDependent hX hstat
  obtain ⟨Cp, hCp, hp_ev⟩ := hp_bdd
  let Eop : ∀ _T : ℕ, (ℤ → E) → ℝ := fun (T : ℕ) ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
    (toeplitzCovMatrix (p T) (empCov g T ω) - toeplitzCovMatrix (p T) (popCov μ g T))‖
  let Dγ : ∀ _T : ℕ, (ℤ → E) → ℝ := fun (T : ℕ) ω ↦
    ‖WithLp.toLp 2 (lagCovVec (p T) (empCov g T ω) - lagCovVec (p T) (popCov μ g T))‖
  have hEop_O := isBigOProb_opNorm_toeplitzCovMatrix_sub hm hα hX hstat p ⟨Cp, hCp, hp_ev⟩
  have hDγ_O := isBigOProb_norm_lagCovVec_sub hm hα hX hstat p ⟨Cp, hCp, hp_ev⟩
  have hEop_meas : ∀ T, Measurable (Eop T) := fun T ↦
    measurable_opNorm_toeplitzCovMatrix_sub (fun i ↦ hg_meas T i ()) T (p T) (popCov μ g T)
  let H : ℕ → Finset ℕ := fun T ↦ Finset.range (p T + 1)
  have hH_ne : ∀ T, (H T).Nonempty := fun T ↦ ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let B : ∀ _T : ℕ, (ℤ → E) → ℝ := fun (T : ℕ) ω ↦ (H T).sup' (hH_ne T) fun k ↦
    |truncDiff μ g T ω k|
  have hB_O : IsBigOProb (fun T ↦ Measure.infinitePi (μ T)) B
      (fun T ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simpa only [mul_zero, zero_sub, zero_div, add_zero] using
      isBigOProb_sup'_sampleAutocov_root_sub_sum hm hα le_rfl hX hstat p
        ⟨Cp, hCp, hp_ev.mono fun T hT ↦ by simpa only [Real.rpow_zero, mul_one] using hT⟩ H
        (fun T j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hH_ne
  have hED_O := isBigOProb_mono (r₂ := fun T ↦ (T : ℝ) ^ (-(1 / 2 : ℝ)))
    (isBigOProb_sqrt_mul_mul hEop_O hDγ_O)
    (Eventually.of_forall fun _ ↦ le_of_eq (by congr 2; ring))
  have hE2_O := isBigOProb_mono (r₂ := fun T ↦ (T : ℝ) ^ (-(1 / 2 : ℝ)))
    (isBigOProb_sqrt_mul_mul hEop_O hEop_O)
    (Eventually.of_forall fun _ ↦ le_of_eq (by congr 2; ring))
  set G : ℝ := Real.sqrt Cp * Cσ; set K₁ : ℝ := 2 * c⁻¹ ^ 2
  set K₂ : ℝ := 2 * c⁻¹ ^ 3 * G; set K₃ : ℝ := (Cp + 1) * (c⁻¹ + 2 * c⁻¹ ^ 2 * G)
  refine isBigOProb_of_high_prob_le (E_good := fun T ↦ {ω | |Eop T ω| ≤ c / 2})
    (isBigOProb_add
      (isBigOProb_add (isBigOProb_const_mul K₁ hED_O) (isBigOProb_const_mul K₂ hE2_O))
      (isBigOProb_const_mul K₃ hB_O))
    (fun T ↦ ((hEop_meas T).norm measurableSet_Iic).nullMeasurableSet)
    (tendsto_probReal_le_of_isBigOProb_rpow_neg (by norm_num : -(1 / 2 : ℝ) < 0)
      (half_pos hc) hEop_O hEop_meas) ?_
  filter_upwards [heig, hσ_ev, hp_ev] with T heigT hσT hpT ω hω
  have hE_le : Eop T ω ≤ c / 2 := by
    have h1 : |Eop T ω| ≤ c / 2 := hω; rwa [abs_of_nonneg (norm_nonneg _)] at h1
  obtain ⟨hinv_le, _, hdM1, hdM2⟩ := yw_pert_of_opNorm_le hc heigT hE_le
  have hγ_le : ‖WithLp.toLp 2 (lagCovVec (p T) (popCov μ g T))‖ ≤ G :=
    (norm_toLp_lagCovVec_le hCσ fun k _ ↦ (abs_and_mul_le_of_decay (by linarith) (hσT k)).1).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpT) hCσ)
  set covMat := toeplitzCovMatrix (p T) (popCov μ g T)
  set covHat := toeplitzCovMatrix (p T) (empCov g T ω)
  set γT := lagCovVec (p T) (popCov μ g T)
  set γhT := lagCovVec (p T) (empCov g T ω)
  have hB_nn : 0 ≤ B T ω := sup'_nonneg_of_abs (hH_ne T) _
  have hne : (Finset.univ : Finset (Fin (p T))).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hp_pos T))
  have hY_nn : 0 ≤ (K₁ * (Real.sqrt (T : ℝ) * (Eop T ω * Dγ T ω)) +
      K₂ * (Real.sqrt (T : ℝ) * (Eop T ω * Eop T ω))) + K₃ * B T ω :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) (mul_nonneg (by positivity)
        (mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)))) (mul_nonneg (by positivity) hB_nn)
  rw [abs_of_nonneg (sup'_nonneg_of_abs hne _), abs_of_nonneg hY_nn]
  refine Finset.sup'_le hne _ fun j _ ↦ ?_
  let δ : ℕ → ℝ := fun k ↦ empCov g T ω k - popCov μ g T k
  let Ssum : ℕ → ℝ := fun k ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
    (causalProcess (g T i) i ω * causalProcess (g T (i - (k : ℤ))) (i - (k : ℤ)) ω -
      popCov μ g T k)
  have hlin_vec : covMat⁻¹.mulVec (γhT - γT) - (covMat⁻¹ * (covHat - covMat) * covMat⁻¹).mulVec γT =
      ∑ k : Fin (p T + 1), δ k.1 • arLinearizationCol (p T) covMat⁻¹ γT k := by
    rw [← lagCovVec_sub, ← toeplitzCovMatrix_sub]; exact arLinearization_eq_sum (hp_pos T) _ _ δ
  have hZ_sum : (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
      causalProcess (quadraticCombFunctional (g T) (μ T) (p T)
        (arLinWeight (p T) (popCov μ g T) j) i) i ω =
      ∑ k : Fin (p T + 1), arLinearizationCol (p T) covMat⁻¹ γT k j * Ssum k.1 := by
    simp_rw [causalProcess_quadraticCombFunctional_arLinWeight (p T) (popCov μ g T) j (hstat T)
      (hmean_all T 0 ()) _ ω]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]; dsimp only [Ssum]; ring
  have hrem_norm : ‖((matrixMoorePenrose covHat).mulVec γhT - covMat⁻¹.mulVec γT) -
      (covMat⁻¹.mulVec (γhT - γT) - (covMat⁻¹ * (covHat - covMat) * covMat⁻¹).mulVec γT)‖ ≤
      K₁ * (Eop T ω * Dγ T ω) + K₂ * (Eop T ω * Eop T ω) :=
    (norm_mulVec_sub_linearization_le _ _ _ γhT γT).trans (add_le_add
      ((mul_le_mul_of_nonneg_right hdM1 (norm_nonneg _)).trans_eq (mul_assoc _ _ _))
      ((mul_le_mul hdM2 hγ_le (norm_nonneg _) (by positivity)).trans_eq (by
        dsimp only [K₂]; rw [sq]; ring)))
  have hcoord_rem : |Real.sqrt (T : ℝ) * (((matrixMoorePenrose covHat).mulVec γhT -
      covMat⁻¹.mulVec γT) j - (∑ k : Fin (p T + 1), δ k.1 • arLinearizationCol (p T)
        covMat⁻¹ γT k) j)| ≤
      K₁ * (Real.sqrt (T : ℝ) * (Eop T ω * Dγ T ω)) +
        K₂ * (Real.sqrt (T : ℝ) * (Eop T ω * Eop T ω)) := by
    rw [← hlin_vec, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans hrem_norm)
      (Real.sqrt_nonneg _)).trans_eq (by ring)
  have htrunc : |Real.sqrt (T : ℝ) * (∑ k : Fin (p T + 1), δ k.1 • arLinearizationCol (p T)
        covMat⁻¹ γT k) j -
      ∑ k : Fin (p T + 1), arLinearizationCol (p T) covMat⁻¹ γT k j * Ssum k.1| ≤ K₃ * B T ω := by
    rw [show Real.sqrt (T : ℝ) * (∑ k : Fin (p T + 1), δ k.1 • arLinearizationCol (p T)
          covMat⁻¹ γT k) j -
        ∑ k : Fin (p T + 1), arLinearizationCol (p T) covMat⁻¹ γT k j * Ssum k.1 =
        ∑ k : Fin (p T + 1), arLinearizationCol (p T) covMat⁻¹ γT k j *
          (Real.sqrt (T : ℝ) * δ k.1 - Ssum k.1) by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k : Fin (p T + 1), (c⁻¹ + 2 * c⁻¹ ^ 2 * G) * B T ω := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (abs_arLinCol_apply_le hc hinv_le hγ_le k j)
            (Finset.le_sup' (f := fun l ↦ |truncDiff μ g T ω l|) (Finset.mem_range.mpr k.isLt))
            (abs_nonneg _) (by positivity)
      _ = ((p T : ℝ) + 1) * ((c⁻¹ + 2 * c⁻¹ ^ 2 * G) * B T ω) := by
          simp [Nat.cast_add, Nat.cast_one]
      _ ≤ K₃ * B T ω := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hB_nn
  rw [sampleARCoeffs_apply, hZ_sum]
  rw [show Real.sqrt (T : ℝ) * ((matrixMoorePenrose covHat).mulVec γhT j - (covMat⁻¹.mulVec γT) j) -
        ∑ k : Fin (p T + 1), arLinearizationCol (p T) covMat⁻¹ γT k j * Ssum k.1 =
      Real.sqrt (T : ℝ) * (((matrixMoorePenrose covHat).mulVec γhT - covMat⁻¹.mulVec γT) j -
          (∑ k : Fin (p T + 1), δ k.1 • arLinearizationCol (p T) covMat⁻¹ γT k) j) +
      (Real.sqrt (T : ℝ) * (∑ k : Fin (p T + 1), δ k.1 • arLinearizationCol (p T) covMat⁻¹ γT k) j -
        ∑ k : Fin (p T + 1), arLinearizationCol (p T) covMat⁻¹ γT k j * Ssum k.1) by
    simp only [Pi.sub_apply]; ring]
  exact (abs_add_le _ _).trans (add_le_add hcoord_rem htrunc)

end YuleWalkerArray

end Papers.arxiv_2110_14067
