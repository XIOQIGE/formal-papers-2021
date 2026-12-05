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

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2110_14067.GaussianApproximation
public import Papers.arxiv_2110_14067.InfluenceProcesses

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Papers.arxiv_2110_14067.PluginVarianceEstimators
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Simultaneous Gaussian Approximation for Second-Order Parameters

Establishes the uniform Kolmogorov-distance Gaussian approximations for simultaneous sample
autocovariances (Theorem 2(i)), sample autocorrelations (Theorem 2(ii)), and sample Yule–Walker
autoregressive coefficients (Theorem 3) of weakly stationary short-range dependent time series
under `arXiv:2110.14067`, in both canonical `multivariateGaussian` and `HasLaw` forms.

## Main declarations

* `Papers.«arxiv-2110.14067».posSemidef_normalizedSumCovMatrix_quadraticLinearComb`,
  `Papers.«arxiv-2110.14067».sqrt_normalizedSumCovMatrix_diag_quadraticLinearComb_le`: positive
  semidefiniteness and uniform diagonal growth bounds for normalized partial-sum covariance
  matrices of centered quadratic linear combinations.
* `Papers.«arxiv-2110.14067».simultaneous_autocov_gaussian_approx`,
  `Papers.«arxiv-2110.14067».simultaneous_autocov_gaussian_approx_hasLaw`: uniform Gaussian
  approximation for simultaneous sample autocovariances over growing lag sets
  `ℋ T ⊆ {0, ..., d T}`.
* `Papers.«arxiv-2110.14067».simultaneous_autocorr_gaussian_approx`,
  `Papers.«arxiv-2110.14067».simultaneous_autocorr_gaussian_approx_hasLaw`: uniform Gaussian
  approximation for simultaneous sample autocorrelations over growing lag sets
  `ℐ T ⊆ {1, ..., d T}`.
* `Papers.«arxiv-2110.14067».simultaneous_ar_gaussian_approx`,
  `Papers.«arxiv-2110.14067».simultaneous_ar_gaussian_approx_hasLaw`: uniform Gaussian
  approximation for sample Yule–Walker AR($p$) coefficient vectors under bounded order and
  strictly positive Toeplitz spectrum.

## Source correspondence

Corresponds to `Arxiv.tex` (`arXiv:2110.14067`):
* Theorem 2(i)–(ii) (`\label{th.th2}`, `\label{theorem.auto_covariance}`, `\eqref{eq.condH}`,
  `\eqref{eq.minVARAUTO}`, `\eqref{eq.auto_covariance_gaussian}`, `\eqref{eq.minVARCOEF}`,
  `\eqref{eq.rho_central}`, `Arxiv.tex:459-510`, proof `Arxiv.tex:1601-1704`).
* Theorem 3 (`\label{theorem.Gaussian_ARCOEF}`, `\eqref{eq.def_ARcoef}`,
  `\eqref{eq.cond_AUTOCORR}`, `\eqref{eq.auto_coeff}`, `Arxiv.tex:683-701`, proof
  `Arxiv.tex:1706-1771`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

/-! ### Section 1: Normalized-Sum Covariance Matrix Helpers and Gaussian Bridge -/

section CovarianceHelpers

/-- Positive semidefiniteness of `normalizedSumCovMatrix` for centered quadratic linear
combinations of short-range dependent causal processes. -/
theorem posSemidef_normalizedSumCovMatrix_quadraticLinearComb
    {E : Type*} [MeasurableSpace E] {ι : ℕ → Type*} [∀ T, Finite (ι T)]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m α ℬ : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hℬ : 0 ≤ ℬ)
    (hX : IsShortRangeDependentScalar μ g m α)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ ℬ)
    (a : ∀ T, ι T → Fin (d T + 1) → ℝ)
    (ha : ∃ Ca ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T, ∑ j : Fin (d T + 1), (a T k j) ^ 2 ≤ Ca ^ 2)
    (T : ℕ) :
    (normalizedSumCovMatrix (Measure.infinitePi (μ T))
      (fun i (k : ι T) ↦
        causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i)
      T).PosSemidef := by
  have hmrd := isMediumRangeDependent_quadraticLinearComb hm hα hℬ hX d hd a ha
  have hmem := (isMediumRangeDependent_iff.mp hmrd).2.2.2.2.1
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (m / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact posSemidef_normalizedSumCovMatrix (Measure.infinitePi (μ T)) T fun i _ k ↦
    (hmem T i k).mono_exponent h2le

/-- Uniform polynomial upper bound $O(T^{\alpha \mathcal{B}})$ on the square-root diagonal entries
of `normalizedSumCovMatrix` for centered quadratic linear combinations. -/
theorem sqrt_normalizedSumCovMatrix_diag_quadraticLinearComb_le
    {E : Type*} [MeasurableSpace E] {ι : ℕ → Type*} [∀ T, Finite (ι T)]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m α ℬ : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hℬ : 0 ≤ ℬ)
    (hX : IsShortRangeDependentScalar μ g m α)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ ℬ)
    (a : ∀ T, ι T → Fin (d T + 1) → ℝ)
    (ha : ∃ Ca ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T, ∑ j : Fin (d T + 1), (a T k j) ^ 2 ≤ Ca ^ 2) :
    ∃ CL ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T,
      Real.sqrt (normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i (k : ι T) ↦
          causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i)
        T k k) ≤ CL * (T : ℝ) ^ (α * ℬ) := by
  have hmrd := isMediumRangeDependent_quadraticLinearComb hm hα hℬ hX d hd a ha
  have hmem := (isMediumRangeDependent_iff.mp hmrd).2.2.2.2.1
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (m / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨CL, hCL, hlin⟩ := mediumRangeDependent_linearComb_bound hmrd
  refine ⟨CL, hCL, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hlin] with T hT1 hlinT k
  let Z : ℤ → (ℤ → E) → ℝ := fun i ↦
    causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i
  rw [sqrt_normalizedSumCovMatrix_diag_eq_eLpNorm (Measure.infinitePi (μ T)) hT1 k
    fun i _ ↦ (hmem T i k).mono_exponent h2le]
  let S : (ℤ → E) → ℝ := fun ω ↦
    (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i ω
  have hS_eq : (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * Z i ω) = S := by
    ext ω; rw [Finset.sum_apply, ← Finset.mul_sum]
  have hS_smul : S = (Real.sqrt (T : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i := by
    ext ω; simp only [S, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hS_mem : MemLp S (ENNReal.ofReal (m / 2)) (Measure.infinitePi (μ T)) := by
    rw [hS_smul]
    exact (memLp_finsetSum' _ fun i _ ↦ hmem T i k).const_smul _
  have hle_m := hlinT k (fun _ ↦ (Real.sqrt (T : ℝ))⁻¹)
  rw [hS_eq] at hle_m
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_sq :
      Real.sqrt (∑ _i ∈ Finset.Icc (1 : ℤ) (T : ℤ), ((Real.sqrt (T : ℝ))⁻¹) ^ 2) = 1 := by
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
      show (T : ℤ) + 1 - 1 = (T : ℤ) by ring, Int.toNat_natCast, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg T), mul_inv_cancel₀ hT_ne, Real.sqrt_one]
  rw [hw_sq, mul_one] at hle_m
  have hmono : (eLpNorm S 2 (Measure.infinitePi (μ T))).toReal ≤
      (eLpNorm S (ENNReal.ofReal (m / 2)) (Measure.infinitePi (μ T))).toReal :=
    ENNReal.toReal_mono hS_mem.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le h2le)
  exact hmono.trans hle_m

private lemma mul_sup'_of_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {r : ℝ} (hr : 0 ≤ r)
    (f : ι → ℝ) : r * s.sup' hs f = s.sup' hs (fun j ↦ r * f j) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun j hj ↦ mul_le_mul_of_nonneg_left
    (Finset.le_sup' f hj) hr)
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' hs f
  rw [heq]
  exact Finset.le_sup' (fun k ↦ r * f k) hj

private lemma sup'_coe_eq_sup'_univ {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℝ) :
    s.sup' hs f = (Finset.univ : Finset ↥s).sup' (Finset.univ_nonempty_iff.mpr hs.to_subtype)
      fun k : ↥s ↦ f k.1 := by
  refine le_antisymm
    (Finset.sup'_le hs _ fun j hj ↦
      Finset.le_sup' (f := fun k : ↥s ↦ f k.1) (Finset.mem_univ ⟨j, hj⟩))
    (Finset.sup'_le (Finset.univ_nonempty_iff.mpr hs.to_subtype) _ fun k _ ↦
      Finset.le_sup' f k.2)

private lemma card_coe_finset_le_rpow {s : ℕ → Finset ℕ} {d : ℕ → ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (hle : ∀ T, ∀ j ∈ s T, j ≤ d T)
    (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ β) :
    ∃ Cp ≥ 0, ∀ᶠ T in atTop, (Fintype.card ↥(s T) : ℝ) ≤ Cp * (T : ℝ) ^ β := by
  obtain ⟨Cd, hCd, hd_ev⟩ := hd
  refine ⟨Cd + 1, by linarith, ((eventually_ge_atTop 1).and hd_ev).mono fun T ⟨hT1, hdT⟩ ↦ ?_⟩
  have hcard : (Fintype.card ↥(s T) : ℝ) ≤ (d T : ℝ) + 1 := by
    rw [Fintype.card_coe]
    have hsub : s T ⊆ Finset.range (d T + 1) :=
      fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hle T j hj))
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  have h1 : (1 : ℝ) ≤ (T : ℝ) ^ β := Real.one_le_rpow (by exact_mod_cast hT1) hβ
  nlinarith

private lemma abs_le_of_decay {α C y : ℝ} (hα : 0 ≤ α) {j : ℕ} (h : (1 + (j : ℝ)) ^ α * |y| ≤ C) :
    |y| ≤ C :=
  (le_mul_of_one_le_left (abs_nonneg y)
    (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j]) hα)).trans h

private lemma tendsto_sSup_kolmogorov_hasLaw_congr
    {Ω Ω' : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)] [∀ T, MeasurableSpace (Ω' T)]
    (P : ∀ T, Measure (Ω T)) (P' : ∀ T, Measure (Ω' T))
    {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, DecidableEq (ι T)] [∀ T, Nonempty (ι T)]
    {U : ∀ T, Ω T → ℝ} {ξ : ∀ T, Ω' T → EuclideanSpace ℝ (ι T)} {S : ∀ T, Matrix (ι T) (ι T) ℝ}
    (h : Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(P T).real {ω | U T ω ≤ x} -
        (multivariateGaussian 0 (S T)).real
          {y : EuclideanSpace ℝ (ι T) | Finset.univ.sup' Finset.univ_nonempty
            (fun k ↦ |y k|) ≤ x}|))
      atTop (𝓝 0))
    (hξ : ∀ᶠ T in atTop, HasLaw (ξ T) (multivariateGaussian 0 (S T)) (P' T)) :
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(P T).real {ω | U T ω ≤ x} -
        (P' T).real {ω' | Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ |ξ T ω' k|) ≤ x}|))
      atTop (𝓝 0) := by
  refine h.congr' (hξ.mono fun T hξT ↦ ?_)
  have hm (x : ℝ) : MeasurableSet
      {y : EuclideanSpace ℝ (ι T) | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |y k|) ≤ x} :=
    measurableSet_le (Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs).measurable measurable_const
  dsimp only; simp_rw [hξT.measureReal_eq (hm _)]

private lemma simultaneous_gaussian_approx_of_quadraticLinearComb
    {E : Type*} [MeasurableSpace E]
    {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, DecidableEq (ι T)] [∀ T, Nonempty (ι T)]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ}
    {U : ∀ T, (ℤ → E) → ι T → ℝ} {Z : ∀ T, ℤ → ι T → (ℤ → E) → ℝ}
    {m α ℬ αp αs αl c η : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hℬ : 0 ≤ ℬ) (hαp : 0 ≤ αp) (hc : 0 < c) (hγη : α * ℬ < η)
    (hX : IsShortRangeDependentScalar μ g m α)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ ℬ)
    (a : ∀ T, ι T → Fin (d T + 1) → ℝ)
    (ha : ∃ Ca ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T, ∑ j : Fin (d T + 1), (a T k j) ^ 2 ≤ Ca ^ 2)
    (hp₁ : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (Fintype.card (ι T) : ℝ) ≤ Cp * (T : ℝ) ^ αp)
    (hZ_eq : ∀ T i k ω,
      causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i ω = Z T i k ω)
    (hvar : ∀ᶠ T in atTop, ∀ k : ι T, c ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z T i k ω) 2 (Measure.infinitePi (μ T))).toReal)
    (hexp : GaussianApproxExponentCond m α ℬ αp αs αl)
    (hdiff : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦
        |U T ω k - (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z T i k ω|)
      (fun T ↦ (T : ℝ) ^ (-η))) :
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(Measure.infinitePi (μ T)).real
          {ω | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |U T ω k|) ≤ x} -
        (multivariateGaussian 0 (normalizedSumCovMatrix (Measure.infinitePi (μ T)) (Z T) T)).real
          {y : EuclideanSpace ℝ (ι T) | Finset.univ.sup' Finset.univ_nonempty
            (fun k ↦ |y k|) ≤ x}|))
      atTop (𝓝 0) := by
  have hmrd := isMediumRangeDependent_quadraticLinearComb hm hα hℬ hX d hd a ha
  have hmrd_spec := isMediumRangeDependent_iff.mp hmrd
  have hmemZ := hmrd_spec.2.2.2.2.1
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (m / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hZ_fun : ∀ T, (fun i (k : ι T) ω ↦
      causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i ω) = Z T :=
    fun T ↦ funext fun i ↦ funext fun k ↦ funext fun ω ↦ hZ_eq T i k ω
  let S : ∀ T, Matrix (ι T) (ι T) ℝ :=
    fun T ↦ normalizedSumCovMatrix (Measure.infinitePi (μ T)) (Z T) T
  have hS_eq : ∀ T, S T = normalizedSumCovMatrix (Measure.infinitePi (μ T))
      (fun i (k : ι T) ↦
        causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i) T :=
    fun T ↦ congrArg (normalizedSumCovMatrix (Measure.infinitePi (μ T)) · T) (hZ_fun T).symm
  have hS : ∀ᶠ T in atTop, (S T).PosSemidef := Eventually.of_forall fun T ↦ by
    rw [hS_eq T]
    exact posSemidef_normalizedSumCovMatrix_quadraticLinearComb hm hα hℬ hX d hd a ha T
  have hdiag_lo : ∀ᶠ T in atTop, ∀ k : ι T, c ≤ Real.sqrt (S T k k) := by
    filter_upwards [eventually_ge_atTop 1, hvar] with T hT1 hvarT k
    rw [hS_eq T, sqrt_normalizedSumCovMatrix_diag_eq_eLpNorm (Measure.infinitePi (μ T)) hT1 k
      fun i _ ↦ (hmemZ T i k).mono_exponent h2le]
    simpa only [hZ_eq T] using hvarT k
  obtain ⟨CL, hCL, hCL_ev⟩ :=
    sqrt_normalizedSumCovMatrix_diag_quadraticLinearComb_le hm hα hℬ hX d hd a ha
  have hdiag_hi : ∃ CL ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T,
      Real.sqrt (S T k k) ≤ CL * (T : ℝ) ^ (α * ℬ) :=
    ⟨CL, hCL, hCL_ev.mono fun T hT k ↦ by rw [hS_eq T]; exact hT k⟩
  let V : ∀ T, (ℤ → E) → ι T → ℝ := fun T ω k ↦ (Real.sqrt (T : ℝ))⁻¹ *
    ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
      causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i ω
  have hvar' : ∀ᶠ T in atTop, ∀ k : ι T, c ≤ (eLpNorm (fun ω ↦ V T ω k)
      2 (Measure.infinitePi (μ T))).toReal :=
    hvar.mono fun T hT k ↦ by simpa only [V, hZ_eq T] using hT k
  have hV_gauss : Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(Measure.infinitePi (μ T)).real
          {ω | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |V T ω k|) ≤ x} -
        (multivariateGaussian 0 (S T)).real
          {y : EuclideanSpace ℝ (ι T) | Finset.univ.sup' Finset.univ_nonempty
            (fun k ↦ |y k|) ≤ x}|))
      atTop (𝓝 0) := by
    have hga := gaussian_approx_quadraticLinearComb hm hα hℬ hαp hc hX d hd a ha hp₁ hvar' hexp
    simpa only [S, hS_eq] using hga
  have hdiff' : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ |U T ω k - V T ω k|)
      (fun T ↦ (T : ℝ) ^ (-η)) := by
    simpa only [V, hZ_eq] using hdiff
  exact tendsto_sSup_kolmogorov_sup'_abs_of_isBigOProb_sub (fun T ↦ Measure.infinitePi (μ T)) hc
    (mul_nonneg (by linarith) hℬ) hαp hγη hS hdiag_lo hdiag_hi hp₁ hV_gauss hdiff'

end CovarianceHelpers

/-! ### Section 2: Simultaneous Sample Autocovariances and Sample Autocorrelations -/

section AutocovarianceAndAutocorrelation

/-- Uniform Gaussian approximation for simultaneous sample autocovariances of weakly stationary
short-range dependent time series over growing lag sets `ℋ T ⊆ {0, ..., d T}`. -/
theorem simultaneous_autocov_gaussian_approx {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m αX βX αs αl c : ℝ}
    (hm : 8 ≤ m) (hαX : 2 < αX) (hc : 0 < c)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd_pos : ∀ᶠ T in atTop, 1 ≤ d T)
    (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℋ : ℕ → Finset ℕ) (hℋ_ne : ∀ T, (ℋ T).Nonempty) (hℋ_le : ∀ T, ∀ j ∈ ℋ T, j ≤ d T)
    (hexp : GaussianApproxExponentCond m αX βX βX αs αl)
    (hvar : ∀ᶠ T in atTop, ∀ j ∈ ℋ T, c ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), autocovCenteredLag
          (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) i j ω)
      2 (Measure.infinitePi (μ T))).toReal) :
    let _ : ∀ T, Nonempty ↥(ℋ T) := fun T ↦ (hℋ_ne T).to_subtype
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(Measure.infinitePi (μ T)).real {ω | Real.sqrt (T : ℝ) * ((ℋ T).sup' (hℋ_ne T) fun j ↦
          |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T j -
            autocovariance (fun r ↦ causalProcess (g T r) r)
              (Measure.infinitePi (μ T)) (j : ℤ)|) ≤ x} -
        (multivariateGaussian 0 (normalizedSumCovMatrix (Measure.infinitePi (μ T))
          (fun i (j : ↥(ℋ T)) ↦ autocovCenteredLag (fun r ↦ causalProcess (g T r) r)
            (Measure.infinitePi (μ T)) i j.1) T)).real
          {y : EuclideanSpace ℝ ↥(ℋ T) | Finset.univ.sup' Finset.univ_nonempty
            (fun j ↦ |y j|) ≤ x}|))
      atTop (𝓝 0) := by
  let _ : ∀ T, Nonempty ↥(ℋ T) := fun T ↦ (hℋ_ne T).to_subtype
  have hβX : 0 ≤ βX := nonneg_exponent_of_pos_nat_bound hd_pos hd
  have hmrdX := isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  have hmean_all := hmrdX.2.2.2.2.2.1
  let U : ∀ T, (ℤ → E) → ↥(ℋ T) → ℝ := fun T ω j ↦ Real.sqrt (T : ℝ) *
    (sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T j.1 -
      autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (j.1 : ℤ))
  have hdiff : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j : ↥(ℋ T) ↦
        |U T ω j - (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          autocovCenteredLag (fun r ↦ causalProcess (g T r) r)
            (Measure.infinitePi (μ T)) i j.1 ω|)
      (fun T ↦ (T : ℝ) ^ (-(-(αX * βX - 1 / 2 + βX / 2 + 2 * βX / m)))) := by
    simpa only [neg_neg, U, autocovCenteredLag_apply, sup'_coe_eq_sup'_univ (hℋ_ne _) _] using
      isBigOProb_sup'_sampleAutocov_root_sub_sum hm hαX hβX hX hstat d hd ℋ hℋ_le hℋ_ne
  have hga := simultaneous_gaussian_approx_of_quadraticLinearComb hm hαX hβX hβX hc
    (by linarith [hexp.autocov_boundary_exp_lt_zero (by linarith) hαX hβX]) hX d hd
    (fun T j ↦ autocovSingleWeight (d T) j.1)
    ⟨1, zero_le_one, Eventually.of_forall fun T j ↦
      (sum_sq_autocovSingleWeight_le_one (d T) j.1).trans_eq (one_pow 2).symm⟩
    (card_coe_finset_le_rpow hβX hℋ_le hd)
    (fun T i j ω ↦ causalProcess_autocovSingleWeight_eq_autocovCenteredLag
      (hℋ_le T j.1 j.2) (hstat T) (hmean_all T 0 ()) i ω)
    (hvar.mono fun T hT j ↦ hT j.1 j.2) hexp hdiff
  refine hga.congr fun T ↦ ?_
  have hset : ∀ ω, Finset.univ.sup' Finset.univ_nonempty (fun j : ↥(ℋ T) ↦ |U T ω j|) =
      Real.sqrt (T : ℝ) * ((ℋ T).sup' (hℋ_ne T) fun j ↦
        |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T j -
          autocovariance (fun r ↦ causalProcess (g T r) r)
            (Measure.infinitePi (μ T)) (j : ℤ)|) := fun ω ↦ by
    rw [mul_sup'_of_nonneg (hℋ_ne T) (Real.sqrt_nonneg _), sup'_coe_eq_sup'_univ (hℋ_ne T)]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by
      dsimp only [U]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp_rw [hset]

/-- `HasLaw` companion to `simultaneous_autocov_gaussian_approx`. -/
theorem simultaneous_autocov_gaussian_approx_hasLaw
    {E : Type*} [MeasurableSpace E]
    {Ω' : ℕ → Type*} [∀ T, MeasurableSpace (Ω' T)] (P' : ∀ T, Measure (Ω' T))
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m αX βX αs αl c : ℝ}
    (hm : 8 ≤ m) (hαX : 2 < αX) (hc : 0 < c)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd_pos : ∀ᶠ T in atTop, 1 ≤ d T)
    (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℋ : ℕ → Finset ℕ) (hℋ_ne : ∀ T, (ℋ T).Nonempty) (hℋ_le : ∀ T, ∀ j ∈ ℋ T, j ≤ d T)
    (hexp : GaussianApproxExponentCond m αX βX βX αs αl)
    (hvar : ∀ᶠ T in atTop, ∀ j ∈ ℋ T, c ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), autocovCenteredLag
          (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) i j ω)
      2 (Measure.infinitePi (μ T))).toReal)
    {ξ : ∀ T, Ω' T → EuclideanSpace ℝ ↥(ℋ T)}
    (hξ : ∀ᶠ T in atTop, HasLaw (ξ T) (multivariateGaussian 0
      (normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i (j : ↥(ℋ T)) ↦ autocovCenteredLag (fun r ↦ causalProcess (g T r) r)
          (Measure.infinitePi (μ T)) i j.1) T)) (P' T)) :
    let _ : ∀ T, Nonempty ↥(ℋ T) := fun T ↦ (hℋ_ne T).to_subtype
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(Measure.infinitePi (μ T)).real {ω | Real.sqrt (T : ℝ) * ((ℋ T).sup' (hℋ_ne T) fun j ↦
          |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T j -
            autocovariance (fun r ↦ causalProcess (g T r) r)
              (Measure.infinitePi (μ T)) (j : ℤ)|) ≤ x} -
        (P' T).real {ω' | Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ |ξ T ω' j|) ≤ x}|))
      atTop (𝓝 0) :=
  let _ : ∀ T, Nonempty ↥(ℋ T) := fun T ↦ (hℋ_ne T).to_subtype
  tendsto_sSup_kolmogorov_hasLaw_congr (fun T ↦ Measure.infinitePi (μ T)) P'
    (simultaneous_autocov_gaussian_approx hm hαX hc hX hstat d hd_pos hd ℋ hℋ_ne hℋ_le hexp
      hvar)
    hξ

/-- Uniform Gaussian approximation for simultaneous sample autocorrelations of weakly stationary
short-range dependent time series over growing lag sets `ℐ T ⊆ {1, ..., d T}`. -/
theorem simultaneous_autocorr_gaussian_approx {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m αX βX αs αl c : ℝ}
    (hm : 8 ≤ m) (hαX : 2 < αX) (hc : 0 < c)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (hσ0 : ∀ᶠ T in atTop,
      c ≤ autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) 0)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℐ : ℕ → Finset ℕ) (hℐ_ne : ∀ T, (ℐ T).Nonempty)
    (hℐ_mem : ∀ T, ∀ j ∈ ℐ T, 1 ≤ j ∧ j ≤ d T)
    (hexp : GaussianApproxExponentCond m αX βX βX αs αl)
    (hvar : ∀ᶠ T in atTop, ∀ j ∈ ℐ T, c ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), autocorrInfluence
          (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) i j ω)
      2 (Measure.infinitePi (μ T))).toReal) :
    let _ : ∀ T, Nonempty ↥(ℐ T) := fun T ↦ (hℐ_ne T).to_subtype
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(Measure.infinitePi (μ T)).real {ω | Real.sqrt (T : ℝ) * ((ℐ T).sup' (hℐ_ne T) fun j ↦
          |sampleAutocorrLag (fun i ↦ causalProcess (g T i) i ω) T j -
            autocovariance (fun r ↦ causalProcess (g T r) r)
              (Measure.infinitePi (μ T)) (j : ℤ) /
            autocovariance (fun r ↦ causalProcess (g T r) r)
              (Measure.infinitePi (μ T)) 0|) ≤ x} -
        (multivariateGaussian 0 (normalizedSumCovMatrix (Measure.infinitePi (μ T))
          (fun i (j : ↥(ℐ T)) ↦ autocorrInfluence (fun r ↦ causalProcess (g T r) r)
            (Measure.infinitePi (μ T)) i j.1) T)).real
          {y : EuclideanSpace ℝ ↥(ℐ T) | Finset.univ.sup' Finset.univ_nonempty
            (fun j ↦ |y j|) ≤ x}|))
      atTop (𝓝 0) := by
  let _ : ∀ T, Nonempty ↥(ℐ T) := fun T ↦ (hℐ_ne T).to_subtype
  have hd_pos : ∀ᶠ T in atTop, 1 ≤ d T := Eventually.of_forall fun T ↦
    let ⟨j, hj⟩ := hℐ_ne T; (hℐ_mem T j hj).1.trans (hℐ_mem T j hj).2
  have hβX : 0 ≤ βX := nonneg_exponent_of_pos_nat_bound hd_pos hd
  have hmrdX := isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  have hmean_all := hmrdX.2.2.2.2.2.1
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := autocovariance_decay_of_shortRangeDependent hX hstat
  have ha_sq : ∃ Ca ≥ 0, ∀ᶠ T in atTop, ∀ k : ↥(ℐ T), ∑ j : Fin (d T + 1),
      (autocorrLinWeight (d T) (fun l ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (l : ℤ)) k.1 j) ^ 2 ≤ Ca ^ 2 := by
    refine ⟨Real.sqrt (Cσ ^ 2 / c ^ 4 + 1 / c ^ 2), Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    filter_upwards [hσ0, hσ_ev] with T hσ0T hσT k
    exact sum_sq_autocorrLinWeight_le (d T) k.1 hc hσ0T
      (abs_le_of_decay (by linarith) (hσT k.1))
  let U : ∀ T, (ℤ → E) → ↥(ℐ T) → ℝ := fun T ω j ↦ Real.sqrt (T : ℝ) *
    (sampleAutocorrLag (fun i ↦ causalProcess (g T i) i ω) T j.1 -
      autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (j.1 : ℤ) /
        autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) 0)
  have hdiff : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j : ↥(ℐ T) ↦
        |U T ω j - (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          autocorrInfluence (fun r ↦ causalProcess (g T r) r)
            (Measure.infinitePi (μ T)) i j.1 ω|)
      (fun T ↦ (T : ℝ) ^ (-(-(2 * αX * βX + 4 * βX / m - 1 / 2)))) := by
    have hrew : (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j : ↥(ℐ T) ↦
          |U T ω j - (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            autocorrInfluence (fun r ↦ causalProcess (g T r) r)
              (Measure.infinitePi (μ T)) i j.1 ω|) =
        fun T ω ↦ (ℐ T).sup' (hℐ_ne T) fun j ↦
          |Real.sqrt (T : ℝ) * (sampleAutocorrLag (fun i ↦ causalProcess (g T i) i ω) T j -
              autocovariance (fun i ↦ causalProcess (g T i) i)
                (Measure.infinitePi (μ T)) (j : ℤ) /
              autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) 0) -
            (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
              causalProcess (quadraticCombFunctional (g T) (μ T) (d T)
                (autocorrLinWeight (d T) (fun k ↦ autocovariance (fun r ↦
                  causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)) j) i) i ω| := by
      ext T ω; rw [sup'_coe_eq_sup'_univ (hℐ_ne T)]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
      simp_rw [causalProcess_autocorrLinWeight_eq_autocorrInfluence (hℐ_mem T j.1 j.2).2
        (hstat T) (hmean_all T 0 ()) _ ω]; rfl
    rw [hrew, neg_neg]
    exact isBigOProb_sup'_sampleAutocorr_root_sub_lin hm hαX hβX hexp hc hX hstat hσ0
      d hd ℐ hℐ_mem hℐ_ne
  have hga := simultaneous_gaussian_approx_of_quadraticLinearComb hm hαX hβX hβX hc
    (by linarith [hexp.autocorr_rem_exp_lt_zero (by linarith) (by linarith) hβX]) hX d hd
    (fun T j ↦ autocorrLinWeight (d T) (fun l ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
      (Measure.infinitePi (μ T)) (l : ℤ)) j.1)
    ha_sq (card_coe_finset_le_rpow hβX (fun T j hj ↦ (hℐ_mem T j hj).2) hd)
    (fun T i j ω ↦ causalProcess_autocorrLinWeight_eq_autocorrInfluence (hℐ_mem T j.1 j.2).2
      (hstat T) (hmean_all T 0 ()) i ω)
    (hvar.mono fun T hT j ↦ hT j.1 j.2) hexp hdiff
  refine hga.congr fun T ↦ ?_
  have hset : ∀ ω, Finset.univ.sup' Finset.univ_nonempty (fun j : ↥(ℐ T) ↦ |U T ω j|) =
      Real.sqrt (T : ℝ) * ((ℐ T).sup' (hℐ_ne T) fun j ↦
        |sampleAutocorrLag (fun i ↦ causalProcess (g T i) i ω) T j -
          autocovariance (fun r ↦ causalProcess (g T r) r)
            (Measure.infinitePi (μ T)) (j : ℤ) /
          autocovariance (fun r ↦ causalProcess (g T r) r)
            (Measure.infinitePi (μ T)) 0|) := fun ω ↦ by
    rw [mul_sup'_of_nonneg (hℐ_ne T) (Real.sqrt_nonneg _), sup'_coe_eq_sup'_univ (hℐ_ne T)]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by
      dsimp only [U]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp_rw [hset]

/-- `HasLaw` companion to `simultaneous_autocorr_gaussian_approx`. -/
theorem simultaneous_autocorr_gaussian_approx_hasLaw
    {E : Type*} [MeasurableSpace E]
    {Ω' : ℕ → Type*} [∀ T, MeasurableSpace (Ω' T)] (P' : ∀ T, Measure (Ω' T))
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m αX βX αs αl c : ℝ}
    (hm : 8 ≤ m) (hαX : 2 < αX) (hc : 0 < c)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (hσ0 : ∀ᶠ T in atTop,
      c ≤ autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) 0)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℐ : ℕ → Finset ℕ) (hℐ_ne : ∀ T, (ℐ T).Nonempty)
    (hℐ_mem : ∀ T, ∀ j ∈ ℐ T, 1 ≤ j ∧ j ≤ d T)
    (hexp : GaussianApproxExponentCond m αX βX βX αs αl)
    (hvar : ∀ᶠ T in atTop, ∀ j ∈ ℐ T, c ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), autocorrInfluence
          (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) i j ω)
      2 (Measure.infinitePi (μ T))).toReal)
    {ξ : ∀ T, Ω' T → EuclideanSpace ℝ ↥(ℐ T)}
    (hξ : ∀ᶠ T in atTop, HasLaw (ξ T) (multivariateGaussian 0
      (normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i (j : ↥(ℐ T)) ↦ autocorrInfluence (fun r ↦ causalProcess (g T r) r)
          (Measure.infinitePi (μ T)) i j.1) T)) (P' T)) :
    let _ : ∀ T, Nonempty ↥(ℐ T) := fun T ↦ (hℐ_ne T).to_subtype
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(Measure.infinitePi (μ T)).real {ω | Real.sqrt (T : ℝ) * ((ℐ T).sup' (hℐ_ne T) fun j ↦
          |sampleAutocorrLag (fun i ↦ causalProcess (g T i) i ω) T j -
            autocovariance (fun r ↦ causalProcess (g T r) r)
              (Measure.infinitePi (μ T)) (j : ℤ) /
            autocovariance (fun r ↦ causalProcess (g T r) r)
              (Measure.infinitePi (μ T)) 0|) ≤ x} -
        (P' T).real {ω' | Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ |ξ T ω' j|) ≤ x}|))
      atTop (𝓝 0) :=
  let _ : ∀ T, Nonempty ↥(ℐ T) := fun T ↦ (hℐ_ne T).to_subtype
  tendsto_sSup_kolmogorov_hasLaw_congr (fun T ↦ Measure.infinitePi (μ T)) P'
    (simultaneous_autocorr_gaussian_approx hm hαX hc hX hstat hσ0 d hd ℐ hℐ_ne hℐ_mem hexp
      hvar)
    hξ

end AutocovarianceAndAutocorrelation

/-! ### Section 3: Simultaneous Sample Yule–Walker AR($p$) Coefficients -/

section AutoregressiveCoefficients

private lemma measurable_sampleARCoeffs {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (T p : ℕ) (j : Fin p) :
    Measurable (fun ω ↦ sampleARCoeffs (fun i ↦ X i ω) T p j) := by
  simp_rw [sampleARCoeffs_apply, Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  refine (measurable_matrixMoorePenrose_apply (fun r s ↦ ?_) j k).mul ?_
  · simp only [toeplitzCovMatrix_apply]; exact measurable_sampleAutocovLag_of hX T _
  · simp only [lagCovVec_apply]; exact measurable_sampleAutocovLag_of hX T _

/-- Uniform Gaussian approximation for sample Yule–Walker AR($p$) coefficient estimators under
bounded lag order `p T = O(1)` and uniformly positive population Toeplitz spectrum. -/
theorem simultaneous_ar_gaussian_approx {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m α c C : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hc : 0 < c) (hC : 0 < C)
    (hX : IsShortRangeDependentScalar μ g m α)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (p : ℕ → ℕ) (hp_pos : ∀ T, 1 ≤ p T)
    (hp_bdd : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp)
    (heig : ∀ᶠ T in atTop, ∀ i : Fin (p T), c ≤ (isHermitian_toeplitzCovMatrix (p T)
      (fun k ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (k : ℤ))).eigenvalues i)
    (a : ∀ T, Fin (p T) → ℝ)
    (ha : ∀ᶠ T in atTop, IsARCoeffs (p T) (fun k ↦ autocovariance
      (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)) (a T))
    (hvar : ∀ᶠ T in atTop, ∀ j : Fin (p T), C ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), arInfluence
          (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (p T) i j ω)
      2 (Measure.infinitePi (μ T))).toReal) :
    let _ : ∀ T, Nonempty (Fin (p T)) := fun T ↦ Fin.pos_iff_nonempty.mp (hp_pos T)
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(Measure.infinitePi (μ T)).real {ω | Real.sqrt (T : ℝ) * (Finset.univ.sup'
          Finset.univ_nonempty fun j : Fin (p T) ↦
            |sampleARCoeffs (fun i ↦ causalProcess (g T i) i ω) T (p T) j - a T j|) ≤ x} -
        (multivariateGaussian 0 (normalizedSumCovMatrix (Measure.infinitePi (μ T))
          (fun i (j : Fin (p T)) ↦ arInfluence (fun r ↦ causalProcess (g T r) r)
            (Measure.infinitePi (μ T)) (p T) i j) T)).real
          {y : EuclideanSpace ℝ (Fin (p T)) | Finset.univ.sup' Finset.univ_nonempty
            (fun j ↦ |y j|) ≤ x}|))
      atTop (𝓝 0) := by
  let _ : ∀ T, Nonempty (Fin (p T)) := fun T ↦ Fin.pos_iff_nonempty.mp (hp_pos T)
  have hmrdX := isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  have hmean_all := hmrdX.2.2.2.2.2.1
  obtain ⟨Cp, hCp, hp_ev⟩ := hp_bdd
  have hp_rpow : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp * (T : ℝ) ^ (0 : ℝ) :=
    ⟨Cp, hCp, hp_ev.mono fun T hT ↦ by simpa only [Real.rpow_zero, mul_one] using hT⟩
  have hcard : ∃ Cp ≥ 0, ∀ᶠ T in atTop,
      (Fintype.card (Fin (p T)) : ℝ) ≤ Cp * (T : ℝ) ^ (0 : ℝ) :=
    ⟨Cp, hCp, hp_ev.mono fun T hT ↦ by
      simpa only [Fintype.card_fin, Real.rpow_zero, mul_one] using hT⟩
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := autocovariance_decay_of_shortRangeDependent hX hstat
  have hw_sq : ∃ Ca ≥ 0, ∀ᶠ T in atTop, ∀ j : Fin (p T), ∑ k : Fin (p T + 1),
      (arLinWeight (p T) (fun l ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (l : ℤ)) j k) ^ 2 ≤ Ca ^ 2 := by
    refine ⟨Real.sqrt (Cp + 1) * (c⁻¹ + 2 * c⁻¹ ^ 2 * (Real.sqrt Cp * Cσ)), by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    filter_upwards [heig, hσ_ev, hp_ev] with T heigT hσT hpT j
    refine (sum_sq_arLinWeight_le hc hCσ (fun k _ ↦ abs_le_of_decay (by linarith) (hσT k))
      heigT j).trans ?_
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpT) hCσ)
        (show (0 : ℝ) ≤ 2 * c⁻¹ ^ 2 by positivity))) 2)
      (sq_nonneg _) (by linarith)
  let U : ∀ T, (ℤ → E) → Fin (p T) → ℝ := fun T ω j ↦ Real.sqrt (T : ℝ) *
    (sampleARCoeffs (fun i ↦ causalProcess (g T i) i ω) T (p T) j - a T j)
  have ha_eq : ∀ᶠ T in atTop, a T = (toeplitzCovMatrix (p T) (fun k ↦ autocovariance
      (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)))⁻¹.mulVec
      (lagCovVec (p T) (fun k ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (k : ℤ))) :=
    (ha.and heig).mono fun T ⟨haT, heigT⟩ ↦
      (isARCoeffs_iff_eq_inv_mulVec_of_eigenvalues_ge hc heigT).mp haT
  have hdiff : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j : Fin (p T) ↦
        |U T ω j - (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          arInfluence (fun r ↦ causalProcess (g T r) r)
            (Measure.infinitePi (μ T)) (p T) i j ω|)
      (fun T ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine isBigOProb_of_le_eventually (isBigOProb_sup'_sampleARCoeffs_root_sub_lin hm hα hc hX
      hstat p hp_pos ⟨Cp, hCp, hp_ev⟩ heig) (ha_eq.mono fun T haT ↦ Eventually.of_forall fun ω ↦
        le_of_eq (congrArg abs (Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_)))
    simp_rw [causalProcess_arLinWeight_eq_arInfluence (p T) j (hstat T) (hmean_all T 0 ()) _ ω,
      U, haT]
  have hga := simultaneous_gaussian_approx_of_quadraticLinearComb hm hα le_rfl le_rfl hC
    (by rw [mul_zero]; norm_num) hX p hp_rpow
    (fun T j ↦ arLinWeight (p T) (fun l ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
      (Measure.infinitePi (μ T)) (l : ℤ)) j)
    hw_sq hcard (fun T i j ω ↦ causalProcess_arLinWeight_eq_arInfluence (p T) j (hstat T)
      (hmean_all T 0 ()) i ω)
    hvar (gaussianApproxExponentCond_zero_zero_third (by linarith : 1 < α)) hdiff
  refine hga.congr fun T ↦ ?_
  have hset : ∀ ω, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (p T) ↦ |U T ω j|) =
      Real.sqrt (T : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (p T) ↦
        |sampleARCoeffs (fun i ↦ causalProcess (g T i) i ω) T (p T) j - a T j|) := fun ω ↦ by
    rw [mul_sup'_of_nonneg Finset.univ_nonempty (Real.sqrt_nonneg _)]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by
      dsimp only [U]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp_rw [hset]

/-- `HasLaw` companion to `simultaneous_ar_gaussian_approx`. -/
theorem simultaneous_ar_gaussian_approx_hasLaw
    {E : Type*} [MeasurableSpace E]
    {Ω' : ℕ → Type*} [∀ T, MeasurableSpace (Ω' T)] (P' : ∀ T, Measure (Ω' T))
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m α c C : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hc : 0 < c) (hC : 0 < C)
    (hX : IsShortRangeDependentScalar μ g m α)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (p : ℕ → ℕ) (hp_pos : ∀ T, 1 ≤ p T)
    (hp_bdd : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp)
    (heig : ∀ᶠ T in atTop, ∀ i : Fin (p T), c ≤ (isHermitian_toeplitzCovMatrix (p T)
      (fun k ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (k : ℤ))).eigenvalues i)
    (a : ∀ T, Fin (p T) → ℝ)
    (ha : ∀ᶠ T in atTop, IsARCoeffs (p T) (fun k ↦ autocovariance
      (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)) (a T))
    (hvar : ∀ᶠ T in atTop, ∀ j : Fin (p T), C ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), arInfluence
          (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (p T) i j ω)
      2 (Measure.infinitePi (μ T))).toReal)
    {ξ : ∀ T, Ω' T → EuclideanSpace ℝ (Fin (p T))}
    (hξ : ∀ᶠ T in atTop, HasLaw (ξ T) (multivariateGaussian 0
      (normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i (j : Fin (p T)) ↦ arInfluence (fun r ↦ causalProcess (g T r) r)
          (Measure.infinitePi (μ T)) (p T) i j) T)) (P' T)) :
    let _ : ∀ T, Nonempty (Fin (p T)) := fun T ↦ Fin.pos_iff_nonempty.mp (hp_pos T)
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(Measure.infinitePi (μ T)).real {ω | Real.sqrt (T : ℝ) * (Finset.univ.sup'
          Finset.univ_nonempty fun j : Fin (p T) ↦
            |sampleARCoeffs (fun i ↦ causalProcess (g T i) i ω) T (p T) j - a T j|) ≤ x} -
        (P' T).real {ω' | Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ |ξ T ω' j|) ≤ x}|))
      atTop (𝓝 0) :=
  let _ : ∀ T, Nonempty (Fin (p T)) := fun T ↦ Fin.pos_iff_nonempty.mp (hp_pos T)
  tendsto_sSup_kolmogorov_hasLaw_congr (fun T ↦ Measure.infinitePi (μ T)) P'
    (simultaneous_ar_gaussian_approx hm hα hc hC hX hstat p hp_pos hp_bdd heig a ha hvar)
    hξ

end AutoregressiveCoefficients

end Papers.arxiv_2110_14067
