module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
   "Law of Large Numbers for Permanents of Random Constrained Matrices",
   arXiv:2112.05627 (2021-12-10), https://arxiv.org/abs/2112.05627. Original paper
   copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2112_05627.MainTheorem

import PaperLib.Combinatorics.MatchingEnumeration.PermanentCapacity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Binary Specializations and van der Waerden Permanent Bounds

This module formalizes the Section 1 $0$--$1$ specializations of Theorem 1
from `arXiv:2112.05627` (lines 363 and 394--395):
1. Inhomogeneous $0$--$1$ matrices with row counts in
   $[(\sqrt{n}-1)\log n, (\sqrt{n}+1)\log n]$.
2. Homogeneous $0$--$1$ matrices with common row count $r_0(n)$, proving the equivalence of
   `(\ref{r_cond})` with $r_0(n)/\sqrt{n} \to \infty$, $L^2$ convergence, and the weak law of
   large numbers around the nominal permanent $\mu_n = r_0(n)^n n! / n^n$.
3. The deterministic Egorychev--Falikman / van der Waerden lower bound $\mathrm{per}(A) \ge \mu_n$
   for regular nonnegative (and $0$--$1$) matrices.

## Main declarations

* `Papers.arxiv_2112_05627.isLittleO_inv_rowCountMin_of_logBand`: logarithmic-band verification of
  `(\ref{r_cond})`.
* `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.tendsto_L2_logBand_binary` and
  `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.tendsto_wlln_logBand_binary`: $L^2$
  convergence and weak law of large numbers in the logarithmic row-count band.
* `Papers.arxiv_2112_05627.homogeneous_r_cond_iff`,
  `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.tendsto_L2_homogeneous_binary`, and
  `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.tendsto_wlln_homogeneous_binary`:
  homogeneous $0$--$1$ equivalence with $r(n)/\sqrt{n} \to \infty$ and concentration.
* `Papers.arxiv_2112_05627.homogeneous_doublyStochastic_permanent_ge_constrainedMean` and
  `Papers.arxiv_2112_05627.constrainedBinaryMatrices_doublyRegular_permanent_ge`: deterministic
  van der Waerden permanent lower bound $\mathrm{per}(A) \ge \mu_n$.

## Source correspondence

* `perm_bd_fin.tex`:
  - Section 1 ($0$--$1$ band example, lines 394--395):
    `isLittleO_inv_rowCountMin_of_logBand`,
    `IsConstrainedRandomMatrix.tendsto_L2_logBand_binary`,
    `IsConstrainedRandomMatrix.tendsto_wlln_logBand_binary`.
  - Section 1 (homogeneous $0$--$1$ example and van der Waerden bound, lines 363 and 395):
    `homogeneous_r_cond_iff`,
    `IsConstrainedRandomMatrix.tendsto_L2_homogeneous_binary`,
    `IsConstrainedRandomMatrix.tendsto_wlln_homogeneous_binary`,
    `homogeneous_doublyStochastic_permanent_ge_constrainedMean`,
    `constrainedBinaryMatrices_doublyRegular_permanent_ge`.

## Formalization Notes

In `perm_bd_fin.tex`, line 395 prints $\mu_n = r^n \cdot n^n / n!$
instead of $\mu_n = r^n \cdot n! / n^n$ (the van der Waerden bound); see
`README.md#formalization-notes` and `Papers/arxiv_2112_05627/ErrataCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2112_05627

open Asymptotics Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix Topology

section BinaryHelpers

private lemma ae_one_implies_firstEntryMean_one {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {r : ∀ n, Fin n → ℕ} {X Z : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, IsConstrainedRandomMatrix (P n) hn (r n) (X n) (Z n))
    (hZ_one : ∀ᶠ n in atTop, ∀ i j : Fin n, ∀ᵐ ω ∂(P n), Z n ω i j = 1) :
    (∀ᶠ n in atTop, firstEntryMean (P n) (Z n) = 1) ∧
      (∀ᶠ n in atTop, firstEntrySqMean (P n) (Z n) = 1) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, h_ens, hZ_one] with n hn1 hmat hZ
    have hprob : IsProbabilityMeasure (P n) := (hmat hn1).1
    rw [firstEntryMean_eq _ hn1, integral_congr_ae (hZ ⟨0, hn1⟩ ⟨0, hn1⟩), integral_const]
    simp [measureReal_def]
  · filter_upwards [eventually_ge_atTop 1, h_ens, hZ_one] with n hn1 hmat hZ
    have hprob : IsProbabilityMeasure (P n) := (hmat hn1).1
    have hsq : (fun ω ↦ (Z n ω ⟨0, hn1⟩ ⟨0, hn1⟩) ^ 2) =ᵐ[P n] fun _ ↦ (1 : ℝ) :=
      (hZ ⟨0, hn1⟩ ⟨0, hn1⟩).mono fun _ hω ↦ by simp [hω]
    rw [firstEntrySqMean_eq _ hn1, integral_congr_ae hsq, integral_const]
    simp [measureReal_def]

private lemma tendsto_one_div_log_atTop :
    Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_one_sub_one_div_sqrt :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / Real.sqrt n) atTop (𝓝 1) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.sub hsqrt

private lemma two_lt_log_of_ge_eight {n : ℕ} (hn : 8 ≤ n) : (2 : ℝ) < Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.lt_log_iff_exp_lt hn_pos]
  have he : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 2 = Real.exp (((2 : ℕ) : ℝ) * 1) := by norm_num
    _ = (Real.exp 1) ^ 2 := by rw [Real.exp_nat_mul]
    _ ≤ (2.7183 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 2
    _ < (8 : ℝ) := by norm_num
    _ ≤ (n : ℝ) := by exact_mod_cast hn

end BinaryHelpers

section ExamplesAndVanDerWaerden

/-- Under the logarithmic row-count band $(\sqrt{n}-1)\log n \le r_i \le (\sqrt{n}+1)\log n$,
the deterministic conditions $1/r_{\mathrm{low}} = o(1/\sqrt{n})$ and
$1/r_{\mathrm{low}} - 1/r_{\mathrm{up}} = o(1/n)$ hold. -/
theorem isLittleO_inv_rowCountMin_of_logBand {r : ∀ n, Fin n → ℕ}
    (hr_band : ∀ᶠ n in atTop, ∀ i : Fin n,
      (Real.sqrt n - 1) * Real.log n ≤ (r n i : ℝ) ∧
        (r n i : ℝ) ≤ (Real.sqrt n + 1) * Real.log n) :
    (fun n : ℕ ↦ 1 / (rowCountMinNat (r n) : ℝ)) =o[atTop] (fun n : ℕ ↦ 1 / Real.sqrt n) ∧
      (fun n : ℕ ↦ 1 / (rowCountMinNat (r n) : ℝ) - 1 / (rowCountMaxNat (r n) : ℝ)) =o[atTop]
        fun n : ℕ ↦ 1 / (n : ℝ) := by
  have hlim1 : Tendsto (fun n : ℕ ↦ (1 / (1 - 1 / Real.sqrt n)) * (1 / Real.log (n : ℝ)))
      atTop (𝓝 ((1 / (1 : ℝ)) * 0)) :=
    (tendsto_const_nhds.div tendsto_one_sub_one_div_sqrt one_ne_zero).mul tendsto_one_div_log_atTop
  rw [mul_zero] at hlim1
  have hlim2 : Tendsto (fun n : ℕ ↦
      (2 / (1 - 1 / Real.sqrt n) ^ 2) * (1 / Real.log (n : ℝ)))
      atTop (𝓝 ((2 / (1 : ℝ) ^ 2) * 0)) :=
    (tendsto_const_nhds.div (tendsto_one_sub_one_div_sqrt.pow 2) (by norm_num)).mul
      tendsto_one_div_log_atTop
  rw [mul_zero] at hlim2
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff_tendsto']
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1
        (Eventually.of_forall fun _ ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 8, hr_band] with n hn8 hband
      have hn1 : 1 ≤ n := by omega
      have hsqrt_gt2 : 2 < Real.sqrt n := by
        rw [Real.lt_sqrt (by norm_num)]
        exact_mod_cast (by omega : 4 < n)
      have hsqrt_pos : 0 < Real.sqrt n := by linarith
      have hlog_gt2 : 2 < Real.log (n : ℝ) := two_lt_log_of_ge_eight hn8
      have hband_min : (Real.sqrt n - 1) * Real.log (n : ℝ) ≤ (rowCountMinNat (r n) : ℝ) := by
        obtain ⟨i₀, hi₀⟩ := exists_eq_rowCountMin hn1 (r n)
        rw [rowCountMinNat_eq hn1, ← hi₀]
        exact (hband i₀).1
      have hlow_pos : 0 < (Real.sqrt n - 1) * Real.log (n : ℝ) :=
        mul_pos (by linarith) (by linarith)
      have hrMin_pos : 0 < (rowCountMinNat (r n) : ℝ) := lt_of_lt_of_le hlow_pos hband_min
      have hdiv_eq : (1 / (rowCountMinNat (r n) : ℝ)) / (1 / Real.sqrt n) =
          Real.sqrt n / (rowCountMinNat (r n) : ℝ) := by
        field_simp
      rw [hdiv_eq]
      calc Real.sqrt n / (rowCountMinNat (r n) : ℝ)
          ≤ Real.sqrt n / ((Real.sqrt n - 1) * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_left hsqrt_pos.le hlow_pos hband_min
        _ = (1 / (1 - 1 / Real.sqrt n)) * (1 / Real.log (n : ℝ)) := by
            field_simp [hsqrt_pos.ne', (by linarith : Real.sqrt n - 1 ≠ 0),
              (by linarith : Real.log (n : ℝ) ≠ 0)]
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exfalso
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hpos : 0 < 1 / Real.sqrt n := one_div_pos.mpr hsqrt_pos
      linarith
  · rw [Asymptotics.isLittleO_iff_tendsto']
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2 ?_ ?_
      · filter_upwards [eventually_ge_atTop 8, hr_band] with n hn8 hband
        have hn1 : 1 ≤ n := by omega
        have hsqrt_gt2 : 2 < Real.sqrt n := by
          rw [Real.lt_sqrt (by norm_num)]
          exact_mod_cast (by omega : 4 < n)
        have hlog_gt2 : 2 < Real.log (n : ℝ) := two_lt_log_of_ge_eight hn8
        have hband_min : (Real.sqrt n - 1) * Real.log (n : ℝ) ≤ (rowCountMinNat (r n) : ℝ) := by
          obtain ⟨i₀, hi₀⟩ := exists_eq_rowCountMin hn1 (r n)
          rw [rowCountMinNat_eq hn1, ← hi₀]
          exact (hband i₀).1
        have hrMin_pos : 0 < (rowCountMinNat (r n) : ℝ) :=
          lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hband_min
        have hminmax : (rowCountMinNat (r n) : ℝ) ≤ (rowCountMaxNat (r n) : ℝ) := by
          rw [rowCountMinNat_eq hn1, rowCountMaxNat_eq hn1]
          exact_mod_cast rowCountMin_le_rowCountMax hn1 (r n)
        have hdiff_nn : 0 ≤ 1 / (rowCountMinNat (r n) : ℝ) - 1 / (rowCountMaxNat (r n) : ℝ) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le hrMin_pos hminmax)
        exact div_nonneg hdiff_nn (by positivity)
      · filter_upwards [eventually_ge_atTop 8, hr_band] with n hn8 hband
        have hn1 : 1 ≤ n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hsqrt_gt2 : 2 < Real.sqrt n := by
          rw [Real.lt_sqrt (by norm_num)]
          exact_mod_cast (by omega : 4 < n)
        have hsqrt_pos : 0 < Real.sqrt n := by linarith
        have hlog_gt2 : 2 < Real.log (n : ℝ) := two_lt_log_of_ge_eight hn8
        have hband_min : (Real.sqrt n - 1) * Real.log (n : ℝ) ≤ (rowCountMinNat (r n) : ℝ) := by
          obtain ⟨i₀, hi₀⟩ := exists_eq_rowCountMin hn1 (r n)
          rw [rowCountMinNat_eq hn1, ← hi₀]
          exact (hband i₀).1
        have hband_max : (rowCountMaxNat (r n) : ℝ) ≤ (Real.sqrt n + 1) * Real.log (n : ℝ) := by
          obtain ⟨i₁, hi₁⟩ := exists_eq_rowCountMax hn1 (r n)
          rw [rowCountMaxNat_eq hn1, ← hi₁]
          exact (hband i₁).2
        have hlow_pos : 0 < (Real.sqrt n - 1) * Real.log (n : ℝ) :=
          mul_pos (by linarith) (by linarith)
        have hminmax : (rowCountMinNat (r n) : ℝ) ≤ (rowCountMaxNat (r n) : ℝ) := by
          rw [rowCountMinNat_eq hn1, rowCountMaxNat_eq hn1]
          exact_mod_cast rowCountMin_le_rowCountMax hn1 (r n)
        have hrMin_pos : 0 < (rowCountMinNat (r n) : ℝ) := lt_of_lt_of_le hlow_pos hband_min
        have hrMax_pos : 0 < (rowCountMaxNat (r n) : ℝ) := lt_of_lt_of_le hrMin_pos hminmax
        have hdiff_le : 1 / (rowCountMinNat (r n) : ℝ) - 1 / (rowCountMaxNat (r n) : ℝ) ≤
            2 / ((Real.sqrt n - 1) ^ 2 * Real.log (n : ℝ)) := by
          have hgap : (rowCountMaxNat (r n) : ℝ) - (rowCountMinNat (r n) : ℝ) ≤
              2 * Real.log (n : ℝ) := by linarith
          have hprod_ge : ((Real.sqrt n - 1) * Real.log (n : ℝ)) ^ 2 ≤
              (rowCountMinNat (r n) : ℝ) * (rowCountMaxNat (r n) : ℝ) := by
            have h1 : (Real.sqrt n - 1) * Real.log (n : ℝ) ≤ (rowCountMaxNat (r n) : ℝ) :=
              hband_min.trans hminmax
            calc ((Real.sqrt n - 1) * Real.log (n : ℝ)) ^ 2
                = ((Real.sqrt n - 1) * Real.log (n : ℝ)) *
                    ((Real.sqrt n - 1) * Real.log (n : ℝ)) := sq _
              _ ≤ (rowCountMinNat (r n) : ℝ) * (rowCountMaxNat (r n) : ℝ) :=
                  mul_le_mul hband_min h1 hlow_pos.le hrMin_pos.le
          have hden_pos : 0 < ((Real.sqrt n - 1) * Real.log (n : ℝ)) ^ 2 := sq_pos_of_pos hlow_pos
          calc 1 / (rowCountMinNat (r n) : ℝ) - 1 / (rowCountMaxNat (r n) : ℝ)
              = ((rowCountMaxNat (r n) : ℝ) - (rowCountMinNat (r n) : ℝ)) /
                  ((rowCountMinNat (r n) : ℝ) * (rowCountMaxNat (r n) : ℝ)) := by
                field_simp
            _ ≤ (2 * Real.log (n : ℝ)) /
                  ((Real.sqrt n - 1) * Real.log (n : ℝ)) ^ 2 :=
                div_le_div₀ (by positivity) hgap hden_pos hprod_ge
            _ = 2 / ((Real.sqrt n - 1) ^ 2 * Real.log (n : ℝ)) := by
                field_simp [(by linarith : Real.log (n : ℝ) ≠ 0)]
        have hdiv_n : (1 / (rowCountMinNat (r n) : ℝ) - 1 / (rowCountMaxNat (r n) : ℝ)) /
            (1 / (n : ℝ)) =
            (1 / (rowCountMinNat (r n) : ℝ) - 1 / (rowCountMaxNat (r n) : ℝ)) * (n : ℝ) := by
          field_simp
        rw [hdiv_n]
        calc (1 / (rowCountMinNat (r n) : ℝ) - 1 / (rowCountMaxNat (r n) : ℝ)) * (n : ℝ)
            ≤ (2 / ((Real.sqrt n - 1) ^ 2 * Real.log (n : ℝ))) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hdiff_le hn_pos.le
          _ = (2 / ((Real.sqrt n - 1) ^ 2 * Real.log (n : ℝ))) * (Real.sqrt n) ^ 2 := by
              rw [Real.sq_sqrt hn_pos.le]
          _ = (2 / (1 - 1 / Real.sqrt n) ^ 2) * (1 / Real.log (n : ℝ)) := by
              field_simp [hsqrt_pos.ne', (by linarith : Real.sqrt n - 1 ≠ 0),
                (by linarith : Real.log (n : ℝ) ≠ 0)]
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exfalso
      exact absurd h0 (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))

private lemma r_cond_of_binary {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {r : ∀ n, Fin n → ℕ}
    {X Z : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, IsConstrainedRandomMatrix (P n) hn (r n) (X n) (Z n))
    (hZ_one : ∀ᶠ n in atTop, ∀ i j : Fin n, ∀ᵐ ω ∂(P n), Z n ω i j = 1)
    (h1 : (fun n : ℕ ↦ 1 / (rowCountMinNat (r n) : ℝ)) =o[atTop]
      fun n : ℕ ↦ 1 / Real.sqrt n)
    (h2 : (fun n : ℕ ↦ 1 / (rowCountMinNat (r n) : ℝ) - 1 / (rowCountMaxNat (r n) : ℝ)) =o[atTop]
      fun n : ℕ ↦ 1 / (n : ℝ)) :
    (fun n : ℕ ↦
        firstEntrySqMean (P n) (Z n) /
          ((firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ))) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) ∧
    (fun n : ℕ ↦
        firstEntrySqMean (P n) (Z n) /
          ((firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ)) -
            1 / (rowCountMaxNat (r n) : ℝ)) =o[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  obtain ⟨hν, hδ⟩ := ae_one_implies_firstEntryMean_one h_ens hZ_one
  refine ⟨h1.congr' ?_ EventuallyEq.rfl, h2.congr' ?_ EventuallyEq.rfl⟩
  · filter_upwards [hν, hδ] with n hν_n hδ_n
    simp [hν_n, hδ_n]
  · filter_upwards [hν, hδ] with n hν_n hδ_n
    simp [hν_n, hδ_n]

namespace IsConstrainedRandomMatrix

/-- **$0$--$1$ logarithmic-band $L^2$-convergence (Section 1, lines 394--395)**:
for $0$--$1$ matrices ($Z_{i,j} = 1$ a.s.) whose row counts eventually lie in
$[(\sqrt{n}-1)\log n, (\sqrt{n}+1)\log n]$, $\mathbb{E}[(T_n/\mu_n - 1)^2] \to 0$. -/
theorem tendsto_L2_logBand_binary {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {r : ∀ n, Fin n → ℕ}
    {X Z : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, IsConstrainedRandomMatrix (P n) hn (r n) (X n) (Z n))
    (hZ_one : ∀ᶠ n in atTop, ∀ i j : Fin n, ∀ᵐ ω ∂(P n), Z n ω i j = 1)
    (hr_band : ∀ᶠ n in atTop, ∀ i : Fin n,
      (Real.sqrt n - 1) * Real.log n ≤ (r n i : ℝ) ∧
        (r n i : ℝ) ≤ (Real.sqrt n + 1) * Real.log n) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, ((X n ω ⊙ Z n ω).permanent /
        constrainedMean (r n) (firstEntryMean (P n) (Z n)) - 1) ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := isLittleO_inv_rowCountMin_of_logBand hr_band
  obtain ⟨hc1, hc2⟩ := r_cond_of_binary h_ens hZ_one h1 h2
  exact tendsto_L2_perm_div_constrainedMean h_ens hc1 hc2

/-- **$0$--$1$ logarithmic-band weak law of large numbers (Section 1, lines 394--395)**:
for $0$--$1$ matrices ($Z_{i,j} = 1$ a.s.) whose row counts eventually lie in
$[(\sqrt{n}-1)\log n, (\sqrt{n}+1)\log n]$,
$\mathbb{P}(|T_n / \mu_n - 1| \ge \varepsilon) \to 0$ for every $\varepsilon > 0$. -/
theorem tendsto_wlln_logBand_binary {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {r : ∀ n, Fin n → ℕ}
    {X Z : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, IsConstrainedRandomMatrix (P n) hn (r n) (X n) (Z n))
    (hZ_one : ∀ᶠ n in atTop, ∀ i j : Fin n, ∀ᵐ ω ∂(P n), Z n ω i j = 1)
    (hr_band : ∀ᶠ n in atTop, ∀ i : Fin n,
      (Real.sqrt n - 1) * Real.log n ≤ (r n i : ℝ) ∧
        (r n i : ℝ) ≤ (Real.sqrt n + 1) * Real.log n)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (P n).real {ω | ε ≤ |(X n ω ⊙ Z n ω).permanent /
        constrainedMean (r n) (firstEntryMean (P n) (Z n)) - 1|})
      atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := isLittleO_inv_rowCountMin_of_logBand hr_band
  obtain ⟨hc1, hc2⟩ := r_cond_of_binary h_ens hZ_one h1 h2
  exact tendsto_wlln_perm_div_constrainedMean h_ens hc1 hc2 hε

end IsConstrainedRandomMatrix

/-- **Homogeneous equivalence (Section 1, line 395)**:
for a positive row-count sequence $r_0(n) \ge 1$, the asymptotic condition `(\ref{r_cond})` in the
homogeneous $0$--$1$ case holds if and only if $r_0(n) / \sqrt{n} \to \infty$. -/
theorem homogeneous_r_cond_iff {r₀ : ℕ → ℕ} (hr₀ : ∀ᶠ n in atTop, 1 ≤ r₀ n) :
    ((fun n : ℕ ↦ 1 / (r₀ n : ℝ)) =o[atTop] (fun n : ℕ ↦ 1 / Real.sqrt n) ∧
        (fun n : ℕ ↦ 1 / (r₀ n : ℝ) - 1 / (r₀ n : ℝ)) =o[atTop] (fun n : ℕ ↦ 1 / (n : ℝ))) ↔
      Tendsto (fun n : ℕ ↦ (r₀ n : ℝ) / Real.sqrt n) atTop atTop := by
  have htriv : (fun n : ℕ ↦ 1 / (r₀ n : ℝ) - 1 / (r₀ n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    simp
  rw [and_iff_left htriv]
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ge_atTop 1] with n hn h0
    exfalso
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hpos : 0 < 1 / Real.sqrt n := one_div_pos.mpr hsqrt_pos
    linarith)]
  have hratio_eq : (fun n : ℕ ↦ (1 / (r₀ n : ℝ)) / (1 / Real.sqrt n)) =ᶠ[atTop]
      fun n : ℕ ↦ ((r₀ n : ℝ) / Real.sqrt n)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1, hr₀] with n hn1 hr_n
    have hr_pos : 0 < (r₀ n : ℝ) := Nat.cast_pos.mpr hr_n
    have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    field_simp
  rw [tendsto_congr' hratio_eq]
  have hpos_ev : ∀ᶠ n in atTop, 0 < (r₀ n : ℝ) / Real.sqrt n := by
    filter_upwards [eventually_ge_atTop 1, hr₀] with n hn1 hr_n
    have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    have hr_pos : 0 < (r₀ n : ℝ) := Nat.cast_pos.mpr hr_n
    positivity
  refine ⟨fun h ↦ ?_, fun h ↦ tendsto_inv_atTop_zero.comp h⟩
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hball := (Metric.tendsto_nhds.mp h) M⁻¹ (inv_pos.mpr hM_pos)
  filter_upwards [hball, hpos_ev] with n hn hpos
  have hlt : ((r₀ n : ℝ) / Real.sqrt n)⁻¹ < M⁻¹ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hpos)] at hn
    exact hn
  have hgt : M < (r₀ n : ℝ) / Real.sqrt n :=
    (inv_lt_inv₀ hpos hM_pos).mp hlt
  exact (le_max_left B 1).trans hgt.le

private lemma r_cond_of_homogeneous_binary {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {r : ∀ n, Fin n → ℕ} {r₀ : ℕ → ℕ}
    {X Z : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, IsConstrainedRandomMatrix (P n) hn (r n) (X n) (Z n))
    (hr_const : ∀ᶠ n in atTop, ∀ i : Fin n, r n i = r₀ n)
    (hZ_one : ∀ᶠ n in atTop, ∀ i j : Fin n, ∀ᵐ ω ∂(P n), Z n ω i j = 1)
    (hr_grow : Tendsto (fun n : ℕ ↦ (r₀ n : ℝ) / Real.sqrt n) atTop atTop) :
    (fun n : ℕ ↦
        firstEntrySqMean (P n) (Z n) /
          ((firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ))) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) ∧
    (fun n : ℕ ↦
        firstEntrySqMean (P n) (Z n) /
          ((firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ)) -
            1 / (rowCountMaxNat (r n) : ℝ)) =o[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  have hr_ge1 : ∀ᶠ n in atTop, 1 ≤ r₀ n := by
    filter_upwards [eventually_ge_atTop 1, h_ens, hr_const] with n hn1 hmat hrc
    have hbd1 := ((hmat hn1).2.1 ⟨0, hn1⟩).1
    rwa [hrc ⟨0, hn1⟩] at hbd1
  obtain ⟨h1_r0, _⟩ := (homogeneous_r_cond_iff hr_ge1).mpr hr_grow
  have hrMin_eq : ∀ᶠ n in atTop, rowCountMinNat (r n) = r₀ n := by
    filter_upwards [eventually_ge_atTop 1, hr_const] with n hn1 hrc
    rw [rowCountMinNat_eq hn1, show r n = fun _ ↦ r₀ n from funext hrc, rowCountMin_const]
  have hrMax_eq : ∀ᶠ n in atTop, rowCountMaxNat (r n) = r₀ n := by
    filter_upwards [eventually_ge_atTop 1, hr_const] with n hn1 hrc
    rw [rowCountMaxNat_eq hn1, show r n = fun _ ↦ r₀ n from funext hrc, rowCountMax_const]
  have h1 : (fun n : ℕ ↦ 1 / (rowCountMinNat (r n) : ℝ)) =o[atTop]
      fun n : ℕ ↦ 1 / Real.sqrt n := by
    refine h1_r0.congr' ?_ EventuallyEq.rfl
    filter_upwards [hrMin_eq] with n hn
    rw [hn]
  have h2 : (fun n : ℕ ↦ 1 / (rowCountMinNat (r n) : ℝ) - 1 / (rowCountMaxNat (r n) : ℝ)) =o[atTop]
      fun n : ℕ ↦ 1 / (n : ℝ) := by
    have hzero : (fun _ : ℕ ↦ (0 : ℝ)) =o[atTop] fun n : ℕ ↦ 1 / (n : ℝ) := isLittleO_zero _ _
    refine hzero.congr' ?_ EventuallyEq.rfl
    filter_upwards [hrMin_eq, hrMax_eq] with n hmin hmax
    simp [hmin, hmax]
  exact r_cond_of_binary h_ens hZ_one h1 h2

namespace IsConstrainedRandomMatrix

/-- **Homogeneous $0$--$1$ $L^2$-convergence (Section 1, line 395)**:
if $Z_{i,j} = 1$ a.s., $r_i = r_0(n)$ for all $i$, and $r_0(n) / \sqrt{n} \to \infty$, then
$\mathbb{E}[(T_n / \mu_n - 1)^2] \to 0$. -/
theorem tendsto_L2_homogeneous_binary {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {r : ∀ n, Fin n → ℕ} {r₀ : ℕ → ℕ}
    {X Z : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, IsConstrainedRandomMatrix (P n) hn (r n) (X n) (Z n))
    (hr_const : ∀ᶠ n in atTop, ∀ i : Fin n, r n i = r₀ n)
    (hZ_one : ∀ᶠ n in atTop, ∀ i j : Fin n, ∀ᵐ ω ∂(P n), Z n ω i j = 1)
    (hr_grow : Tendsto (fun n : ℕ ↦ (r₀ n : ℝ) / Real.sqrt n) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, ((X n ω ⊙ Z n ω).permanent /
        constrainedMean (r n) (firstEntryMean (P n) (Z n)) - 1) ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  obtain ⟨hc1, hc2⟩ := r_cond_of_homogeneous_binary h_ens hr_const hZ_one hr_grow
  exact tendsto_L2_perm_div_constrainedMean h_ens hc1 hc2

/-- **Homogeneous $0$--$1$ weak law of large numbers (Abstract & Section 1, line 395)**:
if $Z_{i,j} = 1$ a.s., $r_i = r_0(n)$ for all $i$, and $r_0(n) / \sqrt{n} \to \infty$, then for
every $\varepsilon > 0$, $\mathbb{P}(|T_n / \mu_n - 1| \ge \varepsilon) \to 0$ where
$\mu_n = r_0(n)^n \frac{n!}{n^n}$ is the van der Waerden bound. -/
theorem tendsto_wlln_homogeneous_binary {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {r : ∀ n, Fin n → ℕ} {r₀ : ℕ → ℕ}
    {X Z : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, IsConstrainedRandomMatrix (P n) hn (r n) (X n) (Z n))
    (hr_const : ∀ᶠ n in atTop, ∀ i : Fin n, r n i = r₀ n)
    (hZ_one : ∀ᶠ n in atTop, ∀ i j : Fin n, ∀ᵐ ω ∂(P n), Z n ω i j = 1)
    (hr_grow : Tendsto (fun n : ℕ ↦ (r₀ n : ℝ) / Real.sqrt n) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (P n).real {ω | ε ≤ |(X n ω ⊙ Z n ω).permanent /
        constrainedMean (r n) (firstEntryMean (P n) (Z n)) - 1|})
      atTop (𝓝 0) := by
  obtain ⟨hc1, hc2⟩ := r_cond_of_homogeneous_binary h_ens hr_const hZ_one hr_grow
  exact tendsto_wlln_perm_div_constrainedMean h_ens hc1 hc2 hε

end IsConstrainedRandomMatrix

/-- **van der Waerden lower bound for regular nonnegative matrices (Section 1, line 363)**:
if every row sum and column sum of an entrywise nonnegative $n \times n$ matrix $A$ equals
$r \ge 1$, then $\frac{1}{r} A$ is doubly stochastic and
$r^n \frac{n!}{n^n} = \mu_n \le \mathrm{per}(A)$. -/
theorem homogeneous_doublyStochastic_permanent_ge_constrainedMean {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA_nn : ∀ i j : Fin n, 0 ≤ A i j)
    (hA_row : ∀ i : Fin n, ∑ j : Fin n, A i j = (r : ℝ))
    (hA_col : ∀ j : Fin n, ∑ i : Fin n, A i j = (r : ℝ)) :
    constrainedMean (fun _ : Fin n ↦ r) 1 ≤ A.permanent := by
  rw [constrainedMean_const_one]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let D : Matrix (Fin n) (Fin n) ℝ := (r : ℝ)⁻¹ • A
  have hD_mem : D ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (hA_nn i j), fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [D, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hA_row i,
        inv_mul_cancel₀ hr_pos.ne']
    · simp only [D, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hA_col j,
        inv_mul_cancel₀ hr_pos.ne']
  have hvdw := Matrix.permanent_ge_factorial_div_pow_of_mem_doublyStochastic hD_mem
  simp only [Fintype.card_fin, D, Matrix.permanent_smul, inv_pow] at hvdw
  have hrn_pos : (0 : ℝ) < (r : ℝ) ^ n := pow_pos hr_pos n
  calc (r : ℝ) ^ n * ((n.factorial : ℝ) / (n : ℝ) ^ n)
      ≤ (r : ℝ) ^ n * (((r : ℝ) ^ n)⁻¹ * A.permanent) :=
        mul_le_mul_of_nonneg_left hvdw hrn_pos.le
    _ = A.permanent := by
        rw [← mul_assoc, mul_inv_cancel₀ hrn_pos.ne', one_mul]

/-- **van der Waerden lower bound for $r$-regular $0$--$1$ matrices**:
every matrix in `constrainedBinaryMatrices n (fun _ ↦ r)` (`1 ≤ r`) whose column sums also
equal $r$ has permanent at least $\mu_n = r^n \frac{n!}{n^n}$. -/
theorem constrainedBinaryMatrices_doublyRegular_permanent_ge {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ constrainedBinaryMatrices n (fun _ ↦ r))
    (hA_col : ∀ j : Fin n, ∑ i : Fin n, A i j = (r : ℝ)) :
    constrainedMean (fun _ : Fin n ↦ r) 1 ≤ A.permanent := by
  have hmem := mem_constrainedBinaryMatrices_iff.mp hA
  have hA_nn : ∀ i j : Fin n, 0 ≤ A i j := fun i j ↦ by
    rcases (mem_rowBinaryVectors_iff.mp (hmem i)).1 j with h0 | h0 <;> simp [h0]
  have hA_row : ∀ i : Fin n, ∑ j : Fin n, A i j = (r : ℝ) := fun i ↦ by
    have hrow := mem_rowBinaryVectors_iff.mp (hmem i)
    calc ∑ j : Fin n, A i j
        = ∑ j : Fin n, (if A i j = 1 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rcases hrow.1 j with h0 | h0 <;> simp [h0]
      _ = ((Finset.univ.filter fun j : Fin n ↦ A i j = 1).card : ℝ) := by
          simp
      _ = (r : ℝ) := by exact_mod_cast hrow.2
  exact homogeneous_doublyStochastic_permanent_ge_constrainedMean hr hA_nn hA_row hA_col

end ExamplesAndVanDerWaerden

end Papers.arxiv_2112_05627
