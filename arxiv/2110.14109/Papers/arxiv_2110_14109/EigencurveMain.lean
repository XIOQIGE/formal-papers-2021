module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Haishan Ye, Tong Zhang,
   "Eigencurve: Optimal Learning Rate Schedule for SGD on Quadratic Objectives with Skewed
   Hessian Spectrums", arXiv:2110.14109 (v1), https://arxiv.org/abs/2110.14109. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14109.EigencurveBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Eigencurve Theorems, Power-Law Optimality, and Worst-Case Bounds

Formalizes `thm:main_1` (`main.tex:605-619`, `3118-3147`), `cor:optimal` (`main.tex:640-657`,
`3149-3430`), `cor:main` (`main.tex:660-686`), and the skewed-spectrum example
(`main.tex:622-628`). Practical schedules, EMA equivalence, half-open bin counterexamples, and
joint non-degenerate Rademacher SGD witnesses live in `SchedulesAndWitnesses.lean`.

All declarations reside in `namespace Papers.arxiv_2110_14109` and require only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `expectedExcessRisk_eigencurve_main_le`, `expectedExcessRisk_eigencurve_main_eq_le`,
  `eigencurveCeilBreakpoints`, `expectedExcessRisk_eigencurve_ceil_le`,
  `skewed_example_lt_four`: main Eigencurve convergence theorems (`thm:main_1`).
* `powerLawDensity`, `powerLawDensity_integral_eq`,
  `expectedExcessRisk_eigencurve_optimal_powerLaw`: minimax optimality under power-law spectrum
  (`cor:optimal`).
* `sum_sqrt_eigencurveBinCount_sq_le`, `sum_sqrt_eigencurveBinCount_sq_eq_iff`,
  `expectedExcessRisk_eigencurve_worstCase_le`, `expectedExcessRisk_eigencurve_worstCase_logb_le`:
  worst-case Cauchy-Schwarz optimality and `O(d log κ / T)` bound (`cor:main`).

## Source correspondence

* Section 3 (`main.tex:605-686`): `thm:main_1`, `cor:optimal`, `cor:main`.
* Appendix E (`main.tex:3118-3430`): proofs of `thm:main_1` and `cor:optimal`.
-/

public section

namespace Papers.arxiv_2110_14109

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### Main Eigencurve convergence theorem (`thm:main_1`) -/

section MainTheorem

private lemma eigencurveBinCount_zero_pos_of_posDef {d : ℕ} [NeZero d]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    0 < eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
      (eigencurveIntervalCount (hessianCondNum hH.1)) 0 :=
  eigencurveBinCount_zero_pos (hessianMinEig_pos hH)
    (eigencurveIntervalCount (hessianCondNum hH.1))
    (exists_eigenvalues_eq_hessianMinEig hH.1)

private lemma sum_eigencurveBinCount_of_posDef {d : ℕ} [NeZero d]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    ∑ i ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
      eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)) i = d := by
  have hμ := hessianMinEig_pos hH
  have hκ : hessianMaxEig hH.1 / hessianMinEig hH.1 ≤
      (2 : ℝ) ^ eigencurveIntervalCount (hessianCondNum hH.1) := by
    rw [← hessianCondNum_def]
    exact condNum_le_two_pow_eigencurveIntervalCount (one_le_hessianCondNum hH)
  have hL_upper : hessianMaxEig hH.1 ≤
      hessianMinEig hH.1 * (2 : ℝ) ^ eigencurveIntervalCount (hessianCondNum hH.1) :=
    (div_le_iff₀' hμ).mp hκ
  exact sum_eigencurveBinCount_eq hμ (eigencurveIntervalCount_pos _)
    (hessianMinEig_le_eigenvalues hH.1)
    fun j ↦ (eigenvalues_le_hessianMaxEig hH.1 j).trans hL_upper

private lemma sum_sqrt_pos_of_zero_pos (s : ℕ → ℕ) {I_max : ℕ} (hI : 0 < I_max)
    (hs0 : 0 < s 0) :
    0 < ∑ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ) := by
  have h0_mem : 0 ∈ Finset.range I_max := Finset.mem_range.mpr hI
  have h0_pos : 0 < Real.sqrt (s 0 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hs0)
  have h0_le : Real.sqrt (s 0 : ℝ) ≤ ∑ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ) :=
    Finset.single_le_sum (fun i _ ↦ Real.sqrt_nonneg (s i : ℝ)) h0_mem
  linarith

private lemma expectedQuadraticObj_sub_nonneg {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {b w_star : Fin d → ℝ} (hw : H *ᵥ w_star = b) (w : Fin d → ℝ) :
    0 ≤ expectedQuadraticObj H b w - expectedQuadraticObj H b w_star := by
  rw [expectedQuadraticObj_sub_eq hH.1 hw w]
  refine mul_nonneg (by norm_num) ?_
  simpa [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (w - w_star)

private lemma eigencurve_main_algebra {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {bp : ℕ → ℕ} (hbp0 : bp 0 = 0) {T : ℕ} (hT : 0 < T)
    (hdelta : ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
      eigencurveIdealDelta (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)))
        (eigencurveIntervalCount (hessianCondNum hH.1)) T i ≤
        ((bp (i + 1) - bp i : ℕ) : ℝ)) :
    0 < bp 1 ∧
    (hessianCondNum hH.1 / (bp 1 : ℝ)) ^ 2 ≤
      hessianCondNum hH.1 ^ 2 *
        (∑ i ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
          Real.sqrt (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
            (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ)) ^ 2 /
        ((eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
          (eigencurveIntervalCount (hessianCondNum hH.1)) 0 : ℝ) * (T : ℝ) ^ 2) ∧
    hessianMinEig hH.1 * ∑ i_tilde ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
        ((2 : ℝ) ^ (i_tilde + 1) *
          (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
            (eigencurveIntervalCount (hessianCondNum hH.1)) i_tilde : ℝ)) /
          (hessianMaxEig hH.1 + hessianMinEig hH.1 *
            ∑ j ∈ Finset.range (i_tilde + 1),
              ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j) ≤
      2 * (∑ i ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
        Real.sqrt (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
          (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ)) ^ 2 / (T : ℝ) := by
  let μ := hessianMinEig hH.1
  let L := hessianMaxEig hH.1
  let I_max := eigencurveIntervalCount (hessianCondNum hH.1)
  let s := eigencurveBinCount μ hH.1.eigenvalues I_max
  let S : ℝ := ∑ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ)
  have hμ : 0 < μ := hessianMinEig_pos hH
  have hL : 0 < L := hessianMaxEig_pos hH
  have hI : 0 < I_max := eigencurveIntervalCount_pos _
  have hs0_pos : 0 < s 0 := eigencurveBinCount_zero_pos_of_posDef hH
  have hS_pos : 0 < S := sum_sqrt_pos_of_zero_pos s hI hs0_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdelta0 : eigencurveIdealDelta s I_max T 0 ≤ (bp 1 : ℝ) := by
    simpa [hbp0] using hdelta 0 hI
  have hdelta0_pos : 0 < eigencurveIdealDelta s I_max T 0 := by
    rw [eigencurveIdealDelta_def]
    have hs0_r : (0 : ℝ) < (s 0 : ℝ) := by exact_mod_cast hs0_pos
    positivity
  have hbp1 : 0 < bp 1 := by
    have hpos : (0 : ℝ) < (bp 1 : ℝ) := lt_of_lt_of_le hdelta0_pos hdelta0
    exact_mod_cast hpos
  have hbp1_pos : (0 : ℝ) < (bp 1 : ℝ) := by exact_mod_cast hbp1
  have hκ_nonneg : 0 ≤ hessianCondNum hH.1 := le_trans zero_le_one (one_le_hessianCondNum hH)
  have hbias : (hessianCondNum hH.1 / (bp 1 : ℝ)) ^ 2 ≤
      hessianCondNum hH.1 ^ 2 * S ^ 2 / ((s 0 : ℝ) * (T : ℝ) ^ 2) := by
    have hinv : 1 / (bp 1 : ℝ) ≤ 1 / eigencurveIdealDelta s I_max T 0 :=
      one_div_le_one_div_of_le hdelta0_pos hdelta0
    have hdiv : hessianCondNum hH.1 / (bp 1 : ℝ) ≤
        hessianCondNum hH.1 / eigencurveIdealDelta s I_max T 0 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hκ_nonneg
    have hsq := pow_le_pow_left₀ (div_nonneg hκ_nonneg hbp1_pos.le) hdiv 2
    refine hsq.trans_eq ?_
    rw [eigencurveIdealDelta_def]
    have hsq_s0 : Real.sqrt (s 0 : ℝ) ^ 2 = (s 0 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hsqrt_ne : Real.sqrt (s 0 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hs0_pos)).ne'
    dsimp only [S]
    field_simp [hS_pos.ne', hT_pos.ne', hsqrt_ne]
    rw [hsq_s0]
    ring
  have hvar : μ * ∑ i_tilde ∈ Finset.range I_max,
      ((2 : ℝ) ^ (i_tilde + 1) * (s i_tilde : ℝ)) /
        (L + μ * ∑ j ∈ Finset.range (i_tilde + 1),
          ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j) ≤
      2 * S ^ 2 / (T : ℝ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ i_tilde ∈ Finset.range I_max,
        μ * (((2 : ℝ) ^ (i_tilde + 1) * (s i_tilde : ℝ)) /
          (L + μ * ∑ j ∈ Finset.range (i_tilde + 1),
            ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j)) ≤
          2 * Real.sqrt (s i_tilde : ℝ) * S / (T : ℝ) := by
      intro i_tilde hi_mem
      have hi_lt : i_tilde < I_max := Finset.mem_range.mp hi_mem
      by_cases hsi : s i_tilde = 0
      · simp [hsi]
      · have hsi_pos : 0 < s i_tilde := Nat.pos_of_ne_zero hsi
        have hsi_r : (0 : ℝ) < (s i_tilde : ℝ) := by exact_mod_cast hsi_pos
        have hsqrt_pos : 0 < Real.sqrt (s i_tilde : ℝ) := Real.sqrt_pos.mpr hsi_r
        have hdi_pos : 0 < eigencurveIdealDelta s I_max T i_tilde := by
          rw [eigencurveIdealDelta_def]
          positivity
        have hsum_single : ((bp (i_tilde + 1) - bp i_tilde : ℕ) : ℝ) * (2 : ℝ) ^ i_tilde ≤
            ∑ j ∈ Finset.range (i_tilde + 1),
              ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j :=
          Finset.single_le_sum (f := fun j ↦ ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j)
            (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self i_tilde))
        have hden_lo : μ * (2 : ℝ) ^ i_tilde * eigencurveIdealDelta s I_max T i_tilde ≤
            L + μ * ∑ j ∈ Finset.range (i_tilde + 1),
              ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j := by
          have h1 : eigencurveIdealDelta s I_max T i_tilde * (2 : ℝ) ^ i_tilde ≤
              ((bp (i_tilde + 1) - bp i_tilde : ℕ) : ℝ) * (2 : ℝ) ^ i_tilde :=
            mul_le_mul_of_nonneg_right (hdelta i_tilde hi_lt) (by positivity)
          nlinarith [hsum_single, h1]
        have hden_pos : 0 < μ * (2 : ℝ) ^ i_tilde * eigencurveIdealDelta s I_max T i_tilde := by
          positivity
        have hfrac_le :
            μ * (((2 : ℝ) ^ (i_tilde + 1) * (s i_tilde : ℝ)) /
              (L + μ * ∑ j ∈ Finset.range (i_tilde + 1),
                ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j)) ≤
              μ * (((2 : ℝ) ^ (i_tilde + 1) * (s i_tilde : ℝ)) /
                (μ * (2 : ℝ) ^ i_tilde * eigencurveIdealDelta s I_max T i_tilde)) := by
          simp only [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (inv_anti₀ hden_pos hden_lo) (by positivity)) hμ.le
        refine hfrac_le.trans_eq ?_
        rw [eigencurveIdealDelta_def]
        dsimp only [S]
        have hS_ne : (∑ i' ∈ Finset.range I_max, Real.sqrt (s i' : ℝ)) ≠ 0 := hS_pos.ne'
        rw [pow_succ]
        field_simp [hμ.ne', hS_ne, hT_pos.ne', hsqrt_pos.ne']
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
    change 2 * S * S / (T : ℝ) = 2 * S ^ 2 / (T : ℝ)
    ring
  exact ⟨hbp1, hbias, hvar⟩

/-- Main convergence guarantee for Eigencurve (`thm:main_1`, `main.tex:605-619`, `3118-3147`)
for any monotone integer breakpoint schedule dominating `eigencurveIdealDelta`. -/
theorem expectedExcessRisk_eigencurve_main_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {b w_star : Fin d → ℝ}
    (hw : H *ᵥ w_star = b) (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (bp : ℕ → ℕ) (w₀ : Fin d → ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i)
    (hbp0 : bp 0 = 0) (hmono : Monotone bp) (σ : ℝ) (T : ℕ) (hT : 0 < T)
    (hbpT : bp (eigencurveIntervalCount (hessianCondNum hH.1)) ≤ T + 1)
    (hdelta : ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
      eigencurveIdealDelta (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)))
        (eigencurveIntervalCount (hessianCondNum hH.1)) T i ≤
        ((bp (i + 1) - bp i : ℕ) : ℝ))
    (hvar : ∀ τ ≤ T, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ) (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ τ)).PosSemidef) :
    ∫ ω, (expectedQuadraticObj H b (sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ (T + 1)) -
        expectedQuadraticObj H b w_star) ∂P ≤
      (expectedQuadraticObj H b w₀ - expectedQuadraticObj H b w_star) *
        (hessianCondNum hH.1 ^ 2 *
          (∑ i ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
            Real.sqrt (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
              (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ)) ^ 2 /
          ((eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
            (eigencurveIntervalCount (hessianCondNum hH.1)) 0 : ℝ) * (T : ℝ) ^ 2)) +
      15 * (∑ i ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
          Real.sqrt (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
            (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ)) ^ 2 /
        (T : ℝ) * σ ^ 2 := by
  obtain ⟨hbp1, hbias, hvar_sum⟩ := eigencurve_main_algebra hH hbp0 hT hdelta
  have hinv_p := expectedExcessRisk_eigencurve_le P hH hw H_samp b_samp bp w₀
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean hbp0 hmono hbp1 σ T hbpT hvar
  have hobj_nonneg := expectedQuadraticObj_sub_nonneg hH hw w₀
  have h1 := mul_le_mul_of_nonneg_left hbias hobj_nonneg
  have h2 : (15 / 2 : ℝ) * σ ^ 2 * hessianMinEig hH.1 *
      ∑ i_tilde ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
        ((2 : ℝ) ^ (i_tilde + 1) *
          (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
            (eigencurveIntervalCount (hessianCondNum hH.1)) i_tilde : ℝ)) /
          (hessianMaxEig hH.1 + hessianMinEig hH.1 *
            ∑ j ∈ Finset.range (i_tilde + 1),
              ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j) ≤
      15 * (∑ i ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
          Real.sqrt (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
            (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ)) ^ 2 /
        (T : ℝ) * σ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hvar_sum (show 0 ≤ (15 / 2 : ℝ) * σ ^ 2 by positivity)
    refine hm.trans_eq' ?_ |>.trans_eq ?_
    · ring
    · ring
  exact hinv_p.trans (add_le_add h1 h2)

private lemma bp_eq_sum_diff {bp : ℕ → ℕ} (hbp0 : bp 0 = 0) (hmono : Monotone bp) (n : ℕ) :
    (bp n : ℝ) = ∑ i ∈ Finset.range n, ((bp (i + 1) - bp i : ℕ) : ℝ) := by
  induction n with
  | zero => simp [hbp0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_sub (hmono (Nat.le_succ k))]
    ring

private lemma sum_eigencurveIdealDelta (s : ℕ → ℕ) {I_max T : ℕ} (hI : 0 < I_max)
    (hs0 : 0 < s 0) :
    ∑ i ∈ Finset.range I_max, eigencurveIdealDelta s I_max T i = (T : ℝ) := by
  have hS : 0 < ∑ i' ∈ Finset.range I_max, Real.sqrt (s i' : ℝ) :=
    sum_sqrt_pos_of_zero_pos s hI hs0
  simp_rw [eigencurveIdealDelta_def, ← Finset.sum_mul, ← Finset.sum_div]
  rw [div_self hS.ne', one_mul]

/-- Exact-allocation specialization of `thm:main_1` when `(bp (i + 1) - bp i : ℝ)` matches
`eigencurveIdealDelta` on every bin `i < I_max` (`bp I_max = T ≤ T + 1` follows automatically). -/
theorem expectedExcessRisk_eigencurve_main_eq_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {b w_star : Fin d → ℝ}
    (hw : H *ᵥ w_star = b) (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (bp : ℕ → ℕ) (w₀ : Fin d → ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i)
    (hbp0 : bp 0 = 0) (hmono : Monotone bp) (σ : ℝ) (T : ℕ) (hT : 0 < T)
    (hdelta_eq : ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
      ((bp (i + 1) - bp i : ℕ) : ℝ) =
        eigencurveIdealDelta (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
          (eigencurveIntervalCount (hessianCondNum hH.1)))
          (eigencurveIntervalCount (hessianCondNum hH.1)) T i)
    (hvar : ∀ τ ≤ T, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ) (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ τ)).PosSemidef) :
    ∫ ω, (expectedQuadraticObj H b (sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ (T + 1)) -
        expectedQuadraticObj H b w_star) ∂P ≤
      (expectedQuadraticObj H b w₀ - expectedQuadraticObj H b w_star) *
        (hessianCondNum hH.1 ^ 2 *
          (∑ i ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
            Real.sqrt (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
              (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ)) ^ 2 /
          ((eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
            (eigencurveIntervalCount (hessianCondNum hH.1)) 0 : ℝ) * (T : ℝ) ^ 2)) +
      15 * (∑ i ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
          Real.sqrt (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
            (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ)) ^ 2 /
        (T : ℝ) * σ ^ 2 := by
  let I_max := eigencurveIntervalCount (hessianCondNum hH.1)
  have hbpT : bp I_max ≤ T + 1 := by
    have hsum : (bp I_max : ℝ) = (T : ℝ) := by
      rw [bp_eq_sum_diff hbp0 hmono I_max]
      calc ∑ i ∈ Finset.range I_max, ((bp (i + 1) - bp i : ℕ) : ℝ)
          = ∑ i ∈ Finset.range I_max, eigencurveIdealDelta
              (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues I_max) I_max T i :=
            Finset.sum_congr rfl fun i hi ↦ hdelta_eq i (Finset.mem_range.mp hi)
        _ = (T : ℝ) := sum_eigencurveIdealDelta _ (eigencurveIntervalCount_pos _)
            (eigencurveBinCount_zero_pos_of_posDef hH)
    have hnat : bp I_max = T := by exact_mod_cast hsum
    omega
  exact expectedExcessRisk_eigencurve_main_le P hH hw H_samp b_samp bp w₀
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean hbp0 hmono σ T hT hbpT
    (fun i hi ↦ (hdelta_eq i hi).ge) hvar

/-- Ceiling-rounded integer breakpoints realizing the ideal phase allocations
`eigencurveIdealDelta s I_max T i`. -/
noncomputable def eigencurveCeilBreakpoints (s : ℕ → ℕ) (I_max T : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    if i < I_max then
      eigencurveCeilBreakpoints s I_max T i + Nat.ceil (eigencurveIdealDelta s I_max T i)
    else eigencurveCeilBreakpoints s I_max T i

@[simp]
theorem eigencurveCeilBreakpoints_zero (s : ℕ → ℕ) (I_max T : ℕ) :
    eigencurveCeilBreakpoints s I_max T 0 = 0 := by
  rfl

theorem eigencurveCeilBreakpoints_monotone (s : ℕ → ℕ) (I_max T : ℕ) :
    Monotone (eigencurveCeilBreakpoints s I_max T) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  simp only [eigencurveCeilBreakpoints]
  split_ifs <;> omega

theorem eigencurveIdealDelta_le_ceilBreakpoints (s : ℕ → ℕ) {I_max T i : ℕ}
    (hi : i < I_max) :
    eigencurveIdealDelta s I_max T i ≤
      ((eigencurveCeilBreakpoints s I_max T (i + 1) -
        eigencurveCeilBreakpoints s I_max T i : ℕ) : ℝ) := by
  simp only [eigencurveCeilBreakpoints, hi, ↓reduceIte, Nat.add_sub_cancel_left]
  exact Nat.le_ceil _

theorem eigencurveCeilBreakpoints_top_le (s : ℕ → ℕ) (I_max T : ℕ) :
    eigencurveCeilBreakpoints s I_max T I_max ≤ T + I_max := by
  have hle : ∀ n ≤ I_max, eigencurveCeilBreakpoints s I_max T n ≤ T + n := by
    have hceil_le : ∀ n ≤ I_max,
        (eigencurveCeilBreakpoints s I_max T n : ℝ) ≤
          (∑ i ∈ Finset.range n, eigencurveIdealDelta s I_max T i) + n := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < I_max := hn
        have ih' := ih hk_lt.le
        simp only [eigencurveCeilBreakpoints, hk_lt, ↓reduceIte, Nat.cast_add,
          Finset.sum_range_succ]
        have hd_nn : 0 ≤ eigencurveIdealDelta s I_max T k := by
          rw [eigencurveIdealDelta_def]
          positivity
        have hc_lt : (Nat.ceil (eigencurveIdealDelta s I_max T k) : ℝ) ≤
            eigencurveIdealDelta s I_max T k + 1 := by
          by_cases hd0 : eigencurveIdealDelta s I_max T k = 0
          · simp [hd0]
          · exact (Nat.ceil_lt_add_one hd_nn).le
        push_cast
        linarith
    intro n hn
    have hsum_le : ∑ i ∈ Finset.range n, eigencurveIdealDelta s I_max T i ≤ (T : ℝ) := by
      by_cases hS : ∑ i' ∈ Finset.range I_max, Real.sqrt (s i' : ℝ) = 0
      · simp [eigencurveIdealDelta_def, hS]
      · have hS_pos : 0 < ∑ i' ∈ Finset.range I_max, Real.sqrt (s i' : ℝ) :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (Ne.symm hS)
        have hsub : ∑ i ∈ Finset.range n, Real.sqrt (s i : ℝ) ≤
            ∑ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
            fun _ _ _ ↦ Real.sqrt_nonneg _
        simp_rw [eigencurveIdealDelta_def, ← Finset.sum_mul, ← Finset.sum_div]
        have hdiv : (∑ i ∈ Finset.range n, Real.sqrt (s i : ℝ)) /
            (∑ i' ∈ Finset.range I_max, Real.sqrt (s i' : ℝ)) ≤ 1 :=
          (div_le_one hS_pos).mpr hsub
        simpa using mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg T)
    have hr := hceil_le n hn
    have hnat : (eigencurveCeilBreakpoints s I_max T n : ℝ) ≤ ((T + n : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hnat
  exact hle I_max le_rfl

/-- Concrete `thm:main_1` bound using `eigencurveCeilBreakpoints` over `T + I_max` iterations
(`T` appears in the ideal denominators while `bp I_max ≤ T + I_max`). -/
theorem expectedExcessRisk_eigencurve_ceil_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {b w_star : Fin d → ℝ}
    (hw : H *ᵥ w_star = b) (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i) (σ : ℝ) (T : ℕ) (hT : 0 < T)
    (hvar : ∀ τ ≤ T + eigencurveIntervalCount (hessianCondNum hH.1) - 1,
      (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ) (fun ω ↦ b_samp ω τ)
        (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω)
          (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1)
            (eigencurveCeilBreakpoints (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
              (eigencurveIntervalCount (hessianCondNum hH.1)))
              (eigencurveIntervalCount (hessianCondNum hH.1)) T)
            (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ τ)).PosSemidef) :
    let I_max := eigencurveIntervalCount (hessianCondNum hH.1)
    let s := eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues I_max
    let bp := eigencurveCeilBreakpoints s I_max T
    let T_run := T + I_max - 1
    ∫ ω, (expectedQuadraticObj H b (sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp I_max)
        w₀ (T_run + 1)) - expectedQuadraticObj H b w_star) ∂P ≤
      (expectedQuadraticObj H b w₀ - expectedQuadraticObj H b w_star) *
        (hessianCondNum hH.1 ^ 2 *
          (∑ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ)) ^ 2 /
          ((s 0 : ℝ) * (T : ℝ) ^ 2)) +
      15 * (∑ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ)) ^ 2 / (T : ℝ) * σ ^ 2 := by
  intro I_max s bp T_run
  have hbp0 : bp 0 = 0 := eigencurveCeilBreakpoints_zero _ _ _
  have hmono : Monotone bp := eigencurveCeilBreakpoints_monotone _ _ _
  have hbpT : bp I_max ≤ T_run + 1 := by
    have htop := eigencurveCeilBreakpoints_top_le s I_max T
    change bp I_max ≤ T + I_max at htop
    have hI : 0 < I_max := eigencurveIntervalCount_pos _
    omega
  obtain ⟨hbp1, hbias, hvar_sum⟩ := eigencurve_main_algebra hH hbp0 hT
    (fun i hi ↦ eigencurveIdealDelta_le_ceilBreakpoints s hi)
  have hinv_p := expectedExcessRisk_eigencurve_le P hH hw H_samp b_samp bp w₀
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean hbp0 hmono hbp1 σ T_run hbpT hvar
  have hobj_nonneg := expectedQuadraticObj_sub_nonneg hH hw w₀
  refine hinv_p.trans (add_le_add (mul_le_mul_of_nonneg_left hbias hobj_nonneg) ?_)
  have hm := mul_le_mul_of_nonneg_left hvar_sum (show 0 ≤ (15 / 2 : ℝ) * σ ^ 2 by positivity)
  refine hm.trans_eq' ?_ |>.trans_eq ?_
  · ring
  · ring

/-- Skewed-spectrum numerical illustration (`main.tex:622-628`):
`(√0.99 + 99 * √(0.01 / 99)) ^ 2 < 4`. -/
theorem skewed_example_lt_four :
    (Real.sqrt 0.99 + 99 * Real.sqrt (0.01 / 99)) ^ 2 < 4 := by
  have h1 : Real.sqrt 0.99 < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : 99 * Real.sqrt (0.01 / 99) = Real.sqrt 0.99 := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 99)]
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    norm_num
  have hsum_pos : 0 ≤ Real.sqrt 0.99 + 99 * Real.sqrt (0.01 / 99) := by positivity
  have hsum_lt : Real.sqrt 0.99 + 99 * Real.sqrt (0.01 / 99) < 2 := by linarith
  nlinarith

end MainTheorem

/-! ### Power-law minimax optimality (`cor:optimal`) -/

section PowerLawOptimality

/-- Continuous power-law eigenvalue density `p(λ) = (μ / λ) ^ α / ∫_μ^L (μ / x) ^ α dx`
from `eq:power_law` (`main.tex:646-649`). -/
noncomputable def powerLawDensity (μ L α lam : ℝ) : ℝ :=
  (μ / lam) ^ α / ∫ x in μ..L, (μ / x) ^ α

theorem powerLawDensity_def (μ L α lam : ℝ) :
    powerLawDensity μ L α lam = (μ / lam) ^ α / ∫ x in μ..L, (μ / x) ^ α := by
  rfl

private lemma integral_rpow_neg_eq {α a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : 1 < α) :
    ∫ x in a..b, x ^ (-α) = (a ^ (1 - α) - b ^ (1 - α)) / (α - 1) := by
  have h0_notMem : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h ↦ absurd h.1 (not_le.mpr ha)
  have hr_ne : (-α : ℝ) ≠ -1 := by linarith
  rw [integral_rpow (Or.inr ⟨hr_ne, h0_notMem⟩)]
  have heq : -α + 1 = 1 - α := by ring
  rw [heq]
  have hne : 1 - α ≠ 0 := by linarith
  field_simp [hne]
  ring

private lemma intervalIntegrable_rpow_neg {α a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (-α)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  refine ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_
  linarith [hx.1]

private lemma integral_pow_ratio_eq {μ α a b : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hab : a ≤ b)
    (hα : 1 < α) :
    ∫ x in a..b, (μ / x) ^ α =
      μ ^ α * ((a ^ (1 - α) - b ^ (1 - α)) / (α - 1)) := by
  have hcongr : Set.EqOn (fun x : ℝ ↦ (μ / x) ^ α) (fun x : ℝ ↦ μ ^ α * x ^ (-α))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    dsimp only
    rw [Real.div_rpow hμ.le hx_pos.le, Real.rpow_neg hx_pos.le, div_eq_mul_inv]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_rpow_neg_eq ha hab hα]

theorem powerLawDensity_integral_eq {μ L α a b : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (ha : μ ≤ a) (hab : a ≤ b) (hα : 1 < α) :
    ∫ lam in a..b, powerLawDensity μ L α lam =
      (a ^ (1 - α) - b ^ (1 - α)) / (μ ^ (1 - α) - L ^ (1 - α)) := by
  have hZ_eq := integral_pow_ratio_eq hμ hμ hμL.le hα
  have hnum_eq := integral_pow_ratio_eq hμ (lt_of_lt_of_le hμ ha) hab hα
  have hα_pos : 0 < α - 1 := by linarith
  have hμ_ne : μ ^ α ≠ 0 := (Real.rpow_pos_of_pos hμ α).ne'
  have hden_ne : α - 1 ≠ 0 := hα_pos.ne'
  rw [show (fun lam ↦ powerLawDensity μ L α lam) =
      fun lam ↦ (μ / lam) ^ α * (∫ x in μ..L, (μ / x) ^ α)⁻¹ from
    funext fun lam ↦ by rw [powerLawDensity_def, div_eq_mul_inv]]
  rw [intervalIntegral.integral_mul_const, hZ_eq, hnum_eq]
  have hdiff_ne : μ ^ (1 - α) - L ^ (1 - α) ≠ 0 := by
    have hlt : L ^ (1 - α) < μ ^ (1 - α) :=
      Real.rpow_lt_rpow_of_neg hμ hμL (by linarith)
    linarith
  field_simp [hμ_ne, hden_ne, hdiff_ne]

private lemma powerLawDensity_nonneg {μ L α lam : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hlam : 0 < lam) :
    0 ≤ powerLawDensity μ L α lam := by
  rw [powerLawDensity_def]
  have hZ_nonneg : 0 ≤ ∫ x in μ..L, (μ / x) ^ α := by
    refine intervalIntegral.integral_nonneg hμL.le fun x hx ↦ ?_
    exact Real.rpow_nonneg (div_nonneg hμ.le (by linarith [hx.1])) α
  exact div_nonneg (Real.rpow_nonneg (div_nonneg hμ.le hlam.le) α) hZ_nonneg

private lemma eigencurveIntervalCount_pred_lt_logb {κ : ℝ} (hκ : 2 ≤ κ) :
    ((eigencurveIntervalCount κ - 1 : ℕ) : ℝ) < Real.logb 2 κ := by
  have hlog1 : 1 ≤ Real.logb 2 κ := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) (by linarith)).mpr hκ
  have hceil_pos : 0 < ⌈Real.logb 2 κ⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hI_eq : eigencurveIntervalCount κ = ⌈Real.logb 2 κ⌉₊ := by
    rw [eigencurveIntervalCount_def]
    exact max_eq_right hceil_pos
  rw [hI_eq]
  exact Nat.lt_ceil.mp (Nat.sub_lt hceil_pos Nat.zero_lt_one)

private lemma mul_two_pow_lt_of_lt_Imax {μ L : ℝ} (hμ : 0 < μ) (hκ : 2 ≤ L / μ)
    {i : ℕ} (hi : i < eigencurveIntervalCount (L / μ)) :
    μ * (2 : ℝ) ^ i < L := by
  have hlt := eigencurveIntervalCount_pred_lt_logb hκ
  have hi_le : (i : ℝ) ≤ ((eigencurveIntervalCount (L / μ) - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_sub_one_of_lt hi
  have hi_log : (i : ℝ) < Real.logb 2 (L / μ) := lt_of_le_of_lt hi_le hlt
  have hpow_lt : (2 : ℝ) ^ i < L / μ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    have hLμ : 0 < L / μ := by linarith
    have hlog : Real.logb 2 ((2 : ℝ) ^ i) < Real.logb 2 (L / μ) := by
      simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hi_log
    exact not_le.mp fun h ↦
      not_lt.mpr ((Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hLμ hpos).mpr h) hlog
  exact (lt_div_iff₀' hμ).mp hpow_lt

private lemma powerLawDensity_integral_dyadic_le {μ L α : ℝ} (hμ : 0 < μ) (hκ : 2 ≤ L / μ)
    (hα : 1 < α) {i : ℕ} (hi : i < eigencurveIntervalCount (L / μ)) :
    ∫ lam in (μ * (2 : ℝ) ^ i)..(min L (μ * (2 : ℝ) ^ (i + 1))), powerLawDensity μ L α lam ≤
      ((2 : ℝ) ^ (1 - α) - 1) / ((L / μ) ^ (1 - α) - 1) * (2 : ℝ) ^ ((i : ℝ) * (1 - α)) := by
  have hμL : μ < L := by
    have : 2 * μ ≤ L := (le_div_iff₀ hμ).mp hκ
    linarith
  have ha_ge : μ ≤ μ * (2 : ℝ) ^ i := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    nlinarith
  have hlt_L : μ * (2 : ℝ) ^ i < L := mul_two_pow_lt_of_lt_Imax hμ hκ hi
  have hle_next : μ * (2 : ℝ) ^ i ≤ μ * (2 : ℝ) ^ (i + 1) := by
    have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (i + 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ i)
    exact mul_le_mul_of_nonneg_left hpow hμ.le
  have hab : μ * (2 : ℝ) ^ i ≤ min L (μ * (2 : ℝ) ^ (i + 1)) := le_min hlt_L.le hle_next
  have hbc : min L (μ * (2 : ℝ) ^ (i + 1)) ≤ μ * (2 : ℝ) ^ (i + 1) := min_le_right _ _
  have hpow_int : IntervalIntegrable (powerLawDensity μ L α) volume
      (μ * (2 : ℝ) ^ i) (μ * (2 : ℝ) ^ (i + 1)) := by
    rw [show powerLawDensity μ L α =
        fun x ↦ (μ / x) ^ α / ∫ t in μ..L, (μ / t) ^ α from
      funext (powerLawDensity_def μ L α)]
    refine IntervalIntegrable.div_const ?_ _
    have hcongr : Set.EqOn (fun x : ℝ ↦ (μ / x) ^ α) (fun x : ℝ ↦ μ ^ α * x ^ (-α))
        (Set.uIcc (μ * (2 : ℝ) ^ i) (μ * (2 : ℝ) ^ (i + 1))) := by
      intro x hx
      rw [Set.uIcc_of_le hle_next] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      dsimp only
      rw [Real.div_rpow hμ.le hx_pos.le, Real.rpow_neg hx_pos.le, div_eq_mul_inv]
    exact ((intervalIntegrable_rpow_neg (by positivity) hle_next).const_mul (μ ^ α)).congr
      (fun x hx ↦ (hcongr (Set.uIoc_subset_uIcc hx)).symm)
  have hmono_int :
      ∫ lam in (μ * (2 : ℝ) ^ i)..(min L (μ * (2 : ℝ) ^ (i + 1))), powerLawDensity μ L α lam ≤
        ∫ lam in (μ * (2 : ℝ) ^ i)..(μ * (2 : ℝ) ^ (i + 1)), powerLawDensity μ L α lam := by
    refine intervalIntegral.integral_mono_interval le_rfl hab hbc ?_ hpow_int
    refine Filter.Eventually.mono (MeasureTheory.ae_restrict_mem measurableSet_Ioc) fun x hx ↦ ?_
    exact powerLawDensity_nonneg hμ hμL (lt_trans (by positivity) hx.1)
  refine hmono_int.trans_eq ?_
  rw [powerLawDensity_integral_eq hμ hμL ha_ge hle_next hα]
  have hL_eq : L = μ * (L / μ) := (mul_div_cancel₀ L hμ.ne').symm
  have hpow1 : (μ * (2 : ℝ) ^ i) ^ (1 - α) = μ ^ (1 - α) * (2 : ℝ) ^ ((i : ℝ) * (1 - α)) := by
    rw [Real.mul_rpow hμ.le (by positivity), ← Real.rpow_natCast (2 : ℝ) i,
      ← Real.rpow_mul (by norm_num)]
  have hpow2 : (μ * (2 : ℝ) ^ (i + 1)) ^ (1 - α) =
      μ ^ (1 - α) * (2 : ℝ) ^ ((1 - α) : ℝ) * (2 : ℝ) ^ ((i : ℝ) * (1 - α)) := by
    rw [Real.mul_rpow hμ.le (by positivity), pow_succ', Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul (by norm_num)]
    ring
  have hpowL : L ^ (1 - α) = μ ^ (1 - α) * (L / μ) ^ (1 - α) := by
    conv_lhs => rw [hL_eq]
    rw [Real.mul_rpow hμ.le (by positivity)]
  rw [hpow1, hpow2, hpowL]
  have hμ1_ne : μ ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  rw [show μ ^ (1 - α) * (2 : ℝ) ^ ((i : ℝ) * (1 - α)) -
      μ ^ (1 - α) * (2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ ((i : ℝ) * (1 - α)) =
      μ ^ (1 - α) * ((1 - (2 : ℝ) ^ (1 - α)) * (2 : ℝ) ^ ((i : ℝ) * (1 - α))) by ring,
    show μ ^ (1 - α) - μ ^ (1 - α) * (L / μ) ^ (1 - α) =
      μ ^ (1 - α) * (1 - (L / μ) ^ (1 - α)) by ring,
    mul_div_mul_left _ _ hμ1_ne,
    show ((2 : ℝ) ^ (1 - α) - 1) / ((L / μ) ^ (1 - α) - 1) * (2 : ℝ) ^ ((i : ℝ) * (1 - α)) =
      (-((1 - (2 : ℝ) ^ (1 - α)) * (2 : ℝ) ^ ((i : ℝ) * (1 - α)))) /
        (-(1 - (L / μ) ^ (1 - α))) by ring,
    neg_div_neg_eq]

private lemma powerLawDensity_integral_zero_eq {μ L α : ℝ} (hμ : 0 < μ) (hκ : 2 ≤ L / μ)
    (hα : 1 < α) :
    ∫ lam in (μ * (2 : ℝ) ^ 0)..(min L (μ * (2 : ℝ) ^ (0 + 1))), powerLawDensity μ L α lam =
      ((2 : ℝ) ^ (1 - α) - 1) / ((L / μ) ^ (1 - α) - 1) := by
  have hμL : μ < L := by
    have : 2 * μ ≤ L := (le_div_iff₀ hμ).mp hκ
    linarith
  have h2μ : min L (μ * (2 : ℝ) ^ (0 + 1)) = min L (2 * μ) := by simp; ring_nf
  have h2μ_eq : min L (2 * μ) = 2 * μ := min_eq_right (by have := (le_div_iff₀ hμ).mp hκ; linarith)
  rw [pow_zero, mul_one, h2μ, h2μ_eq, powerLawDensity_integral_eq hμ hμL le_rfl (by linarith) hα]
  have hL_eq : L = μ * (L / μ) := (mul_div_cancel₀ L hμ.ne').symm
  have hpow2 : (2 * μ) ^ (1 - α) = μ ^ (1 - α) * (2 : ℝ) ^ (1 - α) := by
    rw [mul_comm 2 μ, Real.mul_rpow hμ.le (by norm_num)]
  have hpowL : L ^ (1 - α) = μ ^ (1 - α) * (L / μ) ^ (1 - α) := by
    conv_lhs => rw [hL_eq]
    rw [Real.mul_rpow hμ.le (by positivity)]
  rw [hpow2, hpowL]
  have hμ1_ne : μ ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  rw [show μ ^ (1 - α) - μ ^ (1 - α) * (2 : ℝ) ^ (1 - α) =
      μ ^ (1 - α) * (1 - (2 : ℝ) ^ (1 - α)) by ring,
    show μ ^ (1 - α) - μ ^ (1 - α) * (L / μ) ^ (1 - α) =
      μ ^ (1 - α) * (1 - (L / μ) ^ (1 - α)) by ring,
    mul_div_mul_left _ _ hμ1_ne,
    show ((2 : ℝ) ^ (1 - α) - 1) / ((L / μ) ^ (1 - α) - 1) =
      (-(1 - (2 : ℝ) ^ (1 - α))) / (-(1 - (L / μ) ^ (1 - α))) by ring,
    neg_div_neg_eq]

/-- Power-law minimax optimality (`cor:optimal`, `main.tex:640-657`, `3149-3430`):
there exists `C(α) = 15 / (1 - 2 ^ ((1 - α) / 2)) ^ 2` depending only on `α > 1` such that
Eigencurve achieves the minimax rate `C(α) * ((f(w₀) - f(w_*)) κ² / T² + d σ² / T)`. -/
theorem expectedExcessRisk_eigencurve_optimal_powerLaw {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {b w_star : Fin d → ℝ}
    (hw : H *ᵥ w_star = b) (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (bp : ℕ → ℕ) (w₀ : Fin d → ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i)
    (hbp0 : bp 0 = 0) (hmono : Monotone bp) (σ : ℝ) (T : ℕ) (hT : 0 < T)
    (hbpT : bp (eigencurveIntervalCount (hessianCondNum hH.1)) ≤ T + 1)
    (hdelta : ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
      eigencurveIdealDelta (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)))
        (eigencurveIntervalCount (hessianCondNum hH.1)) T i ≤
        ((bp (i + 1) - bp i : ℕ) : ℝ))
    (hvar : ∀ τ ≤ T, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ) (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ τ)).PosSemidef)
    {α : ℝ} (hα : 1 < α)
    (hpower : ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
      (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ) / (d : ℝ) =
        ∫ lam in
          (hessianMinEig hH.1 * (2 : ℝ) ^ i)..(min (hessianMaxEig hH.1)
            (hessianMinEig hH.1 * (2 : ℝ) ^ (i + 1))),
          powerLawDensity (hessianMinEig hH.1) (hessianMaxEig hH.1) α lam) :
    ∫ ω, (expectedQuadraticObj H b (sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ (T + 1)) -
        expectedQuadraticObj H b w_star) ∂P ≤
      ((expectedQuadraticObj H b w₀ - expectedQuadraticObj H b w_star) *
          (hessianCondNum hH.1 ^ 2 / (T : ℝ) ^ 2) +
        (d : ℝ) * σ ^ 2 / (T : ℝ)) *
        (15 / (1 - (2 : ℝ) ^ ((1 - α) / 2)) ^ 2) := by
  let μ := hessianMinEig hH.1
  let κ := hessianCondNum hH.1
  let I_max := eigencurveIntervalCount κ
  let s := eigencurveBinCount μ hH.1.eigenvalues I_max
  let S : ℝ := ∑ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ)
  let r : ℝ := (2 : ℝ) ^ ((1 - α) / 2)
  let C_α : ℝ := 15 / (1 - r) ^ 2
  have hμ : 0 < μ := hessianMinEig_pos hH
  have hI : 0 < I_max := eigencurveIntervalCount_pos _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr_pos : 0 < 1 - r := by linarith
  have h1mr_lt1 : 1 - r < 1 := by linarith
  have h1mr_sq_lt1 : (1 - r) ^ 2 < 1 := by nlinarith
  have hC1 : S ^ 2 / (s 0 : ℝ) ≤ C_α ∧ 15 * S ^ 2 / (d : ℝ) ≤ C_α := by
    by_cases hκ2 : κ < 2
    · have hlog_lt1 : Real.logb 2 κ < 1 := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
          (lt_of_lt_of_le one_pos (one_le_hessianCondNum hH)) hκ2
      have hceil_le1 : ⌈Real.logb 2 κ⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hlog_lt1.le)
      have hI1 : I_max = 1 := by
        dsimp only [I_max]
        rw [eigencurveIntervalCount_def]
        exact le_antisymm (max_le le_rfl hceil_le1) (le_max_left _ _)
      have hs0_eq : s 0 = d := by
        have hsum := sum_eigencurveBinCount_of_posDef hH
        change ∑ i ∈ Finset.range I_max, s i = d at hsum
        simpa [hI1, Finset.range_one] using hsum
      have hS_eq : S = Real.sqrt (d : ℝ) := by
        simp [S, hI1, Finset.range_one, hs0_eq]
      have hS2 : S ^ 2 = (d : ℝ) := by
        rw [hS_eq, Real.sq_sqrt (Nat.cast_nonneg d)]
      have hC_ge1 : 1 ≤ C_α := by
        rw [show C_α = 15 / (1 - r) ^ 2 from rfl, le_div_iff₀ (sq_pos_of_pos h1mr_pos)]
        nlinarith
      have hC_ge15 : 15 ≤ C_α := by
        rw [show C_α = 15 / (1 - r) ^ 2 from rfl, le_div_iff₀ (sq_pos_of_pos h1mr_pos)]
        nlinarith
      refine ⟨?_, ?_⟩
      · rw [hS2, hs0_eq, div_self hd_pos.ne']
        exact hC_ge1
      · rw [hS2, mul_div_cancel_right₀ _ hd_pos.ne']
        exact hC_ge15
    · rw [not_lt] at hκ2
      let c : ℝ := ((2 : ℝ) ^ (1 - α) - 1) / (κ ^ (1 - α) - 1)
      have hc_num_neg : (2 : ℝ) ^ (1 - α) - 1 < 0 := by
        have : (2 : ℝ) ^ (1 - α) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        linarith
      have hc_den_le : κ ^ (1 - α) - 1 ≤ (2 : ℝ) ^ (1 - α) - 1 := by
        have hle : κ ^ (1 - α) ≤ (2 : ℝ) ^ (1 - α) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hκ2 (by linarith)
        linarith
      have hc_pos : 0 < c := div_pos_of_neg_of_neg hc_num_neg (by linarith)
      have hc_le1 : c ≤ 1 := by
        rw [show c = (1 - (2 : ℝ) ^ (1 - α)) / (1 - κ ^ (1 - α)) by
          dsimp only [c]; rw [← neg_div_neg_eq]; congr 1 <;> ring,
          div_le_one (by linarith)]
        linarith
      have hκ_eq : κ = hessianMaxEig hH.1 / μ := hessianCondNum_def _
      have hκ2' : 2 ≤ hessianMaxEig hH.1 / μ := hκ_eq ▸ hκ2
      have hI_eq' : I_max = eigencurveIntervalCount (hessianMaxEig hH.1 / μ) := by
        dsimp only [I_max]
        rw [hκ_eq]
      have hc_eq : ((2 : ℝ) ^ (1 - α) - 1) / ((hessianMaxEig hH.1 / μ) ^ (1 - α) - 1) = c := by
        dsimp only [c]
        rw [hκ_eq]
      have hs_each : ∀ i < I_max,
          (s i : ℝ) ≤ (d : ℝ) * c * ((2 : ℝ) ^ ((i : ℝ) * (1 - α))) := by
        intro i hi
        have hpi := hpower i hi
        have hint := powerLawDensity_integral_dyadic_le hμ hκ2' hα (hI_eq' ▸ hi)
        rw [hc_eq] at hint
        have hdiv : (s i : ℝ) / (d : ℝ) ≤ c * (2 : ℝ) ^ ((i : ℝ) * (1 - α)) := hpi.trans_le hint
        exact (div_le_iff₀ hd_pos).mp hdiv |>.trans_eq (by ring)
      have hs0_eq : (s 0 : ℝ) = (d : ℝ) * c := by
        have hp0 := hpower 0 hI
        have hint0 := powerLawDensity_integral_zero_eq hμ hκ2' hα
        rw [hc_eq] at hint0
        have hdiv : (s 0 : ℝ) / (d : ℝ) = c := hp0.trans hint0
        exact ((div_eq_iff hd_pos.ne').mp hdiv).trans (mul_comm _ _)
      have hsqrt_each : ∀ i ∈ Finset.range I_max,
          Real.sqrt (s i : ℝ) ≤ Real.sqrt ((d : ℝ) * c) * r ^ i := by
        intro i hi
        have hsi := hs_each i (Finset.mem_range.mp hi)
        have hsq := Real.sqrt_le_sqrt hsi
        refine hsq.trans_eq ?_
        rw [Real.sqrt_mul (by positivity)]
        congr 1
        have hrpow : (2 : ℝ) ^ ((i : ℝ) * (1 - α)) = (r ^ i) ^ 2 := by
          rw [← Real.rpow_natCast r i, ← Real.rpow_natCast (r ^ (i : ℝ)) 2,
            ← Real.rpow_mul hr_pos.le]
          dsimp only [r]
          rw [← Real.rpow_mul (by norm_num)]
          congr 1
          ring
        rw [hrpow, Real.sqrt_sq (pow_nonneg hr_pos.le i)]
      have hsum_geom : ∑ i ∈ Finset.range I_max, r ^ i ≤ 1 / (1 - r) := by
        rw [geom_sum_eq hr_lt1.ne]
        rw [show (r ^ I_max - 1) / (r - 1) = (1 - r ^ I_max) / (1 - r) by
          rw [← neg_div_neg_eq (1 - r ^ I_max) (1 - r)]; congr 1 <;> ring]
        exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le _)) h1mr_pos.le
      have hS_le : S ≤ Real.sqrt ((d : ℝ) * c) / (1 - r) := by
        calc S ≤ ∑ i ∈ Finset.range I_max, Real.sqrt ((d : ℝ) * c) * r ^ i :=
              Finset.sum_le_sum hsqrt_each
          _ = Real.sqrt ((d : ℝ) * c) * ∑ i ∈ Finset.range I_max, r ^ i :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ Real.sqrt ((d : ℝ) * c) * (1 / (1 - r)) :=
              mul_le_mul_of_nonneg_left hsum_geom (Real.sqrt_nonneg _)
          _ = Real.sqrt ((d : ℝ) * c) / (1 - r) := by ring
      have hS_sq : S ^ 2 ≤ (d : ℝ) * c / (1 - r) ^ 2 := by
        have hnn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
        have h1 := pow_le_pow_left₀ hnn hS_le 2
        refine h1.trans_eq ?_
        rw [div_pow, Real.sq_sqrt (by positivity)]
      refine ⟨?_, ?_⟩
      · calc S ^ 2 / (s 0 : ℝ)
            ≤ ((d : ℝ) * c / (1 - r) ^ 2) / ((d : ℝ) * c) := by
              rw [hs0_eq]
              exact div_le_div_of_nonneg_right hS_sq (by positivity)
          _ = 1 / (1 - r) ^ 2 := by
              have hdc : (d : ℝ) * c ≠ 0 := by positivity
              field_simp [hdc]
          _ ≤ 15 / (1 - r) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      · calc 15 * S ^ 2 / (d : ℝ)
            ≤ 15 * ((d : ℝ) * c / (1 - r) ^ 2) / (d : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS_sq (by norm_num)) hd_pos.le
          _ = (15 / (1 - r) ^ 2) * c := by
              field_simp [hd_pos.ne']
          _ ≤ (15 / (1 - r) ^ 2) * 1 := mul_le_mul_of_nonneg_left hc_le1 (by positivity)
          _ = C_α := mul_one _
  have hmain := expectedExcessRisk_eigencurve_main_le P hH hw H_samp b_samp bp w₀
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean hbp0 hmono σ T hT hbpT hdelta hvar
  have hobj_nonneg := expectedQuadraticObj_sub_nonneg hH hw w₀
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hbias_term :
      (expectedQuadraticObj H b w₀ - expectedQuadraticObj H b w_star) *
        (κ ^ 2 * S ^ 2 / ((s 0 : ℝ) * (T : ℝ) ^ 2)) ≤
      (expectedQuadraticObj H b w₀ - expectedQuadraticObj H b w_star) *
        (κ ^ 2 / (T : ℝ) ^ 2) * C_α := by
    have hmul := mul_le_mul_of_nonneg_left hC1.1
      (show 0 ≤ (expectedQuadraticObj H b w₀ - expectedQuadraticObj H b w_star) *
        (κ ^ 2 / (T : ℝ) ^ 2) by positivity)
    refine hmul.trans_eq' ?_
    ring
  have hvar_term : 15 * S ^ 2 / (T : ℝ) * σ ^ 2 ≤ ((d : ℝ) * σ ^ 2 / (T : ℝ)) * C_α := by
    have hmul := mul_le_mul_of_nonneg_left hC1.2
      (show 0 ≤ (d : ℝ) * σ ^ 2 / (T : ℝ) by positivity)
    refine hmul.trans_eq' ?_
    field_simp [hd_pos.ne']
  refine hmain.trans (add_le_add hbias_term hvar_term |>.trans_eq ?_)
  ring

end PowerLawOptimality

/-! ### Worst-case equal-bin guarantee (`cor:main`) -/

section WorstCase

/-- Cauchy-Schwarz upper bound on `(∑ i < I_max, √(s_i)) ^ 2` for `H.PosDef`. -/
theorem sum_sqrt_eigencurveBinCount_sq_le {d : ℕ} [NeZero d]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    (∑ i ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
      Real.sqrt (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ)) ^ 2 ≤
      (eigencurveIntervalCount (hessianCondNum hH.1) : ℝ) * (d : ℝ) := by
  let I_max := eigencurveIntervalCount (hessianCondNum hH.1)
  let s := eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues I_max
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range I_max) (f := fun i ↦ Real.sqrt (s i : ℝ))
  have hsq : ∑ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ) ^ 2 = (d : ℝ) := by
    have heach : ∀ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ) ^ 2 = (s i : ℝ) := fun i _ ↦
      Real.sq_sqrt (Nat.cast_nonneg _)
    rw [Finset.sum_congr rfl heach, ← Nat.cast_sum, sum_eigencurveBinCount_of_posDef hH]
  rw [hsq, Finset.card_range] at hcs
  exact hcs

/-- Equality characterization in `sum_sqrt_eigencurveBinCount_sq_le`: the worst-case sum of
square roots is achieved iff all bins have equal count `d / I_max`. -/
theorem sum_sqrt_eigencurveBinCount_sq_eq_iff {d : ℕ} [NeZero d]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    (∑ i ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
      Real.sqrt (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ)) ^ 2 =
      (eigencurveIntervalCount (hessianCondNum hH.1) : ℝ) * (d : ℝ) ↔
      ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
        (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
          (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ) =
          (d : ℝ) / (eigencurveIntervalCount (hessianCondNum hH.1) : ℝ) := by
  let I_max := eigencurveIntervalCount (hessianCondNum hH.1)
  let s := eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues I_max
  have hI : 0 < I_max := eigencurveIntervalCount_pos _
  have hI_pos : (0 : ℝ) < (I_max : ℝ) := by exact_mod_cast hI
  have hsum_s : ∑ i ∈ Finset.range I_max, (s i : ℝ) = (d : ℝ) := by
    exact_mod_cast sum_eigencurveBinCount_of_posDef hH
  let c : ℝ := Real.sqrt ((d : ℝ) / (I_max : ℝ))
  have hc_sq : c ^ 2 = (d : ℝ) / (I_max : ℝ) := Real.sq_sqrt (by positivity)
  have hdiff_id : ∑ i ∈ Finset.range I_max, (Real.sqrt (s i : ℝ) - c) ^ 2 =
      (d : ℝ) - 2 * c * (∑ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ)) +
        (I_max : ℝ) * c ^ 2 := by
    have heach : ∀ i ∈ Finset.range I_max, (Real.sqrt (s i : ℝ) - c) ^ 2 =
        (s i : ℝ) - 2 * c * Real.sqrt (s i : ℝ) + c ^ 2 := fun i _ ↦ by
      rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_s, ← Finset.mul_sum]
  have hidentity :
      (I_max : ℝ) * ∑ i ∈ Finset.range I_max, (Real.sqrt (s i : ℝ) - c) ^ 2 =
        2 * ((I_max : ℝ) * (d : ℝ) -
          (∑ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ)) *
            Real.sqrt ((I_max : ℝ) * (d : ℝ))) := by
    have hc_prod : (I_max : ℝ) * c = Real.sqrt ((I_max : ℝ) * (d : ℝ)) := by
      dsimp only [c]
      conv_lhs => arg 1; rw [← Real.sqrt_sq hI_pos.le]
      rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      calc (I_max : ℝ) ^ 2 * ((d : ℝ) / (I_max : ℝ))
          = (I_max : ℝ) * (d : ℝ) * ((I_max : ℝ) / (I_max : ℝ)) := by ring
        _ = (I_max : ℝ) * (d : ℝ) := by rw [div_self hI_pos.ne', mul_one]
    rw [hdiff_id, mul_add, mul_sub, show (I_max : ℝ) * ((I_max : ℝ) * c ^ 2) =
        (I_max : ℝ) * (d : ℝ) by rw [hc_sq]; field_simp [hI_pos.ne']]
    calc (I_max : ℝ) * (d : ℝ) -
          (I_max : ℝ) * (2 * c * ∑ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ)) +
          (I_max : ℝ) * (d : ℝ)
        = 2 * ((I_max : ℝ) * (d : ℝ) -
            (∑ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ)) * ((I_max : ℝ) * c)) := by ring
      _ = _ := by rw [hc_prod]
  constructor
  · intro heq i hi
    have hS_pos : 0 ≤ ∑ j ∈ Finset.range I_max, Real.sqrt (s j : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hS_eq : ∑ j ∈ Finset.range I_max, Real.sqrt (s j : ℝ) =
        Real.sqrt ((I_max : ℝ) * (d : ℝ)) := by
      rw [← heq, Real.sqrt_sq hS_pos]
    have hzero : (I_max : ℝ) * ∑ j ∈ Finset.range I_max, (Real.sqrt (s j : ℝ) - c) ^ 2 = 0 := by
      rw [hidentity, hS_eq, Real.mul_self_sqrt (by positivity), sub_self, mul_zero]
    have hsum0 : ∑ j ∈ Finset.range I_max, (Real.sqrt (s j : ℝ) - c) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hI_pos.ne'
    have hsq0 : (Real.sqrt (s i : ℝ) - c) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i
        (Finset.mem_range.mpr hi)
    have hroot : Real.sqrt (s i : ℝ) = c := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hsq := congrArg (· ^ 2) hroot
    simpa [Real.sq_sqrt (Nat.cast_nonneg _), hc_sq] using hsq
  · intro hall
    have heach : ∀ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ) = c := fun i hi ↦ by
      rw [hall i (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow,
      hc_sq]
    field_simp [hI_pos.ne']
    dsimp only [I_max]
    ring

/-- Worst-case Eigencurve convergence bound (`cor:main`, `main.tex:660-686`) in terms of
`I_max = eigencurveIntervalCount κ`. -/
theorem expectedExcessRisk_eigencurve_worstCase_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {b w_star : Fin d → ℝ}
    (hw : H *ᵥ w_star = b) (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (bp : ℕ → ℕ) (w₀ : Fin d → ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i)
    (hbp0 : bp 0 = 0) (hmono : Monotone bp) (σ : ℝ) (T : ℕ) (hT : 0 < T)
    (hbpT : bp (eigencurveIntervalCount (hessianCondNum hH.1)) ≤ T + 1)
    (hdelta : ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
      eigencurveIdealDelta (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)))
        (eigencurveIntervalCount (hessianCondNum hH.1)) T i ≤
        ((bp (i + 1) - bp i : ℕ) : ℝ))
    (hvar : ∀ τ ≤ T, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ) (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ τ)).PosSemidef)
    (heq_bins : ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
      (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ) =
        (d : ℝ) / (eigencurveIntervalCount (hessianCondNum hH.1) : ℝ)) :
    ∫ ω, (expectedQuadraticObj H b (sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ (T + 1)) -
        expectedQuadraticObj H b w_star) ∂P ≤
      (expectedQuadraticObj H b w₀ - expectedQuadraticObj H b w_star) *
        (hessianCondNum hH.1 ^ 2 *
          (eigencurveIntervalCount (hessianCondNum hH.1) : ℝ) ^ 2 / (T : ℝ) ^ 2) +
      15 * (d : ℝ) * (eigencurveIntervalCount (hessianCondNum hH.1) : ℝ) / (T : ℝ) * σ ^ 2 := by
  let I_max := eigencurveIntervalCount (hessianCondNum hH.1)
  let s := eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues I_max
  have hmain := expectedExcessRisk_eigencurve_main_le P hH hw H_samp b_samp bp w₀
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean hbp0 hmono σ T hT hbpT hdelta hvar
  have hS_sq : (∑ i ∈ Finset.range I_max, Real.sqrt (s i : ℝ)) ^ 2 = (I_max : ℝ) * (d : ℝ) :=
    (sum_sqrt_eigencurveBinCount_sq_eq_iff hH).mpr heq_bins
  have hs0_eq : (s 0 : ℝ) = (d : ℝ) / (I_max : ℝ) :=
    heq_bins 0 (eigencurveIntervalCount_pos _)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hI_ne : (I_max : ℝ) ≠ 0 := by exact_mod_cast (eigencurveIntervalCount_pos _).ne'
  refine hmain.trans_eq ?_
  dsimp only [I_max, s] at hS_sq hs0_eq ⊢
  rw [hS_sq, hs0_eq]
  field_simp [hd_ne, hI_ne]

/-- Worst-case Eigencurve convergence bound (`cor:main`) in its literal `Real.logb 2 κ` form
when `κ = 2 ^ m` (`1 ≤ m`) and every bin count equals `d / log_2 κ`. -/
theorem expectedExcessRisk_eigencurve_worstCase_logb_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {b w_star : Fin d → ℝ}
    (hw : H *ᵥ w_star = b) (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (bp : ℕ → ℕ) (w₀ : Fin d → ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i)
    (hbp0 : bp 0 = 0) (hmono : Monotone bp) (σ : ℝ) (T : ℕ) (hT : 0 < T)
    (hbpT : bp (eigencurveIntervalCount (hessianCondNum hH.1)) ≤ T + 1)
    (hdelta : ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
      eigencurveIdealDelta (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)))
        (eigencurveIntervalCount (hessianCondNum hH.1)) T i ≤
        ((bp (i + 1) - bp i : ℕ) : ℝ))
    (hvar : ∀ τ ≤ T, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ) (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ τ)).PosSemidef)
    {m : ℕ} (hm : 1 ≤ m) (hκ_pow : hessianCondNum hH.1 = (2 : ℝ) ^ m)
    (heq_bins : ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
      (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ) =
        (d : ℝ) / Real.logb 2 (hessianCondNum hH.1)) :
    ∫ ω, (expectedQuadraticObj H b (sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ (T + 1)) -
        expectedQuadraticObj H b w_star) ∂P ≤
      (expectedQuadraticObj H b w₀ - expectedQuadraticObj H b w_star) *
        (hessianCondNum hH.1 ^ 2 * Real.logb 2 (hessianCondNum hH.1) ^ 2 / (T : ℝ) ^ 2) +
      15 * (d : ℝ) * Real.logb 2 (hessianCondNum hH.1) / (T : ℝ) * σ ^ 2 := by
  have hlog : Real.logb 2 (hessianCondNum hH.1) = (m : ℝ) := by
    rw [hκ_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hI_eq : eigencurveIntervalCount (hessianCondNum hH.1) = m := by
    rw [eigencurveIntervalCount_def, hlog, Nat.ceil_natCast]
    exact max_eq_right hm
  have hwc := expectedExcessRisk_eigencurve_worstCase_le P hH hw H_samp b_samp bp w₀
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean hbp0 hmono σ T hT hbpT hdelta hvar
    (fun i hi ↦ by simpa [hI_eq, hlog] using heq_bins i hi)
  simpa [hI_eq, hlog] using hwc

end WorstCase

end Papers.arxiv_2110_14109
