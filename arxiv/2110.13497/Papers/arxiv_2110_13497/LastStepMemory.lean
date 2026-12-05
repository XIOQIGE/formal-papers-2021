module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Gut, Ulrich Stadtmüller, "The
   Elephant random walk with gradually increasing memory", arXiv:2110.13497v1,
   https://arxiv.org/abs/2110.13497v1. Original paper copyright (c) 2021 Allan Gut and
   Ulrich Stadtmüller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2110_13497.ClassicalCLT
public import Papers.arxiv_2110_13497.LastStepCore
public import Papers.arxiv_2110_13497.MartingaleLimits

import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg

/-!
# Including Also the Last Step (Section 5)

This module formalizes Section 5 (Theorem 5.1, Remark 5.1, and Theorem 5.2(c)) of Allan Gut and
Ulrich Stadtmüller, "The Elephant random walk with gradually increasing memory", for a triangular
array of ordinary or delayed elephant random walks with initial-plus-last memory
`initLastMem (m n)` where `m n → ∞` and `m n / n → 0`.

Using the `L²` remainder bound `integral_partialSum_sub_initMem_linear_sq_le_of_initLastMem` from
`LastStepCore`, the rescaled partial sum `S_n * a_n / n` is shown to be `L²`-asymptotically
equivalent to its `initMem`-style linear predictor `c_n * (S_{m_n} / b_n)`, transferring both
distributional limits and moment/variance limits directly from the full-memory walk:

* **Theorem 5.1**: convergence in distribution across all three regimes for ordinary ERWs:
  `theorem_5_1_a` (`0 < p < 3 / 4`, including `p = 1 / 2`), `theorem_5_1_b` (`p = 3 / 4`), and
  `theorem_5_1_c` (`3 / 4 < p`, converging to `(2 * p - 1) * L`).
* **Remark 5.1**: unchanged mean and variance limits across all three regimes: `remark_5_1_a`,
  `remark_5_1_b`, and `remark_5_1_c`.
* **Theorem 5.2(c)**: supercritical convergence in distribution `theorem_5_2_c` for delayed ERWs
  with `3 * q < p` and `r < 1` (covering all `1 / 2 < p - q`), converging to `(p - q) * L'`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

/-! ## Section 1: `L²` Remainder, Moment Transfer, and Distributional Transfer Helpers -/

section Helpers

/-- Elementary Cauchy–Schwarz inequality for `L²` real random variables:
`|∫ f * g| ≤ √(∫ f^2) * √(∫ g^2)`. -/
private lemma abs_integral_mul_le_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω, f ω * g ω ∂P| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  let A : ℝ := ∫ ω, f ω ^ 2 ∂P
  let B : ℝ := ∫ ω, f ω * g ω ∂P
  let C : ℝ := ∫ ω, g ω ^ 2 ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ ω, (t * f ω + g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (t * f ω + g ω) ^ 2 =
        (t ^ 2 * f ω ^ 2 + (2 * t) * (f ω * g ω)) + g ω ^ 2 := fun _ ↦ by ring
    simp_rw [hexp] at hnn
    have h1 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2) P := hf.integrable_sq.const_mul _
    have h2 : Integrable (fun ω ↦ (2 * t) * (f ω * g ω)) P := (hf.integrable_mul hg).const_mul _
    have h12 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 + (2 * t) * (f ω * g ω)) P := h1.add h2
    rw [integral_add h12 hg.integrable_sq, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hsq : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hB0 : B = 0 := by
        by_contra hne
        have h1 := hquad (-(C + 1) / (2 * B))
        rw [← hA0, mul_zero, zero_add] at h1
        have hcalc : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by field_simp [hne]; ring
        linarith
      rw [hB0, zero_pow two_ne_zero, ← hA0, zero_mul]
    · have h1 := hquad (-B / A)
      have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [hcalc, div_nonneg_iff] at h1
      rcases h1 with ⟨h2, _⟩ | ⟨_, h2⟩ <;> linarith
  change |B| ≤ Real.sqrt A * Real.sqrt C
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- If `E[(A_n - B_n)^2] → 0`, `E[B_n] → μ`, and `Var[B_n] → V`, then `E[A_n] → μ` and
`Var[A_n] → V`. -/
private lemma tendsto_integral_and_variance_of_tendsto_L2_sub
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A B : (n : ℕ) → Ω n → ℝ} {μ V : ℝ}
    (hA : ∀ᶠ n in atTop, MemLp (A n) 2 (P n))
    (hB : ∀ᶠ n in atTop, MemLp (B n) 2 (P n))
    (hL2 : Tendsto (fun n ↦ ∫ ω, (A n ω - B n ω) ^ 2 ∂P n) atTop (𝓝 0))
    (hmeanB : Tendsto (fun n ↦ ∫ ω, B n ω ∂P n) atTop (𝓝 μ))
    (hvarB : Tendsto (fun n ↦ Var[B n; P n]) atTop (𝓝 V)) :
    Tendsto (fun n ↦ ∫ ω, A n ω ∂P n) atTop (𝓝 μ) ∧
      Tendsto (fun n ↦ Var[A n; P n]) atTop (𝓝 V) := by
  have hsqrt_L2 : Tendsto (fun n ↦ Real.sqrt (∫ ω, (A n ω - B n ω) ^ 2 ∂P n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hL2
  have hmean_diff : Tendsto (fun n ↦ (∫ ω, A n ω ∂P n) - ∫ ω, B n ω ∂P n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsqrt_L2
    filter_upwards [hA, hB] with n hAn hBn
    have hdiff := hAn.sub hBn
    have hv := variance_nonneg (A n - B n) (P n)
    rw [variance_eq_sub hdiff] at hv
    have hsub : ∫ ω, (A n ω - B n ω) ∂P n = (∫ ω, A n ω ∂P n) - ∫ ω, B n ω ∂P n :=
      integral_sub (hAn.integrable one_le_two) (hBn.integrable one_le_two)
    simp only [Pi.pow_apply, Pi.sub_apply] at hv
    rw [hsub] at hv
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hmeanA : Tendsto (fun n ↦ ∫ ω, A n ω ∂P n) atTop (𝓝 μ) := by
    have h1 := hmean_diff.add hmeanB
    rw [zero_add] at h1
    exact h1.congr fun n ↦ sub_add_cancel _ _
  have hB2 : Tendsto (fun n ↦ ∫ ω, B n ω ^ 2 ∂P n) atTop (𝓝 (V + μ ^ 2)) := by
    refine (hvarB.add (hmeanB.pow 2)).congr' ?_
    filter_upwards [hB] with n hBn
    rw [variance_eq_sub hBn]
    simp only [Pi.pow_apply]; ring
  have hsqrt_B2 : Tendsto (fun n ↦ Real.sqrt (∫ ω, B n ω ^ 2 ∂P n))
      atTop (𝓝 (Real.sqrt (V + μ ^ 2))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hB2
  have hsq_diff : Tendsto (fun n ↦ (∫ ω, A n ω ^ 2 ∂P n) - ∫ ω, B n ω ^ 2 ∂P n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun n ↦ (∫ ω, (A n ω - B n ω) ^ 2 ∂P n) +
        2 * Real.sqrt (∫ ω, (A n ω - B n ω) ^ 2 ∂P n) *
          Real.sqrt (∫ ω, B n ω ^ 2 ∂P n)) atTop (𝓝 0) := by
      simpa using hL2.add ((hsqrt_L2.const_mul 2).mul hsqrt_B2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
    filter_upwards [hA, hB] with n hAn hBn
    have hdiff : MemLp (fun ω ↦ A n ω - B n ω) 2 (P n) := hAn.sub hBn
    have hsub_int : (∫ ω, A n ω ^ 2 ∂P n) - ∫ ω, B n ω ^ 2 ∂P n =
        (∫ ω, (A n ω - B n ω) ^ 2 ∂P n) + 2 * ∫ ω, (A n ω - B n ω) * B n ω ∂P n := by
      rw [← integral_sub hAn.integrable_sq hBn.integrable_sq]
      have hexp : ∀ ω, A n ω ^ 2 - B n ω ^ 2 =
          (A n ω - B n ω) ^ 2 + 2 * ((A n ω - B n ω) * B n ω) := fun _ ↦ by ring
      simp_rw [hexp]
      have hi1 : Integrable (fun ω ↦ (A n ω - B n ω) ^ 2) (P n) := hdiff.integrable_sq
      have hi2 : Integrable (fun ω ↦ 2 * ((A n ω - B n ω) * B n ω)) (P n) :=
        (hdiff.integrable_mul hBn).const_mul 2
      rw [integral_add hi1 hi2, integral_const_mul]
    have hcs := abs_integral_mul_le_sqrt hdiff hBn
    rw [Real.norm_eq_abs, hsub_int]
    calc |(∫ ω, (A n ω - B n ω) ^ 2 ∂P n) + 2 * ∫ ω, (A n ω - B n ω) * B n ω ∂P n|
        ≤ |∫ ω, (A n ω - B n ω) ^ 2 ∂P n| + |2 * ∫ ω, (A n ω - B n ω) * B n ω ∂P n| :=
          abs_add_le _ _
      _ = (∫ ω, (A n ω - B n ω) ^ 2 ∂P n) + 2 * |∫ ω, (A n ω - B n ω) * B n ω ∂P n| := by
          rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := by linarith
  have hA2 : Tendsto (fun n ↦ ∫ ω, A n ω ^ 2 ∂P n) atTop (𝓝 (V + μ ^ 2)) := by
    have h1 := hsq_diff.add hB2
    rw [zero_add] at h1
    exact h1.congr fun n ↦ sub_add_cancel _ _
  have hvarA : Tendsto (fun n ↦ Var[A n; P n]) atTop (𝓝 V) := by
    have h1 := hA2.sub (hmeanA.pow 2)
    rw [add_sub_cancel_right] at h1
    refine h1.congr' ?_
    filter_upwards [hA] with n hAn
    rw [variance_eq_sub hAn]; rfl
  exact ⟨hmeanA, hvarA⟩

/-- Second-moment Markov tail bound: `P.real {ω | ε ≤ |Y ω|} ≤ E[Y^2] / ε^2`. -/
private lemma probReal_abs_ge_le_integral_sq_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {ε : ℝ}
    (hY_meas : Measurable Y) (hY_lp : MemLp Y 2 P) (hε : 0 < ε) :
    P.real {ω | ε ≤ |Y ω|} ≤ (∫ ω, Y ω ^ 2 ∂P) / ε ^ 2 := by
  let s : Set Ω := {ω | ε ≤ |Y ω|}
  have hs : MeasurableSet s :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hY_meas)
  have hmul : ε ^ 2 * P.real s ≤ ∫ ω, Y ω ^ 2 ∂P := by
    calc ε ^ 2 * P.real s = ∫ _ω in s, ε ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in s, Y ω ^ 2 ∂P := setIntegral_mono_on
            (integrableOn_const (hs := measure_ne_top P s)) hY_lp.integrable_sq.integrableOn hs
            fun ω hω ↦ by rw [← sq_abs (Y ω)]; nlinarith [abs_nonneg (Y ω), show ε ≤ |Y ω| from hω]
      _ ≤ ∫ ω, Y ω ^ 2 ∂P :=
            setIntegral_le_integral hY_lp.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by linarith)

/-- Algebraic identity `√(m / log m) / m = (√(m * log m))⁻¹` for `1 ≤ m`. -/
private lemma sqrt_div_log_div_eq_inv_sqrt_mul_log {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt ((m : ℝ) / Real.log (m : ℝ)) / (m : ℝ) =
      (Real.sqrt ((m : ℝ) * Real.log (m : ℝ)))⁻¹ := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
    rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul hm_pos.le]
    have hs1 : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hs2 : Real.sqrt (Real.log (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
    rw [div_eq_iff hm_pos.ne', inv_mul_eq_div, div_eq_div_iff hs2 (mul_ne_zero hs1 hs2)]
    calc Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (Real.log (m : ℝ)))
        = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt (Real.log (m : ℝ)) := by ring
      _ = (m : ℝ) * Real.sqrt (Real.log (m : ℝ)) := by rw [Real.mul_self_sqrt hm_pos.le]

/-- Unified `L²` remainder convergence for `initLastMem (m n)`: compares the rescaled walk
`S_n * a n / n` to its `initMem`-style linear predictor `c n * (S_{m n} / b n)`. -/
private lemma tendsto_L2_sub_linear_of_initLastMem
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ℱ₀ : Filtration ℕ mΩ₀} {X₀ : ℕ → Ω₀ → ℝ}
    {p q r M₂ : ℝ} {m : ℕ → ℕ} {a b : ℕ → ℝ}
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initLastMem (m n)) (ℱ n) (X n) (P n))
    (h₀ : IsDelayedERWWithMemory p q r fullMem ℱ₀ X₀ P₀)
    (hab : ∀ᶠ n in atTop, a n / (m n : ℝ) = (b n)⁻¹)
    (hterm1 : Tendsto (fun n : ℕ ↦
        (a n ^ 2 / (n : ℝ)) * ((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ))) atTop (𝓝 0))
    (hS2 : Tendsto (fun n : ℕ ↦ (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / b n ^ 2) atTop (𝓝 M₂)) :
    Tendsto (fun n : ℕ ↦ ∫ ω,
        (partialSum (X n) n ω * a n / (n : ℝ) -
          ((p - q) + (1 - (p - q)) * ((m n : ℝ) / (n : ℝ))) *
            (partialSum (X n) (m n) ω / b n)) ^ 2 ∂P n)
      atTop (𝓝 0) := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  have hinv_m2 : Tendsto (fun n : ℕ ↦ ((m n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((m n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_top)
    simpa [inv_pow] using h1.pow 2
  have hupper : Tendsto (fun n : ℕ ↦
      24 * ((a n ^ 2 / (n : ℝ)) * ((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ))) +
        8 * (((m n : ℝ) ^ 2)⁻¹ * ((∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / b n ^ 2)))
      atTop (𝓝 0) := by
    simpa using (hterm1.const_mul 24).add ((hinv_m2.mul hS2).const_mul 8)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hupper
  filter_upwards [hm_pos, hm_le, hX, hab] with n hmp hml hXn habn
  have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlin_eq : (fun ω ↦ (partialSum (X n) n ω * a n / (n : ℝ) -
        ((p - q) + (1 - (p - q)) * ((m n : ℝ) / (n : ℝ))) *
          (partialSum (X n) (m n) ω / b n)) ^ 2) =
      fun ω ↦ (a n / (n : ℝ)) ^ 2 *
        (partialSum (X n) n ω -
          (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) *
            partialSum (X n) (m n) ω) ^ 2 := by
    ext ω
    have hcoeff : (a n / (n : ℝ)) *
        (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) =
        ((p - q) + (1 - (p - q)) * ((m n : ℝ) / (n : ℝ))) * (b n)⁻¹ := by
      rw [← habn]; field_simp [hm_pos'.ne', hn_pos'.ne']
    have hpt : partialSum (X n) n ω * a n / (n : ℝ) -
          ((p - q) + (1 - (p - q)) * ((m n : ℝ) / (n : ℝ))) *
            (partialSum (X n) (m n) ω / b n) =
        (a n / (n : ℝ)) * (partialSum (X n) n ω -
          (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) *
            partialSum (X n) (m n) ω) := by
      calc partialSum (X n) n ω * a n / (n : ℝ) -
            ((p - q) + (1 - (p - q)) * ((m n : ℝ) / (n : ℝ))) *
              (partialSum (X n) (m n) ω / b n)
          = (a n / (n : ℝ)) * partialSum (X n) n ω -
              (((p - q) + (1 - (p - q)) * ((m n : ℝ) / (n : ℝ))) * (b n)⁻¹) *
                partialSum (X n) (m n) ω := by ring
        _ = (a n / (n : ℝ)) * partialSum (X n) n ω -
              ((a n / (n : ℝ)) *
                (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ))) *
                partialSum (X n) (m n) ω := by rw [← hcoeff]
        _ = _ := by ring
    rw [hpt, mul_pow]
  rw [hlin_eq, integral_const_mul]
  have hcore := hXn.integral_partialSum_sub_initMem_linear_sq_le_of_initLastMem hmp hml
  rw [integral_nonZeroCount_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initLastMem_of_le hk.le),
    integral_partialSum_sq_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initLastMem_of_le hk.le)] at hcore
  have h1a_nn : 0 ≤ 1 - (p - q) := by linarith [hXn.hp, hXn.hq, hXn.hr, hXn.hpqr]
  have hden_ge : (m n : ℝ) ≤ (m n : ℝ) + 1 - (p - q) := by linarith
  have hden_pos : 0 < (m n : ℝ) + 1 - (p - q) := by linarith
  have hnm_nn : 0 ≤ (n : ℝ) - (m n : ℝ) := by
    have : (m n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hml
    linarith
  have hnm_le : (n : ℝ) - (m n : ℝ) ≤ (n : ℝ) := by linarith
  have hpq_nn : 0 ≤ p + q := by linarith [hXn.hp, hXn.hq]
  have hpq_le1 : p + q ≤ 1 := by linarith [hXn.hr, hXn.hpqr]
  have hN0_nn : 0 ≤ ∫ ω, nonZeroCount X₀ (m n) ω ∂P₀ :=
    integral_nonneg fun ω ↦ nonZeroCount_nonneg X₀ (m n) ω
  have hS0_nn : 0 ≤ ∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hT1 : (a n / (n : ℝ)) ^ 2 *
      (24 * ((n : ℝ) - (m n : ℝ)) * (p + q) * (∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ)) ≤
      24 * ((a n ^ 2 / (n : ℝ)) * ((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ))) := by
    have hmid : 24 * ((n : ℝ) - (m n : ℝ)) * (p + q) *
        (∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ) ≤
        24 * (n : ℝ) * 1 * (∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ) := by gcongr
    calc (a n / (n : ℝ)) ^ 2 *
          (24 * ((n : ℝ) - (m n : ℝ)) * (p + q) * (∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ))
        ≤ (a n / (n : ℝ)) ^ 2 *
            (24 * (n : ℝ) * 1 * (∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ)) :=
          mul_le_mul_of_nonneg_left hmid (sq_nonneg _)
      _ = 24 * ((a n ^ 2 / (n : ℝ)) * ((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ))) := by
          field_simp [hn_pos'.ne', hm_pos'.ne']
  have hT2 : (a n / (n : ℝ)) ^ 2 *
      (2 * (((n : ℝ) - (m n : ℝ)) * (p - q) * (1 - (p - q)) /
        ((m n : ℝ) * ((m n : ℝ) + 1 - (p - q)))) ^ 2 * ∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) ≤
      8 * (((m n : ℝ) ^ 2)⁻¹ * ((∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / b n ^ 2)) := by
    have hcoeff_sq : ((p - q) * (1 - (p - q))) ^ 2 ≤ 4 := by
      have habs : |(p - q) * (1 - (p - q))| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg h1a_nn]
        have h1 : |p - q| ≤ 1 := abs_le.mpr ⟨by linarith [hXn.hp, hXn.hq, hXn.hr, hXn.hpqr],
          by linarith [hXn.hp, hXn.hq, hXn.hr, hXn.hpqr]⟩
        have h2 : 1 - (p - q) ≤ 2 := by linarith [hXn.hp, hXn.hq, hXn.hr, hXn.hpqr]
        nlinarith [abs_nonneg (p - q)]
      rw [← sq_abs]
      nlinarith [abs_nonneg ((p - q) * (1 - (p - q)))]
    have hratio_sq : (((n : ℝ) - (m n : ℝ)) / (n : ℝ)) ^ 2 ≤ 1 := by
      have hle1 : ((n : ℝ) - (m n : ℝ)) / (n : ℝ) ≤ 1 := (div_le_one hn_pos').mpr hnm_le
      nlinarith [div_nonneg hnm_nn hn_pos'.le]
    have hden_inv : (((m n : ℝ) + 1 - (p - q)) ^ 2)⁻¹ ≤ ((m n : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hm_pos') (by nlinarith)
    have hfac_le : 2 * (((n : ℝ) - (m n : ℝ)) / (n : ℝ)) ^ 2 *
        (((p - q) * (1 - (p - q))) ^ 2 * (((m n : ℝ) + 1 - (p - q)) ^ 2)⁻¹) ≤
        8 * ((m n : ℝ) ^ 2)⁻¹ := by
      have h1 : (((p - q) * (1 - (p - q))) ^ 2 * (((m n : ℝ) + 1 - (p - q)) ^ 2)⁻¹) ≤
          4 * ((m n : ℝ) ^ 2)⁻¹ :=
        mul_le_mul hcoeff_sq hden_inv (inv_nonneg.mpr (sq_nonneg _)) (by norm_num)
      have h2 : 2 * (((n : ℝ) - (m n : ℝ)) / (n : ℝ)) ^ 2 ≤ 2 := by linarith
      calc 2 * (((n : ℝ) - (m n : ℝ)) / (n : ℝ)) ^ 2 *
            (((p - q) * (1 - (p - q))) ^ 2 * (((m n : ℝ) + 1 - (p - q)) ^ 2)⁻¹)
          ≤ 2 * (4 * ((m n : ℝ) ^ 2)⁻¹) :=
            mul_le_mul h2 h1 (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _)))
              (by norm_num)
        _ = 8 * ((m n : ℝ) ^ 2)⁻¹ := by ring
    have hrew : (a n / (n : ℝ)) ^ 2 *
        (2 * (((n : ℝ) - (m n : ℝ)) * (p - q) * (1 - (p - q)) /
          ((m n : ℝ) * ((m n : ℝ) + 1 - (p - q)))) ^ 2 * ∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) =
        (2 * (((n : ℝ) - (m n : ℝ)) / (n : ℝ)) ^ 2 *
          (((p - q) * (1 - (p - q))) ^ 2 * (((m n : ℝ) + 1 - (p - q)) ^ 2)⁻¹)) *
          ((a n / (m n : ℝ)) ^ 2 * ∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) := by
      field_simp [hn_pos'.ne', hm_pos'.ne', hden_pos.ne']
    have hS_eq : (a n / (m n : ℝ)) ^ 2 * ∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀ =
        (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / b n ^ 2 := by
      rw [habn, inv_pow, div_eq_mul_inv, mul_comm]
    rw [hrew, hS_eq]
    calc (2 * (((n : ℝ) - (m n : ℝ)) / (n : ℝ)) ^ 2 *
            (((p - q) * (1 - (p - q))) ^ 2 * (((m n : ℝ) + 1 - (p - q)) ^ 2)⁻¹)) *
            ((∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / b n ^ 2)
        ≤ (8 * ((m n : ℝ) ^ 2)⁻¹) * ((∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / b n ^ 2) :=
          mul_le_mul_of_nonneg_right hfac_le (div_nonneg hS0_nn (sq_nonneg _))
      _ = 8 * (((m n : ℝ) ^ 2)⁻¹ * ((∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / b n ^ 2)) := by ring
  calc (a n / (n : ℝ)) ^ 2 * ∫ ω, (partialSum (X n) n ω -
          (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) *
            partialSum (X n) (m n) ω) ^ 2 ∂P n
      ≤ (a n / (n : ℝ)) ^ 2 *
          (24 * ((n : ℝ) - (m n : ℝ)) * (p + q) * (∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ) +
            2 * (((n : ℝ) - (m n : ℝ)) * (p - q) * (1 - (p - q)) /
              ((m n : ℝ) * ((m n : ℝ) + 1 - (p - q)))) ^ 2 *
              ∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) :=
        mul_le_mul_of_nonneg_left hcore (sq_nonneg _)
    _ = (a n / (n : ℝ)) ^ 2 *
          (24 * ((n : ℝ) - (m n : ℝ)) * (p + q) * (∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ)) +
        (a n / (n : ℝ)) ^ 2 *
          (2 * (((n : ℝ) - (m n : ℝ)) * (p - q) * (1 - (p - q)) /
            ((m n : ℝ) * ((m n : ℝ) + 1 - (p - q)))) ^ 2 *
            ∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) := mul_add _ _ _
    _ ≤ _ := add_le_add hT1 hT2

/-- Unified distributional transfer for `initLastMem (m n)`: reduces convergence in distribution of
`S_n * a n / n` to `c n * (S_{m n} / b n)` on a full-memory walk via the `L²` remainder bound and
Slutsky's theorem (`TendstoInDistribution.add_of_tendstoInMeasure_zero`). -/
private lemma tendstoInDistribution_of_initLastMem_transfer
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ℱ₀ : Filtration ℕ mΩ₀} {X₀ : ℕ → Ω₀ → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {p q r M₂ : ℝ} {m : ℕ → ℕ} {a b : ℕ → ℝ}
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hX : ∀ n, IsDelayedERWWithMemory p q r (initLastMem (m n)) (ℱ n) (X n) (P n))
    (h₀ : IsDelayedERWWithMemory p q r fullMem ℱ₀ X₀ P₀)
    (hab : ∀ᶠ n in atTop, a n / (m n : ℝ) = (b n)⁻¹)
    (hterm1 : Tendsto (fun n : ℕ ↦
        (a n ^ 2 / (n : ℝ)) * ((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ))) atTop (𝓝 0))
    (hS2 : Tendsto (fun n : ℕ ↦ (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / b n ^ 2) atTop (𝓝 M₂))
    (hZ : TendstoInDistribution
      (fun n ω₀ ↦ ((p - q) + (1 - (p - q)) * ((m n : ℝ) / (n : ℝ))) *
        (partialSum X₀ (m n) ω₀ / b n))
      atTop Z (fun _ ↦ P₀) P') :
    TendstoInDistribution (fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ)) atTop Z P P' := by
  let c : ℕ → ℝ := fun n ↦ (p - q) + (1 - (p - q)) * ((m n : ℝ) / (n : ℝ))
  let A : (n : ℕ) → Ω n → ℝ := fun n ω ↦ c n * (partialSum (X n) (m n) ω / b n)
  let W : (n : ℕ) → Ω n → ℝ := fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ) - A n ω
  have hdecomp : (fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ)) =
      fun n ω ↦ A n ω + W n ω := by
    funext n ω; dsimp only [A, W]; ring
  have hA_id : ∀ n, IdentDistrib (A n) (fun ω₀ ↦ c n * (partialSum X₀ (m n) ω₀ / b n))
      (P n) P₀ := fun n ↦
    (identDistrib_partialSum_of_eq_mem (hX n) h₀ (fun k _ hk ↦ initLastMem_of_le hk.le)).comp
      ((measurable_id.div_const (b n)).const_mul (c n))
  have hA_dist : TendstoInDistribution A atTop Z P P' :=
    ⟨fun n ↦ (hA_id n).aemeasurable_fst, hZ.aemeasurable_limit,
      hZ.tendsto.congr fun n ↦ Subtype.ext (hA_id n).map_eq.symm⟩
  have hW_meas : ∀ n, Measurable (W n) := fun n ↦ by
    have hSm : Measurable (partialSum (X n) (m n)) :=
      ((hX n).stronglyMeasurable_partialSum (m n)).mono ((ℱ n).le (m n)) |>.measurable
    have hSn : Measurable (partialSum (X n) n) :=
      ((hX n).stronglyMeasurable_partialSum n).mono ((ℱ n).le n) |>.measurable
    exact ((hSn.mul_const (a n)).div_const (n : ℝ)).sub ((hSm.div_const (b n)).const_mul (c n))
  have hW_lp : ∀ n, MemLp (W n) 2 (P n) := fun n ↦ by
    have h1 : MemLp (fun ω ↦ partialSum (X n) n ω * a n / (n : ℝ)) 2 (P n) := by
      simpa only [div_eq_mul_inv] using (((hX n).memLp_partialSum n 2).mul_const _).mul_const _
    have h2 : MemLp (A n) 2 (P n) := by
      have hdiv : MemLp (fun ω ↦ partialSum (X n) (m n) ω / b n) 2 (P n) := by
        simpa only [div_eq_mul_inv] using ((hX n).memLp_partialSum (m n) 2).mul_const _
      exact hdiv.const_mul (c n)
    exact h1.sub h2
  have hW_L2 : Tendsto (fun n ↦ ∫ ω, W n ω ^ 2 ∂P n) atTop (𝓝 0) :=
    tendsto_L2_sub_linear_of_initLastMem hm_le hm_top (Eventually.of_forall hX) h₀ hab hterm1 hS2
  rw [hdecomp]
  refine hA_dist.add_of_tendstoInMeasure_zero (fun n ↦ (hW_meas n).aemeasurable) fun ε hε ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using hW_L2.div_const (ε ^ 2))
  simpa [Real.norm_eq_abs] using probReal_abs_ge_le_integral_sq_div (hW_meas n) (hW_lp n) hε

/-- Unified moment and variance limit transfer for an ordinary ERW with `initLastMem (m n)`. -/
private lemma tendsto_mean_and_variance_of_initLastMem_erw
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ℱ₀ : Filtration ℕ mΩ₀} {X₀ : ℕ → Ω₀ → ℝ}
    {p μ₀ V₀ : ℝ} {m : ℕ → ℕ} {a b : ℕ → ℝ}
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsERWWithMemory p (initLastMem (m n)) (ℱ n) (X n) (P n))
    (h₀ : IsERWWithMemory p fullMem ℱ₀ X₀ P₀)
    (hab : ∀ᶠ n in atTop, a n / (m n : ℝ) = (b n)⁻¹)
    (ha_sq_div : Tendsto (fun n : ℕ ↦ a n ^ 2 / (n : ℝ)) atTop (𝓝 0))
    (hmean0 : Tendsto (fun n : ℕ ↦ ∫ ω, partialSum X₀ (m n) ω / b n ∂P₀) atTop (𝓝 μ₀))
    (hvar0 : Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum X₀ (m n) ω / b n; P₀]) atTop (𝓝 V₀)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, partialSum (X n) n ω * a n / (n : ℝ) ∂P n)
      atTop (𝓝 ((2 * p - 1) * μ₀)) ∧
    Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω * a n / (n : ℝ); P n])
      atTop (𝓝 ((2 * p - 1) ^ 2 * V₀)) := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  let c : ℕ → ℝ := fun n ↦ (p - (1 - p)) + (1 - (p - (1 - p))) * ((m n : ℝ) / (n : ℝ))
  let A : (n : ℕ) → Ω n → ℝ := fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ)
  let B : (n : ℕ) → Ω n → ℝ := fun n ω ↦ c n * (partialSum (X n) (m n) ω / b n)
  have hc : Tendsto c atTop (𝓝 (2 * p - 1)) := by
    have h1 := (tendsto_const_nhds (x := p - (1 - p))).add
      (hm_ratio.const_mul (1 - (p - (1 - p))))
    simpa [c, show p - (1 - p) = 2 * p - 1 by ring] using h1
  have hS2 : Tendsto (fun n : ℕ ↦ (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / b n ^ 2)
      atTop (𝓝 (V₀ + μ₀ ^ 2)) := by
    refine (hvar0.add (hmean0.pow 2)).congr fun n ↦ ?_
    have hlp : MemLp (fun ω ↦ partialSum X₀ (m n) ω / b n) 2 P₀ := by
      simpa only [div_eq_mul_inv] using (h₀.memLp_partialSum (m n) 2).mul_const _
    rw [variance_eq_sub hlp]
    simp only [Pi.pow_apply, div_pow, integral_div]
    ring
  have hterm1 : Tendsto (fun n : ℕ ↦
      (a n ^ 2 / (n : ℝ)) * ((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ))) atTop (𝓝 0) := by
    refine ha_sq_div.congr' ?_
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN : ∫ ω, nonZeroCount X₀ (m n) ω ∂P₀ = (m n : ℝ) := by
      rw [integral_congr_ae (h₀.ae_nonZeroCount_eq (m n)), integral_const]; simp
    rw [hN, div_self hm_pos'.ne', mul_one]
  have hL2 : Tendsto (fun n ↦ ∫ ω, (A n ω - B n ω) ^ 2 ∂P n) atTop (𝓝 0) :=
    tendsto_L2_sub_linear_of_initLastMem hm_le hm_top hX h₀ hab hterm1 hS2
  have hA_lp : ∀ᶠ n in atTop, MemLp (A n) 2 (P n) := hX.mono fun n hXn ↦ by
    simpa only [A, div_eq_mul_inv] using (((hXn.memLp_partialSum n 2).mul_const _).mul_const _)
  have hB_lp : ∀ᶠ n in atTop, MemLp (B n) 2 (P n) := hX.mono fun n hXn ↦ by
    have hdiv : MemLp (fun ω ↦ partialSum (X n) (m n) ω / b n) 2 (P n) := by
      simpa only [div_eq_mul_inv] using (hXn.memLp_partialSum (m n) 2).mul_const _
    exact hdiv.const_mul (c n)
  have hmeanB : Tendsto (fun n ↦ ∫ ω, B n ω ∂P n) atTop (𝓝 ((2 * p - 1) * μ₀)) := by
    refine (hc.mul hmean0).congr' ?_
    filter_upwards [hX] with n hXn
    have hid := ((identDistrib_partialSum_of_eq_mem hXn h₀
      (fun k _ hk ↦ initLastMem_of_le hk.le)).comp (measurable_id.div_const (b n))).integral_eq
    dsimp only [Function.comp_def, id_eq] at hid
    dsimp only [B]
    rw [integral_const_mul, hid]
  have hvarB : Tendsto (fun n ↦ Var[B n; P n]) atTop (𝓝 ((2 * p - 1) ^ 2 * V₀)) := by
    refine ((hc.pow 2).mul hvar0).congr' ?_
    filter_upwards [hX] with n hXn
    have hid := ((identDistrib_partialSum_of_eq_mem hXn h₀
      (fun k _ hk ↦ initLastMem_of_le hk.le)).comp (measurable_id.div_const (b n))).variance_eq
    dsimp only [Function.comp_def, id_eq] at hid
    dsimp only [B]
    rw [variance_const_mul, hid]
  exact tendsto_integral_and_variance_of_tendsto_L2_sub hA_lp hB_lp hL2 hmeanB hvarB

end Helpers

/-! ## Section 2: Theorem 5.2(c) (Delayed Supercritical Limit Distribution) -/

section Theorem52

/-- **Theorem 5.2(c)** (`3 * q < p`, `r < 1`, covering all `1 / 2 < p - q`): for a triangular array
of delayed ERWs with initial-plus-last memory `initLastMem (m n)` and any full-memory delayed ERW
`(X', P')` with superdiffusive limit `L' = superdiffusiveLimit p q r ℱ' X' P'`,
`S_n * (m n) ^ (1 + q - p) / n →_d (p - q) * L'`. -/
theorem theorem_5_2_c
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ' : Filtration ℕ mΩ'} {X' : ℕ → Ω' → ℝ}
    {p q r : ℝ} {m : ℕ → ℕ}
    (hsup : 3 * q < p) (hr1 : r < 1)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsDelayedERWWithMemory p q r (initLastMem (m n)) (ℱ n) (X n) (P n))
    (h' : IsDelayedERWWithMemory p q r fullMem ℱ' X' P') :
    TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (1 + q - p) / (n : ℝ))
      atTop
      (fun ω' ↦ (p - q) * superdiffusiveLimit p q r ℱ' X' P' ω')
      P P' := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  have hae : ∀ᵐ ω' ∂P', Tendsto (fun n : ℕ ↦ partialSum X' (m n) ω' / (m n : ℝ) ^ (p - q))
      atTop (𝓝 (superdiffusiveLimit p q r ℱ' X' P' ω')) := by
    filter_upwards [ae_tendsto_superdiffusiveLimit h' hsup hr1] with ω' hω'
    exact hω'.comp hm_top
  have hdist0 : TendstoInDistribution
      (fun n ω' ↦ partialSum X' (m n) ω' / (m n : ℝ) ^ (p - q))
      atTop (superdiffusiveLimit p q r ℱ' X' P') (fun _ ↦ P') P' :=
    tendstoInDistribution_of_ae_tendsto
      (fun n ↦ (((h'.stronglyMeasurable_partialSum (m n)).mono
        (ℱ'.le (m n))).aemeasurable).div_const _)
      (memLp_superdiffusiveLimit h' hsup hr1).aestronglyMeasurable.aemeasurable
      hae
  have hc : Tendsto (fun n : ℕ ↦ (p - q) + (1 - (p - q)) * ((m n : ℝ) / (n : ℝ)))
      atTop (𝓝 (p - q)) := by
    simpa using (tendsto_const_nhds.add (hm_ratio.const_mul (1 - (p - q))))
  have hscaled := tendstoInDistribution_mul_const_of_tendsto hdist0 hc
  have hab : ∀ᶠ n in atTop, (m n : ℝ) ^ (1 + q - p) / (m n : ℝ) = ((m n : ℝ) ^ (p - q))⁻¹ := by
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_neg hm_pos'.le, div_eq_iff hm_pos'.ne', ← Real.rpow_add_one hm_pos'.ne']
    congr 1; ring
  have hN0 : Tendsto (fun n : ℕ ↦ (∫ ω, nonZeroCount X' (m n) ω ∂P') / (m n : ℝ) ^ (1 - r))
      atTop (𝓝 (1 / Real.Gamma (1 - r))) := by
    have h1 := ((tendsto_gamma_add_div_gamma_mul_rpow (1 - r)).div_const
      (Real.Gamma (1 - r))).comp hm_top
    refine h1.congr' ?_
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_apply]
    rw [integral_nonZeroCount_fullMem h' hr1 hmp,
      show (m n : ℝ) + 1 - r = (m n : ℝ) + (1 - r) by ring]
    field_simp [(Real.rpow_pos_of_pos hm_pos' _).ne']
  have hpow_neg : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ (3 * q - p)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < p - 3 * q)).comp
      (tendsto_natCast_atTop_atTop.comp hm_top)).congr fun n ↦ by
        dsimp only [Function.comp_apply]; congr 1; ring
  have hterm1 : Tendsto (fun n : ℕ ↦
      (((m n : ℝ) ^ (1 + q - p)) ^ 2 / (n : ℝ)) *
        ((∫ ω, nonZeroCount X' (m n) ω ∂P') / (m n : ℝ))) atTop (𝓝 0) := by
    have hprod := (hm_ratio.mul hpow_neg).mul hN0
    rw [mul_zero, zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hm_pos, hm_le] with n hmp hml
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1r_ne : (m n : ℝ) ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
    have hexp : (m n : ℝ) ^ (3 * q - p) * (m n : ℝ) ^ 2 =
        ((m n : ℝ) ^ (1 + q - p)) ^ 2 * (m n : ℝ) ^ (1 - r) := by
      rw [← Real.rpow_two, ← Real.rpow_mul_natCast hm_pos'.le, ← Real.rpow_add hm_pos',
        ← Real.rpow_add hm_pos']
      congr 1; push_cast; linarith [h'.hpqr]
    have hmul : (m n : ℝ) / (n : ℝ) * (m n : ℝ) ^ (3 * q - p) *
          ((∫ ω, nonZeroCount X' (m n) ω ∂P') / (m n : ℝ) ^ (1 - r)) =
        (((m n : ℝ) ^ (3 * q - p) * (m n : ℝ) ^ 2) /
          ((n : ℝ) * (m n : ℝ) * (m n : ℝ) ^ (1 - r))) *
          (∫ ω, nonZeroCount X' (m n) ω ∂P') := by
      field_simp [hn_pos'.ne', hm_pos'.ne', h1r_ne]
    rw [hmul, hexp]
    field_simp [hn_pos'.ne', hm_pos'.ne', h1r_ne]
  have hS2 : Tendsto (fun n : ℕ ↦
      (∫ ω, partialSum X' (m n) ω ^ 2 ∂P') / ((m n : ℝ) ^ (p - q)) ^ 2)
      atTop (𝓝 ((p + q) / ((p - 3 * q) * Real.Gamma (2 * (p - q))))) := by
    refine ((tendsto_integral_partialSum_sq_div_supercrit h' hsup hr1).comp hm_top).congr' ?_
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul_natCast hm_pos'.le]; congr 2; push_cast; ring
  exact tendstoInDistribution_of_initLastMem_transfer hm_le hm_top hX h' hab hterm1 hS2 hscaled

end Theorem52

/-! ## Section 3: Theorem 5.1 (Ordinary ERW Limit Distributions in All Three Regimes) -/

section Theorem51

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
  {p : ℝ} {m : ℕ → ℕ}

/-- **Theorem 5.1(a)** (`0 < p < 3 / 4`, including `p = 1 / 2`):
`S_n * √(m n) / n →_d N(0, (2 * p - 1) ^ 2 / (3 - 4 * p))` under `initLastMem (m n)`. -/
theorem theorem_5_1_a
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hp0 : 0 < p) (hp34 : p < 3 / 4)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsERWWithMemory p (initLastMem (m n)) (ℱ n) (X n) (P n))
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨(2 * p - 1) ^ 2 / (3 - 4 * p),
        div_nonneg (sq_nonneg _) (by linarith)⟩) P') :
    TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ)) atTop Z P P' := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_isERWWithMemory p hp0.le (by linarith)
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  let v₀ : ℝ≥0 := NNReal.mk (1 / (3 - 4 * p)) (div_nonneg zero_le_one (by linarith))
  have hclt0 := tendstoInDistribution_erw_subcrit_id h₀ hp0 hp34
  have hclt_m : TendstoInDistribution
      (fun n ω₀ ↦ partialSum X₀ (m n) ω₀ / Real.sqrt (m n : ℝ)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P₀) (gaussianReal 0 v₀) :=
    ⟨fun n ↦ hclt0.forall_aemeasurable (m n), hclt0.aemeasurable_limit, hclt0.tendsto.comp hm_top⟩
  have hc : Tendsto (fun n : ℕ ↦
      (p - (1 - p)) + (1 - (p - (1 - p))) * ((m n : ℝ) / (n : ℝ)))
      atTop (𝓝 (2 * p - 1)) := by
    have h1 := (tendsto_const_nhds (x := p - (1 - p))).add
      (hm_ratio.const_mul (1 - (p - (1 - p))))
    simpa [show p - (1 - p) = 2 * p - 1 by ring] using h1
  have hv_eq : NNReal.mk ((2 * p - 1) ^ 2) (sq_nonneg _) * v₀ =
      ⟨(2 * p - 1) ^ 2 / (3 - 4 * p), div_nonneg (sq_nonneg _) (by linarith)⟩ := by
    apply Subtype.ext
    change (2 * p - 1) ^ 2 * (1 / (3 - 4 * p)) = (2 * p - 1) ^ 2 / (3 - 4 * p)
    ring
  have hscaled := tendstoInDistribution_mul_const_gaussianReal_of_tendsto hclt_m
    (HasLaw.id (μ := gaussianReal 0 v₀)) hc (hv_eq.symm ▸ hZ)
  have hab : ∀ᶠ n in atTop, Real.sqrt (m n : ℝ) / (m n : ℝ) = (Real.sqrt (m n : ℝ))⁻¹ := by
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne : Real.sqrt (m n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos').ne'
    rw [div_eq_iff hm_pos'.ne', inv_mul_eq_div, eq_div_iff hne, Real.mul_self_sqrt hm_pos'.le]
  have hterm1 : Tendsto (fun n : ℕ ↦
      (Real.sqrt (m n : ℝ) ^ 2 / (n : ℝ)) *
        ((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ))) atTop (𝓝 0) := by
    refine hm_ratio.congr' ?_
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN : ∫ ω, nonZeroCount X₀ (m n) ω ∂P₀ = (m n : ℝ) := by
      rw [integral_congr_ae (h₀.ae_nonZeroCount_eq (m n)), integral_const]; simp
    rw [Real.sq_sqrt (Nat.cast_nonneg _), hN, div_self hm_pos'.ne', mul_one]
  have hS2 : Tendsto (fun n : ℕ ↦ (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / Real.sqrt (m n : ℝ) ^ 2)
      atTop (𝓝 (1 / (3 - 4 * p))) := by
    have h1 := (tendsto_integral_partialSum_sq_div_rpow_subcrit h₀ (by linarith) (by linarith)
      (by norm_num)).comp hm_top
    rw [show (p + (1 - p)) / ((3 * (1 - p) - p) * Real.Gamma (p + (1 - p))) = 1 / (3 - 4 * p) by
      rw [show p + (1 - p) = 1 by ring, Real.Gamma_one, mul_one]; ring_nf] at h1
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [sub_zero, Real.rpow_one, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact tendstoInDistribution_of_initLastMem_transfer hm_le hm_top hX h₀ hab hterm1 hS2 hscaled

/-- **Theorem 5.1(b)** (`p = 3 / 4`):
`S_n * √(m n / log (m n)) / n →_d N(0, 1 / 4)` under `initLastMem (m n)`. -/
theorem theorem_5_1_b
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsERWWithMemory (3 / 4) (initLastMem (m n)) (ℱ n) (X n) (P n))
    (hZ : HasLaw Z (gaussianReal 0 ⟨1 / 4, by norm_num⟩) P') :
    TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ))
      atTop Z P P' := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  have hm2 : ∀ᶠ n in atTop, 2 ≤ m n := hm_top.eventually (eventually_ge_atTop 2)
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_isERWWithMemory (3 / 4) (by norm_num) (by norm_num)
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  have hclt0 := tendstoInDistribution_erw_crit_id h₀
  have hclt_m : TendstoInDistribution
      (fun n ω₀ ↦ partialSum X₀ (m n) ω₀ / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1) :=
    ⟨fun n ↦ hclt0.forall_aemeasurable (m n), hclt0.aemeasurable_limit, hclt0.tendsto.comp hm_top⟩
  have hc : Tendsto (fun n : ℕ ↦
      ((3 / 4 : ℝ) - (1 - 3 / 4)) + (1 - ((3 / 4 : ℝ) - (1 - 3 / 4))) * ((m n : ℝ) / (n : ℝ)))
      atTop (𝓝 (1 / 2)) := by
    have h1 := (tendsto_const_nhds (x := (3 / 4 : ℝ) - (1 - 3 / 4))).add
      (hm_ratio.const_mul (1 - ((3 / 4 : ℝ) - (1 - 3 / 4))))
    simpa [show (3 / 4 : ℝ) - (1 - 3 / 4) = 1 / 2 by norm_num] using h1
  have hv_eq : NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) =
      ⟨1 / 4, by norm_num⟩ := by
    apply Subtype.ext; change (1 / 2 : ℝ) ^ 2 * 1 = 1 / 4; norm_num
  have hscaled := tendstoInDistribution_mul_const_gaussianReal_of_tendsto hclt_m
    (HasLaw.id (μ := gaussianReal 0 1)) hc (hv_eq.symm ▸ hZ)
  have hab : ∀ᶠ n in atTop,
      Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (m n : ℝ) =
        (Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)))⁻¹ :=
    hm_pos.mono fun _ hmp ↦ sqrt_div_log_div_eq_inv_sqrt_mul_log hmp
  have hterm1 : Tendsto (fun n : ℕ ↦
      (Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) ^ 2 / (n : ℝ)) *
        ((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ))) atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (m n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_top)
    refine (hm_ratio.div_atTop hlog_top).congr' ?_
    filter_upwards [hm2] with n hm2n
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
    have hN : ∫ ω, nonZeroCount X₀ (m n) ω ∂P₀ = (m n : ℝ) := by
      rw [integral_congr_ae (h₀.ae_nonZeroCount_eq (m n)), integral_const]; simp
    rw [Real.sq_sqrt (div_nonneg hm_pos'.le hlog_pos.le), hN, div_self hm_pos'.ne', mul_one]
    ring
  have hS2 : Tendsto (fun n : ℕ ↦
      (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)) ^ 2)
      atTop (𝓝 1) := by
    have h1 := (tendsto_integral_partialSum_sq_div_crit h₀ (by norm_num) (by norm_num)).comp hm_top
    rw [sub_zero, Real.Gamma_one, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [hm2] with n hm2n
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
    dsimp only [Function.comp_apply]
    rw [Real.rpow_one, Real.sq_sqrt (mul_nonneg hm_pos'.le hlog_pos.le)]
  exact tendstoInDistribution_of_initLastMem_transfer hm_le hm_top hX h₀ hab hterm1 hS2 hscaled

/-- **Theorem 5.1(c)** (`3 / 4 < p`): for any full-memory ERW `(X', P')` with superdiffusive limit
`L = superdiffusiveLimit p (1 - p) 0 ℱ' X' P'`,
`S_n * (m n) ^ (2 * (1 - p)) / n →_d (2 * p - 1) * L` under `initLastMem (m n)`. -/
theorem theorem_5_1_c
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ' : Filtration ℕ mΩ'} {X' : ℕ → Ω' → ℝ}
    (hp34 : 3 / 4 < p)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsERWWithMemory p (initLastMem (m n)) (ℱ n) (X n) (P n))
    (h' : IsERWWithMemory p fullMem ℱ' X' P') :
    TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ))
      atTop (fun ω' ↦ (2 * p - 1) * superdiffusiveLimit p (1 - p) 0 ℱ' X' P' ω') P P' := by
  have h := theorem_5_2_c (by linarith) (by norm_num) hm_le hm_top hm_ratio hX h'
  have h1 : (1 + (1 - p) - p : ℝ) = 2 * (1 - p) := by ring
  have h2 : (p - (1 - p) : ℝ) = 2 * p - 1 := by ring
  simpa only [h1, h2] using h

end Theorem51

/-! ## Section 4: Remark 5.1 (Unchanged Moment and Variance Limits Under `initLastMem (m n)`) -/

section Remark51

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
  {p : ℝ} {m : ℕ → ℕ}

/-- **Remark 5.1(a)** (`0 < p < 3 / 4`): under `initLastMem (m n)`, the rescaled mean and variance
limits from Proposition 3.1(a) remain unchanged: `E[S_n * √(m n) / n] → 0` and
`Var[S_n * √(m n) / n] → (2 * p - 1) ^ 2 / (3 - 4 * p)`. -/
theorem remark_5_1_a
    (hp0 : 0 < p) (hp34 : p < 3 / 4)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsERWWithMemory p (initLastMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ) ∂P n)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ); P n])
      atTop (𝓝 ((2 * p - 1) ^ 2 / (3 - 4 * p))) := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_isERWWithMemory p hp0.le (by linarith)
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  have hab : ∀ᶠ n in atTop, Real.sqrt (m n : ℝ) / (m n : ℝ) = (Real.sqrt (m n : ℝ))⁻¹ := by
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne : Real.sqrt (m n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos').ne'
    rw [div_eq_iff hm_pos'.ne', inv_mul_eq_div, eq_div_iff hne, Real.mul_self_sqrt hm_pos'.le]
  have ha_sq : Tendsto (fun n : ℕ ↦ Real.sqrt (m n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    hm_ratio.congr fun n ↦ by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have hmean0 : Tendsto (fun n : ℕ ↦ ∫ ω, partialSum X₀ (m n) ω / Real.sqrt (m n : ℝ) ∂P₀)
      atTop (𝓝 0) :=
    ((tendsto_integral_partialSum_div_sqrt_erw_subcrit h₀ hp0 hp34).comp hm_top).congr fun n ↦
      (integral_div _ _).symm
  have hvar0 : Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum X₀ (m n) ω / Real.sqrt (m n : ℝ); P₀])
      atTop (𝓝 (1 / (3 - 4 * p))) := by
    refine ((tendsto_variance_partialSum_div_erw_subcrit h₀ hp0 hp34).comp hm_top).congr' ?_
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv : Var[fun ω ↦ partialSum X₀ (m n) ω / Real.sqrt (m n : ℝ); P₀] =
        Var[partialSum X₀ (m n); P₀] * ((Real.sqrt (m n : ℝ))⁻¹) ^ 2 := by
      simpa only [div_eq_mul_inv] using
        variance_mul_const ((Real.sqrt (m n : ℝ))⁻¹) (partialSum X₀ (m n)) P₀
    dsimp only [Function.comp_apply]
    rw [hv, inv_pow, Real.sq_sqrt hm_pos'.le, div_eq_mul_inv]
  have h := tendsto_mean_and_variance_of_initLastMem_erw hm_le hm_top hm_ratio hX h₀
    hab ha_sq hmean0 hvar0
  simpa only [mul_zero, mul_one_div] using h

/-- **Remark 5.1(b)** (`p = 3 / 4`): under `initLastMem (m n)`, the rescaled mean and variance
limits from Proposition 3.1(b) remain unchanged: `E[S_n * √(m n / log (m n)) / n] → 0` and
`Var[S_n * √(m n / log (m n)) / n] → 1 / 4`. -/
theorem remark_5_1_b
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsERWWithMemory (3 / 4) (initLastMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, partialSum (X n) n ω * Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ) ∂P n)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω *
          Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ); P n])
      atTop (𝓝 (1 / 4)) := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  have hm2 : ∀ᶠ n in atTop, 2 ≤ m n := hm_top.eventually (eventually_ge_atTop 2)
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_isERWWithMemory (3 / 4) (by norm_num) (by norm_num)
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  have hab : ∀ᶠ n in atTop,
      Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (m n : ℝ) =
        (Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)))⁻¹ :=
    hm_pos.mono fun _ hmp ↦ sqrt_div_log_div_eq_inv_sqrt_mul_log hmp
  have ha_sq : Tendsto (fun n : ℕ ↦
      Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (m n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_top)
    refine (hm_ratio.div_atTop hlog_top).congr' ?_
    filter_upwards [hm2] with n hm2n
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
    rw [Real.sq_sqrt (div_nonneg hm_pos'.le hlog_pos.le)]; ring
  have hmean0 : Tendsto (fun n : ℕ ↦
      ∫ ω, partialSum X₀ (m n) ω / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)) ∂P₀)
      atTop (𝓝 0) :=
    ((tendsto_integral_partialSum_div_erw_crit h₀).comp hm_top).congr fun n ↦
      (integral_div _ _).symm
  have hvar0 : Tendsto (fun n : ℕ ↦
      Var[fun ω ↦ partialSum X₀ (m n) ω / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)); P₀])
      atTop (𝓝 1) := by
    refine ((tendsto_variance_partialSum_div_erw_crit h₀).comp hm_top).congr' ?_
    filter_upwards [hm2] with n hm2n
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
    have hv : Var[fun ω ↦ partialSum X₀ (m n) ω /
        Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)); P₀] =
        Var[partialSum X₀ (m n); P₀] * ((Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)))⁻¹) ^ 2 := by
      simpa only [div_eq_mul_inv] using
        variance_mul_const ((Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)))⁻¹)
          (partialSum X₀ (m n)) P₀
    dsimp only [Function.comp_apply]
    rw [hv, inv_pow, Real.sq_sqrt (mul_nonneg hm_pos'.le hlog_pos.le), div_eq_mul_inv]
  have h := tendsto_mean_and_variance_of_initLastMem_erw hm_le hm_top hm_ratio hX h₀
    hab ha_sq hmean0 hvar0
  simpa only [mul_zero, mul_one, show (2 * (3 / 4 : ℝ) - 1) ^ 2 = 1 / 4 by norm_num] using h

/-- **Remark 5.1(c)** (`3 / 4 < p`): under `initLastMem (m n)`, the rescaled mean and variance
limits from Proposition 3.1(c) remain unchanged. -/
theorem remark_5_1_c
    (hp34 : 3 / 4 < p)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsERWWithMemory p (initLastMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ) ∂P n)
      atTop (𝓝 ((2 * p - 1) * ((2 * p - 1) / Real.Gamma (2 * p)))) ∧
    Tendsto (fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ); P n])
      atTop (𝓝 ((2 * p - 1) ^ 2 *
        (1 / ((4 * p - 3) * Real.Gamma (2 * (2 * p - 1))) -
          (2 * p - 1) ^ 2 / Real.Gamma (2 * p) ^ 2))) := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  obtain ⟨_, hX0⟩ := hX.exists
  have hp1 : p ≤ 1 := by linarith [hX0.hq]
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_isERWWithMemory p (by linarith) hp1
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  have hab : ∀ᶠ n in atTop,
      (m n : ℝ) ^ (2 * (1 - p)) / (m n : ℝ) = ((m n : ℝ) ^ (2 * p - 1))⁻¹ := by
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_neg hm_pos'.le, div_eq_iff hm_pos'.ne', ← Real.rpow_add_one hm_pos'.ne']
    congr 1; ring
  have ha_sq : Tendsto (fun n : ℕ ↦ ((m n : ℝ) ^ (2 * (1 - p))) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have hpow_neg : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ (3 - 4 * p)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 4 * p - 3)).comp
        (tendsto_natCast_atTop_atTop.comp hm_top)).congr fun n ↦ by
          dsimp only [Function.comp_apply]; congr 1; ring
    have hprod := hm_ratio.mul hpow_neg
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_mul_natCast hm_pos'.le, div_mul_eq_mul_div,
      mul_comm (m n : ℝ) ((m n : ℝ) ^ (3 - 4 * p)), ← Real.rpow_add_one hm_pos'.ne']
    congr 2; push_cast; ring
  have hmean0 := (tendsto_integral_partialSum_div_erw_supercrit h₀ hp34).comp hm_top
  have hvar0 := (tendsto_variance_partialSum_div_erw_supercrit h₀ hp34).comp hm_top
  exact tendsto_mean_and_variance_of_initLastMem_erw hm_le hm_top hm_ratio hX h₀
    hab ha_sq hmean0 hvar0

end Remark51

end Papers.arxiv_2110_13497
