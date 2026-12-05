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

public import Papers.arxiv_2110_13497.DelayedFullMemCLT

import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Repaired Scale-Mixture CLTs for Delayed ERW with Increasing Memory

This module applies the full-memory scale-mixture central limit theorems and unified transfer
lemmas from `DelayedFullMemCLT` to prove the repaired distributional limit theorems for delayed
elephant random walks with gradually increasing memory (`initMem (m n)` and `initLastMem (m n)`):

* `theorem_4_1_a_repaired`, `theorem_4_1_b_repaired`, and `remark_4_2_repaired`: repaired
  distributional limit theorems for initial-segment memory `initMem (m n)` in the subcritical
  (`0 < p < 3 * q`), critical (`p = 3 * q`), and symmetric (`p = q`) regimes (`0 ≤ r < 1`).
* `theorem_5_2_a_repaired` and `theorem_5_2_b_repaired`: repaired distributional limit theorems
  for initial-plus-last memory `initLastMem (m n)` in the subcritical and critical regimes.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

/-! ## Section 1: Repaired Theorem 4.1(a), Theorem 4.1(b), and Remark 4.2 (`initMem`) -/

section InitMemDelayedCLT

/-- **Theorem 4.1(a) (repaired)**: for a triangular array of delayed ERWs with initial-segment
memory `initMem (m n)` where `m n → ∞`, `m n / n → 0`, `0 ≤ r < 1`, and `0 < p < 3 * q`,
`S_n * (m n) ^ ((1 + r) / 2) / n` converges in distribution to `(p - q) * √(Y / Γ(2 - r)) * Z`,
where `Y = nonZeroLimit r ℱ₁ X₁ P₁` and `Z ~ N(0, (p + q) / (3 * q - p))` are independent. -/
theorem theorem_4_1_a_repaired
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω₁ Ω' : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ' : MeasurableSpace Ω'}
    {P₁ : Measure Ω₁} {P' : Measure Ω'}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P']
    {ℱ₁ : Filtration ℕ mΩ₁} {X₁ : ℕ → Ω₁ → ℝ} {Z : Ω' → ℝ}
    {p q r : ℝ} {m : ℕ → ℕ}
    (hr1 : r < 1) (hp0 : 0 < p) (hsub : p < 3 * q)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n))
    (h₁ : IsDelayedERWWithMemory p q r fullMem ℱ₁ X₁ P₁)
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨(p + q) / (3 * q - p),
        div_nonneg (by linarith [h₁.hp, h₁.hq]) (by linarith)⟩) P') :
    TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ ((1 + r) / 2) / (n : ℝ))
      atTop
      (fun (ω : Ω₁ × Ω') ↦
        (p - q) * Real.sqrt (nonZeroLimit r ℱ₁ X₁ P₁ ω.1 / Real.Gamma (2 - r)) * Z ω.2)
      P (P₁.prod P') := by
  have hfull := tendstoInDistribution_delayed_fullMem_subcrit hr1 hp0 hsub h₁ h₁ hZ
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  have hab : ∀ᶠ n in atTop,
      (m n : ℝ) ^ ((1 + r) / 2) / (m n : ℝ) = ((m n : ℝ) ^ ((1 - r) / 2))⁻¹ := by
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_neg hm_pos'.le, div_eq_iff hm_pos'.ne', ← Real.rpow_add_one hm_pos'.ne']
    congr 1; ring
  have ha_le : ∀ᶠ n in atTop, ((m n : ℝ) ^ ((1 + r) / 2)) ^ 2 ≤ (m n : ℝ) ^ (1 + r) := by
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_mul_natCast hm_pos'.le]; exact le_of_eq (by congr 1; push_cast; ring)
  simpa only [mul_assoc] using tendstoInDistribution_of_initMem_delayed_transfer
    hr1 hm_le hm_top hm_ratio hX h₁ hab ha_le hfull

/-- **Theorem 4.1(b) (repaired)**: for a triangular array of delayed ERWs with initial-segment
memory `initMem (m n)` where `m n → ∞`, `m n / n → 0`, `0 ≤ r < 1`, and `p = 3 * q`,
`S_n * (m n) ^ ((1 + r) / 2) / (n * √(log (m n)))` converges in distribution to
`(p - q) * √((1 - r) * (Y / Γ(2 - r))) * Z`, where `Y = nonZeroLimit r ℱ₁ X₁ P₁` and `Z ~ N(0, 1)`
are independent. -/
theorem theorem_4_1_b_repaired
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω₁ Ω' : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ' : MeasurableSpace Ω'}
    {P₁ : Measure Ω₁} {P' : Measure Ω'}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P']
    {ℱ₁ : Filtration ℕ mΩ₁} {X₁ : ℕ → Ω₁ → ℝ} {Z : Ω' → ℝ}
    {p q r : ℝ} {m : ℕ → ℕ}
    (hr1 : r < 1) (hcrit : p = 3 * q)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n))
    (h₁ : IsDelayedERWWithMemory p q r fullMem ℱ₁ X₁ P₁)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ ((1 + r) / 2) /
        ((n : ℝ) * Real.sqrt (Real.log (m n : ℝ))))
      atTop
      (fun (ω : Ω₁ × Ω') ↦
        (p - q) * Real.sqrt ((1 - r) * (nonZeroLimit r ℱ₁ X₁ P₁ ω.1 / Real.Gamma (2 - r))) *
          Z ω.2)
      P (P₁.prod P') := by
  have hfull := tendstoInDistribution_delayed_fullMem_crit hr1 hcrit h₁ h₁ hZ
  have hm2 : ∀ᶠ n in atTop, 2 ≤ m n := hm_top.eventually (eventually_ge_atTop 2)
  have hlog_ge1 : ∀ᶠ n in atTop, 1 ≤ Real.log (m n : ℝ) :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hm_top).eventually
      (eventually_ge_atTop 1)
  let a : ℕ → ℝ := fun n ↦ (m n : ℝ) ^ ((1 + r) / 2) / Real.sqrt (Real.log (m n : ℝ))
  let b : ℕ → ℝ := fun k ↦ Real.sqrt ((k : ℝ) ^ (1 - r) * Real.log (k : ℝ))
  have hab : ∀ᶠ n in atTop, a n / (m n : ℝ) = (b (m n))⁻¹ := by
    filter_upwards [hm2] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
    have hsqrt_pow : Real.sqrt ((m n : ℝ) ^ (1 - r)) = (m n : ℝ) ^ ((1 - r) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos'.le]; congr 1; ring
    have hpow_mul : (m n : ℝ) ^ ((1 + r) / 2) * (m n : ℝ) ^ ((1 - r) / 2) = (m n : ℝ) := by
      rw [← Real.rpow_add hm_pos', show (1 + r) / 2 + (1 - r) / 2 = 1 by ring, Real.rpow_one]
    dsimp only [a, b]
    rw [Real.sqrt_mul (Real.rpow_nonneg hm_pos'.le _), hsqrt_pow]
    have hs2 : Real.sqrt (Real.log (m n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
    rw [div_div]
    refine eq_inv_of_mul_eq_one_left ?_
    calc (m n : ℝ) ^ ((1 + r) / 2) / (Real.sqrt (Real.log (m n : ℝ)) * (m n : ℝ)) *
          ((m n : ℝ) ^ ((1 - r) / 2) * Real.sqrt (Real.log (m n : ℝ)))
        = ((m n : ℝ) ^ ((1 + r) / 2) * (m n : ℝ) ^ ((1 - r) / 2)) *
            Real.sqrt (Real.log (m n : ℝ)) / (Real.sqrt (Real.log (m n : ℝ)) * (m n : ℝ)) := by
          ring
      _ = 1 := by rw [hpow_mul]; field_simp [hm_pos'.ne', hs2]
  have ha_le : ∀ᶠ n in atTop, a n ^ 2 ≤ (m n : ℝ) ^ (1 + r) := by
    filter_upwards [hm2, hlog_ge1] with n hmp hlg
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [a]
    rw [div_pow, ← Real.rpow_mul_natCast hm_pos'.le, Real.sq_sqrt (by linarith)]
    rw [show (1 + r) / 2 * ((2 : ℕ) : ℝ) = 1 + r by push_cast; ring]
    exact div_le_self (Real.rpow_nonneg hm_pos'.le _) hlg
  have htr := tendstoInDistribution_of_initMem_delayed_transfer
    hr1 hm_le hm_top hm_ratio hX h₁ hab ha_le hfull
  have heq : (fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ ((1 + r) / 2) /
      ((n : ℝ) * Real.sqrt (Real.log (m n : ℝ)))) =
      fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ) := by
    funext n ω; dsimp only [a]; ring
  simpa only [heq, mul_assoc] using htr

/-! ### Helper Lemmas for Remark 4.2 (`p = q`) -/

/-- Exact trigonometric expansion of `exp (i * u * x)` for `x ∈ {1, -1, 0}`. -/
private lemma complex_exp_I_mul_of_trinary (u : ℝ) {x : ℝ}
    (hx : x = 1 ∨ x = -1 ∨ x = 0) :
    Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) =
      ((1 - (1 - Real.cos u) * x ^ 2 : ℝ) : ℂ) + ((Real.sin u * x : ℝ) : ℂ) * Complex.I := by
  rcases hx with rfl | rfl | rfl
  · rw [mul_one, Complex.exp_mul_I]; push_cast; ring
  · rw [mul_neg_one, Complex.ofReal_neg, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  · simp

/-- One-step conditional characteristic-function peeling for a symmetric (`p = q`) delayed ERW
with initial memory `initMem m`: for `j ≥ m` and any bounded `ℱ j`-measurable `g : Ω → ℂ`,
`E[g * exp (i * u * X j)] = E[g * (1 - (1 - r) * (N_m^* / m) * (1 - cos u))]`. -/
private lemma integral_mul_exp_I_step_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p q r : ℝ} {m : ℕ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P) (hpq : p = q) (hm : 1 ≤ m)
    {j : ℕ} (hmj : m ≤ j) (u : ℝ) {g : Ω → ℂ}
    (hg_sm : StronglyMeasurable[ℱ j] g) (hg_bdd : ∃ C, ∀ᵐ ω ∂P, ‖g ω‖ ≤ C) :
    ∫ ω, g ω * Complex.exp (((u * X j ω : ℝ) : ℂ) * Complex.I) ∂P =
      ∫ ω, g ω *
        ((1 - (1 - r) * (nonZeroCount X m ω / (m : ℝ)) * (1 - Real.cos u) : ℝ) : ℂ) ∂P := by
  obtain ⟨C, hC⟩ := hg_bdd
  let a : Ω → ℝ := fun ω ↦ 1 - (1 - r) * (nonZeroCount X m ω / (m : ℝ)) * (1 - Real.cos u)
  have hj1 : 1 ≤ j := by omega
  have h1r : p + q = 1 - r := by linarith [h.hpqr]
  have hre_lp : MemLp (fun ω ↦ (g ω).re) 2 P :=
    MemLp.of_bound ((Complex.continuous_re.comp_stronglyMeasurable hg_sm).mono
      (ℱ.le j)).aestronglyMeasurable C
      (hC.mono fun ω hω ↦ (Complex.abs_re_le_norm (g ω)).trans hω)
  have him_lp : MemLp (fun ω ↦ (g ω).im) 2 P :=
    MemLp.of_bound ((Complex.continuous_im.comp_stronglyMeasurable hg_sm).mono
      (ℱ.le j)).aestronglyMeasurable C
      (hC.mono fun ω hω ↦ (Complex.abs_im_le_norm (g ω)).trans hω)
  have hreal_X : ∀ f : Ω → ℝ, StronglyMeasurable[ℱ j] f → MemLp f 2 P →
      ∫ ω, f ω * (Real.sin u * X j ω) ∂P = 0 := fun f hf_sm hf_lp ↦ by
    have hce : P[X j | ℱ j] =ᵐ[P] 0 := by
      filter_upwards [h.condExp_step j hj1] with ω hω; rw [hω, hpq]; simp
    have hpull : P[f * X j | ℱ j] =ᵐ[P] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hf_sm
        (hf_lp.integrable_mul (h.memLp_step j 2)) (h.integrable_step j), hce] with ω h1 h2
      simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
    have h0 : ∫ ω, f ω * X j ω ∂P = 0 := by
      change ∫ ω, (f * X j) ω ∂P = 0
      rw [← integral_condExp (ℱ.le j), integral_congr_ae hpull]; simp
    calc ∫ ω, f ω * (Real.sin u * X j ω) ∂P
        = ∫ ω, Real.sin u * (f ω * X j ω) ∂P := integral_congr_ae (.of_forall fun _ ↦ by ring)
      _ = Real.sin u * ∫ ω, f ω * X j ω ∂P := integral_const_mul _ _
      _ = 0 := by rw [h0, mul_zero]
  have hreal_X2 : ∀ f : Ω → ℝ, StronglyMeasurable[ℱ j] f → MemLp f 2 P →
      ∫ ω, f ω * (1 - (1 - Real.cos u) * X j ω ^ 2) ∂P = ∫ ω, f ω * a ω ∂P :=
    fun f hf_sm hf_lp ↦ by
      have hce : P[fun ω ↦ X j ω ^ 2 | ℱ j] =ᵐ[P]
          fun ω ↦ (1 - r) * (nonZeroCount X m ω / (m : ℝ)) := by
        filter_upwards [h.condExp_step_sq j hj1] with ω hω
        rw [hω, initMem_of_ge hmj, Finset.card_range, ← nonZeroCount_def, h1r]; ring
      have hpull : P[f * (fun ω ↦ X j ω ^ 2) | ℱ j] =ᵐ[P]
          fun ω ↦ f ω * ((1 - r) * (nonZeroCount X m ω / (m : ℝ))) := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left hf_sm
          (hf_lp.integrable_mul (h.memLp_step_sq j 2)) (h.integrable_step_sq j), hce] with ω h1 h2
        simp only [Pi.mul_apply] at h1; rw [h1, h2]
      have hsq : ∫ ω, f ω * X j ω ^ 2 ∂P =
          ∫ ω, f ω * ((1 - r) * (nonZeroCount X m ω / (m : ℝ))) ∂P := by
        change ∫ ω, (f * fun ω' ↦ X j ω' ^ 2) ω ∂P = _
        rw [← integral_condExp (ℱ.le j), integral_congr_ae hpull]
      have hN_lp : MemLp (fun ω ↦ (1 - r) * (nonZeroCount X m ω / (m : ℝ))) 2 P := by
        simpa only [div_eq_mul_inv] using
          ((h.memLp_nonZeroCount m 2).mul_const ((m : ℝ))⁻¹).const_mul (1 - r)
      have h1_int : Integrable f P := hf_lp.integrable one_le_two
      have h2_int : Integrable (fun ω ↦ (1 - Real.cos u) * (f ω * X j ω ^ 2)) P :=
        (hf_lp.integrable_mul (h.memLp_step_sq j 2)).const_mul _
      have h3_int : Integrable
          (fun ω ↦ (1 - Real.cos u) * (f ω * ((1 - r) * (nonZeroCount X m ω / (m : ℝ))))) P :=
        (hf_lp.integrable_mul hN_lp).const_mul _
      have hl : (fun ω ↦ f ω * (1 - (1 - Real.cos u) * X j ω ^ 2)) =
          fun ω ↦ f ω - (1 - Real.cos u) * (f ω * X j ω ^ 2) := by ext ω; ring
      have hr' : (fun ω ↦ f ω * a ω) =
          fun ω ↦ f ω - (1 - Real.cos u) * (f ω * ((1 - r) * (nonZeroCount X m ω / (m : ℝ)))) := by
        ext ω; dsimp only [a]; ring
      rw [hl, hr', integral_sub h1_int h2_int, integral_sub h1_int h3_int,
        integral_const_mul, integral_const_mul, hsq]
  have ha_lp : MemLp a 2 P := by
    have hN_lp : MemLp
        (fun ω ↦ (1 - r) * (nonZeroCount X m ω / (m : ℝ)) * (1 - Real.cos u)) 2 P := by
      simpa only [div_eq_mul_inv] using
        (((h.memLp_nonZeroCount m 2).mul_const ((m : ℝ))⁻¹).const_mul (1 - r)).mul_const _
    exact (memLp_const (1 : ℝ)).sub hN_lp
  have hLHS_int : Integrable (fun ω ↦ g ω * Complex.exp (((u * X j ω : ℝ) : ℂ) * Complex.I)) P := by
    have hcont : Continuous (fun x : ℝ ↦ Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const_mul u)).mul continuous_const)
    refine Integrable.of_bound ((hg_sm.mono (ℱ.le j)).aestronglyMeasurable.mul
      (hcont.comp_aestronglyMeasurable (h.stronglyMeasurable_step j).aestronglyMeasurable)) C ?_
    filter_upwards [hC] with ω hω
    rw [norm_mul, Complex.norm_exp_mul_I]; simpa using hω
  have hRHS_int : Integrable (fun ω ↦ g ω * (a ω : ℂ)) P := by
    have hga_lp : MemLp g 2 P := MemLp.of_bound (hg_sm.mono (ℱ.le j)).aestronglyMeasurable C hC
    have haC_lp : MemLp (fun ω ↦ (a ω : ℂ)) 2 P := by
      have heq : (fun ω ↦ (a ω : ℂ)) = Complex.ofRealCLM ∘ a := rfl
      rw [heq]; exact Complex.ofRealCLM.comp_memLp' ha_lp
    exact hga_lp.integrable_mul haC_lp
  have hae_exp : (fun ω ↦ g ω * Complex.exp (((u * X j ω : ℝ) : ℂ) * Complex.I)) =ᵐ[P]
      fun ω ↦ g ω *
        (((1 - (1 - Real.cos u) * X j ω ^ 2 : ℝ) : ℂ) +
          ((Real.sin u * X j ω : ℝ) : ℂ) * Complex.I) :=
    (h.ae_values j).mono fun ω hω ↦ by dsimp only; rw [complex_exp_I_mul_of_trinary u hω]
  have hre_sm : StronglyMeasurable[ℱ j] (fun ω ↦ (g ω).re) :=
    Complex.continuous_re.comp_stronglyMeasurable hg_sm
  have him_sm : StronglyMeasurable[ℱ j] (fun ω ↦ (g ω).im) :=
    Complex.continuous_im.comp_stronglyMeasurable hg_sm
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hLHS_int,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hRHS_int]
    simp only [Complex.reCLM_apply]
    rw [integral_congr_ae (hae_exp.mono fun ω hω ↦ congrArg Complex.re hω)]
    have hsplit : (fun ω ↦ (g ω * (((1 - (1 - Real.cos u) * X j ω ^ 2 : ℝ) : ℂ) +
        ((Real.sin u * X j ω : ℝ) : ℂ) * Complex.I)).re) =
        fun ω ↦ (g ω).re * (1 - (1 - Real.cos u) * X j ω ^ 2) -
          (g ω).im * (Real.sin u * X j ω) := by
      ext ω
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        zero_add]
    have hi1 : Integrable (fun ω ↦ (g ω).re * (1 - (1 - Real.cos u) * X j ω ^ 2)) P :=
      hre_lp.integrable_mul ((memLp_const (1 : ℝ)).sub ((h.memLp_step_sq j 2).const_mul _))
    have hi2 : Integrable (fun ω ↦ (g ω).im * (Real.sin u * X j ω)) P :=
      him_lp.integrable_mul ((h.memLp_step j 2).const_mul _)
    rw [hsplit, integral_sub hi1 hi2, hreal_X2 _ hre_sm hre_lp, hreal_X _ him_sm him_lp, sub_zero]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp [Complex.mul_re])
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hLHS_int,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hRHS_int]
    simp only [Complex.imCLM_apply]
    rw [integral_congr_ae (hae_exp.mono fun ω hω ↦ congrArg Complex.im hω)]
    have hsplit : (fun ω ↦ (g ω * (((1 - (1 - Real.cos u) * X j ω ^ 2 : ℝ) : ℂ) +
        ((Real.sin u * X j ω : ℝ) : ℂ) * Complex.I)).im) =
        fun ω ↦ (g ω).re * (Real.sin u * X j ω) +
          (g ω).im * (1 - (1 - Real.cos u) * X j ω ^ 2) := by
      ext ω
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        zero_add]
    have hi1 : Integrable (fun ω ↦ (g ω).re * (Real.sin u * X j ω)) P :=
      hre_lp.integrable_mul ((h.memLp_step j 2).const_mul _)
    have hi2 : Integrable (fun ω ↦ (g ω).im * (1 - (1 - Real.cos u) * X j ω ^ 2)) P :=
      him_lp.integrable_mul ((memLp_const (1 : ℝ)).sub ((h.memLp_step_sq j 2).const_mul _))
    rw [hsplit, integral_add hi1 hi2, hreal_X _ hre_sm hre_lp, hreal_X2 _ him_sm him_lp, zero_add]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp [Complex.mul_im])

/-- Exact iterated characteristic function of the post-memory block `∑ k ∈ Ico m n, X k` for a
symmetric (`p = q`) delayed ERW with initial memory `initMem m`. -/
private lemma integral_exp_I_sum_Ico_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p q r : ℝ} {m n : ℕ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P) (hpq : p = q)
    (hm : 1 ≤ m) (hmn : m ≤ n) (u : ℝ) :
    ∫ ω, Complex.exp (((u * ∑ k ∈ Finset.Ico m n, X k ω : ℝ) : ℂ) * Complex.I) ∂P =
      ∫ ω, (((1 - (1 - r) * (nonZeroCount X m ω / (m : ℝ)) * (1 - Real.cos u)) ^ (n - m) : ℝ) :
        ℂ) ∂P := by
  let α : Ω → ℂ :=
    fun ω ↦ ((1 - (1 - r) * (nonZeroCount X m ω / (m : ℝ)) * (1 - Real.cos u) : ℝ) : ℂ)
  have hα_sm : StronglyMeasurable[ℱ m] α := by
    have ha : StronglyMeasurable[ℱ m]
        (fun ω ↦ 1 - (1 - r) * (nonZeroCount X m ω / (m : ℝ)) * (1 - Real.cos u)) := by
      have hsub : StronglyMeasurable[ℱ m]
          ((fun _ ↦ (1 : ℝ)) - fun ω ↦
            (1 - r) * (nonZeroCount X m ω * (m : ℝ)⁻¹) * (1 - Real.cos u)) :=
        stronglyMeasurable_const.sub
          ((((h.stronglyMeasurable_nonZeroCount m).mul_const _).const_mul _).mul_const _)
      convert hsub using 1
      ext ω; simp only [Pi.sub_apply, div_eq_mul_inv]
    exact Complex.continuous_ofReal.comp_stronglyMeasurable ha
  have hα_bdd : ∀ᵐ ω ∂P, ‖α ω‖ ≤ 3 := by
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range m, |X k ω| ≤ 1 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ h.ae_abs_step_le_one k
    filter_upwards [hall] with ω hω
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN0 : 0 ≤ nonZeroCount X m ω := nonZeroCount_nonneg X m ω
    have hNle : nonZeroCount X m ω ≤ (m : ℝ) :=
      nonZeroCount_le X m ω fun k hk ↦ hω k (Finset.mem_range.mpr hk)
    have h1r0 : 0 ≤ 1 - r := by linarith [h.hp, h.hq, h.hpqr]
    have h1r1 : 1 - r ≤ 1 := by linarith [h.hr]
    have hcos0 : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
    have hcos2 : 1 - Real.cos u ≤ 2 := by linarith [Real.neg_one_le_cos u]
    have hfrac1 : nonZeroCount X m ω / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hNle
    have hprod_nn : 0 ≤ (1 - r) * (nonZeroCount X m ω / (m : ℝ)) * (1 - Real.cos u) := by
      positivity
    have hprod_le : (1 - r) * (nonZeroCount X m ω / (m : ℝ)) * (1 - Real.cos u) ≤ 2 := by
      have h1 : (1 - r) * (nonZeroCount X m ω / (m : ℝ)) ≤ 1 := by
        nlinarith [div_nonneg hN0 hm_pos.le]
      nlinarith
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hind : ∀ d s : ℕ,
      ∫ ω, Complex.exp (((u * ∑ k ∈ Finset.Ico m (m + d), X k ω : ℝ) : ℂ) * Complex.I) *
          α ω ^ s ∂P =
        ∫ ω, α ω ^ (d + s) ∂P := by
    intro d
    induction d with
    | zero => intro s; simp
    | succ d ih =>
      intro s
      let g : Ω → ℂ := fun ω ↦
        Complex.exp (((u * ∑ k ∈ Finset.Ico m (m + d), X k ω : ℝ) : ℂ) * Complex.I) * α ω ^ s
      have hg_sm : StronglyMeasurable[ℱ (m + d)] g := by
        have hsum : StronglyMeasurable[ℱ (m + d)] (fun ω ↦ ∑ k ∈ Finset.Ico m (m + d), X k ω) := by
          have heq : (fun ω ↦ ∑ k ∈ Finset.Ico m (m + d), X k ω) =
              ∑ k ∈ Finset.Ico m (m + d), X k := by ext ω; simp
          rw [heq]
          exact Finset.stronglyMeasurable_sum _ fun k hk ↦
            h.stronglyMeasurable_step_le (Finset.mem_Ico.mp hk).2
        have hcont : Continuous (fun x : ℝ ↦ Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const_mul u)).mul continuous_const)
        exact (hcont.comp_stronglyMeasurable hsum).mul
          ((hα_sm.mono (ℱ.mono (Nat.le_add_right m d))).pow s)
      have hg_bdd : ∃ C, ∀ᵐ ω ∂P, ‖g ω‖ ≤ C := by
        refine ⟨3 ^ s, hα_bdd.mono fun ω hω ↦ ?_⟩
        dsimp only [g]
        rw [norm_mul, Complex.norm_exp_mul_I, Complex.ofReal_im, neg_zero, Real.exp_zero,
          one_mul, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hω s
      have hsplit : (fun ω ↦
          Complex.exp (((u * ∑ k ∈ Finset.Ico m (m + (d + 1)), X k ω : ℝ) : ℂ) * Complex.I) *
            α ω ^ s) =
          fun ω ↦ g ω * Complex.exp (((u * X (m + d) ω : ℝ) : ℂ) * Complex.I) := by
        ext ω
        dsimp only [g]
        rw [show m + (d + 1) = (m + d) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right m d),
          mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
        ring
      rw [hsplit, integral_mul_exp_I_step_eq h hpq hm (Nat.le_add_right m d) u hg_sm hg_bdd]
      have hrew : (fun ω ↦ g ω * α ω) = fun ω ↦
          Complex.exp (((u * ∑ k ∈ Finset.Ico m (m + d), X k ω : ℝ) : ℂ) * Complex.I) *
            α ω ^ (s + 1) := by ext ω; dsimp only [g]; rw [pow_succ]; ring
      rw [hrew, ih (s + 1)]
      congr 1; ext ω; congr 1; omega
  have h0 := hind (n - m) 0
  simp only [Nat.add_sub_of_le hmn, pow_zero, mul_one, add_zero] at h0
  simpa only [α, Complex.ofReal_pow] using h0

/-- Continuous ratio `(1 - cos u) / u ^ 2` extended by `1 / 2` at `0`. -/
private noncomputable def oneSubCosDivSq (u : ℝ) : ℝ :=
  if u = 0 then 1 / 2 else (1 - Real.cos u) / u ^ 2

private lemma one_sub_cos_eq_sq_mul (u : ℝ) :
    1 - Real.cos u = u ^ 2 * oneSubCosDivSq u := by
  by_cases hu : u = 0
  · simp [hu]
  · simp only [oneSubCosDivSq, hu, ↓reduceIte]
    field_simp [hu]

private lemma tendsto_oneSubCosDivSq_zero : Tendsto oneSubCosDivSq (𝓝 0) (𝓝 (1 / 2)) := by
  have hsin : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0))
    simp only [Real.cos_zero, Real.sin_zero, sub_zero, zero_add, smul_eq_mul, inv_mul_eq_div] at hd
    exact hd
  have hhalf : Tendsto (fun u : ℝ ↦ u / 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_id.div_const 2).tendsto 0 |>.mono_left nhdsWithin_le_nhds |>.trans (by simp))
      (eventually_nhdsWithin_of_forall fun u hu ↦ div_ne_zero hu two_ne_zero)
  have hne : Tendsto oneSubCosDivSq (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have h1 := ((hsin.comp hhalf).pow 2).const_mul (1 / 2 : ℝ)
    rw [one_pow, mul_one] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
    have hu' : u ≠ 0 := Set.mem_compl_singleton_iff.mp hu
    dsimp only [Function.comp_apply, oneSubCosDivSq]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu']
    have hcos : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (u / 2)
      rw [mul_div_cancel₀ u two_ne_zero] at h2
      linarith [Real.sin_sq_add_cos_sq (u / 2)]
    rw [hcos]; field_simp [hu']
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hne ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun u hu ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0; simp [oneSubCosDivSq, hε]
  · exact hball hu0 hu

/-- Continuous ratio `log (1 + y) / y` extended by `1` at `0`. -/
private noncomputable def logOneAddDiv (y : ℝ) : ℝ :=
  if y = 0 then 1 else Real.log (1 + y) / y

private lemma log_one_add_eq_mul (y : ℝ) :
    Real.log (1 + y) = y * logOneAddDiv y := by
  by_cases hy : y = 0
  · simp [hy]
  · simp only [logOneAddDiv, hy, ↓reduceIte]
    field_simp [hy]

private lemma tendsto_logOneAddDiv_zero : Tendsto logOneAddDiv (𝓝 0) (𝓝 1) := by
  have hd : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) 1 0 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) + y) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa only [Function.comp_def, add_zero, inv_one, mul_one] using
      (Real.hasDerivAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp 0 h1
  have hne : Tendsto logOneAddDiv (𝓝[≠] 0) (𝓝 1) := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
    simp only [zero_add, add_zero, Real.log_one, sub_zero, smul_eq_mul, inv_mul_eq_div] at hslope
    refine hslope.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
    have hy' : y ≠ 0 := Set.mem_compl_singleton_iff.mp hy
    simp only [logOneAddDiv, hy', ↓reduceIte]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hne ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0; simp [logOneAddDiv, hε]
  · exact hball hy0 hy

/-- **Remark 4.2 (repaired)**: for a triangular array of symmetric (`p = q`) delayed ERWs with
initial-segment memory `initMem (m n)` where `m n → ∞`, `m n / n → 0`, and `0 ≤ r < 1`,
`S_n * (m n) ^ (r / 2) / √n` converges in distribution to `√((1 - r) * (Y / Γ(2 - r))) * Z`,
where `Y = nonZeroLimit r ℱ₁ X₁ P₁` and `Z ~ N(0, 1)` are independent. -/
theorem remark_4_2_repaired
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω₁ Ω' : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ' : MeasurableSpace Ω'}
    {P₁ : Measure Ω₁} {P' : Measure Ω'}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P']
    {ℱ₁ : Filtration ℕ mΩ₁} {X₁ : ℕ → Ω₁ → ℝ} {Z : Ω' → ℝ}
    {p q r : ℝ} {m : ℕ → ℕ}
    (hr1 : r < 1) (hpq : p = q)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n))
    (h₁ : IsDelayedERWWithMemory p q r fullMem ℱ₁ X₁ P₁)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (r / 2) / Real.sqrt (n : ℝ))
      atTop
      (fun (ω : Ω₁ × Ω') ↦
        Real.sqrt ((1 - r) * (nonZeroLimit r ℱ₁ X₁ P₁ ω.1 / Real.Gamma (2 - r))) * Z ω.2)
      P (P₁.prod P') := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  have h1r_pos : 0 < 1 - r := by linarith
  have hq_pos : 0 < q := by linarith [h₁.hpqr]
  let W : Ω₁ → ℝ := fun ω₁ ↦ nonZeroLimit r ℱ₁ X₁ P₁ ω₁ / Real.Gamma (2 - r)
  let limRV : Ω₁ × Ω' → ℝ := fun ω ↦ Real.sqrt ((1 - r) * W ω.1) * Z ω.2
  have hW_nn : 0 ≤ᵐ[P₁] W :=
    (ae_nonneg_nonZeroLimit h₁ hr1).mono fun ω₁ hω ↦
      div_nonneg hω (Real.Gamma_pos_of_pos (by linarith)).le
  have hW_aem : AEMeasurable W P₁ :=
    ((memLp_nonZeroLimit h₁ hr1).aestronglyMeasurable.aemeasurable).div_const _
  have hlim_aem : AEMeasurable limRV (P₁.prod P') :=
    ((Real.continuous_sqrt.measurable.comp
      (measurable_const.mul measurable_id)).comp_aemeasurable hW_aem
      |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hZ.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  let T : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    (∑ k ∈ Finset.Ico (m n) n, X n k ω) * (m n : ℝ) ^ (r / 2) / Real.sqrt (n : ℝ)
  let U : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    partialSum (X n) (m n) ω * (m n : ℝ) ^ (r / 2) / Real.sqrt (n : ℝ)
  have hT_meas : ∀ n, Measurable (T n) := fun n ↦
    ((Finset.measurable_sum _ fun k _ ↦
      ((hX n).stronglyMeasurable_step k).measurable).mul_const _).div_const _
  have hU_meas : ∀ n, Measurable (U n) := fun n ↦
    (((((hX n).stronglyMeasurable_partialSum (m n)).mono
      ((ℱ n).le (m n))).measurable).mul_const _).div_const _
  have hU_lp : ∀ n, MemLp (U n) 2 (P n) := fun n ↦ by
    simpa only [U, div_eq_mul_inv] using
      (((hX n).memLp_partialSum (m n) 2).mul_const _).mul_const _
  have hT_dist : TendstoInDistribution T atTop limRV P (P₁.prod P') := by
    rw [tendstoInDistribution_iff_tendsto_charFun (fun n ↦ (hT_meas n).aemeasurable) hlim_aem]
    intro t
    have hcont_exp : Continuous (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have hchar_lim : charFun ((P₁.prod P').map limRV) t =
        ∫ ω₁, ((Real.exp (-(t ^ 2 * (1 - r) * W ω₁ / 2)) : ℝ) : ℂ) ∂P₁ := by
      rw [charFun_apply_real, integral_map hlim_aem hcont_exp.aestronglyMeasurable]
      have hint : Integrable
          (fun ω : Ω₁ × Ω' ↦ Complex.exp ((t : ℂ) * (limRV ω : ℂ) * Complex.I)) (P₁.prod P') :=
        Integrable.of_bound (hcont_exp.comp_aestronglyMeasurable hlim_aem.aestronglyMeasurable) 1
          (.of_forall fun ω ↦ by rw [Complex.norm_exp_mul_I]; simp)
      rw [integral_prod _ hint]
      refine integral_congr_ae (hW_nn.mono fun ω₁ hω₁ ↦ ?_)
      dsimp only [limRV]
      have hinner : ∫ ω', Complex.exp ((t : ℂ) *
          ↑(Real.sqrt ((1 - r) * W ω₁) * Z ω') * Complex.I) ∂P' =
          charFun (gaussianReal 0 1) (t * Real.sqrt ((1 - r) * W ω₁)) := by
        have hcont' : Continuous (fun x : ℝ ↦
            Complex.exp (((t * Real.sqrt ((1 - r) * W ω₁) : ℝ) : ℂ) * (x : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
        rw [← hZ.map_eq, charFun_apply_real, integral_map hZ.aemeasurable
          hcont'.aestronglyMeasurable]
        refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
        dsimp only; congr 1; push_cast; ring
      rw [hinner, charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
        one_mul, zero_sub, Complex.ofReal_exp]
      congr 1
      have hsq : (t * Real.sqrt ((1 - r) * W ω₁)) ^ 2 = t ^ 2 * ((1 - r) * W ω₁) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg h1r_pos.le hω₁)]
      push_cast; rw [show ((t : ℂ) * ↑(Real.sqrt ((1 - r) * W ω₁))) ^ 2 =
        ↑((t * Real.sqrt ((1 - r) * W ω₁)) ^ 2) by push_cast; ring, hsq]
      push_cast; ring
    rw [hchar_lim]
    let u : ℕ → ℝ := fun n ↦ t * (m n : ℝ) ^ (r / 2) / Real.sqrt (n : ℝ)
    have hu_sq : ∀ᶠ n in atTop, u n ^ 2 = t ^ 2 * ((m n : ℝ) / (n : ℝ)) * (m n : ℝ) ^ (r - 1) := by
      filter_upwards [hm_pos, hm_le] with n hmp hml
      have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [u]
      rw [div_pow, mul_pow, ← Real.rpow_mul_natCast hm_pos'.le, Real.sq_sqrt hn_pos'.le,
        show r / 2 * ((2 : ℕ) : ℝ) = r by push_cast; ring,
        show (m n : ℝ) ^ r = (m n : ℝ) * (m n : ℝ) ^ (r - 1) by
          rw [mul_comm, ← Real.rpow_add_one hm_pos'.ne']; congr 1; ring]
      ring
    have hu_zero : Tendsto u atTop (𝓝 0) := by
      have hpow_le : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ (r - 1)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop h1r_pos).comp (tendsto_natCast_atTop_atTop.comp hm_top)).congr
          fun n ↦ by dsimp only [Function.comp_apply]; congr 1; ring
      have hsq0 : Tendsto (fun n ↦ u n ^ 2) atTop (𝓝 0) := by
        have hprod := (hm_ratio.const_mul (t ^ 2)).mul hpow_le
        rw [mul_zero] at hprod
        refine hprod.congr' ?_
        filter_upwards [hu_sq] with n hn; exact hn.symm
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
        using (Real.continuous_sqrt.tendsto 0).comp hsq0
    have hcos_le : ∀ᶠ n in atTop, 1 - Real.cos (u n) ≤ 1 := by
      have hlim : Tendsto (fun n ↦ 1 - Real.cos (u n)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.cos_zero, sub_self] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_cos.tendsto 0).comp hu_zero)
      exact hlim.eventually (Iic_mem_nhds zero_lt_one)
    let ψ : ℕ → Ω₁ → ℂ := fun n ω₁ ↦
      if 1 ≤ m n ∧ m n ≤ n ∧ 1 - Real.cos (u n) ≤ 1 then
        (((1 - (1 - r) * (nonZeroCount X₁ (m n) ω₁ / (m n : ℝ)) *
          (1 - Real.cos (u n))) ^ (n - m n) : ℝ) : ℂ)
      else 0
    have hchar_eq : ∀ᶠ n in atTop, charFun ((P n).map (T n)) t = ∫ ω₁, ψ n ω₁ ∂P₁ := by
      filter_upwards [hm_pos, hm_le, hcos_le] with n hmp hml hcl
      rw [charFun_apply_real, integral_map (hT_meas n).aemeasurable
        hcont_exp.aestronglyMeasurable]
      have hrew : (fun ω ↦ Complex.exp ((t : ℂ) * (T n ω : ℂ) * Complex.I)) =
          fun ω ↦ Complex.exp (((u n * ∑ k ∈ Finset.Ico (m n) n, X n k ω : ℝ) : ℂ) *
            Complex.I) := by
        ext ω; dsimp only [T, u]; congr 1; push_cast; ring
      rw [hrew, integral_exp_I_sum_Ico_eq (hX n) hpq hmp hml (u n)]
      let φ : ℝ → ℂ := fun x ↦
        (((1 - (1 - r) * (x / (m n : ℝ)) * (1 - Real.cos (u n))) ^ (n - m n) : ℝ) : ℂ)
      have hφ_meas : Measurable φ :=
        Complex.continuous_ofReal.measurable.comp
          (((measurable_const.sub (((measurable_id.div_const _).const_mul _).mul_const _)).pow_const
            _))
      have hid := (identDistrib_nonZeroCount_of_eq_mem (hX n) h₁
        (fun k _ hk ↦ initMem_of_le hk.le)).comp hφ_meas
      have hψ_eq : ψ n = fun ω₁ ↦ φ (nonZeroCount X₁ (m n) ω₁) := by
        ext ω₁; simp only [ψ, φ, hmp, hml, hcl, and_self, ↓reduceIte]
      rw [hψ_eq]
      exact hid.integral_eq
    refine (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1)
      ?_ ?_).congr' (hchar_eq.mono fun _ h ↦ h.symm)
    · intro n
      by_cases hc : 1 ≤ m n ∧ m n ≤ n ∧ 1 - Real.cos (u n) ≤ 1
      · have hsm : StronglyMeasurable (ψ n) := by
          have heq : ψ n = fun ω₁ ↦
              (((1 - (1 - r) * (nonZeroCount X₁ (m n) ω₁ / (m n : ℝ)) *
                (1 - Real.cos (u n))) ^ (n - m n) : ℝ) : ℂ) := by
            ext ω₁; dsimp only [ψ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
          rw [heq]
          exact (Complex.continuous_ofReal.measurable.comp
            (((measurable_const.sub (((((h₁.stronglyMeasurable_nonZeroCount (m n)).mono
              (ℱ₁.le (m n))).measurable.div_const _).const_mul _).mul_const _)).pow_const
              _))).stronglyMeasurable
        exact hsm.aestronglyMeasurable
      · have heq : ψ n = 0 := by
          ext ω₁; dsimp only [ψ, Pi.zero_apply]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
        rw [heq]; exact aestronglyMeasurable_const
    · intro n
      have hall : ∀ᵐ ω₁ ∂P₁, ∀ k ∈ Finset.range (m n), |X₁ k ω₁| ≤ 1 :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ h₁.ae_abs_step_le_one k
      filter_upwards [hall] with ω₁ hω₁
      by_cases hc : 1 ≤ m n ∧ m n ≤ n ∧ 1 - Real.cos (u n) ≤ 1
      · rcases hc with ⟨hmp, hml, hcl⟩
        have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hN0 : 0 ≤ nonZeroCount X₁ (m n) ω₁ := nonZeroCount_nonneg X₁ (m n) ω₁
        have hNle : nonZeroCount X₁ (m n) ω₁ ≤ (m n : ℝ) :=
          nonZeroCount_le X₁ (m n) ω₁ fun k hk ↦ hω₁ k (Finset.mem_range.mpr hk)
        have h1r1 : 1 - r ≤ 1 := by linarith [h₁.hr]
        have hcos0 : 0 ≤ 1 - Real.cos (u n) := by linarith [Real.cos_le_one (u n)]
        have hfrac1 : nonZeroCount X₁ (m n) ω₁ / (m n : ℝ) ≤ 1 := (div_le_one hm_pos').mpr hNle
        have hprod_nn : 0 ≤ (1 - r) * (nonZeroCount X₁ (m n) ω₁ / (m n : ℝ)) *
            (1 - Real.cos (u n)) := by positivity
        have hprod_le1 : (1 - r) * (nonZeroCount X₁ (m n) ω₁ / (m n : ℝ)) *
            (1 - Real.cos (u n)) ≤ 1 := by
          have h1 : (1 - r) * (nonZeroCount X₁ (m n) ω₁ / (m n : ℝ)) ≤ 1 := by
            nlinarith [div_nonneg hN0 hm_pos'.le]
          nlinarith
        simp only [ψ, hmp, hml, hcl, and_self, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
          abs_pow, abs_of_nonneg (by linarith : 0 ≤ 1 - (1 - r) *
            (nonZeroCount X₁ (m n) ω₁ / (m n : ℝ)) * (1 - Real.cos (u n)))]
        exact pow_le_one₀ (by linarith) (by linarith)
      · dsimp only [ψ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]; simp
    · filter_upwards [ae_tendsto_nonZeroLimit h₁ hr1] with ω₁ hNlim
      let x : ℕ → ℝ := fun n ↦
        (1 - r) * (nonZeroCount X₁ (m n) ω₁ / (m n : ℝ)) * (1 - Real.cos (u n))
      have hN_m : Tendsto (fun n ↦ nonZeroCount X₁ (m n) ω₁ / (m n : ℝ) ^ (1 - r))
          atTop (𝓝 (W ω₁)) := hNlim.comp hm_top
      have hx_zero : Tendsto x atTop (𝓝 0) := by
        have hcos0 : Tendsto (fun n ↦ 1 - Real.cos (u n)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.cos_zero, sub_self] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_cos.tendsto 0).comp hu_zero)
        have hN_div_m : Tendsto (fun n ↦ nonZeroCount X₁ (m n) ω₁ / (m n : ℝ)) atTop
            (𝓝 (if r = 0 then W ω₁ else 0)) := by
          by_cases hr0 : r = 0
          · subst hr0; simp only [↓reduceIte]
            exact hN_m.congr fun n ↦ by simp
          · simp only [hr0, ↓reduceIte]
            have hrp : 0 < r := lt_of_le_of_ne h₁.hr (Ne.symm hr0)
            have hpow : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ (-r)) atTop (𝓝 0) :=
              (tendsto_rpow_neg_atTop hrp).comp (tendsto_natCast_atTop_atTop.comp hm_top)
            have hprod := hN_m.mul hpow
            rw [mul_zero] at hprod
            refine hprod.congr' ?_
            filter_upwards [hm_pos] with n hmp
            have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [div_mul_eq_mul_div, Real.rpow_neg hm_pos'.le, div_eq_mul_inv, mul_assoc,
              ← mul_inv, ← Real.rpow_add hm_pos', show r + (1 - r) = 1 by ring, Real.rpow_one,
              div_eq_mul_inv]
        simpa using (hN_div_m.const_mul (1 - r)).mul hcos0
      have hprod_lim : Tendsto (fun n ↦ (((n - m n : ℕ) : ℝ) * x n))
          atTop (𝓝 (t ^ 2 * (1 - r) * W ω₁ / 2)) := by
        have hcrat : Tendsto (fun n ↦ oneSubCosDivSq (u n)) atTop (𝓝 (1 / 2)) :=
          tendsto_oneSubCosDivSq_zero.comp hu_zero
        have h1 : Tendsto (fun n ↦
            (1 - (m n : ℝ) / (n : ℝ)) * (1 - r) *
              (nonZeroCount X₁ (m n) ω₁ / (m n : ℝ) ^ (1 - r)) *
              (t ^ 2 * oneSubCosDivSq (u n)))
            atTop (𝓝 (t ^ 2 * (1 - r) * W ω₁ / 2)) := by
          have hlim' := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hm_ratio).mul_const
            (1 - r)).mul hN_m).mul (hcrat.const_mul (t ^ 2))
          rw [sub_zero, one_mul,
            show (1 - r) * W ω₁ * (t ^ 2 * (1 / 2)) = t ^ 2 * (1 - r) * W ω₁ / 2 by ring] at hlim'
          exact hlim'
        refine h1.congr' ?_
        filter_upwards [hm_pos, hm_le] with n hmp hml
        have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hu2 : u n ^ 2 = t ^ 2 * (m n : ℝ) ^ r / (n : ℝ) := by
          dsimp only [u]
          rw [div_pow, mul_pow, ← Real.rpow_mul_natCast hm_pos'.le, Real.sq_sqrt hn_pos'.le,
            show r / 2 * ((2 : ℕ) : ℝ) = r by push_cast; ring]
        have hpow : (m n : ℝ) ^ (1 - r) * (m n : ℝ) ^ r = (m n : ℝ) := by
          rw [← Real.rpow_add hm_pos', show 1 - r + r = 1 by ring, Real.rpow_one]
        have h1r_ne : (m n : ℝ) ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
        dsimp only [x]
        rw [Nat.cast_sub hml, one_sub_cos_eq_sq_mul (u n), hu2]
        calc (1 - (m n : ℝ) / (n : ℝ)) * (1 - r) *
              (nonZeroCount X₁ (m n) ω₁ / (m n : ℝ) ^ (1 - r)) *
              (t ^ 2 * oneSubCosDivSq (u n))
            = ((n : ℝ) - (m n : ℝ)) *
                ((1 - r) * (nonZeroCount X₁ (m n) ω₁ / ((m n : ℝ) ^ (1 - r) * (m n : ℝ) ^ r)) *
                  (t ^ 2 * (m n : ℝ) ^ r / (n : ℝ) * oneSubCosDivSq (u n))) := by
              field_simp [hn_pos'.ne', h1r_ne, (Real.rpow_pos_of_pos hm_pos' r).ne']
          _ = ((n : ℝ) - (m n : ℝ)) *
                ((1 - r) * (nonZeroCount X₁ (m n) ω₁ / (m n : ℝ)) *
                  (t ^ 2 * (m n : ℝ) ^ r / (n : ℝ) * oneSubCosDivSq (u n))) := by rw [hpow]
      have hreal_lim : Tendsto (fun n ↦ (1 - x n) ^ (n - m n))
          atTop (𝓝 (Real.exp (-(t ^ 2 * (1 - r) * W ω₁ / 2)))) := by
        have hq_lim : Tendsto (fun n ↦ logOneAddDiv (-x n)) atTop (𝓝 1) :=
          tendsto_logOneAddDiv_zero.comp (by simpa using hx_zero.neg)
        have hexp_lim : Tendsto (fun n ↦
            Real.exp (-(((n - m n : ℕ) : ℝ) * x n) * logOneAddDiv (-x n)))
            atTop (𝓝 (Real.exp (-(t ^ 2 * (1 - r) * W ω₁ / 2)))) := by
          simpa only [Function.comp_def, mul_one] using
            (Real.continuous_exp.tendsto _).comp (hprod_lim.neg.mul hq_lim)
        refine hexp_lim.congr' ?_
        filter_upwards [hx_zero.eventually (Iio_mem_nhds zero_lt_one)] with n hxn
        have h1x : 0 < 1 - x n := by linarith
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1x]
        congr 1
        rw [show 1 - x n = 1 + (-x n) by ring, log_one_add_eq_mul (-x n)]
        ring
      refine ((Complex.continuous_ofReal.tendsto _).comp hreal_lim).congr' ?_
      filter_upwards [hm_pos, hm_le, hcos_le] with n hmp hml hcl
      simp only [Function.comp_apply, ψ, x, hmp, hml, hcl, and_self, ↓reduceIte]
  have hU_L2 : Tendsto (fun n ↦ ∫ ω, U n ω ^ 2 ∂P n) atTop (𝓝 0) := by
    have hS2 := (tendsto_integral_partialSum_sq_div_rpow_subcrit h₁ (by linarith)
      (by linarith [h₁.hpqr, h₁.hr]) hr1).comp hm_top
    have hprod := hm_ratio.mul hS2
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hm_pos, hm_le] with n hmp hml
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow : (m n : ℝ) ^ r * (m n : ℝ) ^ (1 - r) = (m n : ℝ) := by
      rw [← Real.rpow_add hm_pos', show r + (1 - r) = 1 by ring, Real.rpow_one]
    have hU2 : (fun ω ↦ U n ω ^ 2) = fun ω ↦
        ((m n : ℝ) ^ r / (n : ℝ)) * partialSum (X n) (m n) ω ^ 2 := by
      ext ω; dsimp only [U]
      rw [div_pow, mul_pow, ← Real.rpow_mul_natCast hm_pos'.le, Real.sq_sqrt hn_pos'.le,
        show r / 2 * ((2 : ℕ) : ℝ) = r by push_cast; ring]; ring
    rw [hU2, integral_const_mul,
      integral_partialSum_sq_eq_of_eq_mem (hX n) h₁ (fun k _ hk ↦ initMem_of_le hk.le)]
    dsimp only [Function.comp_apply]
    have h1r_ne : (m n : ℝ) ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
    have hpow' : (m n : ℝ) ^ r = (m n : ℝ) / (m n : ℝ) ^ (1 - r) := (eq_div_iff h1r_ne).mpr hpow
    rw [hpow']; field_simp [hn_pos'.ne', h1r_ne]
  have hadd := hT_dist.add_of_tendstoInMeasure_zero (fun n ↦ (hU_meas n).aemeasurable)
    (tendsto_probReal_ge_zero_of_integral_sq_tendsto_zero hU_meas hU_lp hU_L2)
  refine tendstoInDistribution_congr_eventually hadd (fun n ↦
    (((((hX n).stronglyMeasurable_partialSum n).mono
      ((ℱ n).le n)).measurable.mul_const _).div_const _).aemeasurable) ?_
  filter_upwards [hm_le] with n hml
  refine .of_forall fun ω ↦ ?_
  have hsplit : partialSum (X n) (m n) ω + ∑ k ∈ Finset.Ico (m n) n, X n k ω =
      partialSum (X n) n ω := by
    rw [partialSum_def, partialSum_def]
    exact Finset.sum_range_add_sum_Ico (f := fun k ↦ X n k ω) hml
  dsimp only [T, U]
  rw [← add_div, ← add_mul, add_comm, hsplit]

end InitMemDelayedCLT

/-! ## Section 2: Repaired Theorem 5.2(a) and Theorem 5.2(b) (`initLastMem`) -/

section InitLastMemDelayedCLT

/-- **Theorem 5.2(a) (repaired)**: for a triangular array of delayed ERWs with initial-plus-last
memory `initLastMem (m n)` where `m n → ∞`, `m n / n → 0`, `0 ≤ r < 1`, and `0 < p < 3 * q`,
`S_n * (m n) ^ ((1 + r) / 2) / n` converges in distribution to `(p - q) * √(Y / Γ(2 - r)) * Z`,
where `Y = nonZeroLimit r ℱ₁ X₁ P₁` and `Z ~ N(0, (p + q) / (3 * q - p))` are independent. -/
theorem theorem_5_2_a_repaired
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω₁ Ω' : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ' : MeasurableSpace Ω'}
    {P₁ : Measure Ω₁} {P' : Measure Ω'}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P']
    {ℱ₁ : Filtration ℕ mΩ₁} {X₁ : ℕ → Ω₁ → ℝ} {Z : Ω' → ℝ}
    {p q r : ℝ} {m : ℕ → ℕ}
    (hr1 : r < 1) (hp0 : 0 < p) (hsub : p < 3 * q)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsDelayedERWWithMemory p q r (initLastMem (m n)) (ℱ n) (X n) (P n))
    (h₁ : IsDelayedERWWithMemory p q r fullMem ℱ₁ X₁ P₁)
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨(p + q) / (3 * q - p),
        div_nonneg (by linarith [h₁.hp, h₁.hq]) (by linarith)⟩) P') :
    TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ ((1 + r) / 2) / (n : ℝ))
      atTop
      (fun (ω : Ω₁ × Ω') ↦
        (p - q) * Real.sqrt (nonZeroLimit r ℱ₁ X₁ P₁ ω.1 / Real.Gamma (2 - r)) * Z ω.2)
      P (P₁.prod P') := by
  have hfull := tendstoInDistribution_delayed_fullMem_subcrit hr1 hp0 hsub h₁ h₁ hZ
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  have hab : ∀ᶠ n in atTop,
      (m n : ℝ) ^ ((1 + r) / 2) / (m n : ℝ) = ((m n : ℝ) ^ ((1 - r) / 2))⁻¹ := by
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_neg hm_pos'.le, div_eq_iff hm_pos'.ne', ← Real.rpow_add_one hm_pos'.ne']
    congr 1; ring
  have ha_le : ∀ᶠ n in atTop, ((m n : ℝ) ^ ((1 + r) / 2)) ^ 2 ≤ (m n : ℝ) ^ (1 + r) := by
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_mul_natCast hm_pos'.le]; exact le_of_eq (by congr 1; push_cast; ring)
  have hS_sq : Tendsto (fun k : ℕ ↦
      (∫ ω₁, partialSum X₁ k ω₁ ^ 2 ∂P₁) / ((k : ℝ) ^ ((1 - r) / 2)) ^ 2)
      atTop (𝓝 ((p + q) / ((3 * q - p) * Real.Gamma (p + q)))) := by
    refine (tendsto_integral_partialSum_sq_div_rpow_subcrit h₁ hsub
      (by linarith [h₁.hpqr, h₁.hr]) hr1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_mul_natCast hk_pos.le, show (1 - r) / 2 * ((2 : ℕ) : ℝ) = 1 - r by
      push_cast; ring]
  simpa only [mul_assoc] using tendstoInDistribution_of_initLastMem_delayed_transfer
    hr1 hm_le hm_top hm_ratio hX h₁ hab ha_le hS_sq hfull

/-- **Theorem 5.2(b) (repaired)**: for a triangular array of delayed ERWs with initial-plus-last
memory `initLastMem (m n)` where `m n → ∞`, `m n / n → 0`, `0 ≤ r < 1`, and `p = 3 * q`,
`S_n * (m n) ^ ((1 + r) / 2) / (n * √(log (m n)))` converges in distribution to
`(p - q) * √((1 - r) * (Y / Γ(2 - r))) * Z`, where `Y = nonZeroLimit r ℱ₁ X₁ P₁` and `Z ~ N(0, 1)`
are independent. -/
theorem theorem_5_2_b_repaired
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω₁ Ω' : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ' : MeasurableSpace Ω'}
    {P₁ : Measure Ω₁} {P' : Measure Ω'}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P']
    {ℱ₁ : Filtration ℕ mΩ₁} {X₁ : ℕ → Ω₁ → ℝ} {Z : Ω' → ℝ}
    {p q r : ℝ} {m : ℕ → ℕ}
    (hr1 : r < 1) (hcrit : p = 3 * q)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsDelayedERWWithMemory p q r (initLastMem (m n)) (ℱ n) (X n) (P n))
    (h₁ : IsDelayedERWWithMemory p q r fullMem ℱ₁ X₁ P₁)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ ((1 + r) / 2) /
        ((n : ℝ) * Real.sqrt (Real.log (m n : ℝ))))
      atTop
      (fun (ω : Ω₁ × Ω') ↦
        (p - q) * Real.sqrt ((1 - r) * (nonZeroLimit r ℱ₁ X₁ P₁ ω.1 / Real.Gamma (2 - r))) *
          Z ω.2)
      P (P₁.prod P') := by
  have hfull := tendstoInDistribution_delayed_fullMem_crit hr1 hcrit h₁ h₁ hZ
  have hm2 : ∀ᶠ n in atTop, 2 ≤ m n := hm_top.eventually (eventually_ge_atTop 2)
  have hlog_ge1 : ∀ᶠ n in atTop, 1 ≤ Real.log (m n : ℝ) :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hm_top).eventually
      (eventually_ge_atTop 1)
  let a : ℕ → ℝ := fun n ↦ (m n : ℝ) ^ ((1 + r) / 2) / Real.sqrt (Real.log (m n : ℝ))
  let b : ℕ → ℝ := fun k ↦ Real.sqrt ((k : ℝ) ^ (1 - r) * Real.log (k : ℝ))
  have hab : ∀ᶠ n in atTop, a n / (m n : ℝ) = (b (m n))⁻¹ := by
    filter_upwards [hm2] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
    have hsqrt_pow : Real.sqrt ((m n : ℝ) ^ (1 - r)) = (m n : ℝ) ^ ((1 - r) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos'.le]; congr 1; ring
    have hpow_mul : (m n : ℝ) ^ ((1 + r) / 2) * (m n : ℝ) ^ ((1 - r) / 2) = (m n : ℝ) := by
      rw [← Real.rpow_add hm_pos', show (1 + r) / 2 + (1 - r) / 2 = 1 by ring, Real.rpow_one]
    dsimp only [a, b]
    rw [Real.sqrt_mul (Real.rpow_nonneg hm_pos'.le _), hsqrt_pow]
    have hs2 : Real.sqrt (Real.log (m n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
    rw [div_div]
    refine eq_inv_of_mul_eq_one_left ?_
    calc (m n : ℝ) ^ ((1 + r) / 2) / (Real.sqrt (Real.log (m n : ℝ)) * (m n : ℝ)) *
          ((m n : ℝ) ^ ((1 - r) / 2) * Real.sqrt (Real.log (m n : ℝ)))
        = ((m n : ℝ) ^ ((1 + r) / 2) * (m n : ℝ) ^ ((1 - r) / 2)) *
            Real.sqrt (Real.log (m n : ℝ)) / (Real.sqrt (Real.log (m n : ℝ)) * (m n : ℝ)) := by
          ring
      _ = 1 := by rw [hpow_mul]; field_simp [hm_pos'.ne', hs2]
  have ha_le : ∀ᶠ n in atTop, a n ^ 2 ≤ (m n : ℝ) ^ (1 + r) := by
    filter_upwards [hm2, hlog_ge1] with n hmp hlg
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [a]
    rw [div_pow, ← Real.rpow_mul_natCast hm_pos'.le, Real.sq_sqrt (by linarith)]
    rw [show (1 + r) / 2 * ((2 : ℕ) : ℝ) = 1 + r by push_cast; ring]
    exact div_le_self (Real.rpow_nonneg hm_pos'.le _) hlg
  have hS_sq : Tendsto (fun k : ℕ ↦ (∫ ω₁, partialSum X₁ k ω₁ ^ 2 ∂P₁) / b k ^ 2)
      atTop (𝓝 ((1 - r) / Real.Gamma (1 - r))) := by
    refine (tendsto_integral_partialSum_sq_div_crit h₁ hcrit hr1).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    dsimp only [b]
    rw [Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg hk_pos.le _) hlog_nn)]
  have htr := tendstoInDistribution_of_initLastMem_delayed_transfer
    hr1 hm_le hm_top hm_ratio hX h₁ hab ha_le hS_sq hfull
  have heq : (fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ ((1 + r) / 2) /
      ((n : ℝ) * Real.sqrt (Real.log (m n : ℝ)))) =
      fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ) := by
    funext n ω; dsimp only [a]; ring
  simpa only [heq, mul_assoc] using htr

end InitLastMemDelayedCLT

end Papers.arxiv_2110_13497
