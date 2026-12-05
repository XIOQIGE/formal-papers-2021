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

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2110_13497.Defs
public import Papers.arxiv_2110_13497.GammaAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Classical Moments, Martingales, and Second-Moment Asymptotics

This module establishes the exact first and second moments, canonical Gamma-weighted martingales,
and asymptotic variance regimes for the classical full-memory delayed and undelayed elephant random
walk (`fullMem`), used throughout the formalization of `arXiv:2110.13497`.

Main contents:
* Shifted filtration `shiftFiltration`, exact first moments (`integral_partialSum_fullMem`,
  `integral_nonZeroCount_fullMem`), and canonical Gamma-weighted martingales
  (`martingale_weighted_partialSum`, `martingale_weighted_nonZeroCount`).
* Exact second-moment recurrences, closed form and `O(m ^ (r - 1))` rate for `E[(N_m^*)^2]`
  (including the exact `r = 1 / 2` formula), and complete subcritical, critical, and supercritical
  asymptotics for `E[S_m]`, `E[S_m^2]`, and `Var[S_m; P]`, plus undelayed ERW specializations.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

/-! ## Section 1: Exact First Moments and Canonical Martingales -/

/-- The filtration shifted forward by one step: `(shiftFiltration ℱ) n = ℱ (n + 1)`. -/
def shiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq n := ℱ (n + 1)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_right hij 1)
  le' n := ℱ.le (n + 1)

@[simp] lemma shiftFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (n : ℕ) : shiftFiltration ℱ n = ℱ (n + 1) := by rfl

section FullMemFirstMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p q r : ℝ}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω}

/-- One-step conditional expectation of `partialSum` under full memory. -/
lemma condExp_partialSum_fullMem_succ [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) {k : ℕ} (hk : 1 ≤ k) :
    P[partialSum X (k + 1) | ℱ k] =ᵐ[P]
      fun ω ↦ (1 + (p - q) / (k : ℝ)) * partialSum X k ω := by
  have heq : partialSum X (k + 1) = partialSum X k + X k := by
    ext ω; exact partialSum_succ X k ω
  rw [heq]
  have hS : P[partialSum X k | ℱ k] = partialSum X k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (h.stronglyMeasurable_partialSum k)
      (h.integrable_partialSum k)
  filter_upwards [condExp_add (h.integrable_partialSum k) (h.integrable_step k) (ℱ k),
    h.condExp_step k hk] with ω hadd hstep
  rw [hadd, Pi.add_apply, hS, hstep, fullMem_def, Finset.card_range, ← partialSum_def]; ring

/-- One-step conditional expectation of `nonZeroCount` under full memory. -/
lemma condExp_nonZeroCount_fullMem_succ [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) {k : ℕ} (hk : 1 ≤ k) :
    P[nonZeroCount X (k + 1) | ℱ k] =ᵐ[P]
      fun ω ↦ (1 + (1 - r) / (k : ℝ)) * nonZeroCount X k ω := by
  have heq : nonZeroCount X (k + 1) = nonZeroCount X k + fun ω ↦ X k ω ^ 2 := by
    ext ω; exact nonZeroCount_succ X k ω
  rw [heq]
  have hN : P[nonZeroCount X k | ℱ k] = nonZeroCount X k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (h.stronglyMeasurable_nonZeroCount k)
      (h.integrable_nonZeroCount k)
  have hpq : p + q = 1 - r := by linarith [h.hpqr]
  filter_upwards [condExp_add (h.integrable_nonZeroCount k) (h.integrable_step_sq k) (ℱ k),
    h.condExp_step_sq k hk] with ω hadd hstep
  rw [hadd, Pi.add_apply, hN, hstep, fullMem_def, Finset.card_range, ← nonZeroCount_def, hpq]; ring

/-- One-step recurrence for `E[S_k]` under full memory. -/
lemma integral_partialSum_fullMem_succ [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, partialSum X (k + 1) ω ∂P =
      (1 + (p - q) / (k : ℝ)) * ∫ ω, partialSum X k ω ∂P := by
  rw [← integral_condExp (ℱ.le k), integral_congr_ae (condExp_partialSum_fullMem_succ h hk),
    integral_const_mul]

/-- One-step recurrence for `E[N_k^*]` under full memory. -/
lemma integral_nonZeroCount_fullMem_succ [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, nonZeroCount X (k + 1) ω ∂P =
      (1 + (1 - r) / (k : ℝ)) * ∫ ω, nonZeroCount X k ω ∂P := by
  rw [← integral_condExp (ℱ.le k), integral_congr_ae (condExp_nonZeroCount_fullMem_succ h hk),
    integral_const_mul]

/-- Homogeneous linear recurrence `u (k + 1) = (1 + a / k) * u k` solved as a rising product. -/
private lemma eq_mul_prod_of_recurrence (u : ℕ → ℝ) {a : ℝ}
    (hrec : ∀ k, 1 ≤ k → u (k + 1) = (1 + a / (k : ℝ)) * u k) {m : ℕ} (hm : 1 ≤ m) :
    u m = u 1 * ∏ k ∈ Finset.Ico 1 m, (1 + a / (k : ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction n with
  | zero => simp
  | succ n ih =>
    have hge : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, hrec (n + 1) hge, ih,
      Finset.prod_Ico_succ_top hge]; ring

/-- Exact first moment of `partialSum` for the full-memory delayed ERW when `q < 1`. -/
theorem integral_partialSum_fullMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, partialSum X m ω ∂P =
      (p - q) * Real.Gamma ((m : ℝ) + (p - q)) /
        (Real.Gamma (m : ℝ) * Real.Gamma (1 + (p - q))) := by
  have ha : -1 < p - q := by linarith [h.hp]
  rw [eq_mul_prod_of_recurrence (fun k ↦ ∫ ω, partialSum X k ω ∂P)
      (fun k hk ↦ integral_partialSum_fullMem_succ h hk) hm,
    prod_add_div_eq_gamma_ratio_of_neg_one_lt ha hm]
  simp only [partialSum_one, h.integral_zero, mul_div_assoc]

/-- Exact first moment of `partialSum` for the undelayed full-memory ERW (`0 < p < 1`). -/
theorem integral_partialSum_fullMem_erw [IsProbabilityMeasure P]
    (h : IsERWWithMemory p fullMem ℱ X P) (hp0 : 0 < p) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, partialSum X m ω ∂P =
      (2 * p - 1) * Real.Gamma ((m : ℝ) + 2 * p - 1) /
        (Real.Gamma (m : ℝ) * Real.Gamma (2 * p)) := by
  have h1 := integral_partialSum_fullMem h (by linarith) hm
  have e1 : p - (1 - p) = 2 * p - 1 := by ring
  have e2 : (m : ℝ) + (2 * p - 1) = (m : ℝ) + 2 * p - 1 := by ring
  have e3 : 1 + (2 * p - 1) = 2 * p := by ring
  rwa [e1, e2, e3] at h1

/-- Exact first moment of `nonZeroCount` for the full-memory delayed ERW when `r < 1`. -/
theorem integral_nonZeroCount_fullMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, nonZeroCount X m ω ∂P =
      Real.Gamma ((m : ℝ) + 1 - r) / (Real.Gamma (m : ℝ) * Real.Gamma (1 - r)) := by
  have ha : -1 < 1 - r := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hG2 : Real.Gamma (1 + (1 - r)) = (1 - r) * Real.Gamma (1 - r) := by
    rw [add_comm, Real.Gamma_add_one h1r.ne']
  have hpq : p + q = 1 - r := by linarith [h.hpqr]
  rw [eq_mul_prod_of_recurrence (fun k ↦ ∫ ω, nonZeroCount X k ω ∂P)
      (fun k hk ↦ integral_nonZeroCount_fullMem_succ h hk) hm,
    prod_add_div_eq_gamma_ratio_of_neg_one_lt ha hm, hG2]
  simp only [nonZeroCount_one, h.integral_sq_zero, hpq]
  rw [show (m : ℝ) + (1 - r) = (m : ℝ) + 1 - r by ring]
  field_simp [h1r.ne']

/-- Equivalent form of `integral_nonZeroCount_fullMem` with `Γ(m + 1)` in the denominator. -/
theorem integral_nonZeroCount_fullMem_eq_mul_div [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, nonZeroCount X m ω ∂P =
      (m : ℝ) * Real.Gamma ((m : ℝ) + 1 - r) /
        (Real.Gamma ((m : ℝ) + 1) * Real.Gamma (1 - r)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [integral_nonZeroCount_fullMem h hr1 hm, Real.Gamma_add_one hm_pos.ne']
  field_simp [hm_pos.ne']

/-- Generic Gamma-weighted martingale constructor for a linear conditional recurrence
`P[Y (k + 1) | ℱ k] = (1 + a / k) * Y k`. -/
private lemma martingale_gammaWeight_of_condExp [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {a : ℝ} (ha : -1 < a)
    (hsm : ∀ n, StronglyMeasurable[ℱ n] (Y n))
    (hint : ∀ n, Integrable (Y n) P)
    (hce : ∀ k, 1 ≤ k → P[Y (k + 1) | ℱ k] =ᵐ[P] fun ω ↦ (1 + a / (k : ℝ)) * Y k ω) :
    Martingale (fun n ω ↦ gammaWeight a (n + 1) * Y (n + 1) ω) (shiftFiltration ℱ) P := by
  refine martingale_nat (fun n ↦ (hsm (n + 1)).const_mul _)
    (fun n ↦ (hint (n + 1)).const_mul _) fun n ↦ ?_
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hna_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + a := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hn1
    linarith
  have hmul := condExp_smul (μ := P) (gammaWeight a (n + 2)) (Y (n + 2)) (ℱ (n + 1))
  filter_upwards [hmul, hce (n + 1) hn1] with ω hω1 hω2
  change gammaWeight a (n + 1) * Y (n + 1) ω =
    P[gammaWeight a (n + 2) • Y (n + 2) | ℱ (n + 1)] ω
  rw [hω1, Pi.smul_apply, smul_eq_mul, hω2, gammaWeight_succ ha hn1]
  field_simp [hn_pos.ne', hna_pos.ne']

/-- The Gamma-weighted partial sum `n ↦ gammaWeight (p - q) (n + 1) * partialSum X (n + 1)` is a
martingale with respect to the shifted filtration `shiftFiltration ℱ`. -/
theorem martingale_weighted_partialSum [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hq1 : q < 1) :
    Martingale (fun n ω ↦ gammaWeight (p - q) (n + 1) * partialSum X (n + 1) ω)
      (shiftFiltration ℱ) P :=
  martingale_gammaWeight_of_condExp (by linarith [h.hp]) h.stronglyMeasurable_partialSum
    h.integrable_partialSum (fun _ hk ↦ condExp_partialSum_fullMem_succ h hk)

/-- The Gamma-weighted nonzero count `n ↦ gammaWeight (1 - r) (n + 1) * nonZeroCount X (n + 1)` is
a martingale with respect to the shifted filtration `shiftFiltration ℱ`. -/
theorem martingale_weighted_nonZeroCount [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) :
    Martingale (fun n ω ↦ gammaWeight (1 - r) (n + 1) * nonZeroCount X (n + 1) ω)
      (shiftFiltration ℱ) P :=
  martingale_gammaWeight_of_condExp (by linarith) h.stronglyMeasurable_nonZeroCount
    h.integrable_nonZeroCount (fun _ hk ↦ condExp_nonZeroCount_fullMem_succ h hk)

end FullMemFirstMoments

/-! ## Section 2: Second-Moment Recurrences and Asymptotics Across All Regimes -/

section SecondMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p q r : ℝ}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω}

/-- One-step second-moment recurrence for `nonZeroCount` under full memory. -/
theorem integral_nonZeroCount_sq_fullMem_succ [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, nonZeroCount X (k + 1) ω ^ 2 ∂P =
      (1 + 2 * (1 - r) / (k : ℝ)) * (∫ ω, nonZeroCount X k ω ^ 2 ∂P) +
        (1 - r) * (∫ ω, nonZeroCount X k ω ∂P) / (k : ℝ) := by
  have hpq : p + q = 1 - r := by linarith [h.hpqr]
  have hNk_lp : MemLp (nonZeroCount X k) 2 P := h.memLp_nonZeroCount k 2
  have hX2_lp : MemLp (fun ω ↦ X k ω ^ 2) 2 P := h.memLp_step_sq k 2
  have hcross : ∫ ω, nonZeroCount X k ω * X k ω ^ 2 ∂P =
      ((1 - r) / (k : ℝ)) * ∫ ω, nonZeroCount X k ω ^ 2 ∂P := by
    have hce : P[nonZeroCount X k * (fun ω ↦ X k ω ^ 2) | ℱ k] =ᵐ[P]
        fun ω ↦ ((1 - r) / (k : ℝ)) * nonZeroCount X k ω ^ 2 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (h.stronglyMeasurable_nonZeroCount k)
        (hNk_lp.integrable_mul hX2_lp) (h.integrable_step_sq k),
        h.condExp_step_sq k hk] with ω h1 h2
      simp only [Pi.mul_apply] at h1
      rw [h1, h2, fullMem_def, Finset.card_range, ← nonZeroCount_def, hpq]; ring
    change ∫ ω, (nonZeroCount X k * fun ω' ↦ X k ω' ^ 2) ω ∂P = _
    rw [← integral_condExp (ℱ.le k), integral_congr_ae hce, integral_const_mul]
  have hX4 : ∫ ω, (X k ω ^ 2) ^ 2 ∂P = ((1 - r) / (k : ℝ)) * ∫ ω, nonZeroCount X k ω ∂P := by
    rw [integral_congr_ae (h.ae_step_sq_sq k), ← integral_condExp (ℱ.le k)]
    have hce : P[fun ω ↦ X k ω ^ 2 | ℱ k] =ᵐ[P]
        fun ω ↦ ((1 - r) / (k : ℝ)) * nonZeroCount X k ω := by
      filter_upwards [h.condExp_step_sq k hk] with ω hω
      rw [hω, fullMem_def, Finset.card_range, ← nonZeroCount_def, hpq]; ring
    rw [integral_congr_ae hce, integral_const_mul]
  have hexp : ∀ ω, nonZeroCount X (k + 1) ω ^ 2 =
      (nonZeroCount X k ω ^ 2 + 2 * (nonZeroCount X k ω * X k ω ^ 2)) + (X k ω ^ 2) ^ 2 :=
    fun ω ↦ by rw [nonZeroCount_succ]; ring
  simp_rw [hexp]
  have h12 : Integrable
      (fun ω ↦ nonZeroCount X k ω ^ 2 + 2 * (nonZeroCount X k ω * X k ω ^ 2)) P :=
    hNk_lp.integrable_sq.add ((hNk_lp.integrable_mul hX2_lp).const_mul 2)
  have h2 : Integrable (fun ω ↦ 2 * (nonZeroCount X k ω * X k ω ^ 2)) P :=
    (hNk_lp.integrable_mul hX2_lp).const_mul 2
  rw [integral_add h12 hX2_lp.integrable_sq, integral_add hNk_lp.integrable_sq h2,
    integral_const_mul, hcross, hX4]; ring

/-- Exact closed form for `E[(N_m^*)^2]` under full memory (`r < 1`, `1 ≤ m`):
`E[(N_m^*)^2] = Γ(m + 2(1 - r)) / (Γ(m) Γ(2(1 - r))) - Γ(m + 1 - r) / (Γ(m) Γ(1 - r))`. -/
theorem integral_nonZeroCount_sq_fullMem_closed [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, nonZeroCount X m ω ^ 2 ∂P =
      Real.Gamma ((m : ℝ) + 2 * (1 - r)) /
          (Real.Gamma (m : ℝ) * Real.Gamma (2 * (1 - r))) -
        Real.Gamma ((m : ℝ) + 1 - r) / (Real.Gamma (m : ℝ) * Real.Gamma (1 - r)) := by
  let u : ℕ → ℝ := fun k ↦ (∫ ω, nonZeroCount X k ω ^ 2 ∂P) + ∫ ω, nonZeroCount X k ω ∂P
  have hrec : ∀ k, 1 ≤ k → u (k + 1) = (1 + 2 * (1 - r) / (k : ℝ)) * u k := fun k hk ↦ by
    dsimp only [u]
    rw [integral_nonZeroCount_sq_fullMem_succ h hk, integral_nonZeroCount_fullMem_succ h hk]; ring
  have hu1 : u 1 = 2 * (1 - r) := by
    dsimp only [u]
    have hpq : p + q = 1 - r := by linarith [h.hpqr]
    simp only [nonZeroCount_one]
    rw [integral_congr_ae (h.ae_step_sq_sq 0), h.integral_sq_zero, hpq]; ring
  have h2r : 0 < 2 * (1 - r) := by linarith
  have hG : Real.Gamma (1 + 2 * (1 - r)) = 2 * (1 - r) * Real.Gamma (2 * (1 - r)) := by
    rw [add_comm, Real.Gamma_add_one h2r.ne']
  have hum : u m = Real.Gamma ((m : ℝ) + 2 * (1 - r)) /
      (Real.Gamma (m : ℝ) * Real.Gamma (2 * (1 - r))) := by
    rw [eq_mul_prod_of_recurrence u hrec hm, hu1,
      prod_add_div_eq_gamma_ratio_of_neg_one_lt (by linarith) hm, hG]
    field_simp [h2r.ne']
  have hN := integral_nonZeroCount_fullMem h hr1 hm
  dsimp only [u] at hum; linarith

/-- Exact closed form for `E[(N_m^*)^2] / m` when `r = 1 / 2`. -/
theorem integral_nonZeroCount_sq_fullMem_half [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q (1 / 2) fullMem ℱ X P) {m : ℕ} (hm : 1 ≤ m) :
    (∫ ω, nonZeroCount X m ω ^ 2 ∂P) / (m : ℝ) =
      1 - Real.Gamma ((m : ℝ) + 1 / 2) / (Real.Gamma (1 / 2) * Real.Gamma ((m : ℝ) + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hGm : Real.Gamma (m : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
  have hG1 : Real.Gamma ((m : ℝ) + 1) = (m : ℝ) * Real.Gamma (m : ℝ) :=
    Real.Gamma_add_one hm_pos.ne'
  have hcl := integral_nonZeroCount_sq_fullMem_closed h (by norm_num) hm
  rw [show (2 : ℝ) * (1 - (1 / 2 : ℝ)) = 1 by norm_num,
    show (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 by norm_num,
    show (m : ℝ) + 1 - (1 / 2 : ℝ) = (m : ℝ) + 1 / 2 by ring,
    Real.Gamma_one, mul_one, hG1] at hcl
  rw [hcl, sub_div]
  have hGhalf : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hm_pos.ne', hGm, hGhalf]
  rw [hG1]; ring

/-- Asymptotic second moment of `nonZeroCount`: for `r < 1`,
`E[(N_m^*)^2] / m ^ (2 * (1 - r)) → 1 / Γ(2 * (1 - r))`. -/
theorem tendsto_integral_nonZeroCount_sq_div_rpow [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ (∫ ω, nonZeroCount X m ω ^ 2 ∂P) / (m : ℝ) ^ (2 * (1 - r)))
      atTop (𝓝 (1 / Real.Gamma (2 * (1 - r)))) := by
  have hterm1 := (tendsto_gamma_add_div_gamma_mul_rpow (2 * (1 - r))).div_const
    (Real.Gamma (2 * (1 - r)))
  have hpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (r - 1)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hr1)).comp tendsto_natCast_atTop_atTop
      |>.congr fun m ↦ by dsimp only [Function.comp_apply]; congr 1; ring
  have hterm2 : Tendsto (fun m : ℕ ↦
      (Real.Gamma ((m : ℝ) + (1 - r)) /
        (Real.Gamma (m : ℝ) * (m : ℝ) ^ (1 - r)) / Real.Gamma (1 - r)) * (m : ℝ) ^ (r - 1))
      atTop (𝓝 0) := by
    simpa using ((tendsto_gamma_add_div_gamma_mul_rpow (1 - r)).div_const _).mul hpow
  have hdiff := hterm1.sub hterm2
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_mul : (m : ℝ) ^ (2 * (1 - r)) = (m : ℝ) ^ (1 - r) * (m : ℝ) ^ (1 - r) := by
    rw [← Real.rpow_add hm_pos]; congr 1; ring
  have hpow_inv : (m : ℝ) ^ (r - 1) = ((m : ℝ) ^ (1 - r))⁻¹ := by
    rw [← Real.rpow_neg hm_pos.le]; congr 1; ring
  rw [integral_nonZeroCount_sq_fullMem_closed h hr1 hm, sub_div, hpow_mul, hpow_inv,
    show (m : ℝ) + 1 - r = (m : ℝ) + (1 - r) by ring]
  field_simp [(Real.rpow_pos_of_pos hm_pos _).ne']

/-- Auxiliary `O(1 / m)` Gamma-ratio estimate for `a = 2 * (1 - r)` with `0 < r < 1`. -/
private lemma isBigO_gamma_two_mul_one_sub_div_sub_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + 2 * (1 - r)) /
        (Real.Gamma (m : ℝ) * (m : ℝ) ^ (2 * (1 - r))) - 1)
      =O[atTop] (fun m : ℕ ↦ ((m : ℝ))⁻¹) := by
  rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
  · have hbase := isBigO_rpow_mul_gamma_sub_one (r := 2 * r) (by linarith) (by linarith)
    let u : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (2 * r) * Real.Gamma ((m : ℝ) + 1 - 2 * r) /
      Real.Gamma ((m : ℝ) + 1)
    have h1 : (fun m : ℕ ↦ (1 - 2 * r) * ((m : ℝ))⁻¹ * u m)
        =O[atTop] (fun m : ℕ ↦ ((m : ℝ))⁻¹) := by
      have hu_lim : Tendsto u atTop (𝓝 1) := by
        refine (tendsto_gamma_add_div_gamma_add_mul_rpow (1 - 2 * r) 1).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [show (1 - 2 * r) - 1 = -(2 * r) by ring,
          show (m : ℝ) + (1 - 2 * r) = (m : ℝ) + 1 - 2 * r by ring, Real.rpow_neg hm_pos.le]
        dsimp only [u]; field_simp [(Real.rpow_pos_of_pos hm_pos _).ne']
      simpa [mul_assoc] using ((isBigO_refl (fun m : ℕ ↦ ((m : ℝ))⁻¹) atTop).const_mul_left
        (1 - 2 * r)).mul (hu_lim.isBigO_one ℝ)
    refine (hbase.add h1).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 - 2 * r := by linarith
    have hG_num : Real.Gamma ((m : ℝ) + 2 * (1 - r)) =
        ((m : ℝ) + 1 - 2 * r) * Real.Gamma ((m : ℝ) + 1 - 2 * r) := by
      rw [show (m : ℝ) + 2 * (1 - r) = ((m : ℝ) + 1 - 2 * r) + 1 by ring,
        Real.Gamma_add_one hm1_pos.ne']
    have hrpow : (m : ℝ) ^ (2 * (1 - r)) = ((m : ℝ) * (m : ℝ)) * ((m : ℝ) ^ (2 * r))⁻¹ := by
      rw [← Real.rpow_neg hm_pos.le, ← sq, ← Real.rpow_two, ← Real.rpow_add hm_pos]; congr 1; ring
    dsimp only [u]
    rw [hG_num, Real.Gamma_add_one hm_pos.ne', hrpow]
    field_simp [hm_pos.ne', (Real.Gamma_pos_of_pos hm_pos).ne',
      (Real.rpow_pos_of_pos hm_pos _).ne']; ring
  · refine (isBigO_zero (fun m : ℕ ↦ ((m : ℝ))⁻¹) atTop).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show (2 : ℝ) * (1 - (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one,
      Real.Gamma_add_one hm_pos.ne']
    field_simp [hm_pos.ne', (Real.Gamma_pos_of_pos hm_pos).ne']; ring
  · refine (isBigO_rpow_mul_gamma_sub_one (r := 2 * r - 1) (by linarith) (by linarith)).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow : (m : ℝ) ^ (2 * (1 - r)) = (m : ℝ) * ((m : ℝ) ^ (2 * r - 1))⁻¹ := by
      rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_one_add' hm_pos.le (by linarith)]; congr 1; ring
    rw [show (m : ℝ) + 1 - (2 * r - 1) = (m : ℝ) + 2 * (1 - r) by ring,
      Real.Gamma_add_one hm_pos.ne', hrpow]
    field_simp [hm_pos.ne', (Real.Gamma_pos_of_pos hm_pos).ne',
      (Real.rpow_pos_of_pos hm_pos _).ne']

/-- Quantitative convergence rate for `E[(N_m^*)^2] / m ^ (2 * (1 - r))` (`0 < r < 1`):
the remainder is `O(m ^ (r - 1))`. -/
theorem isBigO_integral_nonZeroCount_sq_div_rpow_sub [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr0 : 0 < r) (hr1 : r < 1) :
    (fun m : ℕ ↦ (∫ ω, nonZeroCount X m ω ^ 2 ∂P) / (m : ℝ) ^ (2 * (1 - r)) -
        1 / Real.Gamma (2 * (1 - r)))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (r - 1)) := by
  have hinv_le : (fun m : ℕ ↦ ((m : ℝ))⁻¹) =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (r - 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos),
      abs_of_pos (Real.rpow_pos_of_pos hm_pos _), ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have h1 : (fun m : ℕ ↦ (Real.Gamma ((m : ℝ) + 2 * (1 - r)) /
      (Real.Gamma (m : ℝ) * (m : ℝ) ^ (2 * (1 - r))) - 1) / Real.Gamma (2 * (1 - r)))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (r - 1)) :=
    (((isBigO_gamma_two_mul_one_sub_div_sub_one hr0 hr1).trans hinv_le).const_mul_left
      (Real.Gamma (2 * (1 - r)))⁻¹).congr (fun _ ↦ by ring) (fun _ ↦ rfl)
  have h2 : (fun m : ℕ ↦ (Real.Gamma ((m : ℝ) + (1 - r)) /
      (Real.Gamma (m : ℝ) * (m : ℝ) ^ (1 - r)) / Real.Gamma (1 - r)) * (m : ℝ) ^ (r - 1))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (r - 1)) := by
    have hbd := ((tendsto_gamma_add_div_gamma_mul_rpow (1 - r)).div_const
      (Real.Gamma (1 - r))).isBigO_one ℝ
    simpa using hbd.mul (isBigO_refl (fun m : ℕ ↦ (m : ℝ) ^ (r - 1)) atTop)
  refine (h1.sub h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_mul : (m : ℝ) ^ (2 * (1 - r)) = (m : ℝ) ^ (1 - r) * (m : ℝ) ^ (1 - r) := by
    rw [← Real.rpow_add hm_pos]; congr 1; ring
  have hpow_inv : (m : ℝ) ^ (r - 1) = ((m : ℝ) ^ (1 - r))⁻¹ := by
    rw [← Real.rpow_neg hm_pos.le]; congr 1; ring
  rw [integral_nonZeroCount_sq_fullMem_closed h hr1 hm, sub_div, hpow_mul, hpow_inv,
    show (m : ℝ) + 1 - r = (m : ℝ) + (1 - r) by ring]
  field_simp [(Real.rpow_pos_of_pos hm_pos _).ne']; ring

/-- One-step second-moment recurrence for `partialSum` under full memory. -/
theorem integral_partialSum_sq_fullMem_succ [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, partialSum X (k + 1) ω ^ 2 ∂P =
      (1 + 2 * (p - q) / (k : ℝ)) * (∫ ω, partialSum X k ω ^ 2 ∂P) +
        (p + q) * (∫ ω, nonZeroCount X k ω ∂P) / (k : ℝ) := by
  have hSk_lp : MemLp (partialSum X k) 2 P := h.memLp_partialSum k 2
  have hX_lp : MemLp (X k) 2 P := h.memLp_step k 2
  have hcross : ∫ ω, partialSum X k ω * X k ω ∂P =
      ((p - q) / (k : ℝ)) * ∫ ω, partialSum X k ω ^ 2 ∂P := by
    have hce : P[partialSum X k * X k | ℱ k] =ᵐ[P]
        fun ω ↦ ((p - q) / (k : ℝ)) * partialSum X k ω ^ 2 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (h.stronglyMeasurable_partialSum k)
        (hSk_lp.integrable_mul hX_lp) (h.integrable_step k),
        h.condExp_step k hk] with ω h1 h2
      simp only [Pi.mul_apply] at h1
      rw [h1, h2, fullMem_def, Finset.card_range, ← partialSum_def]; ring
    change ∫ ω, (partialSum X k * X k) ω ∂P = _
    rw [← integral_condExp (ℱ.le k), integral_congr_ae hce, integral_const_mul]
  have hX2 : ∫ ω, X k ω ^ 2 ∂P = ((p + q) / (k : ℝ)) * ∫ ω, nonZeroCount X k ω ∂P := by
    rw [← integral_condExp (ℱ.le k)]
    have hce : P[fun ω ↦ X k ω ^ 2 | ℱ k] =ᵐ[P]
        fun ω ↦ ((p + q) / (k : ℝ)) * nonZeroCount X k ω := by
      filter_upwards [h.condExp_step_sq k hk] with ω hω
      rw [hω, fullMem_def, Finset.card_range, ← nonZeroCount_def]; ring
    rw [integral_congr_ae hce, integral_const_mul]
  have hexp : ∀ ω, partialSum X (k + 1) ω ^ 2 =
      (partialSum X k ω ^ 2 + 2 * (partialSum X k ω * X k ω)) + X k ω ^ 2 :=
    fun ω ↦ by rw [partialSum_succ]; ring
  simp_rw [hexp]
  have h12 : Integrable
      (fun ω ↦ partialSum X k ω ^ 2 + 2 * (partialSum X k ω * X k ω)) P :=
    hSk_lp.integrable_sq.add ((hSk_lp.integrable_mul hX_lp).const_mul 2)
  have h2 : Integrable (fun ω ↦ 2 * (partialSum X k ω * X k ω)) P :=
    (hSk_lp.integrable_mul hX_lp).const_mul 2
  rw [integral_add h12 (h.integrable_step_sq k), integral_add hSk_lp.integrable_sq h2,
    integral_const_mul, hcross, hX2]; ring

/-- Unified exact summation identity for `E[S_m^2]` starting at `k₀ ≥ 1` whenever
`k₀ + 2 * (p - q) > 0`. Used with `k₀ = 2` for `q < 1` and `k₀ = 1` for `3 * q < p`. -/
private lemma integral_partialSum_sq_div_gamma_from [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) {k₀ m : ℕ}
    (hk₀ : 1 ≤ k₀) (ha_pos : 0 < (k₀ : ℝ) + 2 * (p - q)) (hm : k₀ ≤ m) :
    let a := 2 * (p - q)
    let b : ℕ → ℝ := fun k ↦
      Real.Gamma ((k : ℝ) + a) / (Real.Gamma (k : ℝ) * (Real.Gamma ((k₀ : ℝ) + a) / Real.Gamma k₀))
    (∫ ω, partialSum X m ω ^ 2 ∂P) / b m =
      (∫ ω, partialSum X k₀ ω ^ 2 ∂P) +
        ((1 - r) * (Real.Gamma ((k₀ : ℝ) + a) / Real.Gamma k₀) / Real.Gamma (1 - r)) *
          ∑ k ∈ Finset.Ico k₀ m, Real.Gamma ((k : ℝ) + 1 - r) / Real.Gamma ((k : ℝ) + 1 + a) := by
  intro a b
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < Real.Gamma ((k₀ : ℝ) + a) / Real.Gamma (k₀ : ℝ) :=
    div_pos (Real.Gamma_pos_of_pos ha_pos) (Real.Gamma_pos_of_pos hk₀_pos)
  have hb0 : b k₀ = 1 := by
    dsimp only [b]
    field_simp [(Real.Gamma_pos_of_pos hk₀_pos).ne', (Real.Gamma_pos_of_pos ha_pos).ne']
    exact div_self (Real.Gamma_pos_of_pos ha_pos).ne'
  have hb_pos : ∀ k, k₀ ≤ k → 0 < b k := fun k hk ↦ by
    have hle : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    exact div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) hc_pos)
  have hb_step : ∀ k, k₀ ≤ k → b (k + 1) = (1 + a / (k : ℝ)) * b k := fun k hk ↦ by
    have hle : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hka_pos : (0 : ℝ) < (k : ℝ) + a := by linarith
    dsimp only [b]
    rw [show ((k + 1 : ℕ) : ℝ) + a = ((k : ℝ) + a) + 1 by push_cast; ring,
      Real.Gamma_add_one hka_pos.ne', Nat.cast_add, Nat.cast_one, Real.Gamma_add_one hk_pos.ne']
    field_simp [hk_pos.ne', (Real.Gamma_pos_of_pos hk_pos).ne', hc_pos.ne']
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => simp [hb0]
  | succ d ih =>
    have hge : k₀ ≤ k₀ + d := Nat.le_add_right k₀ d
    have hge1 : 1 ≤ k₀ + d := le_trans hk₀ hge
    rw [← add_assoc, Finset.sum_Ico_succ_top hge, mul_add, ← add_assoc, ← ih]
    have hle : (k₀ : ℝ) ≤ ((k₀ + d : ℕ) : ℝ) := Nat.cast_le.mpr hge
    have hk_pos : (0 : ℝ) < ((k₀ + d : ℕ) : ℝ) := by linarith
    have hka_pos : (0 : ℝ) < ((k₀ + d : ℕ) : ℝ) + a := by linarith
    have hpq : p + q = 1 - r := by linarith [h.hpqr]
    rw [integral_partialSum_sq_fullMem_succ h hge1, integral_nonZeroCount_fullMem h hr1 hge1,
      hpq, add_div]
    have h1 : (1 + 2 * (p - q) / ((k₀ + d : ℕ) : ℝ)) * (∫ ω, partialSum X (k₀ + d) ω ^ 2 ∂P) /
        b (k₀ + d + 1) = (∫ ω, partialSum X (k₀ + d) ω ^ 2 ∂P) / b (k₀ + d) := by
      rw [hb_step (k₀ + d) hge]
      have hfac : 1 + a / ((k₀ + d : ℕ) : ℝ) ≠ 0 := by
        rw [show 1 + a / ((k₀ + d : ℕ) : ℝ) = (((k₀ + d : ℕ) : ℝ) + a) / ((k₀ + d : ℕ) : ℝ) by
          field_simp [hk_pos.ne']]
        exact div_ne_zero hka_pos.ne' hk_pos.ne'
      dsimp only [a] at hfac hka_pos ⊢
      field_simp [(hb_pos _ hge).ne', hfac, hka_pos.ne']
    have h2 : (1 - r) * (Real.Gamma (((k₀ + d : ℕ) : ℝ) + 1 - r) /
        (Real.Gamma ((k₀ + d : ℕ) : ℝ) * Real.Gamma (1 - r))) / ((k₀ + d : ℕ) : ℝ) /
        b (k₀ + d + 1) =
        ((1 - r) * (Real.Gamma ((k₀ : ℝ) + a) / Real.Gamma k₀) / Real.Gamma (1 - r)) *
          (Real.Gamma (((k₀ + d : ℕ) : ℝ) + 1 - r) /
            Real.Gamma (((k₀ + d : ℕ) : ℝ) + 1 + a)) := by
      dsimp only [b]
      have hGd : Real.Gamma (((k₀ + d + 1 : ℕ) : ℝ)) =
          ((k₀ + d : ℕ) : ℝ) * Real.Gamma ((k₀ + d : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, Real.Gamma_add_one hk_pos.ne']
      have harg : ((k₀ + d + 1 : ℕ) : ℝ) + a = ((k₀ + d : ℕ) : ℝ) + 1 + a := by push_cast; ring
      rw [hGd, harg]
      have hGk : Real.Gamma ((k₀ + d : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
      have hG1r : Real.Gamma (1 - r) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hGka1 : Real.Gamma (((k₀ + d : ℕ) : ℝ) + 1 + a) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith)).ne'
      field_simp [hk_pos.ne', hGk, hG1r, hc_pos.ne', hGka1]
    exact congrArg₂ (· + ·) h1 h2

/-- First-moment normalization in the subcritical regime (`p < 3 * q`, `q < 1`):
`E[S_m] / m ^ ((1 - r) / 2) → 0`. -/
theorem tendsto_integral_partialSum_div_rpow_subcrit [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P)
    (hsub : p < 3 * q) (hq1 : q < 1) :
    Tendsto (fun m : ℕ ↦ (∫ ω, partialSum X m ω ∂P) / (m : ℝ) ^ ((1 - r) / 2))
      atTop (𝓝 0) := by
  have hexp : 0 < (1 - r) / 2 - (p - q) := by linarith [h.hpqr]
  have hpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ ((p - q) - (1 - r) / 2)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
      |>.congr fun m ↦ by dsimp only [Function.comp_apply]; congr 1; ring
  have hprod : Tendsto (fun m : ℕ ↦
      ((p - q) / Real.Gamma (1 + (p - q))) *
        (Real.Gamma ((m : ℝ) + (p - q)) / (Real.Gamma (m : ℝ) * (m : ℝ) ^ (p - q))) *
        (m : ℝ) ^ ((p - q) - (1 - r) / 2)) atTop (𝓝 0) := by
    simpa using (((tendsto_gamma_add_div_gamma_mul_rpow (p - q)).const_mul _).mul hpow)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_eq : (m : ℝ) ^ ((p - q) - (1 - r) / 2) =
      (m : ℝ) ^ (p - q) / (m : ℝ) ^ ((1 - r) / 2) := Real.rpow_sub hm_pos _ _
  rw [integral_partialSum_fullMem h hq1 hm, hpow_eq]
  field_simp [(Real.rpow_pos_of_pos hm_pos _).ne']

/-- Second-moment asymptotic in the subcritical regime (`p < 3 * q`, `q < 1`, `r < 1`):
`E[S_m^2] / m ^ (1 - r) → (p + q) / ((3 * q - p) * Γ(p + q))`. -/
theorem tendsto_integral_partialSum_sq_div_rpow_subcrit [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P)
    (hsub : p < 3 * q) (hq1 : q < 1) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ (∫ ω, partialSum X m ω ^ 2 ∂P) / (m : ℝ) ^ (1 - r))
      atTop (𝓝 ((p + q) / ((3 * q - p) * Real.Gamma (p + q)))) := by
  let a : ℝ := 2 * (p - q)
  let s : ℝ := 3 * q - p - 1
  have hs1 : 0 < s + 1 := by dsimp only [s]; linarith
  have hs : -1 < s := by linarith
  have ha2 : 0 < (2 : ℝ) + a := by dsimp only [a]; linarith [h.hp]
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG2a : Real.Gamma (2 + a) ≠ 0 := (Real.Gamma_pos_of_pos ha2).ne'
  have hpq : p + q = 1 - r := by linarith [h.hpqr]
  let u : ℕ → ℝ := fun k ↦ if 2 ≤ k then
    Real.Gamma ((k : ℝ) + 1 - r) / Real.Gamma ((k : ℝ) + 1 + a) else 0
  let v : ℕ → ℝ := fun k ↦ (k : ℝ) ^ s
  have hv_pos : ∀ k, 1 ≤ k → 0 < v k := fun k hk ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) s
  have hv_div : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ico 1 m, v k) atTop atTop := by
    have hpow_top : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (s + 1) / (s + 1)) atTop atTop :=
      ((tendsto_rpow_atTop hs1).comp tendsto_natCast_atTop_atTop).atTop_div_const hs1
    refine (Filter.Tendsto.pos_mul_atTop zero_lt_one (tendsto_sum_Ico_rpow_div hs)
      hpow_top).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_mul_cancel₀ _ (div_ne_zero (Real.rpow_pos_of_pos hm_pos _).ne' hs1.ne')
  have huv : Tendsto (fun k : ℕ ↦ u k / v k) atTop (𝓝 1) := by
    refine (tendsto_gamma_add_div_gamma_add_mul_rpow (1 - r) (1 + a)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hsub_eq : (1 - r) - (1 + a) = s := by dsimp only [a, s]; linarith [h.hpqr]
    simp only [u, v, hk, ↓reduceIte, hsub_eq, show (k : ℝ) + (1 - r) = (k : ℝ) + 1 - r by ring,
      show (k : ℝ) + (1 + a) = (k : ℝ) + 1 + a by ring]
    rw [div_div]
  have hsum_ratio : Tendsto (fun m : ℕ ↦
      (∑ k ∈ Finset.Ico 2 m, Real.Gamma ((k : ℝ) + 1 - r) / Real.Gamma ((k : ℝ) + 1 + a)) /
        (m : ℝ) ^ (s + 1)) atTop (𝓝 (1 / (s + 1))) := by
    have h1 := ((tendsto_weighted_sum_div hv_pos hv_div huv).mul
      (tendsto_sum_Ico_rpow_div hs)).div_const (s + 1)
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_v_pos : 0 < ∑ k ∈ Finset.Ico 1 m, v k :=
      Finset.sum_pos (fun k hk ↦ hv_pos k (Finset.mem_Ico.mp hk).1)
        ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hsplit : ∑ k ∈ Finset.Ico 1 m, u k =
        ∑ k ∈ Finset.Ico 2 m, Real.Gamma ((k : ℝ) + 1 - r) / Real.Gamma ((k : ℝ) + 1 + a) := by
      rw [← Finset.sum_Ico_consecutive _ (by decide : 1 ≤ 2) hm]
      simp only [Nat.Ico_succ_singleton, Finset.sum_singleton]
      have h1_zero : u 1 = 0 := by simp [u]
      rw [h1_zero, zero_add]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [u, (Finset.mem_Ico.mp hk).1]
    rw [hsplit]; dsimp only [v] at hsum_v_pos ⊢
    field_simp [hsum_v_pos.ne', hs1.ne', (Real.rpow_pos_of_pos hm_pos _).ne']
  have hconst_zero : Tendsto (fun m : ℕ ↦
      (∫ ω, partialSum X 2 ω ^ 2 ∂P) / (m : ℝ) ^ (s + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hs1).comp tendsto_natCast_atTop_atTop)
  have hprod := ((tendsto_gamma_add_div_gamma_mul_rpow a).div_const (Real.Gamma (2 + a))).mul
    (hconst_zero.add (hsum_ratio.const_mul ((1 - r) * Real.Gamma (2 + a) / Real.Gamma (1 - r))))
  have hlim_eq : 1 / Real.Gamma (2 + a) *
      (0 + (1 - r) * Real.Gamma (2 + a) / Real.Gamma (1 - r) * (1 / (s + 1))) =
      (p + q) / ((3 * q - p) * Real.Gamma (p + q)) := by
    rw [show s + 1 = 3 * q - p by dsimp only [s]; ring, ← hpq]
    field_simp [hG2a]; ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hma_pos : (0 : ℝ) < (m : ℝ) + a := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hrec := integral_partialSum_sq_div_gamma_from h hr1 (k₀ := 2) (by decide)
    (by simpa [a] using ha2) hm
  simp only [Nat.cast_ofNat, hG2, div_one] at hrec
  have hbm_ne : Real.Gamma ((m : ℝ) + a) / (Real.Gamma (m : ℝ) * Real.Gamma (2 + a)) ≠ 0 :=
    div_ne_zero (Real.Gamma_pos_of_pos hma_pos).ne'
      (mul_ne_zero (Real.Gamma_pos_of_pos hm_pos).ne' hG2a)
  have hdiv : ∫ ω, partialSum X m ω ^ 2 ∂P =
      (Real.Gamma ((m : ℝ) + a) / (Real.Gamma (m : ℝ) * Real.Gamma (2 + a))) *
        ((∫ ω, partialSum X 2 ω ^ 2 ∂P) +
          (1 - r) * Real.Gamma (2 + a) / Real.Gamma (1 - r) *
            ∑ k ∈ Finset.Ico 2 m, Real.Gamma ((k : ℝ) + 1 - r) / Real.Gamma ((k : ℝ) + 1 + a)) := by
    rw [← hrec, mul_div_cancel₀ _ hbm_ne]
  have hpow : (m : ℝ) ^ (1 - r) = (m : ℝ) ^ a * (m : ℝ) ^ (s + 1) := by
    rw [← Real.rpow_add hm_pos]; congr 1; dsimp only [a, s]; linarith [h.hpqr]
  rw [hdiv, hpow]
  field_simp [(Real.rpow_pos_of_pos hm_pos _).ne']

/-- Variance asymptotic in the subcritical regime (`p < 3 * q`, `q < 1`, `r < 1`). -/
theorem tendsto_variance_partialSum_div_rpow_subcrit [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P)
    (hsub : p < 3 * q) (hq1 : q < 1) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ Var[partialSum X m; P] / (m : ℝ) ^ (1 - r))
      atTop (𝓝 ((p + q) / ((3 * q - p) * Real.Gamma (p + q)))) := by
  have hdiff := (tendsto_integral_partialSum_sq_div_rpow_subcrit h hsub hq1 hr1).sub
    ((tendsto_integral_partialSum_div_rpow_subcrit h hsub hq1).pow 2)
  rw [zero_pow two_ne_zero, sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : ((m : ℝ) ^ ((1 - r) / 2)) ^ 2 = (m : ℝ) ^ (1 - r) := by
    rw [← Real.rpow_mul_natCast hm_pos.le]; congr 1; push_cast; ring
  rw [variance_eq_sub (h.memLp_partialSum m 2), div_pow, hpow, sub_div]; rfl

/-- Subcritical ERW mean normalization (`0 < p < 3 / 4`): `E[S_m] / √m → 0`. -/
theorem tendsto_integral_partialSum_div_sqrt_erw_subcrit [IsProbabilityMeasure P]
    (h : IsERWWithMemory p fullMem ℱ X P) (hp0 : 0 < p) (hp34 : p < 3 / 4) :
    Tendsto (fun m : ℕ ↦ (∫ ω, partialSum X m ω ∂P) / Real.sqrt (m : ℝ)) atTop (𝓝 0) := by
  have h1 := tendsto_integral_partialSum_div_rpow_subcrit h (by linarith) (by linarith)
  exact h1.congr fun m ↦ by rw [sub_zero, ← Real.sqrt_eq_rpow]

/-- Subcritical ERW variance asymptotic (`0 < p < 3 / 4`): `Var[S_m; P] / m → 1 / (3 - 4 * p)`. -/
theorem tendsto_variance_partialSum_div_erw_subcrit [IsProbabilityMeasure P]
    (h : IsERWWithMemory p fullMem ℱ X P) (hp0 : 0 < p) (hp34 : p < 3 / 4) :
    Tendsto (fun m : ℕ ↦ Var[partialSum X m; P] / (m : ℝ)) atTop (𝓝 (1 / (3 - 4 * p))) := by
  have h1 := tendsto_variance_partialSum_div_rpow_subcrit h (by linarith) (by linarith)
    (by norm_num)
  rw [show (p + (1 - p)) / ((3 * (1 - p) - p) * Real.Gamma (p + (1 - p))) = 1 / (3 - 4 * p) by
    rw [show p + (1 - p) = 1 by ring, Real.Gamma_one, mul_one]; ring_nf] at h1
  exact h1.congr fun m ↦ by simp only [sub_zero, Real.rpow_one]

/-- First-moment normalization in the critical regime (`p = 3 * q`):
`E[S_m] / √(m ^ (1 - r) * log m) → 0`. -/
theorem tendsto_integral_partialSum_div_crit [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hcrit : p = 3 * q) :
    Tendsto (fun m : ℕ ↦
        (∫ ω, partialSum X m ω ∂P) / Real.sqrt ((m : ℝ) ^ (1 - r) * Real.log (m : ℝ)))
      atTop (𝓝 0) := by
  have hq1 : q < 1 := by linarith [h.hpqr, h.hr]
  have hpq_diff : p - q = (1 - r) / 2 := by linarith [h.hpqr]
  have hnum : Tendsto (fun m : ℕ ↦ (∫ ω, partialSum X m ω ∂P) / (m : ℝ) ^ ((1 - r) / 2))
      atTop (𝓝 ((p - q) / Real.Gamma (1 + (p - q)))) := by
    have h1 := (tendsto_gamma_add_div_gamma_mul_rpow (p - q)).const_mul
      ((p - q) / Real.Gamma (1 + (p - q)))
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [integral_partialSum_fullMem h hq1 hm, hpq_diff]; ring
  have hden : Tendsto (fun m : ℕ ↦ Real.sqrt (Real.log (m : ℝ))) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) ((max b 0) ^ 2)
      exact ⟨N, fun n hn ↦ (le_max_left b 0).trans
        ((Real.le_sqrt (le_max_right b 0) (by positivity)).mpr (hN n hn))⟩
  refine (hnum.div_atTop hden).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt : Real.sqrt ((m : ℝ) ^ (1 - r)) = (m : ℝ) ^ ((1 - r) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]; congr 1; ring
  rw [Real.sqrt_mul (Real.rpow_nonneg hm_pos.le _), hsqrt, div_div]

/-- Second-moment asymptotic in the critical regime (`p = 3 * q`, `r < 1`):
`E[S_m^2] / (m ^ (1 - r) * log m) → (1 - r) / Γ(1 - r)`. -/
theorem tendsto_integral_partialSum_sq_div_crit [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hcrit : p = 3 * q) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦
        (∫ ω, partialSum X m ω ^ 2 ∂P) / ((m : ℝ) ^ (1 - r) * Real.log (m : ℝ)))
      atTop (𝓝 ((1 - r) / Real.Gamma (1 - r))) := by
  have ha_eq : 2 * (p - q) = 1 - r := by linarith [h.hpqr]
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG2a : Real.Gamma (2 + (1 - r)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  let u : ℕ → ℝ := fun k ↦ if 2 ≤ k then ((k : ℝ) + 1 - r)⁻¹ else 0
  let v : ℕ → ℝ := fun k ↦ ((k : ℝ))⁻¹
  have hv_pos : ∀ k, 1 ≤ k → 0 < v k := fun k hk ↦ inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hlog_top : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv_div : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ico 1 m, v k) atTop atTop := by
    refine (Filter.Tendsto.pos_mul_atTop zero_lt_one tendsto_sum_Ico_inv_div_log
      hlog_top).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    exact div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
  have huv : Tendsto (fun k : ℕ ↦ u k / v k) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 - r) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun k : ℕ ↦ (1 + (1 - r) / (k : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).inv₀ (by norm_num)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [u, v, hk, ↓reduceIte]
    field_simp [hk_pos.ne', (by linarith : (0 : ℝ) < (k : ℝ) + 1 - r).ne']; ring
  have hsum_log : Tendsto (fun m : ℕ ↦
      (∑ k ∈ Finset.Ico 2 m, Real.Gamma ((k : ℝ) + 1 - r) /
        Real.Gamma ((k : ℝ) + 1 + (1 - r))) / Real.log (m : ℝ)) atTop (𝓝 1) := by
    have h1 := (tendsto_weighted_sum_div hv_pos hv_div huv).mul tendsto_sum_Ico_inv_div_log
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hsum_v_pos : 0 < ∑ k ∈ Finset.Ico 1 m, v k :=
      Finset.sum_pos (fun k hk ↦ hv_pos k (Finset.mem_Ico.mp hk).1)
        ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hsplit : ∑ k ∈ Finset.Ico 1 m, u k =
        ∑ k ∈ Finset.Ico 2 m,
          Real.Gamma ((k : ℝ) + 1 - r) / Real.Gamma ((k : ℝ) + 1 + (1 - r)) := by
      rw [← Finset.sum_Ico_consecutive _ (by decide : 1 ≤ 2) hm]
      simp only [Nat.Ico_succ_singleton, Finset.sum_singleton]
      have h1_zero : u 1 = 0 := by simp [u]
      rw [h1_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkr_pos : (0 : ℝ) < (k : ℝ) + 1 - r := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      rw [show (k : ℝ) + 1 + (1 - r) = ((k : ℝ) + 1 - r) + 1 by ring,
        Real.Gamma_add_one hkr_pos.ne']
      simp only [u, hk2, ↓reduceIte]
      field_simp [hkr_pos.ne', (Real.Gamma_pos_of_pos hkr_pos).ne']
    rw [hsplit, div_mul_div_cancel₀ hsum_v_pos.ne']
  have hconst_zero : Tendsto (fun m : ℕ ↦ (∫ ω, partialSum X 2 ω ^ 2 ∂P) / Real.log (m : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog_top
  have hprod := ((tendsto_gamma_add_div_gamma_mul_rpow (1 - r)).div_const
      (Real.Gamma (2 + (1 - r)))).mul
    (hconst_zero.add
      (hsum_log.const_mul ((1 - r) * Real.Gamma (2 + (1 - r)) / Real.Gamma (1 - r))))
  rw [show 1 / Real.Gamma (2 + (1 - r)) *
      (0 + (1 - r) * Real.Gamma (2 + (1 - r)) / Real.Gamma (1 - r) * 1) =
      (1 - r) / Real.Gamma (1 - r) by field_simp [hG2a]; ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrec := integral_partialSum_sq_div_gamma_from h hr1 (k₀ := 2) (by decide)
    (by linarith [h.hpqr]) hm
  simp only [Nat.cast_ofNat, ha_eq, hG2, div_one] at hrec
  have hbm_ne : Real.Gamma ((m : ℝ) + (1 - r)) /
      (Real.Gamma (m : ℝ) * Real.Gamma (2 + (1 - r))) ≠ 0 :=
    div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (mul_ne_zero (Real.Gamma_pos_of_pos hm_pos).ne' hG2a)
  have hdiv : ∫ ω, partialSum X m ω ^ 2 ∂P =
      (Real.Gamma ((m : ℝ) + (1 - r)) / (Real.Gamma (m : ℝ) * Real.Gamma (2 + (1 - r)))) *
        ((∫ ω, partialSum X 2 ω ^ 2 ∂P) +
          (1 - r) * Real.Gamma (2 + (1 - r)) / Real.Gamma (1 - r) *
            ∑ k ∈ Finset.Ico 2 m,
              Real.Gamma ((k : ℝ) + 1 - r) / Real.Gamma ((k : ℝ) + 1 + (1 - r))) := by
    rw [← hrec, mul_div_cancel₀ _ hbm_ne]
  rw [hdiv]
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  field_simp [(Real.rpow_pos_of_pos hm_pos _).ne', hlog_pos.ne']

/-- Variance asymptotic in the critical regime (`p = 3 * q`, `r < 1`). -/
theorem tendsto_variance_partialSum_div_crit [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hcrit : p = 3 * q) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ Var[partialSum X m; P] / ((m : ℝ) ^ (1 - r) * Real.log (m : ℝ)))
      atTop (𝓝 ((1 - r) / Real.Gamma (1 - r))) := by
  have hdiff := (tendsto_integral_partialSum_sq_div_crit h hcrit hr1).sub
    ((tendsto_integral_partialSum_div_crit h hcrit).pow 2)
  rw [zero_pow two_ne_zero, sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  rw [variance_eq_sub (h.memLp_partialSum m 2), sub_div, div_pow,
    Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg hm_pos.le _) hlog_pos.le)]; rfl

/-- Critical ERW mean normalization (`p = 3 / 4`): `E[S_m] / √(m * log m) → 0`. -/
theorem tendsto_integral_partialSum_div_erw_crit [IsProbabilityMeasure P]
    (h : IsERWWithMemory (3 / 4) fullMem ℱ X P) :
    Tendsto (fun m : ℕ ↦ (∫ ω, partialSum X m ω ∂P) / Real.sqrt ((m : ℝ) * Real.log (m : ℝ)))
      atTop (𝓝 0) :=
  (tendsto_integral_partialSum_div_crit h (by norm_num)).congr fun m ↦ by
    simp only [sub_zero, Real.rpow_one]

/-- Critical ERW variance asymptotic (`p = 3 / 4`): `Var[S_m; P] / (m * log m) → 1`. -/
theorem tendsto_variance_partialSum_div_erw_crit [IsProbabilityMeasure P]
    (h : IsERWWithMemory (3 / 4) fullMem ℱ X P) :
    Tendsto (fun m : ℕ ↦ Var[partialSum X m; P] / ((m : ℝ) * Real.log (m : ℝ)))
      atTop (𝓝 1) := by
  have h1 := tendsto_variance_partialSum_div_crit h (by norm_num) (by norm_num)
  rw [sub_zero, Real.Gamma_one, div_one] at h1
  exact h1.congr fun m ↦ by simp only [Real.rpow_one]

/-- Exact closed form for `E[S_m^2]` in the supercritical regime (`3 * q < p`, `r < 1`). -/
private lemma integral_partialSum_sq_supercrit_closed [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hsup : 3 * q < p) (hr1 : r < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    let a := 2 * (p - q)
    (∫ ω, partialSum X m ω ^ 2 ∂P) /
        (Real.Gamma ((m : ℝ) + a) / (Real.Gamma (m : ℝ) * Real.Gamma (1 + a))) =
      (p + q) * a / (p - 3 * q) -
        ((p + q) * Real.Gamma (1 + a) / ((p - 3 * q) * Real.Gamma (1 - r))) *
          (Real.Gamma ((m : ℝ) + 1 - r) / Real.Gamma ((m : ℝ) + a)) := by
  intro a
  have hpq : p + q = 1 - r := by linarith [h.hpqr]
  have ha_pos : 0 < a := by dsimp only [a]; linarith [h.hpqr, h.hq]
  have hG1a : Real.Gamma (1 + a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG1r : Real.Gamma (1 - r) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hp3q : 0 < p - 3 * q := by linarith
  have hrec := integral_partialSum_sq_div_gamma_from h hr1 (k₀ := 1) le_rfl
    (by linarith [h.hpqr, h.hq]) hm
  simp only [Nat.cast_one, Real.Gamma_one, div_one, partialSum_one, h.integral_sq_zero, hpq] at hrec
  have htele := sum_Ico_gamma_div_gamma_eq (a := 1 - r) (b := a)
    (by linarith) (by dsimp only [a]; linarith [h.hpqr]) hm
  have hsum_eq : ∑ k ∈ Finset.Ico 1 m, Real.Gamma ((k : ℝ) + 1 - r) /
      Real.Gamma ((k : ℝ) + 1 + a) =
      ∑ k ∈ Finset.Ico 1 m, Real.Gamma ((k : ℝ) + (1 - r)) / Real.Gamma ((k : ℝ) + 1 + a) :=
    Finset.sum_congr rfl fun k _ ↦ by ring_nf
  have hrec' : (∫ ω, partialSum X m ω ^ 2 ∂P) /
      (Real.Gamma ((m : ℝ) + a) / (Real.Gamma (m : ℝ) * Real.Gamma (1 + a))) =
      (1 - r) + ((1 - r) * Real.Gamma (1 + a) / Real.Gamma (1 - r)) *
        ∑ k ∈ Finset.Ico 1 m, Real.Gamma ((k : ℝ) + 1 - r) / Real.Gamma ((k : ℝ) + 1 + a) := hrec
  rw [hsum_eq, htele, show Real.Gamma (1 + (1 - r)) = (1 - r) * Real.Gamma (1 - r) by
    rw [add_comm, Real.Gamma_add_one (by linarith : (1 - r) ≠ 0)],
    show a - (1 - r) = p - 3 * q by dsimp only [a]; linarith [h.hpqr],
    show (m : ℝ) + (1 - r) = (m : ℝ) + 1 - r by ring] at hrec'
  rw [hrec']
  have h1r : 1 - r = p + q := hpq.symm
  field_simp [hp3q.ne', hG1a, hG1r]
  dsimp only [a]; rw [h1r]; ring

/-- First-moment asymptotic in the supercritical regime (`3 * q < p`):
`E[S_m] / m ^ (p - q) → (p - q) / Γ(1 + (p - q))`. -/
theorem tendsto_integral_partialSum_div_supercrit [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hsup : 3 * q < p) :
    Tendsto (fun m : ℕ ↦ (∫ ω, partialSum X m ω ∂P) / (m : ℝ) ^ (p - q))
      atTop (𝓝 ((p - q) / Real.Gamma (1 + (p - q)))) := by
  have hq1 : q < 1 := by linarith [h.hpqr, h.hr]
  have h1 := (tendsto_gamma_add_div_gamma_mul_rpow (p - q)).const_mul
    ((p - q) / Real.Gamma (1 + (p - q)))
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [integral_partialSum_fullMem h hq1 hm]; ring

/-- Second-moment asymptotic in the supercritical regime (`3 * q < p`, `r < 1`):
`E[S_m^2] / m ^ (2 * (p - q)) → (p + q) / ((p - 3 * q) * Γ(2 * (p - q)))`. -/
theorem tendsto_integral_partialSum_sq_div_supercrit [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hsup : 3 * q < p) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ (∫ ω, partialSum X m ω ^ 2 ∂P) / (m : ℝ) ^ (2 * (p - q)))
      atTop (𝓝 ((p + q) / ((p - 3 * q) * Real.Gamma (2 * (p - q))))) := by
  let a : ℝ := 2 * (p - q)
  have ha_pos : 0 < a := by dsimp only [a]; linarith [h.hpqr, h.hq]
  have hG1a : Real.Gamma (1 + a) = a * Real.Gamma a := by
    rw [add_comm, Real.Gamma_add_one ha_pos.ne']
  have htail : Tendsto (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + 1 - r) / Real.Gamma ((m : ℝ) + a))
      atTop (𝓝 0) := by
    have hexp : 0 < a - (1 - r) := by dsimp only [a]; linarith [h.hpqr]
    have hpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ ((1 - r) - a)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
        |>.congr fun m ↦ by dsimp only [Function.comp_apply]; congr 1; ring
    have h1 : Tendsto (fun m : ℕ ↦ (Real.Gamma ((m : ℝ) + (1 - r)) /
        (Real.Gamma ((m : ℝ) + a) * (m : ℝ) ^ ((1 - r) - a))) * (m : ℝ) ^ ((1 - r) - a))
        atTop (𝓝 0) := by
      simpa using (tendsto_gamma_add_div_gamma_add_mul_rpow (1 - r) a).mul hpow
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show (m : ℝ) + (1 - r) = (m : ℝ) + 1 - r by ring]
    field_simp [(Real.rpow_pos_of_pos hm_pos _).ne']
  have hinner := (tendsto_const_nhds (x := (p + q) * a / (p - 3 * q))).sub
    (htail.const_mul ((p + q) * Real.Gamma (1 + a) / ((p - 3 * q) * Real.Gamma (1 - r))))
  rw [mul_zero, sub_zero] at hinner
  have hprod := ((tendsto_gamma_add_div_gamma_mul_rpow a).div_const (Real.Gamma (1 + a))).mul hinner
  rw [show 1 / Real.Gamma (1 + a) * ((p + q) * a / (p - 3 * q)) =
      (p + q) / ((p - 3 * q) * Real.Gamma a) by rw [hG1a]; field_simp [ha_pos.ne']] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcl := integral_partialSum_sq_supercrit_closed h hsup hr1 hm
  dsimp only at hcl
  have hbm_ne : Real.Gamma ((m : ℝ) + a) / (Real.Gamma (m : ℝ) * Real.Gamma (1 + a)) ≠ 0 :=
    div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (mul_ne_zero (Real.Gamma_pos_of_pos hm_pos).ne' (Real.Gamma_pos_of_pos (by linarith)).ne')
  have hdiv : ∫ ω, partialSum X m ω ^ 2 ∂P =
      (Real.Gamma ((m : ℝ) + a) / (Real.Gamma (m : ℝ) * Real.Gamma (1 + a))) *
        ((p + q) * a / (p - 3 * q) -
          (p + q) * Real.Gamma (1 + a) / ((p - 3 * q) * Real.Gamma (1 - r)) *
            (Real.Gamma ((m : ℝ) + 1 - r) / Real.Gamma ((m : ℝ) + a))) := by
    rw [← hcl, mul_div_cancel₀ _ hbm_ne]
  rw [hdiv]; dsimp only [a]
  field_simp [(Real.rpow_pos_of_pos hm_pos _).ne']

/-- Variance asymptotic in the supercritical regime (`3 * q < p`, `r < 1`). -/
theorem tendsto_variance_partialSum_div_supercrit [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hsup : 3 * q < p) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ Var[partialSum X m; P] / (m : ℝ) ^ (2 * (p - q)))
      atTop (𝓝 ((p + q) / ((p - 3 * q) * Real.Gamma (2 * (p - q))) -
        (p - q) ^ 2 / Real.Gamma (1 + (p - q)) ^ 2)) := by
  have h1 := tendsto_integral_partialSum_sq_div_supercrit h hsup hr1
  have h2 := (tendsto_integral_partialSum_div_supercrit h hsup).pow 2
  rw [div_pow] at h2
  refine (h1.sub h2).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : ((m : ℝ) ^ (p - q)) ^ 2 = (m : ℝ) ^ (2 * (p - q)) := by
    rw [← Real.rpow_mul_natCast hm_pos.le]; congr 1; push_cast; ring
  rw [variance_eq_sub (h.memLp_partialSum m 2), sub_div, div_pow, hpow]; rfl

/-- Supercritical ERW mean asymptotic (`3 / 4 < p`). -/
theorem tendsto_integral_partialSum_div_erw_supercrit [IsProbabilityMeasure P]
    (h : IsERWWithMemory p fullMem ℱ X P) (hp34 : 3 / 4 < p) :
    Tendsto (fun m : ℕ ↦ ∫ ω, partialSum X m ω / (m : ℝ) ^ (2 * p - 1) ∂P)
      atTop (𝓝 ((2 * p - 1) / Real.Gamma (2 * p))) := by
  have h1 := tendsto_integral_partialSum_div_supercrit h (by linarith)
  rw [show 1 + (p - (1 - p)) = 2 * p by ring, show p - (1 - p) = 2 * p - 1 by ring] at h1
  exact h1.congr fun m ↦ (integral_div _ _).symm

/-- Supercritical ERW variance asymptotic (`3 / 4 < p`). -/
theorem tendsto_variance_partialSum_div_erw_supercrit [IsProbabilityMeasure P]
    (h : IsERWWithMemory p fullMem ℱ X P) (hp34 : 3 / 4 < p) :
    Tendsto (fun m : ℕ ↦ Var[fun ω ↦ partialSum X m ω / (m : ℝ) ^ (2 * p - 1); P])
      atTop (𝓝 (1 / ((4 * p - 3) * Real.Gamma (2 * (2 * p - 1))) -
        (2 * p - 1) ^ 2 / Real.Gamma (2 * p) ^ 2)) := by
  have h1 := tendsto_variance_partialSum_div_supercrit h (by linarith) (by norm_num)
  rw [show p + (1 - p) = 1 by ring, show p - 3 * (1 - p) = 4 * p - 3 by ring,
    show 1 + (p - (1 - p)) = 2 * p by ring, show p - (1 - p) = 2 * p - 1 by ring] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvar : Var[fun ω ↦ partialSum X m ω / (m : ℝ) ^ (2 * p - 1); P] =
      Var[partialSum X m; P] * (((m : ℝ) ^ (2 * p - 1))⁻¹) ^ 2 := by
    simpa only [div_eq_mul_inv] using
      variance_mul_const (((m : ℝ) ^ (2 * p - 1))⁻¹) (partialSum X m) P
  rw [hvar, inv_pow, ← div_eq_mul_inv, ← Real.rpow_mul_natCast hm_pos.le]
  congr 2; push_cast; ring

end SecondMoments

end Papers.arxiv_2110_13497
