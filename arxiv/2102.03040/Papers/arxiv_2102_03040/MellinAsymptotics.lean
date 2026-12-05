module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalia Popescu, Philippe Jacquet, Bernard
   Mans, "Connecting flying backhauls of UAVs to enhance vehicular networks with fixed 5G NR
   infrastructure", arXiv:2102.03040 (v1), https://arxiv.org/abs/2102.03040. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.MellinTransform

/-!
# Harmonic Isolation Sums, Mellin Transforms, and Log-Periodic Asymptotics

Analytic estimates for the hyperfractal isolation harmonic sum
`f(y) = ∑' H : ℕ, p * (1 - p) ^ H * Real.exp (-p' * ((1 - p') / 2) ^ H * y)`
(`Section 3.1`, Eq. `\label{bound1}`, line 566, and `Appendix`, lines 1186–1190 of
`arXiv:2102.03040v1`):

1. **Exact Mellin transform**: on the vertical strip `0 < Re s < δ` where
   `δ = log(1 / (1 - p)) / log(2 / (1 - p'))`,
   `mellin f s = (p * (p')^(-s) / (1 - (1 - p) * ((1 - p') / 2)^(-s))) * Γ(s)`.
2. **Two-sided dyadic scaling bounds**: explicit positive constants `0 < c₁ ≤ c₂` such that
   `c₁ * y ^ (-δ) ≤ f(y) ≤ c₂ * y ^ (-δ)` for all `y ≥ 1`, establishing `f =O[atTop] (· ^ (-δ))`,
   `f =Θ[atTop] (· ^ (-δ))`, and `f(y) → 0`.
3. **Log-periodic Mellin asymptotic**: `y ^ δ * f(y) - Φ(log y) =O[atTop] (· ^ (-1))` where
   `Φ` is the `log(2 / (1 - p'))`-periodic Mellin residue series.

## Main declarations

- `Papers.«arxiv-2102.03040».harmonicIsolationSum`,
  `Papers.«arxiv-2102.03040».isolationExponent`.
- `Papers.«arxiv-2102.03040».mellin_harmonicIsolationSum`.
- `Papers.«arxiv-2102.03040».exists_dyadic_bounds_harmonicIsolationSum`,
  `Papers.«arxiv-2102.03040».isBigO_harmonicIsolationSum`,
  `Papers.«arxiv-2102.03040».isTheta_harmonicIsolationSum`,
  `Papers.«arxiv-2102.03040».tendsto_harmonicIsolationSum_zero`.
- `Papers.«arxiv-2102.03040».periodicMellinProfile`,
  `Papers.«arxiv-2102.03040».periodicMellinProfile_add_period`,
  `Papers.«arxiv-2102.03040».isBigO_rpow_mul_harmonicIsolationSum_sub_periodicMellinProfile`.

## Source correspondence

- `Section 3.1` (`lines 564–568`, Eq. `\label{bound1}`): `harmonicIsolationSum`,
  `isolationExponent`, `exists_dyadic_bounds_harmonicIsolationSum`,
  `isBigO_harmonicIsolationSum`, `isTheta_harmonicIsolationSum`.
- `Appendix` (`lines 1186–1190`): `mellin_harmonicIsolationSum`, `periodicMellinProfile`,
  `periodicMellinProfile_add_period`,
  `isBigO_rpow_mul_harmonicIsolationSum_sub_periodicMellinProfile`.

## Formalization notes

- In `Section 3.1` (Eq. `\label{bound1}`) and the `Appendix` (`lines 1186–1190`), the complex
  poles `δ + 2 i k π / log((1 - p') / 2)` (`k ≠ 0`) on the line `Re s = δ` produce a non-constant
  log-periodic oscillation `Φ(log y)` rather than `1 + o(1)` convergence to a constant; we prove
  both the sharp `Θ(y ^ (-δ))` bounds and the exact `Φ(log y) + O(y ^ (-1))` periodic expansion
  here, and give an explicit counterexample to `1 + o(1)` in `Papers.«arxiv-2102.03040».Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2102_03040

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

/-! ### 1. Harmonic isolation sum and exponent -/

section HarmonicSumDefs

/-- Hyperfractal isolation harmonic sum
`f(y) = ∑' H : ℕ, p * (1 - p) ^ H * Real.exp (-p' * ((1 - p') / 2) ^ H * y)`. -/
noncomputable def harmonicIsolationSum (p p' y : ℝ) : ℝ :=
  ∑' H : ℕ, p * (1 - p) ^ H * Real.exp (-p' * ((1 - p') / 2) ^ H * y)

/-- Function-level unfolding equation for `harmonicIsolationSum`. -/
theorem harmonicIsolationSum_def :
    harmonicIsolationSum = fun p p' y : ℝ ↦
      ∑' H : ℕ, p * (1 - p) ^ H * Real.exp (-p' * ((1 - p') / 2) ^ H * y) := rfl

/-- Pointwise evaluation of `harmonicIsolationSum`. -/
@[simp, grind =]
theorem harmonicIsolationSum_apply (p p' y : ℝ) :
    harmonicIsolationSum p p' y =
      ∑' H : ℕ, p * (1 - p) ^ H * Real.exp (-p' * ((1 - p') / 2) ^ H * y) := rfl

/-- Decay exponent `δ = log(1 / (1 - p)) / log(2 / (1 - p'))`. -/
noncomputable def isolationExponent (p p' : ℝ) : ℝ :=
  Real.log (1 / (1 - p)) / Real.log (2 / (1 - p'))

/-- Function-level unfolding equation for `isolationExponent`. -/
theorem isolationExponent_def :
    isolationExponent = fun p p' : ℝ ↦ Real.log (1 / (1 - p)) / Real.log (2 / (1 - p')) := rfl

/-- Pointwise evaluation of `isolationExponent`. -/
@[simp, grind =]
theorem isolationExponent_apply (p p' : ℝ) :
    isolationExponent p p' = Real.log (1 / (1 - p)) / Real.log (2 / (1 - p')) := rfl

/-- Positivity of `isolationExponent p p'` for `0 < p < 1` and `0 ≤ p' < 1`. -/
theorem isolationExponent_pos {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (_hp'0 : 0 ≤ p') (hp'1 : p' < 1) :
    0 < isolationExponent p p' := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'1
  have hnum : 0 < Real.log (1 / (1 - p)) := Real.log_pos (by rw [one_lt_div hq]; linarith)
  have hden : 0 < Real.log (2 / (1 - p')) := Real.log_pos (by rw [one_lt_div hq']; linarith)
  exact div_pos hnum hden

/-- Identity `((1 - p') / 2) ^ isolationExponent p p' = 1 - p` for `p < 1` and `0 ≤ p' < 1`. -/
theorem one_sub_div_two_rpow_isolationExponent {p p' : ℝ}
    (hp1 : p < 1) (_hp'0 : 0 ≤ p') (hp'1 : p' < 1) :
    ((1 - p') / 2) ^ isolationExponent p p' = 1 - p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'1
  have hr : 0 < (1 - p') / 2 := by positivity
  have hden : Real.log (2 / (1 - p')) ≠ 0 :=
    (Real.log_pos (by rw [one_lt_div hq']; linarith)).ne'
  rw [isolationExponent_apply, Real.rpow_def_of_pos hr,
    ← inv_div (2 : ℝ) (1 - p'), Real.log_inv, neg_mul,
    ← mul_div_assoc, mul_comm (Real.log (2 / (1 - p'))), mul_div_cancel_right₀ _ hden,
    Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-- Summability of `harmonicIsolationSum p p' y` for `0 ≤ p < 1`, `0 ≤ p' ≤ 1`, and `0 ≤ y`. -/
theorem summable_harmonicIsolationSum {p p' y : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (hy : 0 ≤ y) :
    Summable fun H : ℕ ↦ p * (1 - p) ^ H * Real.exp (-p' * ((1 - p') / 2) ^ H * y) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [summable_zero]
  · have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
    have hq1 : 1 - p < 1 := sub_lt_self 1 hp_pos
    refine Summable.of_nonneg_of_le (fun H ↦ by positivity) (fun H ↦ ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left p)
    have hexp_le : Real.exp (-p' * ((1 - p') / 2) ^ H * y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h1 : 0 ≤ p' * ((1 - p') / 2) ^ H * y := by positivity
      linarith
    exact mul_le_of_le_one_right (by positivity) hexp_le

/-- Nonnegativity of `harmonicIsolationSum p p' y`. -/
theorem harmonicIsolationSum_nonneg {p p' y : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) : 0 ≤ harmonicIsolationSum p p' y := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  exact tsum_nonneg fun _ ↦ by positivity

/-- Antitonicity of `harmonicIsolationSum p p' y` in `y ≥ 0`. -/
theorem harmonicIsolationSum_antitone {p p' : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    AntitoneOn (harmonicIsolationSum p p') (Ici 0) := by
  intro y₁ hy₁ y₂ _ hy12
  have hy2_nonneg : 0 ≤ y₂ := le_trans hy₁ hy12
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hq' : 0 ≤ 1 - p' := sub_nonneg.mpr hp'1
  refine (summable_harmonicIsolationSum hp0 hp1 hp'0 hp'1 hy2_nonneg).tsum_le_tsum
    (fun H ↦ ?_) (summable_harmonicIsolationSum hp0 hp1 hp'0 hp'1 hy₁)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    have h1 : 0 ≤ p' * ((1 - p') / 2) ^ H := by positivity
    nlinarith)) (by positivity)

end HarmonicSumDefs

/-! ### 2. Exact Mellin transform on the fundamental strip -/

section MellinTransformEval

/-- Exact Mellin transform of `harmonicIsolationSum p p'` on `0 < Re s < isolationExponent p p'`. -/
theorem mellin_harmonicIsolationSum {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < isolationExponent p p') :
    mellin (fun y : ℝ ↦ (harmonicIsolationSum p p' y : ℂ)) s =
      ((p : ℂ) * (p' : ℂ) ^ (-s) /
        (1 - (1 - (p : ℂ)) * (((1 - p') / 2 : ℝ) : ℂ) ^ (-s))) * Complex.Gamma s := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hq'_pos : 0 < 1 - p' := sub_pos.mpr hp'1
  let lam : ℕ → ℂ := fun H ↦ ((p * (1 - p) ^ H : ℝ) : ℂ)
  let mu : ℕ → ℝ := fun H ↦ p' * ((1 - p') / 2) ^ H
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-t)
  have hmu_pos : ∀ H : ℕ, 0 < mu H := fun H ↦ by dsimp [mu]; positivity
  have hmu : ∀ H : ℕ, lam H = 0 ∨ 0 < mu H := fun H ↦ Or.inr (hmu_pos H)
  have hg : MellinConvergent g s := by
    simpa [g, Complex.ofReal_neg] using TauCeti.mellinConvergent_exp_neg_mul one_pos hs0
  let ratio : ℝ := (1 - p) * ((1 - p') / 2) ^ (-s.re)
  have hratio_nonneg : 0 ≤ ratio := by dsimp [ratio]; positivity
  have hratio_lt : ratio < 1 := by
    have hr_pos : 0 < (1 - p') / 2 := by positivity
    have hratio_pos : 0 < ratio := by dsimp [ratio]; positivity
    rw [← Real.log_lt_log_iff hratio_pos zero_lt_one, Real.log_one]
    dsimp [ratio]
    rw [Real.log_mul hq_pos.ne' (Real.rpow_pos_of_pos hr_pos _).ne',
      Real.log_rpow hr_pos, ← inv_div (2 : ℝ) (1 - p'), Real.log_inv,
      ← inv_inv (1 - p), Real.log_inv]
    have hden : 0 < Real.log (2 / (1 - p')) :=
      Real.log_pos (by rw [one_lt_div hq'_pos]; linarith)
    rw [isolationExponent_apply, lt_div_iff₀ hden] at hs1
    simp only [one_div] at hs1
    linarith
  have hsum : Summable fun H : ℕ ↦ ‖lam H‖ * mu H ^ (-s.re) := by
    have heq : (fun H : ℕ ↦ ‖lam H‖ * mu H ^ (-s.re)) =
        fun H : ℕ ↦ (p * p' ^ (-s.re)) * ratio ^ H := by
      ext H
      dsimp [lam, mu, ratio]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.mul_rpow hp'0.le (by positivity), ← Real.rpow_natCast ((1 - p') / 2) H,
        ← Real.rpow_mul (by positivity), mul_comm (H : ℝ) (-s.re),
        Real.rpow_mul (by positivity), Real.rpow_natCast, mul_pow]
      ring
    rw [heq]
    exact (summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left _
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun H : ℕ ↦ lam H • g (mu H * t))
      ((harmonicIsolationSum p p' t : ℝ) : ℂ) := by
    intro t ht
    have hs_real := (summable_harmonicIsolationSum hp0.le hp1 hp'0.le hp'1.le ht.le).hasSum
    have hs_comp := (Complex.continuous_ofReal.continuousAt.tendsto.comp hs_real)
    refine hs_comp.congr fun S ↦ ?_
    change Complex.ofReal (∑ H ∈ S, p * (1 - p) ^ H * Real.exp (-p' * ((1 - p') / 2) ^ H * t)) =
      ∑ H ∈ S, lam H • g (mu H * t)
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    dsimp [lam, mu, g, smul_eq_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring_nf
  have hmain := mellin_eq_tsum_smul_mellin_of_hasSum_smul_comp_mul hmu hg hsum hF
  have hg_val : mellin g s = Complex.Gamma s := by
    rw [mellin, Complex.Gamma_eq_integral hs0]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [g, smul_eq_mul, mul_comm]
  rw [hmain, hg_val, smul_eq_mul]
  congr 1
  have hterm : (fun H : ℕ ↦ lam H * (mu H : ℂ) ^ (-s)) =
      fun H : ℕ ↦ ((p : ℂ) * (p' : ℂ) ^ (-s)) *
        ((1 - (p : ℂ)) * (((1 - p') / 2 : ℝ) : ℂ) ^ (-s)) ^ H := by
    ext H
    change ((p * (1 - p) ^ H : ℝ) : ℂ) * ((p' * ((1 - p') / 2) ^ H : ℝ) : ℂ) ^ (-s) = _
    rw [Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hp'0.le (by positivity), Complex.ofReal_pow]
    have hcpow : (((((1 - p') / 2) ^ H : ℝ) : ℂ)) ^ (-s) =
        ((((1 - p') / 2 : ℝ) : ℂ) ^ (-s)) ^ H := by
      have hr : 0 < (1 - p') / 2 := by positivity
      have hc1 : (((((1 - p') / 2) ^ H : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      have hc2 : (((1 - p') / 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hr.ne'
      rw [Complex.cpow_def_of_ne_zero hc1, Complex.cpow_def_of_ne_zero hc2,
        ← Complex.exp_nat_mul, ← Complex.ofReal_log (by positivity),
        ← Complex.ofReal_log hr.le, Real.log_pow]
      congr 1
      push_cast
      ring
    rw [hcpow, mul_pow]
    push_cast
    ring
  rw [hterm, tsum_mul_left]
  have hgeom : ‖(1 - (p : ℂ)) * (((1 - p') / 2 : ℝ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, show (1 - (p : ℂ)) = ((1 - p : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hp1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
    exact hratio_lt
  rw [tsum_geometric_of_norm_lt_one hgeom, ← div_eq_mul_inv]

end MellinTransformEval

/-! ### 3. Two-sided dyadic scaling bounds -/

section DyadicBounds

private lemma dyadic_window_index {r y : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hy : 1 ≤ y) :
    ∃ H0 : ℕ, r ^ (H0 + 1) < 1 / y ∧ 1 / y ≤ r ^ H0 := by
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  have hlogy : Real.log (1 / y) ≤ 0 := Real.log_nonpos (by positivity) (div_le_self zero_le_one hy)
  have hratio_nonneg : 0 ≤ Real.log (1 / y) / Real.log r := div_nonneg_of_nonpos hlogy hlogr.le
  let H0 : ℕ := Nat.floor (Real.log (1 / y) / Real.log r)
  refine ⟨H0, ?_, ?_⟩
  · have hlt : Real.log (1 / y) / Real.log r < (H0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlog_lt : ((H0 + 1 : ℕ) : ℝ) * Real.log r < Real.log (1 / y) := by
      push_cast
      exact (div_lt_iff_of_neg hlogr).mp hlt
    rw [← Real.log_rpow hr0, Real.rpow_natCast] at hlog_lt
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
  · have hle : (H0 : ℝ) ≤ Real.log (1 / y) / Real.log r := Nat.floor_le hratio_nonneg
    have hlog_le : Real.log (1 / y) ≤ (H0 : ℝ) * Real.log r := (le_div_iff_of_neg hlogr).mp hle
    rw [← Real.log_rpow hr0, Real.rpow_natCast] at hlog_le
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le

private lemma exp_neg_mul_le_factorial_div {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-x) ≤ (k.factorial : ℝ) / x ^ k := by
  have h1 := Real.pow_div_factorial_le_exp x hx.le k
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

private lemma rpow_mul_exp_neg_le {p' γ : ℝ} (hp' : 0 < p') (hγ : 0 ≤ γ) {u : ℝ} (hu : 0 < u) :
    u ^ γ * Real.exp (-p' * u) ≤ 1 + ((Nat.ceil γ).factorial : ℝ) / p' ^ Nat.ceil γ := by
  rcases le_total u 1 with hu1 | hu1
  · have h1 : u ^ γ ≤ 1 := Real.rpow_le_one hu.le hu1 hγ
    have h2 : Real.exp (-p' * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h3 : 0 ≤ ((Nat.ceil γ).factorial : ℝ) / p' ^ Nat.ceil γ := by positivity
    have hmul : u ^ γ * Real.exp (-p' * u) ≤ 1 * 1 :=
      mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    linarith
  · let m : ℕ := Nat.ceil γ
    have hm : γ ≤ (m : ℝ) := Nat.le_ceil γ
    have hpow : u ^ γ ≤ u ^ m := by
      rw [← Real.rpow_natCast u m]
      exact Real.rpow_le_rpow_of_exponent_le hu1 hm
    have hexp : Real.exp (-(p' * u)) ≤ (m.factorial : ℝ) / (p' * u) ^ m :=
      exp_neg_mul_le_factorial_div (by positivity : 0 < p' * u) m
    have hum : u ^ m * Real.exp (-p' * u) ≤ (m.factorial : ℝ) / p' ^ m := by
      calc u ^ m * Real.exp (-p' * u)
          = u ^ m * Real.exp (-(p' * u)) := by ring_nf
        _ ≤ u ^ m * ((m.factorial : ℝ) / (p' * u) ^ m) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (m.factorial : ℝ) / p' ^ m := by
            rw [mul_pow]
            field_simp
    have hmul : u ^ γ * Real.exp (-p' * u) ≤ u ^ m * Real.exp (-p' * u) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    linarith

/-- Two-sided dyadic scaling bounds for `harmonicIsolationSum p p' y` on `y ≥ 1`:
there exist `0 < c₁ ≤ c₂` such that
`c₁ * y ^ (-δ) ≤ harmonicIsolationSum p p' y ≤ c₂ * y ^ (-δ)` for all `y ≥ 1`. -/
theorem exists_dyadic_bounds_harmonicIsolationSum {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ y : ℝ, 1 ≤ y →
        c₁ * y ^ (-isolationExponent p p') ≤ harmonicIsolationSum p p' y ∧
          harmonicIsolationSum p p' y ≤ c₂ * y ^ (-isolationExponent p p') := by
  have hq'_pos : 0 < 1 - p' := sub_pos.mpr hp'1
  let q : ℝ := 1 - p
  let r : ℝ := (1 - p') / 2
  let δ : ℝ := isolationExponent p p'
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hq1 : q < 1 := sub_lt_self 1 hp0
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hδ0 : 0 < δ := isolationExponent_pos hp0 hp1 hp'0.le hp'1
  have hrδ : r ^ δ = q := one_sub_div_two_rpow_isolationExponent hp1 hp'0.le hp'1
  let m : ℕ := Nat.ceil (δ + 1)
  let M1 : ℝ := 1 + (m.factorial : ℝ) / p' ^ m
  have hM1_pos : 0 < M1 := by dsimp [M1]; positivity
  let c₁ : ℝ := p * Real.exp (-p' / r)
  let c₂ : ℝ := max c₁ (1 + p * M1 / (1 - r))
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨c₁, c₂, hc₁_pos, le_max_left _ _, fun y hy ↦ ?_⟩
  obtain ⟨H0, hH0_lt, hH0_ge⟩ := dyadic_window_index hr0 hr1 hy
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hq_eq : ∀ H : ℕ, q ^ H = (r ^ H) ^ δ := fun H ↦ by
    rw [← hrδ, ← Real.rpow_natCast r H, ← Real.rpow_mul hr0.le, mul_comm,
      Real.rpow_mul hr0.le, Real.rpow_natCast]
  have hsum := summable_harmonicIsolationSum hp0.le hp1 hp'0.le hp'1.le hy_pos.le
  refine ⟨?_, ?_⟩
  · have hterm := hsum.le_tsum H0 (fun H _ ↦ by positivity)
    have hrH0_lt : r ^ H0 * y < 1 / r := by
      have h1 : r ^ H0 * r < 1 / y := by simpa [pow_succ] using hH0_lt
      rw [lt_div_iff₀ hr0]
      rw [lt_div_iff₀ hy_pos] at h1
      linarith
    have hexp_ge : Real.exp (-p' / r) ≤ Real.exp (-p' * r ^ H0 * y) := by
      rw [Real.exp_le_exp]
      have h1 : p' * (r ^ H0 * y) < p' * (1 / r) := mul_lt_mul_of_pos_left hrH0_lt hp'0
      rw [mul_one_div] at h1
      have h2 : -p' * r ^ H0 * y = -(p' * (r ^ H0 * y)) := by ring
      have h3 : -p' / r = -(p' / r) := by ring
      linarith
    have hpow_ge : y ^ (-δ) ≤ q ^ H0 := by
      rw [hq_eq H0, Real.rpow_neg hy_pos.le, ← Real.inv_rpow hy_pos.le]
      exact Real.rpow_le_rpow (by positivity) (by simpa [one_div] using hH0_ge) hδ0.le
    calc c₁ * y ^ (-δ) = p * y ^ (-δ) * Real.exp (-p' / r) := by dsimp [c₁]; ring
      _ ≤ p * q ^ H0 * Real.exp (-p' * r ^ H0 * y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge hp0.le) hexp_ge
          (Real.exp_pos _).le (by positivity)
      _ ≤ harmonicIsolationSum p p' y := hterm
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right c₁ _) (by positivity))
    let term : ℕ → ℝ := fun H ↦ p * q ^ H * Real.exp (-p' * r ^ H * y)
    have hsplit : ∑' H : ℕ, term H =
        (∑ H ∈ Finset.range (H0 + 1), term H) + ∑' H : ℕ, term (H + (H0 + 1)) :=
      (hsum.sum_add_tsum_nat_add (H0 + 1)).symm
    have hhead : ∑ H ∈ Finset.range (H0 + 1), term H ≤ (p * M1 / (1 - r)) * y ^ (-δ) := by
      have hterm_le : ∀ H ∈ Finset.range (H0 + 1), term H ≤ p * M1 * y ^ (-δ) * r ^ (H0 - H) := by
        intro H hH
        have hHH0 : H ≤ H0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hH)
        let u : ℝ := r ^ H * y
        have hu_pos : 0 < u := by dsimp [u]; positivity
        have hu_bound : u ^ (δ + 1) * Real.exp (-p' * u) ≤ M1 :=
          rpow_mul_exp_neg_le hp'0 (by positivity) hu_pos
        have hu_delta : u ^ δ * Real.exp (-p' * u) ≤ M1 / u := by
          rw [Real.rpow_add hu_pos, Real.rpow_one] at hu_bound
          rw [le_div_iff₀ hu_pos]
          linarith
        have h1_le : 1 ≤ r ^ H0 * y := by
          rw [one_div, inv_le_iff_one_le_mul₀ hy_pos] at hH0_ge
          exact hH0_ge
        have hr_split : r ^ H0 = r ^ H * r ^ (H0 - H) := by
          rw [← pow_add]
          congr 1
          omega
        have hinv_u : 1 / u ≤ r ^ (H0 - H) := by
          dsimp [u]
          rw [div_le_iff₀ (by positivity)]
          calc (1 : ℝ) ≤ r ^ H0 * y := h1_le
            _ = (r ^ H * r ^ (H0 - H)) * y := by rw [hr_split]
            _ = r ^ (H0 - H) * (r ^ H * y) := by ring
        have hq_rewrite : q ^ H = y ^ (-δ) * u ^ δ := by
          rw [hq_eq H, Real.rpow_neg hy_pos.le, ← Real.inv_rpow hy_pos.le,
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          dsimp [u]
          field_simp
        calc term H = p * q ^ H * Real.exp (-p' * r ^ H * y) := rfl
          _ = p * (y ^ (-δ) * u ^ δ) * Real.exp (-p' * u) := by
              rw [hq_rewrite]
              dsimp [u]
              ring_nf
          _ = p * y ^ (-δ) * (u ^ δ * Real.exp (-p' * u)) := by ring
          _ ≤ p * y ^ (-δ) * (M1 / u) :=
              mul_le_mul_of_nonneg_left hu_delta (by positivity)
          _ ≤ p * y ^ (-δ) * (M1 * r ^ (H0 - H)) := by
              rw [div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by simpa [one_div] using hinv_u) hM1_pos.le)
                (by positivity)
          _ = p * M1 * y ^ (-δ) * r ^ (H0 - H) := by ring
      calc ∑ H ∈ Finset.range (H0 + 1), term H
          ≤ ∑ H ∈ Finset.range (H0 + 1), p * M1 * y ^ (-δ) * r ^ (H0 - H) :=
            Finset.sum_le_sum hterm_le
        _ = p * M1 * y ^ (-δ) * ∑ H ∈ Finset.range (H0 + 1), r ^ (H0 - H) := by
            rw [← Finset.mul_sum]
        _ = p * M1 * y ^ (-δ) * ∑ k ∈ Finset.range (H0 + 1), r ^ k := by
            congr 1
            exact Finset.sum_range_reflect (fun k ↦ r ^ k) (H0 + 1)
        _ ≤ p * M1 * y ^ (-δ) * (1 - r)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum (Finset.range (H0 + 1))
              (fun _ _ ↦ by positivity) |>.trans_eq (tsum_geometric_of_lt_one hr0.le hr1)
        _ = (p * M1 / (1 - r)) * y ^ (-δ) := by ring
    have htail : ∑' H : ℕ, term (H + (H0 + 1)) ≤ 1 * y ^ (-δ) := by
      have hsum_shift : Summable fun H : ℕ ↦ term (H + (H0 + 1)) :=
        (summable_nat_add_iff (H0 + 1)).mpr hsum
      have hgeom_tail : Summable fun H : ℕ ↦ p * q ^ (H0 + 1) * q ^ H :=
        (summable_geometric_of_lt_one hq0.le hq1).mul_left _
      have hle_geom : ∑' H : ℕ, term (H + (H0 + 1)) ≤ ∑' H : ℕ, p * q ^ (H0 + 1) * q ^ H := by
        refine hsum_shift.tsum_le_tsum (fun H ↦ ?_) hgeom_tail
        dsimp [term]
        have hexp_le : Real.exp (-p' * r ^ (H + (H0 + 1)) * y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ p' * r ^ (H + (H0 + 1)) * y := by positivity
            linarith)
        rw [pow_add, mul_comm (q ^ H) (q ^ (H0 + 1))]
        calc p * (q ^ (H0 + 1) * q ^ H) * Real.exp (-p' * r ^ (H + (H0 + 1)) * y)
            ≤ p * (q ^ (H0 + 1) * q ^ H) * 1 :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = p * q ^ (H0 + 1) * q ^ H := by ring
      have hgeom_val : ∑' H : ℕ, p * q ^ (H0 + 1) * q ^ H = q ^ (H0 + 1) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
        have hp_eq : p = 1 - q := by dsimp [q]; ring
        rw [hp_eq]
        field_simp
      have hq_lt_y : q ^ (H0 + 1) ≤ y ^ (-δ) := by
        rw [hq_eq (H0 + 1), Real.rpow_neg hy_pos.le, ← Real.inv_rpow hy_pos.le]
        exact Real.rpow_le_rpow (by positivity) (by simpa [one_div] using hH0_lt.le) hδ0.le
      linarith
    rw [harmonicIsolationSum_apply, hsplit]
    linarith

/-- Big-O asymptotic bound `harmonicIsolationSum p p' =O[atTop] (· ^ (-isolationExponent p p'))`. -/
theorem isBigO_harmonicIsolationSum {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1) :
    harmonicIsolationSum p p' =O[atTop] (fun y : ℝ ↦ y ^ (-isolationExponent p p')) := by
  obtain ⟨_, c₂, _, _, hbounds⟩ :=
    exists_dyadic_bounds_harmonicIsolationSum hp0 hp1 hp'0 hp'1
  refine IsBigO.of_bound c₂ (eventually_ge_atTop (1 : ℝ) |>.mono fun y hy ↦ ?_)
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hnonneg : 0 ≤ harmonicIsolationSum p p' y := harmonicIsolationSum_nonneg hp0.le hp1
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  exact (hbounds y hy).2

/-- Two-sided Big-Theta bound
`harmonicIsolationSum p p' =Θ[atTop] (· ^ (-isolationExponent p p'))`. -/
theorem isTheta_harmonicIsolationSum {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1) :
    harmonicIsolationSum p p' =Θ[atTop] (fun y : ℝ ↦ y ^ (-isolationExponent p p')) := by
  obtain ⟨c₁, _, hc₁_pos, _, hbounds⟩ :=
    exists_dyadic_bounds_harmonicIsolationSum hp0 hp1 hp'0 hp'1
  refine ⟨isBigO_harmonicIsolationSum hp0 hp1 hp'0 hp'1, ?_⟩
  refine IsBigO.of_bound c₁⁻¹ (eventually_ge_atTop (1 : ℝ) |>.mono fun y hy ↦ ?_)
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hnonneg : 0 ≤ harmonicIsolationSum p p' y := harmonicIsolationSum_nonneg hp0.le hp1
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity),
    mul_comm, ← div_eq_mul_inv, le_div_iff₀ hc₁_pos, mul_comm]
  exact (hbounds y hy).1

/-- Convergence `harmonicIsolationSum p p' y → 0` as `y → atTop`. -/
theorem tendsto_harmonicIsolationSum_zero {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1) :
    Tendsto (harmonicIsolationSum p p') atTop (𝓝 0) := by
  have hδ : 0 < isolationExponent p p' := isolationExponent_pos hp0 hp1 hp'0.le hp'1
  exact (isBigO_harmonicIsolationSum hp0 hp1 hp'0 hp'1).trans_tendsto
    (tendsto_rpow_neg_atTop hδ)

end DyadicBounds

/-! ### 4. Log-periodic Mellin oscillation profile -/

section PeriodicMellinProfile

/-- Log-periodic Mellin residue profile
`Φ(u) = ∑' j : ℤ, p * exp(δ * (u + j * log((1 - p') / 2))) *`
`exp(-p' * exp(u + j * log((1 - p') / 2)))`. -/
noncomputable def periodicMellinProfile (p p' u : ℝ) : ℝ :=
  ∑' j : ℤ,
    p * Real.exp (isolationExponent p p' * (u + (j : ℝ) * Real.log ((1 - p') / 2))) *
      Real.exp (-p' * Real.exp (u + (j : ℝ) * Real.log ((1 - p') / 2)))

/-- Function-level unfolding equation for `periodicMellinProfile`. -/
theorem periodicMellinProfile_def :
    periodicMellinProfile = fun p p' u : ℝ ↦
      ∑' j : ℤ,
        p * Real.exp (isolationExponent p p' * (u + (j : ℝ) * Real.log ((1 - p') / 2))) *
          Real.exp (-p' * Real.exp (u + (j : ℝ) * Real.log ((1 - p') / 2))) := rfl

/-- Exact periodicity `Φ(u + log(2 / (1 - p'))) = Φ(u)` of `periodicMellinProfile`. -/
theorem periodicMellinProfile_add_period {p p' : ℝ} (_hp'1 : p' < 1) (u : ℝ) :
    periodicMellinProfile p p' (u + Real.log (2 / (1 - p'))) =
      periodicMellinProfile p p' u := by
  have hlog_eq : Real.log (2 / (1 - p')) = -Real.log ((1 - p') / 2) := by
    rw [← inv_div (2 : ℝ) (1 - p'), Real.log_inv, neg_neg]
  rw [periodicMellinProfile, periodicMellinProfile, ← Equiv.tsum_eq (Equiv.addRight (1 : ℤ))]
  refine tsum_congr fun j ↦ ?_
  change p * Real.exp (isolationExponent p p' *
      (u + Real.log (2 / (1 - p')) + ((j + 1 : ℤ) : ℝ) * Real.log ((1 - p') / 2))) *
      Real.exp (-p' * Real.exp
        (u + Real.log (2 / (1 - p')) + ((j + 1 : ℤ) : ℝ) * Real.log ((1 - p') / 2))) = _
  simp only [Int.cast_add, Int.cast_one]
  have hshift : u + Real.log (2 / (1 - p')) + ((j : ℝ) + 1) * Real.log ((1 - p') / 2) =
      u + (j : ℝ) * Real.log ((1 - p') / 2) := by
    rw [hlog_eq]
    ring
  rw [hshift]

private lemma periodic_term_rewrite {p p' : ℝ}
    (hp1 : p < 1) (hp'0 : 0 ≤ p') (hp'1 : p' < 1) {y : ℝ} (hy : 0 < y) (j : ℤ) :
    p * Real.exp (isolationExponent p p' * (Real.log y + (j : ℝ) * Real.log ((1 - p') / 2))) *
        Real.exp (-p' * Real.exp (Real.log y + (j : ℝ) * Real.log ((1 - p') / 2))) =
      p * y ^ isolationExponent p p' * (1 - p) ^ j *
        Real.exp (-p' * y * ((1 - p') / 2) ^ j) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'1
  have hr : 0 < (1 - p') / 2 := by positivity
  have hexp1 :
      Real.exp (isolationExponent p p' * (Real.log y + (j : ℝ) * Real.log ((1 - p') / 2))) =
        y ^ isolationExponent p p' * (1 - p) ^ j := by
    rw [mul_add, Real.exp_add, mul_comm (isolationExponent p p') (Real.log y),
      ← Real.rpow_def_of_pos hy,
      show isolationExponent p p' * ((j : ℝ) * Real.log ((1 - p') / 2)) =
        Real.log ((1 - p') / 2) * (isolationExponent p p' * (j : ℝ)) by ring,
      ← Real.rpow_def_of_pos hr, Real.rpow_mul hr.le,
      one_sub_div_two_rpow_isolationExponent hp1 hp'0 hp'1, Real.rpow_intCast]
  have hexp2 : Real.exp (Real.log y + (j : ℝ) * Real.log ((1 - p') / 2)) =
      y * ((1 - p') / 2) ^ j := by
    rw [Real.exp_add, Real.exp_log hy, mul_comm (j : ℝ) (Real.log ((1 - p') / 2)),
      ← Real.rpow_def_of_pos hr, Real.rpow_intCast]
  rw [hexp1, hexp2]
  ring_nf

private lemma neg_int_tail_bound {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1) :
    ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ isolationExponent p p' + 1 ≤ (K : ℝ) ∧
      ∀ {y : ℝ}, 1 ≤ y →
        (Summable fun m : ℕ ↦
          p * y ^ isolationExponent p p' * (1 - p)⁻¹ ^ (m + 1) *
            Real.exp (-p' * y * (2 / (1 - p')) ^ (m + 1))) ∧
        (∑' m : ℕ,
          p * y ^ isolationExponent p p' * (1 - p)⁻¹ ^ (m + 1) *
            Real.exp (-p' * y * (2 / (1 - p')) ^ (m + 1))) ≤
          C * y ^ (isolationExponent p p' - (K : ℝ)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'1
  let δ : ℝ := isolationExponent p p'
  let K : ℕ := max (Nat.ceil (δ + 1)) (Nat.clog 2 (Nat.ceil (2 / (1 - p))))
  have hK_ge1 : δ + 1 ≤ (K : ℝ) :=
    (Nat.le_ceil (δ + 1)).trans (by exact_mod_cast le_max_left _ _)
  have h2K : (2 / (1 - p) : ℝ) ≤ (2 ^ K : ℝ) := by
    have h1 : (2 / (1 - p) : ℝ) ≤ (Nat.ceil (2 / (1 - p)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (2 / (1 - p)) ≤ 2 ^ Nat.clog 2 (Nat.ceil (2 / (1 - p))) :=
      Nat.le_pow_clog (by norm_num) _
    have h3 : 2 ^ Nat.clog 2 (Nat.ceil (2 / (1 - p))) ≤ 2 ^ K :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    exact h1.trans (by exact_mod_cast (h2.trans h3))
  have hratio_le : (1 - p)⁻¹ / (2 / (1 - p')) ^ K ≤ 1 / 2 := by
    have hR : (2 : ℝ) ≤ 2 / (1 - p') := by rw [le_div_iff₀ hq']; linarith
    have hRK : (2 : ℝ) ^ K ≤ (2 / (1 - p')) ^ K := pow_le_pow_left₀ (by norm_num) hR K
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hq_inv : (1 - p)⁻¹ * 2 = 2 / (1 - p) := by ring
    linarith
  let C : ℝ := p * ((K.factorial : ℝ) / p' ^ K)
  refine ⟨K, C, by positivity, hK_ge1, fun {y} hy ↦ ?_⟩
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hterm_le : ∀ m : ℕ,
      p * y ^ δ * (1 - p)⁻¹ ^ (m + 1) * Real.exp (-p' * y * (2 / (1 - p')) ^ (m + 1)) ≤
        C * y ^ (δ - (K : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) := by
    intro m
    have hexp := exp_neg_mul_le_factorial_div
      (by positivity : 0 < p' * y * (2 / (1 - p')) ^ (m + 1)) K
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm (m + 1) K, pow_mul] at hexp
    have hexp' : Real.exp (-p' * y * (2 / (1 - p')) ^ (m + 1)) ≤
        (K.factorial : ℝ) / (p' ^ K * y ^ K * ((2 / (1 - p')) ^ K) ^ (m + 1)) := by
      simpa [neg_mul, mul_assoc] using hexp
    have hpow_mono : ((1 - p)⁻¹ / (2 / (1 - p')) ^ K) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) hratio_le (m + 1)
    have hy_split : y ^ δ * (y ^ K)⁻¹ = y ^ (δ - (K : ℝ)) := by
      rw [← Real.rpow_natCast y K, ← Real.rpow_neg hy_pos.le, ← Real.rpow_add hy_pos,
        sub_eq_add_neg]
    calc p * y ^ δ * (1 - p)⁻¹ ^ (m + 1) * Real.exp (-p' * y * (2 / (1 - p')) ^ (m + 1))
        ≤ p * y ^ δ * (1 - p)⁻¹ ^ (m + 1) *
            ((K.factorial : ℝ) / (p' ^ K * y ^ K * ((2 / (1 - p')) ^ K) ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left hexp' (by positivity)
      _ = p * ((K.factorial : ℝ) / p' ^ K) * (y ^ δ * (y ^ K)⁻¹) *
            ((1 - p)⁻¹ / (2 / (1 - p')) ^ K) ^ (m + 1) := by
          rw [div_pow]
          ring
      _ = C * y ^ (δ - (K : ℝ)) * ((1 - p)⁻¹ / (2 / (1 - p')) ^ K) ^ (m + 1) := by
          rw [hy_split]
      _ ≤ C * y ^ (δ - (K : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hpow_mono (by positivity)
  have hgeom : Summable fun m : ℕ ↦ C * y ^ (δ - (K : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) := by
    have h1 : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (h1.comp_injective Nat.succ_injective).mul_left _
  have hsum_m := Summable.of_nonneg_of_le (fun m ↦ by positivity) hterm_le hgeom
  refine ⟨hsum_m, (hsum_m.tsum_le_tsum hterm_le hgeom).trans ?_⟩
  rw [tsum_mul_left]
  have htail_val : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) = 1 := by
    have hhalf : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) =
        fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
      ext m
      rw [pow_succ']
    rw [hhalf, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [htail_val, mul_one]

/-- Exact log-periodic Mellin expansion:
`y ^ δ * harmonicIsolationSum p p' y - periodicMellinProfile p p' (Real.log y)`
`=O[atTop] (· ^ (-1))`. -/
theorem isBigO_rpow_mul_harmonicIsolationSum_sub_periodicMellinProfile {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1) :
    (fun y : ℝ ↦ y ^ isolationExponent p p' * harmonicIsolationSum p p' y -
      periodicMellinProfile p p' (Real.log y)) =O[atTop] (fun y : ℝ ↦ y ^ (-1 : ℝ)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'1
  obtain ⟨K, C, hC0, hK_ge1, htail⟩ :=
    neg_int_tail_bound hp0 hp1 hp'0 hp'1
  refine IsBigO.of_bound C ((eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ ?_)
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  obtain ⟨hsum_neg, hbound_neg⟩ := htail hy
  let F : ℤ → ℝ := fun j ↦
    p * Real.exp (isolationExponent p p' * (Real.log y + (j : ℝ) * Real.log ((1 - p') / 2))) *
      Real.exp (-p' * Real.exp (Real.log y + (j : ℝ) * Real.log ((1 - p') / 2)))
  have hF_nat : ∀ H : ℕ, F H =
      y ^ isolationExponent p p' *
        (p * (1 - p) ^ H * Real.exp (-p' * ((1 - p') / 2) ^ H * y)) := by
    intro H
    change p * Real.exp (isolationExponent p p' *
        (Real.log y + ((H : ℤ) : ℝ) * Real.log ((1 - p') / 2))) *
        Real.exp (-p' * Real.exp (Real.log y + ((H : ℤ) : ℝ) * Real.log ((1 - p') / 2))) = _
    rw [periodic_term_rewrite hp1 hp'0.le hp'1 hy_pos (H : ℤ), zpow_natCast, zpow_natCast]
    ring_nf
  have hF_neg : ∀ m : ℕ, F (Int.negSucc m) =
      p * y ^ isolationExponent p p' * (1 - p)⁻¹ ^ (m + 1) *
        Real.exp (-p' * y * (2 / (1 - p')) ^ (m + 1)) := by
    intro m
    change p * Real.exp (isolationExponent p p' *
        (Real.log y + ((Int.negSucc m : ℤ) : ℝ) * Real.log ((1 - p') / 2))) *
        Real.exp (-p' * Real.exp
          (Real.log y + ((Int.negSucc m : ℤ) : ℝ) * Real.log ((1 - p') / 2))) = _
    rw [periodic_term_rewrite hp1 hp'0.le hp'1 hy_pos (Int.negSucc m),
      zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, inv_div]
  have hsum_nat : Summable fun H : ℕ ↦ F H := by
    simp_rw [hF_nat]
    exact (summable_harmonicIsolationSum hp0.le hp1 hp'0.le hp'1.le hy_pos.le).mul_left _
  have hsum_neg' : Summable fun m : ℕ ↦ F (Int.negSucc m) := by
    simpa [hF_neg] using hsum_neg
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun j ↦ match j with
        | Int.ofNat n => Sum.inl n
        | Int.negSucc n => Sum.inr n
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun j ↦ by cases j <;> rfl }
  have hsplit : periodicMellinProfile p p' (Real.log y) =
      (∑' H : ℕ, F H) + ∑' m : ℕ, F (Int.negSucc m) := by
    change ∑' j : ℤ, F j = _
    rw [← Equiv.tsum_eq e]
    exact (hsum_nat.hasSum.sum hsum_neg'.hasSum).tsum_eq
  have hnat_eq : (∑' H : ℕ, F H) = y ^ isolationExponent p p' * harmonicIsolationSum p p' y := by
    simp_rw [hF_nat, tsum_mul_left, harmonicIsolationSum_apply]
  rw [hsplit, hnat_eq, sub_add_cancel_left, norm_neg, Real.norm_of_nonneg (tsum_nonneg fun m ↦ by
    rw [hF_neg]; positivity), Real.norm_of_nonneg (by positivity)]
  have hneg_eq : (∑' m : ℕ, F (Int.negSucc m)) =
      ∑' m : ℕ, p * y ^ isolationExponent p p' * (1 - p)⁻¹ ^ (m + 1) *
        Real.exp (-p' * y * (2 / (1 - p')) ^ (m + 1)) :=
    tsum_congr hF_neg
  rw [hneg_eq]
  refine hbound_neg.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  exact Real.rpow_le_rpow_of_exponent_le hy (by linarith)

end PeriodicMellinProfile

end Papers.arxiv_2102_03040
