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

public import Papers.arxiv_2102_03040.IsolationCampbell
public import Papers.arxiv_2102_03040.MellinAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Supercritical Fixed-Infrastructure Connectivity Regime

Asymptotic analysis of mobile node isolation under fixed 5G NR gNB infrastructure without drones
in the supercritical intensity regime `θ > d_r / 4` (`Section 3.1`, lines 533–570 of
`arXiv:2102.03040v1`):

1. **Uniform street isolation upper bound and dyadic threshold scaling**:
   `streetIsolationUpperBound` bounding `streetIsolationProb` uniformly over `x ∈ [0, 1]`, together
   with the two-sided dyadic threshold sandwich
   `((1 - p') / 2) * n ^ (-d_r / 4) ≤ ((1 - p') / 2) ^ V_n ≤ n ^ (-d_r / 4)` and
   `expectedIsolationProb_le_harmonicIsolationSum`.
2. **Supercritical Big-O bounds and vanishing isolated fraction**: polynomial decay
   `expectedIsolationProb n p (n ^ θ) p' =O[atTop] (n ^ (-((d_F - 2) / d_r) * (2 * θ - d_r / 2)))`,
   `expectedIsolatedNodes n p (n ^ θ) p' =O[atTop]`
   `(n ^ (1 - ((d_F - 2) / d_r) * (2 * θ - d_r / 2)))` (including direct linkage to the joint
   Poisson point process expectation), and convergence `expectedIsolationProb n p (n ^ θ) p' → 0`.

## Main declarations

- `Papers.«arxiv-2102.03040».streetIsolationUpperBound`,
  `Papers.«arxiv-2102.03040».streetIsolationProb_le_streetIsolationUpperBound`.
- `Papers.«arxiv-2102.03040».one_sub_div_two_mul_rpow_le_pow_dyadicThreshold`,
  `Papers.«arxiv-2102.03040».pow_dyadicThreshold_le_rpow`,
  `Papers.«arxiv-2102.03040».expectedIsolationProb_le_harmonicIsolationSum`,
  `Papers.«arxiv-2102.03040».isolationExponent_mul_sub_eq`.
- `Papers.«arxiv-2102.03040».expectedIsolationProb_isBigO`,
  `Papers.«arxiv-2102.03040».expectedIsolatedNodes_isBigO`,
  `Papers.«arxiv-2102.03040».campbell_expectedIsolatedNodes_isBigO`,
  `Papers.«arxiv-2102.03040».tendsto_expectedIsolationProb_zero`.

## Source correspondence

- `Section 3.1` (`lines 533–570`, `Theorem 3.1` `\label{without_drones}`, `\label{theorelay}`,
  `Remark 4`, Eq. `\label{tight}`): `streetIsolationUpperBound`,
  `streetIsolationProb_le_streetIsolationUpperBound`, `pow_dyadicThreshold_le_rpow`,
  `one_sub_div_two_mul_rpow_le_pow_dyadicThreshold`,
  `expectedIsolationProb_le_harmonicIsolationSum`, `isolationExponent_mul_sub_eq`,
  `expectedIsolationProb_isBigO`, `expectedIsolatedNodes_isBigO`,
  `campbell_expectedIsolatedNodes_isBigO`, `tendsto_expectedIsolationProb_zero`.

## Formalization notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03040

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### 1. Street isolation upper bound and dyadic threshold scaling -/

section StreetUpperBound

/-- Uniform street isolation upper bound
`Real.exp (-ρ * p' * ((1 - p') / 2) ^ (dyadicThreshold n + H))` on a street of level `H`. -/
noncomputable def streetIsolationUpperBound (n : ℕ) (ρ p' : ℝ) (H : ℕ) : ℝ :=
  Real.exp (-ρ * p' * ((1 - p') / 2) ^ (dyadicThreshold n + H))

/-- Function-level unfolding equation for `streetIsolationUpperBound`. -/
theorem streetIsolationUpperBound_def :
    streetIsolationUpperBound = fun (n : ℕ) (ρ p' : ℝ) (H : ℕ) ↦
      Real.exp (-ρ * p' * ((1 - p') / 2) ^ (dyadicThreshold n + H)) := rfl

/-- Pointwise evaluation of `streetIsolationUpperBound`. -/
@[simp, grind =]
theorem streetIsolationUpperBound_apply (n : ℕ) (ρ p' : ℝ) (H : ℕ) :
    streetIsolationUpperBound n ρ p' H =
      Real.exp (-ρ * p' * ((1 - p') / 2) ^ (dyadicThreshold n + H)) := rfl

/-- Strict positivity of `streetIsolationUpperBound`. -/
theorem streetIsolationUpperBound_pos (n : ℕ) (ρ p' : ℝ) (H : ℕ) :
    0 < streetIsolationUpperBound n ρ p' H :=
  Real.exp_pos _

/-- Geometric tail identity above `dyadicThreshold n` for street-level gNB Poisson means. -/
theorem tsum_two_pow_sub_mul_intersectionMean (n : ℕ) (ρ : ℝ) {p' : ℝ}
    (hp'0 : 0 ≤ p') (hp'1 : p' < 1) (H : ℕ) :
    (∑' V : ℕ,
      (if dyadicThreshold n ≤ V then (2 ^ (V - dyadicThreshold n) : ℝ) else 0) *
        intersectionMean ρ p' H V) =
      ρ * p' * ((1 - p') / 2) ^ (dyadicThreshold n + H) := by
  rcases eq_or_lt_of_le hp'0 with rfl | hp'_pos
  · simp [intersectionMean_apply, intersectionProb_apply]
  · let f : ℕ → ℝ := fun V ↦
      (if dyadicThreshold n ≤ V then (2 ^ (V - dyadicThreshold n) : ℝ) else 0) *
        intersectionMean ρ p' H V
    have h1m0 : 0 ≤ 1 - p' := sub_nonneg.mpr hp'1.le
    have h1m1 : 1 - p' < 1 := sub_lt_self 1 hp'_pos
    have hf_sum : Summable f := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one h1m0 h1m1).mul_left
          (|ρ| * (p') ^ 2 * ((1 - p') / 2) ^ H))
        fun V ↦ ?_
      dsimp only [f]
      rw [intersectionMean_apply, intersectionProb_apply, norm_mul, norm_mul, norm_mul]
      have hif : ‖if dyadicThreshold n ≤ V then (2 ^ (V - dyadicThreshold n) : ℝ) else 0‖ ≤
          (2 ^ V : ℝ) := by
        split_ifs with hV
        · rw [Real.norm_of_nonneg (by positivity)]
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.sub_le V _)
        · simp
      calc ‖if dyadicThreshold n ≤ V then (2 ^ (V - dyadicThreshold n) : ℝ) else 0‖ *
            (‖ρ‖ * (‖(p') ^ 2‖ * ‖((1 - p') / 2) ^ (H + V)‖))
          ≤ (2 ^ V : ℝ) * (|ρ| * ((p') ^ 2 * ((1 - p') / 2) ^ (H + V))) := by
            refine mul_le_mul hif ?_ (by positivity) (by positivity)
            rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg p'),
              Real.norm_of_nonneg (by positivity)]
        _ = |ρ| * (p') ^ 2 * ((1 - p') / 2) ^ H *
              ((2 : ℝ) ^ V * ((1 - p') / 2) ^ V) := by
            rw [pow_add]
            ring
        _ = |ρ| * (p') ^ 2 * ((1 - p') / 2) ^ H * (1 - p') ^ V := by
            rw [← mul_pow]
            ring
    change ∑' V : ℕ, f V = _
    rw [← hf_sum.sum_add_tsum_nat_add (dyadicThreshold n)]
    have hhead : ∑ V ∈ Finset.range (dyadicThreshold n), f V = 0 := by
      refine Finset.sum_eq_zero fun V hV ↦ ?_
      have hnot : ¬ dyadicThreshold n ≤ V := not_le.mpr (Finset.mem_range.mp hV)
      simp [f, hnot]
    have htail : (fun m : ℕ ↦ f (m + dyadicThreshold n)) = fun m : ℕ ↦
        (ρ * (p') ^ 2 * ((1 - p') / 2) ^ (dyadicThreshold n + H)) * (1 - p') ^ m := by
      ext m
      have hge : dyadicThreshold n ≤ m + dyadicThreshold n := Nat.le_add_left _ m
      simp only [f, hge, ↓reduceIte, Nat.add_sub_cancel, intersectionMean_apply,
        intersectionProb_apply]
      rw [show H + (m + dyadicThreshold n) = (dyadicThreshold n + H) + m by ring,
        pow_add ((1 - p') / 2) (dyadicThreshold n + H) m]
      calc (2 ^ m : ℝ) * (ρ * ((p') ^ 2 *
              (((1 - p') / 2) ^ (dyadicThreshold n + H) * ((1 - p') / 2) ^ m)))
          = (ρ * (p') ^ 2 * ((1 - p') / 2) ^ (dyadicThreshold n + H)) *
              ((2 : ℝ) ^ m * ((1 - p') / 2) ^ m) := by ring
        _ = (ρ * (p') ^ 2 * ((1 - p') / 2) ^ (dyadicThreshold n + H)) * (1 - p') ^ m := by
            rw [← mul_pow]
            ring
    rw [hhead, zero_add, htail, tsum_mul_left, tsum_geometric_of_lt_one h1m0 h1m1]
    have hp'_ne : p' ≠ 0 := hp'_pos.ne'
    field_simp
    ring

/-- Pointwise street isolation upper bound: for `1 ≤ n`, `0 ≤ ρ`, `0 ≤ p' < 1`, and `x ∈ [0, 1]`,
`streetIsolationProb ρ p' H x (radioRange n) ≤ streetIsolationUpperBound n ρ p' H`. -/
theorem streetIsolationProb_le_streetIsolationUpperBound {n : ℕ} (hn : 1 ≤ n)
    {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' < 1) (H : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    streetIsolationProb ρ p' H x (radioRange n) ≤ streetIsolationUpperBound n ρ p' H := by
  rw [streetIsolationProb_apply, streetIsolationUpperBound_apply, Real.exp_le_exp]
  have hsum_full := summable_coveredIntersectionsCount_mul_intersectionMean
    hρ hp'0 hp'1.le H x (radioRange n)
  have hterm_le : ∀ V : ℕ,
      (if dyadicThreshold n ≤ V then (2 ^ (V - dyadicThreshold n) : ℝ) else 0) *
        intersectionMean ρ p' H V ≤
      (coveredIntersectionsCount V x (radioRange n) : ℝ) * intersectionMean ρ p' H V := by
    intro V
    refine mul_le_mul_of_nonneg_right ?_ (intersectionMean_nonneg hρ hp'1.le H V)
    split_ifs with hV
    · exact_mod_cast two_pow_sub_le_coveredIntersectionsCount hn hV hx
    · exact Nat.cast_nonneg _
  have hsum_sub : Summable fun V : ℕ ↦
      (if dyadicThreshold n ≤ V then (2 ^ (V - dyadicThreshold n) : ℝ) else 0) *
        intersectionMean ρ p' H V :=
    Summable.of_nonneg_of_le
      (fun V ↦ mul_nonneg (by split_ifs <;> positivity) (intersectionMean_nonneg hρ hp'1.le H V))
      hterm_le hsum_full
  have hle_tsum := hsum_sub.tsum_le_tsum hterm_le hsum_full
  rw [tsum_two_pow_sub_mul_intersectionMean n ρ hp'0 hp'1 H] at hle_tsum
  linarith

private lemma neg_gnbFractalDim_div_four (p' : ℝ) :
    -gnbFractalDim p' / 4 = (Real.log ((1 - p') / 2) / Real.log 2) / 2 := by
  rw [gnbFractalDim_apply]
  have hinv : Real.log (2 / (1 - p')) = -Real.log ((1 - p') / 2) := by
    rw [← inv_div, Real.log_inv]
  rw [hinv]
  ring

/-- Lower dyadic threshold scaling bound
`((1 - p') / 2) * n ^ (-gnbFractalDim p' / 4) ≤ ((1 - p') / 2) ^ dyadicThreshold n`
for `1 ≤ n` and `0 ≤ p' < 1`. -/
theorem one_sub_div_two_mul_rpow_le_pow_dyadicThreshold {n : ℕ} (hn : 1 ≤ n)
    {p' : ℝ} (hp'0 : 0 ≤ p') (hp'1 : p' < 1) :
    ((1 - p') / 2) * (n : ℝ) ^ (-gnbFractalDim p' / 4) ≤
      ((1 - p') / 2) ^ dyadicThreshold n := by
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'1
  let r : ℝ := (1 - p') / 2
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  let α : ℝ := Real.log r / Real.log 2
  have hα_neg : α < 0 := div_neg_of_neg_of_pos (Real.log_neg hr_pos hr_lt) hlog2_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_log : Real.log r = α * Real.log 2 := (div_mul_cancel₀ (Real.log r) hlog2_ne).symm
  have hlhs : r * (n : ℝ) ^ (-gnbFractalDim p' / 4) =
      Real.exp (α * Real.log (2 * Real.sqrt n)) := by
    rw [neg_gnbFractalDim_div_four, Real.rpow_def_of_pos hn_pos, ← Real.exp_log hr_pos,
      ← Real.exp_add]
    congr 1
    have hsqrt_log : Real.log (2 * Real.sqrt n) = Real.log 2 + (1 / 2 : ℝ) * Real.log n := by
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hn_pos).ne',
        Real.sqrt_eq_rpow, Real.log_rpow hn_pos]
    change Real.log r + Real.log n * (α / 2) = α * Real.log (2 * Real.sqrt n)
    rw [hr_log, hsqrt_log]
    ring
  have hrhs : r ^ dyadicThreshold n =
      Real.exp (α * Real.log ((2 ^ dyadicThreshold n : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast r (dyadicThreshold n), Real.rpow_def_of_pos hr_pos]
    congr 1
    have hpow_log : Real.log ((2 ^ dyadicThreshold n : ℕ) : ℝ) =
        (dyadicThreshold n : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [hr_log, hpow_log]
    ring
  rw [hlhs, hrhs, Real.exp_le_exp]
  have hlt_pow : ((2 ^ dyadicThreshold n : ℕ) : ℝ) < 2 * Real.sqrt n := by
    simpa using two_pow_dyadicThreshold_lt_two_mul_sqrt hn
  have hlt_log : Real.log ((2 ^ dyadicThreshold n : ℕ) : ℝ) < Real.log (2 * Real.sqrt n) :=
    Real.log_lt_log (by positivity) hlt_pow
  exact (mul_lt_mul_of_neg_left hlt_log hα_neg).le

/-- Upper dyadic threshold scaling bound
`((1 - p') / 2) ^ dyadicThreshold n ≤ n ^ (-gnbFractalDim p' / 4)`
for `1 ≤ n` and `0 ≤ p' < 1`. -/
theorem pow_dyadicThreshold_le_rpow {n : ℕ} (hn : 1 ≤ n)
    {p' : ℝ} (hp'0 : 0 ≤ p') (hp'1 : p' < 1) :
    ((1 - p') / 2) ^ dyadicThreshold n ≤ (n : ℝ) ^ (-gnbFractalDim p' / 4) := by
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'1
  let r : ℝ := (1 - p') / 2
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  let α : ℝ := Real.log r / Real.log 2
  have hα_neg : α < 0 := div_neg_of_neg_of_pos (Real.log_neg hr_pos hr_lt) hlog2_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_log : Real.log r = α * Real.log 2 := (div_mul_cancel₀ (Real.log r) hlog2_ne).symm
  have hlhs : r ^ dyadicThreshold n =
      Real.exp (α * Real.log ((2 ^ dyadicThreshold n : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast r (dyadicThreshold n), Real.rpow_def_of_pos hr_pos]
    congr 1
    have hpow_log : Real.log ((2 ^ dyadicThreshold n : ℕ) : ℝ) =
        (dyadicThreshold n : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [hr_log, hpow_log]
    ring
  have hrhs : (n : ℝ) ^ (-gnbFractalDim p' / 4) =
      Real.exp (α * Real.log (Real.sqrt n)) := by
    rw [neg_gnbFractalDim_div_four, Real.rpow_def_of_pos hn_pos]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.log_rpow hn_pos]
    change Real.log n * (α / 2) = α * (1 / 2 * Real.log n)
    ring
  rw [hlhs, hrhs, Real.exp_le_exp]
  have hle_pow : Real.sqrt n ≤ ((2 ^ dyadicThreshold n : ℕ) : ℝ) := by
    simpa using sqrt_le_two_pow_dyadicThreshold n
  have hle_log : Real.log (Real.sqrt n) ≤ Real.log ((2 ^ dyadicThreshold n : ℕ) : ℝ) :=
    Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hle_pow
  exact mul_le_mul_of_nonpos_left hle_log hα_neg.le

end StreetUpperBound

/-! ### 2. Supercritical isolation upper bounds and vanishing isolated fraction -/

section SupercriticalUpperBounds

/-- Summability across street levels `H` of the weighted street isolation integrals in
`expectedIsolationProb`. -/
theorem summable_expectedIsolationProb_term (n : ℕ) {p ρ p' : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    Summable fun H : ℕ ↦
      p * (1 - p) ^ H * ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x (radioRange n) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [summable_zero]
  · have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
    have hq1 : 1 - p < 1 := sub_lt_self 1 hp_pos
    refine Summable.of_nonneg_of_le
      (fun H ↦ mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Icc fun x _ ↦
          (streetIsolationProb_pos ρ p' H x (radioRange n)).le))
      (fun H ↦ ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left p)
    have hint_le : ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x (radioRange n) ≤ 1 := by
      have hmono := setIntegral_mono_on
        (integrableOn_streetIsolationProb hρ hp'0 hp'1 H (radioRange n))
        (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
        (fun x _ ↦ streetIsolationProb_le_one hρ hp'1 H x (radioRange n))
      simpa [Real.volume_Icc] using hmono
    exact mul_le_of_le_one_right (by positivity) hint_le

private lemma expectedIsolationProb_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (ρ p' : ℝ) :
    0 ≤ expectedIsolationProb n p ρ p' := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  rw [expectedIsolationProb_def]
  refine tsum_nonneg fun H ↦ mul_nonneg (by positivity) ?_
  exact setIntegral_nonneg measurableSet_Icc fun x _ ↦
    (streetIsolationProb_pos ρ p' H x (radioRange n)).le

/-- Upper bound comparing `expectedIsolationProb n p (n ^ θ) p'` against `harmonicIsolationSum`
at scale `((1 - p') / 2) * n ^ (θ - gnbFractalDim p' / 4)` for `1 ≤ n`, `0 ≤ p < 1`, and
`0 ≤ p' < 1`. -/
theorem expectedIsolationProb_le_harmonicIsolationSum {n : ℕ} (hn : 1 ≤ n)
    {p p' : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hp'0 : 0 ≤ p') (hp'1 : p' < 1) (θ : ℝ) :
    expectedIsolationProb n p ((n : ℝ) ^ θ) p' ≤
      harmonicIsolationSum p p'
        (((1 - p') / 2) * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) := by
  rw [expectedIsolationProb_def, harmonicIsolationSum_def]
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hq'0 : 0 ≤ 1 - p' := sub_nonneg.mpr hp'1.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hρ_nonneg : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg hn_pos.le θ
  have hscale := one_sub_div_two_mul_rpow_le_pow_dyadicThreshold hn hp'0 hp'1
  have hterm_le : ∀ H : ℕ,
      p * (1 - p) ^ H *
          (∫ x in Icc (0 : ℝ) 1, streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n)) ≤
        p * (1 - p) ^ H *
          Real.exp (-p' * ((1 - p') / 2) ^ H *
            (((1 - p') / 2) * (n : ℝ) ^ (θ - gnbFractalDim p' / 4))) := by
    intro H
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let M : ℝ := Real.exp (-p' * ((1 - p') / 2) ^ H *
      (((1 - p') / 2) * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)))
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
        streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n) ≤ M := by
      intro x hx
      refine (streetIsolationProb_le_streetIsolationUpperBound hn hρ_nonneg hp'0 hp'1 H hx).trans ?_
      rw [streetIsolationUpperBound_apply, Real.exp_le_exp]
      have hpow_add : ((1 - p') / 2) ^ (dyadicThreshold n + H) =
          ((1 - p') / 2) ^ dyadicThreshold n * ((1 - p') / 2) ^ H := pow_add _ _ _
      have hrpow_split : (n : ℝ) ^ (θ - gnbFractalDim p' / 4) =
          (n : ℝ) ^ θ * (n : ℝ) ^ (-gnbFractalDim p' / 4) := by
        rw [sub_eq_add_neg, Real.rpow_add hn_pos, neg_div]
      have hle_mul : (n : ℝ) ^ θ * (((1 - p') / 2) * (n : ℝ) ^ (-gnbFractalDim p' / 4)) ≤
          (n : ℝ) ^ θ * ((1 - p') / 2) ^ dyadicThreshold n :=
        mul_le_mul_of_nonneg_left hscale hρ_nonneg
      have hle_full : p' * ((1 - p') / 2) ^ H *
            (((1 - p') / 2) * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ≤
          (n : ℝ) ^ θ * p' * ((1 - p') / 2) ^ (dyadicThreshold n + H) := by
        rw [hrpow_split, hpow_add]
        calc p' * ((1 - p') / 2) ^ H *
              (((1 - p') / 2) * ((n : ℝ) ^ θ * (n : ℝ) ^ (-gnbFractalDim p' / 4)))
            = p' * ((1 - p') / 2) ^ H *
                ((n : ℝ) ^ θ * (((1 - p') / 2) * (n : ℝ) ^ (-gnbFractalDim p' / 4))) := by ring
          _ ≤ p' * ((1 - p') / 2) ^ H *
                ((n : ℝ) ^ θ * ((1 - p') / 2) ^ dyadicThreshold n) :=
              mul_le_mul_of_nonneg_left hle_mul (by positivity)
          _ = (n : ℝ) ^ θ * p' * (((1 - p') / 2) ^ dyadicThreshold n * ((1 - p') / 2) ^ H) := by
              ring
      linarith
    have hint := integrableOn_streetIsolationProb hρ_nonneg hp'0 hp'1.le H (radioRange n)
    have hint_const : IntegrableOn (fun _ : ℝ ↦ M) (Icc (0 : ℝ) 1) volume :=
      integrableOn_const (by simp [Real.volume_Icc])
    have hmono := setIntegral_mono_on hint hint_const measurableSet_Icc hpt
    have hconst_val : ∫ _ in Icc (0 : ℝ) 1, M = M := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
      norm_num
    exact hmono.trans_eq hconst_val
  have hsum_rhs : Summable fun H : ℕ ↦
      p * (1 - p) ^ H *
        Real.exp (-p' * ((1 - p') / 2) ^ H *
          (((1 - p') / 2) * (n : ℝ) ^ (θ - gnbFractalDim p' / 4))) :=
    summable_harmonicIsolationSum hp0 hp1 hp'0 hp'1.le (by positivity)
  have hsum_lhs := summable_expectedIsolationProb_term n hp0 hp1 hρ_nonneg hp'0 hp'1.le
  exact hsum_lhs.tsum_le_tsum hterm_le hsum_rhs

/-- Algebraic identity expressing `isolationExponent p p' * (θ - gnbFractalDim p' / 4)` in terms
of the mobile and gNB fractal dimensions `mobileFractalDim p` and `gnbFractalDim p'`. -/
theorem isolationExponent_mul_sub_eq {p p' : ℝ} (hp1 : p < 1) (hp'0 : 0 ≤ p') (hp'1 : p' < 1)
    (θ : ℝ) :
    isolationExponent p p' * (θ - gnbFractalDim p' / 4) =
      ((mobileFractalDim p - 2) / gnbFractalDim p') * (2 * θ - gnbFractalDim p' / 2) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hdr_pos : 0 < gnbFractalDim p' :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (two_le_gnbFractalDim hp'0 hp'1)
  have hdr_ne : gnbFractalDim p' ≠ 0 := hdr_pos.ne'
  have hlogq'_ne : Real.log (2 / (1 - p')) ≠ 0 :=
    (Real.log_pos (by rw [one_lt_div hq']; linarith)).ne'
  have hdF_sub : mobileFractalDim p - 2 = Real.log (1 / (1 - p)) / Real.log 2 := by
    rw [mobileFractalDim_apply]
    have hlog4 : Real.log (4 / (1 - p)) = 2 * Real.log 2 + Real.log (1 / (1 - p)) := by
      have h4 : (4 / (1 - p) : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (1 / (1 - p)) := by ring
      rw [h4, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    rw [hlog4, add_div, mul_div_cancel_right₀ _ hlog2_ne]
    ring
  rw [isolationExponent_apply, hdF_sub, gnbFractalDim_apply]
  field_simp
  ring

/-- Supercritical Big-O bound on the expected fraction of isolated mobile nodes:
for `0 < p < 1`, `0 < p' < 1`, and `gnbFractalDim p' / 4 < θ`,
`expectedIsolationProb n p (n ^ θ) p'` is
`=O[atTop] (fun n ↦ n ^ (-((mobileFractalDim p - 2) / gnbFractalDim p') *`
`(2 * θ - gnbFractalDim p' / 2)))`. -/
theorem expectedIsolationProb_isBigO {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    (fun n : ℕ ↦ expectedIsolationProb n p ((n : ℝ) ^ θ) p') =O[atTop]
      (fun n : ℕ ↦
        (n : ℝ) ^ (-((mobileFractalDim p - 2) / gnbFractalDim p') *
          (2 * θ - gnbFractalDim p' / 2))) := by
  obtain ⟨_, c₂, hc₁_pos, hc₁₂, hdyadic⟩ :=
    exists_dyadic_bounds_harmonicIsolationSum hp0 hp1 hp'0 hp'1
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁₂
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'1
  let r : ℝ := (1 - p') / 2
  let δ : ℝ := isolationExponent p p'
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hexp_pos : 0 < θ - gnbFractalDim p' / 4 := sub_pos.mpr hθ
  have htend : Tendsto (fun n : ℕ ↦ r * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) atTop atTop :=
    Tendsto.const_mul_atTop hr_pos
      ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually_ge_atTop 1)
  let C : ℝ := c₂ * r ^ (-δ)
  refine IsBigO.of_bound C (eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩)
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hy1 : 1 ≤ r * (n : ℝ) ^ (θ - gnbFractalDim p' / 4) := hN₀ n ((le_max_left N₀ 1).trans hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hle1 : expectedIsolationProb n p ((n : ℝ) ^ θ) p' ≤
      harmonicIsolationSum p p' (r * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) :=
    expectedIsolationProb_le_harmonicIsolationSum hn1 hp0.le hp1 hp'0.le hp'1 θ
  have hle2 : harmonicIsolationSum p p' (r * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ≤
      c₂ * (r * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ^ (-δ) :=
    (hdyadic _ hy1).2
  have hrpow_eq : (r * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ^ (-δ) =
      r ^ (-δ) * (n : ℝ) ^ (-((mobileFractalDim p - 2) / gnbFractalDim p') *
        (2 * θ - gnbFractalDim p' / 2)) := by
    rw [Real.mul_rpow hr_pos.le (by positivity), ← Real.rpow_mul hn_pos.le]
    congr 2
    have hid := isolationExponent_mul_sub_eq hp1 hp'0.le hp'1 θ
    dsimp only [δ]
    linarith
  rw [Real.norm_of_nonneg (expectedIsolationProb_nonneg n hp0.le hp1 ((n : ℝ) ^ θ) p'),
    Real.norm_of_nonneg (by positivity)]
  calc expectedIsolationProb n p ((n : ℝ) ^ θ) p'
      ≤ c₂ * (r * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ^ (-δ) := hle1.trans hle2
    _ = C * (n : ℝ) ^ (-((mobileFractalDim p - 2) / gnbFractalDim p') *
          (2 * θ - gnbFractalDim p' / 2)) := by
        rw [hrpow_eq]
        dsimp only [C]
        ring

/-- Supercritical Big-O bound on the expected total number `n * I_n` of isolated mobile nodes:
for `0 < p < 1`, `0 < p' < 1`, and `gnbFractalDim p' / 4 < θ`,
`expectedIsolatedNodes n p (n ^ θ) p'` is
`=O[atTop] (fun n ↦ n ^ (1 - ((mobileFractalDim p - 2) / gnbFractalDim p') *`
`(2 * θ - gnbFractalDim p' / 2)))`. -/
theorem expectedIsolatedNodes_isBigO {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    (fun n : ℕ ↦ expectedIsolatedNodes n p ((n : ℝ) ^ θ) p') =O[atTop]
      (fun n : ℕ ↦
        (n : ℝ) ^ (1 - ((mobileFractalDim p - 2) / gnbFractalDim p') *
          (2 * θ - gnbFractalDim p' / 2))) := by
  have hbase := expectedIsolationProb_isBigO hp0 hp1 hp'0 hp'1 hθ
  have hprod := (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul hbase
  refine hprod.congr'
    (Eventually.of_forall fun n ↦ by dsimp only; rw [expectedIsolatedNodes_def])
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sub_eq_add_neg (1 : ℝ), Real.rpow_add hn_pos, Real.rpow_one]
  congr 2
  ring

/-- Supercritical Big-O bound formulated directly on the joint Poisson point process expectation
of isolated mobile nodes under `mobilePoissonLaw (n : ℝ) p` and `gnbPoissonLaw (n ^ θ) p'`. -/
theorem campbell_expectedIsolatedNodes_isBigO {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    (fun n : ℕ ↦
      ∫ ω_m, (∫ ω_r,
        (∫ z, (if gnbSupportMeasure ω_r (canyonIsolationBall z (radioRange n)) = 0
          then (1 : ℝ) else 0) ∂ω_m)
        ∂gnbPoissonLaw ((n : ℝ) ^ θ) p') ∂mobilePoissonLaw (n : ℝ) p) =O[atTop]
      (fun n : ℕ ↦
        (n : ℝ) ^ (1 - ((mobileFractalDim p - 2) / gnbFractalDim p') *
          (2 * θ - gnbFractalDim p' / 2))) :=
  (expectedIsolatedNodes_isBigO hp0 hp1 hp'0 hp'1 hθ).congr'
    (Eventually.of_forall fun n ↦
      (campbell_expectedIsolatedNodes n hp0 hp1
        (Real.rpow_nonneg (Nat.cast_nonneg n) θ) hp'0.le hp'1.le).symm)
    EventuallyEq.rfl

/-- Convergence of the expected isolated mobile node fraction `I_n → 0` as `n → ∞` when
`0 < p < 1`, `0 < p' < 1`, and `gnbFractalDim p' / 4 < θ`. -/
theorem tendsto_expectedIsolationProb_zero {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    Tendsto (fun n : ℕ ↦ expectedIsolationProb n p ((n : ℝ) ^ θ) p') atTop (𝓝 0) := by
  have hbase := expectedIsolationProb_isBigO hp0 hp1 hp'0 hp'1 hθ
  have hdF : 2 < mobileFractalDim p := two_lt_mobileFractalDim hp0 hp1
  have hdr : 2 < gnbFractalDim p' := two_lt_gnbFractalDim hp'0 hp'1
  have hpos_exp : 0 < ((mobileFractalDim p - 2) / gnbFractalDim p') *
      (2 * θ - gnbFractalDim p' / 2) := by
    have h1 : 0 < (mobileFractalDim p - 2) / gnbFractalDim p' := by positivity
    have h2 : 0 < 2 * θ - gnbFractalDim p' / 2 := by linarith
    exact mul_pos h1 h2
  refine hbase.trans_tendsto (((tendsto_rpow_neg_atTop hpos_exp).comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  congr 1
  ring

end SupercriticalUpperBounds

end Papers.arxiv_2102_03040
