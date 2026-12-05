module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léonard Dekens, Florian Lavigne, "Front
   propagation of a sexual population with evolution of dispersion: a formal analysis",
   arXiv:2105.02523, https://arxiv.org/abs/2105.02523. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02523.Model

/-!
# Front Propagation Speed, Initial Condition, and Conjecture (`arXiv:2105.02523`)

Formalization of the asymptotic front speed, mean traits behind and ahead of the front, exponential
prefactor, matched leading approximation, unrescaled physical Discussion formulas, supplementary
numerical front-constant evaluations, truncated Gaussian initial condition and median front
position, and the main large-time asymptotic front propagation conjecture of Léonard Dekens and
Florian Lavigne, *Front propagation of a sexual population with evolution of dispersion: a formal
analysis* (`main.tex` and
`supplementary.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2105_02523`:

* **Front speed, mean traits, and prefactor**: `frontConst`, `frontPos`, `meanTraitBehind`,
  `meanTraitAhead`, `prefactorRate`, `frontPrefactor`, `leadingFrontApprox`, including continuous
  trait matching at $x = X(t)$ (`meanTraitBehind_frontPos`, `meanTraitAhead_frontPos`) and strict
  monotonicity (`strictMonoOn_prefactorRate`, `strictAntiOn_frontPrefactor`).
* **Unrescaled Discussion and supplementary formulas**: `unrescaledFrontConst`,
  `unrescaledFrontPos`, `unrescaledLeadingFrontApprox`, `unrescaleDensity_leadingFrontApprox_eq`,
  `unrescaledFrontConst_one_tenth_inv_sqrt_two`, and `unrescaledFrontConst_one_one`.
* **Initial condition and median front position**: `truncatedGaussianIC`,
  `integral_truncatedGaussianIC`, `medianFrontPos`, and `medianFrontPos_truncatedGaussianIC`.
* **Open conjecture and conditional theorems**: `scaledInterval`,
  `SatisfiesSexualFrontAsymptotics`, `IsCompactlySupportedIC`, `SexualFrontConjecture`, conditional
  large-time peak convergence (`tendsto_peak_behind_of_satisfiesSexualFrontAsymptotics`,
  `tendsto_peak_ahead_div_of_satisfiesSexualFrontAsymptotics`,
  `tendsto_peak_frontPos_of_satisfiesSexualFrontAsymptotics`), unrescaled asymptotic and rescaling
  transfer theorems, and stationary and time-decaying positive and negative witnesses.

## Source correspondence

* `main.tex`:
  - Main conjecture `` & front constant
    `` (lines 131, 177–195): `frontConst`, `scaledInterval`,
    `SatisfiesSexualFrontAsymptotics`, `IsCompactlySupportedIC`, `SexualFrontConjecture`.
  - Propagating front ``, mean traits ``
    & ``, and prefactor monotonicity (lines 200–220): `frontPos`,
    `meanTraitBehind`, `meanTraitAhead`, `meanTraitBehind_frontPos`, `meanTraitAhead_frontPos`,
    `prefactorRate`, `frontPrefactor`, `strictAntiOn_frontPrefactor`.
  - Truncated Gaussian initial condition `` (lines 227–231):
    `truncatedGaussianIC`, `integral_truncatedGaussianIC`.
  - Discussion unrescaled asymptotics & median front position
    `` (lines 792–816): `unrescaledFrontConst`,
    `unrescaledFrontPos`, `unrescaledLeadingFrontApprox`,
    `unrescaleDensity_leadingFrontApprox_eq`, `medianFrontPos`,
    `medianFrontPos_truncatedGaussianIC`.
* `supplementary.tex`:
  - Parameters $(r, \lambda) = (1/10, 1/\sqrt{2})$ (line 118) & $(1, 1)$ (line 149):
    `unrescaledFrontConst_one_tenth_inv_sqrt_two`, `unrescaledFrontConst_one_one`.

## Formalization Notes

* In `main.tex` line 194, the prose following the main display
  quotes the prefactor exponent as $1/3$ instead of the exponent $4/3$ displayed on line 187
  (`\exp[(1 - (x / (y_c t^{5/4}))^{4/3}) t]`). Both `prefactorRate` and `frontPrefactor` follow the
  exact formula on line 187 (and its unrescaled counterpart on line 796).
-/

public section

open MeasureTheory

namespace Papers.arxiv_2105_02523

/-! ### 1. Front Speed and Mean Dispersive Traits -/

private lemma rpow_div_pow_eq {x : ℝ} (hx : 0 ≤ x) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (x ^ ((m : ℝ) / (n : ℝ))) ^ n = x ^ m := by
  rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hx,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn), Real.rpow_natCast]

private lemma rpow_inv_pow_eq {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ ((1 : ℝ) / (n : ℝ))) ^ n = x := by
  simpa using rpow_div_pow_eq hx 1 hn

private lemma sqrt_pow_four {a : ℝ} (ha : 0 ≤ a) : Real.sqrt a ^ 4 = a ^ 2 := by
  calc
    Real.sqrt a ^ 4 = (Real.sqrt a ^ 2) ^ 2 := by ring
    _ = a ^ 2 := by rw [Real.sq_sqrt ha]

private lemma quad_rescaled_div {θ θ_min m lam : ℝ} (hθ0 : θ_min ≠ 0) (hlam0 : lam ≠ 0) :
    -(θ / θ_min - m) ^ 2 / (4 * (lam / θ_min) ^ 2) = -(θ - θ_min * m) ^ 2 / (4 * lam ^ 2) := by
  field_simp

private lemma sqrt_div_mul_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    Real.sqrt (a / b) * (Real.sqrt (b / a) * x) = x := by
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity),
    div_mul_div_cancel₀ hb.ne', div_self ha.ne', Real.sqrt_one, one_mul]

/-- Rescaled asymptotic front constant $y_c = 4\sqrt{\lambda / 3}$. -/
noncomputable def frontConst (lam : ℝ) : ℝ := 4 * Real.sqrt (lam / 3)

theorem frontConst_def (lam : ℝ) : frontConst lam = 4 * Real.sqrt (lam / 3) := by rfl

@[simp, grind =] theorem frontConst_zero : frontConst 0 = 0 := by simp [frontConst_def]

/-- `frontConst lam` is nonnegative for all `lam : ℝ`. -/
theorem frontConst_nonneg (lam : ℝ) : 0 ≤ frontConst lam := by rw [frontConst_def]; positivity

/-- For `0 < lam`, `0 < frontConst lam`. -/
theorem frontConst_pos {lam : ℝ} (hlam : 0 < lam) : 0 < frontConst lam := by
  rw [frontConst_def]; positivity

/-- For `0 ≤ lam`, `frontConst lam ^ 2 = 16 * lam / 3`. -/
theorem sq_frontConst {lam : ℝ} (hlam : 0 ≤ lam) : frontConst lam ^ 2 = 16 * lam / 3 := by
  rw [frontConst_def, mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- Rescaled propagating front position $X(t) = y_c\,t^{5/4}$. -/
noncomputable def frontPos (lam t : ℝ) : ℝ := frontConst lam * t ^ ((5 : ℝ) / 4)

theorem frontPos_def (lam t : ℝ) : frontPos lam t = frontConst lam * t ^ ((5 : ℝ) / 4) := by rfl

@[simp, grind =] theorem frontPos_zero_left (t : ℝ) : frontPos 0 t = 0 := by simp [frontPos_def]

@[simp, grind =] theorem frontPos_zero_right (lam : ℝ) : frontPos lam 0 = 0 := by
  simp [frontPos_def]

/-- For `0 ≤ t`, `frontPos lam t` is nonnegative. -/
theorem frontPos_nonneg {t : ℝ} (lam : ℝ) (ht : 0 ≤ t) : 0 ≤ frontPos lam t :=
  mul_nonneg (frontConst_nonneg lam) (Real.rpow_nonneg ht _)

/-- For `0 < lam` and `0 < t`, `0 < frontPos lam t`. -/
theorem frontPos_pos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) : 0 < frontPos lam t :=
  mul_pos (frontConst_pos hlam) (Real.rpow_pos_of_pos ht _)

/-- Asymptotic mean dispersive trait behind the front $\lambda^{4/5} (6 x^2)^{1/5}$. -/
noncomputable def meanTraitBehind (lam x : ℝ) : ℝ :=
  lam ^ ((4 : ℝ) / 5) * (6 * x ^ 2) ^ ((1 : ℝ) / 5)

theorem meanTraitBehind_def (lam x : ℝ) :
    meanTraitBehind lam x = lam ^ ((4 : ℝ) / 5) * (6 * x ^ 2) ^ ((1 : ℝ) / 5) := by rfl

@[simp, grind =] theorem meanTraitBehind_zero_right (lam : ℝ) : meanTraitBehind lam 0 = 0 := by
  simp [meanTraitBehind_def]

@[simp, grind =] theorem meanTraitBehind_neg (lam x : ℝ) :
    meanTraitBehind lam (-x) = meanTraitBehind lam x := by simp [meanTraitBehind_def]

/-- For `0 ≤ lam`, `meanTraitBehind lam x` is nonnegative. -/
theorem meanTraitBehind_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    0 ≤ meanTraitBehind lam x := by rw [meanTraitBehind_def]; positivity

/-- Strict positivity of `meanTraitBehind lam x` for `0 < lam` and `x ≠ 0`. -/
theorem meanTraitBehind_pos {lam x : ℝ} (hlam : 0 < lam) (hx : x ≠ 0) :
    0 < meanTraitBehind lam x := by
  rw [meanTraitBehind_def]
  exact mul_pos (Real.rpow_pos_of_pos hlam _)
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hx)) _)

/-- Asymptotic mean dispersive trait ahead of the front $(3\lambda^2 x^2 / (2t))^{1/3}$. -/
noncomputable def meanTraitAhead (lam t x : ℝ) : ℝ :=
  (3 * lam ^ 2 * x ^ 2 / (2 * t)) ^ ((1 : ℝ) / 3)

theorem meanTraitAhead_def (lam t x : ℝ) :
    meanTraitAhead lam t x = (3 * lam ^ 2 * x ^ 2 / (2 * t)) ^ ((1 : ℝ) / 3) := by rfl

@[simp, grind =] theorem meanTraitAhead_zero_x (lam t : ℝ) : meanTraitAhead lam t 0 = 0 := by
  simp [meanTraitAhead_def]

@[simp, grind =] theorem meanTraitAhead_neg_x (lam t x : ℝ) :
    meanTraitAhead lam t (-x) = meanTraitAhead lam t x := by simp [meanTraitAhead_def]

/-- For `0 ≤ t`, `meanTraitAhead lam t x` is nonnegative. -/
theorem meanTraitAhead_nonneg {t : ℝ} (lam : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ meanTraitAhead lam t x := by
  rw [meanTraitAhead_def]; exact Real.rpow_nonneg (by positivity) _

/-- Strict positivity of `meanTraitAhead lam t x` for `0 < lam`, `0 < t`, and `x ≠ 0`. -/
theorem meanTraitAhead_pos {lam t x : ℝ} (hlam : 0 < lam) (ht : 0 < t) (hx : x ≠ 0) :
    0 < meanTraitAhead lam t x := by
  rw [meanTraitAhead_def]
  exact Real.rpow_pos_of_pos (div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero hx))
    (by positivity)) _

/-- Mean trait behind the front at `frontPos lam t` equals `2 * lam * Real.sqrt t`. -/
theorem meanTraitBehind_frontPos {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    meanTraitBehind lam (frontPos lam t) = 2 * lam * Real.sqrt t := by
  refine (pow_left_inj₀ (meanTraitBehind_nonneg hlam _) (by positivity) (by decide : 5 ≠ 0)).mp ?_
  rw [meanTraitBehind_def, mul_pow]
  have h1 : (lam ^ ((4 : ℝ) / 5)) ^ 5 = lam ^ 4 := by
    simpa using rpow_div_pow_eq hlam 4 (n := 5) (by decide)
  have h2 : ((6 * frontPos lam t ^ 2) ^ ((1 : ℝ) / 5)) ^ 5 = 6 * frontPos lam t ^ 2 := by
    simpa using rpow_inv_pow_eq (x := 6 * frontPos lam t ^ 2) (by positivity) (n := 5) (by decide)
  rw [h1, h2, frontPos_def, mul_pow, sq_frontConst hlam]
  have ht_pow : (t ^ ((5 : ℝ) / 4)) ^ 2 = Real.sqrt t ^ 5 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 5,
      ← Real.rpow_mul ht, ← Real.rpow_mul ht]
    norm_num
  rw [ht_pow]; ring

/-- Mean trait ahead of the front at `frontPos lam t` equals `2 * lam * Real.sqrt t`. -/
theorem meanTraitAhead_frontPos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    meanTraitAhead lam t (frontPos lam t) = 2 * lam * Real.sqrt t := by
  refine (pow_left_inj₀ (meanTraitAhead_nonneg lam ht.le _) (by positivity)
    (by decide : 3 ≠ 0)).mp ?_
  rw [meanTraitAhead_def]
  have h1 : ((3 * lam ^ 2 * frontPos lam t ^ 2 / (2 * t)) ^ ((1 : ℝ) / 3)) ^ 3 =
      3 * lam ^ 2 * frontPos lam t ^ 2 / (2 * t) := by
    simpa using rpow_inv_pow_eq (x := 3 * lam ^ 2 * frontPos lam t ^ 2 / (2 * t))
      (by positivity) (n := 3) (by decide)
  rw [h1, frontPos_def, mul_pow, sq_frontConst hlam.le]
  have ht_pow : (t ^ ((5 : ℝ) / 4)) ^ 2 = Real.sqrt t ^ 5 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 5,
      ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
    norm_num
  have h2t : 2 * t = 2 * Real.sqrt t ^ 2 := by rw [Real.sq_sqrt ht.le]
  have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [ht_pow, h2t]; field_simp; norm_num

/-- Continuity of the asymptotic mean trait across the propagating front $x = X(t)$. -/
theorem meanTraitBehind_frontPos_eq_meanTraitAhead {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    meanTraitBehind lam (frontPos lam t) = meanTraitAhead lam t (frontPos lam t) := by
  rw [meanTraitBehind_frontPos hlam.le ht.le, meanTraitAhead_frontPos hlam ht]

/-- At $\lambda = 1/\sqrt{2}$, the front constant equals $4 (1 / 18)^{1/4}$. -/
theorem frontConst_inv_sqrt_two :
    frontConst (Real.sqrt 2)⁻¹ = 4 * ((1 : ℝ) / 18) ^ ((1 : ℝ) / 4) := by
  refine (pow_left_inj₀ (frontConst_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp ?_
  rw [frontConst_def, mul_pow, mul_pow, sqrt_pow_four (by positivity)]
  have h2 : (((1 : ℝ) / 18) ^ ((1 : ℝ) / 4)) ^ 4 = (1 : ℝ) / 18 := by
    simpa using rpow_inv_pow_eq (x := (1 : ℝ) / 18) (by positivity) (n := 4) (by decide)
  rw [h2, div_pow, inv_pow, Real.sq_sqrt zero_le_two]; norm_num

/-- At $\lambda = 1/\sqrt{2}$, the mean trait at the front $X(t)$ equals $\sqrt{2t}$ for `0 ≤ t`. -/
theorem meanTraitBehind_inv_sqrt_two_frontPos {t : ℝ} (ht : 0 ≤ t) :
    meanTraitBehind (Real.sqrt 2)⁻¹ (frontPos (Real.sqrt 2)⁻¹ t) = Real.sqrt (2 * t) := by
  rw [meanTraitBehind_frontPos (by positivity) ht, Real.sqrt_mul zero_le_two]
  have h2 : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp; exact (Real.sq_sqrt zero_le_two).symm
  rw [h2]

/-! ### 2. Exponential Prefactor & Monotonicity Ahead of the Front -/

/-- Dimensionless prefactor decay rate $c(z) = z^{4/3} - 1$. -/
noncomputable def prefactorRate (z : ℝ) : ℝ := z ^ ((4 : ℝ) / 3) - 1

theorem prefactorRate_def (z : ℝ) : prefactorRate z = z ^ ((4 : ℝ) / 3) - 1 := by rfl

@[simp, grind =] theorem prefactorRate_one : prefactorRate 1 = 0 := by simp [prefactorRate_def]

/-- `prefactorRate z` is strictly positive for all `z > 1`. -/
theorem prefactorRate_pos {z : ℝ} (hz : 1 < z) : 0 < prefactorRate z := by
  rw [prefactorRate_def, sub_pos]; exact Real.one_lt_rpow hz (by norm_num)

/-- `prefactorRate` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_prefactorRate : StrictMonoOn prefactorRate (Set.Ioi 1) := by
  intro z₁ hz₁ z₂ _ hzlt
  rw [prefactorRate_def, prefactorRate_def, sub_lt_sub_iff_right]
  exact Real.rpow_lt_rpow (zero_le_one.trans hz₁.le) hzlt (by norm_num)

/-- Exponential prefactor $\exp((1 - (x / X(t))^{4/3}) t)$ ahead of the front. -/
noncomputable def frontPrefactor (lam t x : ℝ) : ℝ :=
  Real.exp ((1 - (x / frontPos lam t) ^ ((4 : ℝ) / 3)) * t)

theorem frontPrefactor_def (lam t x : ℝ) :
    frontPrefactor lam t x = Real.exp ((1 - (x / frontPos lam t) ^ ((4 : ℝ) / 3)) * t) := by rfl

/-- Expression of `frontPrefactor` in terms of `prefactorRate (x / frontPos lam t)`. -/
theorem frontPrefactor_eq_exp_neg_prefactorRate (lam t x : ℝ) :
    frontPrefactor lam t x = Real.exp (-prefactorRate (x / frontPos lam t) * t) := by
  rw [frontPrefactor_def, prefactorRate_def]; congr 1; ring

/-- Strict positivity of `frontPrefactor lam t x`. -/
theorem frontPrefactor_pos (lam t x : ℝ) : 0 < frontPrefactor lam t x := Real.exp_pos _

/-- At `x = frontPos lam t`, `frontPrefactor lam t` equals `1` for `0 < lam` and `0 < t`. -/
@[simp, grind =]
theorem frontPrefactor_frontPos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    frontPrefactor lam t (frontPos lam t) = 1 := by
  rw [frontPrefactor_def, div_self (frontPos_pos hlam ht).ne', Real.one_rpow, sub_self, zero_mul,
    Real.exp_zero]

/-- For `0 < lam` and `0 < t`, `frontPrefactor lam t` is strictly decreasing on
`[frontPos lam t, ∞)`. -/
theorem strictAntiOn_frontPrefactor {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    StrictAntiOn (frontPrefactor lam t) (Set.Ici (frontPos lam t)) := by
  intro x₁ hx₁ x₂ _ hxlt
  rw [frontPrefactor_def, frontPrefactor_def, Real.exp_lt_exp]
  have hfp : 0 < frontPos lam t := frontPos_pos hlam ht
  have hrpow : (x₁ / frontPos lam t) ^ ((4 : ℝ) / 3) < (x₂ / frontPos lam t) ^ ((4 : ℝ) / 3) :=
    Real.rpow_lt_rpow (div_nonneg (hfp.le.trans hx₁) hfp.le)
      (div_lt_div_of_pos_right hxlt hfp) (by norm_num)
  exact mul_lt_mul_of_pos_right (sub_lt_sub_left hrpow 1) ht

/-! ### 3. Matched Leading Approximation & Unrescaled Discussion Formulas -/

/-- Matched leading-order large-time rescaled trait density approximation. -/
noncomputable def leadingFrontApprox (lam t x θ : ℝ) : ℝ :=
  if x ≤ frontPos lam t then
    Real.exp (-(θ - meanTraitBehind lam x) ^ 2 / (4 * lam ^ 2))
  else
    frontPrefactor lam t x * Real.exp (-(θ - meanTraitAhead lam t x) ^ 2 / (4 * lam ^ 2))

theorem leadingFrontApprox_def (lam t x θ : ℝ) :
    leadingFrontApprox lam t x θ =
      if x ≤ frontPos lam t then
        Real.exp (-(θ - meanTraitBehind lam x) ^ 2 / (4 * lam ^ 2))
      else
        frontPrefactor lam t x *
          Real.exp (-(θ - meanTraitAhead lam t x) ^ 2 / (4 * lam ^ 2)) := by rfl

/-- Behind-the-front evaluation of `leadingFrontApprox` for `x ≤ frontPos lam t`. -/
theorem leadingFrontApprox_of_le_frontPos {lam t x : ℝ} (hx : x ≤ frontPos lam t) (θ : ℝ) :
    leadingFrontApprox lam t x θ =
      Real.exp (-(θ - meanTraitBehind lam x) ^ 2 / (4 * lam ^ 2)) := by
  simp [leadingFrontApprox_def, hx]

/-- Ahead-of-front formula holds on the closed ray `x ≥ frontPos lam t` for `0 < lam`, `0 < t`. -/
theorem leadingFrontApprox_of_frontPos_le {lam t x : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hx : frontPos lam t ≤ x) (θ : ℝ) :
    leadingFrontApprox lam t x θ =
      frontPrefactor lam t x * Real.exp (-(θ - meanTraitAhead lam t x) ^ 2 / (4 * lam ^ 2)) := by
  rw [leadingFrontApprox_def]
  split_ifs with hle
  · obtain rfl := le_antisymm hle hx
    rw [frontPrefactor_frontPos hlam ht, one_mul,
      meanTraitBehind_frontPos_eq_meanTraitAhead hlam ht]
  · rfl

/-- Unrescaled physical front constant $\boldsymbol{y}_c = 4\sqrt{\lambda / 3}\,r^{3/4}$. -/
noncomputable def unrescaledFrontConst (r lam : ℝ) : ℝ :=
  4 * Real.sqrt (lam / 3) * r ^ ((3 : ℝ) / 4)

theorem unrescaledFrontConst_def (r lam : ℝ) :
    unrescaledFrontConst r lam = 4 * Real.sqrt (lam / 3) * r ^ ((3 : ℝ) / 4) := by rfl

/-- Unrescaled physical front position $\boldsymbol{X}(\boldsymbol{t}) =
\boldsymbol{y}_c\,\boldsymbol{t}^{5/4}$. -/
noncomputable def unrescaledFrontPos (r lam t : ℝ) : ℝ :=
  unrescaledFrontConst r lam * t ^ ((5 : ℝ) / 4)

theorem unrescaledFrontPos_def (r lam t : ℝ) :
    unrescaledFrontPos r lam t = unrescaledFrontConst r lam * t ^ ((5 : ℝ) / 4) := by rfl

/-- Cancellation of $\theta_{\min}$ in the unrescaled front constant:
$y_c(\lambda / \theta_{\min}) \sqrt{\theta_{\min} / r}\, r^{5/4} = 4\sqrt{\lambda / 3}\,r^{3/4}$. -/
theorem frontConst_div_mul_sqrt_mul_rpow {r θ_min lam : ℝ}
    (hr : 0 < r) (hθ : 0 < θ_min) (hlam : 0 ≤ lam) :
    frontConst (lam / θ_min) * Real.sqrt (θ_min / r) * r ^ ((5 : ℝ) / 4) =
      unrescaledFrontConst r lam := by
  have hlhs : 0 ≤ frontConst (lam / θ_min) * Real.sqrt (θ_min / r) * r ^ ((5 : ℝ) / 4) :=
    mul_nonneg (mul_nonneg (frontConst_nonneg _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hr.le _)
  refine (pow_left_inj₀ hlhs (by rw [unrescaledFrontConst_def]; positivity)
    (by decide : 4 ≠ 0)).mp ?_
  rw [frontConst_def, unrescaledFrontConst_def, mul_pow, mul_pow, mul_pow, mul_pow,
    sqrt_pow_four (by positivity), sqrt_pow_four (by positivity)]
  have hs3 : (4 * Real.sqrt (lam / 3)) ^ 4 = 4 ^ 4 * (lam / 3) ^ 2 := by
    rw [mul_pow, sqrt_pow_four (by positivity)]
  have hr5 : (r ^ ((5 : ℝ) / 4)) ^ 4 = r ^ 5 := rpow_div_pow_eq hr.le 5 (by decide)
  have hr3 : (r ^ ((3 : ℝ) / 4)) ^ 4 = r ^ 3 := rpow_div_pow_eq hr.le 3 (by decide)
  norm_num at hr5 hr3
  rw [hs3, hr5, hr3]
  have hr0 : r ≠ 0 := hr.ne'
  have hθ0 : θ_min ≠ 0 := hθ.ne'
  field_simp

/-- Special value of `unrescaledFrontConst` at $r = 1/10$ and $\lambda = 1/\sqrt{2}$. -/
theorem unrescaledFrontConst_one_tenth_inv_sqrt_two :
    unrescaledFrontConst (1 / 10) (Real.sqrt 2)⁻¹ =
      2 / (Real.sqrt 3 * (5 : ℝ) ^ ((3 : ℝ) / 4)) := by
  refine (pow_left_inj₀ (by rw [unrescaledFrontConst_def]; positivity) (by positivity)
    (by decide : 4 ≠ 0)).mp ?_
  rw [unrescaledFrontConst_def, mul_pow, mul_pow, div_pow, mul_pow,
    sqrt_pow_four (by positivity), sqrt_pow_four (by positivity)]
  have h10 : (((1 : ℝ) / 10) ^ ((3 : ℝ) / 4)) ^ 4 = ((1 : ℝ) / 10) ^ 3 :=
    rpow_div_pow_eq (by positivity) 3 (by decide)
  have h5 : ((5 : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = (5 : ℝ) ^ 3 :=
    rpow_div_pow_eq (by positivity) 3 (by decide)
  norm_num at h10 h5
  rw [h10, h5, div_pow, inv_pow, Real.sq_sqrt zero_le_two]; norm_num

/-- Special value of `unrescaledFrontConst` at $r = 1$ and $\lambda = 1$. -/
theorem unrescaledFrontConst_one_one : unrescaledFrontConst 1 1 = 4 / Real.sqrt 3 := by
  rw [unrescaledFrontConst_def, Real.one_rpow, mul_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
  ring

/-- Unrescaled leading-order physical density approximation on `(0, ∞) × ℝ × ℝ`. -/
noncomputable def unrescaledLeadingFrontApprox (r K θ_min lam t x θ : ℝ) : ℝ :=
  (K / θ_min) *
    if x ≤ unrescaledFrontPos r lam t then
      Real.exp (-(θ - lam ^ ((4 : ℝ) / 5) * (6 * r * x ^ 2) ^ ((1 : ℝ) / 5)) ^ 2 / (4 * lam ^ 2))
    else
      Real.exp (r * t - (9 * x ^ 4 / (256 * lam ^ 2 * t ^ 2)) ^ ((1 : ℝ) / 3)) *
        Real.exp (-(θ - meanTraitAhead lam t x) ^ 2 / (4 * lam ^ 2))

theorem unrescaledLeadingFrontApprox_def (r K θ_min lam t x θ : ℝ) :
    unrescaledLeadingFrontApprox r K θ_min lam t x θ =
      (K / θ_min) *
        if x ≤ unrescaledFrontPos r lam t then
          Real.exp
            (-(θ - lam ^ ((4 : ℝ) / 5) * (6 * r * x ^ 2) ^ ((1 : ℝ) / 5)) ^ 2 / (4 * lam ^ 2))
        else
          Real.exp (r * t - (9 * x ^ 4 / (256 * lam ^ 2 * t ^ 2)) ^ ((1 : ℝ) / 3)) *
            Real.exp (-(θ - meanTraitAhead lam t x) ^ 2 / (4 * lam ^ 2)) := by rfl

private lemma mul_meanTraitBehind_rescaled {r θ_min lam : ℝ}
    (hr : 0 < r) (hθ : 0 < θ_min) (hlam : 0 ≤ lam) (x : ℝ) :
    θ_min * meanTraitBehind (lam / θ_min) (Real.sqrt (r / θ_min) * x) =
      lam ^ ((4 : ℝ) / 5) * (6 * r * x ^ 2) ^ ((1 : ℝ) / 5) := by
  refine (pow_left_inj₀ (mul_nonneg hθ.le (meanTraitBehind_nonneg (by positivity) _))
    (by positivity) (by decide : 5 ≠ 0)).mp ?_
  rw [meanTraitBehind_def, mul_pow, mul_pow]
  have h1 : ((lam / θ_min) ^ ((4 : ℝ) / 5)) ^ 5 = (lam / θ_min) ^ 4 := by
    simpa using rpow_div_pow_eq (div_nonneg hlam hθ.le) 4 (n := 5) (by decide)
  have h2 : ((6 * (Real.sqrt (r / θ_min) * x) ^ 2) ^ ((1 : ℝ) / 5)) ^ 5 =
      6 * (Real.sqrt (r / θ_min) * x) ^ 2 := by
    simpa using rpow_inv_pow_eq (x := 6 * (Real.sqrt (r / θ_min) * x) ^ 2)
      (by positivity) (n := 5) (by decide)
  have h3 : (lam ^ ((4 : ℝ) / 5)) ^ 5 = lam ^ 4 := by
    simpa using rpow_div_pow_eq hlam 4 (n := 5) (by decide)
  have h4 : ((6 * r * x ^ 2) ^ ((1 : ℝ) / 5)) ^ 5 = 6 * r * x ^ 2 := by
    simpa using rpow_inv_pow_eq (x := 6 * r * x ^ 2) (by positivity) (n := 5) (by decide)
  rw [h1, h2, mul_pow, Real.sq_sqrt (by positivity), mul_pow, h3, h4]
  have hθ0 : θ_min ≠ 0 := hθ.ne'
  field_simp

private lemma mul_meanTraitAhead_rescaled {r θ_min lam t : ℝ}
    (hr : 0 < r) (hθ : 0 < θ_min) (ht : 0 < t) (x : ℝ) :
    θ_min * meanTraitAhead (lam / θ_min) (r * t) (Real.sqrt (r / θ_min) * x) =
      meanTraitAhead lam t x := by
  refine (pow_left_inj₀ (mul_nonneg hθ.le (meanTraitAhead_nonneg _ (mul_pos hr ht).le _))
    (meanTraitAhead_nonneg _ ht.le _) (by decide : 3 ≠ 0)).mp ?_
  rw [meanTraitAhead_def, meanTraitAhead_def, mul_pow]
  have h1 : ((3 * (lam / θ_min) ^ 2 * (Real.sqrt (r / θ_min) * x) ^ 2 / (2 * (r * t))) ^
      ((1 : ℝ) / 3)) ^ 3 =
      3 * (lam / θ_min) ^ 2 * (Real.sqrt (r / θ_min) * x) ^ 2 / (2 * (r * t)) := by
    simpa using rpow_inv_pow_eq
      (x := 3 * (lam / θ_min) ^ 2 * (Real.sqrt (r / θ_min) * x) ^ 2 / (2 * (r * t)))
      (by positivity) (n := 3) (by decide)
  have h2 : ((3 * lam ^ 2 * x ^ 2 / (2 * t)) ^ ((1 : ℝ) / 3)) ^ 3 =
      3 * lam ^ 2 * x ^ 2 / (2 * t) := by
    simpa using rpow_inv_pow_eq (x := 3 * lam ^ 2 * x ^ 2 / (2 * t))
      (by positivity) (n := 3) (by decide)
  rw [h1, h2, mul_pow, Real.sq_sqrt (by positivity)]
  have hr0 : r ≠ 0 := hr.ne'
  have hθ0 : θ_min ≠ 0 := hθ.ne'
  have ht0 : t ≠ 0 := ht.ne'
  field_simp

private lemma sqrt_mul_frontPos_rescaled {r θ_min lam t : ℝ}
    (hr : 0 < r) (hθ : 0 < θ_min) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    Real.sqrt (θ_min / r) * frontPos (lam / θ_min) (r * t) = unrescaledFrontPos r lam t := by
  rw [frontPos_def, unrescaledFrontPos_def, Real.mul_rpow hr.le ht,
    ← frontConst_div_mul_sqrt_mul_rpow hr hθ hlam]; ring

private lemma rescaled_front_le_iff {r θ_min lam t : ℝ}
    (hr : 0 < r) (hθ : 0 < θ_min) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (x : ℝ) :
    Real.sqrt (r / θ_min) * x ≤ frontPos (lam / θ_min) (r * t) ↔
      x ≤ unrescaledFrontPos r lam t := by
  rw [← mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (div_pos hθ hr)),
    sqrt_div_mul_sqrt_div hθ hr x, sqrt_mul_frontPos_rescaled hr hθ hlam ht]

private lemma frontPrefactor_rescaled_eq {r θ_min lam t x : ℝ}
    (hr : 0 < r) (hθ : 0 < θ_min) (hlam : 0 < lam) (ht : 0 < t) (hx : 0 ≤ x) :
    frontPrefactor (lam / θ_min) (r * t) (Real.sqrt (r / θ_min) * x) =
      Real.exp (r * t - (9 * x ^ 4 / (256 * lam ^ 2 * t ^ 2)) ^ ((1 : ℝ) / 3)) := by
  rw [frontPrefactor_def]; congr 1
  have hfp_pos : 0 < frontPos (lam / θ_min) (r * t) :=
    frontPos_pos (div_pos hlam hθ) (mul_pos hr ht)
  have hsq_pos : 0 < Real.sqrt (θ_min / r) := Real.sqrt_pos.mpr (div_pos hθ hr)
  have hufp_eq := sqrt_mul_frontPos_rescaled hr hθ hlam.le ht.le
  have hufp_pos : 0 < unrescaledFrontPos r lam t := by rw [← hufp_eq]; positivity
  have hratio : Real.sqrt (r / θ_min) * x / frontPos (lam / θ_min) (r * t) =
      x / unrescaledFrontPos r lam t := by
    rw [div_eq_div_iff hfp_pos.ne' hufp_pos.ne', ← hufp_eq]
    calc
      Real.sqrt (r / θ_min) * x * (Real.sqrt (θ_min / r) * frontPos (lam / θ_min) (r * t))
        = (Real.sqrt (θ_min / r) * (Real.sqrt (r / θ_min) * x)) *
            frontPos (lam / θ_min) (r * t) := by ring
      _ = x * frontPos (lam / θ_min) (r * t) := by rw [sqrt_div_mul_sqrt_div hθ hr x]
  rw [hratio]
  have hpow : (x / unrescaledFrontPos r lam t) ^ ((4 : ℝ) / 3) * (r * t) =
      (9 * x ^ 4 / (256 * lam ^ 2 * t ^ 2)) ^ ((1 : ℝ) / 3) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp ?_
    rw [mul_pow]
    have h1 : ((x / unrescaledFrontPos r lam t) ^ ((4 : ℝ) / 3)) ^ 3 =
        (x / unrescaledFrontPos r lam t) ^ 4 := by
      simpa using rpow_div_pow_eq (div_nonneg hx hufp_pos.le) 4 (n := 3) (by decide)
    have h2 : ((9 * x ^ 4 / (256 * lam ^ 2 * t ^ 2)) ^ ((1 : ℝ) / 3)) ^ 3 =
        9 * x ^ 4 / (256 * lam ^ 2 * t ^ 2) := by
      simpa using rpow_inv_pow_eq (x := 9 * x ^ 4 / (256 * lam ^ 2 * t ^ 2))
        (by positivity) (n := 3) (by decide)
    rw [h1, h2, div_pow]
    have hufp4 : unrescaledFrontPos r lam t ^ 4 = 256 * (lam / 3) ^ 2 * r ^ 3 * t ^ 5 := by
      rw [unrescaledFrontPos_def, unrescaledFrontConst_def, mul_pow, mul_pow, mul_pow,
        sqrt_pow_four (by positivity)]
      have hr3 : (r ^ ((3 : ℝ) / 4)) ^ 4 = r ^ 3 := rpow_div_pow_eq hr.le 3 (n := 4) (by decide)
      have ht5 : (t ^ ((5 : ℝ) / 4)) ^ 4 = t ^ 5 := rpow_div_pow_eq ht.le 5 (n := 4) (by decide)
      norm_num at hr3 ht5
      rw [hr3, ht5]; ring
    rw [hufp4]
    have hr0 : r ≠ 0 := hr.ne'
    have hlam0 : lam ≠ 0 := hlam.ne'
    have ht0 : t ≠ 0 := ht.ne'
    field_simp; norm_num
  linarith

/-- Unrescaling `leadingFrontApprox (lam / θ_min)` yields `unrescaledLeadingFrontApprox`. -/
theorem unrescaleDensity_leadingFrontApprox_eq {r K θ_min lam t : ℝ}
    (hr : 0 < r) (hθ : 0 < θ_min) (hlam : 0 < lam) (ht : 0 < t) (x θ : ℝ) :
    unrescaleDensity r K θ_min (leadingFrontApprox (lam / θ_min)) t x θ =
      unrescaledLeadingFrontApprox r K θ_min lam t x θ := by
  rw [unrescaleDensity_def, leadingFrontApprox_def, unrescaledLeadingFrontApprox_def]; congr 1
  by_cases hx : x ≤ unrescaledFrontPos r lam t
  · have hx' : Real.sqrt (r / θ_min) * x ≤ frontPos (lam / θ_min) (r * t) :=
      (rescaled_front_le_iff hr hθ hlam.le ht.le x).mpr hx
    simp only [hx, hx', ↓reduceIte]
    rw [quad_rescaled_div hθ.ne' hlam.ne', mul_meanTraitBehind_rescaled hr hθ hlam.le x]
  · have hx' : ¬ Real.sqrt (r / θ_min) * x ≤ frontPos (lam / θ_min) (r * t) :=
      mt (rescaled_front_le_iff hr hθ hlam.le ht.le x).mp hx
    simp only [hx, hx', ↓reduceIte]
    have hufp_pos : 0 < unrescaledFrontPos r lam t := by
      rw [← sqrt_mul_frontPos_rescaled hr hθ hlam.le ht.le]
      exact mul_pos (Real.sqrt_pos.mpr (div_pos hθ hr))
        (frontPos_pos (div_pos hlam hθ) (mul_pos hr ht))
    rw [frontPrefactor_rescaled_eq hr hθ hlam ht (hufp_pos.trans (not_le.mp hx)).le,
      quad_rescaled_div hθ.ne' hlam.ne', mul_meanTraitAhead_rescaled hr hθ ht x]

/-! ### 4. Truncated Gaussian Initial Condition & Median Front Position -/

/-- Truncated Gaussian initial condition
$f(0, x, \theta) = \sqrt{2 / \pi}\,\exp(-(x^2 + (1 - \theta)^2) / 2)\,\mathbf{1}_{\theta \ge 1}$. -/
noncomputable def truncatedGaussianIC (x θ : ℝ) : ℝ :=
  if 1 ≤ θ then Real.sqrt (2 / Real.pi) * Real.exp (-(x ^ 2 + (1 - θ) ^ 2) / 2) else 0

theorem truncatedGaussianIC_def (x θ : ℝ) :
    truncatedGaussianIC x θ =
      if 1 ≤ θ then Real.sqrt (2 / Real.pi) * Real.exp (-(x ^ 2 + (1 - θ) ^ 2) / 2) else 0 := by
  rfl

/-- On the viable trait domain `1 ≤ θ`, `truncatedGaussianIC` evaluates to the half-Gaussian
product profile. -/
theorem truncatedGaussianIC_of_one_le {x θ : ℝ} (hθ : 1 ≤ θ) :
    truncatedGaussianIC x θ = Real.sqrt (2 / Real.pi) * Real.exp (-(x ^ 2 + (1 - θ) ^ 2) / 2) := by
  simp [truncatedGaussianIC_def, hθ]

/-- Below the trait threshold `θ < 1`, `truncatedGaussianIC x θ` vanishes. -/
theorem truncatedGaussianIC_of_lt_one {x θ : ℝ} (hθ : θ < 1) :
    truncatedGaussianIC x θ = 0 := by
  simp [truncatedGaussianIC_def, not_le.mpr hθ]

@[simp, grind =] theorem truncatedGaussianIC_neg_x (x θ : ℝ) :
    truncatedGaussianIC (-x) θ = truncatedGaussianIC x θ := by simp [truncatedGaussianIC_def]

/-- `truncatedGaussianIC x θ` is everywhere nonnegative. -/
theorem truncatedGaussianIC_nonneg (x θ : ℝ) : 0 ≤ truncatedGaussianIC x θ := by
  rw [truncatedGaussianIC_def]; split_ifs <;> [positivity; exact le_rfl]

/-- Strict positivity of `truncatedGaussianIC x θ` for `1 ≤ θ`. -/
theorem truncatedGaussianIC_pos {x θ : ℝ} (hθ : 1 ≤ θ) : 0 < truncatedGaussianIC x θ := by
  rw [truncatedGaussianIC_of_one_le hθ]; positivity

/-- `truncatedGaussianIC x` is integrable on `Set.Ioi 1`. -/
theorem integrableOn_truncatedGaussianIC (x : ℝ) :
    IntegrableOn (truncatedGaussianIC x) (Set.Ioi 1) := by
  have hg : Integrable (fun θ : ℝ ↦
      (Real.sqrt (2 / Real.pi) * Real.exp (-x ^ 2 / 2)) *
        Real.exp (-(1 / 2 : ℝ) * (θ - 1) ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right 1).const_mul _
  refine hg.integrableOn.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [truncatedGaussianIC_of_one_le hθ.out.le, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Exact initial local population size $\int_1^\infty f(0, x, \theta)\,\mathrm{d}\theta =
\exp(-x^2 / 2)$ for `truncatedGaussianIC`. -/
theorem integral_truncatedGaussianIC (x : ℝ) :
    ∫ θ in Set.Ioi (1 : ℝ), truncatedGaussianIC x θ = Real.exp (-x ^ 2 / 2) := by
  have hcongr : ∫ θ in Set.Ioi (1 : ℝ), truncatedGaussianIC x θ =
      ∫ θ in Set.Ioi (1 : ℝ),
        (Real.sqrt (2 / Real.pi) * Real.exp (-x ^ 2 / 2)) *
          Real.exp (-(1 / 2 : ℝ) * (θ - 1) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
    rw [truncatedGaussianIC_of_one_le hθ.out.le, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hcongr, integral_const_mul]
  have hshift : ∫ θ in Set.Ioi (1 : ℝ), Real.exp (-(1 / 2 : ℝ) * (θ - 1) ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    symm
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_sub_right_eq_self _ (1 : ℝ)]
    congr 1; ext θ
    by_cases hθ : 1 < θ
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (sub_pos.mpr hθ)),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hθ)]
    · rw [Set.indicator_of_notMem (by simp [sub_pos, hθ]),
        Set.indicator_of_notMem (by simp [hθ])]
  rw [hshift, integral_gaussian_Ioi (1 / 2)]
  have hpi : Real.sqrt (2 / Real.pi) * (Real.sqrt (Real.pi / (1 / 2)) / 2) = 1 := by
    rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, ← mul_div_assoc,
      ← Real.sqrt_mul (by positivity)]
    have hcancel : (2 / Real.pi) * (2 * Real.pi) = (2 : ℝ) ^ 2 := by
      have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [hcancel, Real.sqrt_sq zero_le_two, div_self two_ne_zero]
  linear_combination Real.exp (-x ^ 2 / 2) * hpi

@[simp, grind =] theorem rescaledPopSize_truncatedGaussianIC (t x : ℝ) :
    rescaledPopSize (fun _ ↦ truncatedGaussianIC) t x = Real.exp (-x ^ 2 / 2) := by
  rw [rescaledPopSize_def]; exact integral_truncatedGaussianIC x

/-- Median front position $X_{1/2}(t) = \sup\{x \in \mathbb{R} \mid \varrho(t, x) = 1/2\}$. -/
noncomputable def medianFrontPos (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup {x : ℝ | rescaledPopSize f t x = 1 / 2}

theorem medianFrontPos_def (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    medianFrontPos f t = sSup {x : ℝ | rescaledPopSize f t x = 1 / 2} := by rfl

/-- Lower bound on `medianFrontPos` when the level-$1/2$ set is bounded above. -/
theorem le_medianFrontPos {f : ℝ → ℝ → ℝ → ℝ} {t x : ℝ}
    (hbdd : BddAbove {x' : ℝ | rescaledPopSize f t x' = 1 / 2})
    (hx : rescaledPopSize f t x = 1 / 2) : x ≤ medianFrontPos f t :=
  le_csSup hbdd hx

/-- Upper bound on `medianFrontPos` when the level-$1/2$ set is nonempty. -/
theorem medianFrontPos_le {f : ℝ → ℝ → ℝ → ℝ} {t b : ℝ}
    (hne : {x' : ℝ | rescaledPopSize f t x' = 1 / 2}.Nonempty)
    (hb : ∀ x', rescaledPopSize f t x' = 1 / 2 → x' ≤ b) : medianFrontPos f t ≤ b :=
  csSup_le hne hb

/-- Exact median front position $\sqrt{2\log 2}$ of `truncatedGaussianIC` at time `0`. -/
theorem medianFrontPos_truncatedGaussianIC :
    medianFrontPos (fun _ ↦ truncatedGaussianIC) 0 = Real.sqrt (2 * Real.log 2) := by
  have hlog_nonneg : 0 ≤ 2 * Real.log 2 :=
    mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))
  have hmem : Real.sqrt (2 * Real.log 2) ∈
      {x : ℝ | rescaledPopSize (fun _ ↦ truncatedGaussianIC) 0 x = 1 / 2} := by
    simp only [Set.mem_ofPred_eq, rescaledPopSize_truncatedGaussianIC, Real.sq_sqrt hlog_nonneg]
    rw [show -(2 * Real.log 2) / 2 = -Real.log 2 by ring, Real.exp_neg, Real.exp_log zero_lt_two,
      one_div]
  have hub : ∀ x ∈ {x : ℝ | rescaledPopSize (fun _ ↦ truncatedGaussianIC) 0 x = 1 / 2},
      x ≤ Real.sqrt (2 * Real.log 2) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, rescaledPopSize_truncatedGaussianIC] at hx
    have hlog_eq : -x ^ 2 / 2 = -Real.log 2 := Real.exp_injective <| by
      rw [hx, Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    calc
      x ≤ |x| := le_abs_self x
      _ = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
      _ = Real.sqrt (2 * Real.log 2) := by rw [show x ^ 2 = 2 * Real.log 2 by linarith]
  exact le_antisymm
    (medianFrontPos_le ⟨Real.sqrt (2 * Real.log 2), hmem⟩ hub)
    (le_medianFrontPos ⟨Real.sqrt (2 * Real.log 2), hub⟩ hmem)

/-! ### 5. Large-Time Sexual Front Asymptotics Conjecture -/

/-- Scaled open interval $s \cdot (1 - \delta, 1 + \delta) = (s(1 - \delta), s(1 + \delta))$. -/
def scaledInterval (scale δ : ℝ) : Set ℝ := Set.Ioo (scale * (1 - δ)) (scale * (1 + δ))

theorem scaledInterval_def (scale δ : ℝ) :
    scaledInterval scale δ = Set.Ioo (scale * (1 - δ)) (scale * (1 + δ)) := by rfl

@[simp, grind =] theorem mem_scaledInterval_iff {scale δ θ : ℝ} :
    θ ∈ scaledInterval scale δ ↔ scale * (1 - δ) < θ ∧ θ < scale * (1 + δ) := by rfl

/-- For `0 < scale`, `scaledInterval scale δ` equals `(scale * ·) '' Set.Ioo (1 - δ) (1 + δ)`. -/
theorem scaledInterval_eq_image {scale : ℝ} (hscale : 0 < scale) (δ : ℝ) :
    scaledInterval scale δ = (scale * ·) '' Set.Ioo (1 - δ) (1 + δ) := by
  ext θ
  simp only [mem_scaledInterval_iff, Set.mem_image, Set.mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨θ / scale, ⟨(lt_div_iff₀' hscale).mpr h1, (div_lt_iff₀' hscale).mpr h2⟩,
    mul_div_cancel₀ θ hscale.ne'⟩,
    fun ⟨u, ⟨hu1, hu2⟩, h⟩ ↦ h ▸ ⟨mul_lt_mul_of_pos_left hu1 hscale,
      mul_lt_mul_of_pos_left hu2 hscale⟩⟩

/-- For `0 < scale` and `0 < δ`, `scale ∈ scaledInterval scale δ`. -/
theorem self_mem_scaledInterval {scale δ : ℝ} (hscale : 0 < scale) (hδ : 0 < δ) :
    scale ∈ scaledInterval scale δ :=
  ⟨by nlinarith, by nlinarith⟩

/-- Object-level large-time asymptotic approximation predicate for a rescaled trait density `f` on
the physical trait domain `θ > 1`, with quadratic-in-$|J|$ remainder bounds $|J| = 2\delta$ behind
and ahead of `frontPos lam t`. -/
def SatisfiesSexualFrontAsymptotics (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ δ₀ > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
    ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ T₀ > 0, ∀ t ≥ T₀,
      (∀ x ≤ frontPos lam t, ∀ θ ∈ scaledInterval (meanTraitBehind lam x) δ, 1 < θ →
        ∃ R : ℝ, |R| ≤ C₁ * (2 * δ) ^ 2 ∧
          f t x θ = Real.exp (-(θ - meanTraitBehind lam x) ^ 2 / (4 * lam ^ 2) + R)) ∧
      (∀ x ≥ frontPos lam t, ∀ θ ∈ scaledInterval (meanTraitAhead lam t x) δ, 1 < θ →
        ∃ R : ℝ, |R| ≤ C₂ * (2 * δ) ^ 2 * (x ^ ((8 : ℝ) / 3) / t ^ ((10 : ℝ) / 3)) ∧
          f t x θ = frontPrefactor lam t x *
            Real.exp (-(θ - meanTraitAhead lam t x) ^ 2 / (4 * lam ^ 2) + R))

theorem satisfiesSexualFrontAsymptotics_def (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesSexualFrontAsymptotics lam f =
      (∃ δ₀ > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
        ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ T₀ > 0, ∀ t ≥ T₀,
          (∀ x ≤ frontPos lam t, ∀ θ ∈ scaledInterval (meanTraitBehind lam x) δ, 1 < θ →
            ∃ R : ℝ, |R| ≤ C₁ * (2 * δ) ^ 2 ∧
              f t x θ = Real.exp (-(θ - meanTraitBehind lam x) ^ 2 / (4 * lam ^ 2) + R)) ∧
          (∀ x ≥ frontPos lam t, ∀ θ ∈ scaledInterval (meanTraitAhead lam t x) δ, 1 < θ →
            ∃ R : ℝ, |R| ≤ C₂ * (2 * δ) ^ 2 * (x ^ ((8 : ℝ) / 3) / t ^ ((10 : ℝ) / 3)) ∧
              f t x θ = frontPrefactor lam t x *
                Real.exp (-(θ - meanTraitAhead lam t x) ^ 2 / (4 * lam ^ 2) + R))) := by rfl

@[simp, grind =]
theorem satisfiesSexualFrontAsymptotics_iff (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesSexualFrontAsymptotics lam f ↔
      ∃ δ₀ > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
        ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ T₀ > 0, ∀ t ≥ T₀,
          (∀ x ≤ frontPos lam t, ∀ θ ∈ scaledInterval (meanTraitBehind lam x) δ, 1 < θ →
            ∃ R : ℝ, |R| ≤ C₁ * (2 * δ) ^ 2 ∧
              f t x θ = Real.exp (-(θ - meanTraitBehind lam x) ^ 2 / (4 * lam ^ 2) + R)) ∧
          (∀ x ≥ frontPos lam t, ∀ θ ∈ scaledInterval (meanTraitAhead lam t x) δ, 1 < θ →
            ∃ R : ℝ, |R| ≤ C₂ * (2 * δ) ^ 2 * (x ^ ((8 : ℝ) / 3) / t ^ ((10 : ℝ) / 3)) ∧
              f t x θ = frontPrefactor lam t x *
                Real.exp (-(θ - meanTraitAhead lam t x) ^ 2 / (4 * lam ^ 2) + R)) := by rfl

/-- Compact-support predicate on the initial condition `(x, θ) ↦ f 0 x θ`. -/
def IsCompactlySupportedIC (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  HasCompactSupport (fun p : ℝ × ℝ ↦ f 0 p.1 p.2)

theorem isCompactlySupportedIC_def (f : ℝ → ℝ → ℝ → ℝ) :
    IsCompactlySupportedIC f = HasCompactSupport (fun p : ℝ × ℝ ↦ f 0 p.1 p.2) := by rfl

@[simp, grind =] theorem isCompactlySupportedIC_iff (f : ℝ → ℝ → ℝ → ℝ) :
    IsCompactlySupportedIC f ↔ HasCompactSupport (fun p : ℝ × ℝ ↦ f 0 p.1 p.2) := by rfl

/-- Open conjecture on accelerating front propagation of sexually reproducing populations with
dispersive trait evolution: for `0 < lam`, every nonnegative rescaled density `f` on `t ≥ 0`,
`x ∈ ℝ`, `θ > 1` that is right-continuous at `t = 0`, has compactly supported initial data, and
solves the rescaled PDE satisfies `SatisfiesSexualFrontAsymptotics lam f`. -/
def SexualFrontConjecture : Prop :=
  ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ f : ℝ → ℝ → ℝ → ℝ,
    (∀ t ≥ 0, ∀ x : ℝ, ∀ θ > 1, 0 ≤ f t x θ) →
    (∀ x : ℝ, ∀ θ > 1, ContinuousWithinAt (fun t' ↦ f t' x θ) (Set.Ici 0) 0) →
    IsCompactlySupportedIC f → IsRescaledPDESolution lam f →
      SatisfiesSexualFrontAsymptotics lam f

theorem sexualFrontConjecture_def :
    SexualFrontConjecture =
      (∀ ⦃lam : ℝ⦄, 0 < lam → ∀ f : ℝ → ℝ → ℝ → ℝ,
        (∀ t ≥ 0, ∀ x : ℝ, ∀ θ > 1, 0 ≤ f t x θ) →
        (∀ x : ℝ, ∀ θ > 1, ContinuousWithinAt (fun t' ↦ f t' x θ) (Set.Ici 0) 0) →
        IsCompactlySupportedIC f → IsRescaledPDESolution lam f →
          SatisfiesSexualFrontAsymptotics lam f) := by rfl

theorem sexualFrontConjecture_iff :
    SexualFrontConjecture ↔
      ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ f : ℝ → ℝ → ℝ → ℝ,
        (∀ t ≥ 0, ∀ x : ℝ, ∀ θ > 1, 0 ≤ f t x θ) →
        (∀ x : ℝ, ∀ θ > 1, ContinuousWithinAt (fun t' ↦ f t' x θ) (Set.Ici 0) 0) →
        IsCompactlySupportedIC f → IsRescaledPDESolution lam f →
          SatisfiesSexualFrontAsymptotics lam f := by rfl

/-! #### Conditional Consequences and Unconditional Witnesses -/

private lemma tendsto_one_of_eventually_eq_exp_abs_le_sq {g : ℝ → ℝ} {δ₀ M : ℝ}
    (hδ₀ : 0 < δ₀) (hM : 0 ≤ M)
    (hg : ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ᶠ t in Filter.atTop, ∃ R : ℝ, |R| ≤ M * (2 * δ) ^ 2 ∧ g t = Real.exp R) :
    Filter.Tendsto g Filter.atTop (nhds 1) := by
  have hpos : ∀ᶠ t in Filter.atTop, 0 < g t :=
    (hg δ₀ hδ₀ le_rfl).mono fun _ ⟨R, _, hval⟩ ↦ hval.symm ▸ Real.exp_pos R
  have hlog : Filter.Tendsto (fun t ↦ Real.log (g t)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hM1 : 0 < M + 1 := by linarith [hM]
    let δ : ℝ := min δ₀ (Real.sqrt (ε / (8 * (M + 1))))
    have hδ_pos : 0 < δ := lt_min hδ₀ (Real.sqrt_pos.mpr (by positivity))
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hg δ hδ_pos (min_le_left _ _))
    refine ⟨T, fun t ht ↦ ?_⟩
    obtain ⟨R, hR, hval⟩ := hT t ht
    have hδ_sq : δ ^ 2 ≤ ε / (8 * (M + 1)) :=
      (pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    rw [Real.dist_eq, sub_zero, hval, Real.log_exp]
    calc
      |R| ≤ M * (2 * δ) ^ 2 := hR
      _ ≤ 4 * (M + 1) * δ ^ 2 := by nlinarith [sq_nonneg δ]
      _ ≤ 4 * (M + 1) * (ε / (8 * (M + 1))) :=
        mul_le_mul_of_nonneg_left hδ_sq (by positivity)
      _ = ε / 2 := by have : M + 1 ≠ 0 := hM1.ne'; field_simp; ring
      _ < ε := half_lt_self hε
  have hexp : Filter.Tendsto (fun t ↦ Real.exp (Real.log (g t))) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog
  exact hexp.congr' (hpos.mono fun _ ht ↦ Real.exp_log ht)

private lemma mul_frontPos_rpow_div {lam c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t) :
    (c * frontPos lam t) ^ ((8 : ℝ) / 3) / t ^ ((10 : ℝ) / 3) =
      (c * frontConst lam) ^ ((8 : ℝ) / 3) := by
  rw [frontPos_def, ← mul_assoc,
    Real.mul_rpow (mul_nonneg hc (frontConst_nonneg lam)) (Real.rpow_nonneg ht.le _),
    ← Real.rpow_mul ht.le, show ((5 : ℝ) / 4) * ((8 : ℝ) / 3) = (10 : ℝ) / 3 by norm_num,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht _).ne']

private lemma one_lt_two_mul_sqrt_of_inv_sq_le {lam t : ℝ} (hlam : 0 < lam) (ht_pos : 0 < t)
    (ht : lam⁻¹ ^ 2 ≤ t) : 1 < 2 * lam * Real.sqrt t := by
  have hsqrt : lam⁻¹ ≤ Real.sqrt t :=
    (Real.sqrt_sq (inv_nonneg.mpr hlam.le)).symm.trans_le (Real.sqrt_le_sqrt ht)
  have h1 : 1 ≤ lam * Real.sqrt t := by
    simpa [mul_inv_cancel₀ hlam.ne'] using mul_le_mul_of_nonneg_left hsqrt hlam.le
  have hpos : 0 < lam * Real.sqrt t := mul_pos hlam (Real.sqrt_pos.mpr ht_pos)
  linarith

/-- Conditional behind-the-front peak convergence: if `SatisfiesSexualFrontAsymptotics lam f` holds
with `0 < lam`, then at every spatial position `x` whose asymptotic mean trait lies in `(1, ∞)`
(`1 < meanTraitBehind lam x`), `f t x (meanTraitBehind lam x) → 1` as `t → ∞`. -/
theorem tendsto_peak_behind_of_satisfiesSexualFrontAsymptotics {lam x : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hlam : 0 < lam) (hf : SatisfiesSexualFrontAsymptotics lam f)
    (hx1 : 1 < meanTraitBehind lam x) :
    Filter.Tendsto (fun t ↦ f t x (meanTraitBehind lam x)) Filter.atTop (nhds 1) := by
  rcases hf with ⟨δ₀, hδ₀, C₁, hC₁, _, _, happrox⟩
  have hfp : Filter.Tendsto (frontPos lam) Filter.atTop Filter.atTop := by
    rw [funext (frontPos_def lam)]
    exact Filter.Tendsto.const_mul_atTop (frontConst_pos hlam)
      (tendsto_rpow_atTop (by norm_num))
  refine tendsto_one_of_eventually_eq_exp_abs_le_sq hδ₀ hC₁ fun δ hδ hδ_le ↦ ?_
  obtain ⟨T₀, _, hT₀⟩ := happrox δ hδ hδ_le
  refine ((Filter.eventually_ge_atTop T₀).and (hfp.eventually_ge_atTop x)).mono
    fun t ⟨ht, hx⟩ ↦ ?_
  obtain ⟨R, hR, hval⟩ := (hT₀ t ht).1 x hx _
    (self_mem_scaledInterval (zero_lt_one.trans hx1) hδ) hx1
  exact ⟨R, hR, by simpa using hval⟩

/-- Conditional ahead-of-front normalized peak convergence: if
`SatisfiesSexualFrontAsymptotics lam f` holds with `0 < lam`, then along every ray
`c * frontPos lam t` with `1 ≤ c`, the ratio of `f` at `meanTraitAhead` to `frontPrefactor` tends
to `1` as `t → ∞`. -/
theorem tendsto_peak_ahead_div_of_satisfiesSexualFrontAsymptotics {lam c : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hlam : 0 < lam) (hf : SatisfiesSexualFrontAsymptotics lam f)
    (hc : 1 ≤ c) :
    Filter.Tendsto
      (fun t ↦ f t (c * frontPos lam t) (meanTraitAhead lam t (c * frontPos lam t)) /
        frontPrefactor lam t (c * frontPos lam t))
      Filter.atTop (nhds 1) := by
  rcases hf with ⟨δ₀, hδ₀, _, _, C₂, hC₂, happrox⟩
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hM : 0 ≤ C₂ * (c * frontConst lam) ^ ((8 : ℝ) / 3) :=
    mul_nonneg hC₂ (Real.rpow_nonneg (mul_nonneg hc0 (frontConst_nonneg lam)) _)
  refine tendsto_one_of_eventually_eq_exp_abs_le_sq hδ₀ hM fun δ hδ hδ_le ↦ ?_
  obtain ⟨T₀, hT₀_pos, hT₀⟩ := happrox δ hδ hδ_le
  refine (Filter.eventually_ge_atTop (max T₀ (lam⁻¹ ^ 2))).mono fun t ht_max ↦ ?_
  have ht : T₀ ≤ t := (le_max_left _ _).trans ht_max
  have ht_pos : 0 < t := hT₀_pos.trans_le ht
  have hfp_pos : 0 < frontPos lam t := frontPos_pos hlam ht_pos
  have hx_ge : frontPos lam t ≤ c * frontPos lam t := le_mul_of_one_le_left hfp_pos.le hc
  have hmean_ge : 2 * lam * Real.sqrt t ≤ meanTraitAhead lam t (c * frontPos lam t) := by
    rw [← meanTraitAhead_frontPos hlam ht_pos, meanTraitAhead_def, meanTraitAhead_def]
    refine Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ?_ (by positivity))
      (by norm_num)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfp_pos.le hx_ge 2) (by positivity)
  have hmean_gt1 : 1 < meanTraitAhead lam t (c * frontPos lam t) :=
    (one_lt_two_mul_sqrt_of_inv_sq_le hlam ht_pos ((le_max_right _ _).trans ht_max)).trans_le
      hmean_ge
  obtain ⟨R, hR, hval⟩ := (hT₀ t ht).2 (c * frontPos lam t) hx_ge _
    (self_mem_scaledInterval (zero_lt_one.trans hmean_gt1) hδ) hmean_gt1
  refine ⟨R, ?_, ?_⟩
  · rw [mul_frontPos_rpow_div hc0 ht_pos] at hR
    linarith
  · rw [hval, mul_div_cancel_left₀ _ (frontPrefactor_pos lam t _).ne']
    simp

/-- Conditional peak convergence at the propagating front: if
`SatisfiesSexualFrontAsymptotics lam f` holds with `0 < lam`, then
`f t (frontPos lam t) (meanTraitAhead lam t (frontPos lam t)) → 1` as `t → ∞`. -/
theorem tendsto_peak_frontPos_of_satisfiesSexualFrontAsymptotics {lam : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hlam : 0 < lam) (hf : SatisfiesSexualFrontAsymptotics lam f) :
    Filter.Tendsto (fun t ↦ f t (frontPos lam t) (meanTraitAhead lam t (frontPos lam t)))
      Filter.atTop (nhds 1) :=
  (tendsto_peak_ahead_div_of_satisfiesSexualFrontAsymptotics hlam hf le_rfl).congr'
    ((Filter.eventually_gt_atTop 0).mono fun _ ht ↦ by
      rw [one_mul, frontPrefactor_frontPos hlam ht, div_one])

/-- Standard Lean axioms transfer of `SatisfiesSexualFrontAsymptotics (lam / θ_min) f` to the
  unrescaled
physical density `unrescaleDensity r K θ_min f` on the physical trait domain `θ > θ_min` with
explicit quadratic-in-$|J|$ remainder bounds. -/
theorem unrescaleDensity_asymptotics_of_satisfiesSexualFrontAsymptotics
    {r K θ_min lam : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hr : 0 < r) (hθ : 0 < θ_min) (hlam : 0 < lam)
    (hf : SatisfiesSexualFrontAsymptotics (lam / θ_min) f) :
    ∃ δ₀ > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ T₁ > 0, ∀ t ≥ T₁,
        (∀ x ≤ unrescaledFrontPos r lam t,
          ∀ θ ∈ scaledInterval (lam ^ ((4 : ℝ) / 5) * (6 * r * x ^ 2) ^ ((1 : ℝ) / 5)) δ,
          θ_min < θ →
          ∃ R : ℝ, |R| ≤ C₁ * (2 * δ) ^ 2 ∧
            unrescaleDensity r K θ_min f t x θ =
              (K / θ_min) * Real.exp
                (-(θ - lam ^ ((4 : ℝ) / 5) * (6 * r * x ^ 2) ^ ((1 : ℝ) / 5)) ^ 2 /
                  (4 * lam ^ 2) + R)) ∧
        (∀ x ≥ unrescaledFrontPos r lam t,
          ∀ θ ∈ scaledInterval (meanTraitAhead lam t x) δ, θ_min < θ →
          ∃ R : ℝ, |R| ≤ C₂ * (2 * δ) ^ 2 * (x ^ ((8 : ℝ) / 3) / t ^ ((10 : ℝ) / 3)) ∧
            unrescaleDensity r K θ_min f t x θ =
              (K / θ_min) *
                Real.exp (r * t - (9 * x ^ 4 / (256 * lam ^ 2 * t ^ 2)) ^ ((1 : ℝ) / 3)) *
                Real.exp (-(θ - meanTraitAhead lam t x) ^ 2 / (4 * lam ^ 2) + R)) := by
  rcases hf with ⟨δ₀, hδ₀, C₁, hC₁, C₂, hC₂, happrox⟩
  let scaleErr : ℝ := Real.sqrt (r / θ_min) ^ ((8 : ℝ) / 3) / r ^ ((10 : ℝ) / 3)
  have hscaleErr : 0 ≤ scaleErr := by positivity
  refine ⟨δ₀, hδ₀, C₁, hC₁, C₂ * scaleErr, mul_nonneg hC₂ hscaleErr, fun δ hδ hδ_le ↦ ?_⟩
  obtain ⟨T₀, hT₀, hT₀_approx⟩ := happrox δ hδ hδ_le
  refine ⟨T₀ / r, div_pos hT₀ hr, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := (div_pos hT₀ hr).trans_le ht
  have hrt : T₀ ≤ r * t := (div_le_iff₀' hr).mp ht
  refine ⟨fun x hx θ hθ_mem hθ_gt ↦ ?_, fun x hx θ hθ_mem hθ_gt ↦ ?_⟩
  · have hx_res : Real.sqrt (r / θ_min) * x ≤ frontPos (lam / θ_min) (r * t) :=
      (rescaled_front_le_iff hr hθ hlam.le ht_pos.le x).mpr hx
    have hmean := mul_meanTraitBehind_rescaled hr hθ hlam.le x
    have hθ_res_mem : θ / θ_min ∈
        scaledInterval (meanTraitBehind (lam / θ_min) (Real.sqrt (r / θ_min) * x)) δ := by
      rw [mem_scaledInterval_iff] at hθ_mem ⊢
      rw [← hmean] at hθ_mem
      exact ⟨(lt_div_iff₀' hθ).mpr (by linarith), (div_lt_iff₀' hθ).mpr (by linarith)⟩
    obtain ⟨R, hR, hval⟩ :=
      (hT₀_approx (r * t) hrt).1 _ hx_res _ hθ_res_mem ((one_lt_div hθ).mpr hθ_gt)
    refine ⟨R, hR, ?_⟩
    rw [unrescaleDensity_def, hval, quad_rescaled_div hθ.ne' hlam.ne', hmean]
  · have hufp_pos : 0 < unrescaledFrontPos r lam t := by
      rw [← sqrt_mul_frontPos_rescaled hr hθ hlam.le ht_pos.le]
      exact mul_pos (Real.sqrt_pos.mpr (div_pos hθ hr))
        (frontPos_pos (div_pos hlam hθ) (mul_pos hr ht_pos))
    have hx_nonneg : 0 ≤ x := hufp_pos.le.trans hx
    have hx_res : frontPos (lam / θ_min) (r * t) ≤ Real.sqrt (r / θ_min) * x := by
      rw [← mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (div_pos hθ hr)),
        sqrt_div_mul_sqrt_div hθ hr x, sqrt_mul_frontPos_rescaled hr hθ hlam.le ht_pos.le]
      exact hx
    have hmean := mul_meanTraitAhead_rescaled (lam := lam) hr hθ ht_pos x
    have hθ_res_mem : θ / θ_min ∈
        scaledInterval (meanTraitAhead (lam / θ_min) (r * t) (Real.sqrt (r / θ_min) * x)) δ := by
      rw [mem_scaledInterval_iff] at hθ_mem ⊢
      rw [← hmean] at hθ_mem
      exact ⟨(lt_div_iff₀' hθ).mpr (by linarith), (div_lt_iff₀' hθ).mpr (by linarith)⟩
    obtain ⟨R, hR, hval⟩ :=
      (hT₀_approx (r * t) hrt).2 _ hx_res _ hθ_res_mem ((one_lt_div hθ).mpr hθ_gt)
    refine ⟨R, ?_, ?_⟩
    · calc
        |R| ≤ C₂ * (2 * δ) ^ 2 *
            ((Real.sqrt (r / θ_min) * x) ^ ((8 : ℝ) / 3) / (r * t) ^ ((10 : ℝ) / 3)) := hR
        _ = C₂ * scaleErr * (2 * δ) ^ 2 * (x ^ ((8 : ℝ) / 3) / t ^ ((10 : ℝ) / 3)) := by
            dsimp [scaleErr]
            rw [Real.mul_rpow (by positivity) hx_nonneg, Real.mul_rpow hr.le ht_pos.le]; ring
    · rw [unrescaleDensity_def, hval, frontPrefactor_rescaled_eq hr hθ hlam ht_pos hx_nonneg,
        ← mul_assoc, quad_rescaled_div hθ.ne' hlam.ne', hmean]

/-- Nonnegativity on `t ≥ 0`, `x ∈ ℝ`, `θ > θ_min` transfers under `rescaleDensity` to `t ≥ 0`,
`x ∈ ℝ`, `θ > 1` for `0 < r`, `0 < K`, `0 < θ_min`. -/
theorem rescaleDensity_nonneg {r K θ_min : ℝ} (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ_min)
    {f : ℝ → ℝ → ℝ → ℝ} (hf : ∀ t ≥ 0, ∀ x : ℝ, ∀ θ > θ_min, 0 ≤ f t x θ) :
    ∀ t ≥ 0, ∀ x : ℝ, ∀ θ > 1, 0 ≤ rescaleDensity r K θ_min f t x θ := by
  intro t ht x θ hθ_gt
  rw [rescaleDensity_def]
  exact mul_nonneg (div_nonneg hθ.le hK.le)
    (hf (t / r) (div_nonneg ht hr.le) (Real.sqrt (θ_min / r) * x) (θ_min * θ) (by nlinarith))

/-- Right-continuity at `t = 0` on `x ∈ ℝ`, `θ > θ_min` transfers under `rescaleDensity` to
`x ∈ ℝ`, `θ > 1` for `0 < r` and `0 < θ_min`. -/
theorem continuousWithinAt_rescaleDensity_zero {r K θ_min : ℝ} (hr : 0 < r) (hθ : 0 < θ_min)
    {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ x : ℝ, ∀ θ > θ_min, ContinuousWithinAt (fun t' ↦ f t' x θ) (Set.Ici 0) 0) :
    ∀ x : ℝ, ∀ θ > 1,
      ContinuousWithinAt (fun t' ↦ rescaleDensity r K θ_min f t' x θ) (Set.Ici 0) 0 := by
  intro x θ hθ_gt
  have hdiv : ContinuousWithinAt (fun t' : ℝ ↦ t' / r) (Set.Ici 0) 0 :=
    (continuous_id.div_const r).continuousWithinAt
  have h0 : ContinuousWithinAt
      (fun u ↦ f u (Real.sqrt (θ_min / r) * x) (θ_min * θ)) (Set.Ici 0) ((0 : ℝ) / r) := by
    simpa [zero_div] using hf (Real.sqrt (θ_min / r) * x) (θ_min * θ) (by nlinarith)
  simpa [rescaleDensity_def, Function.comp_def] using
    (ContinuousWithinAt.comp (f := fun t' : ℝ ↦ t' / r) h0 hdiv
      fun _ ht' ↦ div_nonneg ht' hr.le).const_mul (θ_min / K)

/-- Compact initial support is preserved by `rescaleDensity` for `0 < r` and `0 < θ_min`. -/
theorem isCompactlySupportedIC_rescaleDensity {r K θ_min : ℝ}
    (hr : 0 < r) (hθ : 0 < θ_min) {f : ℝ → ℝ → ℝ → ℝ} (hf : IsCompactlySupportedIC f) :
    IsCompactlySupportedIC (rescaleDensity r K θ_min f) := by
  rw [isCompactlySupportedIC_iff] at hf ⊢
  let invScale : ℝ × ℝ → ℝ × ℝ := fun q ↦ (Real.sqrt (r / θ_min) * q.1, q.2 / θ_min)
  have hcont : Continuous invScale := by fun_prop
  refine HasCompactSupport.of_support_subset_isCompact (hf.isCompact.image hcont) fun p hp ↦ ?_
  rw [Function.mem_support, rescaleDensity_def, zero_div] at hp
  refine ⟨(Real.sqrt (θ_min / r) * p.1, θ_min * p.2),
    subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hp)), ?_⟩
  ext <;> dsimp [invScale]
  · exact sqrt_div_mul_sqrt_div hr hθ p.1
  · exact mul_div_cancel_left₀ p.2 hθ.ne'

/-- Conditional unrescaled main theorem: under `SexualFrontConjecture`, every nonnegative
unrescaled PDE solution on `t ≥ 0`, `x ∈ ℝ`, `θ > θ_min` with `0 < r`, `0 < K`, `0 < θ_min`,
`0 < lam` that is right-continuous at `t = 0` and has compactly supported initial data has a
rescaled companion satisfying `SatisfiesSexualFrontAsymptotics (lam / θ_min)`. -/
theorem satisfiesSexualFrontAsymptotics_rescaleDensity_of_conjecture
    (hconj : SexualFrontConjecture) {r K θ_min lam : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ_min) (hlam : 0 < lam)
    {f : ℝ → ℝ → ℝ → ℝ}
    (hnonneg : ∀ t ≥ 0, ∀ x : ℝ, ∀ θ > θ_min, 0 ≤ f t x θ)
    (hcont0 : ∀ x : ℝ, ∀ θ > θ_min, ContinuousWithinAt (fun t' ↦ f t' x θ) (Set.Ici 0) 0)
    (hic : IsCompactlySupportedIC f)
    (hsol : IsUnrescaledPDESolution r K θ_min lam f) :
    SatisfiesSexualFrontAsymptotics (lam / θ_min) (rescaleDensity r K θ_min f) :=
  hconj (div_pos hlam hθ) (rescaleDensity r K θ_min f)
    (rescaleDensity_nonneg hr hK hθ hnonneg)
    (continuousWithinAt_rescaleDensity_zero hr hθ hcont0)
    (isCompactlySupportedIC_rescaleDensity hr hθ hic)
    ((isRescaledPDESolution_rescaleDensity_iff hr hK hθ lam f).mpr hsol)

/-- Unconditional stationary positive witness: `leadingFrontApprox lam` satisfies
`SatisfiesSexualFrontAsymptotics lam` for every `0 < lam`. -/
theorem satisfiesSexualFrontAsymptotics_leadingFrontApprox {lam : ℝ} (hlam : 0 < lam) :
    SatisfiesSexualFrontAsymptotics lam (leadingFrontApprox lam) := by
  refine ⟨1 / 2, by norm_num, 0, le_rfl, 0, le_rfl,
    fun δ _ _ ↦ ⟨1, zero_lt_one, fun t ht ↦
      ⟨fun x hx θ _ _ ↦ ⟨0, by simp, ?_⟩, fun x hx θ _ _ ↦ ⟨0, by simp, ?_⟩⟩⟩⟩
  · rw [leadingFrontApprox_of_le_frontPos hx, add_zero]
  · rw [leadingFrontApprox_of_frontPos_le hlam (zero_lt_one.trans_le ht) hx, add_zero]

/-- Unconditional time-decaying positive witness:
`fun t x θ ↦ Real.exp ((t + 1)⁻¹) * leadingFrontApprox lam t x θ` satisfies
`SatisfiesSexualFrontAsymptotics lam` for every `0 < lam`. -/
theorem satisfiesSexualFrontAsymptotics_exp_inv_add_one_mul_leadingFrontApprox {lam : ℝ}
    (hlam : 0 < lam) :
    SatisfiesSexualFrontAsymptotics lam
      (fun t x θ ↦ Real.exp ((t + 1)⁻¹) * leadingFrontApprox lam t x θ) := by
  have hfc_pow : 0 < frontConst lam ^ ((8 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (frontConst_pos hlam) _
  refine ⟨1 / 2, by norm_num, 1, zero_le_one, (frontConst lam ^ ((8 : ℝ) / 3))⁻¹,
    inv_nonneg.mpr hfc_pow.le, fun δ hδ _ ↦ ?_⟩
  have hδ2 : 0 < (2 * δ) ^ 2 := by positivity
  refine ⟨((2 * δ) ^ 2)⁻¹, inv_pos.mpr hδ2, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := (inv_pos.mpr hδ2).trans_le ht
  have hR_le : |(t + 1)⁻¹| ≤ (2 * δ) ^ 2 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    exact (inv_le_comm₀ (by linarith) hδ2).mpr (ht.trans (by linarith))
  refine ⟨fun x hx θ _ _ ↦ ⟨(t + 1)⁻¹, by simpa using hR_le, ?_⟩,
    fun x hx θ _ _ ↦ ⟨(t + 1)⁻¹, ?_, ?_⟩⟩
  · dsimp only
    rw [leadingFrontApprox_of_le_frontPos hx, ← Real.exp_add, add_comm]
  · have hfp_le : frontConst lam ^ ((8 : ℝ) / 3) ≤ x ^ ((8 : ℝ) / 3) / t ^ ((10 : ℝ) / 3) := by
      have h1 := mul_frontPos_rpow_div (lam := lam) zero_le_one ht_pos
      rw [one_mul, one_mul] at h1
      rw [← h1]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (frontPos_pos hlam ht_pos).le hx (by norm_num))
        (Real.rpow_nonneg ht_pos.le _)
    calc
      |(t + 1)⁻¹| ≤ (2 * δ) ^ 2 := hR_le
      _ = (frontConst lam ^ ((8 : ℝ) / 3))⁻¹ * (2 * δ) ^ 2 * frontConst lam ^ ((8 : ℝ) / 3) := by
          have hne : frontConst lam ^ ((8 : ℝ) / 3) ≠ 0 := hfc_pow.ne'
          field_simp
      _ ≤ (frontConst lam ^ ((8 : ℝ) / 3))⁻¹ * (2 * δ) ^ 2 *
            (x ^ ((8 : ℝ) / 3) / t ^ ((10 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hfp_le (by positivity)
  · dsimp only
    rw [leadingFrontApprox_of_frontPos_le hlam ht_pos hx, mul_left_comm, ← Real.exp_add, add_comm]

/-- Non-vacuity witness: for `0 < lam`, there exists `f` satisfying
`SatisfiesSexualFrontAsymptotics lam f`. -/
theorem exists_satisfiesSexualFrontAsymptotics {lam : ℝ} (hlam : 0 < lam) :
    ∃ f : ℝ → ℝ → ℝ → ℝ, SatisfiesSexualFrontAsymptotics lam f :=
  ⟨leadingFrontApprox lam, satisfiesSexualFrontAsymptotics_leadingFrontApprox hlam⟩

/-- Unconditional negative witness: `0` fails `SatisfiesSexualFrontAsymptotics lam`
for `0 < lam`. -/
theorem not_satisfiesSexualFrontAsymptotics_zero {lam : ℝ} (hlam : 0 < lam) :
    ¬ SatisfiesSexualFrontAsymptotics lam 0 := by
  rintro ⟨δ₀, hδ₀, _, _, _, _, happrox⟩
  obtain ⟨T₀, hT₀, hT₀_approx⟩ := happrox δ₀ hδ₀ le_rfl
  let t : ℝ := max T₀ (lam⁻¹ ^ 2)
  have ht_pos : 0 < t := hT₀.trans_le (le_max_left _ _)
  have hmean_gt1 : 1 < meanTraitAhead lam t (frontPos lam t) := by
    rw [meanTraitAhead_frontPos hlam ht_pos]
    exact one_lt_two_mul_sqrt_of_inv_sq_le hlam ht_pos (le_max_right _ _)
  obtain ⟨R, _, hval⟩ := (hT₀_approx t (le_max_left _ _)).2 (frontPos lam t) le_rfl _
    (self_mem_scaledInterval (zero_lt_one.trans hmean_gt1) hδ₀) hmean_gt1
  exact (mul_pos (frontPrefactor_pos lam t (frontPos lam t)) (Real.exp_pos R)).ne
    (by simpa using hval)

/-- Non-tautology witness: for `0 < lam`, there exists `f` failing
`SatisfiesSexualFrontAsymptotics lam f`. -/
theorem exists_not_satisfiesSexualFrontAsymptotics {lam : ℝ} (hlam : 0 < lam) :
    ∃ f : ℝ → ℝ → ℝ → ℝ, ¬ SatisfiesSexualFrontAsymptotics lam f :=
  ⟨0, not_satisfiesSexualFrontAsymptotics_zero hlam⟩

end Papers.arxiv_2105_02523

end
