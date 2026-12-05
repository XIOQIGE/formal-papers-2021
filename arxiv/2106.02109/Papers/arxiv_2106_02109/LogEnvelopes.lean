module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "Factorials and powers, a
   minimality result, revisited", arXiv:2106.02109, https://arxiv.org/abs/2106.02109. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2106_02109.BasicSeq

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic Envelope Estimates, Monotonicity of $D(x)$, and Two-Value Narrowing of $\sigma_n$

This module formalizes the logarithmic envelope functions $QL(x)$, $QR(x)$, and $D(x)$, their
strict monotonicity and asymptotic limits, the explicit threshold $D(x) < 1$ for $x \ge 3.92466$,
the narrowing of $\sigma_n$ ($n \ge 4$) to at most two consecutive integers, and the divergence
and infinitely recurring unit increments of $\sigma_n$ from Section 1 of David E. Radford's
*Factorials and powers, a minimality result, revisited* (`arXiv:2106.02109`), proved
unconditionally under standard Lean axioms.

## Main declarations

* `radfordAlpha`, `radfordQR`, `radfordQL`, `radfordD`: the constant $\alpha = (\log \pi) / 2$,
  the upper and lower logarithmic envelope factors $QR(x)$ and $QL(x)$, and the envelope gap
  $D(x) = \log(2x) QR(x) - \log(2x) QL(x)$.
* `half_lt_radfordAlpha`, `radfordAlpha_lt_exp_one_div_two`, `radfordAlpha_bounds`,
  `one_sub_radfordAlpha_bounds`: comparison and five-decimal bounds on $\alpha$ and $1 - \alpha$.
* `radfordR_lt_one_add_inv`, `radfordP2_lt_div_sub_log`, `one_add_radfordAlpha_div_lt_radfordL`,
  `one_add_log_div_lt_radfordP2`: elementary rational/logarithmic bounds on $R(x)$, $L(x)$, and
  $P(2x)$.
* `log_mul_radfordQL_lt_aOf_calL`, `aOf_calR_lt_log_mul_radfordQR`,
  `log_mul_radfordQL_lt_sigma`, `sigma_lt_log_mul_radfordQR_add_one`: logarithmic envelope bounds
  for $a_{\mathcal{L}}(x)$, $a_{\mathcal{R}}(x)$, and $\sigma_n$.
* `log_mul_radfordQR_eq`, `log_mul_radfordQR_eq_one_add`, `log_mul_radfordQL_eq`,
  `radfordD_eq_decomp`: algebraic identities for $\log(2x) QR(x)$, $\log(2x) QL(x)$, and $D(x)$.
* `radfordQL_pos`, `radfordQR_pos`, `radfordD_pos`, `strictAntiOn_radfordQL`,
  `strictAntiOn_radfordQR`, `strictAntiOn_radfordD`, `tendsto_radfordQL_atTop`,
  `tendsto_radfordQR_atTop`, `tendsto_radfordD_atTop`: positivity, strict decrease, and limits at
  $\infty$ for $QL$, $QR$, and $D$.
* `exp_one_sq_div_two_lt`, `one_lt_radfordD_392465`, `radfordD_392466_lt_one`, `radfordD_lt_one`,
  `sigma_mem_Ioo_log_envelopes`, `exists_two_int_Ioo_log_envelopes`,
  `finite_int_Ioo_log_envelopes`, `ncard_int_Ioo_log_envelopes_le_two`,
  `sigma_eq_floor_log_mul_radfordQL_add_one_or`: sharp threshold $D(x) < 1$ on $[3.92466, \infty)$
  and narrowing of $\sigma_n$ ($n \ge 4$) to at most two integer values.
* `two_sub_radfordAlpha_lt_radfordD_add_one`, `radfordD_add_one_gt_142763`,
  `radfordD_add_one_lt_two`, `radfordD_100_add_one_lt`, `one_lt_aOf_calR_add_one_sub_aOf_calL`,
  `Icc_aOf_calL_aOf_calR_add_one_subset_Ioo`, `aOf_calR_add_one_sub_aOf_calL_lt_two`: interval
  length estimates and explicit counterexample at $x = 100$.
* `tendsto_sigma_atTop`, `exists_sigma_lt_sigma_succ`: divergence $\lim_{n \to \infty} \sigma_n =
  \infty$ and existence of arbitrarily large jump indices where $\sigma_n < \sigma_{n+1}$.

## Source correspondence

* `main.tex`, Section 1 (lines 143–183, ``,
  ``, ``, ``): definitions of $\alpha$, $QR$, $QL$, $D$,
  logarithmic envelope inequalities, and algebraic decompositions.
* `main.tex`, Section 1 (lines 184–191, Proposition 1
  ``): positivity, strict monotonicity, and limits of $QL$, $QR$, and $D$.
* `main.tex`, Section 1 (lines 194–207, Corollary 1
  ``): bound $D(x) < 1$ for $x \ge 3.92466$, narrowing of $\sigma_n$ for
  $n \ge 4$, and interval-length remarks.
* `main.tex`, Section 1 (line 209): divergence of $\sigma_n$ and
  infinitely recurring increases.

## Formalization Notes

* In `arXiv:2106.02109`, Section 1, line 207 writes "$0.57236 < 1 - \alpha < 0.57237$, it
  follows that $1.57236 < D(x) + 1 < 2$ for all $x \geq 3.92466$." Here $\alpha = (\log \pi) / 2$
  itself satisfies $0.57236 < \alpha < 0.57237$ (`radfordAlpha_bounds`), whereas
  $0.42763 < 1 - \alpha < 0.42764$ (`one_sub_radfordAlpha_bounds`). Since
  $\lim_{x \to \infty} (D(x) + 1) = 2 - \alpha \approx 1.427635$, the inequality
  $1.57236 < D(x) + 1$ does not hold for large $x \ge 3.92466$: at $x = 100 \ge 3.92466$,
  $D(100) + 1 < 1.57236$ (`radfordD_100_add_one_lt`, `not_forall_radfordD_add_one_gt_157236`). The
  sharp lower bounds on $[3.92466, \infty)$ are $2 - \alpha < D(x) + 1$
  (`two_sub_radfordAlpha_lt_radfordD_add_one`) and $1.42763 < D(x) + 1 < 2$
  (`radfordD_add_one_gt_142763`, `radfordD_add_one_lt_two`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2106_02109

/-! ### Definitions of $\alpha$, $QR$, $QL$, and $D$ -/

/-- The constant $\alpha = \frac{\log \pi}{2}$ governing the constant term in Stirling--Robbins
asymptotics. -/
noncomputable def radfordAlpha : ℝ := Real.log Real.pi / 2

/-- Definitional unfolding of `radfordAlpha`. -/
theorem radfordAlpha_def : radfordAlpha = Real.log Real.pi / 2 := by rfl

/-- Radford's upper logarithmic envelope factor
$QR(x) = \left(\frac{2}{\log(2x)} + 1\right)\left(\frac{x}{2x - \log(2x)}\right)$. -/
noncomputable def radfordQR (x : ℝ) : ℝ :=
  (2 / Real.log (2 * x) + 1) * (x / (2 * x - Real.log (2 * x)))

/-- Definitional unfolding of `radfordQR`. -/
theorem radfordQR_def (x : ℝ) :
    radfordQR x = (2 / Real.log (2 * x) + 1) * (x / (2 * x - Real.log (2 * x))) := by rfl

/-- Radford's lower logarithmic envelope factor
$QL(x) = \frac{\alpha}{\log(2x)} + \frac{1}{2}\left(1 + \frac{\alpha}{x}\right)$. -/
noncomputable def radfordQL (x : ℝ) : ℝ :=
  radfordAlpha / Real.log (2 * x) + 1 / 2 * (1 + radfordAlpha / x)

/-- Definitional unfolding of `radfordQL`. -/
theorem radfordQL_def (x : ℝ) :
    radfordQL x = radfordAlpha / Real.log (2 * x) + 1 / 2 * (1 + radfordAlpha / x) := by rfl

/-- Difference $D(x) = \log(2x) QR(x) - \log(2x) QL(x)$ between the upper and lower logarithmic
envelopes. -/
noncomputable def radfordD (x : ℝ) : ℝ :=
  Real.log (2 * x) * radfordQR x - Real.log (2 * x) * radfordQL x

/-- Definitional unfolding of `radfordD`. -/
theorem radfordD_def (x : ℝ) :
    radfordD x = Real.log (2 * x) * radfordQR x - Real.log (2 * x) * radfordQL x := by rfl

/-! ### High-precision logarithm helper and bounds on $\alpha$ -/

private theorem log_approx_of_two_three_five {u : ℝ} (hu : 0 < u) (a b c : ℕ) {B : ℝ}
    (hB1 : B < 1)
    (hr : |1 - u / ((5 : ℝ) ^ c / ((2 : ℝ) ^ a * (3 : ℝ) ^ b))| ≤ B) :
    let r := 1 - u / ((5 : ℝ) ^ c / ((2 : ℝ) ^ a * (3 : ℝ) ^ b))
    let approx := (c : ℝ) * (160943791243 / 100000000000) - (a : ℝ) * (287209 / 414355) -
      (b : ℝ) * (109861228867 / 100000000000) - r - r ^ 2 / 2
    let err := ((a : ℝ) + b + c) / 10 ^ 10 + B ^ 3 / (1 - B)
    approx - err ≤ Real.log u ∧ Real.log u ≤ approx + err := by
  dsimp only
  set M : ℝ := (5 : ℝ) ^ c / ((2 : ℝ) ^ a * (3 : ℝ) ^ b)
  have hM : 0 < M := by positivity
  set r : ℝ := 1 - u / M
  have hr_lt1 : |r| < 1 := hr.trans_lt hB1
  have hB0 : 0 ≤ B := (abs_nonneg r).trans hr
  have h1r_pos : 0 < 1 - r := by
    have hdiv : 0 < u / M := div_pos hu hM
    dsimp [r]; linarith
  have hu_eq : u = M * (1 - r) := by
    dsimp [r]; field_simp [hM.ne']; ring
  have hlog_u : Real.log u =
      (c : ℝ) * Real.log 5 - (a : ℝ) * Real.log 2 - (b : ℝ) * Real.log 3 + Real.log (1 - r) := by
    rw [hu_eq, Real.log_mul hM.ne' h1r_pos.ne']
    dsimp [M]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hsum := Real.abs_log_sub_add_sum_range_le hr_lt1 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  have hsum' : |(r + r ^ 2 / 2) + Real.log (1 - r)| ≤ |r| ^ 3 / (1 - |r|) := by
    convert hsum using 2; norm_num
  have hrem_le : |r| ^ 3 / (1 - |r|) ≤ B ^ 3 / (1 - B) :=
    div_le_div₀ (pow_nonneg hB0 3) (pow_le_pow_left₀ (abs_nonneg r) hr 3)
      (by linarith) (by linarith)
  have hlog1r := abs_le.mp (hsum'.trans hrem_le)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  have ha2_lo := mul_le_mul_of_nonneg_left h2.1 (Nat.cast_nonneg (α := ℝ) a)
  have ha2_hi := mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg (α := ℝ) a)
  have hb3_lo := mul_le_mul_of_nonneg_left h3.1 (Nat.cast_nonneg (α := ℝ) b)
  have hb3_hi := mul_le_mul_of_nonneg_left h3.2 (Nat.cast_nonneg (α := ℝ) b)
  have hc5_lo := mul_le_mul_of_nonneg_left h5.1 (Nat.cast_nonneg (α := ℝ) c)
  have hc5_hi := mul_le_mul_of_nonneg_left h5.2 (Nat.cast_nonneg (α := ℝ) c)
  rw [hlog_u]
  constructor <;> linarith

private theorem radfordAlpha_tight_bounds :
    0.5723649416 < radfordAlpha ∧ radfordAlpha < 0.5723649443 := by
  have hr_abs : |1 - Real.pi / ((5 : ℝ) ^ 8 / ((2 : ℝ) ^ 9 * (3 : ℝ) ^ 5))| ≤ 62 / 100000 :=
    abs_le.mpr ⟨by linarith [Real.pi_lt_d20], by linarith [Real.pi_gt_d20]⟩
  obtain ⟨hlo, hhi⟩ := log_approx_of_two_three_five Real.pi_pos 9 5 8
    (B := 62 / 100000) (by norm_num) hr_abs
  norm_num only at hlo hhi
  set r : ℝ := 1 - Real.pi / (390625 / 124416)
  have hr_lo : -6128425 / 10000000000 < r := by dsimp [r]; linarith [Real.pi_lt_d20]
  have hr_hi : r < -6128424 / 10000000000 := by dsimp [r]; linarith [Real.pi_gt_d20]
  have hsq_lo : (6128424 / 10000000000 : ℝ) ^ 2 < r ^ 2 := by nlinarith
  have hsq_hi : r ^ 2 < (6128425 / 10000000000 : ℝ) ^ 2 := by nlinarith
  rw [radfordAlpha_def]
  constructor <;> norm_num <;> linarith

/-- Five-decimal enclosure $0.57236 < \alpha < 0.57237$ for $\alpha = \frac{\log \pi}{2}$. -/
theorem radfordAlpha_bounds : 0.57236 < radfordAlpha ∧ radfordAlpha < 0.57237 :=
  ⟨by linarith [radfordAlpha_tight_bounds.1], by linarith [radfordAlpha_tight_bounds.2]⟩

/-- Five-decimal enclosure $0.42763 < 1 - \alpha < 0.42764$ for $1 - \frac{\log \pi}{2}$. -/
theorem one_sub_radfordAlpha_bounds :
    0.42763 < 1 - radfordAlpha ∧ 1 - radfordAlpha < 0.42764 :=
  ⟨by linarith [radfordAlpha_bounds.2], by linarith [radfordAlpha_bounds.1]⟩

/-- Strict positivity $0 < \alpha$. -/
theorem radfordAlpha_pos : 0 < radfordAlpha := by linarith [radfordAlpha_bounds.1]

/-- Strict lower bound $\frac{1}{2} < \alpha$. -/
theorem half_lt_radfordAlpha : 1 / 2 < radfordAlpha := by linarith [radfordAlpha_bounds.1]

/-- Strict upper bound $\alpha < \frac{e}{2}$. -/
theorem radfordAlpha_lt_exp_one_div_two : radfordAlpha < Real.exp 1 / 2 := by
  linarith [radfordAlpha_bounds.2, Real.exp_one_gt_d9]

/-- Strict upper bound $\alpha < 1$. -/
theorem radfordAlpha_lt_one : radfordAlpha < 1 := by linarith [radfordAlpha_bounds.2]

/-- Strict positivity $0 < 1 - \alpha$. -/
theorem one_sub_radfordAlpha_pos : 0 < 1 - radfordAlpha := by linarith [radfordAlpha_bounds.2]

/-! ### Elementary bounds on $R$, $L$, and $P(2x)$, and logarithmic envelopes -/

private theorem log_two_mul_pos {x : ℝ} (hx : 1 / 2 < x) : 0 < Real.log (2 * x) :=
  Real.log_pos (by linarith)

private theorem two_mul_sub_log_pos {x : ℝ} (hx : 1 / 2 < x) : 0 < 2 * x - Real.log (2 * x) := by
  have h2x : 0 < 2 * x := by linarith
  linarith [Real.log_le_sub_one_of_pos h2x]

private theorem half_lt_of_exp_one_div_two_le {x : ℝ} (hx : Real.exp 1 / 2 ≤ x) : 1 / 2 < x := by
  linarith [Real.exp_one_gt_d9]

/-- For $x \ge e / 2$, $R(x) < 1 + \frac{1}{x}$. -/
theorem radfordR_lt_one_add_inv {x : ℝ} (hx : Real.exp 1 / 2 ≤ x) : radfordR x < 1 + 1 / x := by
  let x₀ : ℝ := Real.exp 1 / 2
  have hx₀_pos : 0 < x₀ := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx
  have ha₀ : aOf radfordR x₀ < 1 := by
    let v : ℝ := Real.log Real.pi / (2 * x₀) + 1 / (12 * x₀ ^ 2)
    have hv_pos : 0 < v := by
      have hlp : 0 < Real.log Real.pi := by linarith [radfordAlpha_def, radfordAlpha_pos]
      positivity
    have hv_lt : v < 47 / 100 := by
      have he_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hlp_lt : Real.log Real.pi < 1.14474 := by
        linarith [radfordAlpha_def, radfordAlpha_bounds.2]
      have hv1 : Real.log Real.pi / (2 * x₀) < 1.14474 / 2.718 := by
        dsimp [x₀]
        rw [show 2 * (Real.exp 1 / 2) = Real.exp 1 by ring,
          div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]
        nlinarith
      have hv2 : 1 / (12 * x₀ ^ 2) < 1 / (3 * 2.718 ^ 2) := by
        dsimp [x₀]
        rw [show 12 * (Real.exp 1 / 2) ^ 2 = 3 * Real.exp 1 ^ 2 by ring]
        exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
      dsimp [v]; linarith
    have hexp_le : Real.exp v ≤ 1 + v + v ^ 2 := by
      have habs : |v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2]
    have hexp_lt : Real.exp v < 1 + 1 / x₀ := by
      have he_lt : Real.exp 1 < 2.719 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hinv : 2 / 2.719 < 1 / x₀ := by
        dsimp [x₀]
        rw [show 1 / (Real.exp 1 / 2) = 2 / Real.exp 1 by field_simp [(Real.exp_pos 1).ne']]
        exact div_lt_div_of_pos_left (by norm_num) (Real.exp_pos 1) he_lt
      nlinarith
    rw [aOf_def, radfordR_eq_exp]
    exact (lt_div_iff₀ hx₀_pos).mp (by change Real.exp v - 1 < 1 / x₀; linarith)
  have ha_lt : aOf radfordR x < 1 := by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact ha₀
    · exact (strictAntiOn_aOf_radfordR hx₀_pos hx_pos hlt).trans ha₀
  rw [eq_one_add_aOf_div radfordR hx_pos.ne']
  linarith [div_lt_div_of_pos_right ha_lt hx_pos]

/-- For $x > 1 / 2$, $\frac{2x}{2x - \log(2x)} = 1 + \frac{\log(2x)}{2x - \log(2x)}$. -/
theorem two_mul_div_sub_log_eq {x : ℝ} (hx : 1 / 2 < x) :
    2 * x / (2 * x - Real.log (2 * x)) = 1 + Real.log (2 * x) / (2 * x - Real.log (2 * x)) := by
  have hsub : 2 * x - Real.log (2 * x) ≠ 0 := (two_mul_sub_log_pos hx).ne'
  field_simp [hsub]; ring

/-- For $x > 1 / 2$, $P(2x) < \frac{2x}{2x - \log(2x)}$. -/
theorem radfordP2_lt_div_sub_log {x : ℝ} (hx : 1 / 2 < x) :
    radfordP (2 * x) < 2 * x / (2 * x - Real.log (2 * x)) := by
  have h2x : 0 < 2 * x := by linarith
  have hlog_pos : 0 < Real.log (2 * x) := log_two_mul_pos hx
  have hsub_pos : 0 < 2 * x - Real.log (2 * x) := two_mul_sub_log_pos hx
  have ht_pos : 0 < Real.log (2 * x) / (2 * x) := div_pos hlog_pos h2x
  have ht_lt1 : Real.log (2 * x) / (2 * x) < 1 := (div_lt_one h2x).mpr (by linarith)
  rw [radfordP_eq_exp h2x]
  refine (Real.exp_bound_div_one_sub_of_interval' ht_pos ht_lt1).trans_eq ?_
  field_simp

/-- For every $x > 0$, $1 + \frac{\alpha}{x} < L(x)$. -/
theorem one_add_radfordAlpha_div_lt_radfordL {x : ℝ} (hx : 0 < x) :
    1 + radfordAlpha / x < radfordL x := by
  rw [eq_one_add_aOf_div radfordL hx.ne', radfordAlpha_def]
  linarith [div_lt_div_of_pos_right (half_log_pi_lt_aOf_radfordL hx) hx]

/-- For $x > 1 / 2$, $1 + \frac{\log(2x)}{2x} < P(2x)$. -/
theorem one_add_log_div_lt_radfordP2 {x : ℝ} (hx : 1 / 2 < x) :
    1 + Real.log (2 * x) / (2 * x) < radfordP (2 * x) := by
  have h2x : 0 < 2 * x := by linarith
  have ht_pos : 0 < Real.log (2 * x) / (2 * x) := div_pos (log_two_mul_pos hx) h2x
  rw [radfordP_eq_exp h2x, add_comm]
  exact Real.add_one_lt_exp ht_pos.ne'

/-- For $x > 1 / 2$, $\log(2x) QR(x) = \frac{2x + x \log(2x)}{2x - \log(2x)}$. -/
theorem log_mul_radfordQR_eq {x : ℝ} (hx : 1 / 2 < x) :
    Real.log (2 * x) * radfordQR x =
      (2 * x + x * Real.log (2 * x)) / (2 * x - Real.log (2 * x)) := by
  have hlog : Real.log (2 * x) ≠ 0 := (log_two_mul_pos hx).ne'
  have hsub : 2 * x - Real.log (2 * x) ≠ 0 := (two_mul_sub_log_pos hx).ne'
  rw [radfordQR_def]; field_simp [hlog, hsub]

/-- For $x > 1 / 2$, $\log(2x) QR(x) = 1 + \frac{(1 + x) \log(2x)}{2x - \log(2x)}$. -/
theorem log_mul_radfordQR_eq_one_add {x : ℝ} (hx : 1 / 2 < x) :
    Real.log (2 * x) * radfordQR x =
      1 + (1 + x) * Real.log (2 * x) / (2 * x - Real.log (2 * x)) := by
  have hsub : 2 * x - Real.log (2 * x) ≠ 0 := (two_mul_sub_log_pos hx).ne'
  rw [log_mul_radfordQR_eq hx]; field_simp [hsub]; ring

/-- For $x > 1 / 2$, $\log(2x) QL(x) = \alpha + \log(2x) \frac{x + \alpha}{2x}$. -/
theorem log_mul_radfordQL_eq {x : ℝ} (hx : 1 / 2 < x) :
    Real.log (2 * x) * radfordQL x =
      radfordAlpha + Real.log (2 * x) * ((x + radfordAlpha) / (2 * x)) := by
  have hx0 : x ≠ 0 := by linarith
  have hlog : Real.log (2 * x) ≠ 0 := (log_two_mul_pos hx).ne'
  rw [radfordQL_def]; field_simp [hx0, hlog]

/-- Lower logarithmic envelope bound $\log(2x) QL(x) < a_{\mathcal{L}}(x)$ for $x \ge e / 2$. -/
theorem log_mul_radfordQL_lt_aOf_calL {x : ℝ} (hx : Real.exp 1 / 2 ≤ x) :
    Real.log (2 * x) * radfordQL x < aOf calL x := by
  have hx_half : 1 / 2 < x := half_lt_of_exp_one_div_two_le hx
  have hx_pos : 0 < x := by linarith
  have hL := one_add_radfordAlpha_div_lt_radfordL hx_pos
  have hP := one_add_log_div_lt_radfordP2 hx_half
  have hL_pos : 0 < 1 + radfordAlpha / x := by have := radfordAlpha_pos; positivity
  have hP_pos : 0 < 1 + Real.log (2 * x) / (2 * x) := by
    have := log_two_mul_pos hx_half; positivity
  have hprod : (1 + radfordAlpha / x) * (1 + Real.log (2 * x) / (2 * x)) <
      radfordL x * radfordP (2 * x) :=
    mul_lt_mul'' hL hP hL_pos.le hP_pos.le
  have hmul := mul_lt_mul_of_pos_right (sub_lt_sub_right hprod 1) hx_pos
  rw [← calL_def, ← aOf_def] at hmul
  refine lt_of_eq_of_lt ?_ hmul
  rw [log_mul_radfordQL_eq hx_half]
  field_simp; ring

/-- Upper logarithmic envelope bound $a_{\mathcal{R}}(x) < \log(2x) QR(x)$ for $x \ge e / 2$. -/
theorem aOf_calR_lt_log_mul_radfordQR {x : ℝ} (hx : Real.exp 1 / 2 ≤ x) :
    aOf calR x < Real.log (2 * x) * radfordQR x := by
  have hx_half : 1 / 2 < x := half_lt_of_exp_one_div_two_le hx
  have hx_pos : 0 < x := by linarith
  have hsub_pos : 0 < 2 * x - Real.log (2 * x) := two_mul_sub_log_pos hx_half
  have hR := radfordR_lt_one_add_inv hx
  have hP := radfordP2_lt_div_sub_log hx_half
  have hprod : radfordR x * radfordP (2 * x) <
      (1 + 1 / x) * (2 * x / (2 * x - Real.log (2 * x))) :=
    mul_lt_mul'' hR hP (radfordR_pos x).le (radfordP_pos (by positivity)).le
  have hmul := mul_lt_mul_of_pos_right (sub_lt_sub_right hprod 1) hx_pos
  rw [← calR_def, ← aOf_def] at hmul
  refine hmul.trans_eq ?_
  rw [log_mul_radfordQR_eq hx_half]
  set d : ℝ := 2 * x - Real.log (2 * x)
  have hd : d ≠ 0 := hsub_pos.ne'
  have hx0 : x ≠ 0 := hx_pos.ne'
  field_simp; dsimp [d]; rw [mul_comm x 2]; ring

private theorem exp_one_div_two_le_of_two_le_nat {n : ℕ} (hn : 2 ≤ n) :
    Real.exp 1 / 2 ≤ (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [Real.exp_one_lt_d9]

/-- Lower logarithmic bound $\log(2n) QL(n) < \sigma_n$ for all integers $n \ge 2$. -/
theorem log_mul_radfordQL_lt_sigma {n : ℕ} (hn : 2 ≤ n) :
    Real.log (2 * (n : ℝ)) * radfordQL n < (sigma n : ℝ) :=
  (log_mul_radfordQL_lt_aOf_calL (exp_one_div_two_le_of_two_le_nat hn)).trans
    (aOf_calL_lt_sigma (by omega))

/-- Upper logarithmic bound $\sigma_n < \log(2n) QR(n) + 1$ for all integers $n \ge 2$. -/
theorem sigma_lt_log_mul_radfordQR_add_one {n : ℕ} (hn : 2 ≤ n) :
    (sigma n : ℝ) < Real.log (2 * (n : ℝ)) * radfordQR n + 1 := by
  linarith [sigma_lt_aOf_calR_add_one (by omega : 1 ≤ n),
    aOf_calR_lt_log_mul_radfordQR (exp_one_div_two_le_of_two_le_nat hn)]

/-- Positive-summand decomposition
$D(x) = (1 - \alpha)\frac{2x}{2x - \log(2x)} + \frac{x + \alpha}{2x - \log(2x)}
\left(\frac{\log(2x)}{\sqrt{2x}}\right)^2$ for $x > 1 / 2$. -/
theorem radfordD_eq_decomp {x : ℝ} (hx : 1 / 2 < x) :
    radfordD x =
      (1 - radfordAlpha) * (2 * x / (2 * x - Real.log (2 * x))) +
        ((x + radfordAlpha) / (2 * x - Real.log (2 * x))) *
          (Real.log (2 * x) / Real.sqrt (2 * x)) ^ 2 := by
  have h2x : 0 < 2 * x := by linarith
  have hsub : 0 < 2 * x - Real.log (2 * x) := two_mul_sub_log_pos hx
  rw [radfordD_def, log_mul_radfordQR_eq hx, log_mul_radfordQL_eq hx, div_pow, Real.sq_sqrt h2x.le]
  field_simp; ring

/-! ### Positivity, strict monotonicity, and asymptotic limits of $QL$, $QR$, and $D$ -/

/-- Strict positivity $0 < QL(x)$ on $[e / 2, \infty)$. -/
theorem radfordQL_pos {x : ℝ} (hx : Real.exp 1 / 2 ≤ x) : 0 < radfordQL x := by
  have hx_half : 1 / 2 < x := half_lt_of_exp_one_div_two_le hx
  have hlog : 0 < Real.log (2 * x) := log_two_mul_pos hx_half
  have hα : 0 < radfordAlpha := radfordAlpha_pos
  rw [radfordQL_def]; positivity

/-- Strict positivity $0 < QR(x)$ on $[e / 2, \infty)$. -/
theorem radfordQR_pos {x : ℝ} (hx : Real.exp 1 / 2 ≤ x) : 0 < radfordQR x := by
  have hx_half : 1 / 2 < x := half_lt_of_exp_one_div_two_le hx
  have hlog : 0 < Real.log (2 * x) := log_two_mul_pos hx_half
  have hsub : 0 < 2 * x - Real.log (2 * x) := two_mul_sub_log_pos hx_half
  rw [radfordQR_def]; positivity

/-- Strict positivity $0 < D(x)$ on $[e / 2, \infty)$. -/
theorem radfordD_pos {x : ℝ} (hx : Real.exp 1 / 2 ≤ x) : 0 < radfordD x := by
  have hx_half : 1 / 2 < x := half_lt_of_exp_one_div_two_le hx
  have hlog : 0 < Real.log (2 * x) := log_two_mul_pos hx_half
  have hsub : 0 < 2 * x - Real.log (2 * x) := two_mul_sub_log_pos hx_half
  have hα : 0 < radfordAlpha := radfordAlpha_pos
  have h1α : 0 < 1 - radfordAlpha := one_sub_radfordAlpha_pos
  have hsqrt : 0 < Real.sqrt (2 * x) := Real.sqrt_pos.mpr (by linarith)
  rw [radfordD_eq_decomp hx_half]; positivity

private theorem strictAntiOn_log_div_self :
    StrictAntiOn (fun u : ℝ ↦ Real.log u / u) (Ici (Real.exp 1)) := by
  intro u hu v hv huv
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hv_pos : 0 < v := lt_of_lt_of_le (Real.exp_pos 1) hv
  have hp := strictAntiOn_radfordP hu hv huv
  rwa [radfordP_eq_exp hu_pos, radfordP_eq_exp hv_pos, Real.exp_lt_exp] at hp

private theorem strictAntiOn_two_mul_div_sub_log :
    StrictAntiOn (fun x : ℝ ↦ 2 * x / (2 * x - Real.log (2 * x))) (Ici (Real.exp 1 / 2)) := by
  intro x hx y hy hxy
  dsimp only
  have hx_half : 1 / 2 < x := half_lt_of_exp_one_div_two_le hx
  have hy_half : 1 / 2 < y := half_lt_of_exp_one_div_two_le hy
  have h2x_pos : 0 < 2 * x := by linarith
  have h2y_pos : 0 < 2 * y := by linarith
  have hsub_x : 0 < 2 * x - Real.log (2 * x) := two_mul_sub_log_pos hx_half
  have hsub_y : 0 < 2 * y - Real.log (2 * y) := two_mul_sub_log_pos hy_half
  have hld : Real.log (2 * y) / (2 * y) < Real.log (2 * x) / (2 * x) :=
    strictAntiOn_log_div_self (mem_Ici.mpr (by linarith [mem_Ici.mp hx]))
      (mem_Ici.mpr (by linarith [mem_Ici.mp hy])) (by linarith)
  have h1x : 0 < 1 - Real.log (2 * x) / (2 * x) :=
    (div_pos hsub_x h2x_pos).trans_eq (by field_simp [h2x_pos.ne'])
  have hinv := one_div_lt_one_div_of_lt h1x (by linarith :
    1 - Real.log (2 * x) / (2 * x) < 1 - Real.log (2 * y) / (2 * y))
  have heq_x : 1 / (1 - Real.log (2 * x) / (2 * x)) = 2 * x / (2 * x - Real.log (2 * x)) := by
    field_simp [h2x_pos.ne', hsub_x.ne']
  have heq_y : 1 / (1 - Real.log (2 * y) / (2 * y)) = 2 * y / (2 * y - Real.log (2 * y)) := by
    field_simp [h2y_pos.ne', hsub_y.ne']
  rwa [heq_y, heq_x] at hinv

/-- The lower envelope factor $QL(x)$ is strictly decreasing on $[e / 2, \infty)$. -/
theorem strictAntiOn_radfordQL : StrictAntiOn radfordQL (Ici (Real.exp 1 / 2)) := by
  intro x hx y hy hxy
  have hx_half : 1 / 2 < x := half_lt_of_exp_one_div_two_le hx
  have hy_half : 1 / 2 < y := half_lt_of_exp_one_div_two_le hy
  have hx_pos : 0 < x := by linarith
  have hα : 0 < radfordAlpha := radfordAlpha_pos
  have hlog_lt : Real.log (2 * x) < Real.log (2 * y) :=
    Real.log_lt_log (by linarith) (by linarith)
  have h1 : radfordAlpha / Real.log (2 * y) < radfordAlpha / Real.log (2 * x) :=
    div_lt_div_of_pos_left hα (log_two_mul_pos hx_half) hlog_lt
  have h2 : radfordAlpha / y < radfordAlpha / x :=
    div_lt_div_of_pos_left hα hx_pos hxy
  rw [radfordQL_def, radfordQL_def]; linarith

/-- The upper envelope factor $QR(x)$ is strictly decreasing on $[e / 2, \infty)$. -/
theorem strictAntiOn_radfordQR : StrictAntiOn radfordQR (Ici (Real.exp 1 / 2)) := by
  intro x hx y hy hxy
  have hx_half : 1 / 2 < x := half_lt_of_exp_one_div_two_le hx
  have hy_half : 1 / 2 < y := half_lt_of_exp_one_div_two_le hy
  have hlog_y : 0 < Real.log (2 * y) := log_two_mul_pos hy_half
  have hsub_y : 0 < 2 * y - Real.log (2 * y) := two_mul_sub_log_pos hy_half
  have hlog_lt : Real.log (2 * x) < Real.log (2 * y) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hf1 : 2 / Real.log (2 * y) + 1 < 2 / Real.log (2 * x) + 1 := by
    linarith [div_lt_div_of_pos_left two_pos (log_two_mul_pos hx_half) hlog_lt]
  have hf2 : y / (2 * y - Real.log (2 * y)) < x / (2 * x - Real.log (2 * x)) := by
    have hm := strictAntiOn_two_mul_div_sub_log hx hy hxy
    dsimp only at hm
    linarith [show 2 * y / (2 * y - Real.log (2 * y)) =
        2 * (y / (2 * y - Real.log (2 * y))) by ring,
      show 2 * x / (2 * x - Real.log (2 * x)) =
        2 * (x / (2 * x - Real.log (2 * x))) by ring]
  rw [radfordQR_def, radfordQR_def]
  exact mul_lt_mul'' hf1 hf2 (by positivity) (div_pos (by linarith) hsub_y).le

/-- The envelope gap $D(x)$ is strictly decreasing on $[e^2 / 2, \infty)$. -/
theorem strictAntiOn_radfordD : StrictAntiOn radfordD (Ici (Real.exp 1 ^ 2 / 2)) := by
  have he_gt1 : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsub_Ici : Ici (Real.exp 1 ^ 2 / 2) ⊆ Ici (Real.exp 1 / 2) := fun z hz ↦
    mem_Ici.mpr (by nlinarith [mem_Ici.mp hz])
  intro x hx y hy hxy
  have hx' : x ∈ Ici (Real.exp 1 / 2) := hsub_Ici hx
  have hy' : y ∈ Ici (Real.exp 1 / 2) := hsub_Ici hy
  have hx_half : 1 / 2 < x := half_lt_of_exp_one_div_two_le hx'
  have hy_half : 1 / 2 < y := half_lt_of_exp_one_div_two_le hy'
  have h2x_pos : 0 < 2 * x := by linarith
  have h2y_pos : 0 < 2 * y := by linarith
  have hsub_y : 0 < 2 * y - Real.log (2 * y) := two_mul_sub_log_pos hy_half
  have hα : 0 < radfordAlpha := radfordAlpha_pos
  have h1α : 0 < 1 - radfordAlpha := one_sub_radfordAlpha_pos
  -- Factor 1: 2x / (2x - log(2x))
  have hf1 : 2 * y / (2 * y - Real.log (2 * y)) < 2 * x / (2 * x - Real.log (2 * x)) :=
    strictAntiOn_two_mul_div_sub_log hx' hy' hxy
  -- Factor 2: (x + α) / (2x - log(2x)) = (1/2 + α/(2x)) * (2x / (2x - log(2x)))
  have hf2 : (y + radfordAlpha) / (2 * y - Real.log (2 * y)) <
      (x + radfordAlpha) / (2 * x - Real.log (2 * x)) := by
    have ha : 1 / 2 + radfordAlpha / (2 * y) < 1 / 2 + radfordAlpha / (2 * x) := by
      linarith [div_lt_div_of_pos_left hα h2x_pos (by linarith : 2 * x < 2 * y)]
    have hp := mul_lt_mul'' ha hf1 (by positivity) (div_pos h2y_pos hsub_y).le
    have hx_id : (1 / 2 + radfordAlpha / (2 * x)) * (2 * x / (2 * x - Real.log (2 * x))) =
        (x + radfordAlpha) / (2 * x - Real.log (2 * x)) := by
      have hsub_x : 0 < 2 * x - Real.log (2 * x) := two_mul_sub_log_pos hx_half
      field_simp
    have hy_id : (1 / 2 + radfordAlpha / (2 * y)) * (2 * y / (2 * y - Real.log (2 * y))) =
        (y + radfordAlpha) / (2 * y - Real.log (2 * y)) := by
      field_simp
    rwa [hy_id, hx_id] at hp
  -- Factor 3: (log(2x) / sqrt(2x))^2 via w = sqrt(2x) ≥ e
  have hf3 : (Real.log (2 * y) / Real.sqrt (2 * y)) ^ 2 <
      (Real.log (2 * x) / Real.sqrt (2 * x)) ^ 2 := by
    let wx := Real.sqrt (2 * x)
    let wy := Real.sqrt (2 * y)
    have hwx_ge : Real.exp 1 ≤ wx := by
      rw [← Real.sqrt_sq (Real.exp_pos 1).le]
      exact Real.sqrt_le_sqrt (by linarith [mem_Ici.mp hx])
    have hwx_lt : wx < wy := Real.sqrt_lt_sqrt h2x_pos.le (by linarith)
    have hwy_ge : Real.exp 1 ≤ wy := hwx_ge.trans hwx_lt.le
    have hwy_pos : 0 < wy := (Real.exp_pos 1).trans_le hwy_ge
    have hw_anti : Real.log wy / wy < Real.log wx / wx :=
      strictAntiOn_log_div_self hwx_ge hwy_ge hwx_lt
    have hx_eq : Real.log (2 * x) / wx = 2 * (Real.log wx / wx) := by
      have hsq : 2 * x = wx ^ 2 := (Real.sq_sqrt h2x_pos.le).symm
      rw [hsq, Real.log_pow]; push_cast; ring
    have hy_eq : Real.log (2 * y) / wy = 2 * (Real.log wy / wy) := by
      have hsq : 2 * y = wy ^ 2 := (Real.sq_sqrt h2y_pos.le).symm
      rw [hsq, Real.log_pow]; push_cast; ring
    have hbase_lt : Real.log (2 * y) / wy < Real.log (2 * x) / wx := by
      rw [hy_eq, hx_eq]; linarith
    have hbase_pos : 0 < Real.log (2 * y) / wy := div_pos (log_two_mul_pos hy_half) hwy_pos
    rw [sq, sq]
    exact mul_lt_mul'' hbase_lt hbase_lt hbase_pos.le hbase_pos.le
  rw [radfordD_eq_decomp hy_half, radfordD_eq_decomp hx_half]
  have hs1 : (1 - radfordAlpha) * (2 * y / (2 * y - Real.log (2 * y))) <
      (1 - radfordAlpha) * (2 * x / (2 * x - Real.log (2 * x))) :=
    mul_lt_mul_of_pos_left hf1 h1α
  have hs2 : ((y + radfordAlpha) / (2 * y - Real.log (2 * y))) *
        (Real.log (2 * y) / Real.sqrt (2 * y)) ^ 2 <
      ((x + radfordAlpha) / (2 * x - Real.log (2 * x))) *
        (Real.log (2 * x) / Real.sqrt (2 * x)) ^ 2 :=
    mul_lt_mul'' hf2 hf3 (div_pos (by positivity) hsub_y).le (sq_nonneg _)
  linarith

private theorem tendsto_log_two_mul_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (2 * x)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop two_pos)

private theorem tendsto_log_two_mul_div_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (2 * x) / (2 * x)) atTop (𝓝 0) := by
  have h : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h.comp (tendsto_id.const_mul_atTop two_pos)

/-- Limit $\lim_{x \to \infty} QL(x) = \frac{1}{2}$. -/
theorem tendsto_radfordQL_atTop : Tendsto radfordQL atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun x : ℝ ↦ radfordAlpha / Real.log (2 * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_two_mul_atTop
  have h2 : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * (1 + radfordAlpha / x)) atTop
      (𝓝 ((1 / 2 : ℝ) * (1 + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
  have h : Tendsto (fun x : ℝ ↦ radfordAlpha / Real.log (2 * x) + 1 / 2 * (1 + radfordAlpha / x))
      atTop (𝓝 (1 / 2)) := by simpa using h1.add h2
  exact h.congr fun x ↦ (radfordQL_def x).symm

/-- Limit $\lim_{x \to \infty} QR(x) = \frac{1}{2}$. -/
theorem tendsto_radfordQR_atTop : Tendsto radfordQR atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun x : ℝ ↦ 2 / Real.log (2 * x) + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_log_two_mul_atTop).add tendsto_const_nhds
  have h2 : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) / (1 - Real.log (2 * x) / (2 * x))) atTop
      (𝓝 ((1 / 2 : ℝ) / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_log_two_mul_div_atTop) (by norm_num)
  have hprod : Tendsto (fun x : ℝ ↦ (2 / Real.log (2 * x) + 1) *
      ((1 / 2 : ℝ) / (1 - Real.log (2 * x) / (2 * x)))) atTop (𝓝 (1 / 2)) := by
    simpa using h1.mul h2
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 / 2 : ℝ)] with x hx
  have h2x : 0 < 2 * x := by linarith
  have hsub : 0 < 2 * x - Real.log (2 * x) := two_mul_sub_log_pos hx
  rw [radfordQR_def]; field_simp

/-- Limit $\lim_{x \to \infty} D(x) = 1 - \frac{\log \pi}{2}$. -/
theorem tendsto_radfordD_atTop : Tendsto radfordD atTop (𝓝 (1 - Real.log Real.pi / 2)) := by
  have hf1 : Tendsto (fun x : ℝ ↦ 1 / (1 - Real.log (2 * x) / (2 * x))) atTop
      (𝓝 (1 / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_log_two_mul_div_atTop) (by norm_num)
  have hf2 : Tendsto (fun x : ℝ ↦
      (1 / 2 + radfordAlpha / (2 * x)) / (1 - Real.log (2 * x) / (2 * x))) atTop
      (𝓝 ((1 / 2 + 0) / (1 - 0))) :=
    (tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos))).div
      (tendsto_const_nhds.sub tendsto_log_two_mul_div_atTop) (by norm_num)
  have hf3_base : Tendsto (fun x : ℝ ↦ Real.log (2 * x) / Real.sqrt (2 * x)) atTop (𝓝 0) := by
    have hlog_w : Tendsto (fun w : ℝ ↦ Real.log w / w) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlog_u : Tendsto (fun w : ℝ ↦ 2 * (Real.log w / w)) atTop (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul hlog_w
    have hcomp := hlog_u.comp (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop two_pos))
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    let s : ℝ := Real.sqrt (2 * x)
    change 2 * (Real.log s / s) = Real.log (2 * x) / s
    have hsq : 2 * x = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
    rw [hsq, Real.log_pow]; push_cast; ring
  have hcomb : Tendsto (fun x : ℝ ↦
      (1 - radfordAlpha) * (1 / (1 - Real.log (2 * x) / (2 * x))) +
        ((1 / 2 + radfordAlpha / (2 * x)) / (1 - Real.log (2 * x) / (2 * x))) *
          (Real.log (2 * x) / Real.sqrt (2 * x)) ^ 2) atTop
      (𝓝 (1 - Real.log Real.pi / 2)) := by
    have h := (hf1.const_mul (1 - radfordAlpha)).add (hf2.mul (hf3_base.pow 2))
    simpa [radfordAlpha_def] using h
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (1 / 2 : ℝ)] with x hx
  have h2x : 0 < 2 * x := by linarith
  have hsub : 0 < 2 * x - Real.log (2 * x) := two_mul_sub_log_pos hx
  rw [radfordD_eq_decomp hx]
  congr 1
  · congr 1; field_simp
  · congr 1; field_simp

/-! ### Threshold $D(x) < 1$ on $[3.92466, \infty)$ and two-value narrowing of $\sigma_n$ -/

/-- Domain comparison $\frac{e^2}{2} < 3.92466$. -/
theorem exp_one_sq_div_two_lt : Real.exp 1 ^ 2 / 2 < 3.92466 := by
  have he_lt : Real.exp 1 < 2.7182819 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith [Real.exp_pos 1]

/-- Sharpness witness $1 < D(3.92465)$ just below the threshold $3.92466$. -/
theorem one_lt_radfordD_392465 : 1 < radfordD 3.92465 := by
  have hx : (1 / 2 : ℝ) < 3.92465 := by norm_num
  have h2x : (2 : ℝ) * 3.92465 = 7.8493 := by norm_num
  obtain ⟨hlo, hhi⟩ := log_approx_of_two_three_five (u := 7.8493) (by norm_num) 10 5 9
    (B := 2 / 100000) (by norm_num) (by norm_num)
  have hl_lo : 2.0604243534 < Real.log 7.8493 := by norm_num at hlo ⊢; linarith
  have hl_hi : Real.log 7.8493 < 2.0604243583 := by norm_num at hhi ⊢; linarith
  have ha_hi : radfordAlpha < 0.5723649443 := radfordAlpha_tight_bounds.2
  have ha_pos : 0 < radfordAlpha := radfordAlpha_pos
  rw [radfordD_def, log_mul_radfordQR_eq hx, log_mul_radfordQL_eq hx, h2x]
  have hqr : 2.7528219 <
      (7.8493 + 3.92465 * Real.log 7.8493) / (7.8493 - Real.log 7.8493) :=
    (lt_div_iff₀ (by norm_num at hl_hi; linarith)).mpr (by norm_num at hl_lo ⊢; linarith)
  have hprod : Real.log 7.8493 * (3.92465 + radfordAlpha) <
      2.0604243583 * (3.92465 + 0.5723649443) :=
    mul_lt_mul'' hl_hi (by linarith) (by norm_num at hl_lo; linarith) (by linarith)
  have hdiv := div_lt_div_of_pos_right hprod (by norm_num : (0 : ℝ) < 7.8493)
  have hql : radfordAlpha + Real.log 7.8493 * ((3.92465 + radfordAlpha) / 7.8493) <
      2.7528219 - 1 := by
    rw [show Real.log 7.8493 * ((3.92465 + radfordAlpha) / 7.8493) =
      Real.log 7.8493 * (3.92465 + radfordAlpha) / 7.8493 by ring]
    norm_num at ha_hi hdiv ⊢; linarith
  linarith

/-- Threshold value $D(3.92466) < 1$. -/
theorem radfordD_392466_lt_one : radfordD 3.92466 < 1 := by
  have hx : (1 / 2 : ℝ) < 3.92466 := by norm_num
  have h2x : (2 : ℝ) * 3.92466 = 7.84932 := by norm_num
  obtain ⟨hlo, hhi⟩ := log_approx_of_two_three_five (u := 7.84932) (by norm_num) 10 5 9
    (B := 2 / 100000) (by norm_num) (by norm_num)
  have hl_lo : 2.0604269014 < Real.log 7.84932 := by norm_num at hlo ⊢; linarith
  have hl_hi : Real.log 7.84932 < 2.0604269063 := by norm_num at hhi ⊢; linarith
  have ha_lo : 0.5723649416 < radfordAlpha := radfordAlpha_tight_bounds.1
  rw [radfordD_def, log_mul_radfordQR_eq hx, log_mul_radfordQL_eq hx, h2x]
  have hqr : (7.84932 + 3.92466 * Real.log 7.84932) / (7.84932 - Real.log 7.84932) <
      2.7528226 :=
    (div_lt_iff₀ (by norm_num at hl_hi; linarith)).mpr (by norm_num at hl_hi ⊢; linarith)
  have hprod : 2.0604269014 * (3.92466 + 0.5723649416) <
      Real.log 7.84932 * (3.92466 + radfordAlpha) :=
    mul_lt_mul'' hl_lo (by linarith) (by norm_num) (by norm_num)
  have hdiv := div_lt_div_of_pos_right hprod (by norm_num : (0 : ℝ) < 7.84932)
  have hql : 2.7528226 - 1 <
      radfordAlpha + Real.log 7.84932 * ((3.92466 + radfordAlpha) / 7.84932) := by
    rw [show Real.log 7.84932 * ((3.92466 + radfordAlpha) / 7.84932) =
      Real.log 7.84932 * (3.92466 + radfordAlpha) / 7.84932 by ring]
    norm_num at ha_lo hdiv ⊢; linarith
  linarith

/-- For all $x \ge 3.92466$, $D(x) < 1$. -/
theorem radfordD_lt_one {x : ℝ} (hx : 3.92466 ≤ x) : radfordD x < 1 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact radfordD_392466_lt_one
  · exact (strictAntiOn_radfordD (mem_Ici.mpr exp_one_sq_div_two_lt.le)
      (mem_Ici.mpr (exp_one_sq_div_two_lt.le.trans hx)) hlt).trans radfordD_392466_lt_one

/-- For every integer $n \ge 4$, $\sigma_n$ belongs to the open interval
$(\log(2n) QL(n), \log(2n) QR(n) + 1)$. -/
theorem sigma_mem_Ioo_log_envelopes {n : ℕ} (hn : 4 ≤ n) :
    (sigma n : ℝ) ∈
      Ioo (Real.log (2 * (n : ℝ)) * radfordQL n) (Real.log (2 * (n : ℝ)) * radfordQR n + 1) :=
  ⟨log_mul_radfordQL_lt_sigma (by omega), sigma_lt_log_mul_radfordQR_add_one (by omega)⟩

/-- For $n \ge 4$, every integer $\ell$ in $(\log(2n) QL(n), \log(2n) QR(n) + 1)$ equals one of
two consecutive integers $m$ or $m + 1$. -/
theorem exists_two_int_Ioo_log_envelopes {n : ℕ} (hn : 4 ≤ n) :
    ∃ m : ℤ, ∀ ℓ : ℤ,
      (Real.log (2 * (n : ℝ)) * radfordQL n < (ℓ : ℝ) ∧
        (ℓ : ℝ) < Real.log (2 * (n : ℝ)) * radfordQR n + 1) →
      ℓ = m ∨ ℓ = m + 1 := by
  let a : ℝ := Real.log (2 * (n : ℝ)) * radfordQL n
  let b : ℝ := Real.log (2 * (n : ℝ)) * radfordQR n + 1
  have hn_ge : (3.92466 : ℝ) ≤ n := by
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hba : b - a < 2 := by
    have hD := radfordD_lt_one hn_ge
    dsimp [a, b]; rw [radfordD_def] at hD; linarith
  refine ⟨⌊a⌋ + 1, fun ℓ ⟨hlo, hhi⟩ ↦ ?_⟩
  have h1 : ⌊a⌋ < ℓ := Int.cast_lt.mp ((Int.floor_le a).trans_lt hlo)
  have h2 : ℓ < ⌊a⌋ + 3 := by
    refine (Int.cast_lt (R := ℝ)).mp ?_
    push_cast
    linarith [Int.lt_floor_add_one a]
  omega

/-- For $n \ge 4$, the set of integers in $(\log(2n) QL(n), \log(2n) QR(n) + 1)$ is finite. -/
theorem finite_int_Ioo_log_envelopes {n : ℕ} (hn : 4 ≤ n) :
    {ℓ : ℤ | Real.log (2 * (n : ℝ)) * radfordQL n < (ℓ : ℝ) ∧
      (ℓ : ℝ) < Real.log (2 * (n : ℝ)) * radfordQR n + 1}.Finite := by
  obtain ⟨m, hm⟩ := exists_two_int_Ioo_log_envelopes hn
  exact ((finite_singleton (m + 1)).insert m).subset fun ℓ hℓ ↦ by
    simpa [mem_insert_iff, mem_singleton_iff] using hm ℓ hℓ

/-- For $n \ge 4$, there are at most two integers $\ell$ in the open interval
$(\log(2n) QL(n), \log(2n) QR(n) + 1)$. -/
theorem ncard_int_Ioo_log_envelopes_le_two {n : ℕ} (hn : 4 ≤ n) :
    {ℓ : ℤ | Real.log (2 * (n : ℝ)) * radfordQL n < (ℓ : ℝ) ∧
      (ℓ : ℝ) < Real.log (2 * (n : ℝ)) * radfordQR n + 1}.ncard ≤ 2 := by
  obtain ⟨m, hm⟩ := exists_two_int_Ioo_log_envelopes hn
  have hsub : {ℓ : ℤ | Real.log (2 * (n : ℝ)) * radfordQL n < (ℓ : ℝ) ∧
      (ℓ : ℝ) < Real.log (2 * (n : ℝ)) * radfordQR n + 1} ⊆ ({m, m + 1} : Set ℤ) :=
    fun ℓ hℓ ↦ by simpa [mem_insert_iff, mem_singleton_iff] using hm ℓ hℓ
  exact (ncard_le_ncard hsub ((finite_singleton (m + 1)).insert m)).trans_eq
    (ncard_pair (by omega))

/-- Explicit two-value narrowing of $\sigma_n$ for $n \ge 4$:
$\sigma_n \in \{\lfloor \log(2n) QL(n) \rfloor + 1, \lfloor \log(2n) QL(n) \rfloor + 2\}$. -/
theorem sigma_eq_floor_log_mul_radfordQL_add_one_or {n : ℕ} (hn : 4 ≤ n) :
    sigma n = ⌊Real.log (2 * (n : ℝ)) * radfordQL n⌋ + 1 ∨
      sigma n = ⌊Real.log (2 * (n : ℝ)) * radfordQL n⌋ + 2 := by
  obtain ⟨hlo, hhi⟩ := sigma_mem_Ioo_log_envelopes hn
  set a : ℝ := Real.log (2 * (n : ℝ)) * radfordQL n
  set b : ℝ := Real.log (2 * (n : ℝ)) * radfordQR n + 1
  have hn_ge : (3.92466 : ℝ) ≤ n := by
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hba : b - a < 2 := by
    have hD := radfordD_lt_one hn_ge
    dsimp [a, b]; rw [radfordD_def] at hD; linarith
  have h1 : ⌊a⌋ < sigma n := Int.cast_lt.mp ((Int.floor_le a).trans_lt hlo)
  have h2 : sigma n < ⌊a⌋ + 3 := by
    refine (Int.cast_lt (R := ℝ)).mp ?_
    push_cast
    linarith [Int.lt_floor_add_one a]
  omega

/-! ### Interval-length remarks and counterexample at $x = 100$ -/

private theorem one_sub_radfordAlpha_lt_radfordD {x : ℝ} (hx : 1 / 2 < x) :
    1 - radfordAlpha < radfordD x := by
  have h2x_pos : 0 < 2 * x := by linarith
  have hlog : 0 < Real.log (2 * x) := log_two_mul_pos hx
  have hsub : 0 < 2 * x - Real.log (2 * x) := two_mul_sub_log_pos hx
  have hα : 0 < radfordAlpha := radfordAlpha_pos
  have h1α : 0 < 1 - radfordAlpha := one_sub_radfordAlpha_pos
  have hsqrt : 0 < Real.sqrt (2 * x) := Real.sqrt_pos.mpr h2x_pos
  have hgt1 : 1 < 2 * x / (2 * x - Real.log (2 * x)) :=
    (one_lt_div hsub).mpr (by linarith)
  have hterm1 : 1 - radfordAlpha < (1 - radfordAlpha) * (2 * x / (2 * x - Real.log (2 * x))) :=
    lt_mul_of_one_lt_right h1α hgt1
  have hterm2 : 0 < ((x + radfordAlpha) / (2 * x - Real.log (2 * x))) *
      (Real.log (2 * x) / Real.sqrt (2 * x)) ^ 2 := by positivity
  rw [radfordD_eq_decomp hx]; linarith

/-- Exact lower bound $2 - \alpha < D(x) + 1$ for $x \ge 3.92466$. -/
theorem two_sub_radfordAlpha_lt_radfordD_add_one {x : ℝ} (hx : 3.92466 ≤ x) :
    2 - radfordAlpha < radfordD x + 1 := by
  linarith [one_sub_radfordAlpha_lt_radfordD (by linarith : 1 / 2 < x)]

/-- Numerical lower bound $1.42763 < D(x) + 1$ for $x \ge 3.92466$. -/
theorem radfordD_add_one_gt_142763 {x : ℝ} (hx : 3.92466 ≤ x) :
    1.42763 < radfordD x + 1 := by
  linarith [two_sub_radfordAlpha_lt_radfordD_add_one hx, one_sub_radfordAlpha_bounds.1]

/-- Upper bound $D(x) + 1 < 2$ for $x \ge 3.92466$. -/
theorem radfordD_add_one_lt_two {x : ℝ} (hx : 3.92466 ≤ x) :
    radfordD x + 1 < 2 := by
  linarith [radfordD_lt_one hx]

/-- Counterexample at $x = 100 \ge 3.92466$: $D(100) + 1 < 1.57236$. -/
theorem radfordD_100_add_one_lt : radfordD 100 + 1 < 1.57236 := by
  have hx : (1 / 2 : ℝ) < 100 := by norm_num
  have h2x : (2 : ℝ) * 100 = 200 := by norm_num
  have hlog200 : Real.log 200 = 3 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (200 : ℝ) = (2 : ℝ) ^ 3 * (5 : ℝ) ^ 2 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; rfl
  have hl_lo : 529 / 100 < Real.log 200 := by
    rw [hlog200]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hl_hi : Real.log 200 < 530 / 100 := by
    rw [hlog200]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have ha_lo : 57236 / 100000 < radfordAlpha := by
    have h := radfordAlpha_bounds.1; norm_num at h ⊢; exact h
  rw [radfordD_def, log_mul_radfordQR_eq hx, log_mul_radfordQL_eq hx, h2x]
  have hqr : (200 + 100 * Real.log 200) / (200 - Real.log 200) < 376 / 100 :=
    (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hprod : (529 / 100) * (100 + 57236 / 100000) < Real.log 200 * (100 + radfordAlpha) :=
    mul_lt_mul'' hl_lo (by linarith) (by norm_num) (by norm_num)
  have hdiv := div_lt_div_of_pos_right hprod (by norm_num : (0 : ℝ) < 200)
  have hql : 323 / 100 < radfordAlpha + Real.log 200 * ((100 + radfordAlpha) / 200) := by
    rw [show Real.log 200 * ((100 + radfordAlpha) / 200) =
      Real.log 200 * (100 + radfordAlpha) / 200 by ring]
    linarith
  norm_num; linarith

/-- Negation showing that $1.57236 < D(x) + 1$ does not hold for all $x \ge 3.92466$. -/
theorem not_forall_radfordD_add_one_gt_157236 :
    ¬ ∀ x : ℝ, 3.92466 ≤ x → 1.57236 < radfordD x + 1 := by
  intro h
  linarith [h 100 (by norm_num), radfordD_100_add_one_lt]

/-- For every integer $n \ge 1$, the Robbins interval $[a_{\mathcal{L}}(n), a_{\mathcal{R}}(n) + 1]$
has length strictly greater than $1$. -/
theorem one_lt_aOf_calR_add_one_sub_aOf_calL {n : ℕ} (hn : 1 ≤ n) :
    1 < (aOf calR n + 1) - aOf calL n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  linarith [aOf_calL_lt_aOf_calR hn_pos]

/-- For $n \ge 4$, the closed Robbins interval $[a_{\mathcal{L}}(n), a_{\mathcal{R}}(n) + 1]$ is
contained in the open logarithmic envelope interval $(\log(2n) QL(n), \log(2n) QR(n) + 1)$. -/
theorem Icc_aOf_calL_aOf_calR_add_one_subset_Ioo {n : ℕ} (hn : 4 ≤ n) :
    Icc (aOf calL n) (aOf calR n + 1) ⊆
      Ioo (Real.log (2 * (n : ℝ)) * radfordQL n) (Real.log (2 * (n : ℝ)) * radfordQR n + 1) := by
  have hn_e : Real.exp 1 / 2 ≤ (n : ℝ) := exp_one_div_two_le_of_two_le_nat (by omega)
  have hlo := log_mul_radfordQL_lt_aOf_calL hn_e
  have hhi := aOf_calR_lt_log_mul_radfordQR hn_e
  exact fun t ht ↦ ⟨hlo.trans_le ht.1, ht.2.trans_lt (by linarith)⟩

/-- For $n \ge 4$, the Robbins interval $[a_{\mathcal{L}}(n), a_{\mathcal{R}}(n) + 1]$ has length
strictly less than $2$. -/
theorem aOf_calR_add_one_sub_aOf_calL_lt_two {n : ℕ} (hn : 4 ≤ n) :
    (aOf calR n + 1) - aOf calL n < 2 := by
  have hn_e : Real.exp 1 / 2 ≤ (n : ℝ) := exp_one_div_two_le_of_two_le_nat (by omega)
  have hn_ge : (3.92466 : ℝ) ≤ n := by
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlo := log_mul_radfordQL_lt_aOf_calL hn_e
  have hhi := aOf_calR_lt_log_mul_radfordQR hn_e
  have hD := radfordD_add_one_lt_two hn_ge
  rw [radfordD_def] at hD; linarith

/-! ### Divergence of $\sigma_n$ and infinitely recurring strict increments -/

/-- Divergence $\lim_{n \to \infty} (\sigma_n : \mathbb{R}) = \infty$. -/
theorem tendsto_coe_sigma_atTop : Tendsto (fun n : ℕ ↦ (sigma n : ℝ)) atTop atTop := by
  have hprod : Tendsto (fun x : ℝ ↦ Real.log (2 * x) * radfordQL x) atTop atTop :=
    tendsto_log_two_mul_atTop.atTop_mul_pos (by norm_num : (0 : ℝ) < 1 / 2) tendsto_radfordQL_atTop
  have hnat : Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ)) * radfordQL n) atTop atTop :=
    hprod.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hnat
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (log_mul_radfordQL_lt_sigma hn).le

/-- Divergence $\lim_{n \to \infty} \sigma_n = \infty$ in $\mathbb{Z}$. -/
theorem tendsto_sigma_atTop : Tendsto sigma atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [tendsto_atTop.mp tendsto_coe_sigma_atTop (b : ℝ)] with n hn
  exact Int.cast_le.mp hn

/-- For every threshold $N \ge 1$, there exists $n \ge N$ at which $\sigma_n < \sigma_{n+1}$. -/
theorem exists_sigma_lt_sigma_succ (N : ℕ) (hN : 1 ≤ N) :
    ∃ n : ℕ, N ≤ n ∧ sigma n < sigma (n + 1) := by
  by_contra h
  push Not at h
  have hconst : ∀ m : ℕ, N ≤ m → sigma m = sigma N := by
    intro m hm
    induction hm with
    | refl => rfl
    | @step k hk ih =>
        change sigma (k + 1) = sigma N
        have hle := h k hk
        rcases sigma_succ_eq_or (hN.trans hk) with heq | hinc <;> omega
  obtain ⟨m, hmN, hm_gt⟩ :=
    ((eventually_ge_atTop N).and (tendsto_atTop.mp tendsto_sigma_atTop (sigma N + 1))).exists
  have hm_eq := hconst m hmN
  omega

end Papers.arxiv_2106_02109
