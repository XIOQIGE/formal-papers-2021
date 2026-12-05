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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2106_02109.BasicSeq

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Auxiliary Growth Functions and Exponential-Logarithmic Comparisons

This module formalizes the auxiliary real growth functions $F$, $G$, $GN$, and $H$, together with
the quadratic envelope polynomials $B$, $C$, $B_0$, and $C_0$, their derivatives, monotonicity
properties, asymptotic differences, and sharp numerical threshold inequalities from the second half
of Section 1 of David E. Radford's *Factorials and powers, a minimality result, revisited*
(`arXiv:2106.02109`), proved unconditionally under standard Lean axioms.

## Main declarations

* `radfordF`, `radfordG`, `radfordGN`, `radfordH`: the auxiliary growth functions
  $F(x) = (1 + x)\frac{\log(2x)}{2x - \log(2x)}$, $G(y) = (1 + e^y/2)\frac{y}{e^y - y}$,
  $GN(y) = e^y - (y^2 + 2y - 2)$, and $H(y) = \frac{\log \pi}{2}(1 + y/e^y) + y/2$.
* `radfordB`, `radfordC`, `radfordB0`, `radfordC0`: the quadratic comparison polynomials $B(a, y)$,
  $C(a, y)$, and their $a < \log \pi$ upper envelopes $B_0(y)$ and $C_0(y)$.
* `radfordF_eq_radfordG_log`, `tendsto_radfordG_sub_half_atTop`, `hasDerivAt_radfordG`,
  `radfordGN_pos`, `existsUnique_radfordGN_critical_point`, `strictMonoOn_radfordG`,
  `strictMonoOn_radfordF`: logarithmic change of variables, asymptotic linearity, derivative,
  positivity and critical-point localization of $GN$, and strict monotonicity of $G$ and $F$.
* `tendsto_radfordH_sub_atTop`, `hasDerivAt_radfordH`, `strictMonoOn_radfordH`: asymptotic
  linearity, exact derivative, and strict monotonicity of $H$.
* `tendsto_radfordG_add_sub_radfordH_atTop`, `radfordG_add_sub_radfordH_eq`,
  `exists_radfordG_add_sub_radfordH_pos`, `radfordG_add_sub_radfordH_lt_zero_iff`,
  `radfordB_le_radfordB0`, `radfordC_le_radfordC0`, `strictAntiOn_pow_div_exp_mul`,
  `strictAntiOn_radfordB0_C0_lhs`: exact rational decomposition and sign analysis of
  $G(y + a) - H(y)$.
* `not_radfordB0_C0_lt_at_606520`, `radfordB0_C0_lt_at_606521`,
  `radfordG_add_log_three_lt_radfordH`, `exp_606521_div_two_bounds`,
  `radfordF_three_mul_lt_radfordH_log`: sharp $a = \log 3$ threshold inequalities establishing
  $G(y + \log 3) < H(y)$ for $y \ge 6.06521$ and $F(3x) < H(\log(2x))$ for $x \ge 215.30655$.

## Source correspondence

* `main.tex`, Section 1 (lines 228–246, ``): definitions
  and calculus of $F(x)$, $G(y)$, and $GN(y)$.
* `main.tex`, Section 1 (lines 247–260, ``): definition,
  limit, derivative, and strict monotonicity of $H(y)$.
* `main.tex`, Section 1 (lines 261–290, ``,
  ``, ``): comparison of $G(y + a)$ and $H(y)$ via $B$, $C$, $B_0$,
  and $C_0$.
* `main.tex`, Section 1 (lines 291–300, ``,
  ``): specialization to $a = \log 3$ and threshold $x \ge 215.30655$.

## Formalization Notes

* In `arXiv:2106.02109`, Section 1, line 245 locates the critical point $y_0 \ge 0$ of $GN$ in
  $1.67834 < y_0 < 1.67845 = r$, writes $QN(r) > 0$ (a typographical slip for $GN(r) > 0$), and
  asserts $2.6784 > e^r / 2$ (with line 304 also writing $[2.7684, \infty)$). In fact
  $1.67834 < y_0 < 1.67835$ (`existsUnique_radfordGN_critical_point`), and while
  $e^{1.67835} / 2 < 2.6784$ (`exp_167835_div_two_lt`), for $r = 1.67845$ as printed one has
  $2.6784 < e^{1.67845} / 2$ (`lt_exp_167845_div_two`). Because $GN(y) > 0$ holds on all of
  $[0, \infty)$ (`radfordGN_pos`), $F$ is strictly increasing on $[1/2, \infty)$
  (`strictMonoOn_radfordF`), and hence on $[e^{1.67845}/2, \infty)$, $[2.6784, \infty)$, and
  $[2.7684, \infty)$.
* In `arXiv:2106.02109`, Section 1, line 257 writes
  $H'(y) = \frac{1}{2}\left(\frac{e^y - y + 1}{e^y}\right)$ for
  $H(y) = \frac{\log \pi}{2}(1 + y / e^y) + y / 2$. Differentiating $H(y)$ yields
  $H'(y) = \frac{1}{2}\left(\frac{e^y + (\log \pi)(1 - y)}{e^y}\right)$ (`hasDerivAt_radfordH`),
  differing from line 257 at every $y \ne 1$, including $y = 0 \ge 0$
  (`deriv_radfordH_ne_of_ne_one`, `deriv_radfordH_zero_ne`). Since
  $e^y + (\log \pi)(1 - y) > 0$ for all $y \ge 0$, strict monotonicity of $H$ on $[0, \infty)$
  holds unchanged (`strictMonoOn_radfordH`).
-/

public section

open Filter Finset Set Topology

namespace Papers.arxiv_2106_02109

/-! ### Definitions of $F$, $G$, $GN$, $H$, $B$, $C$, $B_0$, and $C_0$ -/

/-- Auxiliary growth function $F(x) = (1 + x) \frac{\log(2x)}{2x - \log(2x)}$. -/
noncomputable def radfordF (x : ℝ) : ℝ :=
  (1 + x) * (Real.log (2 * x) / (2 * x - Real.log (2 * x)))

/-- Definitional unfolding of `radfordF`. -/
theorem radfordF_def (x : ℝ) :
    radfordF x = (1 + x) * (Real.log (2 * x) / (2 * x - Real.log (2 * x))) := by rfl

/-- Logarithmic growth function $G(y) = (1 + e^y / 2) \frac{y}{e^y - y}$. -/
noncomputable def radfordG (y : ℝ) : ℝ :=
  (1 + Real.exp y / 2) * (y / (Real.exp y - y))

/-- Definitional unfolding of `radfordG`. -/
theorem radfordG_def (y : ℝ) :
    radfordG y = (1 + Real.exp y / 2) * (y / (Real.exp y - y)) := by rfl

/-- Numerator factor $GN(y) = e^y - (y^2 + 2y - 2)$ in the derivative of $G(y)$. -/
noncomputable def radfordGN (y : ℝ) : ℝ :=
  Real.exp y - (y ^ 2 + 2 * y - 2)

/-- Definitional unfolding of `radfordGN`. -/
theorem radfordGN_def (y : ℝ) : radfordGN y = Real.exp y - (y ^ 2 + 2 * y - 2) := by rfl

/-- Lower logarithmic envelope $H(y) = \frac{\log \pi}{2} (1 + y / e^y) + y / 2$. -/
noncomputable def radfordH (y : ℝ) : ℝ :=
  (Real.log Real.pi / 2) * (1 + y / Real.exp y) + y / 2

/-- Definitional unfolding of `radfordH`. -/
theorem radfordH_def (y : ℝ) :
    radfordH y = (Real.log Real.pi / 2) * (1 + y / Real.exp y) + y / 2 := by rfl

/-- Quadratic coefficient $B(a, y) = y^2 + (2 + a + (\log \pi)(1 - e^a)) y + a(2 + \log \pi)$ in
the rational decomposition of $G(y + a) - H(y)$. -/
noncomputable def radfordB (a y : ℝ) : ℝ :=
  y ^ 2 + (2 + a + Real.log Real.pi * (1 - Real.exp a)) * y + a * (2 + Real.log Real.pi)

/-- Definitional unfolding of `radfordB`. -/
theorem radfordB_def (a y : ℝ) :
    radfordB a y =
      y ^ 2 + (2 + a + Real.log Real.pi * (1 - Real.exp a)) * y + a * (2 + Real.log Real.pi) := by
  rfl

/-- Quadratic coefficient $C(a, y) = y(y + a) \log \pi$ in the rational decomposition of
$G(y + a) - H(y)$. -/
noncomputable def radfordC (a y : ℝ) : ℝ :=
  y * (y + a) * Real.log Real.pi

/-- Definitional unfolding of `radfordC`. -/
theorem radfordC_def (a y : ℝ) : radfordC a y = y * (y + a) * Real.log Real.pi := by rfl

/-- Upper-bounding quadratic $B_0(y) = y^2 + (2 + \log \pi) y + (\log \pi)(2 + \log \pi)$ for
$B(a, y)$ when $0 \le a \le \log \pi$ and $y \ge 0$. -/
noncomputable def radfordB0 (y : ℝ) : ℝ :=
  y ^ 2 + (2 + Real.log Real.pi) * y + Real.log Real.pi * (2 + Real.log Real.pi)

/-- Definitional unfolding of `radfordB0`. -/
theorem radfordB0_def (y : ℝ) :
    radfordB0 y =
      y ^ 2 + (2 + Real.log Real.pi) * y + Real.log Real.pi * (2 + Real.log Real.pi) := by rfl

/-- Upper-bounding quadratic $C_0(y) = y(y + \log \pi) \log \pi$ for $C(a, y)$ when
$a \le \log \pi$ and $y \ge 0$. -/
noncomputable def radfordC0 (y : ℝ) : ℝ :=
  y * (y + Real.log Real.pi) * Real.log Real.pi

/-- Definitional unfolding of `radfordC0`. -/
theorem radfordC0_def (y : ℝ) :
    radfordC0 y = y * (y + Real.log Real.pi) * Real.log Real.pi := by rfl

/-! ### Algebraic identities, positivity of denominators, and limits of $G$ and $H$ -/

private theorem one_le_exp_sub (y : ℝ) : 1 ≤ Real.exp y - y := by
  linarith [Real.add_one_le_exp y]

private theorem exp_sub_pos (y : ℝ) : 0 < Real.exp y - y := by
  linarith [one_le_exp_sub y]

/-- Lower bound $1 \le 2x - \log(2x)$ for all $x > 0$. -/
theorem one_le_two_mul_sub_log {x : ℝ} (hx : 0 < x) : 1 ≤ 2 * x - Real.log (2 * x) := by
  have h2x : 0 < 2 * x := by positivity
  have hexp := Real.add_one_le_exp (Real.log (2 * x))
  rw [Real.exp_log h2x] at hexp
  linarith

/-- Rational identity $1 + F(x) = \frac{2x + x \log(2x)}{2x - \log(2x)}$ for $x > 0$. -/
theorem one_add_radfordF_eq {x : ℝ} (hx : 0 < x) :
    1 + radfordF x = (2 * x + x * Real.log (2 * x)) / (2 * x - Real.log (2 * x)) := by
  have hden : 2 * x - Real.log (2 * x) ≠ 0 := by linarith [one_le_two_mul_sub_log hx]
  refine (eq_div_iff hden).mpr ?_
  rw [radfordF_def, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden]
  ring

/-- Single-fraction representation $G(y) = \frac{1}{2} \frac{2y + y e^y}{e^y - y}$. -/
theorem radfordG_eq_half_mul (y : ℝ) :
    radfordG y = 1 / 2 * ((2 * y + y * Real.exp y) / (Real.exp y - y)) := by
  rw [radfordG_def]
  ring

/-- Single-fraction representation
$H(y) = \frac{1}{2} \frac{(\log \pi)(y + e^y) + y e^y}{e^y}$. -/
theorem radfordH_eq_half_mul (y : ℝ) :
    radfordH y =
      1 / 2 * ((Real.log Real.pi * (y + Real.exp y) + y * Real.exp y) / Real.exp y) := by
  have hexp : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
  rw [radfordH_def]
  field_simp [hexp]
  ring

/-- Change-of-variables identity $F(x) = G(\log(2x))$ for every $x > 0$. -/
theorem radfordF_eq_radfordG_log_of_pos {x : ℝ} (hx : 0 < x) :
    radfordF x = radfordG (Real.log (2 * x)) := by
  have h2x : 0 < 2 * x := by positivity
  rw [radfordF_def, radfordG_def, Real.exp_log h2x]
  ring

/-- Change-of-variables identity $F(x) = G(\log(2x))$ for $x \ge 1 / 2$. -/
theorem radfordF_eq_radfordG_log {x : ℝ} (hx : 1 / 2 ≤ x) :
    radfordF x = radfordG (Real.log (2 * x)) :=
  radfordF_eq_radfordG_log_of_pos (by linarith)

/-- Evaluation of $H(\log(2x))$ for $x > 0$:
$H(\log(2x)) = \frac{\log \pi}{2} + \log(2x) \frac{x + (\log \pi) / 2}{2x}$. -/
theorem radfordH_log_two_mul {x : ℝ} (hx : 0 < x) :
    radfordH (Real.log (2 * x)) =
      Real.log Real.pi / 2 + Real.log (2 * x) * ((x + Real.log Real.pi / 2) / (2 * x)) := by
  have h2x : 0 < 2 * x := by positivity
  rw [radfordH_def, Real.exp_log h2x]
  field_simp [hx.ne']
  ring

private theorem tendsto_pow_div_exp_atTop (k : ℕ) :
    Tendsto (fun y : ℝ ↦ y ^ k / Real.exp y) atTop (𝓝 0) := by
  refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).congr fun y ↦ ?_
  rw [Real.exp_neg, div_eq_mul_inv]

/-- Asymptotic linearity $\lim_{y \to \infty} (G(y) - \frac{1}{2} y) = 0$. -/
theorem tendsto_radfordG_sub_half_atTop :
    Tendsto (fun y ↦ radfordG y - 1 / 2 * y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ y / Real.exp y) atTop (𝓝 0) := by
    simpa using tendsto_pow_div_exp_atTop 1
  have h2 : Tendsto (fun y : ℝ ↦ y ^ 2 / Real.exp y) atTop (𝓝 0) :=
    tendsto_pow_div_exp_atTop 2
  have hnum : Tendsto (fun y : ℝ ↦ 2 * (y / Real.exp y) + y ^ 2 / Real.exp y) atTop (𝓝 0) := by
    simpa using (h1.const_mul 2).add h2
  have hden : Tendsto (fun y : ℝ ↦ 1 - y / Real.exp y) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h1
  have hquot : Tendsto (fun y : ℝ ↦
      (1 / 2 : ℝ) * ((2 * (y / Real.exp y) + y ^ 2 / Real.exp y) / (1 - y / Real.exp y)))
      atTop (𝓝 0) := by
    simpa using (hnum.div hden one_ne_zero).const_mul (1 / 2 : ℝ)
  refine hquot.congr fun y ↦ ?_
  have hexp : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
  have hsub : Real.exp y - y ≠ 0 := (exp_sub_pos y).ne'
  have hsub' : 1 - y / Real.exp y ≠ 0 := by
    intro h0
    have : Real.exp y - y = 0 := by
      have := congrArg (· * Real.exp y) h0
      field_simp [hexp] at this
      linarith
    exact hsub this
  rw [radfordG_eq_half_mul]
  field_simp [hexp, hsub, hsub']
  ring

/-- Asymptotic linearity $\lim_{y \to \infty} (H(y) - \frac{1}{2}(y + \log \pi)) = 0$. -/
theorem tendsto_radfordH_sub_atTop :
    Tendsto (fun y ↦ radfordH y - 1 / 2 * (y + Real.log Real.pi)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ y / Real.exp y) atTop (𝓝 0) := by
    simpa using tendsto_pow_div_exp_atTop 1
  have hm : Tendsto (fun y : ℝ ↦ (Real.log Real.pi / 2) * (y / Real.exp y)) atTop (𝓝 0) := by
    simpa using h1.const_mul (Real.log Real.pi / 2)
  refine hm.congr fun y ↦ ?_
  rw [radfordH_def]
  ring

/-! ### High-precision numerical bounds on $\log \pi$ and exponentials -/

private theorem div_lt_div_of_lt_of_lt {a b c d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hab : a < b) (hdc : d < c) : a / c < b / d :=
  lt_of_le_of_lt (div_le_div_of_nonneg_left ha hd hdc.le) (div_lt_div_of_pos_right hab hd)

private theorem div_lt_div_of_lt_of_le {a b c d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hab : a < b) (hdc : d ≤ c) : a / c < b / d :=
  lt_of_le_of_lt (div_le_div_of_nonneg_left ha hd hdc) (div_lt_div_of_pos_right hab hd)

private theorem log_pi_bounds_d8 :
    1.14472988 < Real.log Real.pi ∧ Real.log Real.pi < 1.14472990 := by
  have hpi_lo : (3.1415926535 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.1415926536 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  set c : ℝ := 5 ^ 8 / (2 ^ 9 * 3 ^ 5)
  set r : ℝ := 1 - Real.pi / c
  have hc_pos : 0 < c := by positivity
  have hr_lo : (-0.0006128425 : ℝ) < r := by
    simp only [r, c]
    linarith
  have hr_hi : r < (-0.0006128424 : ℝ) := by
    simp only [r, c]
    linarith
  have hr_abs : |r| < 0.0006128425 := abs_lt.mpr ⟨hr_lo, by linarith⟩
  have h1mr_pos : 0 < 1 - r := by linarith
  have hpi_eq : Real.pi = c * (1 - r) := by
    simp only [r]
    field_simp [hc_pos.ne']
    ring
  have hlog_c : Real.log c = 8 * Real.log 5 - 9 * Real.log 2 - 5 * Real.log 3 := by
    simp only [c]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hlog_pi : Real.log Real.pi = Real.log c + Real.log (1 - r) := by
    rw [hpi_eq, Real.log_mul hc_pos.ne' h1mr_pos.ne']
  have hser := Real.abs_log_sub_add_sum_range_le (lt_trans hr_abs (by norm_num)) 2
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, pow_one] at hser
  have herr : |r| ^ (2 + 1) / (1 - |r|) < (231 : ℝ) / 10 ^ 12 := by
    have hnum : |r| ^ 3 < (0.0006128425 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hr_abs (abs_nonneg r) (by decide)
    have hden : (1 - 0.0006128425 : ℝ) < 1 - |r| := by linarith
    have hq : |r| ^ 3 / (1 - |r|) < (0.0006128425 : ℝ) ^ 3 / (1 - 0.0006128425) :=
      div_lt_div_of_lt_of_lt (by positivity) (by norm_num) hnum hden
    exact lt_trans hq (by norm_num)
  have habs := abs_lt.mp (lt_of_le_of_lt hser herr)
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := Real.log_two_lt_d9
  have hl3_lo := Real.log_three_gt_d9
  have hl3_hi := Real.log_three_lt_d9
  have hl5_lo := Real.log_five_gt_d9
  have hl5_hi := Real.log_five_lt_d9
  rw [hlog_pi, hlog_c]
  constructor <;> nlinarith [habs.1, habs.2]

private theorem exp_two_sub_bounds {v a b : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hlo : a < (2.7182818283 : ℝ) ^ 2 /
      ((∑ m ∈ range 7, v ^ m / (m.factorial : ℝ)) + v ^ 7 * 8 / ((7 : ℕ).factorial * 7)))
    (hhi : (2.7182818286 : ℝ) ^ 2 / (∑ m ∈ range 7, v ^ m / (m.factorial : ℝ)) < b) :
    a < Real.exp (2 - v) ∧ Real.exp (2 - v) < b := by
  have he_lo := Real.exp_one_gt_d9
  have he_hi := Real.exp_one_lt_d9
  have hev_lo : ∑ m ∈ range 7, v ^ m / (m.factorial : ℝ) ≤ Real.exp v :=
    Real.sum_le_exp_of_nonneg hv0 7
  have hev_hi : Real.exp v ≤
      (∑ m ∈ range 7, v ^ m / (m.factorial : ℝ)) + v ^ 7 * (7 + 1) / ((7 : ℕ).factorial * 7) :=
    Real.exp_bound' hv0 hv1 (by decide : 0 < 7)
  have hsum_pos : 0 < ∑ m ∈ range 7, v ^ m / (m.factorial : ℝ) := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    positivity
  have heq : Real.exp (2 - v) = Real.exp 1 ^ 2 / Real.exp v := by
    rw [Real.exp_sub, show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  rw [heq]
  have he2_lo : (2.7182818283 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
    pow_lt_pow_left₀ he_lo (by norm_num) (by decide)
  have he2_hi : Real.exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by decide)
  refine ⟨lt_trans hlo ?_, ?_⟩
  · refine div_lt_div_of_lt_of_le (by norm_num) (Real.exp_pos v) he2_lo ?_
    norm_num at hev_hi ⊢
    exact hev_hi
  · exact lt_trans (div_lt_div_of_lt_of_le (sq_pos_of_pos (Real.exp_pos 1)).le hsum_pos
      he2_hi hev_lo) hhi

private theorem exp_six_add_bounds {u a b : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hlo : a < (2.7182818283 : ℝ) ^ 6 * (∑ m ∈ range 5, u ^ m / (m.factorial : ℝ)))
    (hhi : (2.7182818286 : ℝ) ^ 6 *
      ((∑ m ∈ range 5, u ^ m / (m.factorial : ℝ)) + u ^ 5 * 6 / ((5 : ℕ).factorial * 5)) < b) :
    a < Real.exp (6 + u) ∧ Real.exp (6 + u) < b := by
  have he_lo := Real.exp_one_gt_d9
  have he_hi := Real.exp_one_lt_d9
  have heu_lo : ∑ m ∈ range 5, u ^ m / (m.factorial : ℝ) ≤ Real.exp u :=
    Real.sum_le_exp_of_nonneg hu0 5
  have heu_hi : Real.exp u ≤
      (∑ m ∈ range 5, u ^ m / (m.factorial : ℝ)) + u ^ 5 * (5 + 1) / ((5 : ℕ).factorial * 5) :=
    Real.exp_bound' hu0 hu1 (by decide : 0 < 5)
  have hsum_pos : 0 < ∑ m ∈ range 5, u ^ m / (m.factorial : ℝ) := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    positivity
  have heq : Real.exp (6 + u) = Real.exp 1 ^ 6 * Real.exp u := by
    rw [Real.exp_add, show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  rw [heq]
  have he6_lo : (2.7182818283 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
    pow_lt_pow_left₀ he_lo (by norm_num) (by decide)
  have he6_hi : Real.exp 1 ^ 6 < (2.7182818286 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by decide)
  refine ⟨lt_trans hlo ?_, lt_trans ?_ hhi⟩
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right he6_lo hsum_pos)
      (mul_le_mul_of_nonneg_left heu_lo (pow_nonneg (Real.exp_pos 1).le 6))
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_pos 1).le 6))
      (mul_lt_mul_of_pos_right he6_hi (by positivity))
    norm_num at heu_hi ⊢
    exact heu_hi

/-! ### Derivative of $G$, positivity and critical point of $GN$, and monotonicity of $G$ and $F$ -/

/-- Exact derivative of $G$: $G'(y) = \frac{e^y GN(y)}{2(e^y - y)^2}$ for all $y \in \mathbb{R}$. -/
theorem hasDerivAt_radfordG (y : ℝ) :
    HasDerivAt radfordG (Real.exp y * radfordGN y / (2 * (Real.exp y - y) ^ 2)) y := by
  have hden : Real.exp y - y ≠ 0 := (exp_sub_pos y).ne'
  have hu : HasDerivAt (fun t ↦ 2 * t + t * Real.exp t)
      (2 + (1 * Real.exp y + y * Real.exp y)) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := by
      simpa using (hasDerivAt_id y).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.exp t) (1 * Real.exp y + y * Real.exp y) y :=
      (hasDerivAt_id y).mul (Real.hasDerivAt_exp y)
    exact h1.add h2
  have hv : HasDerivAt (fun t ↦ Real.exp t - t) (Real.exp y - 1) y :=
    (Real.hasDerivAt_exp y).sub (hasDerivAt_id y)
  have hq : HasDerivAt (fun t ↦ 1 / 2 * ((2 * t + t * Real.exp t) / (Real.exp t - t)))
      (Real.exp y * radfordGN y / (2 * (Real.exp y - y) ^ 2)) y :=
    ((hu.div hv hden).const_mul (1 / 2 : ℝ)).congr_deriv (by
      rw [radfordGN_def]
      field_simp [hden]
      ring)
  exact hq.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ radfordG_eq_half_mul t)

/-- Strict positivity $GN(y) > 0$ for every $y \ge 0$. -/
theorem radfordGN_pos {y : ℝ} (hy : 0 ≤ y) : 0 < radfordGN y := by
  have hexp := Real.sum_le_exp_of_nonneg hy 5
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, pow_one, div_one, zero_add] at hexp
  have hpoly : 24 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 - (y ^ 2 + 2 * y - 2)) =
      (y ^ 2 + 2 * y - 8) ^ 2 + 8 * y + 8 := by ring
  rw [radfordGN_def]
  nlinarith

/-- Positivity $GN(1.67845) > 0$ at $r = 1.67845$. -/
theorem radfordGN_167845_pos : 0 < radfordGN 1.67845 :=
  radfordGN_pos (by norm_num)

private theorem hasDerivAt_radfordGN (y : ℝ) :
    HasDerivAt radfordGN (Real.exp y - 2 * y - 2) y := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 2 * t - 2) (2 * y + 2) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := by
      simpa using (hasDerivAt_id y).const_mul 2
    exact ((h1.add h2).sub_const 2).congr_deriv (by ring)
  exact ((Real.hasDerivAt_exp y).sub hp).congr_deriv (by ring)

private theorem deriv_radfordGN_eq (y : ℝ) : deriv radfordGN y = Real.exp y - 2 * y - 2 :=
  (hasDerivAt_radfordGN y).deriv

/-- Existence, uniqueness, localization, and monotonicity for the critical point $y_0 \ge 0$ of
$GN$: there is a unique $y_0 \ge 0$ with $GN'(y_0) = 0$, and it satisfies
$1.67834 < y_0 < 1.67835$ (hence $1.67834 < y_0 < 1.67845$) and makes $GN$ strictly increasing on
$[y_0, \infty)$. -/
theorem existsUnique_radfordGN_critical_point :
    (∃! y0 : ℝ, 0 ≤ y0 ∧ deriv radfordGN y0 = 0) ∧
      ∀ y0 : ℝ, 0 ≤ y0 → deriv radfordGN y0 = 0 →
        (1.67834 < y0 ∧ y0 < 1.67835) ∧ StrictMonoOn radfordGN (Ici y0) := by
  let g : ℝ → ℝ := fun y ↦ Real.exp y - 2 * y - 2
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (Real.exp y - 2) y := fun y ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := by
      simpa using (hasDerivAt_id y).const_mul 2
    exact (((Real.hasDerivAt_exp y).sub h2).sub_const 2).congr_deriv (by ring)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.sub (continuous_const.mul continuous_id)).sub continuous_const
  have hg_neg_le_log2 : ∀ y ∈ Icc (0 : ℝ) (Real.log 2), g y < 0 := fun y hy ↦ by
    have hexp : Real.exp y ≤ 2 := by
      simpa [Real.exp_log two_pos] using Real.exp_le_exp.mpr hy.2
    have hlt_or_eq := lt_or_eq_of_le hy.1
    rcases hlt_or_eq with hy_pos | rfl
    · dsimp [g]; linarith
    · dsimp [g]; norm_num
  have hg_mono : StrictMonoOn g (Ici (Real.log 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) hg_cont.continuousOn fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [(hg_deriv y).deriv]
    have h2 : 2 < Real.exp y := by
      simpa [Real.exp_log two_pos] using Real.exp_lt_exp.mpr hy
    linarith
  have he34 : Real.exp 1.67834 < 5.35668 := by
    have hb := exp_two_sub_bounds (v := 0.32166) (a := 5.35665) (b := 5.35668)
      (by norm_num) (by norm_num)
      (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
      (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
    simpa [show (2 : ℝ) - 0.32166 = 1.67834 by norm_num] using hb.2
  have he35 : 5.35670 < Real.exp 1.67835 := by
    have hb := exp_two_sub_bounds (v := 0.32165) (a := 5.35670) (b := 5.35672)
      (by norm_num) (by norm_num)
      (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
      (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
    simpa [show (2 : ℝ) - 0.32165 = 1.67835 by norm_num] using hb.1
  have hg34 : g 1.67834 < 0 := by dsimp [g]; linarith
  have hg35 : 0 < g 1.67835 := by dsimp [g]; linarith
  have h0_mem : (0 : ℝ) ∈ Icc (g 1.67834) (g 1.67835) := ⟨hg34.le, hg35.le⟩
  obtain ⟨y0, hy0_mem, hy0_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1.67834 : ℝ) ≤ 1.67835) hg_cont.continuousOn h0_mem
  have hl2_lt_34 : Real.log 2 < 1.67834 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have huniq : ∀ y : ℝ, 0 ≤ y → g y = 0 → y = y0 := fun y hy hgy ↦ by
    have hy_gt : Real.log 2 < y := by
      by_contra hle
      push Not at hle
      exact (hg_neg_le_log2 y ⟨hy, hle⟩).ne hgy
    have hy0_gt : Real.log 2 < y0 := lt_of_lt_of_le hl2_lt_34 hy0_mem.1
    exact hg_mono.injOn hy_gt.le hy0_gt.le (hgy.trans hy0_eq.symm)
  have hy0_Ioo : 1.67834 < y0 ∧ y0 < 1.67835 := by
    refine ⟨lt_of_le_of_ne hy0_mem.1 fun h ↦ ?_, lt_of_le_of_ne hy0_mem.2 fun h ↦ ?_⟩
    · exact hg34.ne (h ▸ hy0_eq)
    · exact hg35.ne' (h ▸ hy0_eq)
  have hmono_GN : StrictMonoOn radfordGN (Ici y0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici y0)
      (fun y _ ↦ (hasDerivAt_radfordGN y).continuousAt.continuousWithinAt) fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [deriv_radfordGN_eq]
    have hy0_ge : Real.log 2 ≤ y0 := (lt_of_lt_of_le hl2_lt_34 hy0_mem.1).le
    have hy_ge : Real.log 2 ≤ y := hy0_ge.trans (mem_Ioi.mp hy).le
    have hlt := hg_mono hy0_ge hy_ge hy
    simpa [g, hy0_eq] using hlt
  refine ⟨⟨y0, ⟨by linarith [hy0_mem.1], ?_⟩, fun y hy ↦ huniq y hy.1 ?_⟩, fun y hy hdy ↦ ?_⟩
  · rwa [deriv_radfordGN_eq]
  · simpa [g, deriv_radfordGN_eq] using hy.2
  · have heqy : y = y0 := huniq y hy (by simpa [g, deriv_radfordGN_eq] using hdy)
    subst heqy
    exact ⟨hy0_Ioo, hmono_GN⟩

/-- Strict monotonicity of $G$ on $[0, \infty)$. -/
theorem strictMonoOn_radfordG : StrictMonoOn radfordG (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun y _ ↦ (hasDerivAt_radfordG y).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ici] at hy
  rw [(hasDerivAt_radfordG y).deriv]
  have hy_pos : 0 < y := hy
  have hgn : 0 < radfordGN y := radfordGN_pos hy_pos.le
  have hden : 0 < 2 * (Real.exp y - y) ^ 2 := by positivity [exp_sub_pos y]
  positivity [Real.exp_pos y]

/-- Strict monotonicity of $F$ on $[1 / 2, \infty)$. -/
theorem strictMonoOn_radfordF : StrictMonoOn radfordF (Ici (1 / 2)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hx₁_pos : 0 < 2 * x₁ := by linarith [mem_Ici.mp hx₁]
  have hx₂_pos : 0 < 2 * x₂ := by linarith [mem_Ici.mp hx₂]
  have hlog₁ : 0 ≤ Real.log (2 * x₁) := Real.log_nonneg (by linarith [mem_Ici.mp hx₁])
  have hlog₂ : 0 ≤ Real.log (2 * x₂) := Real.log_nonneg (by linarith [mem_Ici.mp hx₂])
  have hlog_lt : Real.log (2 * x₁) < Real.log (2 * x₂) :=
    Real.log_lt_log hx₁_pos (by linarith)
  rw [radfordF_eq_radfordG_log hx₁, radfordF_eq_radfordG_log hx₂]
  exact strictMonoOn_radfordG hlog₁ hlog₂ hlog_lt

/-- Numerical counterexample $2.6784 < e^{1.67845} / 2$ showing that $r = 1.67845$ exceeds
$2.6784$ after exponentiation and halving. -/
theorem lt_exp_167845_div_two : (2.6784 : ℝ) < Real.exp 1.67845 / 2 := by
  have hb := exp_two_sub_bounds (v := 0.32155) (a := 5.35724) (b := 5.35725)
    (by norm_num) (by norm_num)
    (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
  have hexp : (5.35724 : ℝ) < Real.exp 1.67845 := by
    simpa [show (2 : ℝ) - 0.32155 = 1.67845 by norm_num] using hb.1
  linarith

/-- Negation $\neg (e^{1.67845} / 2 < 2.6784)$ for $r = 1.67845$. -/
theorem not_exp_167845_div_two_lt_26784 : ¬ (Real.exp 1.67845 / 2 < 2.6784) :=
  not_lt.mpr lt_exp_167845_div_two.le

/-- Repaired upper bound $e^{1.67835} / 2 < 2.6784$ for the sharp upper endpoint $r = 1.67835$ of
the critical point $y_0$ of $GN$. -/
theorem exp_167835_div_two_lt : Real.exp 1.67835 / 2 < 2.6784 := by
  have hb := exp_two_sub_bounds (v := 0.32165) (a := 5.35670) (b := 5.35672)
    (by norm_num) (by norm_num)
    (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
  have hexp : Real.exp 1.67835 < 5.35672 := by
    simpa [show (2 : ℝ) - 0.32165 = 1.67835 by norm_num] using hb.2
  linarith

/-- Strict monotonicity of $F$ on $[e^{1.67845} / 2, \infty)$. -/
theorem strictMonoOn_radfordF_Ici_exp_167845_div_two :
    StrictMonoOn radfordF (Ici (Real.exp 1.67845 / 2)) :=
  strictMonoOn_radfordF.mono fun x hx ↦
    mem_Ici.mpr (by linarith [mem_Ici.mp hx, lt_exp_167845_div_two])

/-- Strict monotonicity of $F$ on $[2.6784, \infty)$. -/
theorem strictMonoOn_radfordF_Ici_26784 : StrictMonoOn radfordF (Ici 2.6784) :=
  strictMonoOn_radfordF.mono fun x hx ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hx])

/-- Strict monotonicity of $F$ on $[2.7684, \infty)$. -/
theorem strictMonoOn_radfordF_Ici_27684 : StrictMonoOn radfordF (Ici 2.7684) :=
  strictMonoOn_radfordF.mono fun x hx ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hx])

/-! ### Derivative and strict monotonicity of $H$ -/

/-- Exact derivative of $H$:
$H'(y) = \frac{1}{2} \frac{e^y + (\log \pi)(1 - y)}{e^y}$ for every $y \in \mathbb{R}$. -/
theorem hasDerivAt_radfordH (y : ℝ) :
    HasDerivAt radfordH
      (1 / 2 * ((Real.exp y + Real.log Real.pi * (1 - y)) / Real.exp y)) y := by
  have hexp : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
  have hq : HasDerivAt (fun t : ℝ ↦ t / Real.exp t)
      ((1 * Real.exp y - y * Real.exp y) / Real.exp y ^ 2) y :=
    (hasDerivAt_id y).div (Real.hasDerivAt_exp y) hexp
  have h1 : HasDerivAt (fun t : ℝ ↦ (Real.log Real.pi / 2) * (1 + t / Real.exp t))
      ((Real.log Real.pi / 2) * ((1 * Real.exp y - y * Real.exp y) / Real.exp y ^ 2)) y :=
    (hq.const_add 1).const_mul (Real.log Real.pi / 2)
  have h2 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) y := by
    simpa using (hasDerivAt_id y).div_const 2
  exact (h1.add h2).congr_deriv (by field_simp [hexp]; ring)

/-- Discrepancy witness: for every $y \ne 1$, the derivative $H'(y)$ differs from the expression
$\frac{1}{2} \frac{e^y - y + 1}{e^y}$. -/
theorem deriv_radfordH_ne_of_ne_one {y : ℝ} (hy : y ≠ 1) :
    deriv radfordH y ≠ 1 / 2 * ((Real.exp y - y + 1) / Real.exp y) := by
  rw [(hasDerivAt_radfordH y).deriv]
  intro heq
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hnum : Real.exp y + Real.log Real.pi * (1 - y) = Real.exp y - y + 1 := by
    have := congrArg (fun z ↦ 2 * z * Real.exp y) heq
    field_simp [hexp_pos.ne'] at this
    linarith
  have h1my : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hlog1 : Real.log Real.pi = 1 := mul_right_cancel₀ h1my (by linarith)
  linarith [log_pi_bounds_d8.1]

/-- Concrete witness at $y = 0 \ge 0$ confirming
$H'(0) \ne \frac{1}{2} \frac{e^0 - 0 + 1}{e^0}$. -/
theorem deriv_radfordH_zero_ne :
    deriv radfordH 0 ≠ 1 / 2 * ((Real.exp 0 - 0 + 1) / Real.exp 0) :=
  deriv_radfordH_ne_of_ne_one zero_ne_one

/-- Strict positivity $H'(y) > 0$ on $[0, \infty)$. -/
theorem deriv_radfordH_pos_of_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 < deriv radfordH y := by
  rw [(hasDerivAt_radfordH y).deriv]
  have hexp2 := Real.sum_le_exp_of_nonneg hy 3
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, pow_one, div_one, zero_add] at hexp2
  have hlpi := log_pi_bounds_d8
  have hnum : 0 < Real.exp y + Real.log Real.pi * (1 - y) := by
    have hsq : 0 ≤ (y - 1 / 2) ^ 2 := sq_nonneg (y - 1 / 2)
    nlinarith [hlpi.1, hlpi.2]
  exact mul_pos (by norm_num) (div_pos hnum (Real.exp_pos y))

/-- Strict monotonicity of $H$ on $[0, \infty)$. -/
theorem strictMonoOn_radfordH : StrictMonoOn radfordH (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun y _ ↦ (hasDerivAt_radfordH y).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ici] at hy
  exact deriv_radfordH_pos_of_nonneg (mem_Ioi.mp hy).le

/-! ### Comparison of $G(y + a)$ and $H(y)$ via $B$, $C$, $B_0$, and $C_0$ -/

/-- Asymptotic difference $\lim_{y \to \infty} (G(y + a) - H(y)) = \frac{1}{2}(a - \log \pi)$ for
every $a \in \mathbb{R}$. -/
theorem tendsto_radfordG_add_sub_radfordH_atTop (a : ℝ) :
    Tendsto (fun y ↦ radfordG (y + a) - radfordH y) atTop
      (𝓝 (1 / 2 * (a - Real.log Real.pi))) := by
  have hg : Tendsto (fun y ↦ radfordG (y + a) - 1 / 2 * (y + a)) atTop (𝓝 0) :=
    tendsto_radfordG_sub_half_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hh : Tendsto (fun y ↦ radfordH y - 1 / 2 * (y + Real.log Real.pi)) atTop (𝓝 0) :=
    tendsto_radfordH_sub_atTop
  have hcomb : Tendsto (fun y ↦
      (radfordG (y + a) - 1 / 2 * (y + a)) -
        (radfordH y - 1 / 2 * (y + Real.log Real.pi)) +
        1 / 2 * (a - Real.log Real.pi)) atTop (𝓝 (1 / 2 * (a - Real.log Real.pi))) := by
    simpa using (hg.sub hh).add tendsto_const_nhds
  exact hcomb.congr fun y ↦ by ring

/-- Exact rational decomposition of $G(y + a) - H(y)$:
$G(y + a) - H(y) =
  \frac{1}{2} \frac{e^a(a - \log \pi)e^{2y} + B(a, y)e^y + C(a, y)}{(e^{y + a} - (y + a)) e^y}$. -/
theorem radfordG_add_sub_radfordH_eq (a y : ℝ) :
    radfordG (y + a) - radfordH y =
      1 / 2 * ((Real.exp a * (a - Real.log Real.pi) * Real.exp (2 * y) +
        radfordB a y * Real.exp y + radfordC a y) /
        ((Real.exp (y + a) - (y + a)) * Real.exp y)) := by
  have hexp : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
  have hden : Real.exp (y + a) - (y + a) ≠ 0 := (exp_sub_pos (y + a)).ne'
  have hexp2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by
    rw [two_mul, Real.exp_add]
  have hexpa : Real.exp (y + a) = Real.exp y * Real.exp a := Real.exp_add y a
  rw [radfordG_eq_half_mul, radfordH_eq_half_mul, radfordB_def, radfordC_def]
  field_simp [hexp, hden]
  rw [hexp2, hexpa]
  ring

/-- Eventual positivity of both quadratics $B(a, y)$ and $C(a, y)$: for every $a \in \mathbb{R}$,
there exists $c > 0$ such that $B(a, y) > 0$ and $C(a, y) > 0$ for all $y \ge c$. -/
theorem exists_radfordB_radfordC_pos (a : ℝ) :
    ∃ c > 0, ∀ y ≥ c, 0 < radfordB a y ∧ 0 < radfordC a y := by
  let b1 : ℝ := 2 + a + Real.log Real.pi * (1 - Real.exp a)
  let b0 : ℝ := a * (2 + Real.log Real.pi)
  refine ⟨1 + |b1| + |b0| + |a|, by positivity, fun y hy ↦ ?_⟩
  have hy1 : 1 ≤ y := by
    have := abs_nonneg b1; have := abs_nonneg b0; have := abs_nonneg a
    linarith
  have hb1 : -|b1| ≤ b1 := neg_abs_le b1
  have hb0 : -|b0| ≤ b0 := neg_abs_le b0
  have ha_ge : -|a| ≤ a := neg_abs_le a
  have hlpi : 0 < Real.log Real.pi := by linarith [log_pi_bounds_d8.1]
  refine ⟨?_, ?_⟩
  · change 0 < y ^ 2 + b1 * y + b0
    have hyb : (1 + |b1| + |b0|) * y ≤ y ^ 2 := by
      have : 1 + |b1| + |b0| ≤ y := by have := abs_nonneg a; linarith
      nlinarith
    have hb0_mul : |b0| ≤ |b0| * y := le_mul_of_one_le_right (abs_nonneg b0) hy1
    nlinarith
  · rw [radfordC_def]
    have hya : 0 < y + a := by
      have := abs_nonneg b1; have := abs_nonneg b0
      linarith
    have hy_pos : 0 < y := by linarith
    positivity

/-- For $a \ge \log \pi$, there exists $c > 0$ such that $G(y + a) - H(y) > 0$ for all $y \ge c$. -/
theorem exists_radfordG_add_sub_radfordH_pos {a : ℝ} (ha : Real.log Real.pi ≤ a) :
    ∃ c > 0, ∀ y ≥ c, 0 < radfordG (y + a) - radfordH y := by
  obtain ⟨c, hc_pos, hbc⟩ := exists_radfordB_radfordC_pos a
  refine ⟨c, hc_pos, fun y hy ↦ ?_⟩
  obtain ⟨hb, hc⟩ := hbc y hy
  rw [radfordG_add_sub_radfordH_eq]
  have hlead : 0 ≤ Real.exp a * (a - Real.log Real.pi) * Real.exp (2 * y) :=
    mul_nonneg (mul_nonneg (Real.exp_pos a).le (sub_nonneg.mpr ha)) (Real.exp_pos (2 * y)).le
  have hmid : 0 < radfordB a y * Real.exp y := mul_pos hb (Real.exp_pos y)
  have hden : 0 < (Real.exp (y + a) - (y + a)) * Real.exp y :=
    mul_pos (exp_sub_pos (y + a)) (Real.exp_pos y)
  exact mul_pos (by norm_num) (div_pos (by linarith) hden)

/-- When $a < \log \pi$, $G(y + a) - H(y) < 0$ eventually as $y \to \infty$. -/
theorem eventually_radfordG_add_sub_radfordH_lt_zero {a : ℝ} (ha : a < Real.log Real.pi) :
    ∀ᶠ y in atTop, radfordG (y + a) - radfordH y < 0 :=
  (tendsto_radfordG_add_sub_radfordH_atTop a).eventually
    (gt_mem_nhds (by linarith : 1 / 2 * (a - Real.log Real.pi) < 0))

/-- Exact sign criterion:
$G(y + a) - H(y) < 0 \iff \frac{B(a, y)}{e^y} + \frac{C(a, y)}{e^{2y}} < e^a (\log \pi - a)$. -/
theorem radfordG_add_sub_radfordH_lt_zero_iff (a y : ℝ) :
    radfordG (y + a) - radfordH y < 0 ↔
      radfordB a y / Real.exp y + radfordC a y / Real.exp (2 * y) <
        Real.exp a * (Real.log Real.pi - a) := by
  rw [radfordG_add_sub_radfordH_eq]
  have hden : 0 < (Real.exp (y + a) - (y + a)) * Real.exp y :=
    mul_pos (exp_sub_pos (y + a)) (Real.exp_pos y)
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have hexp2 : 0 < Real.exp (2 * y) := Real.exp_pos (2 * y)
  have hexp2_eq : Real.exp (2 * y) = Real.exp y * Real.exp y := by
    rw [two_mul, Real.exp_add]
  have h1 : 1 / 2 * ((Real.exp a * (a - Real.log Real.pi) * Real.exp (2 * y) +
      radfordB a y * Real.exp y + radfordC a y) /
      ((Real.exp (y + a) - (y + a)) * Real.exp y)) < 0 ↔
      Real.exp a * (a - Real.log Real.pi) * Real.exp (2 * y) +
        radfordB a y * Real.exp y + radfordC a y < 0 := by
    constructor <;> intro h
    · have hq : (Real.exp a * (a - Real.log Real.pi) * Real.exp (2 * y) +
          radfordB a y * Real.exp y + radfordC a y) /
          ((Real.exp (y + a) - (y + a)) * Real.exp y) < 0 := by linarith
      exact (div_neg_iff.mp hq).resolve_left (fun hp ↦ absurd hp.2 (not_lt.mpr hden.le)) |>.1
    · exact mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_neg_of_pos h hden)
  rw [h1]
  have hid : (radfordB a y / Real.exp y + radfordC a y / Real.exp (2 * y)) * Real.exp (2 * y) =
      radfordB a y * Real.exp y + radfordC a y := by
    field_simp [hexp.ne', hexp2.ne']
    rw [hexp2_eq]
    ring
  constructor <;> intro h
  · have hmul : (radfordB a y / Real.exp y + radfordC a y / Real.exp (2 * y)) * Real.exp (2 * y) <
        (Real.exp a * (Real.log Real.pi - a)) * Real.exp (2 * y) := by
      rw [hid]; linarith
    exact lt_of_mul_lt_mul_right hmul hexp2.le
  · have hmul := mul_lt_mul_of_pos_right h hexp2
    rw [hid] at hmul
    linarith

/-- Upper bound $B(a, y) \le B_0(y)$ for $0 \le a \le \log \pi$ and $y \ge 0$. -/
theorem radfordB_le_radfordB0 {a y : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.log Real.pi) (hy : 0 ≤ y) :
    radfordB a y ≤ radfordB0 y := by
  rw [radfordB_def, radfordB0_def]
  have hlpi : 0 < Real.log Real.pi := by linarith [log_pi_bounds_d8.1]
  have hexpa : 1 ≤ Real.exp a := Real.one_le_exp ha0
  have h1 : Real.log Real.pi * (1 - Real.exp a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlpi.le (by linarith)
  nlinarith

/-- Strict upper bound $B(a, y) < B_0(y)$ for $0 \le a < \log \pi$ and $y \ge 0$. -/
theorem radfordB_lt_radfordB0 {a y : ℝ} (ha0 : 0 ≤ a) (ha : a < Real.log Real.pi) (hy : 0 ≤ y) :
    radfordB a y < radfordB0 y := by
  rw [radfordB_def, radfordB0_def]
  have hlpi : 0 < Real.log Real.pi := by linarith [log_pi_bounds_d8.1]
  have hexpa : 1 ≤ Real.exp a := Real.one_le_exp ha0
  have h1 : Real.log Real.pi * (1 - Real.exp a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlpi.le (by linarith)
  nlinarith

/-- Upper bound $C(a, y) \le C_0(y)$ for $a \le \log \pi$ and $y \ge 0$. -/
theorem radfordC_le_radfordC0 {a y : ℝ} (ha : a ≤ Real.log Real.pi) (hy : 0 ≤ y) :
    radfordC a y ≤ radfordC0 y := by
  rw [radfordC_def, radfordC0_def]
  have hlpi : 0 < Real.log Real.pi := by linarith [log_pi_bounds_d8.1]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hy) hlpi.le

/-- Sufficient envelope condition: if $0 \le a < \log \pi$, $y \ge 0$, and
$\frac{B_0(y)}{e^y} + \frac{C_0(y)}{e^{2y}} < e^a (\log \pi - a)$, then $G(y + a) - H(y) < 0$. -/
theorem radfordG_add_sub_radfordH_lt_zero_of_radfordB0_C0 {a y : ℝ} (ha0 : 0 ≤ a)
    (ha : a < Real.log Real.pi) (hy : 0 ≤ y)
    (h : radfordB0 y / Real.exp y + radfordC0 y / Real.exp (2 * y) <
      Real.exp a * (Real.log Real.pi - a)) :
    radfordG (y + a) - radfordH y < 0 := by
  rw [radfordG_add_sub_radfordH_lt_zero_iff]
  have hb := div_lt_div_of_pos_right (radfordB_lt_radfordB0 ha0 ha hy) (Real.exp_pos y)
  have hc := div_le_div_of_nonneg_right (radfordC_le_radfordC0 ha.le hy) (Real.exp_pos (2 * y)).le
  linarith

/-! ### Monotonicity of $y^\ell / e^{my}$ and the $B_0, C_0$ envelope -/

/-- For every integer $\ell \ge 0$ and integer $m \ge 1$, the function $y \mapsto y^\ell / e^{my}$
is strictly decreasing on $[\ell / m, \infty)$. -/
theorem strictAntiOn_pow_div_exp_mul (ℓ : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (fun y : ℝ ↦ y ^ ℓ / Real.exp ((m : ℝ) * y)) (Ici ((ℓ : ℝ) / m)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · intro y₁ _ y₂ _ hlt
    simp only [pow_zero]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _)
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hm_pos))
  · have hℓ_pos : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ
    have hderiv : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ ℓ / Real.exp ((m : ℝ) * t))
        ((y ^ (ℓ - 1) * ((ℓ : ℝ) - (m : ℝ) * y)) / Real.exp ((m : ℝ) * y)) y := fun y ↦ by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ ℓ) ((ℓ : ℝ) * y ^ (ℓ - 1)) y := hasDerivAt_pow ℓ y
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp ((m : ℝ) * t))
          ((m : ℝ) * Real.exp ((m : ℝ) * y)) y := by
        have hm1 : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) y := by
          simpa using (hasDerivAt_id y).const_mul (m : ℝ)
        simpa [mul_comm] using hm1.exp
      have hexp_ne : Real.exp ((m : ℝ) * y) ≠ 0 := (Real.exp_pos _).ne'
      have hy_pow : y ^ ℓ = y ^ (ℓ - 1) * y := by
        conv_lhs => rw [← Nat.sub_add_cancel hℓ_pos, pow_succ]
      refine (hp.div he hexp_ne).congr_deriv ?_
      rw [hy_pow]
      field_simp [hexp_ne]
    refine strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt) fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [(hderiv y).deriv]
    have hy_pos : 0 < y := lt_of_lt_of_le (div_pos (by exact_mod_cast hℓ_pos) hm_pos) hy.le
    have hmy : (ℓ : ℝ) < (m : ℝ) * y := by
      have := (div_lt_iff₀ hm_pos).mp hy
      linarith
    have hnum_neg : y ^ (ℓ - 1) * ((ℓ : ℝ) - (m : ℝ) * y) < 0 :=
      mul_neg_of_pos_of_neg (pow_pos hy_pos _) (by linarith)
    exact div_neg_of_neg_of_pos hnum_neg (Real.exp_pos _)

/-- The envelope function $y \mapsto \frac{B_0(y)}{e^y} + \frac{C_0(y)}{e^{2y}}$ is strictly
decreasing on $[2, \infty)$. -/
theorem strictAntiOn_radfordB0_C0_lhs :
    StrictAntiOn (fun y ↦ radfordB0 y / Real.exp y + radfordC0 y / Real.exp (2 * y)) (Ici 2) := by
  have hlpi : 0 < Real.log Real.pi := by linarith [log_pi_bounds_d8.1]
  have h21 : StrictAntiOn (fun y : ℝ ↦ y ^ 2 / Real.exp y) (Ici 2) := by
    simpa using (strictAntiOn_pow_div_exp_mul 2 (le_refl 1)).mono fun y hy ↦
      mem_Ici.mpr (by norm_num; exact hy)
  have h11 : StrictAntiOn (fun y : ℝ ↦ y ^ 1 / Real.exp y) (Ici 2) := by
    simpa using (strictAntiOn_pow_div_exp_mul 1 (le_refl 1)).mono fun y hy ↦
      mem_Ici.mpr (by norm_num; linarith [mem_Ici.mp hy])
  have h01 : StrictAntiOn (fun y : ℝ ↦ y ^ 0 / Real.exp y) (Ici 2) := by
    simpa using (strictAntiOn_pow_div_exp_mul 0 (le_refl 1)).mono fun y hy ↦
      mem_Ici.mpr (by norm_num; linarith [mem_Ici.mp hy])
  have h22 : StrictAntiOn (fun y : ℝ ↦ y ^ 2 / Real.exp (2 * y)) (Ici 2) := by
    simpa using (strictAntiOn_pow_div_exp_mul 2 (by decide : 1 ≤ 2)).mono fun y hy ↦
      mem_Ici.mpr (by norm_num; linarith [mem_Ici.mp hy])
  have h12 : StrictAntiOn (fun y : ℝ ↦ y ^ 1 / Real.exp (2 * y)) (Ici 2) := by
    simpa using (strictAntiOn_pow_div_exp_mul 1 (by decide : 1 ≤ 2)).mono fun y hy ↦
      mem_Ici.mpr (by norm_num; linarith [mem_Ici.mp hy])
  intro y₁ hy₁ y₂ hy₂ hlt
  have a1 := h21 hy₁ hy₂ hlt
  have a2 := mul_lt_mul_of_pos_left (h11 hy₁ hy₂ hlt) (by linarith : 0 < 2 + Real.log Real.pi)
  have a3 := mul_lt_mul_of_pos_left (h01 hy₁ hy₂ hlt)
    (by positivity : 0 < Real.log Real.pi * (2 + Real.log Real.pi))
  have a4 := mul_lt_mul_of_pos_left (h22 hy₁ hy₂ hlt) hlpi
  have a5 := mul_lt_mul_of_pos_left (h12 hy₁ hy₂ hlt) (sq_pos_of_pos hlpi)
  have heq : ∀ y : ℝ, radfordB0 y / Real.exp y + radfordC0 y / Real.exp (2 * y) =
      y ^ 2 / Real.exp y + (2 + Real.log Real.pi) * (y ^ 1 / Real.exp y) +
      (Real.log Real.pi * (2 + Real.log Real.pi)) * (y ^ 0 / Real.exp y) +
      Real.log Real.pi * (y ^ 2 / Real.exp (2 * y)) +
      Real.log Real.pi ^ 2 * (y ^ 1 / Real.exp (2 * y)) := fun y ↦ by
    rw [radfordB0_def, radfordC0_def]
    ring
  dsimp only at a1 a2 a3 a4 a5 ⊢
  rw [heq y₁, heq y₂]
  linarith

/-- Monotone propagation on $[c, \infty)$: if $c \ge 2$, $0 \le a < \log \pi$, and
$\frac{B_0(c)}{e^c} + \frac{C_0(c)}{e^{2c}} < e^a (\log \pi - a)$, then $G(y + a) - H(y) < 0$ for
all $y \ge c$. -/
theorem radfordG_add_sub_radfordH_lt_zero_of_ge {a c y : ℝ} (hc : 2 ≤ c) (ha0 : 0 ≤ a)
    (ha : a < Real.log Real.pi)
    (h : radfordB0 c / Real.exp c + radfordC0 c / Real.exp (2 * c) <
      Real.exp a * (Real.log Real.pi - a))
    (hy : c ≤ y) :
    radfordG (y + a) - radfordH y < 0 := by
  have hle : radfordB0 y / Real.exp y + radfordC0 y / Real.exp (2 * y) ≤
      radfordB0 c / Real.exp c + radfordC0 c / Real.exp (2 * c) :=
    strictAntiOn_radfordB0_C0_lhs.antitoneOn hc (hc.trans hy) hy
  exact radfordG_add_sub_radfordH_lt_zero_of_radfordB0_C0 ha0 ha (by linarith) (hle.trans_lt h)

/-! ### Specialization to $a = \log 3$ and sharp numerical thresholds -/

/-- At $y = 6.06520$ and $a = \log 3$, the $B_0, C_0$ envelope inequality does not hold:
$\neg\left(\frac{B_0(6.06520)}{e^{6.06520}} + \frac{C_0(6.06520)}{e^{2 \cdot 6.06520}} <
  3 (\log \pi - \log 3)\right)$. -/
theorem not_radfordB0_C0_lt_at_606520 :
    ¬ (radfordB0 6.06520 / Real.exp 6.06520 + radfordC0 6.06520 / Real.exp (2 * 6.06520) <
        3 * (Real.log Real.pi - Real.log 3)) := by
  rw [not_lt]
  have hlpi := log_pi_bounds_d8
  have hl3_lo := Real.log_three_gt_d9
  have he := exp_six_add_bounds (u := 0.06520) (a := 430.60878) (b := 430.60880)
    (by norm_num) (by norm_num)
    (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
  have hexp_hi : Real.exp 6.06520 < 430.60880 := by
    simpa [show (6 : ℝ) + 0.06520 = 6.06520 by norm_num] using he.2
  have hexp2_hi : Real.exp (2 * 6.06520) < 430.60880 ^ 2 := by
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_lt_pow_left₀ hexp_hi (Real.exp_pos _).le (by decide)
  have hb0_lo : (6.06520 : ℝ) ^ 2 + (2 + 1.14472988) * 6.06520 +
      1.14472988 * (2 + 1.14472988) < radfordB0 6.06520 := by
    rw [radfordB0_def]; nlinarith [hlpi.1]
  have hc0_lo : (6.06520 : ℝ) * (6.06520 + 1.14472988) * 1.14472988 < radfordC0 6.06520 := by
    rw [radfordC0_def]; nlinarith [hlpi.1]
  have h1 : ((6.06520 : ℝ) ^ 2 + (2 + 1.14472988) * 6.06520 +
      1.14472988 * (2 + 1.14472988)) / 430.60880 < radfordB0 6.06520 / Real.exp 6.06520 :=
    div_lt_div_of_lt_of_lt (by norm_num) (Real.exp_pos _) hb0_lo hexp_hi
  have h2 : ((6.06520 : ℝ) * (6.06520 + 1.14472988) * 1.14472988) / 430.60880 ^ 2 <
      radfordC0 6.06520 / Real.exp (2 * 6.06520) :=
    div_lt_div_of_lt_of_lt (by norm_num) (Real.exp_pos _) hc0_lo hexp2_hi
  have hrhs : 3 * (Real.log Real.pi - Real.log 3) < 3 * (1.14472990 - 1.0986122885) := by
    linarith [hlpi.2, hl3_lo]
  linarith

/-- At $y = 6.06521$ and $a = \log 3$, the $B_0, C_0$ envelope inequality holds strictly:
$\frac{B_0(6.06521)}{e^{6.06521}} + \frac{C_0(6.06521)}{e^{2 \cdot 6.06521}} <
  3 (\log \pi - \log 3)$. -/
theorem radfordB0_C0_lt_at_606521 :
    radfordB0 6.06521 / Real.exp 6.06521 + radfordC0 6.06521 / Real.exp (2 * 6.06521) <
      3 * (Real.log Real.pi - Real.log 3) := by
  have hlpi := log_pi_bounds_d8
  have hl3_hi := Real.log_three_lt_d9
  have he := exp_six_add_bounds (u := 0.06521) (a := 430.61309) (b := 430.61310)
    (by norm_num) (by norm_num)
    (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
  have hexp_lo : (430.61309 : ℝ) < Real.exp 6.06521 := by
    simpa [show (6 : ℝ) + 0.06521 = 6.06521 by norm_num] using he.1
  have hexp2_lo : (430.61309 : ℝ) ^ 2 < Real.exp (2 * 6.06521) := by
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_lt_pow_left₀ hexp_lo (by norm_num) (by decide)
  have hb0_hi : radfordB0 6.06521 <
      (6.06521 : ℝ) ^ 2 + (2 + 1.14472990) * 6.06521 + 1.14472990 * (2 + 1.14472990) := by
    rw [radfordB0_def]; nlinarith [hlpi.2]
  have hb0_pos : 0 < radfordB0 6.06521 := by
    rw [radfordB0_def]; nlinarith [hlpi.1]
  have hc0_hi : radfordC0 6.06521 < (6.06521 : ℝ) * (6.06521 + 1.14472990) * 1.14472990 := by
    rw [radfordC0_def]; nlinarith [hlpi.2]
  have hc0_pos : 0 < radfordC0 6.06521 := by
    rw [radfordC0_def]; nlinarith [hlpi.1]
  have h1 : radfordB0 6.06521 / Real.exp 6.06521 <
      ((6.06521 : ℝ) ^ 2 + (2 + 1.14472990) * 6.06521 + 1.14472990 * (2 + 1.14472990)) /
        430.61309 :=
    div_lt_div_of_lt_of_lt hb0_pos.le (by norm_num) hb0_hi hexp_lo
  have h2 : radfordC0 6.06521 / Real.exp (2 * 6.06521) <
      ((6.06521 : ℝ) * (6.06521 + 1.14472990) * 1.14472990) / 430.61309 ^ 2 :=
    div_lt_div_of_lt_of_lt hc0_pos.le (by norm_num) hc0_hi hexp2_lo
  have hrhs : 3 * (1.14472988 - 1.0986122888) < 3 * (Real.log Real.pi - Real.log 3) := by
    linarith [hlpi.1, hl3_hi]
  linarith

/-- For every $y \ge 6.06521$, $G(y + \log 3) < H(y)$. -/
theorem radfordG_add_log_three_lt_radfordH {y : ℝ} (hy : 6.06521 ≤ y) :
    radfordG (y + Real.log 3) < radfordH y := by
  have ha0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have ha : Real.log 3 < Real.log Real.pi := Real.log_lt_log (by norm_num) Real.pi_gt_three
  have h6 : radfordB0 6.06521 / Real.exp 6.06521 + radfordC0 6.06521 / Real.exp (2 * 6.06521) <
      Real.exp (Real.log 3) * (Real.log Real.pi - Real.log 3) := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    exact radfordB0_C0_lt_at_606521
  have hneg := radfordG_add_sub_radfordH_lt_zero_of_ge (by norm_num : (2 : ℝ) ≤ 6.06521)
    ha0 ha h6 hy
  linarith

/-- Two-sided numerical bounds $215.30654 < e^{6.06521} / 2 < 215.30655$. -/
theorem exp_606521_div_two_bounds :
    215.30654 < Real.exp 6.06521 / 2 ∧ Real.exp 6.06521 / 2 < 215.30655 := by
  have he := exp_six_add_bounds (u := 0.06521) (a := 430.61309) (b := 430.61310)
    (by norm_num) (by norm_num)
    (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num)
  have hexp : 430.61309 < Real.exp 6.06521 ∧ Real.exp 6.06521 < 430.61310 := by
    simpa [show (6 : ℝ) + 0.06521 = 6.06521 by norm_num] using he
  constructor <;> linarith

/-- For every $x \ge 215.30655$, $F(3x) < H(\log(2x))$. -/
theorem radfordF_three_mul_lt_radfordH_log {x : ℝ} (hx : 215.30655 ≤ x) :
    radfordF (3 * x) < radfordH (Real.log (2 * x)) := by
  have h2x_pos : 0 < 2 * x := by linarith
  have hexp_lt : Real.exp 6.06521 < 2 * x := by
    linarith [exp_606521_div_two_bounds.2]
  have hy : 6.06521 ≤ Real.log (2 * x) := by
    have hlt := Real.log_lt_log (Real.exp_pos 6.06521) hexp_lt
    rwa [Real.log_exp] at hlt |> le_of_lt
  have hg := radfordG_add_log_three_lt_radfordH hy
  have hlog_eq : Real.log (2 * (3 * x)) = Real.log (2 * x) + Real.log 3 := by
    rw [show 2 * (3 * x) = (2 * x) * 3 by ring, Real.log_mul h2x_pos.ne' (by norm_num)]
  rw [radfordF_eq_radfordG_log (by linarith), hlog_eq]
  exact hg

end Papers.arxiv_2106_02109
