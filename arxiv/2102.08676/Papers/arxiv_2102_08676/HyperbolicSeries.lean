module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Buzzegoli, "Functional relations for
   hyperbolic cosecant series", arXiv:2102.08676v1, https://arxiv.org/abs/2102.08676. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08676.BinomialCoeffs
public import Papers.arxiv_2102_08676.LambertSeries
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Basic

/-!
# Hyperbolic Cosecant Series and Linear Lambert Series Relations

This module formalizes the hyperbolic cosecant series $S_{2m+2}(\phi)$,
$S_{2m+2}^{(\gamma)}(\phi)$, and $S_{2m+2}^{(\sinh,\gamma)}(\phi)$ from M. Buzzegoli,
*Functional relations for hyperbolic cosecant series* (`arXiv:2102.08676`, `arXiv:2102.08676v1`),
under standard Lean axioms.

We guard the removable singularity at $\phi = 0$ by $(2/n)^{2m+2}$ so that origin values and
real-axis continuity hold directly on $\mathbb{C}$. We prove linear reductions to $S$ and
$S^{(\sinh,1)}$, negative binomial exponential series representations on $\mathrm{Re}(\phi) \neq 0$,
finite linear combinations of Lambert series $\mathcal{L}_{e^{-\sigma\phi}}$, complex analyticity
on $\mathrm{Re}(\phi) \neq 0$, origin evaluations via $\zeta(2m+2)$ and $B_{2m+2}$, and
continuity along $\mathbb{R}$.

## Main declarations

* `Papers.«arxiv-2102.08676».hyperbolicSeries`, `hyperbolicCoshSeries`, `hyperbolicSinhSeries`:
  the series $S_{2m+2}(\phi)$, $S_{2m+2}^{(\gamma)}(\phi)$, and $S_{2m+2}^{(\sinh,\gamma)}(\phi)$.
* `Papers.«arxiv-2102.08676».hyperbolicCoshSeries_eq_sum`,
  `hyperbolicSinhSeries_two_mul_eq_sum`, `hyperbolicSinhSeries_two_mul_add_one_eq_sum`: linear
  reductions to $S$ and $S^{(\sinh,1)}$.
* `Papers.«arxiv-2102.08676».hyperbolicSeries_eq_tsum_exp`,
  `hyperbolicSinhSeries_one_eq_tsum_exp`: exponential series on $\mathrm{Re}(\phi) \neq 0$.
* `Papers.«arxiv-2102.08676».hyperbolicSeries_eq_sum_lambertSeries`,
  `hyperbolicSinhSeries_one_eq_sum_lambertSeries`: finite Lambert-series decompositions.
* `Papers.«arxiv-2102.08676».analyticOnNhd_hyperbolicSeries`,
  `analyticOnNhd_hyperbolicCoshSeries`, `analyticOnNhd_hyperbolicSinhSeries`: complex analyticity.
* `Papers.«arxiv-2102.08676».continuous_hyperbolicSeries_ofReal`,
  `continuous_hyperbolicCoshSeries_ofReal`, `continuous_hyperbolicSinhSeries_ofReal`: real-line
  continuity.

## Source correspondence

* `def:baseserie` / `eq:baseserie_cosh`, `eq:baseserie_sinh`, `eq:baseserie`:
  `hyperbolicCoshSeries`, `hyperbolicSinhSeries`, `hyperbolicSeries`.
* `prop:redundant`: `hyperbolicCoshSeries_eq_sum`, `hyperbolicSinhSeries_two_mul_eq_sum`,
  `hyperbolicSinhSeries_two_mul_add_one_eq_sum`.
* `lem:expseries` / `eq:expseries_1`, `eq:expseries_2`: `hyperbolicSeries_eq_tsum_exp`,
  `hyperbolicSinhSeries_one_eq_tsum_exp`.
* `prop:LambertRel` / `eq:LambertRel_1`, `eq:LambertRel_2`:
  `hyperbolicSeries_eq_sum_lambertSeries`, `hyperbolicSinhSeries_one_eq_sum_lambertSeries`.
* `prop:analseries`: `analyticOnNhd_hyperbolicSeries`, `analyticOnNhd_hyperbolicCoshSeries`,
  `analyticOnNhd_hyperbolicSinhSeries`, `hyperbolicSeries_zero_eq_zeta`,
  `hyperbolicSeries_zero_eq_bernoulli`, `hyperbolicSinhSeries_apply_zero_of_pos`,
  `continuous_hyperbolicSeries_ofReal`, `continuous_hyperbolicCoshSeries_ofReal`,
  `continuous_hyperbolicSinhSeries_ofReal`.

## Formalization notes

* In `prop:redundant`, passing to $S_{2(m-l)+2}(\phi)$ requires $\phi^{2l}$ (and $\phi^{4p-2l}$ in
  the $\sinh^\gamma$ formulas) because $S_{2(m-l)+2}(\phi)$ has numerator $\phi^{2m+2-2l}$; see
  `hyperbolicCoshSeries_printed_counterexample`, `hyperbolicSinhSeries_even_printed_counterexample`,
  and `hyperbolicSinhSeries_odd_printed_counterexample` at $\phi = 2$.
-/

@[expose] public section

namespace Papers.arxiv_2102_08676

open scoped BigOperators Nat

/-! ### Hyperbolic cosecant series -/

/-- The hyperbolic cosecant series
$S_{2m+2}(\phi) = \sum_{n=1}^\infty \frac{\phi^{2m+2}}{\sinh^{2m+2}(n\phi/2)}$, extended across the
removable singularity at $\phi = 0$ by $(2/n)^{2m+2}$. -/
noncomputable def hyperbolicSeries (m : ℕ) (ϕ : ℂ) : ℂ :=
  ∑' n : ℕ,
    if ϕ = 0 then (2 / ((n + 1 : ℕ) : ℂ)) ^ (2 * m + 2)
    else ϕ ^ (2 * m + 2) / Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2)

/-- The $\cosh^\gamma$-weighted hyperbolic cosecant series
$S_{2m+2}^{(\gamma)}(\phi) = \sum_{n=1}^\infty \frac{\phi^{2m+2} \cosh^\gamma(n\phi)}
{\sinh^{2m+2}(n\phi/2)}$, with removable-limit summands at $\phi = 0$. -/
noncomputable def hyperbolicCoshSeries (m γ : ℕ) (ϕ : ℂ) : ℂ :=
  ∑' n : ℕ,
    (if ϕ = 0 then (2 / ((n + 1 : ℕ) : ℂ)) ^ (2 * m + 2)
    else ϕ ^ (2 * m + 2) / Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2)) *
      Complex.cosh (((n + 1 : ℕ) : ℂ) * ϕ) ^ γ

/-- The $\sinh^\gamma$-weighted hyperbolic cosecant series
$S_{2m+2}^{(\sinh,\gamma)}(\phi) = \sum_{n=1}^\infty \frac{\phi^{2m+2} \sinh^\gamma(n\phi)}
{\sinh^{2m+2}(n\phi/2)}$, with removable-limit summands at $\phi = 0$. -/
noncomputable def hyperbolicSinhSeries (m γ : ℕ) (ϕ : ℂ) : ℂ :=
  ∑' n : ℕ,
    (if ϕ = 0 then (2 / ((n + 1 : ℕ) : ℂ)) ^ (2 * m + 2)
    else ϕ ^ (2 * m + 2) / Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2)) *
      Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ) ^ γ

lemma hyperbolicSeries_def (m : ℕ) (ϕ : ℂ) :
    hyperbolicSeries m ϕ =
      ∑' n : ℕ,
        if ϕ = 0 then (2 / ((n + 1 : ℕ) : ℂ)) ^ (2 * m + 2)
        else ϕ ^ (2 * m + 2) / Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2) := rfl

lemma hyperbolicCoshSeries_def (m γ : ℕ) (ϕ : ℂ) :
    hyperbolicCoshSeries m γ ϕ =
      ∑' n : ℕ,
        (if ϕ = 0 then (2 / ((n + 1 : ℕ) : ℂ)) ^ (2 * m + 2)
        else ϕ ^ (2 * m + 2) / Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2)) *
          Complex.cosh (((n + 1 : ℕ) : ℂ) * ϕ) ^ γ := rfl

lemma hyperbolicSinhSeries_def (m γ : ℕ) (ϕ : ℂ) :
    hyperbolicSinhSeries m γ ϕ =
      ∑' n : ℕ,
        (if ϕ = 0 then (2 / ((n + 1 : ℕ) : ℂ)) ^ (2 * m + 2)
        else ϕ ^ (2 * m + 2) / Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2)) *
          Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ) ^ γ := rfl

/-- For $\phi \neq 0$, `hyperbolicSeries m ϕ` equals
$\sum_{n=1}^\infty \phi^{2m+2} / \sinh^{2m+2}(n\phi/2)$. -/
lemma hyperbolicSeries_of_ne_zero (m : ℕ) {ϕ : ℂ} (hϕ : ϕ ≠ 0) :
    hyperbolicSeries m ϕ =
      ∑' n : ℕ, ϕ ^ (2 * m + 2) / Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2) := by
  simp [hyperbolicSeries, hϕ]

/-- For $\phi \neq 0$, `hyperbolicCoshSeries m γ ϕ` equals
$\sum_{n=1}^\infty \phi^{2m+2} \cosh^\gamma(n\phi) / \sinh^{2m+2}(n\phi/2)$. -/
lemma hyperbolicCoshSeries_of_ne_zero (m γ : ℕ) {ϕ : ℂ} (hϕ : ϕ ≠ 0) :
    hyperbolicCoshSeries m γ ϕ =
      ∑' n : ℕ,
        ϕ ^ (2 * m + 2) * Complex.cosh (((n + 1 : ℕ) : ℂ) * ϕ) ^ γ /
          Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2) := by
  simp only [hyperbolicCoshSeries, hϕ, ↓reduceIte, div_mul_eq_mul_div]

/-- For $\phi \neq 0$, `hyperbolicSinhSeries m γ ϕ` equals
$\sum_{n=1}^\infty \phi^{2m+2} \sinh^\gamma(n\phi) / \sinh^{2m+2}(n\phi/2)$. -/
lemma hyperbolicSinhSeries_of_ne_zero (m γ : ℕ) {ϕ : ℂ} (hϕ : ϕ ≠ 0) :
    hyperbolicSinhSeries m γ ϕ =
      ∑' n : ℕ,
        ϕ ^ (2 * m + 2) * Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ) ^ γ /
          Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2) := by
  simp only [hyperbolicSinhSeries, hϕ, ↓reduceIte, div_mul_eq_mul_div]

@[simp]
lemma hyperbolicCoshSeries_zero (m : ℕ) (ϕ : ℂ) :
    hyperbolicCoshSeries m 0 ϕ = hyperbolicSeries m ϕ := by
  simp [hyperbolicCoshSeries, hyperbolicSeries]

@[simp]
lemma hyperbolicSinhSeries_zero (m : ℕ) (ϕ : ℂ) :
    hyperbolicSinhSeries m 0 ϕ = hyperbolicSeries m ϕ := by
  simp [hyperbolicSinhSeries, hyperbolicSeries]

/-- $S_{2m+2}$ is an even function of $\phi$. -/
@[simp]
lemma hyperbolicSeries_neg (m : ℕ) (ϕ : ℂ) :
    hyperbolicSeries m (-ϕ) = hyperbolicSeries m ϕ := by
  rw [hyperbolicSeries, hyperbolicSeries]; congr 1 with n
  by_cases hϕ : ϕ = 0
  · simp [hϕ]
  · have hneg : -ϕ ≠ 0 := neg_ne_zero.mpr hϕ
    have heven : Even (2 * m + 2) := ⟨m + 1, by ring⟩
    simp only [hϕ, hneg, ↓reduceIte, mul_neg, neg_div, Complex.sinh_neg, heven.neg_pow]

/-- $S_{2m+2}^{(\gamma)}$ is an even function of $\phi$. -/
@[simp]
lemma hyperbolicCoshSeries_neg (m γ : ℕ) (ϕ : ℂ) :
    hyperbolicCoshSeries m γ (-ϕ) = hyperbolicCoshSeries m γ ϕ := by
  rw [hyperbolicCoshSeries, hyperbolicCoshSeries]; congr 1 with n
  by_cases hϕ : ϕ = 0
  · simp [hϕ]
  · have hneg : -ϕ ≠ 0 := neg_ne_zero.mpr hϕ
    have heven : Even (2 * m + 2) := ⟨m + 1, by ring⟩
    simp only [hϕ, hneg, ↓reduceIte, mul_neg, neg_div, Complex.sinh_neg, Complex.cosh_neg,
      heven.neg_pow]

/-- Under $\phi \mapsto -\phi$, $S_{2m+2}^{(\sinh,\gamma)}$ transforms with sign $(-1)^\gamma$. -/
lemma hyperbolicSinhSeries_neg (m γ : ℕ) (ϕ : ℂ) :
    hyperbolicSinhSeries m γ (-ϕ) = (-1 : ℂ) ^ γ * hyperbolicSinhSeries m γ ϕ := by
  rw [hyperbolicSinhSeries, hyperbolicSinhSeries, ← tsum_mul_left]; congr 1 with n
  by_cases hϕ : ϕ = 0
  · subst hϕ; rcases eq_or_ne γ 0 with rfl | hγ0 <;> simp [zero_pow, *]
  · have hneg : -ϕ ≠ 0 := neg_ne_zero.mpr hϕ
    have heven : Even (2 * m + 2) := ⟨m + 1, by ring⟩
    simp only [hϕ, hneg, ↓reduceIte, mul_neg, neg_div, Complex.sinh_neg, heven.neg_pow]
    rw [show (-Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ)) ^ γ =
        (-1 : ℂ) ^ γ * Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ) ^ γ by rw [← mul_pow, neg_one_mul]]
    ring

private lemma re_natCast_mul (k : ℕ) (ϕ : ℂ) : (((k : ℂ) * ϕ)).re = (k : ℝ) * ϕ.re := by
  simp [Complex.mul_re]

private lemma re_nat_succ_mul_div_two (n : ℕ) (ϕ : ℂ) :
    (((n + 1 : ℕ) : ℂ) * ϕ / 2).re = ((n + 1 : ℕ) : ℝ) * (ϕ.re / 2) := by
  rw [div_eq_mul_inv, Complex.mul_re, re_natCast_mul]
  have h2 : ((2 : ℂ)⁻¹).re = 2⁻¹ ∧ ((2 : ℂ)⁻¹).im = 0 := by norm_num
  rw [h2.1, h2.2, mul_zero, sub_zero]; ring

private lemma csinh_ne_zero_of_re_ne_zero {w : ℂ} (hw : w.re ≠ 0) : Complex.sinh w ≠ 0 := by
  intro h0
  rw [Complex.sinh, div_eq_zero_iff] at h0
  have hnorm := congrArg (‖·‖) (sub_eq_zero.mp (h0.resolve_right two_ne_zero))
  simp only [Complex.norm_exp, Complex.neg_re] at hnorm
  exact hw (by linarith [Real.exp_injective hnorm])

private lemma csinh_half_mul_ne_zero {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) (n : ℕ) :
    Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ≠ 0 :=
  csinh_ne_zero_of_re_ne_zero <| by
    rw [re_nat_succ_mul_div_two]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (div_ne_zero hϕ two_ne_zero)

private lemma norm_csinh_ge_of_re_ne_zero {w : ℂ} :
    Real.exp |w.re| * (1 - Real.exp (-2 * |w.re|)) / 2 ≤ ‖Complex.sinh w‖ := by
  rw [Complex.sinh, norm_div, RCLike.norm_ofNat]
  have htri := abs_norm_sub_norm_le (Complex.exp w) (Complex.exp (-w))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at htri
  have habs :
      Real.exp |w.re| * (1 - Real.exp (-2 * |w.re|)) = |Real.exp w.re - Real.exp (-w.re)| := by
    rcases le_total 0 w.re with hw | hw
    · have hd : 0 ≤ Real.exp w.re - Real.exp (-w.re) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
      rw [abs_of_nonneg hw, abs_of_nonneg hd, mul_sub, mul_one, ← Real.exp_add]; ring_nf
    · have hd : Real.exp w.re - Real.exp (-w.re) ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))
      rw [abs_of_nonpos hw, abs_of_nonpos hd, mul_sub, mul_one, ← Real.exp_add]; ring_nf
  linarith

private lemma summable_const_mul_geom_succ (C : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ C * r ^ (n + 1) := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hs : Summable fun n : ℕ ↦ r ^ n := _root_.summable_geometric_of_norm_lt_one hr_norm
  exact ((summable_nat_add_iff 1).mpr hs).mul_left C

private lemma summable_hyperbolic_weighted {m γ : ℕ} (hγ : γ < m + 1) {ϕ : ℂ} (hϕ : ϕ.re ≠ 0)
    {g : ℕ → ℂ} (hg : ∀ n : ℕ, ‖g n‖ ≤ Real.exp (((n + 1 : ℕ) : ℝ) * |ϕ.re|)) :
    Summable fun n : ℕ ↦
      ϕ ^ (2 * m + 2) * g n ^ γ /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2) := by
  let c : ℝ := (1 - Real.exp (-|ϕ.re|)) / 2
  let r : ℝ := Real.exp (-(((2 * m + 2 - 2 * γ : ℕ) : ℝ) * (|ϕ.re| / 2)))
  have ha : 0 < |ϕ.re| := abs_pos.mpr hϕ
  have hc_pos : 0 < c := by
    have : Real.exp (-|ϕ.re|) < 1 := by rwa [Real.exp_lt_one_iff, neg_lt_zero]
    dsimp [c]; linarith
  have hr_lt : r < 1 := by
    dsimp [r]; rw [Real.exp_lt_one_iff, neg_lt_zero]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (half_pos ha)
  refine Summable.of_norm_bounded
    (summable_const_mul_geom_succ ((‖ϕ‖ / c) ^ (2 * m + 2)) (Real.exp_pos _).le hr_lt) fun n ↦ ?_
  set w := ((n + 1 : ℕ) : ℂ) * ϕ / 2
  have hw_re : |w.re| = ((n + 1 : ℕ) : ℝ) * (|ϕ.re| / 2) := by
    rw [re_nat_succ_mul_div_two, abs_mul, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hsub_ge : 1 - Real.exp (-|ϕ.re|) ≤ 1 - Real.exp (-2 * |w.re|) := by
    linarith [Real.exp_le_exp.mpr (by rw [hw_re]; nlinarith : -2 * |w.re| ≤ -|ϕ.re|)]
  have hsinh_ge : Real.exp (((n + 1 : ℕ) : ℝ) * (|ϕ.re| / 2)) * c ≤ ‖Complex.sinh w‖ := by
    calc
      Real.exp (((n + 1 : ℕ) : ℝ) * (|ϕ.re| / 2)) * c
          = Real.exp |w.re| * ((1 - Real.exp (-|ϕ.re|)) / 2) := by dsimp [c]; rw [hw_re]
      _ ≤ Real.exp |w.re| * ((1 - Real.exp (-2 * |w.re|)) / 2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hsub_ge (by norm_num : (0 : ℝ) ≤ 2)) (Real.exp_pos _).le
      _ = Real.exp |w.re| * (1 - Real.exp (-2 * |w.re|)) / 2 := (mul_div_assoc _ _ 2).symm
      _ ≤ ‖Complex.sinh w‖ := norm_csinh_ge_of_re_ne_zero
  have hbase : ‖ϕ ^ (2 * m + 2) / Complex.sinh w ^ (2 * m + 2)‖ ≤
      (‖ϕ‖ / c) ^ (2 * m + 2) * (Real.exp (-(((n + 1 : ℕ) : ℝ) * (|ϕ.re| / 2)))) ^ (2 * m + 2) := by
    rw [norm_div, norm_pow, norm_pow, ← div_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hrhs : (‖ϕ‖ / c) * Real.exp (-(((n + 1 : ℕ) : ℝ) * (|ϕ.re| / 2))) =
        ‖ϕ‖ / (c * Real.exp (((n + 1 : ℕ) : ℝ) * (|ϕ.re| / 2))) := by
      rw [Real.exp_neg]; field_simp [hc_pos.ne', (Real.exp_pos _).ne']
    rw [hrhs]
    exact div_le_div_of_nonneg_left (norm_nonneg ϕ) (mul_pos hc_pos (Real.exp_pos _))
      (by simpa [mul_comm] using hsinh_ge)
  rw [← div_mul_eq_mul_div, norm_mul, norm_pow]
  calc
    ‖ϕ ^ (2 * m + 2) / Complex.sinh w ^ (2 * m + 2)‖ * ‖g n‖ ^ γ
        ≤ (‖ϕ‖ / c) ^ (2 * m + 2) *
            (Real.exp (-(((n + 1 : ℕ) : ℝ) * (|ϕ.re| / 2)))) ^ (2 * m + 2) *
            (Real.exp (((n + 1 : ℕ) : ℝ) * |ϕ.re|)) ^ γ :=
      mul_le_mul hbase (pow_le_pow_left₀ (norm_nonneg _) (hg n) γ) (by positivity) (by positivity)
    _ = (‖ϕ‖ / c) ^ (2 * m + 2) * r ^ (n + 1) := by
      rw [mul_assoc]; congr 1; dsimp [r]
      simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
      rw [Nat.cast_sub (by omega : 2 * γ ≤ 2 * m + 2)]; push_cast; ring

/-- Whenever $\mathrm{Re}(\phi) \neq 0$, the defining series of `hyperbolicSeries m ϕ` is
summable. -/
lemma summable_hyperbolicSeries_term (m : ℕ) {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    Summable fun n : ℕ ↦
      ϕ ^ (2 * m + 2) / Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2) := by
  simpa using summable_hyperbolic_weighted (Nat.zero_lt_succ m) hϕ (g := fun _ ↦ 1) fun n ↦ by
    rw [norm_one]; exact Real.one_le_exp (by positivity)

/-- Whenever $\mathrm{Re}(\phi) \neq 0$ and $\gamma < m + 1$, the defining series of
`hyperbolicCoshSeries m γ ϕ` is summable. -/
lemma summable_hyperbolicCoshSeries_term {m γ : ℕ} (hγ : γ < m + 1) {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    Summable fun n : ℕ ↦
      ϕ ^ (2 * m + 2) * Complex.cosh (((n + 1 : ℕ) : ℂ) * ϕ) ^ γ /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2) := by
  refine summable_hyperbolic_weighted hγ hϕ fun n ↦ ?_
  set w := ((n + 1 : ℕ) : ℂ) * ϕ
  rw [Complex.cosh, norm_div, RCLike.norm_ofNat]
  have htri := norm_add_le (Complex.exp w) (Complex.exp (-w))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at htri
  have hw_re : |w.re| = ((n + 1 : ℕ) : ℝ) * |ϕ.re| := by
    simp only [w, re_natCast_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
  linarith [Real.exp_le_exp.mpr (hw_re ▸ le_abs_self w.re),
    Real.exp_le_exp.mpr (hw_re ▸ neg_le_abs w.re)]

/-- Whenever $\mathrm{Re}(\phi) \neq 0$ and $\gamma < m + 1$, the defining series of
`hyperbolicSinhSeries m γ ϕ` is summable. -/
lemma summable_hyperbolicSinhSeries_term {m γ : ℕ} (hγ : γ < m + 1) {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    Summable fun n : ℕ ↦
      ϕ ^ (2 * m + 2) * Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ) ^ γ /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2) := by
  refine summable_hyperbolic_weighted hγ hϕ fun n ↦ ?_
  set w := ((n + 1 : ℕ) : ℂ) * ϕ
  rw [Complex.sinh, norm_div, RCLike.norm_ofNat]
  have htri := norm_sub_le (Complex.exp w) (Complex.exp (-w))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at htri
  have hw_re : |w.re| = ((n + 1 : ℕ) : ℝ) * |ϕ.re| := by
    simp only [w, re_natCast_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
  linarith [Real.exp_le_exp.mpr (hw_re ▸ le_abs_self w.re),
    Real.exp_le_exp.mpr (hw_re ▸ neg_le_abs w.re)]

/-! ### Linear reductions and Erratum 2 counterexamples -/

private lemma ccosh_two_mul_eq (w : ℂ) : Complex.cosh (2 * w) = 2 * Complex.sinh w ^ 2 + 1 := by
  rw [Complex.cosh_two_mul, Complex.cosh_sq]; ring

private lemma csinh_two_mul_even_pow (w : ℂ) (p : ℕ) :
    Complex.sinh (2 * w) ^ (2 * p) =
      ∑ l ∈ Finset.range (p + 1), 4 ^ p * (p.choose l : ℂ) * Complex.sinh w ^ (4 * p - 2 * l) := by
  have hsq : Complex.sinh (2 * w) ^ 2 = 4 * (Complex.sinh w ^ 2 + Complex.sinh w ^ 4) := by
    rw [Complex.sinh_two_mul, mul_pow, mul_pow, Complex.cosh_sq]; ring
  rw [pow_mul, hsq, mul_pow, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_le : l ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [← pow_mul, ← pow_mul, mul_assoc (4 ^ p), ← mul_assoc _ _ (p.choose l : ℂ),
    ← pow_add, show 2 * l + 4 * (p - l) = 4 * p - 2 * l by omega]
  ring

/-- Repaired linear reduction of $S_{2m+2}^{(\gamma)}(\phi)$ to $S_{2(m-l)+2}(\phi)$ for
$\gamma < m + 1$ and $\mathrm{Re}(\phi) \neq 0$, restoring $\phi^{2l}$. -/
theorem hyperbolicCoshSeries_eq_sum {m γ : ℕ} (hγ : γ < m + 1) {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    hyperbolicCoshSeries m γ ϕ =
      ∑ l ∈ Finset.range (γ + 1),
        (γ.choose l : ℂ) * 2 ^ l * ϕ ^ (2 * l) * hyperbolicSeries (m - l) ϕ := by
  have hne : ϕ ≠ 0 := fun h ↦ hϕ (by simp [h])
  rw [hyperbolicCoshSeries_of_ne_zero m γ hne]
  have hsum_l : ∀ l ∈ Finset.range (γ + 1),
      Summable fun n : ℕ ↦
        (γ.choose l : ℂ) * 2 ^ l * ϕ ^ (2 * l) *
          (ϕ ^ (2 * (m - l) + 2) /
            Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * (m - l) + 2)) :=
    fun l _ ↦ (summable_hyperbolicSeries_term (m - l) hϕ).mul_left _
  calc
    ∑' n : ℕ,
        ϕ ^ (2 * m + 2) * Complex.cosh (((n + 1 : ℕ) : ℂ) * ϕ) ^ γ /
          Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2)
        = ∑' n : ℕ, ∑ l ∈ Finset.range (γ + 1),
            (γ.choose l : ℂ) * 2 ^ l * ϕ ^ (2 * l) *
              (ϕ ^ (2 * (m - l) + 2) /
                Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * (m - l) + 2)) := by
      congr 1 with n
      set w := ((n + 1 : ℕ) : ℂ) * ϕ / 2
      have hw2 : ((n + 1 : ℕ) : ℂ) * ϕ = 2 * w := by simp [w]; ring
      have hw_ne : Complex.sinh w ≠ 0 := csinh_half_mul_ne_zero hϕ n
      rw [hw2, ccosh_two_mul_eq, add_pow, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hexp_m : 2 * l + (2 * (m - l) + 2) = 2 * m + 2 := by
        have := Finset.mem_range.mp hl; omega
      rw [one_pow, mul_one, mul_pow, ← pow_mul]
      calc
        ϕ ^ (2 * m + 2) * ((2 ^ l * Complex.sinh w ^ (2 * l)) * (γ.choose l : ℂ)) /
            Complex.sinh w ^ (2 * m + 2)
            = (γ.choose l : ℂ) * 2 ^ l * ϕ ^ (2 * m + 2) * Complex.sinh w ^ (2 * l) /
                (Complex.sinh w ^ (2 * (m - l) + 2) * Complex.sinh w ^ (2 * l)) := by
          rw [← pow_add, ← hexp_m]; ring
        _ = (γ.choose l : ℂ) * 2 ^ l * ϕ ^ (2 * m + 2) /
              Complex.sinh w ^ (2 * (m - l) + 2) :=
          mul_div_mul_right _ _ (pow_ne_zero _ hw_ne)
        _ = (γ.choose l : ℂ) * 2 ^ l * ϕ ^ (2 * l) *
              (ϕ ^ (2 * (m - l) + 2) / Complex.sinh w ^ (2 * (m - l) + 2)) := by
          rw [show ϕ ^ (2 * m + 2) = ϕ ^ (2 * l) * ϕ ^ (2 * (m - l) + 2) by rw [← pow_add, hexp_m]]
          ring
    _ = ∑ l ∈ Finset.range (γ + 1),
          (γ.choose l : ℂ) * 2 ^ l * ϕ ^ (2 * l) * hyperbolicSeries (m - l) ϕ := by
      rw [Summable.tsum_finsetSum hsum_l]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [tsum_mul_left, hyperbolicSeries_of_ne_zero (m - l) hne]

/-- Repaired linear reduction of $S_{2m+2}^{(\sinh,2p)}(\phi)$ to $S_{2(m+l-2p)+2}(\phi)$ for
$2p < m + 1$ and $\mathrm{Re}(\phi) \neq 0$, restoring $\phi^{4p-2l}$. -/
theorem hyperbolicSinhSeries_two_mul_eq_sum {m p : ℕ} (hp : 2 * p < m + 1) {ϕ : ℂ}
    (hϕ : ϕ.re ≠ 0) :
    hyperbolicSinhSeries m (2 * p) ϕ =
      4 ^ p * ∑ l ∈ Finset.range (p + 1),
        (p.choose l : ℂ) * ϕ ^ (4 * p - 2 * l) * hyperbolicSeries (m + l - 2 * p) ϕ := by
  have hne : ϕ ≠ 0 := fun h ↦ hϕ (by simp [h])
  rw [hyperbolicSinhSeries_of_ne_zero m (2 * p) hne, Finset.mul_sum]
  have hsum_l : ∀ l ∈ Finset.range (p + 1),
      Summable fun n : ℕ ↦
        4 ^ p * ((p.choose l : ℂ) * ϕ ^ (4 * p - 2 * l) *
          (ϕ ^ (2 * (m + l - 2 * p) + 2) /
            Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * (m + l - 2 * p) + 2))) :=
    fun l _ ↦ ((summable_hyperbolicSeries_term (m + l - 2 * p) hϕ).mul_left _).mul_left _
  calc
    ∑' n : ℕ,
        ϕ ^ (2 * m + 2) * Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ) ^ (2 * p) /
          Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2)
        = ∑' n : ℕ, ∑ l ∈ Finset.range (p + 1),
            4 ^ p * ((p.choose l : ℂ) * ϕ ^ (4 * p - 2 * l) *
              (ϕ ^ (2 * (m + l - 2 * p) + 2) /
                Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * (m + l - 2 * p) + 2))) := by
      congr 1 with n
      set w := ((n + 1 : ℕ) : ℂ) * ϕ / 2
      have hw2 : ((n + 1 : ℕ) : ℂ) * ϕ = 2 * w := by simp [w]; ring
      have hw_ne : Complex.sinh w ≠ 0 := csinh_half_mul_ne_zero hϕ n
      rw [hw2, csinh_two_mul_even_pow, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_le : l ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hexp : (4 * p - 2 * l) + (2 * (m + l - 2 * p) + 2) = 2 * m + 2 := by omega
      calc
        ϕ ^ (2 * m + 2) * (4 ^ p * (p.choose l : ℂ) * Complex.sinh w ^ (4 * p - 2 * l)) /
            Complex.sinh w ^ (2 * m + 2)
            = (4 ^ p * (p.choose l : ℂ) * ϕ ^ (2 * m + 2)) * Complex.sinh w ^ (4 * p - 2 * l) /
                (Complex.sinh w ^ (2 * (m + l - 2 * p) + 2) *
                  Complex.sinh w ^ (4 * p - 2 * l)) := by rw [← pow_add, ← hexp]; ring
        _ = 4 ^ p * (p.choose l : ℂ) * ϕ ^ (2 * m + 2) /
              Complex.sinh w ^ (2 * (m + l - 2 * p) + 2) :=
          mul_div_mul_right _ _ (pow_ne_zero _ hw_ne)
        _ = 4 ^ p * ((p.choose l : ℂ) * ϕ ^ (4 * p - 2 * l) *
              (ϕ ^ (2 * (m + l - 2 * p) + 2) /
                Complex.sinh w ^ (2 * (m + l - 2 * p) + 2))) := by
          rw [show ϕ ^ (2 * m + 2) = ϕ ^ (4 * p - 2 * l) * ϕ ^ (2 * (m + l - 2 * p) + 2) by
            rw [← pow_add, hexp]]
          ring
    _ = ∑ l ∈ Finset.range (p + 1),
          4 ^ p * ((p.choose l : ℂ) * ϕ ^ (4 * p - 2 * l) *
            hyperbolicSeries (m + l - 2 * p) ϕ) := by
      rw [Summable.tsum_finsetSum hsum_l]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [tsum_mul_left, tsum_mul_left, hyperbolicSeries_of_ne_zero (m + l - 2 * p) hne]

/-- Repaired linear reduction of $S_{2m+2}^{(\sinh,2p+1)}(\phi)$ to
$S_{2(m+l-2p)+2}^{(\sinh,1)}(\phi)$ for $2p + 1 < m + 1$ and $\mathrm{Re}(\phi) \neq 0$, restoring
$\phi^{4p-2l}$. -/
theorem hyperbolicSinhSeries_two_mul_add_one_eq_sum {m p : ℕ} (hp : 2 * p + 1 < m + 1) {ϕ : ℂ}
    (hϕ : ϕ.re ≠ 0) :
    hyperbolicSinhSeries m (2 * p + 1) ϕ =
      4 ^ p * ∑ l ∈ Finset.range (p + 1),
        (p.choose l : ℂ) * ϕ ^ (4 * p - 2 * l) * hyperbolicSinhSeries (m + l - 2 * p) 1 ϕ := by
  have hne : ϕ ≠ 0 := fun h ↦ hϕ (by simp [h])
  rw [hyperbolicSinhSeries_of_ne_zero m (2 * p + 1) hne, Finset.mul_sum]
  have hsum_l : ∀ l ∈ Finset.range (p + 1),
      Summable fun n : ℕ ↦
        4 ^ p * ((p.choose l : ℂ) * ϕ ^ (4 * p - 2 * l) *
          (ϕ ^ (2 * (m + l - 2 * p) + 2) * Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ) /
            Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * (m + l - 2 * p) + 2))) := by
    intro l _
    simpa [pow_one] using
      ((summable_hyperbolicSinhSeries_term (by omega : 1 < m + l - 2 * p + 1) hϕ).mul_left
        ((p.choose l : ℂ) * ϕ ^ (4 * p - 2 * l))).mul_left ((4 : ℂ) ^ p)
  calc
    ∑' n : ℕ,
        ϕ ^ (2 * m + 2) * Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ) ^ (2 * p + 1) /
          Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2)
        = ∑' n : ℕ, ∑ l ∈ Finset.range (p + 1),
            4 ^ p * ((p.choose l : ℂ) * ϕ ^ (4 * p - 2 * l) *
              (ϕ ^ (2 * (m + l - 2 * p) + 2) * Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ) /
                Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * (m + l - 2 * p) + 2))) := by
      congr 1 with n
      set w := ((n + 1 : ℕ) : ℂ) * ϕ / 2
      have hw2 : ((n + 1 : ℕ) : ℂ) * ϕ = 2 * w := by simp [w]; ring
      have hw_ne : Complex.sinh w ≠ 0 := csinh_half_mul_ne_zero hϕ n
      rw [hw2, pow_succ (Complex.sinh (2 * w)) (2 * p), csinh_two_mul_even_pow, ← mul_assoc,
        Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_le : l ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hexp : (4 * p - 2 * l) + (2 * (m + l - 2 * p) + 2) = 2 * m + 2 := by omega
      calc
        ϕ ^ (2 * m + 2) * (4 ^ p * (p.choose l : ℂ) * Complex.sinh w ^ (4 * p - 2 * l)) *
            Complex.sinh (2 * w) / Complex.sinh w ^ (2 * m + 2)
            = (4 ^ p * (p.choose l : ℂ) * ϕ ^ (2 * m + 2) * Complex.sinh (2 * w)) *
                Complex.sinh w ^ (4 * p - 2 * l) /
                (Complex.sinh w ^ (2 * (m + l - 2 * p) + 2) *
                  Complex.sinh w ^ (4 * p - 2 * l)) := by rw [← pow_add, ← hexp]; ring
        _ = 4 ^ p * (p.choose l : ℂ) * ϕ ^ (2 * m + 2) * Complex.sinh (2 * w) /
              Complex.sinh w ^ (2 * (m + l - 2 * p) + 2) :=
          mul_div_mul_right _ _ (pow_ne_zero _ hw_ne)
        _ = 4 ^ p * ((p.choose l : ℂ) * ϕ ^ (4 * p - 2 * l) *
              (ϕ ^ (2 * (m + l - 2 * p) + 2) * Complex.sinh (2 * w) /
                Complex.sinh w ^ (2 * (m + l - 2 * p) + 2))) := by
          rw [show ϕ ^ (2 * m + 2) = ϕ ^ (4 * p - 2 * l) * ϕ ^ (2 * (m + l - 2 * p) + 2) by
            rw [← pow_add, hexp]]
          ring
    _ = ∑ l ∈ Finset.range (p + 1),
          4 ^ p * ((p.choose l : ℂ) * ϕ ^ (4 * p - 2 * l) *
            hyperbolicSinhSeries (m + l - 2 * p) 1 ϕ) := by
      rw [Summable.tsum_finsetSum hsum_l]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [tsum_mul_left, tsum_mul_left, hyperbolicSinhSeries_of_ne_zero (m + l - 2 * p) 1 hne]
        simp [pow_one]

private lemma csinh_ofReal_arg (n : ℕ) (x : ℝ) :
    Complex.sinh (((n + 1 : ℕ) : ℂ) * (x : ℂ) / 2) =
      (Real.sinh (((n + 1 : ℕ) : ℝ) * x / 2) : ℂ) := by
  have h : ((n + 1 : ℕ) : ℂ) * (x : ℂ) / 2 = ((((n + 1 : ℕ) : ℝ) * x / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h, ← Complex.ofReal_sinh]

private lemma csinh_ofReal_mul (n : ℕ) (x : ℝ) :
    Complex.sinh (((n + 1 : ℕ) : ℂ) * (x : ℂ)) = (Real.sinh (((n + 1 : ℕ) : ℝ) * x) : ℂ) := by
  have h : ((n + 1 : ℕ) : ℂ) * (x : ℂ) = ((((n + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) := by push_cast; rfl
  rw [h, ← Complex.ofReal_sinh]

private lemma re_hyperbolicSeries_pos_two (m : ℕ) : 0 < (hyperbolicSeries m 2).re := by
  change 0 < (hyperbolicSeries m ((2 : ℝ) : ℂ)).re
  rw [hyperbolicSeries_of_ne_zero m (by norm_num)]
  have hterm : ∀ n : ℕ,
      ((2 : ℝ) : ℂ) ^ (2 * m + 2) /
          Complex.sinh (((n + 1 : ℕ) : ℂ) * ((2 : ℝ) : ℂ) / 2) ^ (2 * m + 2) =
        ((((2 / Real.sinh (((n + 1 : ℕ) : ℝ) * 2 / 2)) ^ (2 * m + 2) : ℝ)) : ℂ) := fun n ↦ by
    rw [csinh_ofReal_arg, ← div_pow, Complex.ofReal_pow, Complex.ofReal_div]
  have hsum_re : Summable fun n : ℕ ↦
      (2 / Real.sinh (((n + 1 : ℕ) : ℝ) * 2 / 2)) ^ (2 * m + 2) := by
    have hs := summable_hyperbolicSeries_term m (ϕ := ((2 : ℝ) : ℂ)) (by norm_num)
    simp_rw [hterm] at hs; exact Complex.summable_ofReal.mp hs
  simp_rw [hterm]; rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  refine Summable.tsum_pos hsum_re (fun n ↦ ?_) 0 ?_
  · have := Real.sinh_pos_iff.mpr (by positivity : 0 < ((n + 1 : ℕ) : ℝ) * 2 / 2); positivity
  · have := Real.sinh_pos_iff.mpr (by positivity : 0 < ((0 + 1 : ℕ) : ℝ) * 2 / 2); positivity

private lemma re_hyperbolicSinhSeries_one_pos_two {m : ℕ} (hm : 1 ≤ m) :
    0 < (hyperbolicSinhSeries m 1 2).re := by
  change 0 < (hyperbolicSinhSeries m 1 ((2 : ℝ) : ℂ)).re
  rw [hyperbolicSinhSeries_of_ne_zero m 1 (by norm_num)]
  have hterm : ∀ n : ℕ,
      ((2 : ℝ) : ℂ) ^ (2 * m + 2) * Complex.sinh (((n + 1 : ℕ) : ℂ) * ((2 : ℝ) : ℂ)) ^ 1 /
          Complex.sinh (((n + 1 : ℕ) : ℂ) * ((2 : ℝ) : ℂ) / 2) ^ (2 * m + 2) =
        ((((2 : ℝ) ^ (2 * m + 2) * Real.sinh (((n + 1 : ℕ) : ℝ) * 2) /
            Real.sinh (((n + 1 : ℕ) : ℝ) * 2 / 2) ^ (2 * m + 2) : ℝ)) : ℂ) := fun n ↦ by
    rw [pow_one, csinh_ofReal_mul, csinh_ofReal_arg, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_pow]
  have hsum_re : Summable fun n : ℕ ↦
      (2 : ℝ) ^ (2 * m + 2) * Real.sinh (((n + 1 : ℕ) : ℝ) * 2) /
        Real.sinh (((n + 1 : ℕ) : ℝ) * 2 / 2) ^ (2 * m + 2) := by
    have hs := summable_hyperbolicSinhSeries_term (m := m) (γ := 1) (ϕ := ((2 : ℝ) : ℂ))
      (by omega) (by norm_num)
    simp_rw [hterm] at hs; exact Complex.summable_ofReal.mp hs
  simp_rw [hterm]; rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  refine Summable.tsum_pos hsum_re (fun n ↦ ?_) 0 ?_
  · have := Real.sinh_pos_iff.mpr (by positivity : 0 < ((n + 1 : ℕ) : ℝ) * 2)
    have := Real.sinh_pos_iff.mpr (by positivity : 0 < ((n + 1 : ℕ) : ℝ) * 2 / 2)
    positivity
  · have := Real.sinh_pos_iff.mpr (by positivity : 0 < ((0 + 1 : ℕ) : ℝ) * 2)
    have := Real.sinh_pos_iff.mpr (by positivity : 0 < ((0 + 1 : ℕ) : ℝ) * 2 / 2)
    positivity

/-- Counterexample at $m = 1, \gamma = 1, \phi = 2$ showing that omitting $\phi^{2l}$ in the
linear reduction of $S_{2m+2}^{(\gamma)}(\phi)$ yields a distinct value. -/
theorem hyperbolicCoshSeries_printed_counterexample :
    hyperbolicCoshSeries 1 1 2 ≠
      ∑ l ∈ Finset.range 2, ((1 : ℕ).choose l : ℂ) * 2 ^ l * hyperbolicSeries (1 - l) 2 := by
  rw [hyperbolicCoshSeries_eq_sum (by omega) (by norm_num : ((2 : ℂ)).re ≠ 0)]
  intro heq
  have hre_eq := congrArg Complex.re heq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hre_eq
  norm_num [Complex.add_re, Complex.mul_re] at hre_eq
  linarith [re_hyperbolicSeries_pos_two 0]

/-- Counterexample at $m = 2, p = 1$ ($\gamma = 2 < 3$), $\phi = 2$ showing that omitting
$\phi^{4p-2l}$ in the even $\sinh^\gamma$ reduction yields a distinct value. -/
theorem hyperbolicSinhSeries_even_printed_counterexample :
    hyperbolicSinhSeries 2 2 2 ≠
      4 ^ 1 * ∑ l ∈ Finset.range 2,
        ((1 : ℕ).choose l : ℂ) * hyperbolicSeries (2 + l - 2) 2 := by
  have hred := hyperbolicSinhSeries_two_mul_eq_sum (m := 2) (p := 1) (ϕ := 2) (by omega)
    (by norm_num)
  intro heq
  rw [show 2 * 1 = 2 from rfl] at hred
  have hre_eq := congrArg Complex.re (hred.symm.trans heq)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hre_eq
  norm_num [Complex.add_re, Complex.mul_re] at hre_eq
  linarith [re_hyperbolicSeries_pos_two 0, re_hyperbolicSeries_pos_two 1]

/-- Counterexample at $m = 3, p = 1$ ($\gamma = 3 < 4$), $\phi = 2$ showing that omitting
$\phi^{4p-2l}$ in the odd $\sinh^\gamma$ reduction yields a distinct value. -/
theorem hyperbolicSinhSeries_odd_printed_counterexample :
    hyperbolicSinhSeries 3 3 2 ≠
      4 ^ 1 * ∑ l ∈ Finset.range 2,
        ((1 : ℕ).choose l : ℂ) * hyperbolicSinhSeries (3 + l - 2) 1 2 := by
  have hred := hyperbolicSinhSeries_two_mul_add_one_eq_sum (m := 3) (p := 1) (ϕ := 2) (by omega)
    (by norm_num)
  intro heq
  rw [show 2 * 1 + 1 = 3 from rfl] at hred
  have hre_eq := congrArg Complex.re (hred.symm.trans heq)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hre_eq
  norm_num [Complex.add_re, Complex.mul_re] at hre_eq
  linarith [re_hyperbolicSinhSeries_one_pos_two (m := 1) le_rfl,
    re_hyperbolicSinhSeries_one_pos_two (m := 2) (by omega)]

/-! ### Exponential series representations -/

private lemma summable_double_binom_exp {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (B s : ℕ)
    (hs : 1 ≤ s) :
    Summable fun p : ℕ × ℕ ↦ ((p.2 + B).choose B : ℝ) * (r ^ (p.2 + s)) ^ (p.1 + 1) := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  refine (summable_prod_of_nonneg fun p ↦ by positivity).mpr ⟨fun n ↦ ?_, ?_⟩
  · have hrn : ‖r ^ (n + 1)‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]; exact pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero n)
    exact ((summable_choose_mul_geometric_of_norm_lt_one B hrn).mul_left
      ((r ^ (n + 1)) ^ s)).congr fun j ↦ by ring
  · refine Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun j ↦ by positivity)
      (f := fun n : ℕ ↦ (1 / (1 - r) ^ (B + 1)) * r ^ (n + 1)) (fun n ↦ ?_)
      (summable_const_mul_geom_succ _ hr0 hr1)
    have hrn_le : r ^ (n + 1) ≤ r := pow_le_of_le_one hr0 hr1.le (Nat.succ_ne_zero n)
    have hrn_norm : ‖r ^ (n + 1)‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]; exact pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero n)
    have hsum_j : (∑' j : ℕ, ((j + B).choose B : ℝ) * (r ^ (j + s)) ^ (n + 1)) =
        (r ^ (n + 1)) ^ s * (1 / (1 - r ^ (n + 1)) ^ (B + 1)) := by
      rw [← tsum_choose_mul_geometric_of_norm_lt_one B hrn_norm, ← tsum_mul_left]
      congr 1 with j; ring
    rw [hsum_j, mul_comm _ (r ^ (n + 1))]
    exact mul_le_mul (pow_le_of_le_one (by positivity) (hrn_le.trans hr1.le) (by omega))
      (one_div_le_one_div_of_le (pow_pos (sub_pos.mpr hr1) _)
        (pow_le_pow_left₀ (sub_nonneg.mpr hr1.le) (by linarith) (B + 1)))
      (one_div_nonneg.mpr (pow_nonneg (sub_nonneg.mpr (hrn_le.trans hr1.le)) _)) (by positivity)

private lemma summable_double_binom_cexp {ψ : ℂ} (hψ : 0 < ψ.re) (B s : ℕ) (hs : 1 ≤ s) :
    Summable fun p : ℕ × ℕ ↦
      ((p.2 + B).choose B : ℂ) * (Complex.exp (-(((p.2 + s : ℕ) : ℂ) * ψ))) ^ (p.1 + 1) := by
  have hr0 : 0 ≤ Real.exp (-ψ.re) := (Real.exp_pos _).le
  have hr1 : Real.exp (-ψ.re) < 1 := by rwa [Real.exp_lt_one_iff, neg_lt_zero]
  refine Summable.of_norm_bounded (summable_double_binom_exp hr0 hr1 B s hs) fun p ↦ ?_
  rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
  rw [← Real.exp_nat_mul, Complex.neg_re, re_natCast_mul, ← pow_mul, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

private lemma tsum_shifted_binom_cexp {ψ : ℂ} (hψ : 0 < ψ.re) (B s d : ℕ) (hs : 1 ≤ s)
    (hd : d + 1 = s) (hBs : s ≤ B) :
    (Summable fun k : ℕ ↦
        (((k + 1 + B - s).choose B : ℕ) : ℂ) *
          Complex.exp (-((k + 1 : ℕ) : ℂ) * ψ) / (1 - Complex.exp (-((k + 1 : ℕ) : ℂ) * ψ))) ∧
      (∑' n : ℕ, ∑' j : ℕ,
          ((j + B).choose B : ℂ) * (Complex.exp (-(((j + s : ℕ) : ℂ) * ψ))) ^ (n + 1)) =
        ∑' k : ℕ,
          (((k + 1 + B - s).choose B : ℕ) : ℂ) *
            Complex.exp (-((k + 1 : ℕ) : ℂ) * ψ) / (1 - Complex.exp (-((k + 1 : ℕ) : ℂ) * ψ)) := by
  let F : ℕ → ℕ → ℂ := fun n j ↦
    ((j + B).choose B : ℂ) * (Complex.exp (-(((j + s : ℕ) : ℂ) * ψ))) ^ (n + 1)
  have hF : Summable (Function.uncurry F) := summable_double_binom_cexp hψ B s hs
  let g : ℕ → ℂ := fun k ↦
    (((k + 1 + B - s).choose B : ℕ) : ℂ) *
      Complex.exp (-((k + 1 : ℕ) : ℂ) * ψ) / (1 - Complex.exp (-((k + 1 : ℕ) : ℂ) * ψ))
  have hj_eval : ∀ j : ℕ, (∑' n : ℕ, F n j) = g (j + d) := by
    intro j; dsimp [F]
    set z := Complex.exp (-(((j + s : ℕ) : ℂ) * ψ))
    have hz : ‖z‖ < 1 := by
      simp only [z, Complex.norm_exp, Complex.neg_re, re_natCast_mul, Real.exp_lt_one_iff,
        neg_lt_zero]
      exact mul_pos (Nat.cast_pos.mpr (by omega)) hψ
    have hgeom : (∑' n : ℕ, z ^ (n + 1)) = z / (1 - z) := by
      simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hz, ← div_eq_mul_inv]
    rw [tsum_mul_left, hgeom, ← mul_div_assoc]
    simp only [g, z, neg_mul]
    rw [show j + d + 1 + B - s = j + B by omega, show j + d + 1 = j + s by omega]
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff d]
    exact hF.prod_symm.prod.congr hj_eval
  refine ⟨hg_sum, ?_⟩
  change (∑' n : ℕ, ∑' j : ℕ, F n j) = ∑' k : ℕ, g k
  rw [hF.tsum_comm.symm]
  simp_rw [hj_eval]
  rw [← hg_sum.sum_add_tsum_nat_add d, Finset.sum_eq_zero, zero_add]
  intro k hk
  have hk_lt : k < d := Finset.mem_range.mp hk
  simp [g, Nat.choose_eq_zero_of_lt (by omega : k + 1 + B - s < B)]

private lemma csinh_pow_inv_eq_tsum_choose {ϕ : ℂ} (hϕ : 0 < ϕ.re) (m n : ℕ) :
    ϕ ^ (2 * m + 2) / Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) ^ (2 * m + 2) =
      (2 * ϕ) ^ (2 * m + 2) *
        ∑' j : ℕ, ((j + (2 * m + 1)).choose (2 * m + 1) : ℂ) *
          (Complex.exp (-(((j + (m + 1) : ℕ) : ℂ) * ϕ))) ^ (n + 1) := by
  set q := Complex.exp (-((n + 1 : ℕ) : ℂ) * ϕ)
  have hq_norm : ‖q‖ < 1 := by
    simp only [q, Complex.norm_exp, neg_mul, Complex.neg_re, re_natCast_mul, Real.exp_lt_one_iff,
      neg_lt_zero]
    positivity
  have hsinh : Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2) =
      Complex.exp (((n + 1 : ℕ) : ℂ) * ϕ / 2) * (1 - q) / 2 := by
    rw [Complex.sinh]; congr 1; simp only [q]; rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; ring
  have hexp_pow : (Complex.exp (((n + 1 : ℕ) : ℂ) * ϕ / 2)) ^ (2 * m + 2) =
      Complex.exp (((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * ϕ) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsinh, div_pow, mul_pow, hexp_pow, div_div_eq_mul_div, mul_comm (ϕ ^ _), ← mul_pow]
  calc
    (2 * ϕ) ^ (2 * m + 2) /
        (Complex.exp (((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * ϕ) * (1 - q) ^ (2 * m + 2))
        = (2 * ϕ) ^ (2 * m + 2) *
            (Complex.exp (-(((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * ϕ)) *
              (1 / (1 - q) ^ (2 * m + 2))) := by
      rw [Complex.exp_neg, div_eq_mul_inv, mul_inv]; ring
    _ = (2 * ϕ) ^ (2 * m + 2) *
          ∑' j : ℕ, ((j + (2 * m + 1)).choose (2 * m + 1) : ℂ) *
            (Complex.exp (-(((j + (m + 1) : ℕ) : ℂ) * ϕ))) ^ (n + 1) := by
      rw [← tsum_choose_mul_geometric_of_norm_lt_one (2 * m + 1) hq_norm, ← tsum_mul_left]
      congr 1; congr 1 with j
      simp only [q, ← Complex.exp_nat_mul]
      rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring

/-- Exponential series representation of $S_{2m+2}(\phi)$ for $\mathrm{Re}(\phi) \neq 0$. -/
theorem hyperbolicSeries_eq_tsum_exp (m : ℕ) {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    hyperbolicSeries m ϕ =
      (2 * ϕ) ^ (2 * m + 2) *
        ∑' k : ℕ,
          (((k + 1 + m).choose (2 * m + 1) : ℕ) : ℂ) *
            Complex.exp (-(reSign ϕ : ℂ) * ((k + 1 : ℕ) : ℂ) * ϕ) /
            (1 - Complex.exp (-(reSign ϕ : ℂ) * ((k + 1 : ℕ) : ℂ) * ϕ)) := by
  suffices hpos : ∀ ψ : ℂ, 0 < ψ.re →
      hyperbolicSeries m ψ =
        (2 * ψ) ^ (2 * m + 2) *
          ∑' k : ℕ,
            (((k + 1 + m).choose (2 * m + 1) : ℕ) : ℂ) *
              Complex.exp (-((k + 1 : ℕ) : ℂ) * ψ) /
              (1 - Complex.exp (-((k + 1 : ℕ) : ℂ) * ψ)) by
    rcases hϕ.lt_or_gt with hlt | hgt
    · have hψ : 0 < (-ϕ).re := by simpa using neg_pos.mpr hlt
      rw [← hyperbolicSeries_neg, hpos (-ϕ) hψ, reSign_of_re_neg hlt]
      have heven : Even (2 * m + 2) := ⟨m + 1, by ring⟩
      rw [show 2 * -ϕ = -(2 * ϕ) by ring, heven.neg_pow]
      congr 1; congr 1 with k
      rw [show -((k + 1 : ℕ) : ℂ) * -ϕ = -((-1 : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) * ϕ by
        push_cast; ring]
    · simpa [reSign_of_re_pos hgt, neg_one_mul] using hpos ϕ hgt
  intro ψ hψ
  rw [hyperbolicSeries_of_ne_zero m (fun h ↦ by simp [h] at hψ)]
  simp_rw [csinh_pow_inv_eq_tsum_choose hψ m, tsum_mul_left]
  congr 1
  rw [(tsum_shifted_binom_cexp hψ (2 * m + 1) (m + 1) m (Nat.succ_pos m) rfl (by omega)).2]
  congr 1 with k
  rw [show k + 1 + (2 * m + 1) - (m + 1) = k + 1 + m by omega]

private lemma csinh_one_term_eq_tsum_choose {ψ : ℂ} (hψ : 0 < ψ.re) (m n : ℕ) :
    ψ ^ (2 * m + 2) * Complex.sinh (((n + 1 : ℕ) : ℂ) * ψ) ^ 1 /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * ψ / 2) ^ (2 * m + 2) =
      (2 * ψ) ^ (2 * m + 1) * ψ *
        ((∑' j : ℕ, ((j + 2 * m).choose (2 * m) : ℂ) *
            (Complex.exp (-(((j + m : ℕ) : ℂ) * ψ))) ^ (n + 1)) +
          (∑' j : ℕ, ((j + 2 * m).choose (2 * m) : ℂ) *
            (Complex.exp (-(((j + (m + 1) : ℕ) : ℂ) * ψ))) ^ (n + 1))) := by
  set w := ((n + 1 : ℕ) : ℂ) * ψ / 2
  set q := Complex.exp (-((n + 1 : ℕ) : ℂ) * ψ)
  have hw2 : ((n + 1 : ℕ) : ℂ) * ψ = 2 * w := by simp [w]; ring
  have hw_ne : Complex.sinh w ≠ 0 := csinh_half_mul_ne_zero hψ.ne' n
  have hq_norm : ‖q‖ < 1 := by
    simp only [q, Complex.norm_exp, neg_mul, Complex.neg_re, re_natCast_mul, Real.exp_lt_one_iff,
      neg_lt_zero]
    positivity
  have hsinh : Complex.sinh w = Complex.exp w * (1 - q) / 2 := by
    rw [Complex.sinh]; congr 1; simp only [q, w]
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
  have hcosh : Complex.cosh w = Complex.exp w * (1 + q) / 2 := by
    rw [Complex.cosh]; congr 1; simp only [q, w]
    rw [mul_add, mul_one, ← Complex.exp_add]; congr 2; ring
  have hcancel :
      ψ ^ (2 * m + 2) * Complex.sinh (((n + 1 : ℕ) : ℂ) * ψ) ^ 1 / Complex.sinh w ^ (2 * m + 2) =
        2 * ψ ^ (2 * m + 2) * Complex.cosh w / Complex.sinh w ^ (2 * m + 1) := by
    rw [pow_one, hw2, Complex.sinh_two_mul, pow_succ (Complex.sinh w) (2 * m + 1)]
    calc
      ψ ^ (2 * m + 2) * (2 * Complex.sinh w * Complex.cosh w) /
          (Complex.sinh w ^ (2 * m + 1) * Complex.sinh w)
          = (2 * ψ ^ (2 * m + 2) * Complex.cosh w) * Complex.sinh w /
              (Complex.sinh w ^ (2 * m + 1) * Complex.sinh w) := by ring
      _ = 2 * ψ ^ (2 * m + 2) * Complex.cosh w / Complex.sinh w ^ (2 * m + 1) :=
        mul_div_mul_right _ _ hw_ne
  rw [hcancel, hcosh, hsinh, div_pow, mul_pow]
  have hexp_ratio :
      2 * ψ ^ (2 * m + 2) * (Complex.exp w * (1 + q) / 2) /
          (Complex.exp w ^ (2 * m + 1) * (1 - q) ^ (2 * m + 1) / 2 ^ (2 * m + 1)) =
        (2 * ψ) ^ (2 * m + 1) * ψ *
          (Complex.exp (-(((n + 1 : ℕ) : ℂ) * (m : ℂ) * ψ)) * (1 + q) *
            (1 / (1 - q) ^ (2 * m + 1))) := by
    have hexp_m : Complex.exp (-(((n + 1 : ℕ) : ℂ) * (m : ℂ) * ψ)) =
        Complex.exp w * (Complex.exp w ^ (2 * m + 1))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (Complex.exp_ne_zero w)),
        ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; simp only [w]; push_cast; ring
    have h2pow : (2 * ψ) ^ (2 * m + 1) * ψ = 2 ^ (2 * m + 1) * ψ ^ (2 * m + 2) := by
      rw [mul_pow, mul_assoc, ← pow_succ]
    rw [h2pow, hexp_m, div_div_eq_mul_div, one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hexp_ratio]; congr 1
  rw [← tsum_choose_mul_geometric_of_norm_lt_one (2 * m) hq_norm, mul_add, mul_one, add_mul,
    ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  · congr 1 with j; simp only [q, ← Complex.exp_nat_mul]
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · congr 1 with j; simp only [q, ← Complex.exp_nat_mul]
    calc
      Complex.exp (-(((n + 1 : ℕ) : ℂ) * (m : ℂ) * ψ)) * Complex.exp (-((n + 1 : ℕ) : ℂ) * ψ) *
          (((j + 2 * m).choose (2 * m) : ℂ) * Complex.exp ((j : ℂ) * (-((n + 1 : ℕ) : ℂ) * ψ)))
          = ((j + 2 * m).choose (2 * m) : ℂ) *
              (Complex.exp (-(((n + 1 : ℕ) : ℂ) * (m : ℂ) * ψ)) *
                Complex.exp (-((n + 1 : ℕ) : ℂ) * ψ) *
                Complex.exp ((j : ℂ) * (-((n + 1 : ℕ) : ℂ) * ψ))) := by ring
      _ = ((j + 2 * m).choose (2 * m) : ℂ) *
            Complex.exp (((n + 1 : ℕ) : ℂ) * (-(((j + (m + 1) : ℕ) : ℂ) * ψ))) := by
        congr 1; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Exponential series representation of $S_{2m+2}^{(\sinh,1)}(\phi)$ for $m \ge 1$ and
$\mathrm{Re}(\phi) \neq 0$. -/
theorem hyperbolicSinhSeries_one_eq_tsum_exp {m : ℕ} (hm : 1 ≤ m) {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    hyperbolicSinhSeries m 1 ϕ =
      (2 * (reSign ϕ : ℂ) * ϕ) ^ (2 * m + 1) * ϕ *
        ∑' k : ℕ,
          (((k + m).choose (2 * m) + (k + 1 + m).choose (2 * m) : ℕ) : ℂ) *
            Complex.exp (-(reSign ϕ : ℂ) * ((k + 1 : ℕ) : ℂ) * ϕ) /
            (1 - Complex.exp (-(reSign ϕ : ℂ) * ((k + 1 : ℕ) : ℂ) * ϕ)) := by
  suffices hpos : ∀ ψ : ℂ, 0 < ψ.re →
      hyperbolicSinhSeries m 1 ψ =
        (2 * ψ) ^ (2 * m + 1) * ψ *
          ∑' k : ℕ,
            (((k + m).choose (2 * m) + (k + 1 + m).choose (2 * m) : ℕ) : ℂ) *
              Complex.exp (-((k + 1 : ℕ) : ℂ) * ψ) /
              (1 - Complex.exp (-((k + 1 : ℕ) : ℂ) * ψ)) by
    rcases hϕ.lt_or_gt with hlt | hgt
    · have hψ : 0 < (-ϕ).re := by simpa using neg_pos.mpr hlt
      have hneg_s := hyperbolicSinhSeries_neg m 1 ϕ
      rw [pow_one, neg_one_mul] at hneg_s
      have hϕ_eq : hyperbolicSinhSeries m 1 ϕ = -hyperbolicSinhSeries m 1 (-ϕ) := by
        rw [hneg_s, neg_neg]
      rw [hϕ_eq, hpos (-ϕ) hψ, reSign_of_re_neg hlt, ← neg_mul]
      rw [show -((2 * -ϕ) ^ (2 * m + 1) * -ϕ) = (2 * ((-1 : ℝ) : ℂ) * ϕ) ^ (2 * m + 1) * ϕ by
        push_cast; ring]
      congr 1; congr 1 with k
      rw [show -((k + 1 : ℕ) : ℂ) * -ϕ = -((-1 : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) * ϕ by
        push_cast; ring]
    · simpa [reSign_of_re_pos hgt, one_mul, neg_one_mul] using hpos ϕ hgt
  intro ψ hψ
  rw [hyperbolicSinhSeries_of_ne_zero m 1 (fun h ↦ by simp [h] at hψ)]
  simp_rw [csinh_one_term_eq_tsum_choose hψ m, tsum_mul_left]
  congr 1
  have hF1 := summable_double_binom_cexp hψ (2 * m) m hm
  have hF2 := summable_double_binom_cexp hψ (2 * m) (m + 1) (Nat.succ_pos m)
  have hT1 := tsum_shifted_binom_cexp hψ (2 * m) m (m - 1) hm (by omega) (by omega)
  have hT2 := tsum_shifted_binom_cexp hψ (2 * m) (m + 1) m (Nat.succ_pos m) rfl (by omega)
  rw [hF1.prod.tsum_add hF2.prod, hT1.2, hT2.2, ← hT1.1.tsum_add hT2.1]
  congr 1 with k
  rw [show k + 1 + 2 * m - m = k + 1 + m by omega,
    show k + 1 + 2 * m - (m + 1) = k + m by omega]
  push_cast; ring

/-! ### Linear relations with Lambert series -/

private lemma tsum_poly_lambert_eq {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) (c : ℕ → ℂ) (e : ℕ → ℕ) :
    (∑' k : ℕ,
        (∑ i ∈ Finset.range N, c i * ((k + 1 : ℕ) : ℂ) ^ e i) * (q ^ (k + 1) / (1 - q ^ (k + 1)))) =
      ∑ i ∈ Finset.range N, c i * lambertSeries q (e i : ℂ) := by
  have hsum_i : ∀ i ∈ Finset.range N,
      Summable fun k : ℕ ↦ c i * (((k + 1 : ℕ) : ℂ) ^ e i * q ^ (k + 1) / (1 - q ^ (k + 1))) := by
    intro i _
    have hs := summable_lambertSeries_term hq (e i : ℂ)
    simp_rw [Complex.cpow_natCast] at hs
    exact hs.mul_left (c i)
  have hterm : ∀ k : ℕ,
      (∑ i ∈ Finset.range N, c i * ((k + 1 : ℕ) : ℂ) ^ e i) * (q ^ (k + 1) / (1 - q ^ (k + 1))) =
        ∑ i ∈ Finset.range N,
          c i * (((k + 1 : ℕ) : ℂ) ^ e i * q ^ (k + 1) / (1 - q ^ (k + 1))) := fun k ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum hsum_i]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [tsum_mul_left, lambertSeries_natCast]

/-- Decomposition of $S_{2m+2}(\phi)$ as a finite linear combination of odd-argument Lambert
series $\mathcal{L}_{e^{-\sigma\phi}}(2i+1)$ for $\mathrm{Re}(\phi) \neq 0$. -/
theorem hyperbolicSeries_eq_sum_lambertSeries (m : ℕ) {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    hyperbolicSeries m ϕ =
      (2 * ϕ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℂ) *
        ∑ i ∈ Finset.range (m + 1),
          (binomLinCoeffC m (2 * i + 1) : ℂ) *
            lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * ϕ)) (2 * i + 1) := by
  rw [hyperbolicSeries_eq_tsum_exp m hϕ]
  set q := Complex.exp (-(reSign ϕ : ℂ) * ϕ)
  have hqk : ∀ k : ℕ, Complex.exp (-(reSign ϕ : ℂ) * ((k + 1 : ℕ) : ℂ) * ϕ) = q ^ (k + 1) :=
    fun k ↦ by simp only [q, ← Complex.exp_nat_mul]; congr 1; ring
  have hchoose : ∀ k : ℕ, (((k + 1 + m).choose (2 * m + 1) : ℕ) : ℂ) =
      (((2 * m + 1).factorial : ℂ))⁻¹ *
        ∑ i ∈ Finset.range (m + 1),
          (binomLinCoeffC m (2 * i + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (2 * i + 1) := fun k ↦ by
    have h := eval_natCast_oddBinomPoly m (k + 1)
    rw [oddBinomPoly_eval_eq_sum] at h
    simpa using congrArg (algebraMap ℚ ℂ) h.symm
  have htsum :
      (∑' k : ℕ, (((k + 1 + m).choose (2 * m + 1) : ℕ) : ℂ) *
          Complex.exp (-(reSign ϕ : ℂ) * ((k + 1 : ℕ) : ℂ) * ϕ) /
          (1 - Complex.exp (-(reSign ϕ : ℂ) * ((k + 1 : ℕ) : ℂ) * ϕ))) =
        (((2 * m + 1).factorial : ℂ))⁻¹ *
          ∑ i ∈ Finset.range (m + 1),
            (binomLinCoeffC m (2 * i + 1) : ℂ) * lambertSeries q (2 * i + 1) := by
    simp_rw [hqk, hchoose, mul_div_assoc, mul_assoc]
    rw [tsum_mul_left, tsum_poly_lambert_eq (norm_exp_neg_reSign_mul_lt_one hϕ) (m + 1)
      (fun i ↦ (binomLinCoeffC m (2 * i + 1) : ℂ)) (fun i ↦ 2 * i + 1)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; rfl
  rw [htsum, div_eq_mul_inv]; ring

/-- Decomposition of $S_{2m+2}^{(\sinh,1)}(\phi)$ for $m \ge 1$ and $\mathrm{Re}(\phi) \neq 0$ as
a finite linear combination of even-argument Lambert series $\mathcal{L}_{e^{-\sigma\phi}}(2i)$. -/
theorem hyperbolicSinhSeries_one_eq_sum_lambertSeries {m : ℕ} (hm : 1 ≤ m) {ϕ : ℂ}
    (hϕ : ϕ.re ≠ 0) :
    hyperbolicSinhSeries m 1 ϕ =
      (2 * (reSign ϕ : ℂ) * ϕ) ^ (2 * m + 1) * ϕ / ((2 * m).factorial : ℂ) *
        ∑ i ∈ Finset.range (m + 1),
          (binomLinCoeffD m (2 * i) : ℂ) *
            lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * ϕ)) (2 * i) := by
  rw [hyperbolicSinhSeries_one_eq_tsum_exp hm hϕ]
  set q := Complex.exp (-(reSign ϕ : ℂ) * ϕ)
  have hqk : ∀ k : ℕ, Complex.exp (-(reSign ϕ : ℂ) * ((k + 1 : ℕ) : ℂ) * ϕ) = q ^ (k + 1) :=
    fun k ↦ by simp only [q, ← Complex.exp_nat_mul]; congr 1; ring
  have hchoose : ∀ k : ℕ, (((k + m).choose (2 * m) + (k + 1 + m).choose (2 * m) : ℕ) : ℂ) =
      (((2 * m).factorial : ℂ))⁻¹ *
        ∑ i ∈ Finset.range (m + 1),
          (binomLinCoeffD m (2 * i) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (2 * i) := fun k ↦ by
    have h := eval_natCast_evenBinomPoly hm (k + 1)
    rw [show k + 1 + m - 1 = k + m by omega, evenBinomPoly_eval_eq_sum] at h
    simpa using congrArg (algebraMap ℚ ℂ) h.symm
  have htsum :
      (∑' k : ℕ, (((k + m).choose (2 * m) + (k + 1 + m).choose (2 * m) : ℕ) : ℂ) *
          Complex.exp (-(reSign ϕ : ℂ) * ((k + 1 : ℕ) : ℂ) * ϕ) /
          (1 - Complex.exp (-(reSign ϕ : ℂ) * ((k + 1 : ℕ) : ℂ) * ϕ))) =
        (((2 * m).factorial : ℂ))⁻¹ *
          ∑ i ∈ Finset.range (m + 1),
            (binomLinCoeffD m (2 * i) : ℂ) * lambertSeries q (2 * i) := by
    simp_rw [hqk, hchoose, mul_div_assoc, mul_assoc]
    rw [tsum_mul_left, tsum_poly_lambert_eq (norm_exp_neg_reSign_mul_lt_one hϕ) (m + 1)
      (fun i ↦ (binomLinCoeffD m (2 * i) : ℂ)) (fun i ↦ 2 * i)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; rfl
  rw [htsum, div_eq_mul_inv]; ring

/-! ### Analyticity, origin values, and real-axis continuity -/

private lemma analyticAt_lambert_exp_neg (s : ℂ) {ϕ : ℂ} (hϕ : 0 < ϕ.re) :
    AnalyticAt ℂ (fun z ↦ lambertSeries (Complex.exp (-z)) s) ϕ := by
  have hexp_mem : Complex.exp (-ϕ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp, Complex.neg_re,
      Real.exp_lt_one_iff, neg_lt_zero]
    exact hϕ
  have h1 : AnalyticAt ℂ (fun w ↦ lambertSeries (Complex.exp w) s) (-ϕ) :=
    (analyticOnNhd_lambertSeries s _ hexp_mem).comp analyticAt_cexp
  exact h1.comp analyticAt_id.neg

/-- $S_{2m+2}(\phi)$ is complex analytic off the imaginary axis
$\{ \phi \in \mathbb{C} \mid \mathrm{Re}(\phi) \neq 0 \}$. -/
theorem analyticOnNhd_hyperbolicSeries (m : ℕ) :
    AnalyticOnNhd ℂ (hyperbolicSeries m) {ϕ : ℂ | ϕ.re ≠ 0} := by
  have hpos_open : IsOpen {ϕ : ℂ | 0 < ϕ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpos_anal : AnalyticOnNhd ℂ (hyperbolicSeries m) {ϕ : ℂ | 0 < ϕ.re} := by
    let F : ℂ → ℂ := fun ϕ ↦
      (2 * ϕ) ^ (2 * m + 2) * (((2 * m + 1).factorial : ℂ))⁻¹ *
        ∑ i ∈ Finset.range (m + 1),
          (binomLinCoeffC m (2 * i + 1) : ℂ) * lambertSeries (Complex.exp (-ϕ)) (2 * i + 1)
    have hF_anal : AnalyticOnNhd ℂ F {ϕ : ℂ | 0 < ϕ.re} := fun ϕ hϕ ↦
      (((analyticAt_const.mul analyticAt_id).pow (2 * m + 2)).mul analyticAt_const).mul
        (Finset.analyticAt_fun_sum _ fun i _ ↦
          analyticAt_const.mul (analyticAt_lambert_exp_neg (2 * i + 1) hϕ))
    refine (analyticOnNhd_congr hpos_open fun ϕ hϕ ↦ ?_).mp hF_anal
    simpa [F, reSign_of_re_pos hϕ, div_eq_mul_inv, neg_one_mul] using
      (hyperbolicSeries_eq_sum_lambertSeries m (ne_of_gt hϕ)).symm
  intro ϕ hϕ
  rcases hϕ.lt_or_gt with hlt | hgt
  · simpa [Function.comp_def] using
      (hpos_anal (-ϕ) (by simpa using neg_pos.mpr hlt)).comp analyticAt_id.neg
  · exact hpos_anal ϕ hgt

/-- For $m \ge 1$, $S_{2m+2}^{(\sinh,1)}(\phi)$ is complex analytic on
$\{ \phi \in \mathbb{C} \mid \mathrm{Re}(\phi) \neq 0 \}$. -/
theorem analyticOnNhd_hyperbolicSinhSeries_one {m : ℕ} (hm : 1 ≤ m) :
    AnalyticOnNhd ℂ (hyperbolicSinhSeries m 1) {ϕ : ℂ | ϕ.re ≠ 0} := by
  have hpos_open : IsOpen {ϕ : ℂ | 0 < ϕ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpos_anal : AnalyticOnNhd ℂ (hyperbolicSinhSeries m 1) {ϕ : ℂ | 0 < ϕ.re} := by
    let F : ℂ → ℂ := fun ϕ ↦
      ((2 * ϕ) ^ (2 * m + 1) * ϕ * (((2 * m).factorial : ℂ))⁻¹) *
        ∑ i ∈ Finset.range (m + 1),
          (binomLinCoeffD m (2 * i) : ℂ) * lambertSeries (Complex.exp (-ϕ)) (2 * i)
    have hF_anal : AnalyticOnNhd ℂ F {ϕ : ℂ | 0 < ϕ.re} := fun ϕ hϕ ↦
      ((((analyticAt_const.mul analyticAt_id).pow (2 * m + 1)).mul analyticAt_id).mul
        analyticAt_const).mul
        (Finset.analyticAt_fun_sum _ fun i _ ↦
          analyticAt_const.mul (analyticAt_lambert_exp_neg (2 * i) hϕ))
    refine (analyticOnNhd_congr hpos_open fun ϕ hϕ ↦ ?_).mp hF_anal
    simpa [F, reSign_of_re_pos hϕ, div_eq_mul_inv, one_mul, neg_one_mul] using
      (hyperbolicSinhSeries_one_eq_sum_lambertSeries hm (ne_of_gt hϕ)).symm
  intro ϕ hϕ
  rcases hϕ.lt_or_gt with hlt | hgt
  · refine (((hpos_anal (-ϕ) (by simpa using neg_pos.mpr hlt)).comp analyticAt_id.neg).neg).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hz := hyperbolicSinhSeries_neg m 1 z
    rw [pow_one, neg_one_mul] at hz
    simp only [Function.comp_apply, Pi.neg_apply, hz, neg_neg]
  · exact hpos_anal ϕ hgt

/-- For $\gamma < m + 1$, $S_{2m+2}^{(\gamma)}(\phi)$ is complex analytic on
$\{ \phi \in \mathbb{C} \mid \mathrm{Re}(\phi) \neq 0 \}$. -/
theorem analyticOnNhd_hyperbolicCoshSeries {m γ : ℕ} (hγ : γ < m + 1) :
    AnalyticOnNhd ℂ (hyperbolicCoshSeries m γ) {ϕ : ℂ | ϕ.re ≠ 0} := by
  have hopen : IsOpen {ϕ : ℂ | ϕ.re ≠ 0} := isOpen_ne.preimage Complex.continuous_re
  refine (analyticOnNhd_congr hopen fun ϕ hϕ ↦ (hyperbolicCoshSeries_eq_sum hγ hϕ).symm).mp ?_
  intro ϕ hϕ
  exact Finset.analyticAt_fun_sum _ fun l _ ↦
    ((analyticAt_const.mul (analyticAt_id.pow (2 * l))).mul
      (analyticOnNhd_hyperbolicSeries (m - l) ϕ hϕ))

/-- For $\gamma < m + 1$, $S_{2m+2}^{(\sinh,\gamma)}(\phi)$ is complex analytic on
$\{ \phi \in \mathbb{C} \mid \mathrm{Re}(\phi) \neq 0 \}$. -/
theorem analyticOnNhd_hyperbolicSinhSeries {m γ : ℕ} (hγ : γ < m + 1) :
    AnalyticOnNhd ℂ (hyperbolicSinhSeries m γ) {ϕ : ℂ | ϕ.re ≠ 0} := by
  have hopen : IsOpen {ϕ : ℂ | ϕ.re ≠ 0} := isOpen_ne.preimage Complex.continuous_re
  rcases Nat.even_or_odd' γ with ⟨p, rfl | rfl⟩
  · refine (analyticOnNhd_congr hopen fun ϕ hϕ ↦
      (hyperbolicSinhSeries_two_mul_eq_sum hγ hϕ).symm).mp fun ϕ hϕ ↦
      analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ ↦
        (analyticAt_const.mul (analyticAt_id.pow (4 * p - 2 * l))).mul
          (analyticOnNhd_hyperbolicSeries (m + l - 2 * p) ϕ hϕ))
  · refine (analyticOnNhd_congr hopen fun ϕ hϕ ↦
      (hyperbolicSinhSeries_two_mul_add_one_eq_sum hγ hϕ).symm).mp fun ϕ hϕ ↦
      analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ ↦
        (analyticAt_const.mul (analyticAt_id.pow (4 * p - 2 * l))).mul
          (analyticOnNhd_hyperbolicSinhSeries_one (by omega) ϕ hϕ))

/-- At $\phi = 0$, $S_{2m+2}^{(\gamma)}(0) = S_{2m+2}(0)$ for all $\gamma$. -/
@[simp]
lemma hyperbolicCoshSeries_apply_zero (m γ : ℕ) :
    hyperbolicCoshSeries m γ 0 = hyperbolicSeries m 0 := by
  simp [hyperbolicCoshSeries, hyperbolicSeries]

/-- At $\phi = 0$, $S_{2m+2}(0) = 2^{2m+2} \zeta(2m+2)$. -/
theorem hyperbolicSeries_zero_eq_zeta (m : ℕ) :
    hyperbolicSeries m 0 = 2 ^ (2 * m + 2) * riemannZeta (2 * m + 2) := by
  have hre : 1 < ((2 * (m : ℂ) + 2)).re := by
    rw [show ((2 * (m : ℂ) + 2)).re = (2 * m + 2 : ℝ) by simp]
    exact_mod_cast (show 1 < 2 * m + 2 by omega)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, hyperbolicSeries, ← tsum_mul_left]
  congr 1 with n
  simp only [↓reduceIte]
  rw [show (2 * (m : ℂ) + 2) = ((2 * m + 2 : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast,
    div_pow, div_eq_mul_one_div]
  push_cast; rfl

/-- Evaluation of $S_{2m+2}(0)$ in terms of the Bernoulli number $B_{2m+2}$. -/
theorem hyperbolicSeries_zero_eq_bernoulli (m : ℕ) :
    hyperbolicSeries m 0 =
      (-1 : ℂ) ^ m * 2 ^ (2 * m + 1) * (2 * (Real.pi : ℂ)) ^ (2 * m + 2) *
        (bernoulli (2 * m + 2) : ℂ) / ((2 * m + 2).factorial : ℂ) := by
  rw [hyperbolicSeries_zero_eq_zeta,
    show (2 * (m : ℂ) + 2) = (2 : ℂ) * ((m + 1 : ℕ) : ℂ) by push_cast; ring,
    riemannZeta_two_mul_nat (Nat.succ_ne_zero m),
    show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * m + 2 - 1 = 2 * m + 1 by omega,
    mul_pow 2 (Real.pi : ℂ), show (-1 : ℂ) ^ (m + 1 + 1) = (-1 : ℂ) ^ m by
      rw [pow_succ, pow_succ]; ring]
  ring

/-- For $\gamma \ge 1$, $S_{2m+2}^{(\sinh,\gamma)}(0) = 0$. -/
@[simp]
theorem hyperbolicSinhSeries_apply_zero_of_pos (m : ℕ) {γ : ℕ} (hγ : 1 ≤ γ) :
    hyperbolicSinhSeries m γ 0 = 0 := by
  simp [hyperbolicSinhSeries, zero_pow (by omega : γ ≠ 0)]

private noncomputable def realSincHyp (u : ℝ) : ℝ :=
  if u = 0 then 1 else u / Real.sinh u

private lemma continuous_realSincHyp : Continuous realSincHyp := by
  rw [continuous_iff_continuousAt]
  intro u₀
  by_cases hu₀ : u₀ = 0
  · subst hu₀
    rw [← continuousWithinAt_compl_self]
    have hderiv := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    simp only [zero_add, smul_eq_mul, inv_mul_eq_div, Real.sinh_zero, sub_zero,
      Real.cosh_zero] at hderiv
    have hinv := hderiv.inv₀ one_ne_zero
    rw [inv_one] at hinv
    have h0 : realSincHyp 0 = 1 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    rw [ContinuousWithinAt, h0]
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    simp [realSincHyp, hu0, inv_div]
  · have hcongr : realSincHyp =ᶠ[nhds u₀] fun u : ℝ ↦ u / Real.sinh u := by
      filter_upwards [eventually_ne_nhds hu₀] with u hu
      simp [realSincHyp, hu]
    exact ContinuousAt.congr
      (continuousAt_id.div Real.continuous_sinh.continuousAt (Real.sinh_ne_zero.mpr hu₀))
      hcongr.symm

private lemma abs_realSincHyp_le_one (u : ℝ) : |realSincHyp u| ≤ 1 := by
  by_cases hu : u = 0
  · simp [realSincHyp, hu]
  · simp only [realSincHyp, hu, ↓reduceIte, abs_div, Real.abs_sinh]
    exact (div_le_one (Real.sinh_pos_iff.mpr (abs_pos.mpr hu))).mpr
      (Real.self_le_sinh_iff.mpr (abs_nonneg u))

/-- Along the real axis, $x \mapsto S_{2m+2}(x)$ is continuous on all of $\mathbb{R}$. -/
theorem continuous_hyperbolicSeries_ofReal (m : ℕ) :
    Continuous fun x : ℝ ↦ hyperbolicSeries m (x : ℂ) := by
  let f : ℕ → ℝ → ℂ := fun n x ↦
    ((((2 / ((n + 1 : ℕ) : ℝ)) * realSincHyp (((n + 1 : ℕ) : ℝ) * x / 2)) ^ (2 * m + 2) : ℝ) : ℂ)
  have hf_eq : ∀ x : ℝ, hyperbolicSeries m (x : ℂ) = ∑' n : ℕ, f n x := by
    intro x; rw [hyperbolicSeries]; congr 1 with n
    by_cases hx : x = 0
    · subst hx; simp [f, realSincHyp]
    · have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      have hu : ((n + 1 : ℕ) : ℝ) * x / 2 ≠ 0 :=
        div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hx) two_ne_zero
      simp only [hx_c, ↓reduceIte, f, realSincHyp, hu]
      have hmul : (2 / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) * x / 2 /
          Real.sinh (((n + 1 : ℕ) : ℝ) * x / 2)) =
          x / Real.sinh (((n + 1 : ℕ) : ℝ) * x / 2) := by
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
      rw [hmul, csinh_ofReal_arg, Complex.ofReal_pow, Complex.ofReal_div, div_pow]
  simp_rw [hf_eq]
  have hmaj : Summable fun n : ℕ ↦ (2 / ((n + 1 : ℕ) : ℝ)) ^ (2 * m + 2) := by
    convert ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * m + 2))).mul_left
      ((2 : ℝ) ^ (2 * m + 2)) with n
    rw [div_pow, div_eq_mul_one_div]
  refine continuous_tsum (fun n ↦ ?_) hmaj (fun n x ↦ ?_)
  · refine Complex.continuous_ofReal.comp (Continuous.pow ?_ _)
    exact continuous_const.mul
      (continuous_realSincHyp.comp ((continuous_const.mul continuous_id).div_const 2))
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / ((n + 1 : ℕ) : ℝ)), mul_pow]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_realSincHyp_le_one _) _) (by positivity)).trans_eq
      (by simp)

private lemma abs_sincHyp_pow_mul_sinh_two_le {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    |realSincHyp u ^ (2 * m + 2) * Real.sinh (2 * u)| ≤
      max (Real.sinh 2) (2 * 4 ^ (2 * m + 1) * ((2 * m + 2).factorial : ℝ)) := by
  by_cases hu1 : |u| ≤ 1
  · apply le_trans _ (le_max_left _ _)
    rw [abs_mul, abs_pow, Real.abs_sinh]
    have hs1 : |realSincHyp u| ^ (2 * m + 2) ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (abs_realSincHyp_le_one u)
    have hs2 : Real.sinh |2 * u| ≤ Real.sinh 2 := by
      rw [Real.sinh_le_sinh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    exact (mul_le_mul hs1 hs2 (Real.sinh_nonneg_iff.mpr (abs_nonneg _)) zero_le_one).trans_eq
      (one_mul _)
  · apply le_trans _ (le_max_right _ _)
    push Not at hu1
    have hu_ne : u ≠ 0 := fun h ↦ by norm_num [h] at hu1
    set v := |u|
    have hv_pos : 0 < v := by linarith
    have hs_pos : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv_pos
    have hcosh_abs : Real.cosh u = Real.cosh v := by
      rcases le_total 0 u with hu | hu <;> simp [v, abs_of_nonneg, abs_of_nonpos, *]
    rw [abs_mul, abs_pow, realSincHyp, ite_eq_right_iff.mpr fun h ↦ (hu_ne h).elim, abs_div,
      Real.abs_sinh, Real.sinh_two_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.abs_sinh, abs_of_pos (Real.cosh_pos u), hcosh_abs, div_pow]
    have hcancel :
        v ^ (2 * m + 2) / Real.sinh v ^ (2 * m + 2) * (2 * Real.sinh v * Real.cosh v) =
          2 * v ^ (2 * m + 2) * Real.cosh v / Real.sinh v ^ (2 * m + 1) := by
      rw [pow_succ (Real.sinh v) (2 * m + 1)]; field_simp [hs_pos.ne']
    rw [hcancel]
    have hexp_ge_two : 2 ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    have hsinh_ge : Real.exp v / 4 ≤ Real.sinh v := by
      rw [Real.sinh_eq]
      linarith [Real.exp_le_one_iff.mpr (by linarith : -v ≤ 0)]
    have hcosh_le : Real.cosh v ≤ Real.exp v := by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -v ≤ v)]
    have hv_pow : v ^ (2 * m + 2) ≤ ((2 * m + 2).factorial : ℝ) * Real.exp v := by
      have hfac := Real.pow_div_factorial_le_exp (x := v) hv_pos.le (2 * m + 2)
      rwa [div_le_iff₀ (by positivity), mul_comm (Real.exp v)] at hfac
    have hexp_pow_le : Real.exp v * Real.exp v ≤ (Real.exp v) ^ (2 * m + 1) := by
      rw [← sq]; exact pow_le_pow_right₀ (by linarith) (by omega)
    calc
      2 * v ^ (2 * m + 2) * Real.cosh v / Real.sinh v ^ (2 * m + 1)
          ≤ 2 * (((2 * m + 2).factorial : ℝ) * Real.exp v) * Real.exp v /
              (Real.exp v / 4) ^ (2 * m + 1) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (mul_le_mul_of_nonneg_left hv_pow (by norm_num)) hcosh_le
            (Real.cosh_pos v).le (by positivity))
          (by positivity) (pow_le_pow_left₀ (by positivity) hsinh_ge _)
      _ = 2 * 4 ^ (2 * m + 1) * ((2 * m + 2).factorial : ℝ) *
            ((Real.exp v * Real.exp v) / (Real.exp v) ^ (2 * m + 1)) := by
        rw [div_pow]; field_simp [(Real.exp_pos v).ne']
      _ ≤ 2 * 4 ^ (2 * m + 1) * ((2 * m + 2).factorial : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hexp_pow_le) (by positivity)
      _ = 2 * 4 ^ (2 * m + 1) * ((2 * m + 2).factorial : ℝ) := mul_one _

/-- For $m \ge 1$, $x \mapsto S_{2m+2}^{(\sinh,1)}(x)$ is continuous on all of $\mathbb{R}$. -/
theorem continuous_hyperbolicSinhSeries_one_ofReal {m : ℕ} (hm : 1 ≤ m) :
    Continuous fun x : ℝ ↦ hyperbolicSinhSeries m 1 (x : ℂ) := by
  let C : ℝ := max (Real.sinh 2) (2 * 4 ^ (2 * m + 1) * ((2 * m + 2).factorial : ℝ))
  let f : ℕ → ℝ → ℂ := fun n x ↦
    ((((2 / ((n + 1 : ℕ) : ℝ)) ^ (2 * m + 2) *
      (realSincHyp (((n + 1 : ℕ) : ℝ) * x / 2) ^ (2 * m + 2) *
        Real.sinh (((n + 1 : ℕ) : ℝ) * x))) : ℝ) : ℂ)
  have hf_eq : ∀ x : ℝ, hyperbolicSinhSeries m 1 (x : ℂ) = ∑' n : ℕ, f n x := by
    intro x; rw [hyperbolicSinhSeries]; congr 1 with n
    by_cases hx : x = 0
    · subst hx; simp [f]
    · have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      have hu : ((n + 1 : ℕ) : ℝ) * x / 2 ≠ 0 :=
        div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hx) two_ne_zero
      simp only [hx_c, ↓reduceIte, pow_one, f, realSincHyp, hu]
      have hmul :
          (2 / ((n + 1 : ℕ) : ℝ)) ^ (2 * m + 2) *
            ((((n + 1 : ℕ) : ℝ) * x / 2 / Real.sinh (((n + 1 : ℕ) : ℝ) * x / 2)) ^ (2 * m + 2) *
              Real.sinh (((n + 1 : ℕ) : ℝ) * x)) =
          x ^ (2 * m + 2) / Real.sinh (((n + 1 : ℕ) : ℝ) * x / 2) ^ (2 * m + 2) *
            Real.sinh (((n + 1 : ℕ) : ℝ) * x) := by
        rw [← mul_assoc, ← mul_pow, ← div_pow]
        congr 2; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
      rw [hmul, csinh_ofReal_arg, csinh_ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_pow]
  simp_rw [hf_eq]
  have hmaj : Summable fun n : ℕ ↦ (2 / ((n + 1 : ℕ) : ℝ)) ^ (2 * m + 2) * C := by
    have hs : Summable fun n : ℕ ↦ (2 / ((n + 1 : ℕ) : ℝ)) ^ (2 * m + 2) := by
      convert ((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * m + 2))).mul_left
        ((2 : ℝ) ^ (2 * m + 2)) with n
      rw [div_pow, div_eq_mul_one_div]
    exact hs.mul_right C
  refine continuous_tsum (fun n ↦ ?_) hmaj (fun n x ↦ ?_)
  · refine Complex.continuous_ofReal.comp (continuous_const.mul (Continuous.mul ?_ ?_))
    · exact (continuous_realSincHyp.comp ((continuous_const.mul continuous_id).div_const 2)).pow _
    · exact Real.continuous_sinh.comp (continuous_const.mul continuous_id)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / ((n + 1 : ℕ) : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set u := ((n + 1 : ℕ) : ℝ) * x / 2
    rw [show ((n + 1 : ℕ) : ℝ) * x = 2 * u by simp [u]; ring]
    exact abs_sincHyp_pow_mul_sinh_two_le hm u

/-- For $\gamma < m + 1$, $x \mapsto S_{2m+2}^{(\gamma)}(x)$ is continuous on all of
$\mathbb{R}$. -/
theorem continuous_hyperbolicCoshSeries_ofReal {m γ : ℕ} (hγ : γ < m + 1) :
    Continuous fun x : ℝ ↦ hyperbolicCoshSeries m γ (x : ℂ) := by
  have heq : ∀ x : ℝ,
      hyperbolicCoshSeries m γ (x : ℂ) =
        ∑ l ∈ Finset.range (γ + 1),
          (γ.choose l : ℂ) * 2 ^ l * (x : ℂ) ^ (2 * l) * hyperbolicSeries (m - l) (x : ℂ) := by
    intro x; by_cases hx : x = 0
    · subst hx
      rw [Complex.ofReal_zero, hyperbolicCoshSeries_apply_zero, Finset.sum_eq_single 0]
      · simp
      · intro l _ hl0; simp [zero_pow (by omega : 2 * l ≠ 0)]
      · simp
    · exact hyperbolicCoshSeries_eq_sum hγ (by simpa using hx)
  simp_rw [heq]
  exact continuous_finsetSum _ fun l _ ↦
    (continuous_const.mul (Complex.continuous_ofReal.pow (2 * l))).mul
      (continuous_hyperbolicSeries_ofReal (m - l))

/-- For $\gamma < m + 1$, $x \mapsto S_{2m+2}^{(\sinh,\gamma)}(x)$ is continuous on all of
$\mathbb{R}$. -/
theorem continuous_hyperbolicSinhSeries_ofReal {m γ : ℕ} (hγ : γ < m + 1) :
    Continuous fun x : ℝ ↦ hyperbolicSinhSeries m γ (x : ℂ) := by
  rcases Nat.even_or_odd' γ with ⟨p, rfl | rfl⟩
  · have heq : ∀ x : ℝ,
        hyperbolicSinhSeries m (2 * p) (x : ℂ) =
          4 ^ p * ∑ l ∈ Finset.range (p + 1),
            (p.choose l : ℂ) * (x : ℂ) ^ (4 * p - 2 * l) *
              hyperbolicSeries (m + l - 2 * p) (x : ℂ) := by
      intro x; by_cases hx : x = 0
      · subst hx
        rcases eq_or_ne p 0 with rfl | hp0
        · simp
        · rw [Complex.ofReal_zero, hyperbolicSinhSeries_apply_zero_of_pos m (by omega),
            Finset.sum_eq_zero, mul_zero]
          intro l hl
          have hl_le : l ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          simp [zero_pow (by omega : 4 * p - 2 * l ≠ 0)]
      · exact hyperbolicSinhSeries_two_mul_eq_sum hγ (by simpa using hx)
    simp_rw [heq]
    exact continuous_const.mul (continuous_finsetSum _ fun l _ ↦
      (continuous_const.mul (Complex.continuous_ofReal.pow (4 * p - 2 * l))).mul
        (continuous_hyperbolicSeries_ofReal (m + l - 2 * p)))
  · have heq : ∀ x : ℝ,
        hyperbolicSinhSeries m (2 * p + 1) (x : ℂ) =
          4 ^ p * ∑ l ∈ Finset.range (p + 1),
            (p.choose l : ℂ) * (x : ℂ) ^ (4 * p - 2 * l) *
              hyperbolicSinhSeries (m + l - 2 * p) 1 (x : ℂ) := by
      intro x; by_cases hx : x = 0
      · subst hx; simp [hyperbolicSinhSeries_apply_zero_of_pos]
      · exact hyperbolicSinhSeries_two_mul_add_one_eq_sum hγ (by simpa using hx)
    simp_rw [heq]
    exact continuous_const.mul (continuous_finsetSum _ fun l _ ↦
      (continuous_const.mul (Complex.continuous_ofReal.pow (4 * p - 2 * l))).mul
        (continuous_hyperbolicSinhSeries_one_ofReal (by omega)))

end Papers.arxiv_2102_08676
