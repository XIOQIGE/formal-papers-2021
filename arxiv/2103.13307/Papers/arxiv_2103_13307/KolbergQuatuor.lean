module

/- Source paper attribution (adapted work):
   Adapted from: Labib Haddad, "Des critères de transcendance inspirés par un texte de
   Kolberg daté de 1962", arXiv:2103.13307 (v1), https://arxiv.org/abs/2103.13307.
   Copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2103_13307.TreeSeries

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Kolberg's Quatuor ($y \ne 0$): Analyticity and Differential Equations

This module formalizes under standard Lean axioms the series definitions, ratio-test convergence,
complex analyticity, pole divergence at $y = 0$, differential relations `(3k)` & `(1k)`, and
$k = 1$ closed forms from `L'exemple princeps. Le quatuor de Kolberg` and `Le quatuor de Kolberg`
($y \ne 0$) in Labib Haddad, *"Des critères de transcendance inspirés par un texte de Kolberg daté
de 1962"* (`arXiv:2103.13307v1`, lines 403–415 and 492–530):

1. **Kolberg's power series and quatuor functions**: $T_k(x, y) = \sum_{n=0}^{\infty}
   (y + n)^{n-k} x^n / n!$ over $\mathbb{C}$ and $\mathbb{R}$, $K_k(x, y) = x^y T_k(x, y)$,
   $G_k(t, y) = T_k(t e^{-t}, y)$, $F_k(t, y) = K_k(t e^{-t}, y)$, and $T_k(0, y) = y^{-k}$.
2. **Ratio test, convergence radius $e^{-1}$, and summability**: $u_{n+1}/u_n \to e$ over
   $\mathbb{C}$ and $\mathbb{R}$, exact radius of convergence $e^{-1}$, and absolute summability
   on $|x| < e^{-1}$.
3. **Analyticity in $x$ and $y$, pole at $y = 0$, `(3k)` & `(1k)`, and $k = 1$**: analyticity in
   $x$ on $B(0, e^{-1})$ and in $y$ away from $\{0, -1, \dots, -(k - 1)\}$, pole divergence
   $\|T_k(x, y)\| \to \infty$ as $y \to 0$ for $k \ge 1$, `(3k)` and `(1k)`, and
   $T_1(t e^{-t}, y) = e^{yt} / y$, $G_1(t, y) = e^{yt} / y$, $F_1(t, y) = t^y / y$.

## Main declarations

* `kolbergTComplex`, `kolbergT`, `kolbergK`, `kolbergG`, `kolbergF`, `kolbergTComplex_def`,
  `kolbergT_def`, `kolbergK_def`, `kolbergG_def`, `kolbergF_def`, `kolbergTComplex_ofReal`,
  `kolbergTComplex_zero`, `kolbergT_zero`: series definitions and basic evaluations.
* `tendsto_kolbergCoeff_ratio_complex`, `tendsto_kolbergCoeff_ratio`, `kolbergSeries_radius`,
  `summable_norm_kolbergTerm_complex`, `summable_kolbergTerm_complex`,
  `summable_abs_kolbergTerm`, `summable_kolbergTerm`: ratio test, radius $e^{-1}$, and summability.
* `analyticOnNhd_kolbergTComplex_x`, `analyticOnNhd_kolbergTComplex_y`,
  `tendsto_norm_kolbergTComplex_atTop_zero`, `mul_deriv_kolbergTComplex_succ_add`,
  `hasDerivAt_kolbergT_real`, `mul_deriv_kolbergT_succ_add`, `mul_deriv_kolbergK_succ`,
  `div_mul_deriv_kolbergTComplex_comp`, `eq_of_continuousAt_of_forall_add_nat_ne_zero`,
  `kolbergF_eq_of_kolbergTComplex`, `kolbergTComplex_one_comp`, `kolbergG_one`, `kolbergF_one`,
  `not_differentiableWithinAt_kolbergK_one_half_zero`: analyticity, pole at $y = 0$, differential
  relations `(3k)` & `(1k)`, $k = 1$ closed forms, and boundary non-differentiability at $y = 1/2$.

## Source correspondence

* `main.tex` (`arXiv:2103.13307v1`):
  - `L'exemple princeps. Le quatuor de Kolberg` (lines 403–415): `kolbergTComplex`, `kolbergT`,
    `kolbergK`, `tendsto_kolbergCoeff_ratio_complex`, `tendsto_kolbergCoeff_ratio`,
    `kolbergSeries_radius`.
  - `Le quatuor de Kolberg` — $y \ne 0$ (lines 492–530): `kolbergTComplex_zero`, `kolbergT_zero`,
    `analyticOnNhd_kolbergTComplex_x`, `analyticOnNhd_kolbergTComplex_y`,
    `tendsto_norm_kolbergTComplex_atTop_zero`, `mul_deriv_kolbergTComplex_succ_add`,
    `mul_deriv_kolbergT_succ_add`, `mul_deriv_kolbergK_succ`, `kolbergTComplex_one_comp`,
    `kolbergG_one`, `kolbergF_one`.

## Formalization notes

* **Boundary non-differentiability of $K_k$ at $x = 0$ for non-integer $y > 0$**
  (`main.tex`, line 389): even for Kolberg's analytic quatuor,
  `kolbergK 1 · (1 / 2)` is not right-differentiable at $x = 0$
  (`not_differentiableWithinAt_kolbergK_one_half_zero`).
-/

public section

namespace Papers.arxiv_2103_13307

open Filter
open scoped Topology

/-! ### 1. Series definitions and basic evaluations -/

section Definitions

/-- Kolberg's complex power series $T_k(x, y) = \sum_{n=0}^{\infty} (y + n)^{n-k} x^n / n!$. -/
noncomputable def kolbergTComplex (k : ℤ) (x y : ℂ) : ℂ :=
  ∑' n : ℕ, (y + (n : ℂ)) ^ ((n : ℤ) - k) * x ^ n / (n.factorial : ℂ)

/-- Explicit series expansion of `kolbergTComplex`. -/
theorem kolbergTComplex_def (k : ℤ) (x y : ℂ) :
    kolbergTComplex k x y =
      ∑' n : ℕ, (y + (n : ℂ)) ^ ((n : ℤ) - k) * x ^ n / (n.factorial : ℂ) := by
  rfl

/-- Kolberg's real power series $T_k(x, y) = \sum_{n=0}^{\infty} (y + n)^{n-k} x^n / n!$. -/
noncomputable def kolbergT (k : ℤ) (x y : ℝ) : ℝ :=
  ∑' n : ℕ, (y + (n : ℝ)) ^ ((n : ℤ) - k) * x ^ n / (n.factorial : ℝ)

/-- Explicit series expansion of `kolbergT`. -/
theorem kolbergT_def (k : ℤ) (x y : ℝ) :
    kolbergT k x y = ∑' n : ℕ, (y + (n : ℝ)) ^ ((n : ℤ) - k) * x ^ n / (n.factorial : ℝ) := by
  rfl

/-- Kolberg's $K$-sequence $K_k(x, y) = f_k(x, y) = x^y T_k(x, y)$. -/
noncomputable def kolbergK (k : ℤ) (x y : ℝ) : ℝ :=
  x ^ y * kolbergT k x y

/-- Explicit formula for `kolbergK`. -/
theorem kolbergK_def (k : ℤ) (x y : ℝ) : kolbergK k x y = x ^ y * kolbergT k x y := by rfl

/-- Kolberg's associated $G$-sequence $G_k(t, y) = T_k(t e^{-t}, y)$. -/
noncomputable def kolbergG (k : ℤ) (t y : ℝ) : ℝ :=
  kolbergT k (t * Real.exp (-t)) y

/-- Explicit formula for `kolbergG`. -/
theorem kolbergG_def (k : ℤ) (t y : ℝ) : kolbergG k t y = kolbergT k (t * Real.exp (-t)) y := by
  rfl

/-- Kolberg's associated $F$-sequence $F_k(t, y) = K_k(t e^{-t}, y)$. -/
noncomputable def kolbergF (k : ℤ) (t y : ℝ) : ℝ :=
  kolbergK k (t * Real.exp (-t)) y

/-- Explicit formula for `kolbergF`. -/
theorem kolbergF_def (k : ℤ) (t y : ℝ) : kolbergF k t y = kolbergK k (t * Real.exp (-t)) y := by
  rfl

/-- Compatibility of `kolbergTComplex` and `kolbergT` along $\mathbb{R} \to \mathbb{C}$. -/
theorem kolbergTComplex_ofReal (k : ℤ) (x y : ℝ) :
    kolbergTComplex k (x : ℂ) (y : ℂ) = (kolbergT k x y : ℂ) := by
  rw [kolbergTComplex_def, kolbergT_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

/-- Evaluation at $x = 0$: $T_k(0, y) = y^{-k}$ over $\mathbb{C}$ (for $k \ge 1$ the pole at
$y = 0$ is established in `tendsto_norm_kolbergTComplex_atTop_zero`). -/
@[simp]
theorem kolbergTComplex_zero (k : ℤ) (y : ℂ) : kolbergTComplex k 0 y = y ^ (-k) := by
  rw [kolbergTComplex_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Evaluation at $x = 0$: $T_k(0, y) = y^{-k}$ over $\mathbb{R}$. -/
@[simp]
theorem kolbergT_zero (k : ℤ) (y : ℝ) : kolbergT k 0 y = y ^ (-k) := by
  apply Complex.ofReal_injective
  rw [← kolbergTComplex_ofReal]
  simp

end Definitions

/-! ### 2. Ratio test, radius of convergence $e^{-1}$, and summability -/

section Convergence

/-- **Complex ratio test for Kolberg's series**: for every $k \in \mathbb{Z}$ and
$y \in \mathbb{C}$, the ratio $u_{n+1} / u_n$ of $u_n = (y + n)^{n-k} / n!$ converges to $e$. -/
theorem tendsto_kolbergCoeff_ratio_complex (k : ℤ) (y : ℂ) :
    Tendsto
      (fun n : ℕ ↦
        ((y + ((n + 1 : ℕ) : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - k) / ((n + 1).factorial : ℂ)) /
          ((y + (n : ℂ)) ^ ((n : ℤ) - k) / (n.factorial : ℂ)))
      atTop (𝓝 (Complex.exp 1)) := by
  have hyn : ∀ᶠ n : ℕ in atTop, y + (n : ℂ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (Nat.ceil ‖y‖)] with n hn h0
    have hnorm : (n : ℝ) = ‖y‖ := by
      simpa [Complex.norm_natCast] using congrArg norm (eq_neg_of_add_eq_zero_right h0)
    linarith [lt_of_le_of_lt (Nat.le_ceil ‖y‖) (Nat.cast_lt.mpr hn)]
  have hyn1 : ∀ᶠ n : ℕ in atTop, y + ((n + 1 : ℕ) : ℂ) ≠ 0 :=
    (tendsto_add_atTop_nat 1).eventually hyn
  have hinv_nat : Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
      ((Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).congr fun n ↦ rfl
    exact h0.congr fun n ↦ by simp
  have hden : Tendsto (fun n : ℕ ↦ y * ((n : ℂ))⁻¹ + 1) atTop (𝓝 1) := by
    simpa using (hinv_nat.const_mul y).add tendsto_const_nhds
  have hw0 : Tendsto (fun n : ℕ ↦ (y + (n : ℂ))⁻¹) atTop (𝓝 0) := by
    have hq : Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹ / (y * ((n : ℂ))⁻¹ + 1)) atTop (𝓝 0) := by
      simpa [Pi.div_def] using hinv_nat.div hden one_ne_zero
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), hyn] with n hn hne
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0, hne]
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℂ) + y / ((n + 1 : ℕ) : ℂ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.add ((hinv_nat.comp (tendsto_add_atTop_nat 1)).const_mul y)
  have hlin : Tendsto (fun n : ℕ ↦ ((n : ℂ) - (k : ℂ)) / (y + (n : ℂ))) atTop (𝓝 1) := by
    have hnum : Tendsto (fun n : ℕ ↦ (1 : ℂ) - (k : ℂ) * ((n : ℂ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hinv_nat.const_mul (k : ℂ))
    have hq : Tendsto
        (fun n : ℕ ↦ ((1 : ℂ) - (k : ℂ) * ((n : ℂ))⁻¹) / (y * ((n : ℂ))⁻¹ + 1))
        atTop (𝓝 1) := by
      simpa [Pi.div_def] using hnum.div hden one_ne_zero
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), hyn] with n hn hne
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0, hne]
  have hlog : Tendsto (fun n : ℕ ↦ Complex.log (1 + (y + (n : ℂ))⁻¹) / (y + (n : ℂ))⁻¹)
      atTop (𝓝 1) := by
    have hd : HasDerivAt (fun z : ℂ ↦ Complex.log (1 + z)) 1 0 := by
      have hslit : (1 + (0 : ℂ)) ∈ Complex.slitPlane := Or.inl (by simp)
      simpa using (Complex.hasDerivAt_log hslit).comp_const_add 1 0
    have hw_ne : ∀ᶠ n : ℕ in atTop, (y + (n : ℂ))⁻¹ ≠ 0 := hyn.mono fun _ h ↦ inv_ne_zero h
    refine (hd.tendsto_slope_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw0 hw_ne)).congr' ?_
    filter_upwards [hw_ne] with n _; simp [div_eq_inv_mul]
  have hexp_arg : Tendsto (fun n : ℕ ↦ ((n : ℂ) - (k : ℂ)) * Complex.log (1 + (y + (n : ℂ))⁻¹))
      atTop (𝓝 1) := by
    have hp : Tendsto (fun n : ℕ ↦ (((n : ℂ) - (k : ℂ)) / (y + (n : ℂ))) *
        (Complex.log (1 + (y + (n : ℂ))⁻¹) / (y + (n : ℂ))⁻¹)) atTop (𝓝 1) := by
      simpa using hlin.mul hlog
    refine hp.congr' ?_
    filter_upwards [hyn] with n hne; field_simp [hne]
  have h2 : Tendsto (fun n : ℕ ↦ (1 + (y + (n : ℂ))⁻¹) ^ ((n : ℤ) - k))
      atTop (𝓝 (Complex.exp 1)) := by
    refine ((Complex.continuous_exp.tendsto 1).comp hexp_arg).congr' ?_
    filter_upwards [hyn, hyn1] with n hne hne1
    have h1w : 1 + (y + (n : ℂ))⁻¹ = (y + ((n + 1 : ℕ) : ℂ)) / (y + (n : ℂ)) := by
      push_cast; field_simp [hne]; ring
    dsimp only [Function.comp_apply]
    rw [show ((n : ℂ) - (k : ℂ)) = (((n : ℤ) - k : ℤ) : ℂ) by push_cast; rfl,
      Complex.exp_int_mul, Complex.exp_log (h1w ▸ div_ne_zero hne1 hne)]
  have hprod : Tendsto (fun n : ℕ ↦ ((1 : ℂ) + y / ((n + 1 : ℕ) : ℂ)) *
      (1 + (y + (n : ℂ))⁻¹) ^ ((n : ℤ) - k)) atTop (𝓝 (Complex.exp 1)) := by
    simpa using h1.mul h2
  refine hprod.congr' ?_
  filter_upwards [hyn, hyn1] with n hne hne1
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [show ((n + 1 : ℕ) : ℤ) - k = ((n : ℤ) - k) + 1 by omega, zpow_add_one₀ hne1,
    Nat.factorial_succ, Nat.cast_mul,
    show 1 + (y + (n : ℂ))⁻¹ = (y + ((n + 1 : ℕ) : ℂ)) / (y + (n : ℂ)) by
      push_cast; field_simp [hne]; ring, div_zpow]
  field_simp [hfac, hn1, zpow_ne_zero _ hne]
  push_cast
  ring

/-- **Real ratio test for Kolberg's series**: $u_{n+1} / u_n \to e$ for every $k \in \mathbb{Z}$
and $y \in \mathbb{R}$. -/
theorem tendsto_kolbergCoeff_ratio (k : ℤ) (y : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        ((y + ((n + 1 : ℕ) : ℝ)) ^ (((n + 1 : ℕ) : ℤ) - k) / ((n + 1).factorial : ℝ)) /
          ((y + (n : ℝ)) ^ ((n : ℤ) - k) / (n.factorial : ℝ)))
      atTop (𝓝 (Real.exp 1)) := by
  have hC := (Complex.continuous_re.tendsto (Complex.exp 1)).comp
    (tendsto_kolbergCoeff_ratio_complex k (y : ℂ))
  have hexp : (Complex.exp 1).re = Real.exp 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hexp] at hC
  refine hC.congr fun n ↦ ?_
  have hcast :
      ((((y + ((n + 1 : ℕ) : ℝ)) ^ (((n + 1 : ℕ) : ℤ) - k) / ((n + 1).factorial : ℝ)) /
          ((y + (n : ℝ)) ^ ((n : ℤ) - k) / (n.factorial : ℝ)) : ℝ) : ℂ) =
        (((y : ℂ) + ((n + 1 : ℕ) : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - k) / ((n + 1).factorial : ℂ)) /
          (((y : ℂ) + (n : ℂ)) ^ ((n : ℤ) - k) / (n.factorial : ℂ)) := by
    push_cast; rfl
  rw [Function.comp_apply, ← hcast, Complex.ofReal_re]

/-- **Radius of convergence of Kolberg's series**: for every $k \in \mathbb{Z}$ and
$y \in \mathbb{C}$, the power series $\sum_{n=0}^{\infty} (y + n)^{n-k} x^n / n!$ has exact
radius $e^{-1}$. -/
theorem kolbergSeries_radius (k : ℤ) (y : ℂ) :
    (FormalMultilinearSeries.ofScalars ℂ
      (fun n : ℕ ↦ (y + (n : ℂ)) ^ ((n : ℤ) - k) / (n.factorial : ℂ))).radius =
      ENNReal.ofReal (Real.exp 1)⁻¹ := by
  let r : NNReal := ⟨Real.exp 1, (Real.exp_pos 1).le⟩
  have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp (show (r : ℝ) ≠ 0 from (Real.exp_pos 1).ne')
  have hnorm : Tendsto
      (fun n : ℕ ↦
        ‖(y + ((n + 1 : ℕ) : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - k) / ((n + 1).factorial : ℂ)‖ /
          ‖(y + (n : ℂ)) ^ ((n : ℤ) - k) / (n.factorial : ℂ)‖)
      atTop (𝓝 (r : ℝ)) := by
    have h1 := (tendsto_kolbergCoeff_ratio_complex k y).norm
    have hexp : ‖Complex.exp 1‖ = (r : ℝ) := by
      change ‖Complex.exp 1‖ = Real.exp 1
      simp [Complex.norm_exp]
    rw [hexp] at h1
    simpa only [norm_div] using h1
  rw [FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto ℂ _ hr_ne hnorm,
    ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (Real.exp_pos 1).le)]
  congr 1

/-- Norm summability of Kolberg's complex series for $0 \le r < e^{-1}$. -/
theorem summable_norm_kolbergTerm_complex (k : ℤ) (y : ℂ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦ ‖(y + (n : ℂ)) ^ ((n : ℤ) - k)‖ * r ^ n / (n.factorial : ℝ)) := by
  let p := FormalMultilinearSeries.ofScalars ℂ
    (fun n : ℕ ↦ (y + (n : ℂ)) ^ ((n : ℤ) - k) / (n.factorial : ℂ))
  let r_nn : NNReal := ⟨r, hr0⟩
  have hr_lt : (r_nn : ENNReal) < p.radius := by
    rw [kolbergSeries_radius, ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (Real.exp_pos 1).le)]
    exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hr)
  refine (p.summable_norm_mul_pow hr_lt).congr fun n ↦ ?_
  simp only [p, FormalMultilinearSeries.ofScalars_norm, norm_div, Complex.norm_natCast]
  change ‖(y + (n : ℂ)) ^ ((n : ℤ) - k)‖ * (n.factorial : ℝ)⁻¹ * r ^ n = _
  ring

/-- Summability of Kolberg's complex series for $\|x\| < e^{-1}$. -/
theorem summable_kolbergTerm_complex (k : ℤ) {x : ℂ} (y : ℂ) (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦ (y + (n : ℂ)) ^ ((n : ℤ) - k) * x ^ n / (n.factorial : ℂ)) :=
  Summable.of_norm <| (summable_norm_kolbergTerm_complex k y (norm_nonneg x) hx).congr fun n ↦ by
    simp

/-- Absolute summability of Kolberg's real series for $0 \le r < e^{-1}$. -/
theorem summable_abs_kolbergTerm (k : ℤ) (y : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦ |(y + (n : ℝ)) ^ ((n : ℤ) - k)| * r ^ n / (n.factorial : ℝ)) :=
  (summable_norm_kolbergTerm_complex k (y : ℂ) hr0 hr).congr fun n ↦ by
    have h :
        ((y : ℂ) + (n : ℂ)) ^ ((n : ℤ) - k) = (((y + (n : ℝ)) ^ ((n : ℤ) - k) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs]

/-- Summability of Kolberg's real series for $|x| < e^{-1}$. -/
theorem summable_kolbergTerm (k : ℤ) {x : ℝ} (y : ℝ) (hx : |x| < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦ (y + (n : ℝ)) ^ ((n : ℤ) - k) * x ^ n / (n.factorial : ℝ)) :=
  Summable.of_norm <| (summable_abs_kolbergTerm k y (abs_nonneg x) hx).congr fun n ↦ by
    simp [Real.norm_eq_abs]

end Convergence

/-! ### 3. Analyticity, pole at $y = 0$, differential relations `(3k)` & `(1k)`, and $k = 1$ -/

section AnalyticityAndDiff

/-- Analyticity of $x \mapsto T_k(x, y)$ on the open disk $B(0, e^{-1})$. -/
theorem analyticOnNhd_kolbergTComplex_x (k : ℤ) (y : ℂ) :
    AnalyticOnNhd ℂ (fun x : ℂ ↦ kolbergTComplex k x y) (Metric.ball 0 (Real.exp 1)⁻¹) := by
  let c : ℕ → ℂ := fun n ↦ (y + (n : ℂ)) ^ ((n : ℤ) - k) / (n.factorial : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hsub : Metric.ball (0 : ℂ) (Real.exp 1)⁻¹ ⊆ Metric.eball (0 : ℂ) p.radius := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, kolbergSeries_radius,
      ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (Real.exp_pos 1).le)]
    exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hz)
  have heq : p.sum = fun x : ℂ ↦ kolbergTComplex k x y := by
    ext x; change FormalMultilinearSeries.ofScalarsSum c x = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq, kolbergTComplex_def]
    exact tsum_congr fun n ↦ by simp only [c, smul_eq_mul]; ring
  exact heq ▸ p.analyticOnNhd.mono hsub

private lemma norm_add_nat_zpow_le (k : ℤ) {w : ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hwM : ‖w‖ ≤ M)
    (n : ℕ) (hlow : (n : ℤ) < k → ρ ≤ ‖w + (n : ℂ)‖) :
    ‖(w + (n : ℂ)) ^ ((n : ℤ) - k)‖ ≤
      if (n : ℤ) < k then ρ ^ ((n : ℤ) - k) else (M + (n : ℝ)) ^ ((n : ℤ) - k) := by
  rw [norm_zpow]
  by_cases hnk : (n : ℤ) < k
  · rw [ite_eq_left hnk, show (n : ℤ) - k = -((k - (n : ℤ)).toNat : ℤ) by omega,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hρ _) (pow_le_pow_left₀ hρ.le (hlow hnk) _)
  · rw [ite_eq_right hnk, show (n : ℤ) - k = (((n : ℤ) - k).toNat : ℤ) by omega,
      zpow_natCast, zpow_natCast]
    have hwn : ‖w + (n : ℂ)‖ ≤ M + (n : ℝ) :=
      (norm_add_le w (n : ℂ)).trans (by rw [Complex.norm_natCast]; linarith)
    exact pow_le_pow_left₀ (norm_nonneg _) hwn _

private lemma summable_kolbergMajorant (k : ℤ) {x : ℂ} (hx : ‖x‖ < (Real.exp 1)⁻¹)
    {ρ M : ℝ} (hM : 0 ≤ M) :
    Summable (fun n : ℕ ↦
      (if (n : ℤ) < k then ρ ^ ((n : ℤ) - k) else (M + (n : ℝ)) ^ ((n : ℤ) - k)) *
        ‖x‖ ^ n / (n.factorial : ℝ)) := by
  have hbase := summable_norm_kolbergTerm_complex k (M : ℂ) (norm_nonneg x) hx
  rw [← summable_nat_add_iff k.toNat] at hbase ⊢
  refine hbase.congr fun m ↦ ?_
  rw [ite_eq_right (by omega : ¬ (((m + k.toNat : ℕ) : ℤ) < k))]
  have hcast : ((M : ℂ) + ((m + k.toNat : ℕ) : ℂ)) ^ (((m + k.toNat : ℕ) : ℤ) - k) =
      (((M + ((m + k.toNat : ℕ) : ℝ)) ^ (((m + k.toNat : ℕ) : ℤ) - k) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zpow_nonneg (by positivity) _)]

/-- Analyticity of $y \mapsto T_k(x, y)$ away from $\{0, -1, \dots, -(k - 1)\}$ for
$\|x\| < e^{-1}$. -/
theorem analyticOnNhd_kolbergTComplex_y (k : ℤ) {x : ℂ} (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    AnalyticOnNhd ℂ (fun y : ℂ ↦ kolbergTComplex k x y)
      {y : ℂ | ∀ n : ℕ, (n : ℤ) < k → y + (n : ℂ) ≠ 0} := by
  intro y₀ hy₀
  have hρ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ n : ℕ, (n : ℤ) < k → 2 * ρ ≤ ‖y₀ + (n : ℂ)‖ := by
    by_cases hk : 0 < k.toNat
    · have hsne : (Finset.range k.toNat).Nonempty := Finset.nonempty_range_iff.mpr hk.ne'
      refine ⟨min (1 / 2) ((Finset.range k.toNat).inf' hsne fun n ↦ ‖y₀ + (n : ℂ)‖ / 2), ?_, ?_⟩
      · refine lt_min (by norm_num) ((Finset.lt_inf'_iff hsne).mpr fun n hn ↦ ?_)
        exact half_pos (norm_pos_iff.mpr (hy₀ n (by have := Finset.mem_range.mp hn; omega)))
      · intro n hnk
        have hn : n ∈ Finset.range k.toNat := Finset.mem_range.mpr (by omega)
        have hle :
            (Finset.range k.toNat).inf' hsne (fun m ↦ ‖y₀ + (m : ℂ)‖ / 2) ≤
              ‖y₀ + (n : ℂ)‖ / 2 := Finset.inf'_le _ hn
        have hm := (min_le_right (1 / 2)
          ((Finset.range k.toNat).inf' hsne (fun m ↦ ‖y₀ + (m : ℂ)‖ / 2))).trans hle
        linarith
    · exact ⟨1 / 2, by norm_num, fun n hnk ↦ False.elim (by omega)⟩
  obtain ⟨ρ, hρ_pos, hρ_le⟩ := hρ
  have hlow : ∀ {w : ℂ}, w ∈ Metric.ball y₀ ρ → ∀ {n : ℕ}, (n : ℤ) < k → ρ ≤ ‖w + (n : ℂ)‖ := by
    intro w hw n hnk
    have hdist : ‖w - y₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have htri := norm_sub_norm_le (y₀ + (n : ℂ)) (w + (n : ℂ))
    rw [show (y₀ + (n : ℂ)) - (w + (n : ℂ)) = -(w - y₀) by ring, norm_neg] at htri
    linarith [hρ_le n hnk]
  have hdiff : DifferentiableOn ℂ (fun y : ℂ ↦ kolbergTComplex k x y) (Metric.ball y₀ ρ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_kolbergMajorant k hx (ρ := ρ) (M := ‖y₀‖ + ρ) (by positivity))
      (fun n ↦ ?_) Metric.isOpen_ball (fun n w hw ↦ ?_)
    · by_cases hnk : (n : ℤ) < k
      · exact (((differentiableOn_id.add (differentiableOn_const (n : ℂ))).zpow
          (Or.inl fun w hw ↦ norm_pos_iff.mp (hρ_pos.trans_le (hlow hw hnk)))).mul
          (differentiableOn_const _)).div_const _
      · have heq :
            (fun w : ℂ ↦ (w + (n : ℂ)) ^ ((n : ℤ) - k) * x ^ n / (n.factorial : ℂ)) =
              fun w : ℂ ↦
                (w + (n : ℂ)) ^ ((n : ℤ) - k).toNat * x ^ n / (n.factorial : ℂ) := by
          ext w
          conv_lhs =>
            rw [show (n : ℤ) - k = (((n : ℤ) - k).toNat : ℤ) by omega, zpow_natCast]
        exact heq ▸ (((differentiableOn_id.add (differentiableOn_const _)).pow _).mul
          (differentiableOn_const _)).div_const _
    · rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      have hwM : ‖w‖ ≤ ‖y₀‖ + ρ := by
        have hdist : ‖w - y₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have htri := norm_add_le y₀ (w - y₀)
        rw [add_sub_cancel] at htri
        linarith
      gcongr
      exact norm_add_nat_zpow_le k hρ_pos hwM n (hlow hw)
  exact hdiff.analyticAt (Metric.ball_mem_nhds y₀ hρ_pos)

/-- **Pole at $y = 0$ for $k \ge 1$**: $\|T_k(x, y)\| \to \infty$ as $y \to 0$ ($y \ne 0$) for
every $k \ge 1$ and $\|x\| < e^{-1}$. -/
theorem tendsto_norm_kolbergTComplex_atTop_zero {k : ℤ} (hk : 1 ≤ k) {x : ℂ}
    (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    Tendsto (fun y : ℂ ↦ ‖kolbergTComplex k x y‖) (𝓝[≠] 0) atTop := by
  let u : ℕ → ℝ := fun n ↦
    (if (n : ℤ) < k then (1 / 2 : ℝ) ^ ((n : ℤ) - k)
      else ((1 / 2 : ℝ) + (n : ℝ)) ^ ((n : ℤ) - k)) * ‖x‖ ^ n / (n.factorial : ℝ)
  have hu : Summable u := summable_kolbergMajorant k hx (by norm_num)
  let C : ℝ := ∑' m : ℕ, u (m + 1)
  have hlead : Tendsto (fun y : ℂ ↦ ‖y‖ ^ (-k) - C) (𝓝[≠] 0) atTop := by
    have hpow0 : Tendsto (fun y : ℂ ↦ ‖y‖ ^ k.toNat) (𝓝[≠] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have h0 : Tendsto (fun y : ℂ ↦ ‖y‖ ^ k.toNat) (𝓝 (0 : ℂ)) (𝓝 (0 : ℝ)) := by
            have hc := ((continuous_pow k.toNat).comp (continuous_norm (E := ℂ))).tendsto (0 : ℂ)
            simpa [Function.comp_def, zero_pow (by omega : k.toNat ≠ 0)] using hc
          exact h0.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun y hy ↦ pow_pos (norm_pos_iff.mpr hy) _)
    refine ((tendsto_inv_nhdsGT_zero.comp hpow0).congr fun y ↦ ?_).atTop_add tendsto_const_nhds
    rw [Function.comp_apply, show -k = -(k.toNat : ℤ) by omega, zpow_neg, zpow_natCast]
  refine tendsto_atTop_mono' (𝓝[≠] 0) ?_ hlead
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
    self_mem_nhdsWithin] with y hy_ball _
  have hy_lt : ‖y‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
  rw [kolbergTComplex_def, (summable_kolbergTerm_complex k y hx).tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_zero, zero_sub, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
    div_one]
  set R : ℂ :=
    ∑' m : ℕ, (y + ((m + 1 : ℕ) : ℂ)) ^ (((m + 1 : ℕ) : ℤ) - k) * x ^ (m + 1) /
      ((m + 1).factorial : ℂ)
  have hR_le : ‖R‖ ≤ C := by
    have hsn := ((summable_kolbergTerm_complex k y hx).norm).comp_injective Nat.succ_injective
    refine (norm_tsum_le_tsum_norm hsn).trans
      (Summable.tsum_le_tsum (fun m ↦ ?_) hsn (hu.comp_injective Nat.succ_injective))
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    dsimp only [u]
    gcongr
    refine norm_add_nat_zpow_le k (by norm_num) hy_lt.le (m + 1) fun _ ↦ ?_
    have htri := norm_sub_norm_le (((m + 1 : ℕ) : ℂ)) (-y)
    rw [sub_neg_eq_add, add_comm (((m + 1 : ℕ) : ℂ)) y, norm_neg, Complex.norm_natCast] at htri
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith
  have hrev := norm_sub_norm_le (y ^ (-k)) (-R)
  rw [sub_neg_eq_add, norm_neg, norm_zpow] at hrev
  linarith

/-- Analyticity of $y \mapsto G_k(t, y) = T_k(t e^{-t}, y)$ away from
$\{0, -1, \dots, -(k - 1)\}$ for $\|t e^{-t}\| < e^{-1}$. -/
theorem analyticOnNhd_kolbergGComplex_y (k : ℤ) {t : ℂ}
    (htx : ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹) :
    AnalyticOnNhd ℂ (fun y : ℂ ↦ kolbergTComplex k (t * Complex.exp (-t)) y)
      {y : ℂ | ∀ n : ℕ, (n : ℤ) < k → y + (n : ℂ) ≠ 0} :=
  analyticOnNhd_kolbergTComplex_y k htx

/-- Analyticity of $y \mapsto K_k(x, y) = x^y T_k(x, y)$ away from
$\{0, -1, \dots, -(k - 1)\}$ for $x \ne 0$ and $\|x\| < e^{-1}$. -/
theorem analyticOnNhd_kolbergKComplex_y (k : ℤ) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    AnalyticOnNhd ℂ (fun y : ℂ ↦ x ^ y * kolbergTComplex k x y)
      {y : ℂ | ∀ n : ℕ, (n : ℤ) < k → y + (n : ℂ) ≠ 0} := by
  intro y₀ hy₀
  have hpow : AnalyticAt ℂ (fun y : ℂ ↦ x ^ y) y₀ := by
    have heq : (fun y : ℂ ↦ x ^ y) = fun y : ℂ ↦ Complex.exp (Complex.log x * y) :=
      funext (Complex.cpow_def_of_ne_zero hx0)
    rw [heq]
    exact (analyticAt_const.mul analyticAt_id).cexp'
  exact hpow.mul (analyticOnNhd_kolbergTComplex_y k hx y₀ hy₀)

/-- Analyticity of $y \mapsto F_k(t, y) = (t e^{-t})^y T_k(t e^{-t}, y)$ away from
$\{0, -1, \dots, -(k - 1)\}$ for $t \ne 0$ and $\|t e^{-t}\| < e^{-1}$. -/
theorem analyticOnNhd_kolbergFComplex_y (k : ℤ) {t : ℂ} (ht0 : t ≠ 0)
    (htx : ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹) :
    AnalyticOnNhd ℂ
      (fun y : ℂ ↦ (t * Complex.exp (-t)) ^ y * kolbergTComplex k (t * Complex.exp (-t)) y)
      {y : ℂ | ∀ n : ℕ, (n : ℤ) < k → y + (n : ℂ) ≠ 0} :=
  analyticOnNhd_kolbergKComplex_y k (mul_ne_zero ht0 (Complex.exp_ne_zero (-t))) htx

/-- **Pole of $K_k$ at $y = 0$ for $k \ge 1$**: $\|x^y T_k(x, y)\| \to \infty$ as $y \to 0$
($y \ne 0$) for every $k \ge 1$, $x \ne 0$, and $\|x\| < e^{-1}$. -/
theorem tendsto_norm_kolbergKComplex_atTop_zero {k : ℤ} (hk : 1 ≤ k) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    Tendsto (fun y : ℂ ↦ ‖x ^ y * kolbergTComplex k x y‖) (𝓝[≠] 0) atTop := by
  have hpow_cont : ContinuousAt (fun y : ℂ ↦ ‖x ^ y‖) 0 := by
    have heq : (fun y : ℂ ↦ ‖x ^ y‖) = fun y : ℂ ↦ ‖Complex.exp (Complex.log x * y)‖ :=
      funext fun y ↦ congrArg norm (Complex.cpow_def_of_ne_zero hx0 y)
    rw [heq]
    fun_prop
  have hpow_tendsto : Tendsto (fun y : ℂ ↦ ‖x ^ y‖) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hpow_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine (hpow_tendsto.pos_mul_atTop zero_lt_one
    (tendsto_norm_kolbergTComplex_atTop_zero hk hx)).congr fun y ↦ ?_
  rw [norm_mul]

/-- Real analyticity of $y \mapsto T_k(x, y)$ away from $\{0, -1, \dots, -(k - 1)\}$ for
$|x| < e^{-1}$. -/
theorem analyticOnNhd_kolbergT_y (k : ℤ) {x : ℝ} (hx : |x| < (Real.exp 1)⁻¹) :
    AnalyticOnNhd ℝ (fun y : ℝ ↦ kolbergT k x y)
      {y : ℝ | ∀ n : ℕ, (n : ℤ) < k → y + (n : ℝ) ≠ 0} := by
  intro y₀ hy₀
  have hxC : ‖(x : ℂ)‖ < (Real.exp 1)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hy₀C : ∀ n : ℕ, (n : ℤ) < k → (y₀ : ℂ) + (n : ℂ) ≠ 0 := fun n hn h0 ↦
    hy₀ n hn (Complex.ofReal_injective (by simpa using h0))
  have hC : AnalyticAt ℂ (fun z : ℂ ↦ kolbergTComplex k (x : ℂ) z) (y₀ : ℂ) :=
    analyticOnNhd_kolbergTComplex_y k hxC (y₀ : ℂ) hy₀C
  have heq :
      (fun y : ℝ ↦ (kolbergTComplex k (x : ℂ) (y : ℂ)).re) = fun y : ℝ ↦ kolbergT k x y := by
    ext y
    rw [kolbergTComplex_ofReal, Complex.ofReal_re]
  exact heq ▸ AnalyticAt.re_ofReal hC

/-- Real analyticity of $y \mapsto K_k(x, y) = x^y T_k(x, y)$ away from
$\{0, -1, \dots, -(k - 1)\}$ for $0 < x < e^{-1}$. -/
theorem analyticOnNhd_kolbergK_y (k : ℤ) {x : ℝ} (hx0 : 0 < x) (hx : x < (Real.exp 1)⁻¹) :
    AnalyticOnNhd ℝ (fun y : ℝ ↦ kolbergK k x y)
      {y : ℝ | ∀ n : ℕ, (n : ℤ) < k → y + (n : ℝ) ≠ 0} := by
  intro y₀ hy₀
  have hpow : AnalyticAt ℝ (fun y : ℝ ↦ x ^ y) y₀ := by
    have heq : (fun y : ℝ ↦ x ^ y) = fun y : ℝ ↦ Real.exp (Real.log x * y) :=
      funext (Real.rpow_def_of_pos hx0)
    rw [heq]
    exact analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
  have habs : |x| < (Real.exp 1)⁻¹ := by rwa [abs_of_pos hx0]
  exact hpow.mul (analyticOnNhd_kolbergT_y k habs y₀ hy₀)

/-- Real analyticity of $y \mapsto G_k(t, y) = T_k(t e^{-t}, y)$ away from
$\{0, -1, \dots, -(k - 1)\}$ for $|t e^{-t}| < e^{-1}$. -/
theorem analyticOnNhd_kolbergG_y (k : ℤ) {t : ℝ}
    (htx : |t * Real.exp (-t)| < (Real.exp 1)⁻¹) :
    AnalyticOnNhd ℝ (fun y : ℝ ↦ kolbergG k t y)
      {y : ℝ | ∀ n : ℕ, (n : ℤ) < k → y + (n : ℝ) ≠ 0} :=
  analyticOnNhd_kolbergT_y k htx

/-- Real analyticity of $y \mapsto F_k(t, y) = K_k(t e^{-t}, y)$ away from
$\{0, -1, \dots, -(k - 1)\}$ for $t > 0$ and $t e^{-t} < e^{-1}$. -/
theorem analyticOnNhd_kolbergF_y (k : ℤ) {t : ℝ} (ht0 : 0 < t)
    (htx : t * Real.exp (-t) < (Real.exp 1)⁻¹) :
    AnalyticOnNhd ℝ (fun y : ℝ ↦ kolbergF k t y)
      {y : ℝ | ∀ n : ℕ, (n : ℤ) < k → y + (n : ℝ) ≠ 0} :=
  analyticOnNhd_kolbergK_y k (mul_pos ht0 (Real.exp_pos (-t))) htx

/-- **Complex differential relation `(3k)`**:
$x \frac{\partial}{\partial x} T_{k+1}(x, y) + y T_{k+1}(x, y) = T_k(x, y)$ for $\|x\| < e^{-1}$
and $y \notin \{0, -1, \dots, -k\}$. -/
theorem mul_deriv_kolbergTComplex_succ_add (k : ℤ) {x y : ℂ} (hx : ‖x‖ < (Real.exp 1)⁻¹)
    (hy : ∀ n : ℕ, (n : ℤ) ≤ k → y + (n : ℂ) ≠ 0) :
    x * deriv (fun z : ℂ ↦ kolbergTComplex (k + 1) z y) x + y * kolbergTComplex (k + 1) x y =
      kolbergTComplex k x y := by
  set R : ℝ := (‖x‖ + (Real.exp 1)⁻¹) / 2
  have hderiv : HasSum
      (fun n : ℕ ↦
        deriv (fun z : ℂ ↦
          (y + (n : ℂ)) ^ ((n : ℤ) - (k + 1)) * z ^ n / (n.factorial : ℂ)) x)
      (deriv (fun z : ℂ ↦ kolbergTComplex (k + 1) z y) x) :=
    Complex.hasSum_deriv_of_summable_norm
      (summable_norm_kolbergTerm_complex (k + 1) y (r := R)
        (by dsimp [R]; linarith [norm_nonneg x, Real.exp_pos 1]) (by dsimp [R]; linarith))
      (fun n ↦ (((differentiableOn_id.pow n).const_mul _).div_const _))
      (Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℂ) R))
      (fun n w hw ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]; gcongr)
      (by rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith)
  have hsum :
      HasSum (fun n : ℕ ↦ (y + (n : ℂ)) ^ ((n : ℤ) - k) * x ^ n / (n.factorial : ℂ))
        (x * deriv (fun z : ℂ ↦ kolbergTComplex (k + 1) z y) x +
          y * kolbergTComplex (k + 1) x y) := by
    refine ((hderiv.mul_left x).add
      ((summable_kolbergTerm_complex (k + 1) y hx).hasSum.mul_left y)).congr_fun fun n ↦ ?_
    have hd :=
      (((hasDerivAt_pow n x).const_mul ((y + (n : ℂ)) ^ ((n : ℤ) - (k + 1)))).div_const
        (n.factorial : ℂ)).deriv
    have hxn : x * ((n : ℂ) * x ^ (n - 1)) = (n : ℂ) * x ^ n := by
      cases n with | zero => simp | succ m => simp [pow_succ']; ring
    have hcomb : ((n : ℂ) + y) * (y + (n : ℂ)) ^ ((n : ℤ) - (k + 1)) =
        (y + (n : ℂ)) ^ ((n : ℤ) - k) := by
      rw [add_comm]
      by_cases hnk : (n : ℤ) ≤ k
      · rw [show (n : ℤ) - k = ((n : ℤ) - (k + 1)) + 1 by omega, zpow_add_one₀ (hy n hnk),
          mul_comm]
      · set d : ℕ := ((n : ℤ) - (k + 1)).toNat
        rw [show (n : ℤ) - (k + 1) = (d : ℤ) by omega,
          show (n : ℤ) - k = ((d + 1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast, pow_succ']
    rw [hd,
      show x * ((y + (n : ℂ)) ^ ((n : ℤ) - (k + 1)) * ((n : ℂ) * x ^ (n - 1)) /
          (n.factorial : ℂ)) +
          y * ((y + (n : ℂ)) ^ ((n : ℤ) - (k + 1)) * x ^ n / (n.factorial : ℂ)) =
        (y + (n : ℂ)) ^ ((n : ℤ) - (k + 1)) * (x * ((n : ℂ) * x ^ (n - 1))) /
          (n.factorial : ℂ) +
          y * (y + (n : ℂ)) ^ ((n : ℤ) - (k + 1)) * x ^ n / (n.factorial : ℂ) by ring,
      hxn,
      show (y + (n : ℂ)) ^ ((n : ℤ) - (k + 1)) * ((n : ℂ) * x ^ n) / (n.factorial : ℂ) +
          y * (y + (n : ℂ)) ^ ((n : ℤ) - (k + 1)) * x ^ n / (n.factorial : ℂ) =
        (((n : ℂ) + y) * (y + (n : ℂ)) ^ ((n : ℤ) - (k + 1))) * x ^ n /
          (n.factorial : ℂ) by ring,
      hcomb]
  exact hsum.tsum_eq.symm

/-- Real differentiability and derivative extraction for `kolbergT` from `kolbergTComplex`. -/
theorem hasDerivAt_kolbergT_real (k : ℤ) {x y : ℝ} (hx : |x| < (Real.exp 1)⁻¹) :
    HasDerivAt (fun z : ℝ ↦ kolbergT k z y)
      (deriv (fun z : ℂ ↦ kolbergTComplex k z (y : ℂ)) (x : ℂ)).re x := by
  have hxC : (x : ℂ) ∈ Metric.ball (0 : ℂ) (Real.exp 1)⁻¹ := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hx
  exact (real_hasDerivAt_of_complex
    (analyticOnNhd_kolbergTComplex_x k (y : ℂ) (x : ℂ) hxC).differentiableAt
    (fun w ↦ kolbergTComplex_ofReal k w y)).1

/-- **Real differential relation `(3k)`**:
$x \frac{\partial}{\partial x} T_{k+1}(x, y) + y T_{k+1}(x, y) = T_k(x, y)$ for $|x| < e^{-1}$
and $y \notin \{0, -1, \dots, -k\}$. -/
theorem mul_deriv_kolbergT_succ_add (k : ℤ) {x y : ℝ} (hx : |x| < (Real.exp 1)⁻¹)
    (hy : ∀ n : ℕ, (n : ℤ) ≤ k → y + (n : ℝ) ≠ 0) :
    x * deriv (fun z : ℝ ↦ kolbergT (k + 1) z y) x + y * kolbergT (k + 1) x y =
      kolbergT k x y := by
  have hxC : ‖(x : ℂ)‖ < (Real.exp 1)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := mul_deriv_kolbergTComplex_succ_add k (x := (x : ℂ)) (y := (y : ℂ)) hxC
    (fun n hn h0 ↦ hy n hn (Complex.ofReal_injective (by simpa using h0)))
  have hre := congrArg Complex.re hC
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, kolbergTComplex_ofReal] at hre
  rwa [(hasDerivAt_kolbergT_real (k + 1) hx).deriv]

/-- **Real differential relation `(1k)`**:
$x \frac{\partial}{\partial x} K_{k+1}(x, y) = K_k(x, y)$ for $x \in (0, e^{-1})$ and
$y \notin \{0, -1, \dots, -k\}$. -/
theorem mul_deriv_kolbergK_succ (k : ℤ) {x y : ℝ} (hx0 : 0 < x) (hx1 : x < (Real.exp 1)⁻¹)
    (hy : ∀ n : ℕ, (n : ℤ) ≤ k → y + (n : ℝ) ≠ 0) :
    x * deriv (fun z : ℝ ↦ kolbergK (k + 1) z y) x = kolbergK k x y := by
  have habs : |x| < (Real.exp 1)⁻¹ := by rwa [abs_of_pos hx0]
  rw [Real.mul_deriv_K_eq_iff_mul_deriv_H_add_eq (ε := (Real.exp 1)⁻¹)
    (H := fun j z ↦ kolbergT j z y) (K := fun j z ↦ kolbergK j z y)
    ⟨hx0, hx1⟩ (hasDerivAt_kolbergT_real (k + 1) habs).differentiableAt (fun _ _ ↦ rfl) rfl]
  exact mul_deriv_kolbergT_succ_add k habs hy

/-- Complex differential relation `(3k)` pulled back along $x = t e^{-t}$ on `treeDomain`. -/
theorem div_mul_deriv_kolbergTComplex_comp (k : ℤ) {y t : ℂ} (ht : t ∈ treeDomain)
    (hy : ∀ n : ℕ, (n : ℤ) ≤ k → y + (n : ℂ) ≠ 0) :
    (t / (1 - t)) *
        deriv (fun z : ℂ ↦ kolbergTComplex (k + 1) (z * Complex.exp (-z)) y) t +
      y * kolbergTComplex (k + 1) (t * Complex.exp (-t)) y =
      kolbergTComplex k (t * Complex.exp (-t)) y := by
  obtain ⟨ht1, htx⟩ := mem_treeDomain_iff.mp ht
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at ht1; exact lt_irrefl _ ht1
  have hd := hasDerivAt_comp_mul_exp_neg
    (f := fun w : ℂ ↦ kolbergTComplex (k + 1) w y)
    (analyticOnNhd_kolbergTComplex_x (k + 1) y (t * Complex.exp (-t))
      (by simpa [Metric.mem_ball, dist_zero_right] using htx)).differentiableAt
  rw [hd.deriv, show (t / (1 - t)) *
      (deriv (fun w : ℂ ↦ kolbergTComplex (k + 1) w y) (t * Complex.exp (-t)) *
        ((1 - t) * Complex.exp (-t))) =
      (t * Complex.exp (-t)) * deriv (fun w : ℂ ↦ kolbergTComplex (k + 1) w y)
        (t * Complex.exp (-t)) by field_simp [h1t]]
  exact mul_deriv_kolbergTComplex_succ_add k htx hy

/-- Extension by continuity in `y` across $\mathbb{Z}_{\le 0}$ along vertical perturbations. -/
theorem eq_of_continuousAt_of_forall_add_nat_ne_zero {f g : ℂ → ℂ} {y : ℂ}
    (hf : ContinuousAt f y) (hg : ContinuousAt g y)
    (h : ∀ y' : ℂ, (∀ n : ℕ, y' + (n : ℂ) ≠ 0) → f y' = g y') : f y = g y := by
  let δ : ℝ := if 0 ≤ y.im then 1 else -1
  let seq : ℕ → ℂ := fun N ↦ y + ((δ / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I
  have hseq : Tendsto seq atTop (𝓝 y) := by
    have h0 : Tendsto (fun N : ℕ ↦ δ / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).const_mul δ
    have h0C : Tendsto (fun N : ℕ ↦ ((δ / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
    simpa [seq] using tendsto_const_nhds.add (h0C.mul_const Complex.I)
  have hne : ∀ N n : ℕ, seq N + (n : ℂ) ≠ 0 := fun N n h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [seq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.natCast_im, Complex.zero_im] at him
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    by_cases hyi : 0 ≤ y.im
    · simp only [δ, ite_eq_left hyi] at him; linarith [one_div_pos.mpr hpos]
    · push Not at hyi; simp only [δ, ite_eq_right (not_le.mpr hyi)] at him
      linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hpos]
  exact tendsto_nhds_unique (hf.tendsto.comp hseq)
    ((hg.tendsto.comp hseq).congr fun N ↦ (h (seq N) (hne N)).symm)

/-- Extract real $F_k(t, y) = t^y c$ from complex $T_k(t e^{-t}, y) = e^{yt} c$ for $t > 0$. -/
theorem kolbergF_eq_of_kolbergTComplex {k : ℤ} {t y c : ℝ} (ht0 : 0 < t)
    (hC : kolbergTComplex k ((t : ℂ) * Complex.exp (-(t : ℂ))) (y : ℂ) =
      Complex.exp ((y : ℂ) * (t : ℂ)) * (c : ℂ)) :
    kolbergF k t y = t ^ y * c := by
  have hT : kolbergT k (t * Real.exp (-t)) y = Real.exp (y * t) * c := by
    apply Complex.ofReal_injective
    rw [← kolbergTComplex_ofReal]
    simpa [Complex.ofReal_exp] using hC
  rw [kolbergF_def, kolbergK_def, hT, Real.mul_rpow ht0.le (Real.exp_pos (-t)).le, ← Real.exp_mul]
  have hexp : Real.exp (-t * y) * Real.exp (y * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc t ^ y * Real.exp (-t * y) * (Real.exp (y * t) * c)
      = t ^ y * (Real.exp (-t * y) * Real.exp (y * t)) * c := by ring
    _ = t ^ y * c := by rw [hexp, mul_one]

/-- **Closed form at $k = 1$ over $\mathbb{C}$**: $T_1(t e^{-t}, y) = e^{yt} / y$ for $y \ne 0$,
$\|t\| < 1$, and $\|t e^{-t}\| < e^{-1}$. -/
theorem kolbergTComplex_one_comp {y t : ℂ} (hy : y ≠ 0) (ht1 : ‖t‖ < 1)
    (htx : ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹) :
    kolbergTComplex 1 (t * Complex.exp (-t)) y = Complex.exp (y * t) / y := by
  let f₁ : ℂ → ℂ := fun z ↦ kolbergTComplex 1 (z * Complex.exp (-z)) y
  let f₂ : ℂ → ℂ := fun z ↦ Complex.exp (y * z) / y
  have hφ : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ w * Complex.exp (-w)) z := fun _ ↦
    analyticAt_id.fun_mul analyticAt_id.neg.cexp'
  have hf₁ : AnalyticOnNhd ℂ f₁ treeDomain := fun z hz ↦
    AnalyticAt.comp (g := fun w : ℂ ↦ kolbergTComplex 1 w y)
      (analyticOnNhd_kolbergTComplex_x 1 y (z * Complex.exp (-z))
        (by simpa [Metric.mem_ball, dist_zero_right] using (mem_treeDomain_iff.mp hz).2)) (hφ z)
  have hf₂ : AnalyticOnNhd ℂ f₂ treeDomain := fun _ _ ↦
    ((analyticAt_const.mul analyticAt_id).cexp').div analyticAt_const hy
  have hcont : ContinuousAt (fun z : ℂ ↦ ‖z‖ * Real.exp ‖z‖) 0 := by fun_prop
  have hev_lt : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ * Real.exp ‖z‖ < (Real.exp 1)⁻¹ :=
    hcont.eventually (gt_mem_nhds (by simp [Real.exp_pos]))
  have hev : f₁ =ᶠ[𝓝 0] f₂ := by
    filter_upwards [hev_lt] with z hz
    have hfw := (Complex.hasSum_assocForwardCoeff_of_summable_mul_exp
      (summable_norm_kolbergTerm_complex 1 y
        (mul_nonneg (norm_nonneg z) (Real.exp_pos _).le) hz)).2
    rw [PowerSeries.assocForwardCoeff_add_nat_zpow_sub_one y] at hfw
    exact (Complex.hasSum_zpow_sub_one_mul_pow_div_factorial z hy).unique hfw |>.symm
  exact hf₁.eqOn_of_preconnected_of_eventuallyEq hf₂ isPreconnected_treeDomain
    zero_mem_treeDomain hev (mem_treeDomain_iff.mpr ⟨ht1, htx⟩)

/-- **Closed form of $G_1$ over $\mathbb{R}$**: $G_1(t, y) = e^{yt} / y$ for $y \ne 0$, $|t| < 1$,
and $|t e^{-t}| < e^{-1}$. -/
theorem kolbergG_one {t y : ℝ} (hy : y ≠ 0) (ht1 : |t| < 1)
    (htx : |t * Real.exp (-t)| < (Real.exp 1)⁻¹) :
    kolbergG 1 t y = Real.exp (y * t) / y := by
  apply Complex.ofReal_injective
  have hC := kolbergTComplex_one_comp (y := (y : ℂ)) (t := (t : ℂ))
    (Complex.ofReal_ne_zero.mpr hy)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using ht1)
    (by rw [show (t : ℂ) * Complex.exp (-(t : ℂ)) = ((t * Real.exp (-t) : ℝ) : ℂ) by
              simp [Complex.ofReal_exp], Complex.norm_real, Real.norm_eq_abs]; exact htx)
  rw [kolbergG_def, ← kolbergTComplex_ofReal]
  simpa [Complex.ofReal_exp] using hC

/-- **Closed form of $F_1$ over $\mathbb{R}$**: $F_1(t, y) = t^y / y$ for $y \ne 0$ and
$t \in (0, 1)$. -/
theorem kolbergF_one {t y : ℝ} (hy : y ≠ 0) (ht0 : 0 < t) (ht1 : t < 1) :
    kolbergF 1 t y = t ^ y / y := by
  obtain ⟨hdom1, hdom2⟩ := mem_treeDomain_iff.mp (ofReal_mem_treeDomain ht0.le ht1)
  have hC := kolbergTComplex_one_comp (y := (y : ℂ)) (t := (t : ℂ))
    (Complex.ofReal_ne_zero.mpr hy) hdom1 hdom2
  simpa [div_eq_mul_inv] using kolbergF_eq_of_kolbergTComplex (c := y⁻¹) ht0 (by
    simpa [div_eq_mul_inv] using hC)

/-- **Boundary non-differentiability of $K_1(\cdot, 1/2)$ at $x = 0$**: even for Kolberg's
analytic smooth serial quatuor at positive non-integer $y = 1/2$, `kolbergK 1 · (1 / 2)` is not
right-differentiable on $[0, e^{-1})$ at $x = 0$. -/
theorem not_differentiableWithinAt_kolbergK_one_half_zero :
    ¬ DifferentiableWithinAt ℝ (fun x : ℝ ↦ kolbergK 1 x (1 / 2 : ℝ))
      (Set.Ico 0 (Real.exp (-1))) 0 := by
  intro hd
  have hε : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt
  have hk0 : kolbergK 1 0 (1 / 2 : ℝ) = 0 := by
    rw [kolbergK_def, Real.zero_rpow (by norm_num), zero_mul]
  have hnhds : 𝓝[Set.Ico 0 (Real.exp (-1)) \ {0}] (0 : ℝ) = 𝓝[>] 0 := by
    apply le_antisymm
    · exact nhdsWithin_mono 0 fun x hx ↦ lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
    · rw [nhdsWithin_le_iff]
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε), self_mem_nhdsWithin] with x hx1 hx2
      exact ⟨⟨hx2.le, hx1⟩, hx2.ne'⟩
  rw [hnhds] at hslope
  have hT_cont : ContinuousAt (fun x : ℝ ↦ kolbergT 1 x (1 / 2 : ℝ)) 0 := by
    have hC : ContinuousAt (fun z : ℂ ↦ kolbergTComplex 1 z ((1 / 2 : ℝ) : ℂ))
        ((0 : ℝ) : ℂ) :=
      (analyticOnNhd_kolbergTComplex_x 1 ((1 / 2 : ℝ) : ℂ) _
        (by simp [Real.exp_pos])).continuousAt
    have hcomp : ContinuousAt
        (fun x : ℝ ↦ (kolbergTComplex 1 (x : ℂ) ((1 / 2 : ℝ) : ℂ)).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        (hC.comp (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))))
    refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [kolbergTComplex_ofReal 1 x (1 / 2 : ℝ), Complex.ofReal_re]
  have hT0 : kolbergT 1 0 (1 / 2 : ℝ) = 2 := by
    rw [kolbergT_zero 1 (1 / 2 : ℝ)]
    norm_num
  have hT_gt : ∀ᶠ x : ℝ in 𝓝[>] 0, 1 < kolbergT 1 x (1 / 2 : ℝ) := by
    have hlt : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), 1 < kolbergT 1 x (1 / 2 : ℝ) :=
      hT_cont.eventually (Ioi_mem_nhds (by dsimp only; rw [hT0]; norm_num))
    exact nhdsWithin_le_nhds hlt
  have hrpow_top : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ (x⁻¹) ^ (1 / 2 : ℝ)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_inv_nhdsGT_zero
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le]
  have hslope_top : Tendsto (slope (fun x : ℝ ↦ kolbergK 1 x (1 / 2 : ℝ)) 0) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ hrpow_top
    filter_upwards [self_mem_nhdsWithin, hT_gt] with x hx0 hTx
    rw [slope_def_field, hk0, sub_zero, sub_zero, kolbergK_def]
    have h1 : x ^ (1 / 2 : ℝ) / x = x ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx0]
      norm_num
    rw [mul_div_right_comm, h1]
    exact le_mul_of_one_le_right (Real.rpow_nonneg hx0.le _) hTx.le
  exact not_tendsto_nhds_of_tendsto_atTop hslope_top _ hslope

end AnalyticityAndDiff

end Papers.arxiv_2103_13307
