module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Ghermezcheshmeh, Vahid Jamali,
   Haris Gacanin, Nikola Zlatanov, "Parametric Channel Estimation for LoS Dominated Holographic
   Massive MIMO Systems", arXiv:2112.02874 (v2), https://arxiv.org/abs/2112.02874. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2112_02874.SystemModel

import PaperLib.Analysis.Fourier.Summability.Kernels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Far-Field Channel Model, Lemma 1, and Continuous-Aperture Sinc Limit

Formalizes Section 3.1 (Equations (11)–(22), Lemma 1) and Appendix A (Equations (56)–(59)) of
arXiv:2112.02874v2.

## Main declarations

* `Papers.«arxiv-2112.02874».farFieldApproxDist`: first-order Taylor distance approximation
  (Equation (12)) with quantitative remainder bound `abs_elementDist_sub_farFieldApproxDist_le`.
* `Papers.«arxiv-2112.02874».fraunhofer_condition_iff`: equivalence between the `π/8` quadratic
  phase error bound and the Fraunhofer distance `d₀ ≥ 2 D^2 / λ` (Equations (14)–(16)).
* `Papers.«arxiv-2112.02874».farFieldChannel` and `norm_arrayChannel_sub_farFieldChannel_le`:
  far-field channel model `G^{(ff)}(β)` (Equation (18)) and quantitative error bound relative to
  the exact channel `arrayChannel`.
* `Papers.«arxiv-2112.02874».farFieldChannel_linearPhase_eq`: **Lemma 1** and **Appendix A**
  closed-form Dirichlet-quotient channel `G^{(ff)}(β₁, β₂)` under linear phase shifts
  (Equations (20)–(21), (56)–(59)).
* `Papers.«arxiv-2112.02874».tendsto_arrayFactor_sinc`: continuous-aperture `d_r → 0` limit
  (Equation (22)) yielding `farFieldSincChannel` and its strict unique global maximizer
  `norm_farFieldSincChannel_eq_max_iff`.

## Source correspondence

* `main.tex:369-400` (Eq. (11)–(16)): `elementDist_eq_scaled_sqrt`, `farFieldApproxDist`,
  `quadPhaseError_le`, `fraunhofer_condition_iff`
* `main.tex:403-420` (Eq. (17)–(19)): `farFieldChannel`, `optimalFarPhase`,
  `norm_farFieldChannel_le_optimal`, `norm_arrayChannel_sub_farFieldChannel_le`
* `main.tex:425-441`, `846-865` (Lemma 1, Eq. (20)–(21), (56)–(59)): `linearPhase`,
  `sum_Icc_exp_mul_I_eq_div`, `farFieldChannel_linearPhase_eq`
* `main.tex:442-449` (Eq. (22)): `arrayFactor`, `tendsto_arrayFactor_sinc`,
  `farFieldSincChannel`, `norm_farFieldSincChannel_eq_max_iff`
-/

public section

namespace Papers.arxiv_2112_02874

open Filter
open scoped NNReal Topology

/-! ### 1. First-Order Taylor Bound and Fraunhofer Distance (Eq. (11)–(16)) -/

lemma sqrt_one_add_sub_linear_le {x : ℝ} (hx : -1 / 2 ≤ x) :
    (1 + x / 2) - √(1 + x) ≤ x ^ 2 / 4 := by
  have hx1 : 0 ≤ 1 + x := by linarith
  have hhalf : 0 < 1 + x / 2 := by linarith
  have hden : 1 ≤ 1 + x / 2 + √(1 + x) := by
    have hsq : (1 / 2 : ℝ) ≤ √(1 + x) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hpos : 0 < 1 + x / 2 + √(1 + x) := by positivity
  have hdiff : ((1 + x / 2) - √(1 + x)) * (1 + x / 2 + √(1 + x)) = x ^ 2 / 4 := by
    calc
      ((1 + x / 2) - √(1 + x)) * (1 + x / 2 + √(1 + x))
          = (1 + x / 2) ^ 2 - (√(1 + x)) ^ 2 := by ring
      _ = (1 + x / 2) ^ 2 - (1 + x) := by rw [Real.sq_sqrt hx1]
      _ = x ^ 2 / 4 := by ring
  calc
    (1 + x / 2) - √(1 + x) = (x ^ 2 / 4) / (1 + x / 2 + √(1 + x)) := by
      rw [← hdiff, mul_div_cancel_right₀ _ hpos.ne']
    _ ≤ (x ^ 2 / 4) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
    _ = x ^ 2 / 4 := div_one _

/-- Equation (11) of the paper: factored square-root representation of `d_{m_x, m_y}` for
`d₀ > 0`. -/
theorem elementDist_eq_scaled_sqrt (g : LisbtArray) {d0 : ℝ} (hd0 : 0 < d0)
    (theta phi : ℝ) (mx my : ℤ) :
    elementDist g d0 theta phi mx my =
      d0 * √(1 + (g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / d0 ^ 2 -
        2 * g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi) / d0)) := by
  rw [elementDist_eq_alpha]
  have hrad : d0 ^ 2 + g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) -
      2 * d0 * g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi) =
      d0 ^ 2 * (1 + (g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / d0 ^ 2 -
        2 * g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi) / d0)) := by
    field_simp [hd0.ne']
    ring
  rw [hrad, Real.sqrt_mul (sq_nonneg d0), Real.sqrt_sq hd0.le]

/-- Equation (12) of the paper: second-degree far-field distance approximation `d_{m_x, m_y}`. -/
noncomputable def farFieldApproxDist (g : LisbtArray) (d0 a1 a2 : ℝ) (mx my : ℤ) : ℝ :=
  d0 - g.dr * ((mx : ℝ) * a1 + (my : ℝ) * a2) +
    g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / (2 * d0)

theorem farFieldApproxDist_def (g : LisbtArray) (d0 a1 a2 : ℝ) (mx my : ℤ) :
    farFieldApproxDist g d0 a1 a2 mx my = d0 - g.dr * ((mx : ℝ) * a1 + (my : ℝ) * a2) +
      g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / (2 * d0) := by rfl

private lemma array_radius_sq_le (g : LisbtArray) {mx my : ℤ}
    (hmx : mx ∈ g.xIndices) (hmy : my ∈ g.yIndices) :
    g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) ≤ g.diagSq / 4 := by
  have hx := g.abs_xIndex_dr_le hmx
  have hy := g.abs_yIndex_dr_le hmy
  have hxsq : ((mx : ℝ) * g.dr) ^ 2 ≤ (g.lx / 2) ^ 2 := by
    rw [sq_le_sq, abs_of_pos (half_pos g.lx_pos)]
    exact hx
  have hysq : ((my : ℝ) * g.dr) ^ 2 ≤ (g.ly / 2) ^ 2 := by
    rw [sq_le_sq, abs_of_pos (half_pos g.ly_pos)]
    exact hy
  calc
    g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2)
        = ((mx : ℝ) * g.dr) ^ 2 + ((my : ℝ) * g.dr) ^ 2 := by ring
    _ ≤ (g.lx / 2) ^ 2 + (g.ly / 2) ^ 2 := add_le_add hxsq hysq
    _ = g.diagSq / 4 := by rw [LisbtArray.diagSq_def]; ring

private lemma linear_proj_abs_le (g : LisbtArray) (theta phi : ℝ) {mx my : ℤ}
    (hmx : mx ∈ g.xIndices) (hmy : my ∈ g.yIndices) :
    |g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi)| ≤ g.diag / 2 := by
  have hcs : ((mx : ℝ) * g.dr * alpha1 theta phi + (my : ℝ) * g.dr * alpha2 theta phi) ^ 2 ≤
      (((mx : ℝ) * g.dr) ^ 2 + ((my : ℝ) * g.dr) ^ 2) *
        (alpha1 theta phi ^ 2 + alpha2 theta phi ^ 2) := by
    nlinarith [sq_nonneg ((mx : ℝ) * g.dr * alpha2 theta phi -
      (my : ℝ) * g.dr * alpha1 theta phi)]
  have hrad := array_radius_sq_le g hmx hmy
  have hα := alpha1_sq_add_alpha2_sq_le_one theta phi
  have hsum_nn : 0 ≤ ((mx : ℝ) * g.dr) ^ 2 + ((my : ℝ) * g.dr) ^ 2 := by positivity
  have hsq : (g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi)) ^ 2 ≤
      (g.diag / 2) ^ 2 := by
    calc
      (g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi)) ^ 2
          = ((mx : ℝ) * g.dr * alpha1 theta phi +
              (my : ℝ) * g.dr * alpha2 theta phi) ^ 2 := by ring
      _ ≤ (((mx : ℝ) * g.dr) ^ 2 + ((my : ℝ) * g.dr) ^ 2) *
            (alpha1 theta phi ^ 2 + alpha2 theta phi ^ 2) := hcs
      _ ≤ (((mx : ℝ) * g.dr) ^ 2 + ((my : ℝ) * g.dr) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hα hsum_nn
      _ = g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) := by ring
      _ ≤ g.diagSq / 4 := hrad
      _ = (g.diag / 2) ^ 2 := by rw [← g.diag_sq]; ring
  rw [← abs_of_pos (half_pos g.diag_pos), ← sq_le_sq]
  exact hsq

/-- Quantitative remainder bound for the Equation (12) first-order Taylor distance
approximation when `2 * D_ITS ≤ d₀`. -/
theorem abs_elementDist_sub_farFieldApproxDist_le (g : LisbtArray) {d0 : ℝ}
    (hd0 : 2 * g.diag ≤ d0) (theta phi : ℝ) {mx my : ℤ}
    (hmx : mx ∈ g.xIndices) (hmy : my ∈ g.yIndices) :
    |elementDist g d0 theta phi mx my -
        farFieldApproxDist g d0 (alpha1 theta phi) (alpha2 theta phi) mx my| ≤
      9 * g.diagSq / (16 * d0) := by
  have hd0_pos : 0 < d0 := lt_of_lt_of_le (mul_pos two_pos g.diag_pos) hd0
  set x : ℝ := g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / d0 ^ 2 -
    2 * g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi) / d0
  have hrewrite : farFieldApproxDist g d0 (alpha1 theta phi) (alpha2 theta phi) mx my =
      d0 * (1 + x / 2) := by
    rw [farFieldApproxDist_def]
    simp only [x]
    field_simp [hd0_pos.ne']
    ring
  rw [elementDist_eq_scaled_sqrt g hd0_pos, hrewrite, ← mul_sub, abs_mul,
    abs_of_pos hd0_pos]
  have hlin := linear_proj_abs_le g theta phi hmx hmy
  have hrad := array_radius_sq_le g hmx hmy
  have hrad_nn : 0 ≤ g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / d0 ^ 2 := by positivity
  have hx_abs : |x| ≤ 3 * g.diag / (2 * d0) := by
    have h1 : |g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / d0 ^ 2| ≤
        g.diagSq / (4 * d0 ^ 2) := by
      rw [abs_of_nonneg hrad_nn]
      calc
        g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / d0 ^ 2
            ≤ (g.diagSq / 4) / d0 ^ 2 := div_le_div_of_nonneg_right hrad (sq_nonneg d0)
        _ = g.diagSq / (4 * d0 ^ 2) := by ring
    have h2 : |2 * g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi) / d0| ≤
        g.diag / d0 := by
      rw [abs_div, abs_of_pos hd0_pos, show 2 * g.dr * ((mx : ℝ) * alpha1 theta phi +
        (my : ℝ) * alpha2 theta phi) = 2 * (g.dr * ((mx : ℝ) * alpha1 theta phi +
        (my : ℝ) * alpha2 theta phi)) by ring, abs_mul, abs_of_pos two_pos]
      calc
        2 * |g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi)| / d0
            ≤ (2 * (g.diag / 2)) / d0 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlin zero_le_two) hd0_pos.le
        _ = g.diag / d0 := by ring
    have hdiag_le : g.diagSq / (4 * d0 ^ 2) ≤ g.diag / (2 * d0) := by
      rw [← g.diag_sq]
      have hratio : g.diag / (2 * d0) ≤ 1 := by
        have := g.diag_pos
        rw [div_le_one (by positivity)]
        linarith
      calc
        g.diag ^ 2 / (4 * d0 ^ 2) = (g.diag / (2 * d0)) * (g.diag / (2 * d0)) := by ring
        _ ≤ 1 * (g.diag / (2 * d0)) := by
            have := g.diag_pos
            exact mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = g.diag / (2 * d0) := one_mul _
    calc
      |x| ≤ |g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / d0 ^ 2| +
            |2 * g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi) / d0| :=
          abs_sub _ _
      _ ≤ g.diagSq / (4 * d0 ^ 2) + g.diag / d0 := add_le_add h1 h2
      _ ≤ g.diag / (2 * d0) + g.diag / d0 := add_le_add hdiag_le le_rfl
      _ = 3 * g.diag / (2 * d0) := by ring
  have hlin_ge : -g.diag / d0 ≤ -(2 * g.dr *
      ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi) / d0) := by
    have h_abs := (abs_le.mp hlin).2
    have hmul : -(g.diag / 2) ≤ -(g.dr * ((mx : ℝ) * alpha1 theta phi +
        (my : ℝ) * alpha2 theta phi)) := by linarith
    calc
      -g.diag / d0 = 2 * (-(g.diag / 2)) / d0 := by ring
      _ ≤ 2 * (-(g.dr * ((mx : ℝ) * alpha1 theta phi +
          (my : ℝ) * alpha2 theta phi))) / d0 :=
          div_le_div_of_nonneg_right (by linarith) hd0_pos.le
      _ = -(2 * g.dr * ((mx : ℝ) * alpha1 theta phi +
          (my : ℝ) * alpha2 theta phi) / d0) := by ring
  have hx_ge : -1 / 2 ≤ x := by
    have hneg : -1 / 2 ≤ -g.diag / d0 := by
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hd0_pos two_pos]
      linarith
    have hx_sub : -g.diag / d0 ≤ x := by
      dsimp only [x]
      rw [sub_eq_add_neg]
      exact le_add_of_nonneg_of_le hrad_nn hlin_ge
    linarith
  have hdiff_nn : 0 ≤ (1 + x / 2) - √(1 + x) :=
    sub_nonneg.mpr (Real.sqrt_one_add_le (by linarith))
  rw [show √(1 + x) - (1 + x / 2) = -((1 + x / 2) - √(1 + x)) by ring, abs_neg,
    abs_of_nonneg hdiff_nn]
  have hrem := sqrt_one_add_sub_linear_le hx_ge
  have hx_sq : x ^ 2 ≤ (3 * g.diag / (2 * d0)) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg x]) hx_abs
  calc
    d0 * ((1 + x / 2) - √(1 + x)) ≤ d0 * (x ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hrem hd0_pos.le
    _ ≤ d0 * ((3 * g.diag / (2 * d0)) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx_sq (by norm_num)) hd0_pos.le
    _ = 9 * g.diag ^ 2 / (16 * d0) := by
        field_simp [hd0_pos.ne']
        ring
    _ = 9 * g.diagSq / (16 * d0) := by rw [g.diag_sq]

/-- Quadratic phase error `k₀ d_r^2 (m_x^2 + m_y^2) / (2 d₀)` neglected in the far-field model
(Equation (14)). -/
noncomputable def quadPhaseError (g : LisbtArray) (d0 : ℝ) (mx my : ℤ) : ℝ :=
  g.k0 * (g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / (2 * d0))

theorem quadPhaseError_def (g : LisbtArray) (d0 : ℝ) (mx my : ℤ) :
    quadPhaseError g d0 mx my = g.k0 * (g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / (2 * d0)) := by
  rfl

lemma quadPhaseError_le (g : LisbtArray) {d0 : ℝ} (hd0 : 0 < d0) {mx my : ℤ}
    (hmx : mx ∈ g.xIndices) (hmy : my ∈ g.yIndices) :
    quadPhaseError g d0 mx my ≤ g.k0 * g.diagSq / (8 * d0) := by
  rw [quadPhaseError_def]
  have hrad := array_radius_sq_le g hmx hmy
  calc
    g.k0 * (g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / (2 * d0))
        ≤ g.k0 * ((g.diagSq / 4) / (2 * d0)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrad (by positivity)) g.k0_pos.le
    _ = g.k0 * g.diagSq / (8 * d0) := by ring

/-- Equations (15)–(16) of the paper: the `π/8` maximum quadratic phase error condition is
equivalent to the Fraunhofer distance condition `d₀ ≥ 2 D_ITS^2 / λ`. -/
theorem fraunhofer_condition_iff (g : LisbtArray) {d0 : ℝ} (hd0 : 0 < d0) :
    g.k0 * g.diagSq / (8 * d0) ≤ Real.pi / 8 ↔ 2 * g.diagSq / g.lam ≤ d0 := by
  rw [LisbtArray.k0_def]
  rw [show (2 * Real.pi / g.lam) * g.diagSq / (8 * d0) =
      (Real.pi / 8) * (2 * g.diagSq / g.lam / d0) by ring]
  constructor
  · intro h
    have h1 : 2 * g.diagSq / g.lam / d0 ≤ 1 := by
      have : (Real.pi / 8) * (2 * g.diagSq / g.lam / d0) ≤ (Real.pi / 8) * 1 := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    exact (div_le_one hd0).mp h1
  · intro h
    have h1 : 2 * g.diagSq / g.lam / d0 ≤ 1 := (div_le_one hd0).mpr h
    calc
      (Real.pi / 8) * (2 * g.diagSq / g.lam / d0) ≤ (Real.pi / 8) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.pi / 8 := mul_one _

/-! ### 2. Far-Field Channel Model and Optimal Linear Phase Shifts (Eq. (17)–(19)) -/

/-- Equation (18) of the paper: far-field BS-user channel `G^{(ff)}(β)`. -/
noncomputable def farFieldChannel (g : LisbtArray) (F : ℝ≥0) (d0 a1 a2 : ℝ)
    (β : ℤ → ℤ → ℝ) : ℂ :=
  ((√(F : ℝ) * g.lam / (4 * Real.pi * d0) : ℝ) : ℂ) *
    Complex.exp (-((g.k0 * d0 : ℝ) : ℂ) * Complex.I) *
    ∑ mx ∈ g.xIndices, ∑ my ∈ g.yIndices,
      Complex.exp (((g.k0 * g.dr * ((mx : ℝ) * a1 + (my : ℝ) * a2) +
        β mx my : ℝ) : ℂ) * Complex.I)

/-- Equation (19) of the paper: optimal far-field phase shift
`-mod(k₀ d_r (m_x α₁ + m_y α₂), 2π)`. -/
noncomputable def optimalFarPhase (g : LisbtArray) (a1 a2 : ℝ) (mx my : ℤ) : ℝ :=
  -modTwoPi (g.k0 * g.dr * ((mx : ℝ) * a1 + (my : ℝ) * a2))

theorem farFieldChannel_def (g : LisbtArray) (F : ℝ≥0) (d0 a1 a2 : ℝ) (β : ℤ → ℤ → ℝ) :
    farFieldChannel g F d0 a1 a2 β =
      ((√(F : ℝ) * g.lam / (4 * Real.pi * d0) : ℝ) : ℂ) *
        Complex.exp (-((g.k0 * d0 : ℝ) : ℂ) * Complex.I) *
        ∑ mx ∈ g.xIndices, ∑ my ∈ g.yIndices,
          Complex.exp (((g.k0 * g.dr * ((mx : ℝ) * a1 + (my : ℝ) * a2) +
            β mx my : ℝ) : ℂ) * Complex.I) := by rfl

theorem optimalFarPhase_def (g : LisbtArray) (a1 a2 : ℝ) (mx my : ℤ) :
    optimalFarPhase g a1 a2 mx my = -modTwoPi (g.k0 * g.dr * ((mx : ℝ) * a1 + (my : ℝ) * a2)) := by
  rfl

lemma norm_farFieldChannel_optimal (g : LisbtArray) (F : ℝ≥0) {d0 : ℝ} (hd0 : 0 < d0)
    (a1 a2 : ℝ) :
    ‖farFieldChannel g F d0 a1 a2 (optimalFarPhase g a1 a2)‖ =
      (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx * g.my : ℝ) := by
  have hlam : 0 ≤ g.lam := g.hlam.le
  rw [farFieldChannel_def]
  have hsum : (∑ mx ∈ g.xIndices, ∑ my ∈ g.yIndices,
      Complex.exp (((g.k0 * g.dr * ((mx : ℝ) * a1 + (my : ℝ) * a2) +
        optimalFarPhase g a1 a2 mx my : ℝ) : ℂ) * Complex.I)) =
      ((g.mx * g.my : ℕ) : ℂ) := by
    have hterm : ∀ mx my : ℤ,
        Complex.exp (((g.k0 * g.dr * ((mx : ℝ) * a1 + (my : ℝ) * a2) +
          optimalFarPhase g a1 a2 mx my : ℝ) : ℂ) * Complex.I) = 1 := by
      intro mx my
      rw [optimalFarPhase_def]
      push_cast
      rw [add_mul, Complex.exp_add, show (-(modTwoPi (g.k0 * g.dr * ((mx : ℝ) * a1 +
        (my : ℝ) * a2)) : ℂ)) * Complex.I = -((modTwoPi (g.k0 * g.dr * ((mx : ℝ) * a1 +
        (my : ℝ) * a2)) : ℂ) * Complex.I) by ring, cexp_neg_modTwoPi_mul_I,
        ← Complex.exp_add]
      simp
    simp only [hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcx : g.xIndices.card = g.mx := by
      rw [LisbtArray.xIndices_def, LisbtArray.mx_def, Int.card_Icc]
      omega
    have hcy : g.yIndices.card = g.my := by
      rw [LisbtArray.yIndices_def, LisbtArray.my_def, Int.card_Icc]
      omega
    rw [hcx, hcy]
    push_cast
    ring
  rw [hsum, Complex.norm_mul, Complex.norm_mul]
  have harg : -((g.k0 * d0 : ℝ) : ℂ) * Complex.I = ((-(g.k0 * d0) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hpre_nn : 0 ≤ √(F : ℝ) * g.lam / (4 * Real.pi * d0) := by positivity
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hpre_nn,
    Complex.norm_natCast]
  push_cast
  ring

/-- Equation (19) optimality: `optimalFarPhase` maximizes `‖G^{(ff)}(β)‖`. -/
theorem norm_farFieldChannel_le_optimal (g : LisbtArray) (F : ℝ≥0) {d0 : ℝ} (hd0 : 0 < d0)
    (a1 a2 : ℝ) (β : ℤ → ℤ → ℝ) :
    ‖farFieldChannel g F d0 a1 a2 β‖ ≤
      ‖farFieldChannel g F d0 a1 a2 (optimalFarPhase g a1 a2)‖ := by
  have hlam : 0 ≤ g.lam := g.hlam.le
  have hpre_nn : 0 ≤ √(F : ℝ) * g.lam / (4 * Real.pi * d0) := by positivity
  rw [norm_farFieldChannel_optimal g F hd0, farFieldChannel_def, Complex.norm_mul, Complex.norm_mul]
  have harg : -((g.k0 * d0 : ℝ) : ℂ) * Complex.I = ((-(g.k0 * d0) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hpre_nn]
  refine mul_le_mul_of_nonneg_left ?_ hpre_nn
  have hsum : ‖∑ mx ∈ g.xIndices, ∑ my ∈ g.yIndices,
      Complex.exp (((g.k0 * g.dr * ((mx : ℝ) * a1 + (my : ℝ) * a2) +
        β mx my : ℝ) : ℂ) * Complex.I)‖ ≤ (g.mx * g.my : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ mx ∈ g.xIndices, ‖∑ my ∈ g.yIndices,
          Complex.exp (((g.k0 * g.dr * ((mx : ℝ) * a1 + (my : ℝ) * a2) +
            β mx my : ℝ) : ℂ) * Complex.I)‖
          ≤ ∑ _mx ∈ g.xIndices, (g.my : ℝ) := by
            refine Finset.sum_le_sum fun mx _ ↦ (norm_sum_le _ _).trans ?_
            have h1 : ∑ my ∈ g.yIndices,
                ‖Complex.exp (((g.k0 * g.dr * ((mx : ℝ) * a1 + (my : ℝ) * a2) +
                  β mx my : ℝ) : ℂ) * Complex.I)‖ = (g.my : ℝ) := by
              simp only [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hcy : g.yIndices.card = g.my := by
                rw [LisbtArray.yIndices_def, LisbtArray.my_def, Int.card_Icc]
                omega
              rw [hcy]
            exact h1.le
      _ = (g.mx * g.my : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcx : g.xIndices.card = g.mx := by
              rw [LisbtArray.xIndices_def, LisbtArray.mx_def, Int.card_Icc]
              omega
            rw [hcx]
  exact hsum

private lemma norm_cexp_mul_I_sub_cexp_mul_I_le (u v : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - Complex.exp ((v : ℂ) * Complex.I)‖ ≤ |u - v| := by
  have hfac : Complex.exp ((u : ℂ) * Complex.I) - Complex.exp ((v : ℂ) * Complex.I) =
      Complex.exp ((v : ℂ) * Complex.I) * (Complex.exp (((u - v : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [hfac, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set t : ℝ := u - v
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ t ^ 2 := by
    have hre : (Complex.exp ((t : ℂ) * Complex.I) - 1).re = Real.cos t - 1 := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp ((t : ℂ) * Complex.I) - 1).im = Real.sin t := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul (t / 2)
      have hsc := Real.cos_sq_add_sin_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      linarith
    have htrig : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        4 * Real.sin (t / 2) ^ 2 := by
      have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      calc
        (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t
            = (Real.cos t ^ 2 + Real.sin t ^ 2) + 1 - 2 * Real.cos t := by ring
        _ = 2 * (1 - Real.cos t) := by rw [hsc]; ring
        _ = 4 * Real.sin (t / 2) ^ 2 := by rw [hcos]; ring
    rw [htrig]
    have hsin : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    linarith
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (abs_nonneg t), sq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma norm_elementChannel_sub_farField_term_le (g : LisbtArray) (F : ℝ≥0) {d0 d dLin : ℝ}
    (hd0_pos : 0 < d0) (hd_pos : 0 < d) (hden_pos : 0 < 2 * d0 - g.diag)
    (hdist_diff : |d - d0| ≤ g.diag / 2)
    (hphase_diff : |(-g.k0 * d) - (-g.k0 * dLin)| ≤
      g.k0 * (9 * g.diagSq / (16 * d0) + g.diagSq / (8 * d0))) (β : ℝ) :
    ‖Complex.exp ((β : ℂ) * Complex.I) * elementChannel g F d -
      Complex.exp ((β : ℂ) * Complex.I) *
        (((g.lam * √(F : ℝ) / (4 * Real.pi * d0) : ℝ) : ℂ) *
          Complex.exp (-((g.k0 * dLin : ℝ) : ℂ) * Complex.I))‖ ≤
      (g.lam * √(F : ℝ) / (4 * Real.pi)) *
        (g.diag / (d0 * (2 * d0 - g.diag)) +
          (g.k0 * (9 * g.diagSq / (16 * d0) + g.diagSq / (8 * d0))) / d0) := by
  have hlam : 0 ≤ g.lam := g.hlam.le
  have hd_lower : (2 * d0 - g.diag) / 2 ≤ d := by linarith [(abs_le.mp hdist_diff).1]
  have hinv_diff : |1 / d - 1 / d0| ≤ g.diag / (d0 * (2 * d0 - g.diag)) := by
    have hdiv : 1 / d - 1 / d0 = (d0 - d) / (d * d0) := by
      field_simp [hd_pos.ne', hd0_pos.ne']
    rw [hdiv, abs_div, abs_sub_comm, abs_of_pos (mul_pos hd_pos hd0_pos)]
    have hprod : (d0 * (2 * d0 - g.diag)) / 2 ≤ d * d0 := by
      rw [show (d0 * (2 * d0 - g.diag)) / 2 = ((2 * d0 - g.diag) / 2) * d0 by ring]
      exact mul_le_mul_of_nonneg_right hd_lower hd0_pos.le
    have hhalf : 0 < (d0 * (2 * d0 - g.diag)) / 2 := by positivity
    calc
      |d - d0| / (d * d0) ≤ (g.diag / 2) / ((d0 * (2 * d0 - g.diag)) / 2) :=
          div_le_div₀ (half_pos g.diag_pos).le hdist_diff hhalf hprod
      _ = g.diag / (d0 * (2 * d0 - g.diag)) := by
          field_simp [hd0_pos.ne', hden_pos.ne']
  rw [← mul_sub, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, elementChannel_def]
  set C : ℝ := g.lam * √(F : ℝ) / (4 * Real.pi)
  have hC_nn : 0 ≤ C := by positivity
  have hsplit : ((g.lam * √(F : ℝ) / (4 * Real.pi * d) : ℝ) : ℂ) *
        Complex.exp (-((g.k0 * d : ℝ) : ℂ) * Complex.I) -
      ((g.lam * √(F : ℝ) / (4 * Real.pi * d0) : ℝ) : ℂ) *
        Complex.exp (-((g.k0 * dLin : ℝ) : ℂ) * Complex.I) =
      (C : ℂ) * ((((1 / d - 1 / d0 : ℝ) : ℂ) *
          Complex.exp (-((g.k0 * d : ℝ) : ℂ) * Complex.I)) +
        ((1 / d0 : ℝ) : ℂ) * (Complex.exp (((-g.k0 * d : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-g.k0 * dLin : ℝ) : ℂ) * Complex.I))) := by
    have hc1 : ((g.lam * √(F : ℝ) / (4 * Real.pi * d) : ℝ) : ℂ) =
        (C : ℂ) * ((1 / d : ℝ) : ℂ) := by
      dsimp only [C]
      push_cast
      ring
    have hc2 : ((g.lam * √(F : ℝ) / (4 * Real.pi * d0) : ℝ) : ℂ) =
        (C : ℂ) * ((1 / d0 : ℝ) : ℂ) := by
      dsimp only [C]
      push_cast
      ring
    rw [hc1, hc2]
    push_cast
    ring_nf
  rw [hsplit, Complex.norm_mul, Complex.norm_of_nonneg hC_nn]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hC_nn
  have h1 : ‖((1 / d - 1 / d0 : ℝ) : ℂ) *
      Complex.exp (-((g.k0 * d : ℝ) : ℂ) * Complex.I)‖ ≤
      g.diag / (d0 * (2 * d0 - g.diag)) := by
    have harg1 : -((g.k0 * d : ℝ) : ℂ) * Complex.I = ((-(g.k0 * d) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [Complex.norm_mul, harg1, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact hinv_diff
  have h2 : ‖((1 / d0 : ℝ) : ℂ) * (Complex.exp (((-g.k0 * d : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-g.k0 * dLin : ℝ) : ℂ) * Complex.I))‖ ≤
      (g.k0 * (9 * g.diagSq / (16 * d0) + g.diagSq / (8 * d0))) / d0 := by
    rw [Complex.norm_mul, Complex.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right
      ((norm_cexp_mul_I_sub_cexp_mul_I_le _ _).trans hphase_diff) hd0_pos.le
  exact add_le_add h1 h2

/-- Quantitative error bound between the exact channel `arrayChannel` and the far-field
channel `farFieldChannel` (connecting Equation (2) to Equation (18)) when `2 * D_ITS ≤ d₀`. -/
theorem norm_arrayChannel_sub_farFieldChannel_le (g : LisbtArray) (F : ℝ≥0) {d0 : ℝ}
    (hd0 : 2 * g.diag ≤ d0) (theta phi : ℝ) (β : ℤ → ℤ → ℝ) :
    ‖arrayChannel g (fun _ _ ↦ F) (elementDist g d0 theta phi) β -
        farFieldChannel g F d0 (alpha1 theta phi) (alpha2 theta phi) β‖ ≤
      (g.mx * g.my : ℝ) * (g.lam * √(F : ℝ) / (4 * Real.pi)) *
        (g.diag / (d0 * (2 * d0 - g.diag)) +
          (g.k0 * (9 * g.diagSq / (16 * d0) + g.diagSq / (8 * d0))) / d0) := by
  have hd0_pos : 0 < d0 := lt_of_lt_of_le (mul_pos two_pos g.diag_pos) hd0
  have hgt_half : g.diag / 2 < d0 := by linarith [g.diag_pos]
  have hden_pos : 0 < 2 * d0 - g.diag := by linarith [g.diag_pos]
  have hlam : 0 ≤ g.lam := g.hlam.le
  rw [arrayChannel_def, farFieldChannel_def]
  have hfac : ((√(F : ℝ) * g.lam / (4 * Real.pi * d0) : ℝ) : ℂ) *
      Complex.exp (-((g.k0 * d0 : ℝ) : ℂ) * Complex.I) *
      ∑ mx ∈ g.xIndices, ∑ my ∈ g.yIndices,
        Complex.exp (((g.k0 * g.dr * ((mx : ℝ) * alpha1 theta phi +
          (my : ℝ) * alpha2 theta phi) + β mx my : ℝ) : ℂ) * Complex.I) =
      ∑ mx ∈ g.xIndices, ∑ my ∈ g.yIndices,
        Complex.exp (((β mx my : ℝ) : ℂ) * Complex.I) *
          (((g.lam * √(F : ℝ) / (4 * Real.pi * d0) : ℝ) : ℂ) *
            Complex.exp (-((g.k0 * (d0 - g.dr * ((mx : ℝ) * alpha1 theta phi +
              (my : ℝ) * alpha2 theta phi)) : ℝ) : ℂ) * Complex.I)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun mx _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun my _ ↦ ?_
    have hsc : √(F : ℝ) * g.lam / (4 * Real.pi * d0) =
        g.lam * √(F : ℝ) / (4 * Real.pi * d0) := by ring
    rw [hsc]
    set S : ℂ := ((g.lam * √(F : ℝ) / (4 * Real.pi * d0) : ℝ) : ℂ)
    have hexp : Complex.exp (-((g.k0 * d0 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((g.k0 * g.dr * ((mx : ℝ) * alpha1 theta phi +
          (my : ℝ) * alpha2 theta phi) + β mx my : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((β mx my : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((g.k0 * (d0 - g.dr * ((mx : ℝ) * alpha1 theta phi +
            (my : ℝ) * alpha2 theta phi)) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      S * Complex.exp (-((g.k0 * d0 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((g.k0 * g.dr * ((mx : ℝ) * alpha1 theta phi +
            (my : ℝ) * alpha2 theta phi) + β mx my : ℝ) : ℂ) * Complex.I)
          = S * (Complex.exp (-((g.k0 * d0 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((g.k0 * g.dr * ((mx : ℝ) * alpha1 theta phi +
                (my : ℝ) * alpha2 theta phi) + β mx my : ℝ) : ℂ) * Complex.I)) := by ring
      _ = S * (Complex.exp (((β mx my : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((g.k0 * (d0 - g.dr * ((mx : ℝ) * alpha1 theta phi +
                (my : ℝ) * alpha2 theta phi)) : ℝ) : ℂ) * Complex.I)) := by rw [hexp]
      _ = Complex.exp (((β mx my : ℝ) : ℂ) * Complex.I) *
            (S * Complex.exp (-((g.k0 * (d0 - g.dr * ((mx : ℝ) * alpha1 theta phi +
              (my : ℝ) * alpha2 theta phi)) : ℝ) : ℂ) * Complex.I)) := by ring
  rw [hfac, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ mx ∈ g.xIndices, ∀ my ∈ g.yIndices,
      ‖Complex.exp (((β mx my : ℝ) : ℂ) * Complex.I) *
        elementChannel g F (elementDist g d0 theta phi mx my) -
        Complex.exp (((β mx my : ℝ) : ℂ) * Complex.I) *
          (((g.lam * √(F : ℝ) / (4 * Real.pi * d0) : ℝ) : ℂ) *
            Complex.exp (-((g.k0 * (d0 - g.dr * ((mx : ℝ) * alpha1 theta phi +
              (my : ℝ) * alpha2 theta phi)) : ℝ) : ℂ) * Complex.I))‖ ≤
      (g.lam * √(F : ℝ) / (4 * Real.pi)) *
        (g.diag / (d0 * (2 * d0 - g.diag)) +
          (g.k0 * (9 * g.diagSq / (16 * d0) + g.diagSq / (8 * d0))) / d0) := by
    intro mx hmx my hmy
    have hd_pos : 0 < elementDist g d0 theta phi mx my :=
      elementDist_pos_of_lt hgt_half theta phi hmx hmy
    have hdist_diff : |elementDist g d0 theta phi mx my - d0| ≤ g.diag / 2 := by
      rw [elementDist_def]
      calc
        |dist (userPos d0 theta phi) (elementPos g mx my) - d0|
            = |dist (elementPos g mx my) (userPos d0 theta phi) -
                dist 0 (userPos d0 theta phi)| := by
              rw [dist_comm (userPos d0 theta phi), dist_zero_left, norm_userPos hd0_pos.le]
        _ ≤ dist (elementPos g mx my) 0 := abs_dist_sub_le _ _ _
        _ = ‖elementPos g mx my‖ := dist_zero_right _
        _ ≤ g.diag / 2 := by
            have hsq : ‖elementPos g mx my‖ ^ 2 ≤ (g.diag / 2) ^ 2 := by
              rw [norm_sq_elementPos]
              calc
                g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) ≤ g.diagSq / 4 :=
                    array_radius_sq_le g hmx hmy
                _ = (g.diag / 2) ^ 2 := by rw [← g.diag_sq]; ring
            rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_pos (half_pos g.diag_pos), ← sq_le_sq]
            exact hsq
    have hphase_diff : |(-g.k0 * elementDist g d0 theta phi mx my) -
        (-g.k0 * (d0 - g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi)))| ≤
        g.k0 * (9 * g.diagSq / (16 * d0) + g.diagSq / (8 * d0)) := by
      set dLin := d0 - g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi)
      have hsub : (-g.k0 * elementDist g d0 theta phi mx my) - (-g.k0 * dLin) =
          -g.k0 * ((elementDist g d0 theta phi mx my -
              farFieldApproxDist g d0 (alpha1 theta phi) (alpha2 theta phi) mx my) +
            (farFieldApproxDist g d0 (alpha1 theta phi) (alpha2 theta phi) mx my - dLin)) := by
        ring
      rw [hsub, abs_mul, abs_neg, abs_of_pos g.k0_pos]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) g.k0_pos.le
      · exact abs_elementDist_sub_farFieldApproxDist_le g hd0 theta phi hmx hmy
      · have hq : farFieldApproxDist g d0 (alpha1 theta phi) (alpha2 theta phi) mx my - dLin =
            g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / (2 * d0) := by
          rw [farFieldApproxDist_def]
          ring
        rw [hq, abs_of_nonneg (by positivity)]
        calc
          g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) / (2 * d0)
              ≤ (g.diagSq / 4) / (2 * d0) :=
                div_le_div_of_nonneg_right (array_radius_sq_le g hmx hmy) (by positivity)
          _ = g.diagSq / (8 * d0) := by ring
    exact norm_elementChannel_sub_farField_term_le g F hd0_pos hd_pos hden_pos
      hdist_diff hphase_diff (β mx my)
  calc
    ∑ mx ∈ g.xIndices, ‖∑ my ∈ g.yIndices,
        Complex.exp (((β mx my : ℝ) : ℂ) * Complex.I) *
          elementChannel g F (elementDist g d0 theta phi mx my) -
        ∑ my ∈ g.yIndices,
          Complex.exp (((β mx my : ℝ) : ℂ) * Complex.I) *
            (((g.lam * √(F : ℝ) / (4 * Real.pi * d0) : ℝ) : ℂ) *
              Complex.exp (-((g.k0 * (d0 - g.dr * ((mx : ℝ) * alpha1 theta phi +
                (my : ℝ) * alpha2 theta phi)) : ℝ) : ℂ) * Complex.I))‖
        ≤ ∑ mx ∈ g.xIndices, ∑ my ∈ g.yIndices,
            (g.lam * √(F : ℝ) / (4 * Real.pi)) *
              (g.diag / (d0 * (2 * d0 - g.diag)) +
                (g.k0 * (9 * g.diagSq / (16 * d0) + g.diagSq / (8 * d0))) / d0) := by
          refine Finset.sum_le_sum fun mx hmx ↦ ?_
          rw [← Finset.sum_sub_distrib]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun my hmy ↦ hterm mx hmx my hmy)
    _ = (g.mx * g.my : ℝ) * (g.lam * √(F : ℝ) / (4 * Real.pi)) *
          (g.diag / (d0 * (2 * d0 - g.diag)) +
            (g.k0 * (9 * g.diagSq / (16 * d0) + g.diagSq / (8 * d0))) / d0) := by
          have hcx : g.xIndices.card = g.mx := by
            rw [LisbtArray.xIndices_def, LisbtArray.mx_def, Int.card_Icc]; omega
          have hcy : g.yIndices.card = g.my := by
            rw [LisbtArray.yIndices_def, LisbtArray.my_def, Int.card_Icc]; omega
          simp only [Finset.sum_const, nsmul_eq_mul, hcx, hcy]
          ring

/-! ### 3. Lemma 1 and Appendix A: Linear Phase Shift Closed Form (Eq. (20)–(21), (56)–(59)) -/

/-- Equation (20) of the paper: linear phase shift across the LISBT elements parameterized by
`(β₁, β₂)`. -/
noncomputable def linearPhase (g : LisbtArray) (b1 b2 : ℝ) (mx my : ℤ) : ℝ :=
  -modTwoPi (g.k0 * g.dr * ((mx : ℝ) * b1 + (my : ℝ) * b2))

theorem linearPhase_def (g : LisbtArray) (b1 b2 : ℝ) (mx my : ℤ) :
    linearPhase g b1 b2 mx my = -modTwoPi (g.k0 * g.dr * ((mx : ℝ) * b1 + (my : ℝ) * b2)) := by
  rfl

private lemma fourier_two_pi (k : ℤ) (a : ℝ) :
    fourier k (a : AddCircle (2 * Real.pi)) = Complex.exp (((k : ℤ) : ℝ) * a * Complex.I) := by
  rw [fourier_coe_apply]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  congr 1
  field_simp [hpi]
  push_cast
  ring

/-- Equation (58) cleared-denominator form: trigonometric identity for the symmetric exponential
sum over `[-h, h]` (`M = 2 * h + 1`), proved via `AddCircle.circleDirichletKernel`. -/
theorem mul_sin_sum_Icc_exp_mul_I (h : ℕ) (a : ℝ) :
    (Real.sin (a / 2) : ℂ) *
        ∑ m ∈ Finset.Icc (-(h : ℤ)) h, Complex.exp (((m : ℤ) : ℝ) * a * Complex.I) =
      Real.sin (((2 * h + 1 : ℕ) : ℝ) * a / 2) := by
  have hsum : (∑ m ∈ Finset.Icc (-(h : ℤ)) h, Complex.exp (((m : ℤ) : ℝ) * a * Complex.I)) =
      AddCircle.circleDirichletKernel (T := 2 * Real.pi) h a := by
    rw [AddCircle.circleDirichletKernel_def]
    exact Finset.sum_congr rfl fun m _ ↦ (fourier_two_pi m a).symm
  rw [hsum]
  have hid := AddCircle.sin_mul_circleDirichletKernel_coe (T := 2 * Real.pi) h a
  have harg1 : Real.pi * a / (2 * Real.pi) = a / 2 := by
    field_simp [Real.pi_ne_zero]
  have harg2 : (2 * (h : ℝ) + 1) * Real.pi * a / (2 * Real.pi) =
      ((2 * h + 1 : ℕ) : ℝ) * a / 2 := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [harg1, harg2] at hid
  exact hid

/-- Equation (58) of the paper: closed-form trigonometric quotient for the symmetric
exponential sum when `sin (a / 2) ≠ 0`. -/
theorem sum_Icc_exp_mul_I_eq_div (h : ℕ) {a : ℝ} (ha : Real.sin (a / 2) ≠ 0) :
    ∑ m ∈ Finset.Icc (-(h : ℤ)) h, Complex.exp (((m : ℤ) : ℝ) * a * Complex.I) =
      ((Real.sin (((2 * h + 1 : ℕ) : ℝ) * a / 2) / Real.sin (a / 2) : ℝ) : ℂ) := by
  have hac : (Real.sin (a / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  apply mul_left_cancel₀ hac
  rw [mul_sin_sum_Icc_exp_mul_I, Complex.ofReal_div, mul_div_cancel₀ _ hac]

/-- Removable singularity value of the symmetric exponential sum when `sin (a / 2) = 0`. -/
theorem sum_Icc_exp_mul_I_eq_of_sin_eq_zero (h : ℕ) {a : ℝ} (ha : Real.sin (a / 2) = 0) :
    ∑ m ∈ Finset.Icc (-(h : ℤ)) h, Complex.exp (((m : ℤ) : ℝ) * a * Complex.I) =
      ((2 * h + 1 : ℕ) : ℂ) := by
  rcases Real.sin_eq_zero_iff.mp ha with ⟨k, hk⟩
  have hterm : ∀ m : ℤ, Complex.exp (((m : ℤ) : ℝ) * a * Complex.I) = 1 := by
    intro m
    have ha_eq : a = 2 * (k : ℝ) * Real.pi := by linarith
    rw [ha_eq]
    have hmul : (((m : ℤ) : ℝ) : ℂ) * ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
        (((m * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      push_cast; ring
    rw [hmul]
    exact Complex.exp_int_mul_two_pi_mul_I (m * k)
  simp only [hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  have hcard : ((h : ℤ) + 1 - -(h : ℤ)).toNat = 2 * h + 1 := by omega
  rw [hcard]

/-- Equations (56)–(57) of Appendix A: under `linearPhase g b1 b2`, the far-field channel double
sum factors into 1D `x`- and `y`-sums. -/
theorem farFieldChannel_linearPhase_factor (g : LisbtArray) (F : ℝ≥0) (d0 a1 a2 b1 b2 : ℝ) :
    farFieldChannel g F d0 a1 a2 (linearPhase g b1 b2) =
      ((√(F : ℝ) * g.lam / (4 * Real.pi * d0) : ℝ) : ℂ) *
        Complex.exp (-((g.k0 * d0 : ℝ) : ℂ) * Complex.I) *
        (∑ mx ∈ g.xIndices,
          Complex.exp (((mx : ℤ) : ℝ) * ((g.k0 * g.dr * (a1 - b1) : ℝ) : ℂ) * Complex.I)) *
        (∑ my ∈ g.yIndices,
          Complex.exp (((my : ℤ) : ℝ) * ((g.k0 * g.dr * (a2 - b2) : ℝ) : ℂ) * Complex.I)) := by
  rw [farFieldChannel_def, mul_assoc (_ * _)]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun mx _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun my _ ↦ ?_
  rw [linearPhase_def]
  push_cast
  rw [add_mul, Complex.exp_add, show (-(modTwoPi (g.k0 * g.dr * ((mx : ℝ) * b1 +
    (my : ℝ) * b2)) : ℂ)) * Complex.I = -((modTwoPi (g.k0 * g.dr * ((mx : ℝ) * b1 +
    (my : ℝ) * b2)) : ℂ) * Complex.I) by ring, cexp_neg_modTwoPi_mul_I,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Lemma 1** (Equations (21) and (59)): closed-form Dirichlet-quotient evaluation of
`farFieldChannel` under `linearPhase` when neither denominator sine vanishes. -/
theorem farFieldChannel_linearPhase_eq (g : LisbtArray) (F : ℝ≥0) (d0 a1 a2 b1 b2 : ℝ)
    (hx : Real.sin (g.k0 * g.dr / 2 * (a1 - b1)) ≠ 0)
    (hy : Real.sin (g.k0 * g.dr / 2 * (a2 - b2)) ≠ 0) :
    farFieldChannel g F d0 a1 a2 (linearPhase g b1 b2) =
      ((√(F : ℝ) * g.lam / (4 * Real.pi * d0) : ℝ) : ℂ) *
        Complex.exp (-((g.k0 * d0 : ℝ) : ℂ) * Complex.I) *
        ((Real.sin (g.k0 * g.lx / 2 * (a1 - b1)) /
          Real.sin (g.k0 * g.dr / 2 * (a1 - b1)) : ℝ) : ℂ) *
        ((Real.sin (g.k0 * g.ly / 2 * (a2 - b2)) /
          Real.sin (g.k0 * g.dr / 2 * (a2 - b2)) : ℝ) : ℂ) := by
  rw [farFieldChannel_linearPhase_factor]
  have hx' : Real.sin ((g.k0 * g.dr * (a1 - b1)) / 2) ≠ 0 := by
    simpa [mul_div_assoc, mul_comm, mul_assoc] using hx
  have hy' : Real.sin ((g.k0 * g.dr * (a2 - b2)) / 2) ≠ 0 := by
    simpa [mul_div_assoc, mul_comm, mul_assoc] using hy
  have hsx := sum_Icc_exp_mul_I_eq_div g.hx hx'
  have hsy := sum_Icc_exp_mul_I_eq_div g.hy hy'
  rw [LisbtArray.xIndices_def, LisbtArray.yIndices_def, hsx, hsy]
  congr 1
  · congr 1
    rw [LisbtArray.lx_def, LisbtArray.mx_def]
    congr 1
    ring
  · rw [LisbtArray.ly_def, LisbtArray.my_def]
    congr 1
    ring

/-! ### 4. Continuous-Aperture Limit and Sinc Channel Model (Eq. (22)) -/

/-- Normalized 1D continuous-aperture array factor for `M = 2h + 1` elements spanning length `L`. -/
noncomputable def arrayFactor (h : ℕ) (L c : ℝ) : ℝ :=
  (∑ m ∈ Finset.Icc (-(h : ℤ)) h,
    Complex.exp (((m : ℤ) : ℝ) * ((2 * (L / (2 * (h : ℝ) + 1)) * c : ℝ) : ℂ) * Complex.I)).re /
    (2 * (h : ℝ) + 1)

theorem arrayFactor_def (h : ℕ) (L c : ℝ) :
    arrayFactor h L c = (∑ m ∈ Finset.Icc (-(h : ℤ)) h,
      Complex.exp (((m : ℤ) : ℝ) * ((2 * (L / (2 * (h : ℝ) + 1)) * c : ℝ) : ℂ) * Complex.I)).re /
      (2 * (h : ℝ) + 1) := by rfl

/-- Equation (22) limit: as the discretization `2h + 1 → ∞` (`d_r = L / (2h + 1) → 0`), the
normalized array factor converges to `Real.sinc (L * c)`. -/
theorem tendsto_arrayFactor_sinc (L c : ℝ) :
    Tendsto (fun h : ℕ ↦ arrayFactor h L c) atTop (𝓝 (Real.sinc (L * c))) := by
  by_cases hLc : L * c = 0
  · have hzero : ∀ h : ℕ, arrayFactor h L c = 1 := by
      intro h
      rw [arrayFactor_def]
      have harg : (2 * (L / (2 * (h : ℝ) + 1)) * c) = 0 := by
        calc
          2 * (L / (2 * (h : ℝ) + 1)) * c = (2 / (2 * (h : ℝ) + 1)) * (L * c) := by ring
          _ = 0 := by rw [hLc, mul_zero]
      rw [harg]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, Complex.natCast_re, Int.card_Icc]
      have hcard : ((h : ℤ) + 1 - -(h : ℤ)).toNat = 2 * h + 1 := by omega
      rw [hcard]
      push_cast
      have hpos : (2 * (h : ℝ) + 1) ≠ 0 := by positivity
      exact div_self hpos
    simp only [hzero, hLc, Real.sinc_zero, tendsto_const_nhds]
  · have htend : Tendsto (fun h : ℕ ↦ (L / (2 * (h : ℝ) + 1)) * c) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun h : ℕ ↦ (L * c) / (2 * (h : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
      simpa [div_mul_eq_mul_div] using hdiv
    have hlt : ∀ᶠ (h : ℕ) in atTop, |(L / (2 * (h : ℝ) + 1)) * c| < Real.pi :=
      (htend.eventually (Metric.ball_mem_nhds 0 Real.pi_pos)).mono fun h hh ↦ by
        rw [Real.dist_eq, sub_zero] at hh
        exact hh
    have hne0 : ∀ᶠ (h : ℕ) in atTop, (L / (2 * (h : ℝ) + 1)) * c ≠ 0 :=
      Eventually.of_forall fun h : ℕ ↦ by
        have hpos : (2 * (h : ℝ) + 1) ≠ 0 := by positivity
        rw [div_mul_eq_mul_div]
        exact div_ne_zero hLc hpos
    have heq : ∀ᶠ (h : ℕ) in atTop,
        arrayFactor h L c = Real.sinc (L * c) / Real.sinc ((L / (2 * (h : ℝ) + 1)) * c) := by
      filter_upwards [hlt, hne0] with h hpi hne
      have hsin : Real.sin ((2 * (L / (2 * (h : ℝ) + 1)) * c) / 2) ≠ 0 := by
        rw [show (2 * (L / (2 * (h : ℝ) + 1)) * c) / 2 =
            (L / (2 * (h : ℝ) + 1)) * c by ring]
        rcases lt_trichotomy ((L / (2 * (h : ℝ) + 1)) * c) 0 with hneg | hz | hpos
        · have hneg' : 0 < -((L / (2 * (h : ℝ) + 1)) * c) := neg_pos.mpr hneg
          have hlt' : -((L / (2 * (h : ℝ) + 1)) * c) < Real.pi := neg_lt.mp (abs_lt.mp hpi).1
          have hs := (Real.sin_pos_of_pos_of_lt_pi hneg' hlt').ne'
          rw [← neg_neg ((L / (2 * (h : ℝ) + 1)) * c), Real.sin_neg]
          exact neg_ne_zero.mpr hs
        · exact absurd hz hne
        · exact (Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.mp hpi).2).ne'
      have hs := sum_Icc_exp_mul_I_eq_div h hsin
      rw [arrayFactor_def]
      have hs' : (∑ m ∈ Finset.Icc (-(h : ℤ)) h,
          Complex.exp (((m : ℤ) : ℝ) * ((2 * (L / (2 * (h : ℝ) + 1)) * c : ℝ) : ℂ) *
            Complex.I)) =
          ((Real.sin (((2 * h + 1 : ℕ) : ℝ) * (2 * (L / (2 * (h : ℝ) + 1)) * c) / 2) /
            Real.sin ((2 * (L / (2 * (h : ℝ) + 1)) * c) / 2) : ℝ) : ℂ) := hs
      rw [hs', Complex.ofReal_re]
      have ha1 : ((2 * h + 1 : ℕ) : ℝ) * (2 * (L / (2 * (h : ℝ) + 1)) * c) / 2 = L * c := by
        push_cast
        have hnz : (2 * (h : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hnz]
      have ha2 : (2 * (L / (2 * (h : ℝ) + 1)) * c) / 2 = (L / (2 * (h : ℝ) + 1)) * c := by
        ring
      rw [ha1, ha2, Real.sinc_of_ne_zero hLc, Real.sinc_of_ne_zero hne]
      have hnz : (2 * (h : ℝ) + 1) ≠ 0 := by positivity
      have hL : L ≠ 0 := left_ne_zero_of_mul hLc
      have hc : c ≠ 0 := right_ne_zero_of_mul hLc
      field_simp [hnz, hL, hc]
    have hlim_denom : Tendsto (fun h : ℕ ↦ Real.sinc ((L / (2 * (h : ℝ) + 1)) * c))
        atTop (𝓝 1) := by
      have hcomp : Tendsto (Real.sinc ∘ fun h : ℕ ↦ (L / (2 * (h : ℝ) + 1)) * c)
          atTop (𝓝 (Real.sinc 0)) :=
        Real.continuous_sinc.continuousAt.tendsto.comp htend
      simpa [Function.comp_def, Real.sinc_zero] using hcomp
    have hlim_div :=
      Tendsto.div (tendsto_const_nhds (x := Real.sinc (L * c))) hlim_denom one_ne_zero
    rw [div_one] at hlim_div
    exact hlim_div.congr' (heq.mono fun _ h ↦ h.symm)

/-- Equation (22) of the paper: continuous-aperture far-field sinc channel `G^{(ff)}(β₁, β₂)`. -/
noncomputable def farFieldSincChannel (g : LisbtArray) (F : ℝ≥0) (d0 a1 a2 b1 b2 : ℝ) : ℂ :=
  ((√(F : ℝ) * g.lam / (4 * Real.pi * d0) : ℝ) : ℂ) *
    Complex.exp (-((g.k0 * d0 : ℝ) : ℂ) * Complex.I) *
    (((g.mx : ℝ) * (g.my : ℝ) *
      Real.sinc (g.k0 * g.lx / 2 * (a1 - b1)) *
      Real.sinc (g.k0 * g.ly / 2 * (a2 - b2)) : ℝ) : ℂ)

theorem farFieldSincChannel_def (g : LisbtArray) (F : ℝ≥0) (d0 a1 a2 b1 b2 : ℝ) :
    farFieldSincChannel g F d0 a1 a2 b1 b2 =
      ((√(F : ℝ) * g.lam / (4 * Real.pi * d0) : ℝ) : ℂ) *
        Complex.exp (-((g.k0 * d0 : ℝ) : ℂ) * Complex.I) *
        (((g.mx : ℝ) * (g.my : ℝ) *
          Real.sinc (g.k0 * g.lx / 2 * (a1 - b1)) *
          Real.sinc (g.k0 * g.ly / 2 * (a2 - b2)) : ℝ) : ℂ) := by rfl

private lemma abs_sinc_lt_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| < 1 := by
  wlog hpos : 0 < x generalizing x
  · have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
    simpa [Real.sinc_neg] using this (neg_ne_zero.mpr hx) (neg_pos.mpr hneg)
  rw [Real.sinc_of_ne_zero hx, abs_div, div_lt_one (abs_pos.mpr hx), abs_of_pos hpos]
  by_cases hx1 : x ≤ 1
  · have hsin_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.two_le_pi])
    rw [abs_of_pos hsin_pos]
    exact Real.sin_lt hpos
  · have hsin_le : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    linarith

lemma norm_farFieldSincChannel_eq (g : LisbtArray) (F : ℝ≥0) {d0 : ℝ} (hd0 : 0 < d0)
    (a1 a2 b1 b2 : ℝ) :
    ‖farFieldSincChannel g F d0 a1 a2 b1 b2‖ =
      (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) *
        |Real.sinc (g.k0 * g.lx / 2 * (a1 - b1))| *
        |Real.sinc (g.k0 * g.ly / 2 * (a2 - b2))| := by
  have hlam : 0 ≤ g.lam := g.hlam.le
  have hpre_nn : 0 ≤ √(F : ℝ) * g.lam / (4 * Real.pi * d0) := by positivity
  rw [farFieldSincChannel_def, Complex.norm_mul, Complex.norm_mul]
  have harg : -((g.k0 * d0 : ℝ) : ℂ) * Complex.I = ((-(g.k0 * d0) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hpre_nn,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (Nat.cast_pos.mpr g.mx_pos), abs_of_pos (Nat.cast_pos.mpr g.my_pos)]
  ring

/-- Global upper bound on `‖farFieldSincChannel‖`, attained at `(b1, b2) = (a1, a2)`. -/
theorem norm_farFieldSincChannel_le (g : LisbtArray) (F : ℝ≥0) {d0 : ℝ} (hd0 : 0 < d0)
    (a1 a2 b1 b2 : ℝ) :
    ‖farFieldSincChannel g F d0 a1 a2 b1 b2‖ ≤
      ‖farFieldSincChannel g F d0 a1 a2 a1 a2‖ := by
  have hlam : 0 ≤ g.lam := g.hlam.le
  have hmx_nn : (0 : ℝ) ≤ g.mx := Nat.cast_nonneg _
  have hmy_nn : (0 : ℝ) ≤ g.my := Nat.cast_nonneg _
  rw [norm_farFieldSincChannel_eq g F hd0, norm_farFieldSincChannel_eq g F hd0]
  simp only [sub_self, mul_zero, Real.sinc_zero, abs_one, mul_one]
  have h1 := Real.abs_sinc_le_one (g.k0 * g.lx / 2 * (a1 - b1))
  have h2 := Real.abs_sinc_le_one (g.k0 * g.ly / 2 * (a2 - b2))
  have hprod : |Real.sinc (g.k0 * g.lx / 2 * (a1 - b1))| *
      |Real.sinc (g.k0 * g.ly / 2 * (a2 - b2))| ≤ 1 := by
    calc
      |Real.sinc (g.k0 * g.lx / 2 * (a1 - b1))| *
          |Real.sinc (g.k0 * g.ly / 2 * (a2 - b2))|
          ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [mul_assoc (_ * _ * _)]
  calc
    (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) *
        (|Real.sinc (g.k0 * g.lx / 2 * (a1 - b1))| *
          |Real.sinc (g.k0 * g.ly / 2 * (a2 - b2))|)
        ≤ (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) := mul_one _

/-- Strict uniqueness of the maximizer of `‖farFieldSincChannel‖` (`β₁ = α₁` and `β₂ = α₂`). -/
theorem norm_farFieldSincChannel_eq_max_iff (g : LisbtArray) {F : ℝ≥0} (hF : 0 < F)
    {d0 : ℝ} (hd0 : 0 < d0) (a1 a2 b1 b2 : ℝ) :
    ‖farFieldSincChannel g F d0 a1 a2 b1 b2‖ = ‖farFieldSincChannel g F d0 a1 a2 a1 a2‖ ↔
      b1 = a1 ∧ b2 = a2 := by
  constructor
  · intro heq
    rw [norm_farFieldSincChannel_eq g F hd0, norm_farFieldSincChannel_eq g F hd0] at heq
    simp only [sub_self, mul_zero, Real.sinc_zero, abs_one, mul_one] at heq
    have hC : 0 < (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) := by
      have hF' : 0 < (F : ℝ) := hF
      have : 0 < √(F : ℝ) := Real.sqrt_pos.mpr hF'
      have : 0 < (g.mx : ℝ) := Nat.cast_pos.mpr g.mx_pos
      have : 0 < (g.my : ℝ) := Nat.cast_pos.mpr g.my_pos
      have := g.hlam
      positivity
    have hprod : |Real.sinc (g.k0 * g.lx / 2 * (a1 - b1))| *
        |Real.sinc (g.k0 * g.ly / 2 * (a2 - b2))| = 1 := by
      apply mul_left_cancel₀ hC.ne'
      linarith
    have h1 : |Real.sinc (g.k0 * g.lx / 2 * (a1 - b1))| = 1 := by
      have hle1 := Real.abs_sinc_le_one (g.k0 * g.lx / 2 * (a1 - b1))
      have hle2 := Real.abs_sinc_le_one (g.k0 * g.ly / 2 * (a2 - b2))
      nlinarith [abs_nonneg (Real.sinc (g.k0 * g.lx / 2 * (a1 - b1))),
        abs_nonneg (Real.sinc (g.k0 * g.ly / 2 * (a2 - b2)))]
    have h2 : |Real.sinc (g.k0 * g.ly / 2 * (a2 - b2))| = 1 := by
      rw [h1, one_mul] at hprod
      exact hprod
    have harg1 : g.k0 * g.lx / 2 * (a1 - b1) = 0 := by
      by_contra hne
      exact (abs_sinc_lt_one_of_ne_zero hne).ne h1
    have harg2 : g.k0 * g.ly / 2 * (a2 - b2) = 0 := by
      by_contra hne
      exact (abs_sinc_lt_one_of_ne_zero hne).ne h2
    have hkx : g.k0 * g.lx / 2 ≠ 0 := (div_pos (mul_pos g.k0_pos g.lx_pos) two_pos).ne'
    have hky : g.k0 * g.ly / 2 ≠ 0 := (div_pos (mul_pos g.k0_pos g.ly_pos) two_pos).ne'
    exact ⟨by linarith [(mul_eq_zero.mp harg1).resolve_left hkx],
      by linarith [(mul_eq_zero.mp harg2).resolve_left hky]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end Papers.arxiv_2112_02874

end
