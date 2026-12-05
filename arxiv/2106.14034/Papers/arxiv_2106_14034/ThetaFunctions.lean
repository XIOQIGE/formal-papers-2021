module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Ming Zhu, "An alternate circular
   summation formula of theta functions and its applications", arXiv:2106.14034,
   https://arxiv.org/abs/2106.14034. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Jacobi Theta Functions, Shift Relations, and Ramanujan Theta Product Identities

This module formalizes Section 1 of Jun-Ming Zhu, *An alternate circular summation formula of theta
functions and its applications* (`arXiv:2106.14034v1`, lines 61--175), under standard Lean axioms:
the nome $q = e^{2\pi i\tau}$ and fractional powers $q^r = e^{2\pi i r\tau}$, the four Jacobi theta
functions $\theta_1, \theta_2, \theta_3, \theta_4$ as bilateral `ℤ`-series, bridges to
`jacobiTheta₂`, holomorphy, parity, nonvanishing, Ramanujan's bilateral theta function $f(a, b)$ and
Jacobi triple product formulas, all sixteen half-period and full-period quasi-periodicity shifts,
and the theta and $q$-Pochhammer product identities for $\varphi(q)$ and $\psi(q)$.

## Main declarations

- `Papers.«arxiv-2106.14034».nome`, `Papers.«arxiv-2106.14034».nomePow`: modular nome and
  holomorphic fractional nome powers with exponent laws and upper-half-plane norm bounds.
- `Papers.«arxiv-2106.14034».theta1`--`Papers.«arxiv-2106.14034».theta4`: bilateral `ℤ`-series
  definitions, summability, `jacobiTheta₂` bridges, holomorphy, parity, and nonvanishing.
- `Papers.«arxiv-2106.14034».ramanujanF`, `Papers.«arxiv-2106.14034».ramanujanF_eq_qPochhammerInf`:
  Ramanujan's bilateral theta function $f(a, b)$ and triple product $(ab, -a, -b; ab)_\infty$.
- `Papers.«arxiv-2106.14034».theta1_eq_qPochhammerInf`--
  `Papers.«arxiv-2106.14034».theta4_eq_qPochhammerInf`: infinite product formulas for $\theta_k$.
- `Papers.«arxiv-2106.14034».theta1_add_pi`--
  `Papers.«arxiv-2106.14034».theta4_add_pi_mul_tau_div_two`: all sixteen quasi-periodicity shifts.
- `Papers.«arxiv-2106.14034».ramanujanPhi`, `Papers.«arxiv-2106.14034».ramanujanPsi`: Ramanujan's
  $\varphi(q)$ and $\psi(q)$ and their theta and infinite product evaluations at $\pm q$.

## Source correspondence

- `main.tex`, Section 1: line 62 (`nome`, `nomePow`), lines 65--86
  (`theta1`--`theta4`, summability, `jacobiTheta₂` bridges, holomorphy, parity, nonvanishing), lines
  99--112 (`\eqref{triple}`, `\eqref{thetap}`), lines 115--149 (`\eqref{pi}`, `\eqref{pitau}`,
  `\eqref{pi/2}`, `\eqref{pitau/2}`), and lines 152--174 (`\eqref{sf}`, `\eqref{ssf}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_14034

/-! ### 1. Nome and Holomorphic Fractional Nome Powers -/

/-- The modular nome $q = e^{2\pi i \tau}$ for $\tau \in \mathbb{C}$. -/
noncomputable def nome (τ : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)

/-- Holomorphic fractional nome power $q^r = e^{2\pi i r \tau}$ for $\tau, r \in \mathbb{C}$. -/
noncomputable def nomePow (τ r : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * r * τ)

/-- Defining exponential formula for `nome`. -/
theorem nome_def (τ : ℂ) : nome τ = Complex.exp (2 * Real.pi * Complex.I * τ) := rfl

/-- Defining exponential formula for `nomePow`. -/
theorem nomePow_def (τ r : ℂ) : nomePow τ r = Complex.exp (2 * Real.pi * Complex.I * r * τ) := rfl

/-- At exponent $r = 0$, the fractional nome power $q^0$ equals $1$. -/
@[simp, grind =] theorem nomePow_zero (τ : ℂ) : nomePow τ 0 = 1 := by simp [nomePow_def]

/-- At exponent $r = 1$, the fractional nome power $q^1$ equals `nome τ`. -/
@[simp, grind =] theorem nomePow_one (τ : ℂ) : nomePow τ 1 = nome τ := by
  simp [nomePow_def, nome_def]

/-- At a natural-number exponent $n \in \mathbb{N}$, `nomePow τ n` agrees with `nome τ ^ n`. -/
theorem nomePow_natCast (τ : ℂ) (n : ℕ) : nomePow τ (n : ℂ) = nome τ ^ n := by
  rw [nomePow_def, nome_def, ← Complex.exp_nat_mul]; congr 1; ring

/-- At an integer exponent $n \in \mathbb{Z}$, `nomePow τ n` agrees with `nome τ ^ n`. -/
theorem nomePow_intCast (τ : ℂ) (n : ℤ) : nomePow τ (n : ℂ) = nome τ ^ n := by
  rw [nomePow_def, nome_def, ← Complex.exp_int_mul]; congr 1; ring

/-- Addition of exponents in `nomePow` corresponds to multiplication: $q^{r + s} = q^r q^s$. -/
theorem nomePow_add (τ r s : ℂ) : nomePow τ (r + s) = nomePow τ r * nomePow τ s := by
  rw [nomePow_def, nomePow_def, nomePow_def, ← Complex.exp_add]; congr 1; ring

/-- Subtraction of exponents in `nomePow` corresponds to division: $q^{r - s} = q^r / q^s$. -/
theorem nomePow_sub (τ r s : ℂ) : nomePow τ (r - s) = nomePow τ r / nomePow τ s := by
  rw [nomePow_def, nomePow_def, nomePow_def, ← Complex.exp_sub]; congr 1; ring

/-- Negating the exponent in `nomePow` inverts the value: $q^{-r} = (q^r)^{-1}$. -/
theorem nomePow_neg (τ r : ℂ) : nomePow τ (-r) = (nomePow τ r)⁻¹ := by
  rw [nomePow_def, nomePow_def, ← Complex.exp_neg]; congr 1; ring

/-- Scaling the modular parameter $\tau$ by $c$ in `nomePow` scales the exponent by $c$. -/
theorem nomePow_mul_left (c τ r : ℂ) : nomePow (c * τ) r = nomePow τ (c * r) := by
  rw [nomePow_def, nomePow_def]; congr 1; ring

/-- The nome $q = e^{2\pi i \tau}$ is nonzero for every $\tau \in \mathbb{C}$. -/
theorem nome_ne_zero (τ : ℂ) : nome τ ≠ 0 := Complex.exp_ne_zero _

/-- Every fractional nome power $q^r = e^{2\pi i r \tau}$ is nonzero. -/
theorem nomePow_ne_zero (τ r : ℂ) : nomePow τ r ≠ 0 := Complex.exp_ne_zero _

/-- Norm formula $\lVert q^r \rVert = \exp(-2\pi\,\mathrm{Im}(r\tau))$ on $\mathbb{C}$. -/
theorem norm_nomePow (τ r : ℂ) : ‖nomePow τ r‖ = Real.exp (-2 * Real.pi * (r * τ).im) := by
  rw [nomePow_def, Complex.norm_exp]; congr 1
  rw [show 2 * (Real.pi : ℂ) * Complex.I * r * τ =
    ((2 * Real.pi : ℝ) : ℂ) * (r * τ * Complex.I) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.mul_I_re]; ring

/-- Norm formula $\lVert q \rVert = \exp(-2\pi\,\mathrm{Im}\,\tau)$ for $\tau \in \mathbb{C}$. -/
theorem norm_nome (τ : ℂ) : ‖nome τ‖ = Real.exp (-2 * Real.pi * τ.im) := by
  rw [← nomePow_one, norm_nomePow, one_mul]

/-- For $\mathrm{Im}\,\tau > 0$, the nome satisfies $\lVert q \rVert < 1$. -/
theorem norm_nome_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖nome τ‖ < 1 := by
  rw [norm_nome, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

/-- For $\mathrm{Im}\,\tau > 0$ and real $r > 0$, $\lVert q^r \rVert < 1$. -/
theorem norm_nomePow_lt_one {τ : ℂ} {r : ℝ} (hτ : 0 < τ.im) (hr : 0 < r) : ‖nomePow τ r‖ < 1 := by
  rw [norm_nomePow, Complex.im_ofReal_mul, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos, mul_pos hr hτ]

/-! ### 2. Four Classical Jacobi Theta Functions -/

/-- The first Jacobi theta function
$\theta_1(z|\tau) = -i q^{1/8} \sum_{n \in \mathbb{Z}} (-1)^n q^{n(n+1)/2} e^{(2n+1)iz}$. -/
noncomputable def theta1 (z τ : ℂ) : ℂ :=
  -Complex.I * nomePow τ (1 / 8) *
    ∑' n : ℤ, (-1 : ℂ) ^ n * nomePow τ ((n : ℂ) * (n + 1) / 2) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)

/-- The second Jacobi theta function
$\theta_2(z|\tau) = q^{1/8} \sum_{n \in \mathbb{Z}} q^{n(n+1)/2} e^{(2n+1)iz}$. -/
noncomputable def theta2 (z τ : ℂ) : ℂ :=
  nomePow τ (1 / 8) *
    ∑' n : ℤ, nomePow τ ((n : ℂ) * (n + 1) / 2) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)

/-- The third Jacobi theta function
$\theta_3(z|\tau) = \sum_{n \in \mathbb{Z}} q^{n^2/2} e^{2niz}$. -/
noncomputable def theta3 (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, nomePow τ ((n : ℂ) ^ 2 / 2) * Complex.exp (2 * (n : ℂ) * Complex.I * z)

/-- The fourth Jacobi theta function
$\theta_4(z|\tau) = \sum_{n \in \mathbb{Z}} (-1)^n q^{n^2/2} e^{2niz}$. -/
noncomputable def theta4 (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * nomePow τ ((n : ℂ) ^ 2 / 2) *
    Complex.exp (2 * (n : ℂ) * Complex.I * z)

/-- Defining bilateral series formula for `theta1`. -/
theorem theta1_def (z τ : ℂ) :
    theta1 z τ = -Complex.I * nomePow τ (1 / 8) *
      ∑' n : ℤ, (-1 : ℂ) ^ n * nomePow τ ((n : ℂ) * (n + 1) / 2) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z) := rfl

/-- Defining bilateral series formula for `theta2`. -/
theorem theta2_def (z τ : ℂ) :
    theta2 z τ = nomePow τ (1 / 8) *
      ∑' n : ℤ, nomePow τ ((n : ℂ) * (n + 1) / 2) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z) := rfl

/-- Defining bilateral series formula for `theta3`. -/
theorem theta3_def (z τ : ℂ) :
    theta3 z τ =
      ∑' n : ℤ, nomePow τ ((n : ℂ) ^ 2 / 2) * Complex.exp (2 * (n : ℂ) * Complex.I * z) := rfl

/-- Defining bilateral series formula for `theta4`. -/
theorem theta4_def (z τ : ℂ) :
    theta4 z τ =
      ∑' n : ℤ, (-1 : ℂ) ^ n * nomePow τ ((n : ℂ) ^ 2 / 2) *
        Complex.exp (2 * (n : ℂ) * Complex.I * z) := rfl

private lemma neg_one_zpow_eq_exp (n : ℤ) :
    (-1 : ℂ) ^ n = Complex.exp ((n : ℂ) * (Real.pi * Complex.I)) := by
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]

private lemma neg_one_zpow_sq (n : ℤ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]

private lemma theta3_term_eq_jacobiTheta₂_term (n : ℤ) (z τ : ℂ) :
    nomePow τ ((n : ℂ) ^ 2 / 2) * Complex.exp (2 * (n : ℂ) * Complex.I * z) =
      jacobiTheta₂_term n (z / Real.pi) τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [nomePow_def, jacobiTheta₂_term, ← Complex.exp_add]; congr 1; field_simp [hpi]; ring

private lemma theta4_term_eq_jacobiTheta₂_term (n : ℤ) (z τ : ℂ) :
    (-1 : ℂ) ^ n * nomePow τ ((n : ℂ) ^ 2 / 2) * Complex.exp (2 * (n : ℂ) * Complex.I * z) =
      jacobiTheta₂_term n ((z + Real.pi / 2) / Real.pi) τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [neg_one_zpow_eq_exp, nomePow_def, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; field_simp [hpi]; ring

private lemma theta2_term_eq_jacobiTheta₂_term (n : ℤ) (z τ : ℂ) :
    nomePow τ ((n : ℂ) * (n + 1) / 2) * Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z) =
      Complex.exp (Complex.I * z) *
        jacobiTheta₂_term n ((z + Real.pi * τ / 2) / Real.pi) τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [nomePow_def, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; field_simp [hpi]; ring

private lemma theta1_term_eq_jacobiTheta₂_term (n : ℤ) (z τ : ℂ) :
    (-1 : ℂ) ^ n * nomePow τ ((n : ℂ) * (n + 1) / 2) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z) =
      Complex.exp (Complex.I * z) *
        jacobiTheta₂_term n ((z + Real.pi / 2 + Real.pi * τ / 2) / Real.pi) τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [neg_one_zpow_eq_exp, nomePow_def, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]; congr 1; field_simp [hpi]; ring

/-- Bridge relating `theta3` to Mathlib's `jacobiTheta₂`:
$\theta_3(z|\tau) = \theta(z / \pi, \tau)$. -/
theorem theta3_eq_jacobiTheta₂ (z τ : ℂ) : theta3 z τ = jacobiTheta₂ (z / Real.pi) τ :=
  tsum_congr fun n ↦ theta3_term_eq_jacobiTheta₂_term n z τ

/-- Bridge relating `theta4` to Mathlib's `jacobiTheta₂`:
$\theta_4(z|\tau) = \theta((z + \pi / 2) / \pi, \tau)$. -/
theorem theta4_eq_jacobiTheta₂ (z τ : ℂ) :
    theta4 z τ = jacobiTheta₂ ((z + Real.pi / 2) / Real.pi) τ :=
  tsum_congr fun n ↦ theta4_term_eq_jacobiTheta₂_term n z τ

/-- Bridge relating `theta2` to Mathlib's `jacobiTheta₂`:
$\theta_2(z|\tau) = q^{1/8} e^{iz} \theta((z + \pi\tau / 2) / \pi, \tau)$. -/
theorem theta2_eq_jacobiTheta₂ (z τ : ℂ) :
    theta2 z τ = nomePow τ (1 / 8) * Complex.exp (Complex.I * z) *
      jacobiTheta₂ ((z + Real.pi * τ / 2) / Real.pi) τ := by
  rw [theta2_def, funext fun n ↦ theta2_term_eq_jacobiTheta₂_term n z τ, tsum_mul_left,
    jacobiTheta₂, mul_assoc]

/-- Bridge relating `theta1` to Mathlib's `jacobiTheta₂`:
$\theta_1(z|\tau) = -i q^{1/8} e^{iz} \theta((z + \pi / 2 + \pi\tau / 2) / \pi, \tau)$. -/
theorem theta1_eq_jacobiTheta₂ (z τ : ℂ) :
    theta1 z τ = -Complex.I * nomePow τ (1 / 8) * Complex.exp (Complex.I * z) *
      jacobiTheta₂ ((z + Real.pi / 2 + Real.pi * τ / 2) / Real.pi) τ := by
  rw [theta1_def, funext fun n ↦ theta1_term_eq_jacobiTheta₂_term n z τ, tsum_mul_left,
    jacobiTheta₂]; ring

/-- Norm summability of the series for $\theta_1(z|\tau)$ when $\mathrm{Im}\,\tau > 0$. -/
theorem summable_norm_theta1_series {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * nomePow τ ((n : ℂ) * (n + 1) / 2) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)‖ :=
  (((summable_jacobiTheta₂_term_iff ((z + Real.pi / 2 + Real.pi * τ / 2) / Real.pi) τ).mpr
    hτ).mul_left (Complex.exp (Complex.I * z))).norm.congr fun n ↦
      congrArg norm (theta1_term_eq_jacobiTheta₂_term n z τ).symm

/-- Summability of the bilateral series defining $\theta_1(z|\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem summable_theta1_series {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * nomePow τ ((n : ℂ) * (n + 1) / 2) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z) :=
  (summable_norm_theta1_series hτ z).of_norm

/-- Norm summability of the series for $\theta_2(z|\tau)$ when $\mathrm{Im}\,\tau > 0$. -/
theorem summable_norm_theta2_series {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℤ ↦
      ‖nomePow τ ((n : ℂ) * (n + 1) / 2) * Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)‖ :=
  (((summable_jacobiTheta₂_term_iff ((z + Real.pi * τ / 2) / Real.pi) τ).mpr hτ).mul_left
    (Complex.exp (Complex.I * z))).norm.congr fun n ↦
      congrArg norm (theta2_term_eq_jacobiTheta₂_term n z τ).symm

/-- Summability of the bilateral series defining $\theta_2(z|\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem summable_theta2_series {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℤ ↦
      nomePow τ ((n : ℂ) * (n + 1) / 2) * Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z) :=
  (summable_norm_theta2_series hτ z).of_norm

/-- Norm summability of the series for $\theta_3(z|\tau)$ when $\mathrm{Im}\,\tau > 0$. -/
theorem summable_norm_theta3_series {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℤ ↦
      ‖nomePow τ ((n : ℂ) ^ 2 / 2) * Complex.exp (2 * (n : ℂ) * Complex.I * z)‖ :=
  ((summable_jacobiTheta₂_term_iff (z / Real.pi) τ).mpr hτ).norm.congr fun n ↦
    congrArg norm (theta3_term_eq_jacobiTheta₂_term n z τ).symm

/-- Summability of the bilateral series defining $\theta_3(z|\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem summable_theta3_series {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℤ ↦
      nomePow τ ((n : ℂ) ^ 2 / 2) * Complex.exp (2 * (n : ℂ) * Complex.I * z) :=
  (summable_norm_theta3_series hτ z).of_norm

/-- Norm summability of the series for $\theta_4(z|\tau)$ when $\mathrm{Im}\,\tau > 0$. -/
theorem summable_norm_theta4_series {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * nomePow τ ((n : ℂ) ^ 2 / 2) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z)‖ :=
  ((summable_jacobiTheta₂_term_iff ((z + Real.pi / 2) / Real.pi) τ).mpr hτ).norm.congr fun n ↦
    congrArg norm (theta4_term_eq_jacobiTheta₂_term n z τ).symm

/-- Summability of the bilateral series defining $\theta_4(z|\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem summable_theta4_series {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * nomePow τ ((n : ℂ) ^ 2 / 2) * Complex.exp (2 * (n : ℂ) * Complex.I * z) :=
  (summable_norm_theta4_series hτ z).of_norm

/-- For $\mathrm{Im}\,\tau > 0$, $z \mapsto \theta_1(z|\tau)$ is entire on $\mathbb{C}$. -/
theorem differentiable_theta1 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ theta1 z τ) := fun z ↦ by
  rw [funext fun w ↦ theta1_eq_jacobiTheta₂ w τ]
  exact (((differentiableAt_id.const_mul Complex.I).cexp).const_mul _).mul
    ((differentiableAt_jacobiTheta₂_fst _ hτ).comp z
      (((differentiableAt_id.add_const _).add_const _).div_const _))

/-- For $\mathrm{Im}\,\tau > 0$, $z \mapsto \theta_2(z|\tau)$ is entire on $\mathbb{C}$. -/
theorem differentiable_theta2 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ theta2 z τ) := fun z ↦ by
  rw [funext fun w ↦ theta2_eq_jacobiTheta₂ w τ]
  exact (((differentiableAt_id.const_mul Complex.I).cexp).const_mul _).mul
    ((differentiableAt_jacobiTheta₂_fst _ hτ).comp z
      ((differentiableAt_id.add_const _).div_const _))

/-- For $\mathrm{Im}\,\tau > 0$, $z \mapsto \theta_3(z|\tau)$ is entire on $\mathbb{C}$. -/
theorem differentiable_theta3 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ theta3 z τ) := fun z ↦ by
  rw [funext fun w ↦ theta3_eq_jacobiTheta₂ w τ]
  exact (differentiableAt_jacobiTheta₂_fst _ hτ).comp z (differentiableAt_id.div_const _)

/-- For $\mathrm{Im}\,\tau > 0$, $z \mapsto \theta_4(z|\tau)$ is entire on $\mathbb{C}$. -/
theorem differentiable_theta4 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ theta4 z τ) := fun z ↦ by
  rw [funext fun w ↦ theta4_eq_jacobiTheta₂ w τ]
  exact (differentiableAt_jacobiTheta₂_fst _ hτ).comp z
    ((differentiableAt_id.add_const _).div_const _)

/-- Oddness of $\theta_1$ in $z$: $\theta_1(-z|\tau) = -\theta_1(z|\tau)$. -/
@[simp] theorem theta1_neg (z τ : ℂ) : theta1 (-z) τ = -theta1 z τ := by
  have hsum : (∑' n : ℤ, (-1 : ℂ) ^ n * nomePow τ ((n : ℂ) * (n + 1) / 2) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * (-z))) =
      -(∑' n : ℤ, (-1 : ℂ) ^ n * nomePow τ ((n : ℂ) * (n + 1) / 2) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)) := by
    rw [← tsum_neg, ← (Equiv.subLeft (-1 : ℤ)).tsum_eq]; refine tsum_congr fun n ↦ ?_
    have hpow : (-1 : ℂ) ^ (-1 - n) = -((-1 : ℂ) ^ n) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one, zpow_neg,
        inv_eq_of_mul_eq_one_right (neg_one_zpow_sq n)]; ring
    change (-1 : ℂ) ^ (-1 - n) *
      nomePow τ (((-1 - n : ℤ) : ℂ) * (((-1 - n : ℤ) : ℂ) + 1) / 2) *
      Complex.exp ((2 * ((-1 - n : ℤ) : ℂ) + 1) * Complex.I * (-z)) = _
    rw [hpow, Int.cast_sub, Int.cast_neg, Int.cast_one,
      show ((-1 - (n : ℂ)) * (-1 - (n : ℂ) + 1) / 2) = (n : ℂ) * (n + 1) / 2 by ring,
      show (2 * (-1 - (n : ℂ)) + 1) * Complex.I * (-z) = (2 * (n : ℂ) + 1) * Complex.I * z by ring]
    ring
  rw [theta1_def, theta1_def, hsum]; ring

/-- Vanishing of $\theta_1$ at the origin: $\theta_1(0|\tau) = 0$. -/
@[simp] theorem theta1_zero (τ : ℂ) : theta1 0 τ = 0 := by
  have h := theta1_neg 0 τ; rw [neg_zero] at h
  exact (mul_eq_zero.mp (show (2 : ℂ) * theta1 0 τ = 0 by linear_combination h)).resolve_left
    two_ne_zero

/-- Evenness of $\theta_2$ in $z$: $\theta_2(-z|\tau) = \theta_2(z|\tau)$. -/
@[simp] theorem theta2_neg (z τ : ℂ) : theta2 (-z) τ = theta2 z τ := by
  rw [theta2_def, theta2_def, ← (Equiv.subLeft (-1 : ℤ)).tsum_eq]
  congr 1; refine tsum_congr fun n ↦ ?_
  change nomePow τ (((-1 - n : ℤ) : ℂ) * (((-1 - n : ℤ) : ℂ) + 1) / 2) *
    Complex.exp ((2 * ((-1 - n : ℤ) : ℂ) + 1) * Complex.I * (-z)) = _
  rw [Int.cast_sub, Int.cast_neg, Int.cast_one,
    show ((-1 - (n : ℂ)) * (-1 - (n : ℂ) + 1) / 2) = (n : ℂ) * (n + 1) / 2 by ring,
    show (2 * (-1 - (n : ℂ)) + 1) * Complex.I * (-z) = (2 * (n : ℂ) + 1) * Complex.I * z by ring]

/-- Evenness of $\theta_3$ in $z$: $\theta_3(-z|\tau) = \theta_3(z|\tau)$. -/
@[simp] theorem theta3_neg (z τ : ℂ) : theta3 (-z) τ = theta3 z τ := by
  rw [theta3_eq_jacobiTheta₂, theta3_eq_jacobiTheta₂, neg_div, jacobiTheta₂_neg_left]

/-- Evenness of $\theta_4$ in $z$: $\theta_4(-z|\tau) = \theta_4(z|\tau)$. -/
@[simp] theorem theta4_neg (z τ : ℂ) : theta4 (-z) τ = theta4 z τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta4_eq_jacobiTheta₂, theta4_eq_jacobiTheta₂,
    show (-z + Real.pi / 2) / Real.pi = -((z + Real.pi / 2) / Real.pi) + 1 by
      field_simp [hpi]; ring, jacobiTheta₂_add_left, jacobiTheta₂_neg_left]

/-- For $\mathrm{Im}\,\tau > 0$, $\theta_3(0|\tau) \neq 0$. -/
theorem theta3_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : theta3 0 τ ≠ 0 := by
  rw [theta3_eq_jacobiTheta₂, zero_div]; exact jacobiTheta₂_zero_ne_zero hτ

/-- For $\mathrm{Im}\,\tau > 0$, $\theta_2(0|\tau) \neq 0$. -/
theorem theta2_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : theta2 0 τ ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta2_eq_jacobiTheta₂, mul_zero, Complex.exp_zero, mul_one, zero_add,
    show Real.pi * τ / 2 / Real.pi = τ / 2 by field_simp [hpi]]
  refine mul_ne_zero (nomePow_ne_zero τ (1 / 8)) ?_
  rw [ne_eq, jacobiTheta₂_eq_zero_iff hτ]; intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmn
  have him := congrArg Complex.im hmn
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.div_ofNat_im, Complex.one_im] at him
  have hm_int : m = 1 := Int.cast_injective (α := ℝ) <| by
    rcases mul_eq_zero.mp (show ((m : ℝ) - 1) * τ.im = 0 by linarith) with hm0 | hτ0
    · simpa using sub_eq_zero.mp hm0
    · exact absurd hτ0 hτ.ne'
  subst hm_int
  have hre := congrArg Complex.re hmn
  simp only [Int.cast_one, one_mul, Complex.add_re, Complex.intCast_re, Complex.div_ofNat_re,
    Complex.one_re] at hre
  have hn_int : 2 * n = 1 := by
    exact_mod_cast (show ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) by push_cast; linarith)
  omega

/-- For $\mathrm{Im}\,\tau > 0$, $z \mapsto \theta_2(z|\tau)$ is not identically zero. -/
theorem exists_theta2_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : ∃ z : ℂ, theta2 z τ ≠ 0 :=
  ⟨0, theta2_zero_ne_zero hτ⟩

/-- For $\mathrm{Im}\,\tau > 0$, $z \mapsto \theta_3(z|\tau)$ is not identically zero. -/
theorem exists_theta3_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : ∃ z : ℂ, theta3 z τ ≠ 0 :=
  ⟨0, theta3_zero_ne_zero hτ⟩

/-! ### 3. Ramanujan's Bilateral Theta Function $f(a, b)$ and Triple Product -/

private lemma two_mul_tri_sub (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd

private lemma two_mul_tri_add (n : ℤ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  refine Int.mul_ediv_cancel' ?_
  rw [show n * (n + 1) = (n + 1) * (n + 1 - 1) by ring]
  exact (Int.even_mul_pred_self (n + 1)).two_dvd

private lemma tri_add_eq_tri_sub_add (n : ℤ) : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
  have h1 := two_mul_tri_sub n; have h2 := two_mul_tri_add n
  have h3 : n * (n + 1) = n * (n - 1) + 2 * n := by ring
  linarith

private lemma cast_tri_sub (n : ℤ) :
    ((n * (n - 1) / 2 : ℤ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
  have h : (2 : ℂ) * ((n * (n - 1) / 2 : ℤ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
    exact_mod_cast two_mul_tri_sub n
  rw [eq_div_iff two_ne_zero]; linear_combination h

/-- Ramanujan's bilateral theta function
$f(a, b) = \sum_{n \in \mathbb{Z}} a^{n(n+1)/2} b^{n(n-1)/2}$. -/
noncomputable def ramanujanF (a b : ℂ) : ℂ :=
  ∑' n : ℤ, a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)

/-- Defining bilateral series formula for `ramanujanF`. -/
theorem ramanujanF_def (a b : ℂ) :
    ramanujanF a b = ∑' n : ℤ, a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) := rfl

/-- Symmetry $f(a, b) = f(b, a)$ of Ramanujan's bilateral theta function. -/
theorem ramanujanF_comm (a b : ℂ) : ramanujanF a b = ramanujanF b a := by
  rw [ramanujanF_def, ramanujanF_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have h1 : (-n) * (-n + 1) / 2 = n * (n - 1) / 2 := by
    have ha := two_mul_tri_add (-n); have hb := two_mul_tri_sub n
    have hc : (-n) * (-n + 1) = n * (n - 1) := by ring
    linarith
  have h2 : (-n) * (-n - 1) / 2 = n * (n + 1) / 2 := by
    have ha := two_mul_tri_sub (-n); have hb := two_mul_tri_add n
    have hc : (-n) * (-n - 1) = n * (n + 1) := by ring
    linarith
  change a ^ ((-n) * (-n + 1) / 2) * b ^ ((-n) * (-n - 1) / 2) = _
  rw [h1, h2, mul_comm]

private lemma ramanujanF_term_zero_left {b : ℂ} {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    (0 : ℂ) ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) = 0 := by
  have hpos : 0 < n * (n + 1) / 2 := by
    have h2 := two_mul_tri_add n
    have hgt : 2 ≤ n * (n + 1) := by
      rcases lt_or_gt_of_ne hn0 with h | h
      · have h' : n ≤ -2 := by omega
        nlinarith
      · nlinarith
    omega
  rw [zero_zpow _ hpos.ne', zero_mul]

private lemma ramanujanF_term_eq_jtp {a : ℂ} (ha : a ≠ 0) (b : ℂ) (n : ℤ) :
    a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) =
      (a * b) ^ (n * (n - 1) / 2) * a ^ n := by
  rw [tri_add_eq_tri_sub_add, zpow_add₀ ha, mul_zpow]; ring

/-- Summability of Ramanujan's bilateral theta series $f(a, b)$ whenever $\lVert a b \rVert < 1$. -/
theorem summable_ramanujanF {a b : ℂ} (hab : ‖a * b‖ < 1) :
    Summable fun n : ℤ ↦ a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) := by
  by_cases ha : a = 0
  · subst ha
    refine summable_of_ne_finset_zero (s := {0, -1}) fun n hn ↦ ?_
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact ramanujanF_term_zero_left hn.1 hn.2
  · refine ((QCalculus.summable_norm_jacobi_triple_product hab ha).congr fun n ↦ ?_).of_norm
    rw [ramanujanF_term_eq_jtp ha b n, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one,
      one_zpow, one_mul, norm_mul]

/-- Ramanujan's symmetric form of the Jacobi triple product identity: for $\lVert a b \rVert < 1$,
$f(a, b) = (ab; ab)_\infty (-a; ab)_\infty (-b; ab)_\infty$. -/
theorem ramanujanF_eq_qPochhammerInf {a b : ℂ} (hab : ‖a * b‖ < 1) :
    ramanujanF a b =
      TauCeti.qPochhammerInf (a * b) (a * b) *
        TauCeti.qPochhammerInf (-a) (a * b) *
        TauCeti.qPochhammerInf (-b) (a * b) := by
  by_cases ha : a = 0
  · subst ha
    rw [ramanujanF_def, tsum_eq_sum (s := ({0, -1} : Finset ℤ)) fun n hn ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact ramanujanF_term_zero_left hn.1 hn.2]
    rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)]
    norm_num [sub_neg_eq_add]
  · rw [ramanujanF_def, funext fun n ↦ ramanujanF_term_eq_jtp ha b n,
      QCalculus.tsum_jacobi_triple_product_pos hab ha, show -(a * b) / a = -b by field_simp [ha]]

/-! ### 4. Infinite Product Representations of Jacobi Theta Functions -/

private lemma theta12_shifted_term (z τ : ℂ) (n : ℤ) :
    nomePow τ (((n - 1 : ℤ) : ℂ) * (((n - 1 : ℤ) : ℂ) + 1) / 2) *
        Complex.exp ((2 * ((n - 1 : ℤ) : ℂ) + 1) * Complex.I * z) =
      Complex.exp (-Complex.I * z) *
        (nome τ ^ (n * (n - 1) / 2) * Complex.exp (2 * Complex.I * z) ^ n) := by
  have htri : (((n - 1 : ℤ) : ℂ) * (((n - 1 : ℤ) : ℂ) + 1) / 2) =
      ((n * (n - 1) / 2 : ℤ) : ℂ) := by rw [cast_tri_sub, Int.cast_sub, Int.cast_one]; ring
  have hexp : Complex.exp ((2 * ((n - 1 : ℤ) : ℂ) + 1) * Complex.I * z) =
      Complex.exp (-Complex.I * z) * Complex.exp (2 * Complex.I * z) ^ n := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add, Int.cast_sub, Int.cast_one]; congr 1; ring
  rw [htri, nomePow_intCast, hexp]; ring

private lemma theta34_term_eq (z τ : ℂ) (n : ℤ) :
    nomePow τ ((n : ℂ) ^ 2 / 2) * Complex.exp (2 * (n : ℂ) * Complex.I * z) =
      nome τ ^ (n * (n - 1) / 2) *
        (nomePow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) ^ n := by
  have hsplit : (n : ℂ) ^ 2 / 2 = ((n * (n - 1) / 2 : ℤ) : ℂ) + (n : ℂ) * (1 / 2) := by
    rw [cast_tri_sub]; ring
  have hw_pow : (nomePow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) ^ n =
      nomePow τ ((n : ℂ) * (1 / 2)) * Complex.exp (2 * (n : ℂ) * Complex.I * z) := by
    rw [mul_zpow, nomePow_def, nomePow_def, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
    congr 1 <;> [congr 1; congr 1] <;> ring
  rw [hsplit, nomePow_add, nomePow_intCast, hw_pow, mul_assoc]

private lemma nome_div_half_mul_exp (z τ : ℂ) :
    nome τ / (nomePow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) =
      nomePow τ (1 / 2) * Complex.exp (-2 * Complex.I * z) := by
  have hq_half : nome τ = nomePow τ (1 / 2) * nomePow τ (1 / 2) := by
    rw [← nomePow_add]; norm_num
  rw [hq_half, div_eq_iff (mul_ne_zero (nomePow_ne_zero _ _) (Complex.exp_ne_zero _))]
  calc nomePow τ (1 / 2) * nomePow τ (1 / 2)
      = (nomePow τ (1 / 2) * nomePow τ (1 / 2)) *
          (Complex.exp (-2 * Complex.I * z) * Complex.exp (2 * Complex.I * z)) := by
        rw [← Complex.exp_add, show -2 * Complex.I * z + 2 * Complex.I * z = 0 by ring,
          Complex.exp_zero, mul_one]
    _ = nomePow τ (1 / 2) * Complex.exp (-2 * Complex.I * z) *
          (nomePow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) := by ring

/-- Infinite product representation of $\theta_1(z|\tau)$ for $\mathrm{Im}\,\tau > 0$:
$\theta_1(z|\tau) = i q^{1/8} e^{-iz} (q; q)_\infty (e^{2iz}; q)_\infty (q e^{-2iz}; q)_\infty$. -/
theorem theta1_eq_qPochhammerInf {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    theta1 z τ =
      Complex.I * nomePow τ (1 / 8) * Complex.exp (-Complex.I * z) *
        (TauCeti.qPochhammerInf (nome τ) (nome τ) *
          TauCeti.qPochhammerInf (Complex.exp (2 * Complex.I * z)) (nome τ) *
          TauCeti.qPochhammerInf (nome τ * Complex.exp (-2 * Complex.I * z)) (nome τ)) := by
  have hq : ‖nome τ‖ < 1 := norm_nome_lt_one hτ
  have hw : Complex.exp (2 * Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  rw [theta1_def, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
  have hterm : ∀ n : ℤ,
      (-1 : ℂ) ^ (n - 1) * nomePow τ (((n - 1 : ℤ) : ℂ) * (((n - 1 : ℤ) : ℂ) + 1) / 2) *
          Complex.exp ((2 * ((n - 1 : ℤ) : ℂ) + 1) * Complex.I * z) =
        -Complex.exp (-Complex.I * z) *
          ((-1 : ℂ) ^ n * nome τ ^ (n * (n - 1) / 2) *
            Complex.exp (2 * Complex.I * z) ^ n) := fun n ↦ by
    have hpow : (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; ring
    rw [mul_assoc, theta12_shifted_term, hpow]; ring
  simp_rw [Equiv.subRight_apply, hterm, tsum_mul_left, QCalculus.tsum_jacobi_triple_product hq hw]
  have hdiv : nome τ / Complex.exp (2 * Complex.I * z) =
      nome τ * Complex.exp (-2 * Complex.I * z) := by
    rw [div_eq_mul_inv, ← Complex.exp_neg, show -(2 * Complex.I * z) = -2 * Complex.I * z by ring]
  rw [hdiv]; ring

/-- Infinite product representation of $\theta_2(z|\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem theta2_eq_qPochhammerInf {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    theta2 z τ = nomePow τ (1 / 8) * Complex.exp (-Complex.I * z) *
      (TauCeti.qPochhammerInf (nome τ) (nome τ) *
        TauCeti.qPochhammerInf (-Complex.exp (2 * Complex.I * z)) (nome τ) *
        TauCeti.qPochhammerInf (-nome τ * Complex.exp (-2 * Complex.I * z)) (nome τ)) := by
  have hq : ‖nome τ‖ < 1 := norm_nome_lt_one hτ
  have hw : Complex.exp (2 * Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  rw [theta2_def, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
  simp_rw [Equiv.subRight_apply, theta12_shifted_term, tsum_mul_left,
    QCalculus.tsum_jacobi_triple_product_pos hq hw]
  have hdiv : -nome τ / Complex.exp (2 * Complex.I * z) =
      -nome τ * Complex.exp (-2 * Complex.I * z) := by
    rw [neg_div, div_eq_mul_inv, ← Complex.exp_neg,
      show -(2 * Complex.I * z) = -2 * Complex.I * z by ring]; ring
  rw [hdiv]; ring

/-- Infinite product representation of $\theta_3(z|\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem theta3_eq_qPochhammerInf {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    theta3 z τ = TauCeti.qPochhammerInf (nome τ) (nome τ) *
      TauCeti.qPochhammerInf (-nomePow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) (nome τ) *
      TauCeti.qPochhammerInf (-nomePow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)) (nome τ) := by
  have hq : ‖nome τ‖ < 1 := norm_nome_lt_one hτ
  have hw : nomePow τ (1 / 2) * Complex.exp (2 * Complex.I * z) ≠ 0 :=
    mul_ne_zero (nomePow_ne_zero _ _) (Complex.exp_ne_zero _)
  rw [theta3_def, funext (theta34_term_eq z τ), QCalculus.tsum_jacobi_triple_product_pos hq hw,
    neg_div, nome_div_half_mul_exp, ← neg_mul, ← neg_mul]

/-- Infinite product representation of $\theta_4(z|\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem theta4_eq_qPochhammerInf {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    theta4 z τ = TauCeti.qPochhammerInf (nome τ) (nome τ) *
      TauCeti.qPochhammerInf (nomePow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) (nome τ) *
      TauCeti.qPochhammerInf (nomePow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)) (nome τ) := by
  have hq : ‖nome τ‖ < 1 := norm_nome_lt_one hτ
  have hw : nomePow τ (1 / 2) * Complex.exp (2 * Complex.I * z) ≠ 0 :=
    mul_ne_zero (nomePow_ne_zero _ _) (Complex.exp_ne_zero _)
  have hterm : ∀ n : ℤ,
      (-1 : ℂ) ^ n * nomePow τ ((n : ℂ) ^ 2 / 2) * Complex.exp (2 * (n : ℂ) * Complex.I * z) =
        (-1 : ℂ) ^ n * nome τ ^ (n * (n - 1) / 2) *
          (nomePow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) ^ n := fun n ↦ by
    rw [mul_assoc, theta34_term_eq, ← mul_assoc]
  rw [theta4_def, funext hterm, QCalculus.tsum_jacobi_triple_product hq hw, nome_div_half_mul_exp]

/-! ### 5. All Sixteen Period and Half-Period Shift Relations -/

private lemma exp_odd_add_pi_div_two (z : ℂ) (n : ℤ) :
    Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * (z + Real.pi / 2)) =
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z) * ((-1 : ℂ) ^ n * Complex.I) := by
  rw [show (2 * (n : ℂ) + 1) * Complex.I * (z + Real.pi / 2) =
      (2 * (n : ℂ) + 1) * Complex.I * z +
        ((n : ℂ) * (Real.pi * Complex.I) + Real.pi / 2 * Complex.I) by ring,
    Complex.exp_add, Complex.exp_add, ← neg_one_zpow_eq_exp, Complex.exp_pi_div_two_mul_I]

/-- Half-period shift $\theta_1(z + \pi / 2 \mid \tau) = \theta_2(z|\tau)$. -/
theorem theta1_add_pi_div_two (z τ : ℂ) : theta1 (z + Real.pi / 2) τ = theta2 z τ := by
  rw [theta1_def, theta2_def]
  have hterm : ∀ n : ℤ, (-1 : ℂ) ^ n * nomePow τ ((n : ℂ) * (n + 1) / 2) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * (z + Real.pi / 2)) =
      Complex.I * (nomePow τ ((n : ℂ) * (n + 1) / 2) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)) := fun n ↦ by
    rw [exp_odd_add_pi_div_two]
    linear_combination Complex.I * nomePow τ ((n : ℂ) * (n + 1) / 2) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z) * neg_one_zpow_sq n
  simp_rw [hterm, tsum_mul_left]
  set s := ∑' n : ℤ, nomePow τ ((n : ℂ) * (n + 1) / 2) *
    Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)
  linear_combination -(nomePow τ (1 / 8) * s) * Complex.I_sq

/-- Half-period shift $\theta_2(z + \pi / 2 \mid \tau) = -\theta_1(z|\tau)$. -/
theorem theta2_add_pi_div_two (z τ : ℂ) : theta2 (z + Real.pi / 2) τ = -theta1 z τ := by
  rw [theta2_def, theta1_def]
  have hterm : ∀ n : ℤ, nomePow τ ((n : ℂ) * (n + 1) / 2) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * (z + Real.pi / 2)) =
      Complex.I * ((-1 : ℂ) ^ n * nomePow τ ((n : ℂ) * (n + 1) / 2) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)) := fun n ↦ by
    rw [exp_odd_add_pi_div_two]; ring
  simp_rw [hterm, tsum_mul_left]; ring

/-- Half-period shift $\theta_3(z + \pi / 2 \mid \tau) = \theta_4(z|\tau)$. -/
theorem theta3_add_pi_div_two (z τ : ℂ) : theta3 (z + Real.pi / 2) τ = theta4 z τ := by
  rw [theta3_eq_jacobiTheta₂, theta4_eq_jacobiTheta₂]

/-- Half-period shift $\theta_4(z + \pi / 2 \mid \tau) = \theta_3(z|\tau)$. -/
theorem theta4_add_pi_div_two (z τ : ℂ) : theta4 (z + Real.pi / 2) τ = theta3 z τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta4_eq_jacobiTheta₂, theta3_eq_jacobiTheta₂,
    show (z + Real.pi / 2 + Real.pi / 2) / Real.pi = z / Real.pi + 1 by field_simp [hpi]; ring,
    jacobiTheta₂_add_left]

/-- Period shift $\theta_1(z + \pi \mid \tau) = -\theta_1(z|\tau)$. -/
theorem theta1_add_pi (z τ : ℂ) : theta1 (z + Real.pi) τ = -theta1 z τ := by
  rw [show z + Real.pi = z + Real.pi / 2 + Real.pi / 2 by ring, theta1_add_pi_div_two,
    theta2_add_pi_div_two]

/-- Period shift $\theta_2(z + \pi \mid \tau) = -\theta_2(z|\tau)$. -/
theorem theta2_add_pi (z τ : ℂ) : theta2 (z + Real.pi) τ = -theta2 z τ := by
  rw [show z + Real.pi = z + Real.pi / 2 + Real.pi / 2 by ring, theta2_add_pi_div_two,
    theta1_add_pi_div_two]

/-- Period shift $\theta_3(z + \pi \mid \tau) = \theta_3(z|\tau)$. -/
theorem theta3_add_pi (z τ : ℂ) : theta3 (z + Real.pi) τ = theta3 z τ := by
  rw [show z + Real.pi = z + Real.pi / 2 + Real.pi / 2 by ring, theta3_add_pi_div_two,
    theta4_add_pi_div_two]

/-- Period shift $\theta_4(z + \pi \mid \tau) = \theta_4(z|\tau)$. -/
theorem theta4_add_pi (z τ : ℂ) : theta4 (z + Real.pi) τ = theta4 z τ := by
  rw [show z + Real.pi = z + Real.pi / 2 + Real.pi / 2 by ring, theta4_add_pi_div_two,
    theta3_add_pi_div_two]

/-- Half-lattice shift $\theta_3(z + \pi\tau / 2 \mid \tau) = q^{-1/8} e^{-iz} \theta_2(z|\tau)$. -/
theorem theta3_add_pi_mul_tau_div_two (z τ : ℂ) :
    theta3 (z + Real.pi * τ / 2) τ =
      nomePow τ (-1 / 8) * Complex.exp (-Complex.I * z) * theta2 z τ := by
  rw [theta3_eq_jacobiTheta₂, theta2_eq_jacobiTheta₂]
  have hpow : nomePow τ (-1 / 8) * nomePow τ (1 / 8) = 1 := by
    rw [← nomePow_add, show (-1 / 8 : ℂ) + 1 / 8 = 0 by norm_num, nomePow_zero]
  have hexp : Complex.exp (-Complex.I * z) * Complex.exp (Complex.I * z) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * z + Complex.I * z = 0 by ring, Complex.exp_zero]
  calc jacobiTheta₂ ((z + Real.pi * τ / 2) / Real.pi) τ
      = (nomePow τ (-1 / 8) * nomePow τ (1 / 8)) *
          (Complex.exp (-Complex.I * z) * Complex.exp (Complex.I * z)) *
          jacobiTheta₂ ((z + Real.pi * τ / 2) / Real.pi) τ := by rw [hpow, hexp, one_mul, one_mul]
    _ = _ := by ring

/-- Half-lattice shift $\theta_2(z + \pi\tau / 2 \mid \tau) = q^{-1/8} e^{-iz} \theta_3(z|\tau)$. -/
theorem theta2_add_pi_mul_tau_div_two (z τ : ℂ) :
    theta2 (z + Real.pi * τ / 2) τ =
      nomePow τ (-1 / 8) * Complex.exp (-Complex.I * z) * theta3 z τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta2_eq_jacobiTheta₂, theta3_eq_jacobiTheta₂,
    show (z + Real.pi * τ / 2 + Real.pi * τ / 2) / Real.pi = z / Real.pi + τ by
      field_simp [hpi]; ring, jacobiTheta₂_add_left', ← mul_assoc]
  congr 1; rw [nomePow_def, nomePow_def, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; field_simp [hpi]; ring

private lemma exp_neg_I_add_pi_div_two (z : ℂ) :
    Complex.exp (-Complex.I * (z + Real.pi / 2)) = -Complex.I * Complex.exp (-Complex.I * z) := by
  rw [show -Complex.I * (z + Real.pi / 2) = -Complex.I * z + -(Real.pi / 2 * Complex.I) by ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]; ring

/-- Shift $\theta_4(z + \pi\tau / 2 \mid \tau) = i q^{-1/8} e^{-iz} \theta_1(z|\tau)$. -/
theorem theta4_add_pi_mul_tau_div_two (z τ : ℂ) :
    theta4 (z + Real.pi * τ / 2) τ =
      Complex.I * nomePow τ (-1 / 8) * Complex.exp (-Complex.I * z) * theta1 z τ := by
  rw [← theta3_add_pi_div_two,
    show z + Real.pi * τ / 2 + Real.pi / 2 = (z + Real.pi / 2) + Real.pi * τ / 2 by ring,
    theta3_add_pi_mul_tau_div_two, theta2_add_pi_div_two, exp_neg_I_add_pi_div_two]; ring

/-- Shift $\theta_1(z + \pi\tau / 2 \mid \tau) = i q^{-1/8} e^{-iz} \theta_4(z|\tau)$. -/
theorem theta1_add_pi_mul_tau_div_two (z τ : ℂ) :
    theta1 (z + Real.pi * τ / 2) τ =
      Complex.I * nomePow τ (-1 / 8) * Complex.exp (-Complex.I * z) * theta4 z τ := by
  have h : theta1 (z + Real.pi * τ / 2) τ = -theta2 (z + Real.pi * τ / 2 + Real.pi / 2) τ := by
    linear_combination theta2_add_pi_div_two (z + Real.pi * τ / 2) τ
  rw [h, show z + Real.pi * τ / 2 + Real.pi / 2 = (z + Real.pi / 2) + Real.pi * τ / 2 by ring,
    theta2_add_pi_mul_tau_div_two, theta3_add_pi_div_two, exp_neg_I_add_pi_div_two]; ring

private lemma half_tau_factor_sq (z τ : ℂ) :
    nomePow τ (-1 / 8) * Complex.exp (-Complex.I * (z + Real.pi * τ / 2)) *
        (nomePow τ (-1 / 8) * Complex.exp (-Complex.I * z)) =
      nomePow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) := by
  rw [nomePow_def, nomePow_def, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]; congr 1; ring

/-- Shift $\theta_1(z + \pi\tau \mid \tau) = -q^{-1/2} e^{-2iz} \theta_1(z|\tau)$. -/
theorem theta1_add_pi_mul_tau (z τ : ℂ) :
    theta1 (z + Real.pi * τ) τ =
      -nomePow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) * theta1 z τ := by
  rw [show z + Real.pi * τ = (z + Real.pi * τ / 2) + Real.pi * τ / 2 by ring,
    theta1_add_pi_mul_tau_div_two, theta4_add_pi_mul_tau_div_two]
  linear_combination (nomePow τ (-1 / 8) * Complex.exp (-Complex.I * (z + Real.pi * τ / 2)) *
    (nomePow τ (-1 / 8) * Complex.exp (-Complex.I * z)) * Complex.I_sq -
      half_tau_factor_sq z τ) * theta1 z τ

/-- Shift $\theta_2(z + \pi\tau \mid \tau) = q^{-1/2} e^{-2iz} \theta_2(z|\tau)$. -/
theorem theta2_add_pi_mul_tau (z τ : ℂ) :
    theta2 (z + Real.pi * τ) τ =
      nomePow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) * theta2 z τ := by
  rw [show z + Real.pi * τ = (z + Real.pi * τ / 2) + Real.pi * τ / 2 by ring,
    theta2_add_pi_mul_tau_div_two, theta3_add_pi_mul_tau_div_two, ← mul_assoc, half_tau_factor_sq]

/-- Shift $\theta_3(z + \pi\tau \mid \tau) = q^{-1/2} e^{-2iz} \theta_3(z|\tau)$. -/
theorem theta3_add_pi_mul_tau (z τ : ℂ) :
    theta3 (z + Real.pi * τ) τ =
      nomePow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) * theta3 z τ := by
  rw [show z + Real.pi * τ = (z + Real.pi * τ / 2) + Real.pi * τ / 2 by ring,
    theta3_add_pi_mul_tau_div_two, theta2_add_pi_mul_tau_div_two, ← mul_assoc, half_tau_factor_sq]

/-- Shift $\theta_4(z + \pi\tau \mid \tau) = -q^{-1/2} e^{-2iz} \theta_4(z|\tau)$. -/
theorem theta4_add_pi_mul_tau (z τ : ℂ) :
    theta4 (z + Real.pi * τ) τ =
      -nomePow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) * theta4 z τ := by
  rw [show z + Real.pi * τ = (z + Real.pi * τ / 2) + Real.pi * τ / 2 by ring,
    theta4_add_pi_mul_tau_div_two, theta1_add_pi_mul_tau_div_two]
  linear_combination (nomePow τ (-1 / 8) * Complex.exp (-Complex.I * (z + Real.pi * τ / 2)) *
    (nomePow τ (-1 / 8) * Complex.exp (-Complex.I * z)) * Complex.I_sq -
      half_tau_factor_sq z τ) * theta4 z τ

/-- Integer multiple period shift $\theta_2(z + k\pi \mid \tau) = (-1)^k \theta_2(z|\tau)$. -/
theorem theta2_add_int_mul_pi (z τ : ℂ) (k : ℤ) :
    theta2 (z + (k : ℂ) * Real.pi) τ = (-1 : ℂ) ^ k * theta2 z τ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ a ih =>
    rw [show z + (((a : ℤ) + 1 : ℤ) : ℂ) * Real.pi = z + ((a : ℤ) : ℂ) * Real.pi + Real.pi by
      rw [Int.cast_add, Int.cast_one]; ring, theta2_add_pi, ih, zpow_add_one₀ (by norm_num)]; ring
  | pred a ih =>
    have hstep := theta2_add_pi (z + ((-(a : ℤ) - 1 : ℤ) : ℂ) * Real.pi) τ
    rw [show z + ((-(a : ℤ) - 1 : ℤ) : ℂ) * Real.pi + Real.pi = z + ((-(a : ℤ) : ℤ) : ℂ) * Real.pi
      by rw [Int.cast_sub, Int.cast_one]; ring, ih] at hstep
    rw [show (-1 : ℂ) ^ (-(a : ℤ) - 1) = -((-1 : ℂ) ^ (-(a : ℤ))) by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; ring]
    linear_combination hstep

/-- Integer multiple period shift $\theta_3(z + k\pi \mid \tau) = \theta_3(z|\tau)$. -/
theorem theta3_add_int_mul_pi (z τ : ℂ) (k : ℤ) :
    theta3 (z + (k : ℂ) * Real.pi) τ = theta3 z τ := by
  have hper : Function.Periodic (fun w ↦ theta3 w τ) Real.pi := fun w ↦ theta3_add_pi w τ
  simpa using hper.int_mul k z

/-! ### 6. Ramanujan's Theta Functions $\varphi(q)$ and $\psi(q)$ -/

/-- Ramanujan's theta function $\varphi(q) = f(q, q)$. -/
noncomputable def ramanujanPhi (q : ℂ) : ℂ := ramanujanF q q

/-- Ramanujan's theta function $\psi(q) = f(q, q^3)$. -/
noncomputable def ramanujanPsi (q : ℂ) : ℂ := ramanujanF q (q ^ 3)

/-- Defining formula $\varphi(q) = f(q, q)$ for `ramanujanPhi`. -/
theorem ramanujanPhi_def (q : ℂ) : ramanujanPhi q = ramanujanF q q := rfl

/-- Defining formula $\psi(q) = f(q, q^3)$ for `ramanujanPsi`. -/
theorem ramanujanPsi_def (q : ℂ) : ramanujanPsi q = ramanujanF q (q ^ 3) := rfl

private lemma norm_pow_lt_one_of_lt_one {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

/-- Triple product $\varphi(q) = (q^2, -q, -q; q^2)_\infty$ for $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi q = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) := by
  have hqq : ‖q * q‖ < 1 := by simpa [← sq] using norm_pow_lt_one_of_lt_one hq two_pos
  rw [ramanujanPhi_def, ramanujanF_eq_qPochhammerInf hqq, ← sq]

/-- Square series $\varphi(q) = \sum_{n \in \mathbb{Z}} q^{n^2}$ for $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) : ramanujanPhi q = ∑' n : ℤ, q ^ (n ^ 2) := by
  rw [ramanujanPhi_eq_qPochhammerInf hq]
  have hsq := QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hq
  rw [tsum_congr (fun n : ℤ ↦ by rw [← zpow_natCast, Nat.cast_pow, Int.natAbs_sq])] at hsq
  rw [hsq]; ring

private lemma nome_two_mul_identities (τ : ℂ) :
    nome (2 * τ) = nome τ ^ 2 ∧ nomePow (2 * τ) (1 / 2) = nome τ :=
  ⟨by rw [← nomePow_one (2 * τ), nomePow_mul_left, mul_one, ← Nat.cast_ofNat, nomePow_natCast],
    by rw [nomePow_mul_left, show (2 : ℂ) * (1 / 2) = 1 by norm_num, nomePow_one]⟩

/-- Evaluation $\varphi(q) = \theta_3(0 \mid 2\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem ramanujanPhi_nome_eq_theta3 {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanPhi (nome τ) = theta3 0 (2 * τ) := by
  obtain ⟨hn2, hnh⟩ := nome_two_mul_identities τ
  rw [ramanujanPhi_eq_qPochhammerInf (norm_nome_lt_one hτ),
    theta3_eq_qPochhammerInf (by simp [hτ]) 0, hn2, hnh]; simp

/-- Triple product $\varphi(-q) = (q^2, q, q; q^2)_\infty$ for $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_neg_eq_qPochhammerInf_triple {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi (-q) = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) := by
  simpa [neg_sq] using ramanujanPhi_eq_qPochhammerInf (q := -q) (by rwa [norm_neg])

/-- Evaluation $\varphi(-q) = \theta_4(0 \mid 2\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem ramanujanPhi_neg_nome_eq_theta4 {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanPhi (-nome τ) = theta4 0 (2 * τ) := by
  obtain ⟨hn2, hnh⟩ := nome_two_mul_identities τ
  rw [ramanujanPhi_neg_eq_qPochhammerInf_triple (norm_nome_lt_one hτ),
    theta4_eq_qPochhammerInf (by simp [hτ]) 0, hn2, hnh]; simp

/-- Two-factor product $\varphi(-q) = (q; q)_\infty (q; q^2)_\infty$ for $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_neg_eq_qPochhammerInf_mul {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi (-q) = TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2) := by
  rw [ramanujanPhi_neg_eq_qPochhammerInf_triple hq,
    show TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) =
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) by ring,
    QSeries.qPochhammerInf_odd_mul_even hq]

/-- Quotient product $\varphi(-q) = (q; q)_\infty / (-q; q)_\infty$ for $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_neg_eq_qPochhammerInf_div {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi (-q) = TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q := by
  rw [ramanujanPhi_neg_eq_qPochhammerInf_mul hq, div_eq_mul_inv,
    eq_inv_of_mul_eq_one_right (QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq)]

private lemma ramanujanPsi_eq_neg_mul_even {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPsi q = TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_lt_one hq two_pos
  have hqq3 : ‖q * q ^ 3‖ < 1 := by
    simpa [show q * q ^ 3 = q ^ 4 by ring] using norm_pow_lt_one_of_lt_one hq (by decide)
  rw [ramanujanPsi_def, ramanujanF_eq_qPochhammerInf hqq3, show q * q ^ 3 = q ^ 4 by ring]
  have hev_odd : TauCeti.qPochhammerInf (-q) (q ^ 2) =
      TauCeti.qPochhammerInf (-q) (q ^ 4) * TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring, show -q * q ^ 2 = -(q ^ 3) by ring] using
      QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq2
  have hsq4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
  have hev2 : TauCeti.qPochhammerInf (-q) q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) := by
    simpa [show -q * q = -(q ^ 2) by ring] using QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [hsq4, hev2]; linear_combination -TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
    TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) * hev_odd

/-- Triangular series $\psi(q) = \sum_{n = 0}^\infty q^{n(n+1)/2}$ for $\lVert q \rVert < 1$. -/
theorem ramanujanPsi_eq_tsum_nat {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPsi q = ∑' n : ℕ, q ^ (n * (n + 1) / 2) := by
  rw [ramanujanPsi_eq_neg_mul_even hq, QSeries.tsum_pow_tri_eq_qPochhammerInf hq]

/-- Triple product $\psi(q) = (q, -q, -q; q)_\infty$ for $\lVert q \rVert < 1$. -/
theorem ramanujanPsi_eq_qPochhammerInf_triple {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPsi q = TauCeti.qPochhammerInf q q *
      TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (-q) q := by
  rw [ramanujanPsi_eq_neg_mul_even hq, QCalculus.qPochhammerInf_sq_eq_mul_neg q hq]; ring

/-- Quotient product $\psi(q) = (q^2; q^2)_\infty / (q; q^2)_\infty$ for $\lVert q \rVert < 1$. -/
theorem ramanujanPsi_eq_qPochhammerInf_div {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPsi q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
  rw [ramanujanPsi_eq_neg_mul_even hq, QCalculus.qPochhammerInf_neg_eq_inv_odd hq, inv_mul_eq_div]

private lemma nome_four_mul_identities (τ : ℂ) :
    nome (4 * τ) = nome τ ^ 4 ∧ nomePow (4 * τ) (1 / 2) = nome τ ^ 2 ∧
      Complex.exp (2 * Complex.I * (Real.pi * τ)) = nome τ ∧
      Complex.exp (-2 * Complex.I * (Real.pi * τ)) = (nome τ)⁻¹ :=
  ⟨by rw [← nomePow_one (4 * τ), nomePow_mul_left, mul_one,
        show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, nomePow_natCast],
    by rw [nomePow_mul_left, show (4 : ℂ) * (1 / 2) = ((2 : ℕ) : ℂ) by norm_num, nomePow_natCast],
    by rw [nome_def]; congr 1; ring,
    by rw [show -2 * Complex.I * (Real.pi * τ) = -(2 * Real.pi * Complex.I * τ) by ring,
        Complex.exp_neg, nome_def]⟩

private lemma four_tau_prefactor (τ : ℂ) :
    nomePow (4 * τ) (-1 / 8) * Complex.exp (-Complex.I * -(Real.pi * τ)) = 1 := by
  rw [nomePow_def, ← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I * (-1 / 8) * (4 * τ) +
    -Complex.I * -(Real.pi * τ) = 0 by ring, Complex.exp_zero]

/-- Evaluation $\psi(q) = \theta_3(\pi\tau \mid 4\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem ramanujanPsi_nome_eq_theta3_four {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanPsi (nome τ) = theta3 (Real.pi * τ) (4 * τ) := by
  have hqq3 : ‖nome τ * nome τ ^ 3‖ < 1 := by
    simpa [show nome τ * nome τ ^ 3 = nome τ ^ 4 by ring] using
      norm_pow_lt_one_of_lt_one (norm_nome_lt_one hτ) (by decide)
  obtain ⟨hn4, hnh, hexp1, hexp2⟩ := nome_four_mul_identities τ
  have hq_ne : nome τ ≠ 0 := nome_ne_zero τ
  rw [ramanujanPsi_def, ramanujanF_eq_qPochhammerInf hqq3, theta3_eq_qPochhammerInf (by simp [hτ]),
    hn4, hnh, hexp1, hexp2, show nome τ * nome τ ^ 3 = nome τ ^ 4 by ring,
    show -(nome τ ^ 2) * nome τ = -(nome τ ^ 3) by ring,
    show -(nome τ ^ 2) * (nome τ)⁻¹ = -nome τ by field_simp [hq_ne]]; ring

/-- Evaluation $\psi(q) = \theta_2(\pi\tau \mid 4\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem ramanujanPsi_nome_eq_theta2_four {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanPsi (nome τ) = theta2 (Real.pi * τ) (4 * τ) := by
  rw [ramanujanPsi_nome_eq_theta3_four hτ]
  have hshift := theta2_add_pi_mul_tau_div_two (-(Real.pi * τ)) (4 * τ)
  rw [show -(Real.pi * τ) + Real.pi * (4 * τ) / 2 = Real.pi * τ by ring, theta3_neg] at hshift
  rw [hshift, four_tau_prefactor, one_mul]

/-- Evaluation $\psi(q) = \frac{1}{2} q^{-1/8} \theta_2(0|\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem ramanujanPsi_nome_eq_half_theta2 {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanPsi (nome τ) = (1 / 2 : ℂ) * nomePow τ (-1 / 8) * theta2 0 τ := by
  have hq : ‖nome τ‖ < 1 := norm_nome_lt_one hτ
  rw [ramanujanPsi_eq_qPochhammerInf_triple hq, theta2_eq_qPochhammerInf hτ 0]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  have hneg1 : TauCeti.qPochhammerInf (-1 : ℂ) (nome τ) =
      2 * TauCeti.qPochhammerInf (-nome τ) (nome τ) := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hq (-1 : ℂ); norm_num at h; exact h
  have hpow : nomePow τ (-1 / 8) * nomePow τ (1 / 8) = 1 := by
    rw [← nomePow_add, show (-1 / 8 : ℂ) + 1 / 8 = 0 by norm_num, nomePow_zero]
  rw [hneg1]
  linear_combination -(TauCeti.qPochhammerInf (nome τ) (nome τ) *
    TauCeti.qPochhammerInf (-nome τ) (nome τ) * TauCeti.qPochhammerInf (-nome τ) (nome τ)) * hpow

/-- Evaluation $\psi(-q) = \theta_4(\pi\tau \mid 4\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem ramanujanPsi_neg_nome_eq_theta4_four {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanPsi (-nome τ) = theta4 (Real.pi * τ) (4 * τ) := by
  have hqq3 : ‖-nome τ * (-nome τ) ^ 3‖ < 1 := by
    simpa [show -nome τ * (-nome τ) ^ 3 = nome τ ^ 4 by ring] using
      norm_pow_lt_one_of_lt_one (norm_nome_lt_one hτ) (by decide)
  obtain ⟨hn4, hnh, hexp1, hexp2⟩ := nome_four_mul_identities τ
  have hq_ne : nome τ ≠ 0 := nome_ne_zero τ
  rw [ramanujanPsi_def, ramanujanF_eq_qPochhammerInf hqq3, theta4_eq_qPochhammerInf (by simp [hτ]),
    hn4, hnh, hexp1, hexp2, show -nome τ * (-nome τ) ^ 3 = nome τ ^ 4 by ring, neg_neg,
    show -((-nome τ) ^ 3) = nome τ ^ 3 by ring, show nome τ ^ 2 * nome τ = nome τ ^ 3 by ring,
    show nome τ ^ 2 * (nome τ)⁻¹ = nome τ by field_simp [hq_ne]]; ring

/-- Evaluation $\psi(-q) = -i \theta_1(\pi\tau \mid 4\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem ramanujanPsi_neg_nome_eq_theta1_four {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanPsi (-nome τ) = -Complex.I * theta1 (Real.pi * τ) (4 * τ) := by
  rw [ramanujanPsi_neg_nome_eq_theta4_four hτ]
  have hshift := theta1_add_pi_mul_tau_div_two (-(Real.pi * τ)) (4 * τ)
  rw [show -(Real.pi * τ) + Real.pi * (4 * τ) / 2 = Real.pi * τ by ring, theta4_neg,
    show Complex.I * nomePow (4 * τ) (-1 / 8) * Complex.exp (-Complex.I * -(Real.pi * τ)) =
      Complex.I * (nomePow (4 * τ) (-1 / 8) * Complex.exp (-Complex.I * -(Real.pi * τ))) by ring,
    four_tau_prefactor, mul_one] at hshift
  rw [hshift, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- Quotient product $\psi(-q) = (q^2; q^2)_\infty / (-q; q^2)_\infty$ for $\lVert q \rVert < 1$. -/
theorem ramanujanPsi_neg_eq_qPochhammerInf_div {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPsi (-q) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf (-q) (q ^ 2) := by
  simpa [neg_sq] using ramanujanPsi_eq_qPochhammerInf_div (q := -q) (by rwa [norm_neg])

/-- Two-factor product $\psi(-q) = (q; q)_\infty (-q^2; q^2)_\infty$ for $\lVert q \rVert < 1$. -/
theorem ramanujanPsi_neg_eq_qPochhammerInf_mul {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPsi (-q) =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_lt_one hq two_pos
  have hne : TauCeti.qPochhammerInf (-q) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [norm_neg])
  rw [ramanujanPsi_neg_eq_qPochhammerInf_div hq, div_eq_iff hne,
    QCalculus.qPochhammerInf_sq_eq_mul_neg q hq]
  have hev : TauCeti.qPochhammerInf (-q) q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) := by
    simpa [show -q * q = -(q ^ 2) by ring] using QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [hev]; ring

end Papers.arxiv_2106_14034
