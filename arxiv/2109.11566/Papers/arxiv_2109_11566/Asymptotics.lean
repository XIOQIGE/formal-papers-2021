module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Rabinovich, R. Sengupta, E. Campos, V.
   Akshay, J. Biamonte, "Progress towards analytically optimal angles in quantum approximate
   optimisation", arXiv:2109.11566 (v1), https://arxiv.org/abs/2109.11566, DOI:
   https://doi.org/10.3390/math10152601. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11566.SingleLayer
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Large-$n$ Asymptotics and Parameter Concentration for Single-Layer QAOA

This module formalizes the remaining analytical results of Section 3 of `arXiv:2109.11566v1`
(`QAOA.tex`):
1. The transcendental critical-point equation Eq. (24) (`\eqref{eq_beta}`, `QAOA.tex:L258-267`):
   $\sin((n + 2)\beta) = \sin(2\beta)\cos^n\beta$, together with Eq. (26) (`\eqref{g2_k}`) at
   $\beta = k\pi / (n + 2)$.
2. Quantitative $1/n$ value comparison at the test angle $\beta_0 = \pi/(n+2)$ eliminating
   $\beta \in [2\pi/(n+1), \pi/2)$ and isolating $(n+2)\beta \in (\pi/2, \pi)$ for all $n \ge 18$.
3. Remark 10 explicit $O(n^{-3})$ higher-order asymptotics Eqs. (28)--(29) (`\eqref{final_beta}`,
   `\eqref{final_gamma}`, `QAOA.tex:L291-295`): $\beta_n = \pi/n - 4\pi/n^2 + O(n^{-3})$ and
   $\gamma_n = \pi - 2\pi/n + 8\pi/n^2 + O(n^{-3})$.
4. **Theorem 9** (`\label{opt_beta}`, `QAOA.tex:L250-286`): $n \beta_n \to \pi$ and
   $\gamma_n \to \pi$ as $n \to \infty$ for arbitrary restricted optimizer sequences (and
   $\gamma_n \to \pi$, $n \min(\beta_n, \pi - \beta_n) \to \pi$ on $[0, 2\pi) \times [0, \pi)$).
5. Remark 11 (`QAOA.tex:L297-299`) single-layer $O(n^{-2})$ parameter concentration
   $|\beta_{n+1} - \beta_n| = O(n^{-2})$ and $|\gamma_{n+1} - \gamma_n| = O(n^{-2})$.

## Main declarations

- `Papers.arxiv_2109_11566.im_exp_I_gamma_mul_sub_cos_pow_eq_zero`,
  `Papers.arxiv_2109_11566.im_exp_pi_sub_two_mul_eq_iff`,
  `Papers.arxiv_2109_11566.sin_add_two_mul_eq_of_isRestrictedOptOne`,
  `Papers.arxiv_2109_11566.sin_add_two_mul_eq_of_isUnrestrictedOptOne`:
  Eqs. (22)--(24) (`\eqref{eq_beta}`, `QAOA.tex:L258-267`).
- `Papers.arxiv_2109_11566.normSq_qaoaOverlapOne_linear_mul_two_pow_mul_pi_div`:
  exact evaluation Eq. (26) (`\eqref{g2_k}`, `QAOA.tex:L277`).
- `Papers.arxiv_2109_11566.final_beta`, `Papers.arxiv_2109_11566.final_gamma`:
  Remark 10 $O(n^{-3})$ asymptotic expansions Eqs. (28)--(29) (`\eqref{final_beta}`,
  `\eqref{final_gamma}`).
- `Papers.arxiv_2109_11566.opt_beta`, `Papers.arxiv_2109_11566.opt_beta_global`:
  Theorem 9 (`\label{opt_beta}`, `QAOA.tex:L250-286`).
- `Papers.arxiv_2109_11566.param_concentration_beta`,
  `Papers.arxiv_2109_11566.param_concentration_gamma`:
  Remark 11 $O(n^{-2})$ parameter concentration (`QAOA.tex:L297-299`).

## Source correspondence

- `QAOA.tex:L258-268` (Eqs. (22)--(24), `\eqref{eq_beta}`):
  `im_exp_I_gamma_mul_sub_cos_pow_eq_zero`, `im_exp_pi_sub_two_mul_eq_iff`,
  `sin_add_two_mul_eq_of_isRestrictedOptOne`, `sin_add_two_mul_eq_of_isUnrestrictedOptOne`.
- `QAOA.tex:L250-286` (Theorem 9 `\label{opt_beta}`, Eqs. (25)--(27), `\eqref{beta_k}`,
  `\eqref{g2_k}`): `normSq_qaoaOverlapOne_linear_mul_two_pow_mul_pi_div`,
  `beta_lt_two_pi_div_n_add_one`, `n_add_two_mul_beta_mem_Ioo`, `opt_beta`, `opt_beta_global`,
  `exists_isRestrictedOptOne_seq`.
- `QAOA.tex:L288-299` (Remark 10 Eqs. (28)--(29) `\eqref{final_beta}`, `\eqref{final_gamma}`, and
  Remark 11): `abs_beta_sub_asymptotic_le`, `abs_gamma_sub_asymptotic_le`, `final_beta`,
  `final_gamma`, `param_concentration_beta`, `param_concentration_gamma`.

## Formalization Notes

- For `IsGlobalOptOne` over $[0, 2\pi) \times [0, \pi)$, inversion symmetry produces a twin
  maximizer branch $(\pi + 2\tilde{\beta}_n, \pi - \tilde{\beta}_n)$ with $\gamma_n \to \pi$ but
  $\beta_n \to \pi$ rather than $0$; `opt_beta` holds unconditionally on the symmetry-reduced
  domain $[0, \pi) \times [0, \pi)$ (Remark 1, `QAOA.tex:L112`), while `opt_beta_global` states
  the general $[0, 2\pi) \times [0, \pi)$ limit $\gamma_n \to \pi$ and
  $n \min(\beta_n, \pi - \beta_n) \to \pi$.
-/

public section

open Filter Topology
open scoped Asymptotics

namespace Papers.arxiv_2109_11566

section TranscendentalEquation

variable {n : ℕ}

private lemma complex_exp_neg_I_mul_real_asymp (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Critical-$\gamma$ stationarity relation: when $\partial_\gamma |g|^2 = 0$ and
$\cos^n\beta \ne 0$, $\mathrm{Im}[e^{i\gamma}(e^{-in\beta} - \cos^n\beta)] = 0$. -/
theorem im_exp_I_gamma_mul_sub_cos_pow_eq_zero (t : Fin n → Bool) {γ β : ℝ}
    (hderiv : deriv (fun γ' ↦ ‖qaoaOverlapOne t γ' β‖ ^ 2) γ = 0)
    (hcos : Real.cos β ^ n ≠ 0) :
    (Complex.exp (Complex.I * γ) *
      (Complex.exp (-Complex.I * n * β) - (Complex.cos β) ^ n)).im = 0 := by
  have hgg := qaoaOverlapOne_g_gamma_of_deriv_eq_zero t hderiv hcos
  have hexp_inv : Complex.exp (Complex.I * (γ : ℂ)) * Complex.exp (-Complex.I * (γ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hid : qaoaOverlapOne t γ β * (Real.sqrt (2 ^ n) : ℂ) * Complex.exp (Complex.I * γ) =
      ((Real.cos β ^ n : ℝ) : ℂ) +
        Complex.exp (Complex.I * γ) *
          (Complex.exp (-Complex.I * n * β) - (Complex.cos β) ^ n) := by
    rw [qaoaOverlapOne_eq_explicit]
    have hpow : (Complex.cos (β : ℂ)) ^ n = ((Real.cos β ^ n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Complex.ofReal_pow]
    rw [hpow]
    calc (Complex.exp (-Complex.I * ↑γ) * ↑(Real.cos β ^ n) +
            (Complex.exp (-Complex.I * ↑n * ↑β) - ↑(Real.cos β ^ n))) *
          Complex.exp (Complex.I * ↑γ)
        = (Complex.exp (Complex.I * ↑γ) * Complex.exp (-Complex.I * ↑γ)) * ↑(Real.cos β ^ n) +
            Complex.exp (Complex.I * ↑γ) *
              (Complex.exp (-Complex.I * ↑n * ↑β) - ↑(Real.cos β ^ n)) := by ring
      _ = ↑(Real.cos β ^ n) + Complex.exp (Complex.I * ↑γ) *
            (Complex.exp (-Complex.I * ↑n * ↑β) - ↑(Real.cos β ^ n)) := by rw [hexp_inv, one_mul]
  have hreal : starRingEnd ℂ (qaoaOverlapOne t γ β * Complex.exp (Complex.I * γ)) =
      qaoaOverlapOne t γ β * Complex.exp (Complex.I * γ) := by
    have hconj_e : starRingEnd ℂ (Complex.exp (Complex.I * (γ : ℂ))) =
        Complex.exp (-Complex.I * (γ : ℂ)) := by
      rw [← Complex.exp_conj]
      simp
    rw [map_mul, hconj_e, hgg]
  have hreal_sqrt : starRingEnd ℂ
      (qaoaOverlapOne t γ β * (Real.sqrt (2 ^ n) : ℂ) * Complex.exp (Complex.I * γ)) =
      qaoaOverlapOne t γ β * (Real.sqrt (2 ^ n) : ℂ) * Complex.exp (Complex.I * γ) := by
    have hsqrt_conj : starRingEnd ℂ (Real.sqrt (2 ^ n) : ℂ) = (Real.sqrt (2 ^ n) : ℂ) := by simp
    calc starRingEnd ℂ (qaoaOverlapOne t γ β * (Real.sqrt (2 ^ n) : ℂ) *
            Complex.exp (Complex.I * γ))
        = starRingEnd ℂ (qaoaOverlapOne t γ β * Complex.exp (Complex.I * γ)) *
            starRingEnd ℂ (Real.sqrt (2 ^ n) : ℂ) := by rw [← map_mul]; congr 1; ring
      _ = (qaoaOverlapOne t γ β * Complex.exp (Complex.I * γ)) * (Real.sqrt (2 ^ n) : ℂ) := by
          rw [hreal, hsqrt_conj]
      _ = qaoaOverlapOne t γ β * (Real.sqrt (2 ^ n) : ℂ) * Complex.exp (Complex.I * γ) := by
          ring
  have him_lhs : (qaoaOverlapOne t γ β * (Real.sqrt (2 ^ n) : ℂ) *
      Complex.exp (Complex.I * γ)).im = 0 := by
    have him_eq := congrArg Complex.im hreal_sqrt
    rw [Complex.conj_im] at him_eq
    linarith
  rw [hid, Complex.add_im, Complex.ofReal_im, zero_add] at him_lhs
  exact him_lhs

/-- Substituting $\gamma = \pi - 2\beta$ into $\mathrm{Im}[e^{i\gamma}(e^{-in\beta} -
\cos^n\beta)] = 0$ is equivalent to $\sin((n + 2)\beta) = \sin(2\beta)\cos^n\beta$. -/
theorem im_exp_pi_sub_two_mul_eq_iff (n : ℕ) (β : ℝ) :
    (Complex.exp (Complex.I * ((Real.pi - 2 * β : ℝ) : ℂ)) *
        (Complex.exp (-Complex.I * n * β) - (Complex.cos β) ^ n)).im = 0 ↔
      Real.sin (((n : ℝ) + 2) * β) = Real.sin (2 * β) * Real.cos β ^ n := by
  have hexp_pi : Complex.exp (Complex.I * ((Real.pi - 2 * β : ℝ) : ℂ)) =
      -Complex.exp (-Complex.I * ((2 * β : ℝ) : ℂ)) := by
    rw [show Complex.I * ((Real.pi - 2 * β : ℝ) : ℂ) =
        Real.pi * Complex.I + (-Complex.I * ((2 * β : ℝ) : ℂ)) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hprod : Complex.exp (Complex.I * ((Real.pi - 2 * β : ℝ) : ℂ)) *
      (Complex.exp (-Complex.I * n * β) - (Complex.cos β) ^ n) =
      -(Complex.exp (-Complex.I * ((((n : ℝ) + 2) * β : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((2 * β : ℝ) : ℂ)) * ((Real.cos β ^ n : ℝ) : ℂ)) := by
    rw [hexp_pi]
    have hpow : (Complex.cos (β : ℂ)) ^ n = ((Real.cos β ^ n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Complex.ofReal_pow]
    have hmul : Complex.exp (-Complex.I * ((2 * β : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * n * β) =
        Complex.exp (-Complex.I * ((((n : ℝ) + 2) * β : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hpow]
    linear_combination -hmul
  rw [hprod, complex_exp_neg_I_mul_real_asymp (((n : ℝ) + 2) * β),
    complex_exp_neg_I_mul_real_asymp (2 * β)]
  have him : (-(↑(Real.cos (((n : ℝ) + 2) * β)) -
        Complex.I * ↑(Real.sin (((n : ℝ) + 2) * β)) -
      (↑(Real.cos (2 * β)) - Complex.I * ↑(Real.sin (2 * β))) *
        ↑(Real.cos β ^ n))).im =
      Real.sin (((n : ℝ) + 2) * β) - Real.sin (2 * β) * Real.cos β ^ n := by
    simp only [Complex.neg_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [him, sub_eq_zero]

/-- Transcendental critical-point equation for restricted single-layer optimizers: for $n \ge 1$,
every restricted maximizer $(\gamma, \beta) \in [0, \pi) \times [0, \pi)$ satisfies
$\sin((n + 2)\beta) = \sin(2\beta)\cos^n\beta$. -/
theorem sin_add_two_mul_eq_of_isRestrictedOptOne (hn : 1 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsRestrictedOptOne t γ β) :
    Real.sin (((n : ℝ) + 2) * β) = Real.sin (2 * β) * Real.cos β ^ n := by
  have hlin := linear_relation hn hopt
  have hmem := isRestrictedOptOne_mem_Ioo hn hopt
  have hcos_pos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hmem.2.1], hmem.2.2⟩
  have hunr := (isUnrestrictedOptOne_iff t γ β).mp (isUnrestrictedOptOne_of_isRestrictedOptOne hopt)
  have hd_gamma : deriv (fun γ' ↦ ‖qaoaOverlapOne t γ' β‖ ^ 2) γ = 0 := by
    have hmax : IsLocalMax (fun γ' ↦ ‖qaoaOverlapOne t γ' β‖ ^ 2) γ := by
      refine IsMaxOn.isLocalMax ?_ Filter.univ_mem
      intro γ' _
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hunr γ' β)
    exact hmax.deriv_eq_zero
  have him := im_exp_I_gamma_mul_sub_cos_pow_eq_zero t hd_gamma (pow_ne_zero n hcos_pos.ne')
  rw [hlin] at him
  exact (im_exp_pi_sub_two_mul_eq_iff n β).mp him

/-- Transcendental critical-point equation for unrestricted single-layer optimizers: for $n \ge 1$,
every unrestricted maximizer $(\gamma, \beta) \in \mathbb{R}^2$ satisfies
$\sin((n + 2)\beta) = \sin(2\beta)\cos^n\beta$. -/
theorem sin_add_two_mul_eq_of_isUnrestrictedOptOne (hn : 1 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsUnrestrictedOptOne t γ β) :
    Real.sin (((n : ℝ) + 2) * β) = Real.sin (2 * β) * Real.cos β ^ n := by
  have hlin := (linear_relation_unrestricted hn hopt).1
  have hopt' := (isUnrestrictedOptOne_iff t γ β).mp hopt
  have hgt : ‖qaoaOverlapOne t 0 0‖ < ‖qaoaOverlapOne t γ β‖ := by
    obtain ⟨_, _, hbet⟩ := exists_strictly_better_than_zero hn t
    exact lt_of_lt_of_le hbet (hopt' _ _)
  have hcos_ne : Real.cos β ≠ 0 := by
    intro h0
    exact absurd (norm_qaoaOverlapOne_le_zero_of_cos_eq_zero hn t h0) (not_le_of_gt hgt)
  have hd_gamma : deriv (fun γ' ↦ ‖qaoaOverlapOne t γ' β‖ ^ 2) γ = 0 := by
    have hmax : IsLocalMax (fun γ' ↦ ‖qaoaOverlapOne t γ' β‖ ^ 2) γ := by
      refine IsMaxOn.isLocalMax ?_ Filter.univ_mem
      intro γ' _
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hopt' γ' β)
    exact hmax.deriv_eq_zero
  have him := im_exp_I_gamma_mul_sub_cos_pow_eq_zero t hd_gamma (pow_ne_zero n hcos_ne)
  have hexp_eq : Complex.exp (Complex.I * (γ : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi - 2 * β : ℝ) : ℂ)) := by
    have hsplit : Complex.I * ((Real.pi - 2 * β : ℝ) : ℂ) =
        Real.pi * Complex.I + (-Complex.I * ((2 * β : ℝ) : ℂ)) := by
      push_cast; ring
    have hexp_inv : Complex.exp (Complex.I * ((2 * β : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * β : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hsplit2 : Complex.I * ((γ + 2 * β : ℝ) : ℂ) =
        Complex.I * (γ : ℂ) + Complex.I * ((2 * β : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit2, Complex.exp_add] at hlin
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I]
    calc Complex.exp (Complex.I * γ)
        = Complex.exp (Complex.I * γ) *
            (Complex.exp (Complex.I * ((2 * β : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((2 * β : ℝ) : ℂ))) := by rw [hexp_inv, mul_one]
      _ = (Complex.exp (Complex.I * γ) * Complex.exp (Complex.I * ((2 * β : ℝ) : ℂ))) *
            Complex.exp (-Complex.I * ((2 * β : ℝ) : ℂ)) := by ring
      _ = -1 * Complex.exp (-Complex.I * ((2 * β : ℝ) : ℂ)) := by rw [hlin]
  rw [hexp_eq] at him
  exact (im_exp_pi_sub_two_mul_eq_iff n β).mp him

/-- Exact squared overlap identity along $\gamma = \pi - 2\beta$ evaluated at
$\beta_k = k\pi/(n + 2)$:
$|g_1^{(t)}(\pi - 2\beta_k, \beta_k)|^2 2^n =
1 + 4\cos^{n+2}\frac{k\pi}{n+2}\left(\cos^n\frac{k\pi}{n+2} - (-1)^k\right)$. -/
theorem normSq_qaoaOverlapOne_linear_mul_two_pow_mul_pi_div (t : Fin n → Bool) (k : ℕ) :
    let βk : ℝ := (k : ℝ) * Real.pi / ((n : ℝ) + 2)
    ‖qaoaOverlapOne t (Real.pi - 2 * βk) βk‖ ^ 2 * (2 ^ n : ℝ) =
      1 + 4 * Real.cos βk ^ (n + 2) * (Real.cos βk ^ n - (-1 : ℝ) ^ k) := by
  intro βk
  rw [normSq_qaoaOverlapOne_linear_mul_two_pow]
  have harg : ((n : ℝ) + 1) * βk = (k : ℝ) * Real.pi - βk := by
    dsimp [βk]
    have hden : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [harg, Real.cos_nat_mul_pi_sub, pow_succ (Real.cos βk) (n + 1)]
  ring

end TranscendentalEquation

section QuantitativeBounds

variable {n : ℕ}

private lemma test_point_lower_bound (hn : 8 ≤ n) (t : Fin n → Bool) :
    let β₀ : ℝ := Real.pi / ((n : ℝ) + 2)
    let γ₀ : ℝ := Real.pi - 2 * β₀
    γ₀ ∈ Set.Ico 0 Real.pi ∧ β₀ ∈ Set.Ico 0 Real.pi ∧
      9 - 6 * Real.pi ^ 2 / ((n : ℝ) + 2) ≤ ‖qaoaOverlapOne t γ₀ β₀‖ ^ 2 * (2 ^ n : ℝ) := by
  intro β₀ γ₀
  have hn_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmem := exists_strictly_better_than_zero (by omega : 1 ≤ n) t
  have hγ₀ : γ₀ ∈ Set.Ico 0 Real.pi := ⟨hmem.1.1.le, hmem.1.2⟩
  have hβ₀ : β₀ ∈ Set.Ico 0 Real.pi :=
    ⟨hmem.2.1.1.le, lt_trans hmem.2.1.2 (by linarith [Real.pi_pos])⟩
  refine ⟨hγ₀, hβ₀, ?_⟩
  have hval := normSq_qaoaOverlapOne_linear_mul_two_pow_mul_pi_div t 1
  dsimp at hval
  simp only [Nat.cast_one, one_mul, pow_one] at hval
  change ‖qaoaOverlapOne t γ₀ β₀‖ ^ 2 * (2 ^ n : ℝ) =
    1 + 4 * Real.cos β₀ ^ (n + 2) * (Real.cos β₀ ^ n - (-1 : ℝ)) at hval
  have ha_nonneg : 0 ≤ β₀ ^ 2 / 2 := by positivity
  have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have ha_lt : β₀ ^ 2 / 2 < 1 / 2 := by
    dsimp [β₀]
    rw [div_pow, div_div, div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith
  have h1a_pos : 0 < 1 - β₀ ^ 2 / 2 := by linarith
  have hcos_ge : 1 - β₀ ^ 2 / 2 ≤ Real.cos β₀ := Real.one_sub_sq_div_two_le_cos
  have hsub_eq : 1 - β₀ ^ 2 / 2 = 1 + -(β₀ ^ 2 / 2) := sub_eq_add_neg _ _
  have hpow_np2 : 1 - ((n + 2 : ℕ) : ℝ) * (β₀ ^ 2 / 2) ≤ Real.cos β₀ ^ (n + 2) := by
    have hb := one_add_mul_le_pow (a := -(β₀ ^ 2 / 2)) (by linarith) (n + 2)
    rw [← hsub_eq, mul_neg, ← sub_eq_add_neg] at hb
    exact hb.trans (pow_le_pow_left₀ h1a_pos.le hcos_ge (n + 2))
  have hpow_n : 1 - ((n : ℕ) : ℝ) * (β₀ ^ 2 / 2) ≤ Real.cos β₀ ^ n := by
    have hb := one_add_mul_le_pow (a := -(β₀ ^ 2 / 2)) (by linarith) n
    rw [← hsub_eq, mul_neg, ← sub_eq_add_neg] at hb
    exact hb.trans (pow_le_pow_left₀ h1a_pos.le hcos_ge n)
  set u : ℝ := Real.pi ^ 2 / (2 * ((n : ℝ) + 2))
  have hu_eq : ((n + 2 : ℕ) : ℝ) * (β₀ ^ 2 / 2) = u := by
    dsimp [β₀, u]
    have hden : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
  have hu_ge_n : ((n : ℕ) : ℝ) * (β₀ ^ 2 / 2) ≤ u := by
    rw [← hu_eq]
    refine mul_le_mul_of_nonneg_right ?_ ha_nonneg
    push_cast
    linarith
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_lt : u < 1 / 2 := by
    dsimp [u]
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith
  have h1u : 1 - u ≤ Real.cos β₀ ^ (n + 2) := by linarith [hu_eq, hpow_np2]
  have h2u : 2 - u ≤ Real.cos β₀ ^ n + 1 := by linarith [hu_ge_n, hpow_n]
  have hprod : (1 - u) * (2 - u) ≤ Real.cos β₀ ^ (n + 2) * (Real.cos β₀ ^ n + 1) :=
    mul_le_mul h1u h2u (by linarith) (pow_nonneg (h1a_pos.le.trans hcos_ge) _)
  have hquad : 2 - 3 * u ≤ (1 - u) * (2 - u) := by nlinarith [sq_nonneg u]
  have h9 : 9 - 6 * Real.pi ^ 2 / ((n : ℝ) + 2) = 1 + 4 * (2 - 3 * u) := by
    dsimp [u]
    have hden : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hval, sub_neg_eq_add, h9]
  linarith

private lemma tail_upper_bound (hn : 16 ≤ n) (t : Fin n → Bool) {β : ℝ}
    (hβ_lo : 2 * Real.pi / ((n : ℝ) + 1) ≤ β) (hβ_hi : β < Real.pi / 2) :
    let β₀ : ℝ := Real.pi / ((n : ℝ) + 2)
    let γ₀ : ℝ := Real.pi - 2 * β₀
    ‖qaoaOverlapOne t (Real.pi - 2 * β) β‖ ^ 2 * (2 ^ n : ℝ) <
      ‖qaoaOverlapOne t γ₀ β₀‖ ^ 2 * (2 ^ n : ℝ) := by
  intro β₀ γ₀
  have hn_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlow := (test_point_lower_bound (by omega : 8 ≤ n) t).2.2
  change 9 - 6 * Real.pi ^ 2 / ((n : ℝ) + 2) ≤ ‖qaoaOverlapOne t γ₀ β₀‖ ^ 2 * (2 ^ n : ℝ) at hlow
  let x : ℝ := 2 * Real.pi / ((n : ℝ) + 1)
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hx_le_pi : x ≤ Real.pi := by
    dsimp [x]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_hi⟩
  have hcos_le : Real.cos β ≤ Real.cos x := by
    rcases eq_or_lt_of_le hβ_lo with rfl | hlt
    · exact le_rfl
    · exact (Real.strictAntiOn_cos ⟨hx_nonneg, hx_le_pi⟩
        ⟨by linarith [hx_nonneg], by linarith [hβ_hi, Real.pi_pos]⟩ hlt).le
  have hcos_sq_bnd : Real.cos x ≤ 1 - 2 / Real.pi ^ 2 * x ^ 2 :=
    Real.cos_le_one_sub_mul_cos_sq (by rw [abs_of_nonneg hx_nonneg]; exact hx_le_pi)
  have hy_eq : 2 / Real.pi ^ 2 * x ^ 2 = 8 / ((n : ℝ) + 1) ^ 2 := by
    dsimp [x]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hy_eq] at hcos_sq_bnd
  set y : ℝ := 8 / ((n : ℝ) + 1) ^ 2
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hy_lt : y < 1 := by
    dsimp [y]
    rw [div_lt_one (by positivity)]
    nlinarith
  have h1y_nonneg : 0 ≤ 1 - y := by linarith
  have hcos_pow_le : Real.cos β ^ (n + 1) ≤ (1 - y) ^ (n + 1) :=
    pow_le_pow_left₀ hcos_pos.le (hcos_le.trans hcos_sq_bnd) (n + 1)
  have h1py_pow : 1 + ((n + 1 : ℕ) : ℝ) * y ≤ (1 + y) ^ (n + 1) :=
    one_add_mul_le_pow (by linarith) (n + 1)
  have hprod_pow : (1 - y) ^ (n + 1) * (1 + y) ^ (n + 1) ≤ 1 := by
    rw [← mul_pow, show (1 - y) * (1 + y) = 1 - y ^ 2 by ring]
    exact pow_le_one₀ (by nlinarith) (by nlinarith [sq_nonneg y])
  have hden_pos : 0 < 1 + ((n + 1 : ℕ) : ℝ) * y := by positivity
  have hpow_recip : (1 - y) ^ (n + 1) ≤ 1 / (1 + ((n + 1 : ℕ) : ℝ) * y) := by
    rw [le_div_iff₀ hden_pos]
    calc (1 - y) ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℝ) * y)
        ≤ (1 - y) ^ (n + 1) * (1 + y) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left h1py_pow (pow_nonneg h1y_nonneg _)
      _ ≤ 1 := hprod_pow
  set w : ℝ := 1 - 8 / ((n : ℝ) + 9)
  have hw_eq : 1 / (1 + ((n + 1 : ℕ) : ℝ) * y) = w := by
    dsimp [y, w]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h9 : (n : ℝ) + 9 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hw_eq] at hpow_recip
  have hz_le_w : Real.cos β ^ (n + 1) ≤ w := hcos_pow_le.trans hpow_recip
  have hz_nonneg : 0 ≤ Real.cos β ^ (n + 1) := pow_nonneg hcos_pos.le _
  have hw_nonneg : 0 ≤ w := by
    dsimp [w]
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have hcos_neg_le : -Real.cos (((n : ℝ) + 1) * β) ≤ 1 := by
    linarith [Real.neg_one_le_cos (((n : ℝ) + 1) * β)]
  have hup_poly : ‖qaoaOverlapOne t (Real.pi - 2 * β) β‖ ^ 2 * (2 ^ n : ℝ) ≤
      1 + 4 * w * (w + 1) := by
    rw [normSq_qaoaOverlapOne_linear_mul_two_pow]
    have h1 : Real.cos β ^ (n + 1) * (Real.cos β ^ (n + 1) - Real.cos (((n : ℝ) + 1) * β)) ≤
        Real.cos β ^ (n + 1) * (Real.cos β ^ (n + 1) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hz_nonneg
    have h2 : Real.cos β ^ (n + 1) * (Real.cos β ^ (n + 1) + 1) ≤ w * (w + 1) :=
      mul_le_mul hz_le_w (by linarith) (by linarith) hw_nonneg
    linarith
  have hw_expand : 1 + 4 * w * (w + 1) =
      9 - 96 / ((n : ℝ) + 9) + 256 / ((n : ℝ) + 9) ^ 2 := by
    dsimp [w]
    have h9 : (n : ℝ) + 9 ≠ 0 := by positivity
    field_simp
    ring
  have hstrict : 9 - 96 / ((n : ℝ) + 9) + 256 / ((n : ℝ) + 9) ^ 2 <
      9 - 6 * Real.pi ^ 2 / ((n : ℝ) + 2) := by
    have h6pi2 : 6 * Real.pi ^ 2 < 60 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have h60_le : 9 - 60 / ((n : ℝ) + 2) < 9 - 6 * Real.pi ^ 2 / ((n : ℝ) + 2) := by
      have hdiv : 6 * Real.pi ^ 2 / ((n : ℝ) + 2) < 60 / ((n : ℝ) + 2) :=
        div_lt_div_of_pos_right h6pi2 (by positivity)
      linarith
    have hdiff : (9 - 60 / ((n : ℝ) + 2)) -
        (9 - 96 / ((n : ℝ) + 9) + 256 / ((n : ℝ) + 9) ^ 2) =
        (36 * (n : ℝ) ^ 2 - 280 * (n : ℝ) - 3644) /
          (((n : ℝ) + 2) * ((n : ℝ) + 9) ^ 2) := by
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h9 : (n : ℝ) + 9 ≠ 0 := by positivity
      field_simp
      ring
    have hnum_pos : 0 < 36 * (n : ℝ) ^ 2 - 280 * (n : ℝ) - 3644 := by
      have hsq : 0 ≤ ((n : ℝ) - 16) ^ 2 := sq_nonneg _
      nlinarith
    have hgap : 0 < (9 - 60 / ((n : ℝ) + 2)) -
        (9 - 96 / ((n : ℝ) + 9) + 256 / ((n : ℝ) + 9) ^ 2) := by
      rw [hdiff]
      exact div_pos hnum_pos (by positivity)
    linarith
  linarith [hup_poly, hw_expand, hstrict, hlow]

/-- Tail elimination: for $n \ge 16$, every restricted single-layer optimizer $(\gamma, \beta)$
satisfies $\beta < 2\pi / (n + 1)$. -/
theorem beta_lt_two_pi_div_n_add_one (hn : 16 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsRestrictedOptOne t γ β) :
    β < 2 * Real.pi / ((n : ℝ) + 1) := by
  by_contra hge
  push Not at hge
  have hlin := linear_relation (by omega : 1 ≤ n) hopt
  have hmem := isRestrictedOptOne_mem_Ioo (by omega : 1 ≤ n) hopt
  have hlt := tail_upper_bound hn t hge hmem.2.2
  set β₀ : ℝ := Real.pi / ((n : ℝ) + 2)
  set γ₀ : ℝ := Real.pi - 2 * β₀
  have htest := test_point_lower_bound (by omega : 8 ≤ n) t
  have hopt_le := ((isRestrictedOptOne_iff t γ β).mp hopt).2.2 γ₀ htest.1 β₀ htest.2.1
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsq_le : ‖qaoaOverlapOne t γ₀ β₀‖ ^ 2 * (2 ^ n : ℝ) ≤
      ‖qaoaOverlapOne t (Real.pi - 2 * β) β‖ ^ 2 * (2 ^ n : ℝ) := by
    rw [← hlin]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hopt_le)
      h2pos.le
  linarith

/-- For $n \ge 18$, every restricted single-layer optimizer $(\gamma, \beta)$ satisfies
$\pi / 2 < (n + 2)\beta < \pi$. -/
theorem n_add_two_mul_beta_mem_Ioo (hn : 18 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsRestrictedOptOne t γ β) :
    Real.pi / 2 < ((n : ℝ) + 2) * β ∧ ((n : ℝ) + 2) * β < Real.pi := by
  have hn_r : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlin := linear_relation (by omega : 1 ≤ n) hopt
  have hmem := isRestrictedOptOne_mem_Ioo (by omega : 1 ≤ n) hopt
  have hβ_pos : 0 < β := hmem.2.1
  have hβ_ub : β < 2 * Real.pi / ((n : ℝ) + 1) :=
    beta_lt_two_pi_div_n_add_one (by omega : 16 ≤ n) hopt
  have hsin_eq := sin_add_two_mul_eq_of_isRestrictedOptOne (by omega : 1 ≤ n) hopt
  have h2β_lt_pi : 2 * β < Real.pi := by
    have h4pi : 2 * (2 * Real.pi / ((n : ℝ) + 1)) < Real.pi := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    linarith
  have hsin_pos : 0 < Real.sin (((n : ℝ) + 2) * β) := by
    rw [hsin_eq]
    have hs : 0 < Real.sin (2 * β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h2β_lt_pi
    have hc : 0 < Real.cos β :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmem.2.2⟩
    exact mul_pos hs (pow_pos hc n)
  have hprod_lt : ((n : ℝ) + 2) * β < 5 * Real.pi / 2 := by
    have hmul : ((n : ℝ) + 2) * (2 * Real.pi / ((n : ℝ) + 1)) < 5 * Real.pi / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [Real.pi_pos]
    have hlt := mul_lt_mul_of_pos_left hβ_ub (by positivity : 0 < (n : ℝ) + 2)
    linarith
  have htest := test_point_lower_bound (by omega : 8 ≤ n) t
  set β₀ : ℝ := Real.pi / ((n : ℝ) + 2)
  set γ₀ : ℝ := Real.pi - 2 * β₀
  have hopt_le := ((isRestrictedOptOne_iff t γ β).mp hopt).2.2 γ₀ htest.1 β₀ htest.2.1
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hopt_sq : ‖qaoaOverlapOne t γ₀ β₀‖ ^ 2 * (2 ^ n : ℝ) ≤
      ‖qaoaOverlapOne t (Real.pi - 2 * β) β‖ ^ 2 * (2 ^ n : ℝ) := by
    rw [← hlin]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hopt_le)
      h2pos.le
  have h6lt : 6 < ‖qaoaOverlapOne t γ₀ β₀‖ ^ 2 * (2 ^ n : ℝ) := by
    have h6pi2 : 6 * Real.pi ^ 2 < 60 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have hdiv : 6 * Real.pi ^ 2 / ((n : ℝ) + 2) < 3 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith [htest.2.2]
  have h_lt_pi : ((n : ℝ) + 2) * β < Real.pi := by
    by_contra hge_pi
    push Not at hge_pi
    rcases le_or_gt (((n : ℝ) + 2) * β) (2 * Real.pi) with hle2 | hgt2
    · have hpi_add : Real.sin (((n : ℝ) + 2) * β) =
          -Real.sin (((n : ℝ) + 2) * β - Real.pi) := by
        have hid : ((n : ℝ) + 2) * β = Real.pi + (((n : ℝ) + 2) * β - Real.pi) := by ring
        nth_rw 1 [hid]
        rw [Real.sin_add, Real.sin_pi, Real.cos_pi]
        ring
      have hsn : 0 ≤ Real.sin (((n : ℝ) + 2) * β - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    · let u : ℝ := 2 * Real.pi - ((n : ℝ) + 1) * β
      have hu_pos : 0 < u := by
        dsimp [u]
        have hlt : ((n : ℝ) + 1) * β < 2 * Real.pi := by
          have := mul_lt_mul_of_pos_left hβ_ub (by positivity : 0 < (n : ℝ) + 1)
          rw [mul_div_cancel₀ _ (by positivity)] at this
          exact this
        linarith
      have hu_ub : u < 2 * Real.pi / ((n : ℝ) + 1) := by
        have hu_lt_β : u < β := by dsimp [u]; linarith
        exact hu_lt_β.trans hβ_ub
      have hcos_np1 : Real.cos (((n : ℝ) + 1) * β) = Real.cos u := by
        dsimp [u]
        rw [Real.cos_two_pi_sub]
      have hcos_lb : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
      have hcos_bnd : 1 - 2 * Real.pi ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ Real.cos (((n : ℝ) + 1) * β) := by
        rw [hcos_np1]
        have hu2 : u ^ 2 ≤ (2 * Real.pi / ((n : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ hu_pos.le hu_ub.le 2
        have hfrac : u ^ 2 / 2 ≤ 2 * Real.pi ^ 2 / ((n : ℝ) + 1) ^ 2 := by
          rw [show 2 * Real.pi ^ 2 / ((n : ℝ) + 1) ^ 2 =
            (2 * Real.pi / ((n : ℝ) + 1)) ^ 2 / 2 by rw [div_pow]; ring]
          linarith
        linarith
      have hcos_pos : 0 < Real.cos β :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmem.2.2⟩
      have hcos_pow_le1 : Real.cos β ^ (n + 1) ≤ 1 :=
        pow_le_one₀ hcos_pos.le (Real.cos_le_one β)
      have hmul_le : Real.cos β ^ (n + 1) *
          (Real.cos β ^ (n + 1) - Real.cos (((n : ℝ) + 1) * β)) ≤
          2 * Real.pi ^ 2 / ((n : ℝ) + 1) ^ 2 := by
        by_cases hsign : 0 ≤ Real.cos β ^ (n + 1) - Real.cos (((n : ℝ) + 1) * β)
        · calc Real.cos β ^ (n + 1) *
                (Real.cos β ^ (n + 1) - Real.cos (((n : ℝ) + 1) * β))
              ≤ 1 * (2 * Real.pi ^ 2 / ((n : ℝ) + 1) ^ 2) :=
                mul_le_mul hcos_pow_le1 (by linarith) hsign zero_le_one
            _ = 2 * Real.pi ^ 2 / ((n : ℝ) + 1) ^ 2 := one_mul _
        · have hnp : Real.cos β ^ (n + 1) *
              (Real.cos β ^ (n + 1) - Real.cos (((n : ℝ) + 1) * β)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hcos_pos.le (n + 1)) (le_of_not_ge hsign)
          exact hnp.trans (by positivity)
      have hup_tail : ‖qaoaOverlapOne t (Real.pi - 2 * β) β‖ ^ 2 * (2 ^ n : ℝ) ≤
          1 + 8 * Real.pi ^ 2 / ((n : ℝ) + 1) ^ 2 := by
        rw [normSq_qaoaOverlapOne_linear_mul_two_pow]
        have h4 : 4 * (Real.cos β ^ (n + 1) *
              (Real.cos β ^ (n + 1) - Real.cos (((n : ℝ) + 1) * β))) ≤
            8 * Real.pi ^ 2 / ((n : ℝ) + 1) ^ 2 := by
          calc 4 * (Real.cos β ^ (n + 1) *
                  (Real.cos β ^ (n + 1) - Real.cos (((n : ℝ) + 1) * β)))
              ≤ 4 * (2 * Real.pi ^ 2 / ((n : ℝ) + 1) ^ 2) :=
                mul_le_mul_of_nonneg_left hmul_le (by norm_num)
            _ = 8 * Real.pi ^ 2 / ((n : ℝ) + 1) ^ 2 := by ring
        linarith
      have hsmall : 8 * Real.pi ^ 2 / ((n : ℝ) + 1) ^ 2 < 1 := by
        rw [div_lt_one (by positivity)]
        have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
        nlinarith
      linarith
  have h_gt_pi2 : Real.pi / 2 < ((n : ℝ) + 2) * β := by
    by_contra hle_pi2
    push Not at hle_pi2
    have hnp1_pos : 0 < ((n : ℝ) + 1) * β := by positivity
    have hnp1_lt : ((n : ℝ) + 1) * β < Real.pi / 2 := by nlinarith
    have hcos_np1_pos : 0 < Real.cos (((n : ℝ) + 1) * β) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hnp1_lt⟩
    have hcos_pos : 0 < Real.cos β :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmem.2.2⟩
    have hcos_pow_le1 : Real.cos β ^ (n + 1) ≤ 1 :=
      pow_le_one₀ hcos_pos.le (Real.cos_le_one β)
    have hmul : Real.cos β ^ (n + 1) *
        (Real.cos β ^ (n + 1) - Real.cos (((n : ℝ) + 1) * β)) ≤ 1 := by
      by_cases hsign : 0 ≤ Real.cos β ^ (n + 1) - Real.cos (((n : ℝ) + 1) * β)
      · calc Real.cos β ^ (n + 1) *
              (Real.cos β ^ (n + 1) - Real.cos (((n : ℝ) + 1) * β))
            ≤ 1 * 1 := mul_le_mul hcos_pow_le1 (by linarith) hsign zero_le_one
          _ = 1 := one_mul 1
      · have hnp : Real.cos β ^ (n + 1) *
            (Real.cos β ^ (n + 1) - Real.cos (((n : ℝ) + 1) * β)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hcos_pos.le (n + 1)) (le_of_not_ge hsign)
        linarith
    have hup5 : ‖qaoaOverlapOne t (Real.pi - 2 * β) β‖ ^ 2 * (2 ^ n : ℝ) ≤ 5 := by
      rw [normSq_qaoaOverlapOne_linear_mul_two_pow]
      linarith
    linarith
  exact ⟨h_gt_pi2, h_lt_pi⟩

private lemma y_upper_bound (hn : 18 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsRestrictedOptOne t γ β) :
    let y : ℝ := Real.pi - ((n : ℝ) + 2) * β
    0 < y ∧ y < Real.pi / 2 ∧ y ≤ Real.pi ^ 2 / ((n : ℝ) + 2) ∧
      Real.sin y = Real.sin (2 * β) * Real.cos β ^ n := by
  intro y
  have hIoo := n_add_two_mul_beta_mem_Ioo hn hopt
  have hmem := isRestrictedOptOne_mem_Ioo (by omega : 1 ≤ n) hopt
  have hsin_eq := sin_add_two_mul_eq_of_isRestrictedOptOne (by omega : 1 ≤ n) hopt
  have hy_pos : 0 < y := by dsimp [y]; linarith [hIoo.2]
  have hy_lt : y < Real.pi / 2 := by dsimp [y]; linarith [hIoo.1]
  have hsin_y : Real.sin y = Real.sin (2 * β) * Real.cos β ^ n := by
    dsimp [y]
    rw [Real.sin_pi_sub]
    exact hsin_eq
  have hcos_pos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hmem.2.1], hmem.2.2⟩
  have hcos_pow_le1 : Real.cos β ^ n ≤ 1 := pow_le_one₀ hcos_pos.le (Real.cos_le_one β)
  have hcos_pow_nonneg : 0 ≤ Real.cos β ^ n := pow_nonneg hcos_pos.le n
  have hβ_lt : β < Real.pi / ((n : ℝ) + 2) := by
    rw [lt_div_iff₀ (by positivity), mul_comm]
    exact hIoo.2
  have h1 : 2 / Real.pi * y ≤ 2 * β := by
    calc 2 / Real.pi * y ≤ Real.sin y := Real.mul_le_sin hy_pos.le hy_lt.le
      _ = Real.sin (2 * β) * Real.cos β ^ n := hsin_y
      _ ≤ (2 * β) * 1 :=
          mul_le_mul (Real.sin_le (by linarith [hmem.2.1])) hcos_pow_le1 hcos_pow_nonneg
            (by linarith [hmem.2.1])
      _ = 2 * β := mul_one _
  have h2 : 2 * β < 2 * Real.pi / ((n : ℝ) + 2) := by
    calc 2 * β < 2 * (Real.pi / ((n : ℝ) + 2)) := by linarith
      _ = 2 * Real.pi / ((n : ℝ) + 2) := by ring
  have hy_ub : y ≤ Real.pi ^ 2 / ((n : ℝ) + 2) := by
    have hmul := mul_le_mul_of_nonneg_left (h1.trans h2.le) (by positivity : 0 ≤ Real.pi / 2)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc y = (Real.pi / 2) * (2 / Real.pi * y) := by field_simp
      _ ≤ (Real.pi / 2) * (2 * Real.pi / ((n : ℝ) + 2)) := hmul
      _ = Real.pi ^ 2 / ((n : ℝ) + 2) := by ring
  exact ⟨hy_pos, hy_lt, hy_ub, hsin_y⟩

private lemma y_err_piece_trig {n : ℕ} (hn : 18 ≤ n) {y β : ℝ}
    (hy_pos : 0 < y) (hy_ub : y ≤ Real.pi ^ 2 / ((n : ℝ) + 2))
    (hβ_pos : 0 < β) (hβ_lt : β < Real.pi / ((n : ℝ) + 2))
    (hcos_pos : 0 < Real.cos β) :
    |y - Real.sin y| + |(Real.sin (2 * β) - 2 * β) * Real.cos β ^ n| +
        |2 * β * (Real.cos β ^ n - 1)| ≤ 45 / (n : ℝ) ^ 2 := by
  have hn_r : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnp2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi2_lt : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
  have hpi3_lt : Real.pi ^ 3 < 32 := by nlinarith [Real.pi_pos]
  have hpi6_lt : Real.pi ^ 6 < 1000 := by
    calc Real.pi ^ 6 = (Real.pi ^ 2) ^ 3 := by ring
      _ < 10 ^ 3 := pow_lt_pow_left₀ hpi2_lt (by positivity) (by norm_num)
      _ = 1000 := by norm_num
  have hden : 20 * (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ 3 := by
    have hsq : 0 ≤ ((n : ℝ) - 18) ^ 2 := sq_nonneg _
    nlinarith
  have ht1 : |y - Real.sin y| ≤ 10 / (n : ℝ) ^ 2 := by
    have hbase := Real.abs_sub_sin_le y
    rw [abs_of_pos hy_pos] at hbase
    have hy3 : y ^ 3 ≤ (Real.pi ^ 2 / ((n : ℝ) + 2)) ^ 3 := pow_le_pow_left₀ hy_pos.le hy_ub 3
    have hnum : (Real.pi ^ 2 / ((n : ℝ) + 2)) ^ 3 / 6 ≤ 10 / (n : ℝ) ^ 2 := by
      rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hc : (Real.pi ^ 2) ^ 3 * (n : ℝ) ^ 2 ≤ 1000 * (n : ℝ) ^ 2 := by
        rw [show (Real.pi ^ 2) ^ 3 = Real.pi ^ 6 by ring]
        exact mul_le_mul_of_nonneg_right hpi6_lt.le (sq_nonneg _)
      have hmid : 1000 * (n : ℝ) ^ 2 ≤ 10 * (6 * (20 * (n : ℝ) ^ 2)) := by
        linarith [sq_nonneg (n : ℝ)]
      have hup : 10 * (6 * (20 * (n : ℝ) ^ 2)) ≤ 10 * (((n : ℝ) + 2) ^ 3 * 6) := by
        nlinarith
      linarith
    linarith [show y ^ 3 / 6 ≤ (Real.pi ^ 2 / ((n : ℝ) + 2)) ^ 3 / 6 by linarith]
  have hcos_pow_le1 : Real.cos β ^ n ≤ 1 := pow_le_one₀ hcos_pos.le (Real.cos_le_one β)
  have hcos_pow_nonneg : 0 ≤ Real.cos β ^ n := pow_nonneg hcos_pos.le n
  have ht2 : |(Real.sin (2 * β) - 2 * β) * Real.cos β ^ n| ≤ 3 / (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg hcos_pow_nonneg]
    have h1 : |Real.sin (2 * β) - 2 * β| ≤ (2 * β) ^ 3 / 6 := by
      have hb := Real.abs_sub_sin_le (2 * β)
      rw [abs_sub_comm, abs_of_pos (by linarith : 0 < 2 * β)] at hb
      exact hb
    have h2 : |Real.sin (2 * β) - 2 * β| * Real.cos β ^ n ≤ (2 * β) ^ 3 / 6 :=
      (mul_le_mul h1 hcos_pow_le1 hcos_pow_nonneg (by positivity)).trans_eq (mul_one _)
    have h2β_lt : 2 * β < 2 * Real.pi / ((n : ℝ) + 2) := by
      calc 2 * β < 2 * (Real.pi / ((n : ℝ) + 2)) := by linarith
        _ = 2 * Real.pi / ((n : ℝ) + 2) := by ring
    have h3 : (2 * β) ^ 3 ≤ (2 * Real.pi / ((n : ℝ) + 2)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) h2β_lt.le 3
    have h4 : (2 * Real.pi / ((n : ℝ) + 2)) ^ 3 / 6 ≤ 3 / (n : ℝ) ^ 2 := by
      rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1' : (2 * Real.pi) ^ 3 * (n : ℝ) ^ 2 ≤ 256 * (n : ℝ) ^ 2 := by
        rw [show (2 * Real.pi) ^ 3 = 8 * Real.pi ^ 3 by ring]
        nlinarith [sq_nonneg (n : ℝ)]
      have h2' : 256 * (n : ℝ) ^ 2 ≤ 3 * (((n : ℝ) + 2) ^ 3 * 6) := by nlinarith
      exact h1'.trans h2'
    linarith
  have ht3 : |2 * β * (Real.cos β ^ n - 1)| ≤ 32 / (n : ℝ) ^ 2 := by
    have hβ_lt_fifth : β < 1 / 5 := by
      have hpi5 : Real.pi / ((n : ℝ) + 2) < 1 / 5 := by
        rw [div_lt_div_iff₀ hnp2_pos (by norm_num)]
        linarith
      linarith
    have h1b_nonneg : 0 ≤ 1 - β ^ 2 / 2 := by nlinarith
    have hsub_eq : 1 - β ^ 2 / 2 = 1 + -(β ^ 2 / 2) := sub_eq_add_neg _ _
    have hb_pow : 1 - (n : ℝ) * (β ^ 2 / 2) ≤ (1 - β ^ 2 / 2) ^ n := by
      have hb := one_add_mul_le_pow (a := -(β ^ 2 / 2)) (by nlinarith) n
      rw [← hsub_eq, mul_neg, ← sub_eq_add_neg] at hb
      exact hb
    have hcos_pow_ge : 1 - (n : ℝ) * (β ^ 2 / 2) ≤ Real.cos β ^ n :=
      hb_pow.trans (pow_le_pow_left₀ h1b_nonneg Real.one_sub_sq_div_two_le_cos n)
    have habs_c : |Real.cos β ^ n - 1| ≤ (n : ℝ) * (β ^ 2 / 2) := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [abs_mul, abs_of_pos (by linarith)]
    have hmul : (2 * β) * |Real.cos β ^ n - 1| ≤ (n : ℝ) * β ^ 3 := by
      calc (2 * β) * |Real.cos β ^ n - 1| ≤ (2 * β) * ((n : ℝ) * (β ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left habs_c (by linarith)
        _ = (n : ℝ) * β ^ 3 := by ring
    have hβ3 : β ^ 3 ≤ (Real.pi / ((n : ℝ) + 2)) ^ 3 := pow_le_pow_left₀ hβ_pos.le hβ_lt.le 3
    have hpow_cmp : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 2) ^ 3 := by nlinarith
    have hbound : (n : ℝ) * (Real.pi / ((n : ℝ) + 2)) ^ 3 ≤ 32 / (n : ℝ) ^ 2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h1' : (n : ℝ) * Real.pi ^ 3 * (n : ℝ) ^ 2 ≤ 32 * (n : ℝ) ^ 3 := by
        rw [show (n : ℝ) * Real.pi ^ 3 * (n : ℝ) ^ 2 = Real.pi ^ 3 * (n : ℝ) ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right hpi3_lt.le (pow_nonneg hn_pos.le 3)
      have h2' : 32 * (n : ℝ) ^ 3 ≤ 32 * ((n : ℝ) + 2) ^ 3 := by linarith
      exact h1'.trans h2'
    calc (2 * β) * |Real.cos β ^ n - 1| ≤ (n : ℝ) * β ^ 3 := hmul
      _ ≤ (n : ℝ) * (Real.pi / ((n : ℝ) + 2)) ^ 3 := mul_le_mul_of_nonneg_left hβ3 hn_pos.le
      _ ≤ 32 / (n : ℝ) ^ 2 := hbound
  linarith [show 10 / (n : ℝ) ^ 2 + 3 / (n : ℝ) ^ 2 + 32 / (n : ℝ) ^ 2 = 45 / (n : ℝ) ^ 2 by ring]

/-- Quantitative $O(n^{-3})$ error bound for $\beta$: for every $n \ge 18$ and every restricted
single-layer optimizer $(\gamma, \beta)$, $|\beta - (\pi/n - 4\pi/n^2)| \le 104 / n^3$. -/
theorem abs_beta_sub_asymptotic_le (hn : 18 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsRestrictedOptOne t γ β) :
    |β - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)| ≤ 104 / (n : ℝ) ^ 3 := by
  have hn_r : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnp2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hmem := isRestrictedOptOne_mem_Ioo (by omega : 1 ≤ n) hopt
  have hy_all := y_upper_bound hn hopt
  set y : ℝ := Real.pi - ((n : ℝ) + 2) * β
  have hy_pos : 0 < y := hy_all.1
  have hy_ub : y ≤ Real.pi ^ 2 / ((n : ℝ) + 2) := hy_all.2.2.1
  have hsin_y : Real.sin y = Real.sin (2 * β) * Real.cos β ^ n := hy_all.2.2.2
  have hβ_lt : β < Real.pi / ((n : ℝ) + 2) := by
    rw [lt_div_iff₀ hnp2_pos, mul_comm]
    exact (n_add_two_mul_beta_mem_Ioo hn hopt).2
  have hcos_pos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hmem.2.1], hmem.2.2⟩
  have htrig := y_err_piece_trig hn hy_pos hy_ub hmem.2.1 hβ_lt hcos_pos
  have ht4 : |2 * (β - Real.pi / (n : ℝ))| ≤ 33 / (n : ℝ) ^ 2 := by
    have hsplit : 2 * (β - Real.pi / (n : ℝ)) =
        -(2 * y / ((n : ℝ) + 2)) - 4 * Real.pi / ((n : ℝ) * ((n : ℝ) + 2)) := by
      dsimp [y]
      field_simp
      ring
    rw [hsplit, abs_le]
    have hpi2_lt : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
    have hy_piece : 2 * y / ((n : ℝ) + 2) ≤ 20 / (n : ℝ) ^ 2 := by
      have hy_div : 2 * y / ((n : ℝ) + 2) ≤ 2 * Real.pi ^ 2 / ((n : ℝ) + 2) ^ 2 := by
        rw [div_le_div_iff₀ hnp2_pos (by positivity)]
        calc 2 * y * ((n : ℝ) + 2) ^ 2
            ≤ 2 * (Real.pi ^ 2 / ((n : ℝ) + 2)) * ((n : ℝ) + 2) ^ 2 := by
              nlinarith [hy_ub, sq_pos_of_pos hnp2_pos]
          _ = 2 * Real.pi ^ 2 * ((n : ℝ) + 2) := by field_simp
      have h20 : 2 * Real.pi ^ 2 / ((n : ℝ) + 2) ^ 2 ≤ 20 / (n : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (n : ℝ)]
      linarith
    have hpi_piece : 4 * Real.pi / ((n : ℝ) * ((n : ℝ) + 2)) ≤ 13 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (n : ℝ)]
    have hsum33 : 20 / (n : ℝ) ^ 2 + 13 / (n : ℝ) ^ 2 = 33 / (n : ℝ) ^ 2 := by ring
    have hy_nonneg : 0 ≤ 2 * y / ((n : ℝ) + 2) := by positivity
    have hpi_nonneg : 0 ≤ 4 * Real.pi / ((n : ℝ) * ((n : ℝ) + 2)) := by positivity
    constructor <;> linarith
  have hy_err : |y - 2 * Real.pi / (n : ℝ)| ≤ 78 / (n : ℝ) ^ 2 := by
    have hsplit : y - 2 * Real.pi / (n : ℝ) =
        (y - Real.sin y) + (Real.sin (2 * β) - 2 * β) * Real.cos β ^ n +
          2 * β * (Real.cos β ^ n - 1) + 2 * (β - Real.pi / (n : ℝ)) := by
      rw [sub_mul, ← hsin_y]
      ring
    rw [hsplit]
    have htri1 := abs_add_le
      ((y - Real.sin y) + (Real.sin (2 * β) - 2 * β) * Real.cos β ^ n +
        2 * β * (Real.cos β ^ n - 1))
      (2 * (β - Real.pi / (n : ℝ)))
    have htri2 := abs_add_le
      ((y - Real.sin y) + (Real.sin (2 * β) - 2 * β) * Real.cos β ^ n)
      (2 * β * (Real.cos β ^ n - 1))
    have htri3 := abs_add_le (y - Real.sin y)
      ((Real.sin (2 * β) - 2 * β) * Real.cos β ^ n)
    linarith [show 45 / (n : ℝ) ^ 2 + 33 / (n : ℝ) ^ 2 = 78 / (n : ℝ) ^ 2 by ring]
  have hmain_id : β - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2) =
      -(y - 2 * Real.pi / (n : ℝ)) / ((n : ℝ) + 2) +
        8 * Real.pi / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) := by
    dsimp [y]
    field_simp
    ring
  rw [hmain_id]
  have hpiece1 : |-(y - 2 * Real.pi / (n : ℝ)) / ((n : ℝ) + 2)| ≤
      78 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) := by
    rw [abs_div, abs_neg, abs_of_pos hnp2_pos, div_le_iff₀ hnp2_pos]
    calc |y - 2 * Real.pi / (n : ℝ)| ≤ 78 / (n : ℝ) ^ 2 := hy_err
      _ = 78 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) * ((n : ℝ) + 2) := by field_simp
  have hpiece2 : |8 * Real.pi / ((n : ℝ) ^ 2 * ((n : ℝ) + 2))| ≤
      26 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) := by
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have htri := (abs_add_le _ _).trans (add_le_add hpiece1 hpiece2)
  have hfinal_le : 78 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) + 26 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) ≤
      104 / (n : ℝ) ^ 3 := by
    have heq : 78 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) + 26 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) =
        104 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  linarith

/-- Quantitative $O(n^{-3})$ error bound for $\gamma$: for every $n \ge 18$ and every restricted
single-layer optimizer $(\gamma, \beta)$, $|\gamma - (\pi - 2\pi/n + 8\pi/n^2)| \le 208 / n^3$. -/
theorem abs_gamma_sub_asymptotic_le (hn : 18 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsRestrictedOptOne t γ β) :
    |γ - (Real.pi - 2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2)| ≤ 208 / (n : ℝ) ^ 3 := by
  have hlin := linear_relation (by omega : 1 ≤ n) hopt
  have hid : γ - (Real.pi - 2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2) =
      (-2) * (β - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)) := by
    rw [hlin]
    ring
  calc |γ - (Real.pi - 2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2)|
      = 2 * |β - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)| := by
          rw [hid, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    _ ≤ 2 * (104 / (n : ℝ) ^ 3) := by linarith [abs_beta_sub_asymptotic_le hn hopt]
    _ = 208 / (n : ℝ) ^ 3 := by ring

end QuantitativeBounds

section AsymptoticsAndConcentration

/-- Higher-order $O(n^{-3})$ asymptotic expansion for $\beta_n$: for any family of restricted
single-layer QAOA optimizers $(\gamma_n, \beta_n)$,
$\beta_n = \frac{\pi}{n} - \frac{4\pi}{n^2} + O(n^{-3})$. -/
theorem final_beta (t : ∀ n, Fin n → Bool) (γ β : ℕ → ℝ)
    (hopt : ∀ᶠ n in atTop, IsRestrictedOptOne (t n) (γ n) (β n)) :
    (fun n : ℕ ↦ β n - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound 104 ?_
  filter_upwards [hopt, eventually_ge_atTop 18] with n hn_opt hn18
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hb := abs_beta_sub_asymptotic_le hn18 hn_opt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 : ℝ) / (n : ℝ) ^ 3)]
  calc |β n - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)|
      ≤ 104 / (n : ℝ) ^ 3 := hb
    _ = 104 * (1 / (n : ℝ) ^ 3) := by ring

/-- Higher-order $O(n^{-3})$ asymptotic expansion for $\gamma_n$: for any family of restricted
single-layer QAOA optimizers $(\gamma_n, \beta_n)$,
$\gamma_n = \pi - \frac{2\pi}{n} + \frac{8\pi}{n^2} + O(n^{-3})$. -/
theorem final_gamma (t : ∀ n, Fin n → Bool) (γ β : ℕ → ℝ)
    (hopt : ∀ᶠ n in atTop, IsRestrictedOptOne (t n) (γ n) (β n)) :
    (fun n : ℕ ↦ γ n - (Real.pi - 2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2)) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound 208 ?_
  filter_upwards [hopt, eventually_ge_atTop 18] with n hn_opt hn18
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hg := abs_gamma_sub_asymptotic_le hn18 hn_opt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 : ℝ) / (n : ℝ) ^ 3)]
  calc |γ n - (Real.pi - 2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2)|
      ≤ 208 / (n : ℝ) ^ 3 := hg
    _ = 208 * (1 / (n : ℝ) ^ 3) := by ring

private lemma tendsto_const_div_nat_atTop_zero (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c

/-- Thermodynamic-limit convergence of optimal single-layer angles on $[0, \pi) \times [0, \pi)$:
for any family of restricted single-layer QAOA optimizers $(\gamma_n, \beta_n) \in [0, \pi) \times
[0, \pi)$, as $n \to \infty$ we have $n \beta_n \to \pi$ and $\gamma_n \to \pi$. -/
theorem opt_beta (t : ∀ n, Fin n → Bool) (γ β : ℕ → ℝ)
    (hopt : ∀ᶠ n in atTop, IsRestrictedOptOne (t n) (γ n) (β n)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 Real.pi) ∧
      Tendsto γ atTop (𝓝 Real.pi) := by
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  constructor
  · refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
        dist_nonneg) ?_ (tendsto_const_div_nat_atTop_zero 20))
    filter_upwards [hopt, eventually_ge_atTop 18] with n hn_opt hn18
    have hn_r : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn18
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hb := abs_beta_sub_asymptotic_le hn18 hn_opt
    have hmul : |(n : ℝ) * β n - (Real.pi - 4 * Real.pi / (n : ℝ))| ≤ 104 / (n : ℝ) ^ 2 := by
      have hid : (n : ℝ) * β n - (Real.pi - 4 * Real.pi / (n : ℝ)) =
          (n : ℝ) * (β n - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)) := by
        field_simp
      rw [hid, abs_mul, abs_of_pos hn_pos]
      calc (n : ℝ) * |β n - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)|
          ≤ (n : ℝ) * (104 / (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hb hn_pos.le
        _ = 104 / (n : ℝ) ^ 2 := by field_simp
    have hsplit : (n : ℝ) * β n - Real.pi =
        ((n : ℝ) * β n - (Real.pi - 4 * Real.pi / (n : ℝ))) - 4 * Real.pi / (n : ℝ) := by
      ring
    rw [Real.dist_eq, hsplit]
    have htri := abs_sub_le ((n : ℝ) * β n - (Real.pi - 4 * Real.pi / (n : ℝ)))
      (0 : ℝ) (4 * Real.pi / (n : ℝ))
    simp only [sub_zero, zero_sub, abs_neg] at htri
    have h104 : 104 / (n : ℝ) ^ 2 ≤ 6 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
    have h4pi : |4 * Real.pi / (n : ℝ)| ≤ 14 / (n : ℝ) := by
      rw [abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    calc |(n : ℝ) * β n - (Real.pi - 4 * Real.pi / (n : ℝ)) - 4 * Real.pi / (n : ℝ)|
        ≤ |(n : ℝ) * β n - (Real.pi - 4 * Real.pi / (n : ℝ))| + |4 * Real.pi / (n : ℝ)| := htri
      _ ≤ 6 / (n : ℝ) + 14 / (n : ℝ) := add_le_add (hmul.trans h104) h4pi
      _ = 20 / (n : ℝ) := by ring
  · refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
        dist_nonneg) ?_ (tendsto_const_div_nat_atTop_zero 10))
    filter_upwards [hopt, eventually_ge_atTop 18] with n hn_opt hn18
    have hn_r : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn18
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hg := abs_gamma_sub_asymptotic_le hn18 hn_opt
    have hsplit : γ n - Real.pi =
        (γ n - (Real.pi - 2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2)) +
          (-2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2) := by
      ring
    rw [Real.dist_eq, hsplit]
    have htail : |-2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2| ≤ 8 / (n : ℝ) := by
      have hneg : 0 ≤ 2 * Real.pi / (n : ℝ) - 8 * Real.pi / (n : ℝ) ^ 2 := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) hn_pos]
        have h4 : 8 * (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
        calc 8 * Real.pi * (n : ℝ) = Real.pi * (8 * (n : ℝ)) := by ring
          _ ≤ Real.pi * (2 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h4 Real.pi_pos.le
          _ = 2 * Real.pi * (n : ℝ) ^ 2 := by ring
      rw [show -2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2 =
          -(2 * Real.pi / (n : ℝ) - 8 * Real.pi / (n : ℝ) ^ 2) by ring,
        abs_neg, abs_of_nonneg hneg]
      have h2pi : 2 * Real.pi / (n : ℝ) ≤ 8 / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have h8pi_pos : 0 ≤ 8 * Real.pi / (n : ℝ) ^ 2 := by positivity
      linarith
    have h208 : 208 / (n : ℝ) ^ 3 ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
    calc |γ n - (Real.pi - 2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2) +
            (-2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2)|
        ≤ |γ n - (Real.pi - 2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2)| +
            |-2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2| := abs_add_le _ _
      _ ≤ 2 / (n : ℝ) + 8 / (n : ℝ) := add_le_add (hg.trans h208) htail
      _ = 10 / (n : ℝ) := by ring

/-- Thermodynamic-limit convergence on $[0, 2\pi) \times [0, \pi)$: any family of global
single-layer optimizers satisfies $\gamma_n \to \pi$ and $n \min(\beta_n, \pi - \beta_n) \to \pi$
as $n \to \infty$ (capturing both the primary branch $\beta_n \sim \pi/n$ and its inversion twin
$\beta_n \sim \pi - \pi/n$). -/
theorem opt_beta_global (t : ∀ n, Fin n → Bool) (γ β : ℕ → ℝ)
    (hopt : ∀ᶠ n in atTop, IsGlobalOptOne (t n) (γ n) (β n)) :
    Tendsto γ atTop (𝓝 Real.pi) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * min (β n) (Real.pi - β n)) atTop (𝓝 Real.pi) := by
  let γred : ℕ → ℝ := fun n ↦ if γ n < Real.pi then γ n else 2 * Real.pi - γ n
  let βred : ℕ → ℝ := fun n ↦ if γ n < Real.pi then β n else Real.pi - β n
  have hopt_red : ∀ᶠ n in atTop, IsRestrictedOptOne (t n) (γred n) (βred n) ∧
      min (β n) (Real.pi - β n) = βred n ∧ |γ n - Real.pi| = |γred n - Real.pi| := by
    filter_upwards [hopt, eventually_ge_atTop 1] with n hn_opt hn1
    have hmem := (isGlobalOptOne_iff (t n) (γ n) (β n)).mp hn_opt
    have hlin := linear_relation_global hn1 hn_opt
    by_cases hlt : γ n < Real.pi
    · have hres : IsRestrictedOptOne (t n) (γ n) (β n) :=
        (isRestrictedOptOne_iff_isGlobalOptOne ⟨hmem.1.1, hlt⟩ hmem.2.1).mpr hn_opt
      have hIoo := isRestrictedOptOne_mem_Ioo hn1 hres
      have hmin : min (β n) (Real.pi - β n) = β n := min_eq_left (by linarith [hIoo.2.2])
      dsimp only [γred, βred]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact ⟨hres, hmin, rfl⟩
    · have hge : Real.pi ≤ γ n := le_of_not_gt hlt
      have hgt : Real.pi < γ n := by
        refine lt_of_le_of_ne hge fun hpi ↦ ?_
        rcases hlin with heq | heq
        · have hβ0 : β n = 0 := by linarith [hmem.2.1.1]
          have hgt0 : ‖qaoaOverlapOne (t n) 0 0‖ < ‖qaoaOverlapOne (t n) (γ n) (β n)‖ := by
            obtain ⟨_, _, hbet⟩ := exists_strictly_better_than_zero hn1 (t n)
            exact lt_of_lt_of_le hbet (by
              have hunr := (isGlobalOptOne_iff_isUnrestrictedOptOne hmem.1 hmem.2.1).mp hn_opt
              exact (isUnrestrictedOptOne_iff (t n) (γ n) (β n)).mp hunr _ _)
          have hg_norm : ‖qaoaOverlapOne (t n) (γ n) (β n)‖ = ‖qaoaOverlapOne (t n) 0 0‖ := by
            have hg := qaoaOverlapOne_eq_explicit_div (t n) (γ n) (β n)
            have hexp : Complex.exp (-Complex.I * ((γ n : ℝ) : ℂ)) = -1 := by
              rw [← hpi, show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
                Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
            rw [hβ0] at hg
            simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.cos_zero, one_pow,
              mul_one, sub_self, add_zero] at hg
            rw [hexp] at hg
            rw [hβ0, hg, norm_div, norm_neg, norm_one, qaoaOverlapOne_zero, norm_inv, one_div]
          linarith
        · have hβpi : β n = Real.pi := by linarith
          exact absurd hβpi hmem.2.1.2.ne
      have hγ_mem : 2 * Real.pi - γ n ∈ Set.Ico 0 Real.pi := ⟨by linarith [hmem.1.2], by linarith⟩
      have hβ_mem : Real.pi - β n ∈ Set.Ico 0 Real.pi := by
        refine ⟨by linarith [hmem.2.1.2], ?_⟩
        by_contra hge0
        push Not at hge0
        have hβ0 : β n = 0 := le_antisymm (by linarith) hmem.2.1.1
        rcases hlin with heq | heq <;> linarith [hmem.1.2]
      have hgl_inv : IsGlobalOptOne (t n) (2 * Real.pi - γ n) (Real.pi - β n) := by
        rw [isGlobalOptOne_iff]
        refine ⟨⟨hγ_mem.1, lt_trans hγ_mem.2 (by linarith [Real.pi_pos])⟩, hβ_mem,
          fun γ' hγ' β' hβ' ↦ ?_⟩
        rw [norm_qaoaOverlapOne_inversion]
        exact hmem.2.2 γ' hγ' β' hβ'
      have hres : IsRestrictedOptOne (t n) (2 * Real.pi - γ n) (Real.pi - β n) :=
        (isRestrictedOptOne_iff_isGlobalOptOne hγ_mem hβ_mem).mpr hgl_inv
      have hIoo := isRestrictedOptOne_mem_Ioo hn1 hres
      have hmin : min (β n) (Real.pi - β n) = Real.pi - β n := min_eq_right (by linarith [hIoo.2.2])
      have habs : |γ n - Real.pi| = |(2 * Real.pi - γ n) - Real.pi| := by
        rw [show (2 * Real.pi - γ n) - Real.pi = -(γ n - Real.pi) by ring, abs_neg]
      dsimp only [γred, βred]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      exact ⟨hres, hmin, habs⟩
  have hlim := opt_beta t γred βred (hopt_red.mono fun _ h ↦ h.1)
  constructor
  · refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have hdist_lim : Tendsto (fun n : ℕ ↦ dist (γred n) Real.pi) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hlim.2
    refine hdist_lim.congr' ?_
    filter_upwards [hopt_red] with n hn
    simp only [Real.dist_eq, hn.2.2]
  · refine hlim.1.congr' ?_
    filter_upwards [hopt_red] with n hn
    rw [hn.2.1]

/-- Single-layer parameter concentration for $\beta_n$: for any family of restricted single-layer
optimizers, $|\beta_{n+1} - \beta_n| = O(n^{-2})$. -/
theorem param_concentration_beta (t : ∀ n, Fin n → Bool) (γ β : ℕ → ℝ)
    (hopt : ∀ᶠ n in atTop, IsRestrictedOptOne (t n) (γ n) (β n)) :
    (fun n : ℕ ↦ β (n + 1) - β n) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 18 ?_
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hopt1 : ∀ᶠ n in atTop, IsRestrictedOptOne (t (n + 1)) (γ (n + 1)) (β (n + 1)) :=
    (tendsto_add_atTop_nat 1).eventually hopt
  filter_upwards [hopt, hopt1, eventually_ge_atTop 18] with n hn0 hn1 hn18
  have hn_r : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn18
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hb0 := abs_beta_sub_asymptotic_le hn18 hn0
  have hb1 := abs_beta_sub_asymptotic_le (by omega : 18 ≤ n + 1) hn1
  have hdiff_id : β (n + 1) - β n =
      (β (n + 1) - (Real.pi / ((n : ℝ) + 1) - 4 * Real.pi / ((n : ℝ) + 1) ^ 2)) -
        (β n - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)) -
        Real.pi / ((n : ℝ) * ((n : ℝ) + 1)) +
        4 * Real.pi * (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    field_simp
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 : ℝ) / (n : ℝ) ^ 2),
    hdiff_id]
  have hb1' : |β (n + 1) - (Real.pi / ((n : ℝ) + 1) - 4 * Real.pi / ((n : ℝ) + 1) ^ 2)| ≤
      104 / (n : ℝ) ^ 3 := by
    have hpow : (n : ℝ) ^ 3 ≤ (((n + 1 : ℕ) : ℝ)) ^ 3 := by push_cast; nlinarith
    have hle := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 104) (by positivity) hpow
    push_cast at hb1 hle ⊢
    exact hb1.trans hle
  have hb1_n2 : 104 / (n : ℝ) ^ 3 ≤ 6 / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n : ℝ)]
  have hpi_term : |Real.pi / ((n : ℝ) * ((n : ℝ) + 1))| ≤ 4 / (n : ℝ) ^ 2 := by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n : ℝ)]
  have hpi2_term : |4 * Real.pi * (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)| ≤
      2 / (n : ℝ) ^ 2 := by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : 4 * Real.pi * (2 * (n : ℝ) + 1) ≤ 13 * (2 * (n : ℝ) + 1) := by nlinarith
    have hlin : 13 * (2 * (n : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith
    calc 4 * Real.pi * (2 * (n : ℝ) + 1) * (n : ℝ) ^ 2
        ≤ 13 * (2 * (n : ℝ) + 1) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
      _ ≤ 2 * ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hlin (sq_nonneg _)
      _ = 2 * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by ring
  have htri : |β (n + 1) - (Real.pi / ((n : ℝ) + 1) - 4 * Real.pi / ((n : ℝ) + 1) ^ 2) -
        (β n - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)) -
        Real.pi / ((n : ℝ) * ((n : ℝ) + 1)) +
        4 * Real.pi * (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)| ≤
      6 / (n : ℝ) ^ 2 + 6 / (n : ℝ) ^ 2 + 4 / (n : ℝ) ^ 2 + 2 / (n : ℝ) ^ 2 := by
    have h1 := abs_add_le
      (β (n + 1) - (Real.pi / ((n : ℝ) + 1) - 4 * Real.pi / ((n : ℝ) + 1) ^ 2) -
        (β n - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)) -
        Real.pi / ((n : ℝ) * ((n : ℝ) + 1)))
      (4 * Real.pi * (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2))
    have h2 := abs_sub_le
      (β (n + 1) - (Real.pi / ((n : ℝ) + 1) - 4 * Real.pi / ((n : ℝ) + 1) ^ 2) -
        (β n - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)))
      (0 : ℝ) (Real.pi / ((n : ℝ) * ((n : ℝ) + 1)))
    have h3 := abs_sub_le
      (β (n + 1) - (Real.pi / ((n : ℝ) + 1) - 4 * Real.pi / ((n : ℝ) + 1) ^ 2))
      (0 : ℝ) (β n - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2))
    simp only [sub_zero, zero_sub, abs_neg] at h2 h3
    linarith [hb0.trans hb1_n2, hb1'.trans hb1_n2, hpi_term, hpi2_term]
  calc |β (n + 1) - (Real.pi / ((n : ℝ) + 1) - 4 * Real.pi / ((n : ℝ) + 1) ^ 2) -
          (β n - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)) -
          Real.pi / ((n : ℝ) * ((n : ℝ) + 1)) +
          4 * Real.pi * (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)|
      ≤ 6 / (n : ℝ) ^ 2 + 6 / (n : ℝ) ^ 2 + 4 / (n : ℝ) ^ 2 + 2 / (n : ℝ) ^ 2 := htri
    _ = 18 * (1 / (n : ℝ) ^ 2) := by ring

/-- Single-layer parameter concentration for $\gamma_n$: for any family of restricted single-layer
optimizers, $|\gamma_{n+1} - \gamma_n| = O(n^{-2})$. -/
theorem param_concentration_gamma (t : ∀ n, Fin n → Bool) (γ β : ℕ → ℝ)
    (hopt : ∀ᶠ n in atTop, IsRestrictedOptOne (t n) (γ n) (β n)) :
    (fun n : ℕ ↦ γ (n + 1) - γ n) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
  have hβ := param_concentration_beta t γ β hopt
  have heq : (fun n : ℕ ↦ γ (n + 1) - γ n) =ᶠ[atTop]
      (fun n : ℕ ↦ (-2 : ℝ) * (β (n + 1) - β n)) := by
    have hopt1 : ∀ᶠ n in atTop, IsRestrictedOptOne (t (n + 1)) (γ (n + 1)) (β (n + 1)) :=
      (tendsto_add_atTop_nat 1).eventually hopt
    filter_upwards [hopt, hopt1, eventually_ge_atTop 1] with n hn0 hn1 hn_pos
    rw [linear_relation hn_pos hn0, linear_relation (by omega : 1 ≤ n + 1) hn1]
    ring
  obtain ⟨C, hC⟩ := hβ.bound
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_
  filter_upwards [heq, hC] with n hγn hβn
  rw [hγn, Real.norm_eq_abs, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  rw [Real.norm_eq_abs] at hβn
  nlinarith

/-- Non-vacuity witness: for every target bitstring family $t$, there exists an infinite sequence
of restricted single-layer QAOA optimizers $(\gamma_n, \beta_n)$ satisfying the hypotheses of
`opt_beta`, `final_beta`, `final_gamma`, and `param_concentration_beta`/`gamma`. -/
theorem exists_isRestrictedOptOne_seq (t : ∀ n, Fin n → Bool) :
    ∃ γ β : ℕ → ℝ, ∀ n, IsRestrictedOptOne (t n) (γ n) (β n) := by
  choose γ β h using fun n ↦ exists_isRestrictedOptOne (t n)
  exact ⟨γ, β, h⟩

end AsymptoticsAndConcentration

end Papers.arxiv_2109_11566
