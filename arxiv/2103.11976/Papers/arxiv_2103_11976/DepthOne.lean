module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Akshay, D. Rabinovich, E. Campos, J.
   Biamonte, "Parameter Concentration in Quantum Approximate Optimization", arXiv:2103.11976,
   https://arxiv.org/abs/2103.11976, DOI: https://doi.org/10.1103/PhysRevA.104.L010401. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11976.Defs
public import Papers.arxiv_2103_11976.GeneralDepth
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Depth $p = 1$ QAOA Parameter Concentration

This module formalizes Section 4.1 (`Parameter concentration for p=1`, `main.tex:119-180`) of
V. Akshay, D. Rabinovich, E. Campos, and J. Biamonte, *"Parameter Concentration in Quantum
Approximate Optimization"* (`arXiv:2103.11976`).

## Main definitions

- `Papers.arxiv_2103_11976.g1`: single-layer target amplitude (eq. `\eqref{1_layer_amp}`).
- `Papers.arxiv_2103_11976.F1`: single-layer target overlap (eq. `\eqref{overlap}`).
- `Papers.arxiv_2103_11976.betaApproxOne`, `Papers.arxiv_2103_11976.gammaApproxOne`: the
  closed-form approximating curves $\pi/(n+4)$ and $\pi(n+2)/(n+4)$ (`main.tex:165`).

## Main results

- `qaoaAmplitude_ofOne`, `qaoaOverlap_ofOne`: exact match with eqs. `\eqref{1_layer_amp}` and
  `\eqref{overlap}`.
- `hasDerivAt_F1_gamma`, `hasDerivAt_F1_beta`, `tan_gamma_eq_of_isOptimal_one`,
  `tan_half_gamma_eq_of_isOptimal_one`: zero-gradient conditions eqs. `\eqref{d_gamma}` and
  `\eqref{d_beta}` for every global maximizer with $n \ge 2$ (plus cleared-denominator forms for
  all $n \ge 1$).
- `beta_eq_of_isOptimal_one`, `gamma_eq_pi_sub_two_beta_of_isOptimal_one`: exact algebraic
  reduction to eq. `\eqref{beta_eq}` ($\cos^n\beta \sin 2\beta - \sin((n+2)\beta) = 0$) and
  $\gamma = \pi - 2\beta$ (primary branch) or $\gamma = 3\pi - 2\beta$ (symmetric branch) for
  every $n \ge 1$.
- `asymptotics_one_primary`: uniform $O(n^{-3})$ asymptotics eqs. `\eqref{beta}` and
  `\eqref{gamma}` for every primary-branch global maximizer (and symmetric mirror).
- `parameterConcentratesWith_one`, `parameterConcentrates_one`: rigorous proof of Definition 1
  parameter concentration for $p = 1$ with exponent $l = 4$ (eq. (9), `main.tex:176-179`).
-/

public section

namespace Papers.arxiv_2103_11976

open Complex Filter
open scoped Real

/-! ### Closed-form amplitude `g1` and overlap `F1` (eqs. `\eqref{1_layer_amp}`,
  `\eqref{overlap}`) -/

/-- Single-layer amplitude $g_1(\gamma, \beta) =
\frac{1}{\sqrt{2^n}}(e^{-i\beta n} + \cos^n\beta(e^{-i\gamma} - 1))$
(eq. `\eqref{1_layer_amp}`, `main.tex:126-131`). -/
noncomputable def g1 (n : ℕ) (γ β : ℝ) : ℂ :=
  ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) *
    (Complex.exp (-Complex.I * (n : ℂ) * (β : ℂ)) +
      ((Real.cos β : ℂ) ^ n) * (Complex.exp (-Complex.I * (γ : ℂ)) - 1))

theorem g1_eq (n : ℕ) (γ β : ℝ) :
    g1 n γ β = ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) *
      (Complex.exp (-Complex.I * (n : ℂ) * (β : ℂ)) +
        ((Real.cos β : ℂ) ^ n) * (Complex.exp (-Complex.I * (γ : ℂ)) - 1)) := by rfl

/-- Single-layer overlap $F_1(\gamma, \beta) =
\frac{1}{2^n}[1 + 2\cos^n\beta(\cos(\gamma - n\beta) - \cos(n\beta)) +
2\cos^{2n}\beta(1 - \cos\gamma)]$ (eq. `\eqref{overlap}`, `main.tex:133-137`). -/
noncomputable def F1 (n : ℕ) (γ β : ℝ) : ℝ :=
  (1 + 2 * Real.cos β ^ n * (Real.cos (γ - (n : ℝ) * β) - Real.cos ((n : ℝ) * β)) +
    2 * Real.cos β ^ (2 * n) * (1 - Real.cos γ)) / (2 : ℝ) ^ n

theorem F1_eq (n : ℕ) (γ β : ℝ) :
    F1 n γ β = (1 + 2 * Real.cos β ^ n * (Real.cos (γ - (n : ℝ) * β) - Real.cos ((n : ℝ) * β)) +
      2 * Real.cos β ^ (2 * n) * (1 - Real.cos γ)) / (2 : ℝ) ^ n := by rfl

/-- Equation `\eqref{1_layer_amp}`: `qaoaAmplitude t (ofOne γ β) = g1 n γ β`. -/
theorem qaoaAmplitude_ofOne {n : ℕ} (t : Fin n → Bool) (γ β : ℝ) :
    qaoaAmplitude t (QAOAParams.ofOne γ β) = g1 n γ β := by
  rw [qaoaAmplitude_eq_scaledAmplitude, scaledAmplitude_one, g1]
  simp only [QAOAParams.ofOne_beta, QAOAParams.ofOne_gamma]

private lemma norm_sq_scaledOne (n : ℕ) (γ β : ℝ) :
    ‖Complex.exp (-Complex.I * (n : ℂ) * (β : ℂ)) +
      ((Real.cos β : ℂ) ^ n) * (Complex.exp (-Complex.I * (γ : ℂ)) - 1)‖ ^ 2 =
      1 + 2 * Real.cos β ^ n * (Real.cos (γ - (n : ℝ) * β) - Real.cos ((n : ℝ) * β)) +
        2 * Real.cos β ^ (2 * n) * (1 - Real.cos γ) := by
  have he1 : Complex.exp (-Complex.I * (n : ℂ) * (β : ℂ)) =
      (Real.cos ((n : ℝ) * β) : ℂ) - Complex.I * (Real.sin ((n : ℝ) * β) : ℂ) := by
    have h := Complex.exp_mul_I ((-(n : ℝ) * β : ℝ) : ℂ)
    rw [show ((-(n : ℝ) * β : ℝ) : ℂ) * Complex.I = -Complex.I * (n : ℂ) * (β : ℂ) by
      push_cast; ring] at h
    rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -(n : ℝ) * β = -((n : ℝ) * β) by ring, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have he2 : Complex.exp (-Complex.I * (γ : ℂ)) =
      (Real.cos γ : ℂ) - Complex.I * (Real.sin γ : ℂ) := by
    have h := Complex.exp_mul_I ((-γ : ℝ) : ℂ)
    rw [show ((-γ : ℝ) : ℂ) * Complex.I = -Complex.I * (γ : ℂ) by push_cast; ring] at h
    rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [he1, he2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre :
      (((Real.cos ((n : ℝ) * β) : ℂ) - Complex.I * (Real.sin ((n : ℝ) * β) : ℂ)) +
          ((Real.cos β : ℂ) ^ n) *
            (((Real.cos γ : ℂ) - Complex.I * (Real.sin γ : ℂ)) - 1)).re =
        Real.cos ((n : ℝ) * β) + Real.cos β ^ n * (Real.cos γ - 1) := by
    have hpow : ((Real.cos β : ℂ) ^ n) = ((Real.cos β ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hpow]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
    ring
  have him :
      (((Real.cos ((n : ℝ) * β) : ℂ) - Complex.I * (Real.sin ((n : ℝ) * β) : ℂ)) +
          ((Real.cos β : ℂ) ^ n) *
            (((Real.cos γ : ℂ) - Complex.I * (Real.sin γ : ℂ)) - 1)).im =
        -(Real.sin ((n : ℝ) * β) + Real.cos β ^ n * Real.sin γ) := by
    have hpow : ((Real.cos β : ℂ) ^ n) = ((Real.cos β ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hpow]
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
    ring
  rw [hre, him, Real.cos_sub, pow_mul']
  have hs1 := Real.sin_sq_add_cos_sq ((n : ℝ) * β)
  have hs2 := Real.sin_sq_add_cos_sq γ
  linear_combination hs1 + (Real.cos β ^ n) ^ 2 * hs2

/-- Equation `\eqref{overlap}`: `qaoaOverlap t (ofOne γ β) = F1 n γ β`. -/
theorem qaoaOverlap_ofOne {n : ℕ} (t : Fin n → Bool) (γ β : ℝ) :
    qaoaOverlap t (QAOAParams.ofOne γ β) = F1 n γ β := by
  rw [qaoaOverlap_eq_scaled, scaledAmplitude_one, F1]
  simp only [QAOAParams.ofOne_beta, QAOAParams.ofOne_gamma]
  rw [norm_sq_scaledOne]

/-- Reflection symmetry of the $p = 1$ overlap (`main.tex:175`):
$F_1(2\pi - \gamma, \pi - \beta) = F_1(\gamma, \beta)$. -/
theorem F1_reflect (n : ℕ) (γ β : ℝ) :
    F1 n (2 * Real.pi - γ) (Real.pi - β) = F1 n γ β := by
  have h := qaoaOverlap_reflect (fun _ : Fin n ↦ false) (QAOAParams.ofOne γ β)
  have hrefl : (QAOAParams.ofOne γ β).reflect =
    QAOAParams.ofOne (2 * Real.pi - γ) (Real.pi - β) := by
    ext k <;> simp
  rw [hrefl, qaoaOverlap_ofOne, qaoaOverlap_ofOne] at h
  exact h

/-- Explicit formula at $n = 1$: $F_1(\gamma, \beta) = \frac{1}{2}(1 + \sin(2\beta)\sin\gamma)$. -/
theorem F1_one (γ β : ℝ) :
    F1 1 γ β = (1 + Real.sin (2 * β) * Real.sin γ) / 2 := by
  unfold F1
  simp only [Nat.cast_one, one_mul, pow_one, mul_one, Real.cos_sub, Real.sin_two_mul]
  ring

/-! ### Exact partial derivatives and zero-gradient conditions (eqs. `\eqref{d_gamma}`,
  `\eqref{d_beta}`) -/

/-- Exact partial derivative $\partial_\gamma F_1(\gamma, \beta)$. -/
theorem hasDerivAt_F1_gamma (n : ℕ) (γ β : ℝ) :
    HasDerivAt (fun g ↦ F1 n g β)
      (2 * Real.cos β ^ n *
        (Real.cos γ * Real.sin ((n : ℝ) * β) -
          Real.sin γ * (Real.cos ((n : ℝ) * β) - Real.cos β ^ n)) / (2 : ℝ) ^ n) γ := by
  unfold F1
  have h1 : HasDerivAt (fun g ↦ Real.cos (g - (n : ℝ) * β)) (-Real.sin (γ - (n : ℝ) * β)) γ := by
    simpa using ((hasDerivAt_id γ).sub_const ((n : ℝ) * β)).cos
  have h2 : HasDerivAt (fun g ↦ Real.cos g) (-Real.sin γ) γ := Real.hasDerivAt_cos γ
  have hnum :=
    (((hasDerivAt_const γ (1 : ℝ)).add
      ((hasDerivAt_const γ (2 * Real.cos β ^ n)).mul
        (h1.sub_const (Real.cos ((n : ℝ) * β))))).add
      ((hasDerivAt_const γ (2 * Real.cos β ^ (2 * n))).mul
        ((hasDerivAt_const γ (1 : ℝ)).sub h2))).div_const
        ((2 : ℝ) ^ n)
  convert hnum using 1
  rw [Real.sin_sub, pow_mul']
  ring

/-- Exact partial derivative $\partial_\beta F_1(\gamma, \beta)$ for $n \ge 1$. -/
theorem hasDerivAt_F1_beta (n : ℕ) (hn : 1 ≤ n) (γ β : ℝ) :
    HasDerivAt (fun b ↦ F1 n γ b)
      (4 * (n : ℝ) * Real.cos β ^ (n - 1) * Real.sin (γ / 2) *
        (Real.cos (γ / 2) * Real.cos (((n : ℝ) + 1) * β) +
          Real.sin (γ / 2) * (Real.sin (((n : ℝ) + 1) * β) - 2 * Real.cos β ^ n * Real.sin β)) /
        (2 : ℝ) ^ n) β := by
  unfold F1
  have hcn : HasDerivAt (fun b ↦ Real.cos b ^ n)
      ((n : ℝ) * Real.cos β ^ (n - 1) * (-Real.sin β)) β :=
    HasDerivAt.pow (Real.hasDerivAt_cos β) n
  have hc2n : HasDerivAt (fun b ↦ Real.cos b ^ (2 * n))
      (((2 * n : ℕ) : ℝ) * Real.cos β ^ (2 * n - 1) * (-Real.sin β)) β :=
    HasDerivAt.pow (Real.hasDerivAt_cos β) (2 * n)
  have hsub : HasDerivAt (fun b ↦ Real.cos (γ - (n : ℝ) * b))
      (-Real.sin (γ - (n : ℝ) * β) * (-(n : ℝ))) β := by
    have ha : HasDerivAt (fun b ↦ γ - (n : ℝ) * b) (-(n : ℝ)) β := by
      have hlin : HasDerivAt (fun b ↦ (n : ℝ) * b) (n : ℝ) β := by
        simpa using (hasDerivAt_id β).const_mul (n : ℝ)
      exact hlin.const_sub γ
    exact ha.cos
  have hnb : HasDerivAt (fun b ↦ Real.cos ((n : ℝ) * b))
      (-Real.sin ((n : ℝ) * β) * (n : ℝ)) β := by
    have ha : HasDerivAt (fun b ↦ (n : ℝ) * b) (n : ℝ) β := by
      simpa using (hasDerivAt_id β).const_mul (n : ℝ)
    exact ha.cos
  have hnum :=
    (((hasDerivAt_const β (1 : ℝ)).add
      (((hasDerivAt_const β (2 : ℝ)).mul hcn).mul (hsub.sub hnb))).add
      (((hasDerivAt_const β (2 : ℝ)).mul hc2n).mul_const (1 - Real.cos γ))).div_const ((2 : ℝ) ^ n)
  convert hnum using 1
  simp only [Pi.sub_apply, Pi.mul_apply]
  have hpow1 : Real.cos β ^ n = Real.cos β ^ (n - 1) * Real.cos β := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  have hpow2 : Real.cos β ^ (2 * n - 1) = Real.cos β ^ (n - 1) * Real.cos β ^ n := by
    rw [← pow_add]
    congr 1; omega
  have hγ : γ = 2 * (γ / 2) := by ring
  have hsin2 : Real.sin γ = 2 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
    conv_lhs => rw [hγ, Real.sin_two_mul]
  have hcos2 : Real.cos γ = 1 - 2 * Real.sin (γ / 2) ^ 2 := by
    conv_lhs => rw [hγ, Real.cos_two_mul']
    have hs := Real.sin_sq_add_cos_sq (γ / 2)
    linarith
  have hcos_add : Real.cos (((n : ℝ) + 1) * β) =
      Real.cos ((n : ℝ) * β) * Real.cos β - Real.sin ((n : ℝ) * β) * Real.sin β := by
    rw [show ((n : ℝ) + 1) * β = (n : ℝ) * β + β by ring, Real.cos_add]
  have hsin_add : Real.sin (((n : ℝ) + 1) * β) =
      Real.sin ((n : ℝ) * β) * Real.cos β + Real.cos ((n : ℝ) * β) * Real.sin β := by
    rw [show ((n : ℝ) + 1) * β = (n : ℝ) * β + β by ring, Real.sin_add]
  have hcos_sub : Real.cos (γ - (n : ℝ) * β) =
      Real.cos γ * Real.cos ((n : ℝ) * β) + Real.sin γ * Real.sin ((n : ℝ) * β) := Real.cos_sub _ _
  have hsin_sub : Real.sin (γ - (n : ℝ) * β) =
      Real.sin γ * Real.cos ((n : ℝ) * β) - Real.cos γ * Real.sin ((n : ℝ) * β) := Real.sin_sub _ _
  rw [hpow2, hcos_add, hsin_add, hcos_sub, hsin_sub, hsin2, hcos2]
  have h2n : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [h2n]
  congr 1
  linear_combination
    -4 * (n : ℝ) * Real.sin (γ / 2) *
      (Real.cos (γ / 2) * Real.cos ((n : ℝ) * β) +
        Real.sin (γ / 2) * Real.sin ((n : ℝ) * β)) * hpow1

/-- Any global maximizer for $n \ge 1$ achieves overlap strictly exceeding $1 / 2^n$. -/
theorem one_div_two_pow_lt_F1_of_isOptimal {n : ℕ} (hn : 1 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsOptimalParams t (QAOAParams.ofOne γ β)) :
    (1 : ℝ) / (2 : ℝ) ^ n < F1 n γ β := by
  by_cases hn1 : n = 1
  · subst hn1
    have hle := qaoaOverlap_le_of_isOptimalParams hopt
      (QAOAParams.ofOne (Real.pi / 2) (Real.pi / 4))
    rw [qaoaOverlap_ofOne, qaoaOverlap_ofOne, F1_one] at hle
    have hsin1 : Real.sin (2 * (Real.pi / 4)) = 1 := by
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hsin1, Real.sin_pi_div_two] at hle
    norm_num at hle ⊢
    linarith
  · have hn2 : 2 ≤ n := by omega
    have hle := qaoaOverlap_le_of_isOptimalParams hopt
      (QAOAParams.ofOne (Real.pi / 2) (Real.pi / (2 * (n : ℝ))))
    rw [qaoaOverlap_ofOne, qaoaOverlap_ofOne] at hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have harg : (n : ℝ) * (Real.pi / (2 * (n : ℝ))) = Real.pi / 2 := by field_simp
    have hcos_pos : 0 < Real.cos (Real.pi / (2 * (n : ℝ))) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (n : ℝ)) by positivity]
      · rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith [Real.pi_pos]
    have hval : F1 n (Real.pi / 2) (Real.pi / (2 * (n : ℝ))) =
        (1 + 2 * Real.cos (Real.pi / (2 * (n : ℝ))) ^ n +
          2 * Real.cos (Real.pi / (2 * (n : ℝ))) ^ (2 * n)) / (2 : ℝ) ^ n := by
      unfold F1
      rw [harg, sub_self, Real.cos_zero, Real.cos_pi_div_two]
      ring
    rw [hval] at hle
    have hpos1 : 0 < Real.cos (Real.pi / (2 * (n : ℝ))) ^ n := pow_pos hcos_pos n
    have hpos2 : 0 < Real.cos (Real.pi / (2 * (n : ℝ))) ^ (2 * n) := pow_pos hcos_pos (2 * n)
    have hlt : (1 : ℝ) / (2 : ℝ) ^ n <
        (1 + 2 * Real.cos (Real.pi / (2 * (n : ℝ))) ^ n +
          2 * Real.cos (Real.pi / (2 * (n : ℝ))) ^ (2 * n)) / (2 : ℝ) ^ n := by
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      linarith
    exact lt_of_lt_of_le hlt hle

/-- Every $p = 1$ global maximizer for $n \ge 1$ has $\cos\beta \ne 0$, $\sin\beta \ne 0$, and
$\sin(\gamma/2) \ne 0$. -/
theorem nondegenerate_of_isOptimal_one {n : ℕ} (hn : 1 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsOptimalParams t (QAOAParams.ofOne γ β)) :
    Real.cos β ≠ 0 ∧ Real.sin β ≠ 0 ∧ Real.sin (γ / 2) ≠ 0 := by
  have hgt := one_div_two_pow_lt_F1_of_isOptimal hn hopt
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    have h0 : Real.cos β ^ n = 0 := by rw [hc, zero_pow (by omega)]
    have h0' : Real.cos β ^ (2 * n) = 0 := by rw [hc, zero_pow (by omega)]
    unfold F1 at hgt
    rw [h0, h0'] at hgt
    simp at hgt
  · intro hs
    have hdom := hopt.1.2 0
    simp only [QAOAParams.ofOne_beta] at hdom
    have hβ0 : β = 0 := by
      by_contra hne
      have hpos : 0 < β := lt_of_le_of_ne hdom.1 (Ne.symm hne)
      exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hdom.2) hs
    subst hβ0
    unfold F1 at hgt
    simp only [Real.cos_zero, one_pow, mul_zero, sub_zero] at hgt
    have : (1 + 2 * (Real.cos γ - 1) + 2 * (1 - Real.cos γ)) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by
      ring
    linarith
  · intro hs
    have hcos : Real.cos γ = 1 := by
      rw [show γ = 2 * (γ / 2) by ring, Real.cos_two_mul', hs]
      have hcs := Real.sin_sq_add_cos_sq (γ / 2)
      rw [hs] at hcs
      linarith
    have hsin : Real.sin γ = 0 := by
      rw [show γ = 2 * (γ / 2) by ring, Real.sin_two_mul, hs]; ring
    unfold F1 at hgt
    rw [Real.cos_sub, hcos, hsin] at hgt
    have : (1 + 2 * Real.cos β ^ n * (1 * Real.cos ((n : ℝ) * β) + 0 * Real.sin ((n : ℝ) * β) -
        Real.cos ((n : ℝ) * β)) + 2 * Real.cos β ^ (2 * n) * (1 - 1)) / (2 : ℝ) ^ n =
        1 / (2 : ℝ) ^ n := by ring
    linarith

/-- Cleared-denominator zero-gradient equation wrt $\gamma$ (`\eqref{d_gamma}`) holding for every
global maximizer and all $n \ge 1$. -/
theorem dF1_gamma_eq_zero_of_isOptimal {n : ℕ} (hn : 1 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsOptimalParams t (QAOAParams.ofOne γ β)) :
    Real.cos γ * Real.sin ((n : ℝ) * β) =
      Real.sin γ * (Real.cos ((n : ℝ) * β) - Real.cos β ^ n) := by
  have hmax : IsLocalMax (fun g ↦ F1 n g β) γ := by
    refine Filter.Eventually.of_forall fun g ↦ ?_
    have h := qaoaOverlap_le_of_isOptimalParams hopt (QAOAParams.ofOne g β)
    rwa [qaoaOverlap_ofOne, qaoaOverlap_ofOne] at h
  have h0 := hmax.hasDerivAt_eq_zero (hasDerivAt_F1_gamma n γ β)
  have hcos := (nondegenerate_of_isOptimal_one hn hopt).1
  have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h2
  · have hfac : 2 * Real.cos β ^ n ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero n hcos)
    have hsub := (mul_eq_zero.mp h0).resolve_left hfac
    linarith
  · exact (h2pos h2).elim

/-- Cleared-denominator zero-gradient equation wrt $\beta$ (`\eqref{d_beta}`) holding for every
global maximizer and all $n \ge 1$. -/
theorem dF1_beta_eq_zero_of_isOptimal {n : ℕ} (hn : 1 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsOptimalParams t (QAOAParams.ofOne γ β)) :
    Real.cos (γ / 2) * Real.cos (((n : ℝ) + 1) * β) =
      Real.sin (γ / 2) * (2 * Real.cos β ^ n * Real.sin β - Real.sin (((n : ℝ) + 1) * β)) := by
  have hmax : IsLocalMax (fun b ↦ F1 n γ b) β := by
    refine Filter.Eventually.of_forall fun b ↦ ?_
    have h := qaoaOverlap_le_of_isOptimalParams hopt (QAOAParams.ofOne γ b)
    rwa [qaoaOverlap_ofOne, qaoaOverlap_ofOne] at h
  have h0 := hmax.hasDerivAt_eq_zero (hasDerivAt_F1_beta n hn γ β)
  obtain ⟨hcos, _, hsin⟩ := nondegenerate_of_isOptimal_one hn hopt
  have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h2
  · have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hfac : 4 * (n : ℝ) * Real.cos β ^ (n - 1) * Real.sin (γ / 2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn0) (pow_ne_zero _ hcos)) hsin
    have hsub := (mul_eq_zero.mp h0).resolve_left hfac
    linarith
  · exact (h2pos h2).elim

/-! ### Exact algebraic reduction to eq. `\eqref{beta_eq}` and $\gamma = \pi - 2\beta$ -/

private lemma merge_factorization (n : ℕ) (β : ℝ) :
    let c := Real.cos β ^ n
    let P := Real.cos (((n : ℝ) + 1) * β)
    let Q := 2 * c * Real.sin β - Real.sin (((n : ℝ) + 1) * β)
    (Q ^ 2 - P ^ 2) * Real.sin ((n : ℝ) * β) - 2 * Q * P * (Real.cos ((n : ℝ) * β) - c) =
      (c * Real.sin (2 * β) - Real.sin (((n : ℝ) + 2) * β)) *
        (2 * c * Real.cos ((n : ℝ) * β) - 1) := by
  intro c P Q
  set θ := ((n : ℝ) + 1) * β
  have h1 : Real.sin θ ^ 2 - Real.cos θ ^ 2 = -Real.cos (2 * θ) := by
    rw [Real.cos_two_mul']; have := Real.sin_sq_add_cos_sq θ; linarith
  have h2 : 2 * Real.sin θ * Real.cos θ = Real.sin (2 * θ) := (Real.sin_two_mul θ).symm
  have h3 : Real.sin (2 * θ) * Real.cos ((n : ℝ) * β) -
      Real.cos (2 * θ) * Real.sin ((n : ℝ) * β) = Real.sin (((n : ℝ) + 2) * β) := by
    rw [← Real.sin_sub]
    congr 1; dsimp [θ]; ring
  have h4 : Real.sin θ * Real.sin ((n : ℝ) * β) + Real.cos θ * Real.cos ((n : ℝ) * β) =
      Real.cos β := by
    rw [add_comm, ← Real.cos_sub]
    congr 1; dsimp [θ]; ring
  have h5 : Real.sin β * Real.sin ((n : ℝ) * β) + Real.cos θ =
      Real.cos ((n : ℝ) * β) * Real.cos β := by
    have h := Real.cos_add ((n : ℝ) * β) β
    rw [show (n : ℝ) * β + β = θ by dsimp [θ]; ring] at h
    linarith
  have h6 : 2 * Real.sin (((n : ℝ) + 2) * β) * Real.cos ((n : ℝ) * β) =
      Real.sin (2 * θ) + Real.sin (2 * β) := by
    have ha := Real.sin_add (((n : ℝ) + 2) * β) ((n : ℝ) * β)
    have hb := Real.sin_sub (((n : ℝ) + 2) * β) ((n : ℝ) * β)
    rw [show ((n : ℝ) + 2) * β + (n : ℝ) * β = 2 * θ by dsimp [θ]; ring] at ha
    rw [show ((n : ℝ) + 2) * β - (n : ℝ) * β = 2 * β by ring] at hb
    linarith
  have hsin2 : Real.sin (2 * β) = 2 * Real.sin β * Real.cos β := Real.sin_two_mul β
  dsimp only [P, Q]
  linear_combination
    Real.sin ((n : ℝ) * β) * h1 +
    (Real.cos ((n : ℝ) * β) - c) * h2 +
    h3 -
    4 * c * Real.sin β * h4 +
    4 * c ^ 2 * Real.sin β * h5 +
    c * h6 +
    (2 * c - 2 * c ^ 2 * Real.cos ((n : ℝ) * β)) * hsin2

private lemma zero_overlap_factorization (n : ℕ) (β : ℝ) :
    let c := Real.cos β ^ n
    let P := Real.cos (((n : ℝ) + 1) * β)
    let Q := 2 * c * Real.sin β - Real.sin (((n : ℝ) + 1) * β)
    (Q ^ 2 - P ^ 2) * (Real.cos ((n : ℝ) * β) - c) + 2 * Q * P * Real.sin ((n : ℝ) * β) +
        c * (Q ^ 2 + P ^ 2) =
      (Q * Real.sin β + P * Real.cos β) * (2 * c * Real.cos ((n : ℝ) * β) - 1) := by
  intro c P Q
  have hP : P = Real.cos ((n : ℝ) * β) * Real.cos β - Real.sin ((n : ℝ) * β) * Real.sin β := by
    dsimp [P]; rw [show ((n : ℝ) + 1) * β = (n : ℝ) * β + β by ring, Real.cos_add]
  have hS : Real.sin (((n : ℝ) + 1) * β) =
      Real.sin ((n : ℝ) * β) * Real.cos β + Real.cos ((n : ℝ) * β) * Real.sin β := by
    rw [show ((n : ℝ) + 1) * β = (n : ℝ) * β + β by ring, Real.sin_add]
  have hA : Q * Real.cos ((n : ℝ) * β) + P * Real.sin ((n : ℝ) * β) =
      Real.sin β * (2 * c * Real.cos ((n : ℝ) * β) - 1) := by
    dsimp only [Q]; rw [hP, hS]
    have hcs := Real.sin_sq_add_cos_sq ((n : ℝ) * β)
    linear_combination -Real.sin β * hcs
  have hB : Q * Real.sin ((n : ℝ) * β) + P * (2 * c - Real.cos ((n : ℝ) * β)) =
      Real.cos β * (2 * c * Real.cos ((n : ℝ) * β) - 1) := by
    dsimp only [Q]; rw [hP, hS]
    have hcs := Real.sin_sq_add_cos_sq ((n : ℝ) * β)
    linear_combination -Real.cos β * hcs
  linear_combination Q * hA + P * hB

private lemma PQ_sq_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    0 < Real.cos (((n : ℝ) + 1) * β) ^ 2 +
      (2 * Real.cos β ^ n * Real.sin β - Real.sin (((n : ℝ) + 1) * β)) ^ 2 := by
  by_contra h
  push Not at h
  have hP0 : Real.cos (((n : ℝ) + 1) * β) = 0 := by
    nlinarith [sq_nonneg (Real.cos (((n : ℝ) + 1) * β))]
  have hQ0 : 2 * Real.cos β ^ n * Real.sin β - Real.sin (((n : ℝ) + 1) * β) = 0 := by
    nlinarith [sq_nonneg (2 * Real.cos β ^ n * Real.sin β - Real.sin (((n : ℝ) + 1) * β))]
  have hsin_sq : Real.sin (((n : ℝ) + 1) * β) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (((n : ℝ) + 1) * β)
    rw [hP0] at this; linarith
  have heq : 4 * (Real.cos β ^ 2) ^ n * Real.sin β ^ 2 = 1 := by
    have : (2 * Real.cos β ^ n * Real.sin β) ^ 2 = 1 := by
      rw [show 2 * Real.cos β ^ n * Real.sin β = Real.sin (((n : ℝ) + 1) * β) by linarith]
      exact hsin_sq
    calc 4 * (Real.cos β ^ 2) ^ n * Real.sin β ^ 2
        = 4 * (Real.cos β ^ n) ^ 2 * Real.sin β ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 n]
      _ = (2 * Real.cos β ^ n * Real.sin β) ^ 2 := by ring
      _ = 1 := this
  set t := Real.cos β ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by
    have := Real.sin_sq_add_cos_sq β; nlinarith [sq_nonneg (Real.sin β)]
  have hpow : t ^ n ≤ t ^ 2 := pow_le_pow_of_le_one ht0 ht1 hn
  have hsin2 : Real.sin β ^ 2 = 1 - t := by
    have := Real.sin_sq_add_cos_sq β; linarith
  have hbound : 4 * t ^ 2 * (1 - t) ≤ 16 / 27 := by
    nlinarith [sq_nonneg (3 * t - 2)]
  have hle : 4 * t ^ n * Real.sin β ^ 2 ≤ 4 * t ^ 2 * (1 - t) := by
    rw [hsin2]; nlinarith
  linarith

private lemma cos_eq_zero_of_mem_Ioo {x : ℝ} (h0 : 0 < x) (hpi : x < Real.pi)
    (hc : Real.cos x = 0) : x = Real.pi / 2 := by
  rcases Real.cos_eq_zero_iff.mp hc with ⟨k, hk⟩
  have h1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by nlinarith [Real.pi_pos]
  have h2 : 2 * (k : ℝ) + 1 < 2 := by nlinarith [Real.pi_pos]
  have hk0 : (-1 : ℤ) < 2 * k + 1 := by exact_mod_cast (by linarith : (-1 : ℝ) < 2 * (k : ℝ) + 1)
  have hk1 : 2 * k + 1 < 2 := by exact_mod_cast h2
  have hk_eq : k = 0 := by omega
  subst hk_eq
  simpa using hk

/-- Equation `\eqref{beta_eq}` (`main.tex:150`) and exact $\gamma$--$\beta$ coupling
(`main.tex:153`, `main.tex:175`): every $p = 1$ global maximizer $(\gamma, \beta) \in
[0, 2\pi) \times [0, \pi)$ for $n \ge 1$ satisfies
$\cos^n\beta \sin(2\beta) - \sin((n+2)\beta) = 0$, with $\gamma = \pi - 2\beta$ when
$\beta < \pi/2$ and $\gamma = 3\pi - 2\beta$ when $\beta > \pi/2$. -/
theorem beta_eq_and_gamma_of_isOptimal_one {n : ℕ} (hn : 1 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsOptimalParams t (QAOAParams.ofOne γ β)) :
    (Real.cos β ^ n * Real.sin (2 * β) - Real.sin (((n : ℝ) + 2) * β) = 0) ∧
      ((β < Real.pi / 2 ∧ γ = Real.pi - 2 * β) ∨
        (Real.pi / 2 < β ∧ γ = 3 * Real.pi - 2 * β)) := by
  have hdomγ := hopt.1.1 0
  have hdomβ := hopt.1.2 0
  simp only [QAOAParams.ofOne_gamma, QAOAParams.ofOne_beta] at hdomγ hdomβ
  obtain ⟨hcosβ, hsinβ, hsinγ2⟩ := nondegenerate_of_isOptimal_one hn hopt
  have hβ_pos : 0 < β := lt_of_le_of_ne hdomβ.1 fun h ↦ hsinβ (by rw [← h, Real.sin_zero])
  have hγ_pos : 0 < γ := lt_of_le_of_ne hdomγ.1 fun h ↦ hsinγ2 (by rw [← h]; simp)
  have hβ_ne_half : β ≠ Real.pi / 2 := fun h ↦ hcosβ (by rw [h, Real.cos_pi_div_two])
  by_cases hn1 : n = 1
  · subst hn1
    have hle := qaoaOverlap_le_of_isOptimalParams hopt
      (QAOAParams.ofOne (Real.pi / 2) (Real.pi / 4))
    rw [qaoaOverlap_ofOne, qaoaOverlap_ofOne, F1_one, F1_one] at hle
    have hsin1 : Real.sin (2 * (Real.pi / 4)) = 1 := by
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hsin1, Real.sin_pi_div_two] at hle
    have hprod : Real.sin (2 * β) * Real.sin γ = 1 := by
      have habs : |Real.sin (2 * β) * Real.sin γ| ≤ 1 := by
        rw [abs_mul]
        calc |Real.sin (2 * β)| * |Real.sin γ| ≤ 1 * 1 :=
              mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      linarith [(abs_le.mp habs).2]
    have hcases : (Real.sin (2 * β) = 1 ∧ Real.sin γ = 1) ∨
        (Real.sin (2 * β) = -1 ∧ Real.sin γ = -1) := by
      have h1 := Real.abs_sin_le_one (2 * β)
      have h2 := Real.abs_sin_le_one γ
      rcases le_or_gt 0 (Real.sin (2 * β)) with hsb | hsb
      · left
        have hsg : 0 ≤ Real.sin γ := by nlinarith
        exact ⟨by nlinarith [abs_of_nonneg hsb, abs_of_nonneg hsg],
          by nlinarith [abs_of_nonneg hsb, abs_of_nonneg hsg]⟩
      · right
        have hsg : Real.sin γ ≤ 0 := by nlinarith
        exact ⟨by nlinarith [abs_of_neg hsb, abs_of_nonpos hsg],
          by nlinarith [abs_of_neg hsb, abs_of_nonpos hsg]⟩
    rcases hcases with ⟨hsb, hsg⟩ | ⟨hsb, hsg⟩
    · have hβ4 : β = Real.pi / 4 := by
        have hcos2 : Real.cos (2 * β) = 0 := by
          have := Real.sin_sq_add_cos_sq (2 * β); rw [hsb] at this; nlinarith
        have hmem : 2 * β ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := ⟨by linarith, by linarith⟩
        rcases lt_or_gt_of_ne (show 2 * β ≠ Real.pi by
            intro h; rw [h, Real.sin_pi] at hsb; norm_num at hsb) with hlt | hgt
        · have := cos_eq_zero_of_mem_Ioo (by linarith) hlt hcos2
          linarith
        · exfalso
          have hneg : Real.sin (2 * β) < 0 := by
            have := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2 * β - Real.pi by linarith)
              (by linarith)
            rw [Real.sin_sub_pi] at this; linarith
          linarith
      have hγ2 : γ = Real.pi / 2 := by
        have hcosγ : Real.cos γ = 0 := by
          have := Real.sin_sq_add_cos_sq γ; rw [hsg] at this; nlinarith
        rcases lt_or_gt_of_ne (show γ ≠ Real.pi by
            intro h; rw [h, Real.sin_pi] at hsg; norm_num at hsg) with hlt | hgt
        · exact cos_eq_zero_of_mem_Ioo hγ_pos hlt hcosγ
        · exfalso
          have hneg : Real.sin γ < 0 := by
            have := Real.sin_pos_of_pos_of_lt_pi (show 0 < γ - Real.pi by linarith) (by linarith)
            rw [Real.sin_sub_pi] at this; linarith
          linarith
      refine ⟨?_, Or.inl ⟨by linarith [Real.pi_pos], by linarith⟩⟩
      rw [hβ4, Nat.cast_one, pow_one, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
        show (1 + 2 : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_two, mul_one, Real.cos_pi_div_four, Real.sin_pi_div_four, sub_self]
    · have hβ34 : β = 3 * Real.pi / 4 := by
        have hcos2 : Real.cos (2 * β) = 0 := by
          have := Real.sin_sq_add_cos_sq (2 * β); rw [hsb] at this; nlinarith
        rcases lt_or_gt_of_ne (show 2 * β ≠ Real.pi by
            intro h; rw [h, Real.sin_pi] at hsb; norm_num at hsb) with hlt | hgt
        · exfalso
          have := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt
          linarith
        · have hcos' : Real.cos (2 * β - Real.pi) = 0 := by rw [Real.cos_sub_pi, hcos2, neg_zero]
          have := cos_eq_zero_of_mem_Ioo (by linarith) (by linarith) hcos'
          linarith
      have hγ32 : γ = 3 * Real.pi / 2 := by
        have hcosγ : Real.cos γ = 0 := by
          have := Real.sin_sq_add_cos_sq γ; rw [hsg] at this; nlinarith
        rcases lt_or_gt_of_ne (show γ ≠ Real.pi by
            intro h; rw [h, Real.sin_pi] at hsg; norm_num at hsg) with hlt | hgt
        · exfalso
          have := Real.sin_pos_of_pos_of_lt_pi hγ_pos hlt
          linarith
        · have hcos' : Real.cos (γ - Real.pi) = 0 := by rw [Real.cos_sub_pi, hcosγ, neg_zero]
          have := cos_eq_zero_of_mem_Ioo (by linarith) (by linarith) hcos'
          linarith
      refine ⟨?_, Or.inr ⟨by linarith [Real.pi_pos], by linarith⟩⟩
      rw [hβ34, Nat.cast_one, pow_one]
      have h1 : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
        rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
      have h2 : Real.sin (2 * (3 * Real.pi / 4)) = -1 := by
        rw [show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
          Real.sin_pi_div_two]
      have h3 : Real.sin ((1 + 2 : ℝ) * (3 * Real.pi / 4)) = Real.sin (Real.pi / 4) := by
        rw [show (1 + 2 : ℝ) * (3 * Real.pi / 4) = Real.pi / 4 + 2 * Real.pi by ring,
          Real.sin_add_two_pi]
      rw [h1, h2, h3, Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
  · have hn2 : 2 ≤ n := by omega
    set c := Real.cos β ^ n
    set P := Real.cos (((n : ℝ) + 1) * β)
    set Q := 2 * c * Real.sin β - Real.sin (((n : ℝ) + 1) * β)
    set u := Real.cos (γ / 2)
    set v := Real.sin (γ / 2)
    have hdg := dF1_gamma_eq_zero_of_isOptimal hn hopt
    have hdb : u * P = v * Q := dF1_beta_eq_zero_of_isOptimal hn hopt
    have hPQ : 0 < P ^ 2 + Q ^ 2 := PQ_sq_pos_of_two_le hn2 β
    have hPQ_ne : P ^ 2 + Q ^ 2 ≠ 0 := ne_of_gt hPQ
    set r := (u * Q + v * P) / (P ^ 2 + Q ^ 2)
    have hu : u = r * Q := by
      dsimp [r]; field_simp; linear_combination P * hdb
    have hv : v = r * P := by
      dsimp [r]; field_simp; linear_combination -Q * hdb
    have hr2 : r ^ 2 * (P ^ 2 + Q ^ 2) = 1 := by
      have hcs := Real.sin_sq_add_cos_sq (γ / 2)
      change v ^ 2 + u ^ 2 = 1 at hcs
      rw [hu, hv] at hcs
      linarith
    have hr_ne : r ≠ 0 := by intro hr0; rw [hr0] at hr2; norm_num at hr2
    have hcosγ : Real.cos γ = r ^ 2 * (Q ^ 2 - P ^ 2) := by
      rw [show γ = 2 * (γ / 2) by ring, Real.cos_two_mul']
      change u ^ 2 - v ^ 2 = _
      rw [hu, hv]; ring
    have hsinγ : Real.sin γ = r ^ 2 * (2 * Q * P) := by
      rw [show γ = 2 * (γ / 2) by ring, Real.sin_two_mul]
      change 2 * v * u = _
      rw [hu, hv]; ring
    have hmerge0 : (Q ^ 2 - P ^ 2) * Real.sin ((n : ℝ) * β) -
        2 * Q * P * (Real.cos ((n : ℝ) * β) - c) = 0 := by
      have h1 : r ^ 2 * ((Q ^ 2 - P ^ 2) * Real.sin ((n : ℝ) * β) -
          2 * Q * P * (Real.cos ((n : ℝ) * β) - c)) = 0 := by
        linear_combination hdg + Real.sin ((n : ℝ) * β) * (-hcosγ) +
          (Real.cos ((n : ℝ) * β) - c) * hsinγ
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hr_ne)
    rw [merge_factorization n β] at hmerge0
    have hne_spurious : 2 * c * Real.cos ((n : ℝ) * β) - 1 ≠ 0 := by
      intro hsp
      have hF0 : F1 n γ β = 0 := by
        unfold F1
        rw [Real.cos_sub, pow_mul']
        have hnum : 1 + 2 * c * (Real.cos γ * Real.cos ((n : ℝ) * β) +
            Real.sin γ * Real.sin ((n : ℝ) * β) - Real.cos ((n : ℝ) * β)) +
            2 * c ^ 2 * (1 - Real.cos γ) = 0 := by
          have hz := zero_overlap_factorization n β
          dsimp only at hz
          rw [hsp, mul_zero] at hz
          have h1 : 1 - 2 * c * Real.cos ((n : ℝ) * β) = 0 := by linarith
          calc 1 + 2 * c * (Real.cos γ * Real.cos ((n : ℝ) * β) +
                  Real.sin γ * Real.sin ((n : ℝ) * β) - Real.cos ((n : ℝ) * β)) +
                  2 * c ^ 2 * (1 - Real.cos γ)
              = (1 - 2 * c * Real.cos ((n : ℝ) * β)) +
                  2 * c * (Real.cos γ * (Real.cos ((n : ℝ) * β) - c) +
                    Real.sin γ * Real.sin ((n : ℝ) * β) + c * 1) := by ring
            _ = 0 + 2 * c * (r ^ 2 * ((Q ^ 2 - P ^ 2) * (Real.cos ((n : ℝ) * β) - c) +
                  2 * Q * P * Real.sin ((n : ℝ) * β) + c * (P ^ 2 + Q ^ 2))) := by
                rw [h1, hcosγ, hsinγ, ← hr2]; ring
            _ = 0 := by
                have hz' : (Q ^ 2 - P ^ 2) * (Real.cos ((n : ℝ) * β) - c) +
                    2 * Q * P * Real.sin ((n : ℝ) * β) + c * (P ^ 2 + Q ^ 2) = 0 := by
                  linarith
                rw [hz']; ring
        rw [hnum, zero_div]
      have hgt := one_div_two_pow_lt_F1_of_isOptimal hn hopt
      rw [hF0] at hgt
      have : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ n := by positivity
      linarith
    have hbeq : c * Real.sin (2 * β) - Real.sin (((n : ℝ) + 2) * β) = 0 :=
      (mul_eq_zero.mp hmerge0).resolve_right hne_spurious
    refine ⟨hbeq, ?_⟩
    have hQPβ : Q * Real.cos β - P * Real.sin β = 0 := by
      have hadd := Real.sin_add (((n : ℝ) + 1) * β) β
      rw [show ((n : ℝ) + 1) * β + β = ((n : ℝ) + 2) * β by ring] at hadd
      have hsin2 := Real.sin_two_mul β
      dsimp only [P, Q]
      linear_combination hbeq + hadd - c * hsin2
    have hcos_sum : Real.cos (γ / 2 + β) = 0 := by
      rw [Real.cos_add]
      change u * Real.cos β - v * Real.sin β = 0
      rw [hu, hv]
      linear_combination r * hQPβ
    have hsum_pos : 0 < γ / 2 + β := by linarith
    have hsum_lt : γ / 2 + β < 2 * Real.pi := by linarith
    rcases lt_or_gt_of_ne (show γ / 2 + β ≠ Real.pi by
        intro h; rw [h, Real.cos_pi] at hcos_sum; norm_num at hcos_sum) with hlt | hgt
    · have hhalf : γ / 2 + β = Real.pi / 2 :=
        cos_eq_zero_of_mem_Ioo hsum_pos hlt hcos_sum
      left
      exact ⟨by linarith, by linarith⟩
    · have hcos' : Real.cos (γ / 2 + β - Real.pi) = 0 := by
        rw [Real.cos_sub_pi, hcos_sum, neg_zero]
      have hhalf : γ / 2 + β - Real.pi = Real.pi / 2 :=
        cos_eq_zero_of_mem_Ioo (by linarith) (by linarith) hcos'
      right
      exact ⟨by linarith, by linarith⟩

/-- Equation `\eqref{beta_eq}` (`main.tex:150`) for every $p = 1$ global maximizer and $n \ge 1$.
-/
theorem beta_eq_of_isOptimal_one {n : ℕ} (hn : 1 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsOptimalParams t (QAOAParams.ofOne γ β)) :
    Real.cos β ^ n * Real.sin (2 * β) - Real.sin (((n : ℝ) + 2) * β) = 0 :=
  (beta_eq_and_gamma_of_isOptimal_one hn hopt).1

/-- Tangent form of eq. `\eqref{d_gamma}` (`main.tex:142`) for every $p = 1$ global maximizer
with $n \ge 2$ (at $n = 1$, $\cos\gamma = 0$ and the denominator vanishes). -/
theorem tan_gamma_eq_of_isOptimal_one {n : ℕ} (hn : 2 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsOptimalParams t (QAOAParams.ofOne γ β)) :
    Real.tan γ = Real.sin ((n : ℝ) * β) / (Real.cos ((n : ℝ) * β) - Real.cos β ^ n) := by
  have hn1 : 1 ≤ n := by omega
  have hdg := dF1_gamma_eq_zero_of_isOptimal hn1 hopt
  obtain ⟨hbeq, hbr⟩ := beta_eq_and_gamma_of_isOptimal_one hn1 hopt
  have hcosγ_ne : Real.cos γ ≠ 0 := by
    intro hcos0
    have hcos2β : Real.cos (2 * β) = 0 := by
      rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rw [Real.cos_pi_sub] at hcos0; linarith
      · rw [show 3 * Real.pi - 2 * β = (Real.pi - 2 * β) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_pi_sub] at hcos0; linarith
    have habs_sin2 : |Real.sin (2 * β)| = 1 := by
      have := Real.sin_sq_add_cos_sq (2 * β); rw [hcos2β] at this
      have hsq : Real.sin (2 * β) ^ 2 = 1 := by linarith
      exact (sq_eq_one_iff.mp (by rw [sq_abs]; exact hsq)).resolve_right
        (by linarith [abs_nonneg (Real.sin (2 * β))])
    have hcosβ_sq : Real.cos β ^ 2 = 1 / 2 := by
      have h1 := Real.cos_two_mul β
      linarith
    have hpow_le : |Real.cos β ^ n| ≤ 1 / 2 := by
      rw [abs_pow]
      have habs : |Real.cos β| ^ 2 = 1 / 2 := by rw [sq_abs]; exact hcosβ_sq
      have hle1 : |Real.cos β| ≤ 1 := Real.abs_cos_le_one β
      calc |Real.cos β| ^ n ≤ |Real.cos β| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hle1 hn
        _ = 1 / 2 := habs
    have hpow_pos : 0 < |Real.cos β ^ n| :=
      abs_pos.mpr (pow_ne_zero n (nondegenerate_of_isOptimal_one hn1 hopt).1)
    have hsin_eq : |Real.sin (((n : ℝ) + 2) * β)| = |Real.cos β ^ n| := by
      have : Real.sin (((n : ℝ) + 2) * β) = Real.cos β ^ n * Real.sin (2 * β) := by linarith
      rw [this, abs_mul, habs_sin2, mul_one]
    -- Since `cos(2β) = 0` and `β ∈ (0, π)`, `β = π/4` or `3π/4`, so `|sin((n+2)β)| ∈ {0, √2/2, 1}`,
    -- none of which lies in `(0, 1/2]`.
    have hsin_quad : |Real.sin (((n : ℝ) + 2) * β)| = 0 ∨
        |Real.sin (((n : ℝ) + 2) * β)| = Real.sqrt 2 / 2 ∨
        |Real.sin (((n : ℝ) + 2) * β)| = 1 := by
      have hdomβ := hopt.1.2 0
      simp only [QAOAParams.ofOne_beta] at hdomβ
      have hβ_pos : 0 < β := lt_of_le_of_ne hdomβ.1 fun h ↦
        (nondegenerate_of_isOptimal_one hn1 hopt).2.1 (by rw [← h, Real.sin_zero])
      have hβ4 : β = Real.pi / 4 ∨ β = 3 * Real.pi / 4 := by
        rcases lt_or_gt_of_ne (show 2 * β ≠ Real.pi by
            intro h; rw [h, Real.cos_pi] at hcos2β; norm_num at hcos2β) with hlt | hgt
        · left
          have := cos_eq_zero_of_mem_Ioo (by linarith) hlt hcos2β
          linarith
        · right
          have hcos' : Real.cos (2 * β - Real.pi) = 0 := by
            rw [Real.cos_sub_pi, hcos2β, neg_zero]
          have := cos_eq_zero_of_mem_Ioo (by linarith) (by linarith) hcos'
          linarith
      have hquarter : ∀ k : ℕ, |Real.sin ((k : ℝ) * (Real.pi / 4))| = 0 ∨
          |Real.sin ((k : ℝ) * (Real.pi / 4))| = Real.sqrt 2 / 2 ∨
          |Real.sin ((k : ℝ) * (Real.pi / 4))| = 1 := by
        intro k
        have hmod : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
        have hshift : |Real.sin ((k : ℝ) * (Real.pi / 4))| =
            |Real.sin (((k % 4 : ℕ) : ℝ) * (Real.pi / 4))| := by
          conv_lhs => rw [hmod]
          push_cast
          rw [show (4 * ((k / 4 : ℕ) : ℝ) + ((k % 4 : ℕ) : ℝ)) * (Real.pi / 4) =
              ((k % 4 : ℕ) : ℝ) * (Real.pi / 4) + (((k / 4 : ℕ) : ℤ) : ℝ) * Real.pi by
              rw [Int.cast_natCast]; ring,
            Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
        rw [hshift]
        have hlt4 : k % 4 < 4 := Nat.mod_lt k (by norm_num)
        interval_cases (k % 4)
        · left; simp
        · right; left; simp [Real.sin_pi_div_four,
          abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) zero_le_two)]
        · right; right
          rw [show ((2 : ℕ) : ℝ) * (Real.pi / 4) = Real.pi / 2 by push_cast; ring,
            Real.sin_pi_div_two, abs_one]
        · right; left
          rw [show ((3 : ℕ) : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by push_cast; ring,
            Real.sin_pi_sub, Real.sin_pi_div_four,
            abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) zero_le_two)]
      rcases hβ4 with rfl | rfl
      · simpa [Nat.cast_add] using hquarter (n + 2)
      · have harg : ((n : ℝ) + 2) * (3 * Real.pi / 4) =
        (((3 * (n + 2) : ℕ) : ℝ)) * (Real.pi / 4) := by
          push_cast; ring
        rw [harg]; exact hquarter (3 * (n + 2))
    have hsqrt2 : (1 : ℝ) / 2 < Real.sqrt 2 / 2 := by
      have : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith
    rw [hsin_eq] at hsin_quad
    rcases hsin_quad with h0 | h1 | h2 <;> linarith
  have hden_ne : Real.cos ((n : ℝ) * β) - Real.cos β ^ n ≠ 0 := by
    intro hden
    rw [hden, mul_zero] at hdg
    have hsin_nb : Real.sin ((n : ℝ) * β) = 0 := (mul_eq_zero.mp hdg).resolve_left hcosγ_ne
    have hcos_nb_sq : Real.cos ((n : ℝ) * β) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq ((n : ℝ) * β); rw [hsin_nb] at this; linarith
    have hc_eq : Real.cos β ^ n = Real.cos ((n : ℝ) * β) := by linarith
    have hpow_abs : |Real.cos β| ^ n = 1 := by
      rw [← abs_pow, hc_eq]
      exact sq_eq_one_iff.mp (by rw [sq_abs]; exact hcos_nb_sq) |>.resolve_right
        (by linarith [abs_nonneg (Real.cos ((n : ℝ) * β))])
    have hcos_abs : |Real.cos β| = 1 := by
      by_contra hne
      have hlt : |Real.cos β| < 1 := lt_of_le_of_ne (Real.abs_cos_le_one β) hne
      have : |Real.cos β| ^ n < 1 := pow_lt_one₀ (abs_nonneg _) hlt (by omega)
      linarith
    have hsinβ0 : Real.sin β = 0 := by
      have := Real.sin_sq_add_cos_sq β
      have : Real.cos β ^ 2 = 1 := by rw [← sq_abs, hcos_abs, one_pow]
      nlinarith
    exact (nondegenerate_of_isOptimal_one hn1 hopt).2.1 hsinβ0
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcosγ_ne hden_ne]
  linarith

/-- Tangent half-angle form of eq. `\eqref{d_beta}` (`main.tex:144`) for every $p = 1$ global
maximizer with $n \ge 2$. -/
theorem tan_half_gamma_eq_of_isOptimal_one {n : ℕ} (hn : 2 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsOptimalParams t (QAOAParams.ofOne γ β)) :
    Real.tan (γ / 2) =
      Real.cos (((n : ℝ) + 1) * β) /
        (2 * Real.cos β ^ n * Real.sin β - Real.sin (((n : ℝ) + 1) * β)) := by
  have hn1 : 1 ≤ n := by omega
  have hdb := dF1_beta_eq_zero_of_isOptimal hn1 hopt
  obtain ⟨hbeq, hbr⟩ := beta_eq_and_gamma_of_isOptimal_one hn1 hopt
  obtain ⟨_, hsinβ, _⟩ := nondegenerate_of_isOptimal_one hn1 hopt
  have hcos_half_ne : Real.cos (γ / 2) ≠ 0 := by
    rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [show (Real.pi - 2 * β) / 2 = Real.pi / 2 - β by ring, Real.cos_pi_div_two_sub]
      exact hsinβ
    · rw [show (3 * Real.pi - 2 * β) / 2 = (Real.pi / 2 - β) + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two_sub, neg_ne_zero]
      exact hsinβ
  have hden_ne : 2 * Real.cos β ^ n * Real.sin β - Real.sin (((n : ℝ) + 1) * β) ≠ 0 := by
    intro hQ0
    have hP0 : Real.cos (((n : ℝ) + 1) * β) = 0 := by
      have hadd := Real.sin_add (((n : ℝ) + 1) * β) β
      rw [show ((n : ℝ) + 1) * β + β = ((n : ℝ) + 2) * β by ring] at hadd
      have hsin2 := Real.sin_two_mul β
      have hQP : (2 * Real.cos β ^ n * Real.sin β - Real.sin (((n : ℝ) + 1) * β)) * Real.cos β -
          Real.cos (((n : ℝ) + 1) * β) * Real.sin β = 0 := by
        linear_combination hbeq + hadd - Real.cos β ^ n * hsin2
      rw [hQ0, zero_mul, zero_sub, neg_eq_zero] at hQP
      exact (mul_eq_zero.mp hQP).resolve_right hsinβ
    have hpos := PQ_sq_pos_of_two_le hn β
    rw [hP0, hQ0] at hpos
    norm_num at hpos
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos_half_ne hden_ne]
  linarith

/-! ### Uniform $O(n^{-3})$ asymptotics (eqs. `\eqref{beta}`, `\eqref{gamma}`) and concentration -/

private lemma cos_pow_lower_pi_div (n : ℕ) (hn : 4 ≤ n) :
    1 - Real.pi ^ 2 / (2 * (n : ℝ)) ≤ Real.cos (Real.pi / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hθ_le : Real.pi / (n : ℝ) ≤ Real.pi / 4 := by
    gcongr; exact_mod_cast hn
  have hsq : (Real.pi / (n : ℝ)) ^ 2 ≤ (Real.pi / 4) ^ 2 := by
    nlinarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi / (n : ℝ) by positivity]
  have hbase_nn : 0 ≤ 1 - (Real.pi / (n : ℝ)) ^ 2 / 2 := by
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have h1 : (1 - (Real.pi / (n : ℝ)) ^ 2 / 2) ^ n ≤ Real.cos (Real.pi / (n : ℝ)) ^ n :=
    pow_le_pow_left₀ hbase_nn Real.one_sub_sq_div_two_le_cos n
  have hbern : 1 - (n : ℝ) * ((Real.pi / (n : ℝ)) ^ 2 / 2) ≤
      (1 - (Real.pi / (n : ℝ)) ^ 2 / 2) ^ n := by
    have h2 : -2 ≤ -((Real.pi / (n : ℝ)) ^ 2 / 2) := by nlinarith [Real.pi_lt_four]
    simpa [sub_eq_add_neg] using one_add_mul_le_pow h2 n
  have halg : (n : ℝ) * ((Real.pi / (n : ℝ)) ^ 2 / 2) = Real.pi ^ 2 / (2 * (n : ℝ)) := by
    field_simp
  linarith

private lemma cos_pow_upper_of_le {n : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ Real.pi / 2) :
    Real.cos β ^ n ≤ 1 / (1 + (n : ℝ) * (2 / Real.pi ^ 2 * β ^ 2)) := by
  set a := 2 / Real.pi ^ 2 * β ^ 2
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have : β ^ 2 ≤ (Real.pi / 2) ^ 2 := by nlinarith [Real.pi_pos]
    have hpi2 : 0 < Real.pi ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_one hpi2]
    nlinarith
  have hcos : Real.cos β ≤ 1 - a :=
    Real.cos_le_one_sub_mul_cos_sq (by rw [abs_of_nonneg hβ0]; linarith [Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos β :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hβ⟩
  have hpow : Real.cos β ^ n ≤ (1 - a) ^ n := pow_le_pow_left₀ hcos_nn hcos n
  have hmul : (1 - a) ^ n * (1 + a) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hbern : 1 + (n : ℝ) * a ≤ (1 + a) ^ n := by
    exact one_add_mul_le_pow (by linarith) n
  have hpos : 0 < 1 + (n : ℝ) * a := by positivity
  have hprod : Real.cos β ^ n * (1 + (n : ℝ) * a) ≤ 1 :=
    calc Real.cos β ^ n * (1 + (n : ℝ) * a)
        ≤ (1 - a) ^ n * (1 + a) ^ n :=
          mul_le_mul hpow hbern hpos.le (pow_nonneg (by linarith) n)
      _ ≤ 1 := hmul
  exact (le_div_iff₀ hpos).mpr hprod

private lemma phase_bound_one_primary {n : ℕ} (hn : 40 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsOptimalParams t (QAOAParams.ofOne γ β)) (hβ_half : β < Real.pi / 2) :
    1 - Real.pi ^ 2 / (2 * (n : ℝ)) ≤ Real.cos β ^ n ∧
      (n : ℝ) * β ≤ 6 ∧ |(n : ℝ) * β - Real.pi| ≤ Real.pi / 3 := by
  have hn1 : 1 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hdomβ := hopt.1.2 0
  simp only [QAOAParams.ofOne_beta] at hdomβ
  obtain ⟨_, hbr⟩ := beta_eq_and_gamma_of_isOptimal_one hn1 hopt
  have hγ_eq : γ = Real.pi - 2 * β := by
    rcases hbr with ⟨_, h⟩ | ⟨hgt, _⟩
    · exact h
    · linarith
  have hopt_le :=
    qaoaOverlap_le_of_isOptimalParams hopt (QAOAParams.ofOne Real.pi (Real.pi / (n : ℝ)))
  rw [qaoaOverlap_eq_scaled, qaoaOverlap_eq_scaled,
    div_le_div_iff_of_pos_right (by positivity)] at hopt_le
  have hs1_test : 3 - Real.pi ^ 2 / (n : ℝ) ≤
      ‖scaledAmplitude n (QAOAParams.ofOne Real.pi (Real.pi / (n : ℝ)))‖ := by
    have hval : scaledAmplitude n (QAOAParams.ofOne Real.pi (Real.pi / (n : ℝ))) =
        -((1 + 2 * Real.cos (Real.pi / (n : ℝ)) ^ n : ℝ) : ℂ) := by
      simp only [scaledAmplitude_one, QAOAParams.ofOne_beta, QAOAParams.ofOne_gamma]
      have he1 : Complex.exp (-Complex.I * (n : ℂ) * ((Real.pi / (n : ℝ) : ℝ) : ℂ)) = -1 := by
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have harg : -Complex.I * (n : ℂ) * ((Real.pi / (n : ℝ) : ℝ) : ℂ) =
          -(Real.pi * Complex.I) := by
          push_cast; field_simp [hn_ne]
        rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      have he2 : Complex.exp (-Complex.I * (Real.pi : ℂ)) - 1 = -2 := by
        have harg : -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) := by ring
        rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      rw [he1, he2]
      push_cast; ring
    rw [hval, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hcl := cos_pow_lower_pi_div n hn4
    have hpos : 0 ≤ 1 + 2 * Real.cos (Real.pi / (n : ℝ)) ^ n := by
      have : Real.pi ^ 2 / (2 * (n : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith only [hn40, hpi4, Real.pi_pos]
      linarith only [hcl, this]
    rw [abs_of_nonneg hpos]
    have h2pi : 2 * (Real.pi ^ 2 / (2 * (n : ℝ))) = Real.pi ^ 2 / (n : ℝ) := by ring
    linarith only [hcl, h2pi]
  have hs1_opt : 3 - Real.pi ^ 2 / (n : ℝ) ≤ ‖scaledAmplitude n (QAOAParams.ofOne γ β)‖ := by
    have hnn : 0 ≤ 3 - Real.pi ^ 2 / (n : ℝ) := by
      have : Real.pi ^ 2 / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; nlinarith only [hn40, hpi4, Real.pi_pos]
      linarith only [this]
    nlinarith only [hopt_le, hs1_test, hnn,
      norm_nonneg (scaledAmplitude n (QAOAParams.ofOne γ β)),
      norm_nonneg (scaledAmplitude n (QAOAParams.ofOne Real.pi (Real.pi / (n : ℝ))))]
  have hcos_nn : 0 ≤ Real.cos β :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hβ_half.le⟩
  have hupper : ‖scaledAmplitude n (QAOAParams.ofOne γ β)‖ ≤ 1 + 2 * Real.cos β ^ n := by
    simp only [scaledAmplitude_one, QAOAParams.ofOne_beta, QAOAParams.ofOne_gamma]
    have h1 : ‖Complex.exp (-Complex.I * (n : ℂ) * (β : ℂ))‖ = 1 := by
      rw [show -Complex.I * (n : ℂ) * (β : ℂ) = ((-(n : ℝ) * β : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖Complex.exp (-Complex.I * (γ : ℂ)) - 1‖ ≤ 2 := by
      calc ‖Complex.exp (-Complex.I * (γ : ℂ)) - 1‖
          ≤ ‖Complex.exp (-Complex.I * (γ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
            rw [show -Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
    have h3 : ‖(Real.cos β : ℂ) ^ n‖ = Real.cos β ^ n := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcos_nn]
    calc ‖_ + _‖ ≤ ‖Complex.exp (-Complex.I * (n : ℂ) * (β : ℂ))‖ +
            ‖(Real.cos β : ℂ) ^ n * (Complex.exp (-Complex.I * (γ : ℂ)) - 1)‖ := norm_add_le _ _
      _ = 1 + Real.cos β ^ n * ‖Complex.exp (-Complex.I * (γ : ℂ)) - 1‖ := by
          rw [h1, norm_mul, h3]
      _ ≤ 1 + Real.cos β ^ n * 2 := by gcongr
      _ = 1 + 2 * Real.cos β ^ n := by ring
  have hcn_ge : 1 - Real.pi ^ 2 / (2 * (n : ℝ)) ≤ Real.cos β ^ n := by
    have h2pi : 2 * (Real.pi ^ 2 / (2 * (n : ℝ))) = Real.pi ^ 2 / (n : ℝ) := by ring
    linarith only [hs1_opt, hupper, h2pi]
  have hcn_le : Real.cos β ^ n ≤ 1 := pow_le_one₀ hcos_nn (Real.cos_le_one β)
  have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi2_lt : Real.pi ^ 2 < 10 := by nlinarith only [hpi_ub, Real.pi_pos]
  have hβ_ub54 : (n : ℝ) * β ≤ 5.4 := by
    have hcu := cos_pow_upper_of_le (n := n) hdomβ.1 hβ_half.le
    have hle_inv : 1 - Real.pi ^ 2 / (2 * (n : ℝ)) ≤
        1 / (1 + (n : ℝ) * (2 / Real.pi ^ 2 * β ^ 2)) := le_trans hcn_ge hcu
    have hden_pos : 0 < 1 + (n : ℝ) * (2 / Real.pi ^ 2 * β ^ 2) := by positivity
    have hmul := (le_div_iff₀ hden_pos).mp hle_inv
    have hsmall : Real.pi ^ 2 / (2 * (n : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
      nlinarith only [hpi2_lt, hn40]
    have hlin : (n : ℝ) * (2 / Real.pi ^ 2 * β ^ 2) ≤ 4 * Real.pi ^ 2 / (7 * (n : ℝ)) := by
      have h1 : (1 - Real.pi ^ 2 / (2 * (n : ℝ))) * ((n : ℝ) * (2 / Real.pi ^ 2 * β ^ 2)) ≤
          Real.pi ^ 2 / (2 * (n : ℝ)) := by linarith only [hmul]
      have h2 : (7 / 8 : ℝ) * ((n : ℝ) * (2 / Real.pi ^ 2 * β ^ 2)) ≤
          (1 - Real.pi ^ 2 / (2 * (n : ℝ))) * ((n : ℝ) * (2 / Real.pi ^ 2 * β ^ 2)) := by
        nlinarith only [hsmall, show 0 ≤ (n : ℝ) * (2 / Real.pi ^ 2 * β ^ 2) by positivity]
      have hdiv : (8 / 7 : ℝ) * (Real.pi ^ 2 / (2 * (n : ℝ))) =
          4 * Real.pi ^ 2 / (7 * (n : ℝ)) := by ring
      linarith only [h1, h2, hdiv]
    have hsq : ((n : ℝ) * β) ^ 2 ≤ 2 * Real.pi ^ 4 / 7 := by
      have hpi2 : 0 < Real.pi ^ 2 := by positivity
      have h3 : (n : ℝ) ^ 2 * β ^ 2 ≤ 2 * Real.pi ^ 4 / 7 := by
        have hstep : (2 / Real.pi ^ 2) * ((n : ℝ) ^ 2 * β ^ 2) ≤ (4 / 7) * Real.pi ^ 2 := by
          have := mul_le_mul_of_nonneg_left hlin hn_pos.le
          have halg1 : (n : ℝ) * ((n : ℝ) * (2 / Real.pi ^ 2 * β ^ 2)) =
              (2 / Real.pi ^ 2) * ((n : ℝ) ^ 2 * β ^ 2) := by ring
          have halg2 : (n : ℝ) * (4 * Real.pi ^ 2 / (7 * (n : ℝ))) =
              (4 / 7) * Real.pi ^ 2 := by field_simp
          linarith only [this, halg1, halg2]
        have := mul_le_mul_of_nonneg_left hstep (show 0 ≤ Real.pi ^ 2 / 2 by positivity)
        have hcancel : (Real.pi ^ 2 / 2) * ((2 / Real.pi ^ 2) * ((n : ℝ) ^ 2 * β ^ 2)) =
            (n : ℝ) ^ 2 * β ^ 2 := by field_simp
        linarith only [this, hcancel, show (Real.pi ^ 2 / 2) * ((4 / 7) * Real.pi ^ 2) =
          2 * Real.pi ^ 4 / 7 by ring]
      linarith only [h3, show ((n : ℝ) * β) ^ 2 = (n : ℝ) ^ 2 * β ^ 2 by ring]
    have hpi4 : 2 * Real.pi ^ 4 / 7 ≤ 5.4 ^ 2 := by
      have hpi4_lt : Real.pi ^ 4 < 100 := by nlinarith only [hpi2_lt, sq_nonneg Real.pi]
      linarith only [hpi4_lt]
    nlinarith only [hsq, hpi4, mul_nonneg hn_pos.le hdomβ.1]
  have hβ_ub : (n : ℝ) * β ≤ 6 := by linarith only [hβ_ub54]
  have hβ_small54 : β ≤ 5.4 / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith only [hβ_ub54])
  have hcos_nb_le : Real.cos ((n : ℝ) * β) ≤ -1 / 2 := by
    have hF : (3 - Real.pi ^ 2 / (n : ℝ)) ^ 2 ≤
        1 + 2 * Real.cos β ^ n * (Real.cos (γ - (n : ℝ) * β) - Real.cos ((n : ℝ) * β)) +
          2 * Real.cos β ^ (2 * n) * (1 - Real.cos γ) := by
      have hnorm := norm_sq_scaledOne n γ β
      have hsq : (3 - Real.pi ^ 2 / (n : ℝ)) ^ 2 ≤
          ‖scaledAmplitude n (QAOAParams.ofOne γ β)‖ ^ 2 := by
        have hnn : 0 ≤ 3 - Real.pi ^ 2 / (n : ℝ) := by
          have : Real.pi ^ 2 / (n : ℝ) ≤ 1 := by
            rw [div_le_one hn_pos]; nlinarith only [hpi2_lt, hn40]
          linarith only [this]
        nlinarith only [hs1_opt, hnn, norm_nonneg (scaledAmplitude n (QAOAParams.ofOne γ β))]
      rw [scaledAmplitude_one, QAOAParams.ofOne_beta, QAOAParams.ofOne_gamma] at hsq
      exact hsq.trans_eq hnorm
    have hcos_γ_sub : Real.cos (γ - (n : ℝ) * β) =
        -Real.cos ((n : ℝ) * β + 2 * β) := by
      rw [hγ_eq, show Real.pi - 2 * β - (n : ℝ) * β = Real.pi - ((n : ℝ) * β + 2 * β) by ring,
        Real.cos_pi_sub]
    have hcos_diff : |Real.cos ((n : ℝ) * β + 2 * β) - Real.cos ((n : ℝ) * β)| ≤ 2 * β := by
      have := Real.abs_cos_sub_cos_le ((n : ℝ) * β + 2 * β) ((n : ℝ) * β)
      simpa [abs_of_nonneg (show 0 ≤ 2 * β by linarith only [hdomβ.1])] using this
    have h1sub : 1 - Real.cos γ ≤ 2 := by linarith only [Real.neg_one_le_cos γ]
    have h1sub_nn : 0 ≤ 1 - Real.cos γ := by linarith only [Real.cos_le_one γ]
    have hc2n : Real.cos β ^ (2 * n) ≤ 1 := pow_le_one₀ hcos_nn (Real.cos_le_one β)
    have hc2n_nn : 0 ≤ Real.cos β ^ (2 * n) := pow_nonneg hcos_nn (2 * n)
    have hpi_n : Real.pi ^ 2 / (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]; nlinarith only [hpi2_lt, hn40]
    have h2β : 2 * β ≤ 27 / 100 := by
      have h108 : 10.8 / (n : ℝ) ≤ 27 / 100 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 100)]; linarith only [hn40]
      have h2m : 2 * (5.4 / (n : ℝ)) = 10.8 / (n : ℝ) := by ring
      linarith only [hβ_small54, h108, h2m]
    rw [hcos_γ_sub] at hF
    have hclose : -Real.cos ((n : ℝ) * β + 2 * β) ≤ -Real.cos ((n : ℝ) * β) + 2 * β := by
      linarith only [(abs_le.mp hcos_diff).1]
    have hcn_nn : 0 ≤ Real.cos β ^ n := pow_nonneg hcos_nn n
    have hF2 : (3 - Real.pi ^ 2 / (n : ℝ)) ^ 2 ≤
        5 + 4 * Real.cos β ^ n * (-Real.cos ((n : ℝ) * β)) + 2 * Real.cos β ^ n * (2 * β) := by
      have hterm1 : 2 * Real.cos β ^ n *
          (-Real.cos ((n : ℝ) * β + 2 * β) - Real.cos ((n : ℝ) * β)) ≤
          4 * Real.cos β ^ n * (-Real.cos ((n : ℝ) * β)) + 2 * Real.cos β ^ n * (2 * β) := by
        nlinarith only [hcn_nn, hclose]
      have hterm2 : 2 * Real.cos β ^ (2 * n) * (1 - Real.cos γ) ≤ 4 := by
        nlinarith only [hc2n, hc2n_nn, h1sub, h1sub_nn]
      linarith only [hF, hterm1, hterm2]
    have hF3 : (11 / 4 : ℝ) ^ 2 ≤
      5 + 4 * Real.cos β ^ n * (-Real.cos ((n : ℝ) * β)) + 2 * (27 / 100) := by
      have hsq_lb : (11 / 4 : ℝ) ^ 2 ≤ (3 - Real.pi ^ 2 / (n : ℝ)) ^ 2 := by
        nlinarith only [hpi_n]
      have hβ_term : 2 * Real.cos β ^ n * (2 * β) ≤ 2 * (27 / 100) := by
        nlinarith only [hcn_nn, hcn_le, h2β, hdomβ.1]
      linarith only [hF2, hsq_lb, hβ_term]
    have hprod_ge : 1 / 2 ≤ -Real.cos ((n : ℝ) * β) * Real.cos β ^ n := by
      linarith only [hF3]
    have hcn_pos : 0 < Real.cos β ^ n := by
      rcases lt_or_eq_of_le hcn_nn with h | h
      · exact h
      · exfalso; rw [← h, mul_zero] at hprod_ge; linarith only [hprod_ge]
    nlinarith only [hprod_ge, hcn_pos, hcn_le]
  refine ⟨hcn_ge, hβ_ub, ?_⟩
  rw [abs_le]
  have hnb_pos : 0 ≤ (n : ℝ) * β := mul_nonneg hn_pos.le hdomβ.1
  have hnb_lt2pi : (n : ℝ) * β < 2 * Real.pi := by linarith only [hβ_ub, Real.pi_gt_three]
  have h23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  constructor
  · by_contra hlt; push Not at hlt
    have hnb_lt : (n : ℝ) * β < 2 * Real.pi / 3 := by linarith only [hlt]
    have hstrict : Real.cos (2 * Real.pi / 3) < Real.cos ((n : ℝ) * β) :=
      Real.strictAntiOn_cos ⟨hnb_pos, by linarith only [hnb_lt, Real.pi_pos]⟩
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩ hnb_lt
    linarith only [h23, hstrict, hcos_nb_le]
  · by_contra hgt; push Not at hgt
    have hnb_gt : 4 * Real.pi / 3 < (n : ℝ) * β := by linarith only [hgt]
    have hsym : Real.cos ((n : ℝ) * β) = Real.cos (2 * Real.pi - (n : ℝ) * β) := by
      rw [Real.cos_two_pi_sub]
    have hstrict : Real.cos (2 * Real.pi / 3) < Real.cos (2 * Real.pi - (n : ℝ) * β) :=
      Real.strictAntiOn_cos ⟨by linarith only [hnb_lt2pi], by linarith only [hnb_gt, Real.pi_pos]⟩
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
        (by linarith only [hnb_gt])
    linarith only [h23, hstrict, hsym, hcos_nb_le]

/-- Uniform $O(n^{-3})$ asymptotic expansions (eqs. `\eqref{beta}` and `\eqref{gamma}`,
`main.tex:157-163`) for every $p = 1$ primary-branch global maximizer ($\beta < \pi/2$). -/
theorem asymptotics_one_primary :
    ∃ C : ℝ, ∀ n : ℕ, 40 ≤ n → ∀ (t : Fin n → Bool) (γ β : ℝ),
      IsOptimalParams t (QAOAParams.ofOne γ β) → β < Real.pi / 2 →
        |β - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)| ≤ C / (n : ℝ) ^ 3 ∧
        |γ - (Real.pi - 2 * Real.pi / (n : ℝ) + 8 * Real.pi / (n : ℝ) ^ 2)| ≤
          2 * C / (n : ℝ) ^ 3 := by
  refine ⟨5000, fun n hn t γ β hopt hβ_half ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hdomβ := hopt.1.2 0
  simp only [QAOAParams.ofOne_beta] at hdomβ
  obtain ⟨hbeq, hbr⟩ := beta_eq_and_gamma_of_isOptimal_one hn1 hopt
  have hγ_eq : γ = Real.pi - 2 * β := by
    rcases hbr with ⟨_, h⟩ | ⟨hgt, _⟩
    · exact h
    · linarith
  obtain ⟨hcn_ge, hβ_ub, hx_abs⟩ := phase_bound_one_primary hn hopt hβ_half
  have hcos_nn : 0 ≤ Real.cos β :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hβ_half.le⟩
  have hcn_le : Real.cos β ^ n ≤ 1 := pow_le_one₀ hcos_nn (Real.cos_le_one β)
  have hβ_small : β ≤ 6 / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith only [hβ_ub])
  have h2β_ub : 2 * β ≤ 12 / (n : ℝ) := by
    linarith only [hβ_small, show 2 * (6 / (n : ℝ)) = 12 / (n : ℝ) by ring]
  set x := (n : ℝ) * β - Real.pi
  change |x| ≤ Real.pi / 3 at hx_abs
  -- Step 4: Use exact eq. `\eqref{beta_eq}` to get `|x| = O(1/n)` and then `|x + 4π/n| = O(1/n^2)`.
  have hsin_eq : Real.sin (x + 2 * β) = -(Real.cos β ^ n * Real.sin (2 * β)) := by
    have hshift : Real.sin (((n : ℝ) + 2) * β) = -Real.sin (x + 2 * β) := by
      rw [show ((n : ℝ) + 2) * β = (x + 2 * β) + Real.pi by dsimp [x]; ring, Real.sin_add_pi]
    linarith
  have h2β_le : 2 * β ≤ Real.pi / 6 := by
    have h12 : 12 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hn40]
    linarith only [h2β_ub, h12, Real.pi_gt_three]
  have hx2β_le : |x + 2 * β| ≤ Real.pi / 2 := by
    calc |x + 2 * β| ≤ |x| + |2 * β| := abs_add_le _ _
      _ ≤ Real.pi / 3 + 2 * β := by
          rw [abs_of_nonneg (show 0 ≤ 2 * β by linarith only [hdomβ.1])]; gcongr
      _ ≤ Real.pi / 2 := by linarith only [h2β_le]
  have hsin_x2β_ub : |Real.sin (x + 2 * β)| ≤ 12 / (n : ℝ) := by
    rw [hsin_eq, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hcos_nn n)]
    calc Real.cos β ^ n * |Real.sin (2 * β)|
        ≤ 1 * |2 * β| := mul_le_mul hcn_le (Real.abs_sin_le_abs) (abs_nonneg _) zero_le_one
      _ = 2 * β := by rw [one_mul, abs_of_nonneg (show 0 ≤ 2 * β by linarith only [hdomβ.1])]
      _ ≤ 12 / (n : ℝ) := h2β_ub
  have hx2β_O1 : |x + 2 * β| ≤ 24 / (n : ℝ) := by
    have hlb := Real.mul_abs_le_abs_sin hx2β_le
    have hpi_inv : (2 / Real.pi) * |x + 2 * β| ≤ 12 / (n : ℝ) := le_trans hlb hsin_x2β_ub
    have := mul_le_mul_of_nonneg_left hpi_inv (show 0 ≤ Real.pi / 2 by positivity)
    have hcancel : (Real.pi / 2) * ((2 / Real.pi) * |x + 2 * β|) = |x + 2 * β| := by
      field_simp
    rw [hcancel] at this
    calc |x + 2 * β| ≤ (Real.pi / 2) * (12 / (n : ℝ)) := this
      _ ≤ 2 * (12 / (n : ℝ)) := by gcongr; linarith only [hpi4]
      _ = 24 / (n : ℝ) := by ring
  have hx_O1 : |x| ≤ 36 / (n : ℝ) := by
    calc |x| = |(x + 2 * β) - 2 * β| := by ring_nf
      _ ≤ |x + 2 * β| + |2 * β| := abs_sub _ _
      _ ≤ 24 / (n : ℝ) + 12 / (n : ℝ) := by
          rw [abs_of_nonneg (show 0 ≤ 2 * β by linarith only [hdomβ.1])]
          linarith only [hx2β_O1, h2β_ub]
      _ = 36 / (n : ℝ) := by ring
  -- Refine to `|x + 4π/n| ≤ 5000 / n^2` via `|t - sin t| ≤ |t|^3 / 6`.
  have herr1 : |(x + 2 * β) - Real.sin (x + 2 * β)| ≤ 24 ^ 3 / (6 * (n : ℝ) ^ 3) := by
    calc |(x + 2 * β) - Real.sin (x + 2 * β)|
        ≤ |x + 2 * β| ^ 3 / 6 := Real.abs_sub_sin_le _
      _ ≤ (24 / (n : ℝ)) ^ 3 / 6 := by gcongr
      _ = 24 ^ 3 / (6 * (n : ℝ) ^ 3) := by ring
  have herr2 : |2 * β - Real.sin (2 * β)| ≤ 12 ^ 3 / (6 * (n : ℝ) ^ 3) := by
    calc |2 * β - Real.sin (2 * β)|
        ≤ |2 * β| ^ 3 / 6 := Real.abs_sub_sin_le _
      _ ≤ (12 / (n : ℝ)) ^ 3 / 6 := by
          rw [abs_of_nonneg (show 0 ≤ 2 * β by linarith only [hdomβ.1])]
          gcongr; linarith only [hdomβ.1]
      _ = 12 ^ 3 / (6 * (n : ℝ) ^ 3) := by ring
  have herr3 : |(1 - Real.cos β ^ n) * Real.sin (2 * β)| ≤ 96 / (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hcn_le])]
    calc (1 - Real.cos β ^ n) * |Real.sin (2 * β)|
        ≤ (Real.pi ^ 2 / (2 * (n : ℝ))) * |2 * β| :=
          mul_le_mul (by linarith only [hcn_ge]) Real.abs_sin_le_abs (abs_nonneg _) (by positivity)
      _ ≤ (16 / (2 * (n : ℝ))) * (12 / (n : ℝ)) := by
          rw [abs_of_nonneg (show 0 ≤ 2 * β by linarith only [hdomβ.1])]
          apply mul_le_mul _ h2β_ub (by linarith only [hdomβ.1]) (by positivity)
          gcongr; nlinarith only [hpi4, Real.pi_pos]
      _ = 96 / (n : ℝ) ^ 2 := by ring
  have h2β_eq : 2 * β - 2 * Real.pi / (n : ℝ) = 2 * x / (n : ℝ) := by
    dsimp [x]; field_simp
  have herr4 : |2 * β - 2 * Real.pi / (n : ℝ)| ≤ 72 / (n : ℝ) ^ 2 := by
    rw [h2β_eq, abs_div, abs_mul, abs_of_nonneg zero_le_two, abs_of_pos hn_pos]
    calc 2 * |x| / (n : ℝ) ≤ 2 * (36 / (n : ℝ)) / (n : ℝ) := by gcongr
      _ = 72 / (n : ℝ) ^ 2 := by ring
  have hdecomp : x + 4 * Real.pi / (n : ℝ) =
      ((x + 2 * β) - Real.sin (x + 2 * β)) +
        (2 * β - Real.sin (2 * β)) +
        (1 - Real.cos β ^ n) * Real.sin (2 * β) -
        2 * (2 * β - 2 * Real.pi / (n : ℝ)) := by
    rw [hsin_eq]; ring
  have hx_O2 : |x + 4 * Real.pi / (n : ℝ)| ≤ 5000 / (n : ℝ) ^ 2 := by
    rw [hdecomp]
    have htri : |((x + 2 * β) - Real.sin (x + 2 * β)) + (2 * β - Real.sin (2 * β)) +
        (1 - Real.cos β ^ n) * Real.sin (2 * β) - 2 * (2 * β - 2 * Real.pi / (n : ℝ))| ≤
        |(x + 2 * β) - Real.sin (x + 2 * β)| + |2 * β - Real.sin (2 * β)| +
          |(1 - Real.cos β ^ n) * Real.sin (2 * β)| + 2 * |2 * β - 2 * Real.pi / (n : ℝ)| := by
      have h1 := abs_sub (((x + 2 * β) - Real.sin (x + 2 * β)) + (2 * β - Real.sin (2 * β)) +
        (1 - Real.cos β ^ n) * Real.sin (2 * β)) (2 * (2 * β - 2 * Real.pi / (n : ℝ)))
      have h2 := abs_add_le (((x + 2 * β) - Real.sin (x + 2 * β)) + (2 * β - Real.sin (2 * β)))
        ((1 - Real.cos β ^ n) * Real.sin (2 * β))
      have h3 := abs_add_le ((x + 2 * β) - Real.sin (x + 2 * β)) (2 * β - Real.sin (2 * β))
      have h2a : |2 * (2 * β - 2 * Real.pi / (n : ℝ))| = 2 * |2 * β - 2 * Real.pi / (n : ℝ)| := by
        rw [abs_mul, abs_of_nonneg zero_le_two]
      rw [h2a] at h1
      linarith only [h1, h2, h3]
    have hn2_le_n3 : 6 * (n : ℝ) ^ 2 ≤ 6 * (n : ℝ) ^ 3 := by nlinarith only [hn40, hn_pos]
    have hc1 : 24 ^ 3 / (6 * (n : ℝ) ^ 3) ≤ 24 ^ 3 / (6 * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hn2_le_n3
    have hc2 : 12 ^ 3 / (6 * (n : ℝ) ^ 3) ≤ 12 ^ 3 / (6 * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hn2_le_n3
    calc |((x + 2 * β) - Real.sin (x + 2 * β)) + (2 * β - Real.sin (2 * β)) +
            (1 - Real.cos β ^ n) * Real.sin (2 * β) - 2 * (2 * β - 2 * Real.pi / (n : ℝ))|
        ≤ 24 ^ 3 / (6 * (n : ℝ) ^ 2) + 12 ^ 3 / (6 * (n : ℝ) ^ 2) + 96 / (n : ℝ) ^ 2 +
            2 * (72 / (n : ℝ) ^ 2) := by linarith only [htri, herr1, herr2, herr3, herr4, hc1, hc2]
      _ = 2832 / (n : ℝ) ^ 2 := by ring
      _ ≤ 5000 / (n : ℝ) ^ 2 := by gcongr; norm_num
  have hβ_err : |β - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)| ≤ 5000 / (n : ℝ) ^ 3 := by
    have hdiv : β - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2) =
        (x + 4 * Real.pi / (n : ℝ)) / (n : ℝ) := by
      dsimp [x]; field_simp; ring
    rw [hdiv, abs_div, abs_of_pos hn_pos]
    calc |x + 4 * Real.pi / (n : ℝ)| / (n : ℝ)
        ≤ (5000 / (n : ℝ) ^ 2) / (n : ℝ) := by gcongr
      _ = 5000 / (n : ℝ) ^ 3 := by ring
  refine ⟨hβ_err, ?_⟩
  rw [hγ_eq, show (Real.pi - 2 * β) - (Real.pi - 2 * Real.pi / (n : ℝ) +
    8 * Real.pi / (n : ℝ) ^ 2) =
      -2 * (β - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)) by ring,
    abs_mul, abs_neg, abs_of_nonneg zero_le_two]
  calc 2 * |β - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)|
      ≤ 2 * (5000 / (n : ℝ) ^ 3) := by gcongr
    _ = 2 * 5000 / (n : ℝ) ^ 3 := by ring

/-- Closed-form approximating curve $\tilde\beta_n = \frac{\pi}{n + 4}$ (`main.tex:165`). -/
noncomputable def betaApproxOne (n : ℕ) : ℝ := Real.pi / ((n : ℝ) + 4)

/-- Closed-form approximating curve $\tilde\gamma_n = \pi - 2\tilde\beta_n = \pi\frac{n+2}{n+4}$
(`main.tex:165`). -/
noncomputable def gammaApproxOne (n : ℕ) : ℝ := Real.pi * (((n : ℝ) + 2) / ((n : ℝ) + 4))

/-- Exact squared step distance of the closed-form approximating curves (`main.tex:177`):
$|\tilde\beta_{n+1} - \tilde\beta_n|^2 + |\tilde\gamma_{n+1} - \tilde\gamma_n|^2 =
\frac{5\pi^2}{(n+4)^2(n+5)^2}$. -/
theorem sqDist_approxOne (n : ℕ) :
    QAOAParams.sqDist (QAOAParams.ofOne (gammaApproxOne (n + 1)) (betaApproxOne (n + 1)))
      (QAOAParams.ofOne (gammaApproxOne n) (betaApproxOne n)) =
      5 * Real.pi ^ 2 / (((n : ℝ) + 4) ^ 2 * ((n : ℝ) + 5) ^ 2) := by
  rw [QAOAParams.sqDist_ofOne, betaApproxOne, betaApproxOne, gammaApproxOne, gammaApproxOne]
  have h4 : (n : ℝ) + 4 ≠ 0 := by positivity
  have h5 : ((n + 1 : ℕ) : ℝ) + 4 = (n : ℝ) + 5 := by push_cast; ring
  have h5' : (n : ℝ) + 5 ≠ 0 := by positivity
  rw [h5, show ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 by push_cast; ring]
  field_simp
  ring

/-- Helper: any optimal `QAOAParams 1` equals `QAOAParams.ofOne (θ.gamma 0) (θ.beta 0)`. -/
private lemma eq_ofOne (θ : QAOAParams 1) : θ = QAOAParams.ofOne (θ.gamma 0) (θ.beta 0) := by
  ext k <;> fin_cases k <;> simp

/-- Headline $p = 1$ Parameter Concentration Theorem (eq. (9), `main.tex:176-179`): for any family
of computational-basis target states `t n`, depth-$1$ QAOA optimal parameters concentrate at rate
$O(1/n^4)$ ($l = 4$). -/
theorem parameterConcentratesWith_one (t : (n : ℕ) → (Fin n → Bool)) :
    ParameterConcentratesWith (fun n ↦ optimalParamSet (p := 1) (t n)) 4 := by
  rcases asymptotics_one_primary with ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    have h40 := optimalParamSet_nonempty (p := 1) (t 40)
    rcases h40 with ⟨θ, hθ⟩
    rw [eq_ofOne θ] at hθ
    obtain ⟨_, hbr⟩ := beta_eq_and_gamma_of_isOptimal_one (by omega) hθ
    rcases hbr with ⟨hβ, _⟩ | ⟨hβ, _⟩
    · have h := (hC 40 le_rfl (t 40) _ _ hθ hβ).1
      have hpos : (0 : ℝ) < (40 : ℝ) ^ 3 := by positivity
      have := le_trans (abs_nonneg _) h
      exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    · have hrefl_dom : (QAOAParams.ofOne (θ.gamma 0) (θ.beta 0)).reflect.InDomain := by
        obtain ⟨_, hsinβ, hsinγ2⟩ := nondegenerate_of_isOptimal_one (by omega) hθ
        have hdomγ := hθ.1.1 0; have hdomβ := hθ.1.2 0
        simp only [QAOAParams.ofOne_gamma, QAOAParams.ofOne_beta] at hdomγ hdomβ
        refine QAOAParams.reflect_inDomain (fun k ↦ ?_) (fun k ↦ ?_)
        · fin_cases k
          simp only [QAOAParams.ofOne_gamma]
          exact ⟨lt_of_le_of_ne hdomγ.1 fun h ↦ hsinγ2 (by rw [← h]; simp), hdomγ.2⟩
        · fin_cases k
          simp only [QAOAParams.ofOne_beta]
          exact ⟨lt_of_le_of_ne hdomβ.1 fun h ↦ hsinβ (by rw [← h, Real.sin_zero]), hdomβ.2⟩
      have hrefl_opt : IsOptimalParams (t 40)
          (QAOAParams.ofOne (2 * Real.pi - θ.gamma 0) (Real.pi - θ.beta 0)) := by
        rw [isOptimalParams_iff_max_overlap]
        have hrefl_eq : (QAOAParams.ofOne (θ.gamma 0) (θ.beta 0)).reflect =
            QAOAParams.ofOne (2 * Real.pi - θ.gamma 0) (Real.pi - θ.beta 0) := by
          ext k <;> simp
        rw [hrefl_eq] at hrefl_dom
        refine ⟨hrefl_dom, fun θ' hθ' ↦ ?_⟩
        rw [qaoaOverlap_ofOne, F1_reflect, ← qaoaOverlap_ofOne]
        exact qaoaOverlap_le_of_isOptimalParams hθ θ'
      have h := (hC 40 le_rfl (t 40) _ _ hrefl_opt (by linarith)).1
      have hpos : (0 : ℝ) < (40 : ℝ) ^ 3 := by positivity
      have := le_trans (abs_nonneg _) h
      exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  refine ⟨by norm_num, 5 * (25 + 2 * C) ^ 2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 40] with n hn
  refine ⟨optimalParamSet_nonempty (t n), fun θ hθ ↦ ?_⟩
  have h1 : 1 ≤ n := by omega
  have h1' : 1 ≤ n + 1 := by omega
  have hn40' : 40 ≤ n + 1 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Obtain a primary-branch optimal parameter vector at size `n + 1` (using reflection if needed).
  have hprim_succ : ∃ θp ∈ optimalParamSet (p := 1) (t (n + 1)), θp.beta 0 < Real.pi / 2 := by
    rcases optimalParamSet_nonempty (p := 1) (t (n + 1)) with ⟨q, hq⟩
    rw [eq_ofOne q] at hq
    obtain ⟨_, hbr⟩ := beta_eq_and_gamma_of_isOptimal_one h1' hq
    rcases hbr with ⟨hβ, _⟩ | ⟨hβ, _⟩
    · exact ⟨QAOAParams.ofOne (q.gamma 0) (q.beta 0), hq, by simpa using hβ⟩
    · obtain ⟨_, hsinβ, hsinγ2⟩ := nondegenerate_of_isOptimal_one h1' hq
      have hdomγ := hq.1.1 0; have hdomβ := hq.1.2 0
      simp only [QAOAParams.ofOne_gamma, QAOAParams.ofOne_beta] at hdomγ hdomβ
      let qr := QAOAParams.ofOne (2 * Real.pi - q.gamma 0) (Real.pi - q.beta 0)
      have hqr_opt : IsOptimalParams (t (n + 1)) qr := by
        rw [isOptimalParams_iff_max_overlap]
        refine ⟨⟨fun k ↦ by
            fin_cases k
            simp only [qr, QAOAParams.ofOne_gamma]
            have hγpos : 0 < q.gamma 0 :=
              lt_of_le_of_ne hdomγ.1 fun h ↦ hsinγ2 (by rw [← h]; simp)
            exact ⟨by linarith, by linarith⟩,
          fun k ↦ by
            fin_cases k
            simp only [qr, QAOAParams.ofOne_beta]
            have hβpos : 0 < q.beta 0 :=
              lt_of_le_of_ne hdomβ.1 fun h ↦ hsinβ (by rw [← h, Real.sin_zero])
            exact ⟨by linarith, by linarith⟩⟩, fun θ' _ ↦ ?_⟩
        dsimp [qr]; rw [qaoaOverlap_ofOne, F1_reflect, ← qaoaOverlap_ofOne]
        exact qaoaOverlap_le_of_isOptimalParams hq θ'
      exact ⟨qr, hqr_opt, by simp only [qr, QAOAParams.ofOne_beta]; linarith⟩
  rcases hprim_succ with ⟨θp, hθp, hθp_lt⟩
  -- Helper bound between any two primary-branch optimal points at sizes `n` and `n + 1`.
  have hstep_prim : ∀ (γ₁ β₁ γ₂ β₂ : ℝ),
      IsOptimalParams (t n) (QAOAParams.ofOne γ₁ β₁) → β₁ < Real.pi / 2 →
      IsOptimalParams (t (n + 1)) (QAOAParams.ofOne γ₂ β₂) → β₂ < Real.pi / 2 →
      QAOAParams.sqDist (QAOAParams.ofOne γ₂ β₂) (QAOAParams.ofOne γ₁ β₁) ≤
        5 * (25 + 2 * C) ^ 2 / (n : ℝ) ^ (4 : ℝ) := by
    intro γ₁ β₁ γ₂ β₂ ho1 hb1 ho2 hb2
    obtain ⟨hβ1, hγ1⟩ := hC n hn (t n) γ₁ β₁ ho1 hb1
    obtain ⟨hβ2, hγ2⟩ := hC (n + 1) hn40' (t (n + 1)) γ₂ β₂ ho2 hb2
    have hn1_ge : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hdiff_lead : |(Real.pi / ((n + 1 : ℕ) : ℝ) - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2) -
        (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)| ≤ 25 / (n : ℝ) ^ 2 := by
      have h1 : |Real.pi / ((n + 1 : ℕ) : ℝ) - Real.pi / (n : ℝ)| ≤ 4 / (n : ℝ) ^ 2 := by
        have heq : Real.pi / ((n + 1 : ℕ) : ℝ) - Real.pi / (n : ℝ) =
            -Real.pi / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        rw [heq, abs_div, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (by positivity)]
        calc Real.pi / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))
            ≤ 4 / ((n : ℝ) * (n : ℝ)) := by
              gcongr
              exact Real.pi_lt_four.le
          _ = 4 / (n : ℝ) ^ 2 := by ring
      have h2 : |4 * Real.pi / (n : ℝ) ^ 2 - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2| ≤
          21 / (n : ℝ) ^ 2 := by
        have hpos : 0 ≤ 4 * Real.pi / (n : ℝ) ^ 2 - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2 := by
          have : 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * Real.pi / (n : ℝ) ^ 2 := by gcongr
          linarith
        rw [abs_of_nonneg hpos]
        have : 0 ≤ 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have : 4 * Real.pi ≤ 21 := by linarith [Real.pi_lt_four]
        calc 4 * Real.pi / (n : ℝ) ^ 2 - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2
            ≤ 4 * Real.pi / (n : ℝ) ^ 2 := by linarith
          _ ≤ 21 / (n : ℝ) ^ 2 := by gcongr
      calc |(Real.pi / ((n + 1 : ℕ) : ℝ) - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2) -
              (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)|
          = |(Real.pi / ((n + 1 : ℕ) : ℝ) - Real.pi / (n : ℝ)) +
              (4 * Real.pi / (n : ℝ) ^ 2 - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2)| := by ring_nf
        _ ≤ |Real.pi / ((n + 1 : ℕ) : ℝ) - Real.pi / (n : ℝ)| +
              |4 * Real.pi / (n : ℝ) ^ 2 - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2| := abs_add_le _ _
        _ ≤ 4 / (n : ℝ) ^ 2 + 21 / (n : ℝ) ^ 2 := add_le_add h1 h2
        _ = 25 / (n : ℝ) ^ 2 := by ring
    have hβ_diff : |β₂ - β₁| ≤ (25 + 2 * C) / (n : ℝ) ^ 2 := by
      set A := Real.pi / ((n + 1 : ℕ) : ℝ) - 4 * Real.pi / ((n + 1 : ℕ) : ℝ) ^ 2
      set B := Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2
      have htri : |β₂ - β₁| ≤ |β₂ - A| + |A - B| + |β₁ - B| := by
        calc |β₂ - β₁|
            ≤ |β₂ - A| + |A - β₁| := abs_sub_le _ _ _
          _ ≤ |β₂ - A| + (|A - B| + |B - β₁|) := by gcongr; exact abs_sub_le _ _ _
          _ = |β₂ - A| + |A - B| + |β₁ - B| := by rw [abs_sub_comm B β₁]; ring
      have hn2_le_n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
        have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith
      have hc_le' : C / (n : ℝ) ^ 3 ≤ C / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hC0 (by positivity) hn2_le_n3
      have hc_le : C / ((n + 1 : ℕ) : ℝ) ^ 3 ≤ C / (n : ℝ) ^ 2 :=
        le_trans (by gcongr) hc_le'
      linarith [show (25 + 2 * C) / (n : ℝ) ^ 2 =
        C / (n : ℝ) ^ 2 + 25 / (n : ℝ) ^ 2 + C / (n : ℝ) ^ 2 by ring]
    have hγ1_eq : γ₁ = Real.pi - 2 * β₁ := by
      rcases (beta_eq_and_gamma_of_isOptimal_one h1 ho1).2 with ⟨_, h⟩ | ⟨hgt, _⟩
      · exact h
      · linarith
    have hγ2_eq : γ₂ = Real.pi - 2 * β₂ := by
      rcases (beta_eq_and_gamma_of_isOptimal_one h1' ho2).2 with ⟨_, h⟩ | ⟨hgt, _⟩
      · exact h
      · linarith
    rw [QAOAParams.sqDist_ofOne, hγ1_eq, hγ2_eq,
      show (Real.pi - 2 * β₂) - (Real.pi - 2 * β₁) = -2 * (β₂ - β₁) by ring]
    have hsq : (β₂ - β₁) ^ 2 + (-2 * (β₂ - β₁)) ^ 2 = 5 * |β₂ - β₁| ^ 2 := by
      rw [sq_abs]; ring
    rw [hsq]
    have hrpow : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 4 := by norm_cast
    rw [hrpow]
    calc 5 * |β₂ - β₁| ^ 2
        ≤ 5 * ((25 + 2 * C) / (n : ℝ) ^ 2) ^ 2 := by gcongr
      _ = 5 * (25 + 2 * C) ^ 2 / (n : ℝ) ^ 4 := by ring
  -- Now dispatch on whether `θ` lies on the primary branch or the symmetric reflected branch.
  rw [eq_ofOne θ] at hθ ⊢
  rw [eq_ofOne θp] at hθp
  obtain ⟨_, hbr⟩ := beta_eq_and_gamma_of_isOptimal_one h1 hθ
  rcases hbr with ⟨hβ_lt, _⟩ | ⟨hβ_gt, _⟩
  · exact ⟨QAOAParams.ofOne (θp.gamma 0) (θp.beta 0), hθp,
      hstep_prim _ _ _ _ hθ hβ_lt hθp hθp_lt⟩
  · -- Reflect both `θ` and `θp` into the symmetric branch.
    obtain ⟨_, hsinβ, hsinγ2⟩ := nondegenerate_of_isOptimal_one h1 hθ
    obtain ⟨_, hsinβp, hsinγ2p⟩ := nondegenerate_of_isOptimal_one h1' hθp
    have hdomγ := hθ.1.1 0; have hdomβ := hθ.1.2 0
    have hdomγp := hθp.1.1 0; have hdomβp := hθp.1.2 0
    simp only [QAOAParams.ofOne_gamma, QAOAParams.ofOne_beta] at hdomγ hdomβ hdomγp hdomβp
    let θr := (QAOAParams.ofOne (θ.gamma 0) (θ.beta 0)).reflect
    let θpr := (QAOAParams.ofOne (θp.gamma 0) (θp.beta 0)).reflect
    have hθr_opt : IsOptimalParams (t n)
        (QAOAParams.ofOne (2 * Real.pi - θ.gamma 0) (Real.pi - θ.beta 0)) := by
      rw [isOptimalParams_iff_max_overlap]
      refine ⟨⟨fun k ↦ by
          fin_cases k
          simp only [QAOAParams.ofOne_gamma]
          have hγpos : 0 < θ.gamma 0 :=
            lt_of_le_of_ne hdomγ.1 fun h ↦ hsinγ2 (by rw [← h]; simp)
          exact ⟨by linarith, by linarith⟩,
        fun k ↦ by
          fin_cases k
          simp only [QAOAParams.ofOne_beta]
          have hβpos : 0 < θ.beta 0 :=
            lt_of_le_of_ne hdomβ.1 fun h ↦ hsinβ (by rw [← h, Real.sin_zero])
          exact ⟨by linarith, by linarith⟩⟩, fun θ' _ ↦ ?_⟩
      rw [qaoaOverlap_ofOne, F1_reflect, ← qaoaOverlap_ofOne]
      exact qaoaOverlap_le_of_isOptimalParams hθ θ'
    have hθpr_opt : IsOptimalParams (t (n + 1)) θpr := by
      rw [isOptimalParams_iff_max_overlap]
      refine ⟨QAOAParams.reflect_inDomain (fun k ↦ by
          fin_cases k
          simp only [QAOAParams.ofOne_gamma]
          exact ⟨lt_of_le_of_ne hdomγp.1 fun h ↦ hsinγ2p (by rw [← h]; simp), hdomγp.2⟩)
        (fun k ↦ by
          fin_cases k
          simp only [QAOAParams.ofOne_beta]
          exact ⟨lt_of_le_of_ne hdomβp.1 fun h ↦ hsinβp (by rw [← h, Real.sin_zero]), hdomβp.2⟩),
        fun θ' _ ↦ ?_⟩
      dsimp [θpr]; rw [qaoaOverlap_reflect]
      exact qaoaOverlap_le_of_isOptimalParams hθp θ'
    refine ⟨θpr, hθpr_opt, ?_⟩
    have hdist : QAOAParams.sqDist θpr (QAOAParams.ofOne (θ.gamma 0) (θ.beta 0)) =
        QAOAParams.sqDist (QAOAParams.ofOne (θp.gamma 0) (θp.beta 0))
          (QAOAParams.ofOne (2 * Real.pi - θ.gamma 0) (Real.pi - θ.beta 0)) := by
      have h1r : QAOAParams.ofOne (2 * Real.pi - θ.gamma 0) (Real.pi - θ.beta 0) = θr := by
        ext k <;> simp [θr]
      rw [h1r, ← QAOAParams.sqDist_reflect (QAOAParams.ofOne (θp.gamma 0) (θp.beta 0)) θr,
        QAOAParams.reflect_reflect]
    rw [hdist]
    exact hstep_prim _ _ _ _ hθr_opt (by linarith) hθp hθp_lt

/-- Definition 1 (`Parameter Concentration`) holds for depth $p = 1$ variational state
preparation (`main.tex:179`). -/
theorem parameterConcentrates_one (t : (n : ℕ) → (Fin n → Bool)) :
    ParameterConcentrates (fun n ↦ optimalParamSet (p := 1) (t n)) :=
  ⟨4, parameterConcentratesWith_one t⟩

end Papers.arxiv_2103_11976
