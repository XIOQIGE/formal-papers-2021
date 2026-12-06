module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Dolera, Stefano Favaro, "A
   compound Poisson perspective of Ewens-Pitman sampling model", arXiv:2111.02731,
   https://arxiv.org/abs/2111.02731. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2111_02731.SibuyaFourier

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Uniform Sibuya Local Limit Theorem and Total-Variation Approximation (`arXiv:2111.02731v1`)

This module formalizes the local limit theorem for generalized factorial coefficients and the
total-variation approximation Eq. (24) in Dolera and Favaro (`arXiv:2111.02731v1`, Section 2,
proof of Theorem 4 (i)):

1. **Uniform Sibuya local limit theorem (`tendsto_sibuya_llt_uniform`)**:
   as $k \to \infty$, uniformly over all $n \in \mathbb{N}$,
   $$k^{1/\alpha} \frac{k!}{n!}\,\mathscr{C}(n, k; \alpha) -
     f_\alpha\!\left(\frac{n}{k^{1/\alpha}}\right) \longrightarrow 0.$$
2. **Total-variation approximation (`tendsto_tvDist_nbBlockCount_shifted_poisson`, Eq. (24))**:
   for $\alpha \in (0, 1)$ and $t > 0$,
   $$d_{\mathrm{TV}}\!\left(K(\alpha, t n^\alpha, n),\, 1 + P_{t n^\alpha}\right)
     \longrightarrow 0 \qquad (n \to \infty).$$
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Nat Real

namespace Papers.arxiv_2111_02731

public section

/-! ### 1. Polar Identity, Global Exponential Contraction, and Uniform Sibuya LLT -/

private lemma cos_rpow_le_cos_mul {α ψ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hψ0 : 0 ≤ ψ) (hψ1 : ψ < π / 2) :
    (Real.cos ψ) ^ α ≤ Real.cos (α * ψ) := by
  have hcos_pos : ∀ x ∈ Set.Ico (0 : ℝ) (π / 2), 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
  let g : ℝ → ℝ := fun x ↦ Real.cos (α * x) * (Real.cos x) ^ (-α)
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) (π / 2),
      HasDerivAt g (α * (Real.cos x) ^ (-α - 1) * Real.sin ((1 - α) * x)) x := by
    intro x hx
    have hcx : Real.cos x ≠ 0 := (hcos_pos x hx).ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.cos (α * y)) (-Real.sin (α * x) * α) x := by
      simpa [Function.comp_def, mul_one] using
        (Real.hasDerivAt_cos (α * x)).comp x ((hasDerivAt_id x).const_mul α)
    have h2 : HasDerivAt (fun y : ℝ ↦ (Real.cos y) ^ (-α))
        (-α * (Real.cos x) ^ (-α - 1) * (-Real.sin x)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hcx)).comp x (Real.hasDerivAt_cos x)
    have hprod := h1.mul h2
    convert hprod using 1
    have hpow : (Real.cos x) ^ (-α) = Real.cos x * (Real.cos x) ^ (-α - 1) := by
      have hpos := hcos_pos x hx
      conv_lhs => rw [show (-α : ℝ) = 1 + (-α - 1) by ring]
      rw [Real.rpow_add hpos, Real.rpow_one]
    have hsin : Real.sin ((1 - α) * x) =
        Real.sin x * Real.cos (α * x) - Real.cos x * Real.sin (α * x) := by
      rw [show (1 - α) * x = x - α * x by ring, Real.sin_sub]
    rw [hpow, hsin]
    ring
  have hmono : MonotoneOn g (Set.Ico 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 (π / 2)) ?_ ?_ ?_
    · refine ContinuousOn.mul (by fun_prop) ?_
      intro x hx
      exact ((Real.continuousAt_rpow_const (Real.cos x) (-α)
        (Or.inl (hcos_pos x hx).ne')).comp Real.continuous_cos.continuousAt).continuousWithinAt
    · intro x hx
      have hx' := interior_Ico.subset hx
      exact (hderiv x ⟨hx'.1.le, hx'.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_Ico.subset hx
      rw [(hderiv x ⟨hx'.1.le, hx'.2⟩).deriv]
      have hsin_nn : 0 ≤ Real.sin ((1 - α) * x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hx'.1])
          (by nlinarith [hx'.2, Real.pi_pos])
      exact mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg (hcos_pos x ⟨hx'.1.le, hx'.2⟩).le _))
        hsin_nn
  have hg0 : g 0 ≤ g ψ := hmono ⟨le_rfl, by positivity⟩ ⟨hψ0, hψ1⟩ hψ0
  simp only [g, mul_zero, Real.cos_zero, Real.one_rpow, mul_one] at hg0
  have hcos_ψ : 0 < Real.cos ψ := hcos_pos ψ ⟨hψ0, hψ1⟩
  have hmul := mul_le_mul_of_nonneg_right hg0 (Real.rpow_nonneg hcos_ψ.le α)
  rw [one_mul, mul_assoc, ← Real.rpow_add hcos_ψ, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  exact hmul

private lemma one_sub_exp_mul_I_polar {ξ : ℝ} (hξ_ne : ξ ≠ 0) (_hξ_le : |ξ| ≤ π) :
    1 - Complex.exp (ξ * Complex.I) =
      ((2 * Real.sin (|ξ| / 2) : ℝ) : ℂ) *
        Complex.exp (((-Real.sign ξ * ((π - |ξ|) / 2) : ℝ) : ℂ) * Complex.I) := by
  have hsin_eq : Real.cos ((π - |ξ|) / 2) = Real.sin (|ξ| / 2) := by
    rw [show (π - |ξ|) / 2 = π / 2 - |ξ| / 2 by ring, Real.cos_pi_div_two_sub]
  have hcos_eq : Real.sin ((π - |ξ|) / 2) = Real.cos (|ξ| / 2) := by
    rw [show (π - |ξ|) / 2 = π / 2 - |ξ| / 2 by ring, Real.sin_pi_div_two_sub]
  have hsign_abs : Real.sign ξ * |ξ| = ξ := by
    rcases lt_trichotomy ξ 0 with h | h | h
    · simp [Real.sign_of_neg h, abs_of_neg h]
    · exact absurd h hξ_ne
    · simp [Real.sign_of_pos h, abs_of_pos h]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
    rw [neg_mul, Real.cos_neg]
    have hcos_sign : Real.cos (Real.sign ξ * ((π - |ξ|) / 2)) = Real.sin (|ξ| / 2) := by
      rcases lt_trichotomy ξ 0 with h | h | h
      · simp [Real.sign_of_neg h, Real.cos_neg, hsin_eq]
      · exact absurd h hξ_ne
      · simp [Real.sign_of_pos h, hsin_eq]
    rw [hcos_sign]
    have : Real.cos ξ = 1 - 2 * (Real.sin (|ξ| / 2)) ^ 2 := by
      rw [← Real.cos_abs ξ]
      have := Real.cos_two_mul (|ξ| / 2)
      rw [show 2 * (|ξ| / 2) = |ξ| by ring, Real.cos_sq'] at this
      linarith
    linarith
  · simp only [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul,
      add_zero]
    rw [neg_mul, Real.sin_neg]
    have hsin_sign : Real.sin (Real.sign ξ * ((π - |ξ|) / 2)) =
        Real.sign ξ * Real.cos (|ξ| / 2) := by
      rcases lt_trichotomy ξ 0 with h | h | h
      · simp [Real.sign_of_neg h, Real.sin_neg, hcos_eq]
      · exact absurd h hξ_ne
      · simp [Real.sign_of_pos h, hcos_eq]
    rw [hsin_sign]
    have hsin2 : Real.sin ξ = Real.sign ξ * (2 * Real.sin (|ξ| / 2) * Real.cos (|ξ| / 2)) := by
      calc
        Real.sin ξ = Real.sin (Real.sign ξ * |ξ|) := by rw [hsign_abs]
        _ = Real.sign ξ * Real.sin |ξ| := by
            rcases lt_trichotomy ξ 0 with h | h | h
            · simp [Real.sign_of_neg h, Real.sin_neg]
            · exact absurd h hξ_ne
            · simp [Real.sign_of_pos h]
        _ = Real.sign ξ * (2 * Real.sin (|ξ| / 2) * Real.cos (|ξ| / 2)) := by
            have := Real.sin_two_mul (|ξ| / 2)
            rw [show 2 * (|ξ| / 2) = |ξ| by ring] at this
            rw [this]
    rw [hsin2]
    ring

private lemma one_sub_exp_mul_I_cpow {α ξ : ℝ} (hξ_ne : ξ ≠ 0) (hξ_le : |ξ| ≤ π) :
    (1 - Complex.exp (ξ * Complex.I)) ^ (α : ℂ) =
      (((2 * Real.sin (|ξ| / 2)) ^ α : ℝ) : ℂ) *
        Complex.exp (((α * (-Real.sign ξ * ((π - |ξ|) / 2)) : ℝ) : ℂ) * Complex.I) := by
  rw [one_sub_exp_mul_I_polar hξ_ne hξ_le]
  let R : ℝ := 2 * Real.sin (|ξ| / 2)
  let θ : ℝ := -Real.sign ξ * ((π - |ξ|) / 2)
  have hR_pos : 0 < R := by
    have hsin_pos : 0 < Real.sin (|ξ| / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    positivity
  have hθ_abs : |θ| < π / 2 := by
    have hsign_abs : |Real.sign ξ| ≤ 1 := by
      rcases lt_trichotomy ξ 0 with h | h | h
      · simp [Real.sign_of_neg h]
      · exact absurd h hξ_ne
      · simp [Real.sign_of_pos h]
    have hψ_nn : 0 ≤ (π - |ξ|) / 2 := by linarith
    have hψ_lt : (π - |ξ|) / 2 < π / 2 := by
      have : 0 < |ξ| := abs_pos.mpr hξ_ne
      linarith
    calc
      |θ| = |-Real.sign ξ| * |(π - |ξ|) / 2| := abs_mul _ _
      _ ≤ 1 * ((π - |ξ|) / 2) := by
          rw [abs_neg, abs_of_nonneg hψ_nn]
          exact mul_le_mul_of_nonneg_right hsign_abs hψ_nn
      _ < π / 2 := by linarith
  have hw_eq : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR_pos]
  have hw_ne : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne') (Complex.exp_ne_zero _)
  have him : -π < ((Real.log R : ℂ) + (θ : ℂ) * Complex.I).im ∧
      ((Real.log R : ℂ) + (θ : ℂ) * Complex.I).im ≤ π := by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero]
    have h1 := (abs_lt.mp hθ_abs).1
    have h2 := (abs_lt.mp hθ_abs).2
    constructor <;> linarith [Real.pi_pos]
  have hlog : Complex.log ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (Real.log R : ℂ) + (θ : ℂ) * Complex.I := by
    rw [hw_eq]
    exact Complex.log_exp him.1 him.2
  rw [Complex.cpow_def_of_ne_zero hw_ne, hlog, add_mul, Complex.exp_add]
  have hre_pow : Complex.exp ((Real.log R : ℂ) * (α : ℂ)) = ((R ^ α : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hR_pos]
    push_cast
    rfl
  rw [hre_pow]
  congr 2
  dsimp only [θ]
  push_cast
  ring

private noncomputable def sibuyaDecayConst (α : ℝ) : ℝ :=
  (2 - (2 : ℝ) ^ α) * Real.cos (α * π / 2) * (2 / π) ^ α

private lemma sibuyaDecayConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < sibuyaDecayConst α := by
  have h1 : (2 : ℝ) ^ α < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα1
  have h2 : 0 < Real.cos (α * π / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have h3 : 0 < (2 / π) ^ α := Real.rpow_pos_of_pos (by positivity) α
  exact mul_pos (mul_pos (sub_pos.mpr h1) h2) h3

private lemma norm_one_sub_cpow_le_exp {α ξ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hξ_le : |ξ| ≤ π) :
    ‖1 - (1 - Complex.exp (ξ * Complex.I)) ^ (α : ℂ)‖ ≤
      Real.exp (-(sibuyaDecayConst α / 2) * |ξ| ^ α) := by
  by_cases hξ_ne : ξ = 0
  · subst hξ_ne
    simp [Real.zero_rpow hα0.ne', Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα0.ne')]
  have hpolar := one_sub_exp_mul_I_cpow (α := α) hξ_ne hξ_le
  rw [hpolar]
  let A : ℝ := (2 * Real.sin (|ξ| / 2)) ^ α
  let phi : ℝ := α * (-Real.sign ξ * ((π - |ξ|) / 2))
  have hsin_pos : 0 < Real.sin (|ξ| / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_ineq : (Real.cos ((π - |ξ|) / 2)) ^ α ≤ Real.cos (α * ((π - |ξ|) / 2)) :=
    cos_rpow_le_cos_mul hα0 hα1 (by linarith) (by have : 0 < |ξ| := abs_pos.mpr hξ_ne; linarith)
  have hcos_eq : Real.cos ((π - |ξ|) / 2) = Real.sin (|ξ| / 2) := by
    rw [show (π - |ξ|) / 2 = π / 2 - |ξ| / 2 by ring, Real.cos_pi_div_two_sub]
  have hcos_phi : Real.cos phi = Real.cos (α * ((π - |ξ|) / 2)) := by
    have hsign_pm : Real.sign ξ = 1 ∨ Real.sign ξ = -1 := by
      rcases lt_trichotomy ξ 0 with h | h | h
      · exact Or.inr (Real.sign_of_neg h)
      · exact absurd h hξ_ne
      · exact Or.inl (Real.sign_of_pos h)
    rcases hsign_pm with hs | hs <;> simp [phi, hs, Real.cos_neg]
  have hA_le : A ≤ (2 : ℝ) ^ α * Real.cos phi := by
    rw [hcos_phi]
    calc
      A = (2 : ℝ) ^ α * (Real.sin (|ξ| / 2)) ^ α := by
          dsimp only [A]
          exact Real.mul_rpow (by positivity) hsin_pos.le
      _ = (2 : ℝ) ^ α * (Real.cos ((π - |ξ|) / 2)) ^ α := by rw [hcos_eq]
      _ ≤ (2 : ℝ) ^ α * Real.cos (α * ((π - |ξ|) / 2)) :=
          mul_le_mul_of_nonneg_left hcos_ineq (by positivity)
  have hcos_lb : Real.cos (α * π / 2) ≤ Real.cos phi := by
    rw [hcos_phi]
    have h_upper : α * ((π - |ξ|) / 2) ≤ π := by
      have h1 : (π - |ξ|) / 2 ≤ π := by linarith [Real.pi_pos, abs_nonneg ξ]
      calc α * ((π - |ξ|) / 2) ≤ 1 * π :=
          mul_le_mul hα1.le h1 (by linarith) zero_le_one
        _ = π := one_mul π
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, h_upper⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      (by nlinarith [Real.pi_pos, abs_nonneg ξ])
  have hA_lb : (2 / π) ^ α * |ξ| ^ α ≤ A := by
    have hmul_sin : (2 / π) * (|ξ| / 2) ≤ Real.sin (|ξ| / 2) :=
      Real.mul_le_sin (by positivity) (by linarith)
    have hsin_lb : (2 / π) * |ξ| ≤ 2 * Real.sin (|ξ| / 2) := by linarith
    calc
      (2 / π) ^ α * |ξ| ^ α = ((2 / π) * |ξ|) ^ α :=
          (Real.mul_rpow (by positivity) (abs_nonneg ξ)).symm
      _ ≤ (2 * Real.sin (|ξ| / 2)) ^ α :=
          Real.rpow_le_rpow (by positivity) hsin_lb hα0.le
  have hnorm_sq : ‖1 - ((A : ℂ) * Complex.exp ((phi : ℂ) * Complex.I))‖ ^ 2 =
      1 - A * (2 * Real.cos phi - A) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul,
      sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, zero_sub]
    have hsc := Real.sin_sq_add_cos_sq phi
    calc
      (1 - A * Real.cos phi) * (1 - A * Real.cos phi) +
          -(A * Real.sin phi + 0) * -(A * Real.sin phi + 0)
        = 1 - 2 * A * Real.cos phi + A ^ 2 * (Real.sin phi ^ 2 + Real.cos phi ^ 2) := by ring
      _ = 1 - A * (2 * Real.cos phi - A) := by rw [hsc]; ring
  have hgap : (2 - (2 : ℝ) ^ α) * Real.cos (α * π / 2) ≤ 2 * Real.cos phi - A := by
    have h2a_pos : 0 < 2 - (2 : ℝ) ^ α := by
      have : (2 : ℝ) ^ α < 2 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα1
      linarith
    calc
      (2 - (2 : ℝ) ^ α) * Real.cos (α * π / 2)
        ≤ (2 - (2 : ℝ) ^ α) * Real.cos phi := mul_le_mul_of_nonneg_left hcos_lb h2a_pos.le
      _ = 2 * Real.cos phi - (2 : ℝ) ^ α * Real.cos phi := by ring
      _ ≤ 2 * Real.cos phi - A := sub_le_sub_left hA_le _
  have hnorm_sq_le :
      ‖1 - ((A : ℂ) * Complex.exp ((phi : ℂ) * Complex.I))‖ ^ 2 ≤
        Real.exp (-sibuyaDecayConst α * |ξ| ^ α) := by
    have hprod_lb : sibuyaDecayConst α * |ξ| ^ α ≤ A * (2 * Real.cos phi - A) := by
      have h1 : 0 ≤ (2 - (2 : ℝ) ^ α) * Real.cos (α * π / 2) := by
        have h2a : (2 : ℝ) ^ α < 2 := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα1
        have hcos0 : 0 < Real.cos (α * π / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        positivity
      calc
        sibuyaDecayConst α * |ξ| ^ α
          = ((2 - (2 : ℝ) ^ α) * Real.cos (α * π / 2)) * ((2 / π) ^ α * |ξ| ^ α) := by
              dsimp only [sibuyaDecayConst]; ring
        _ ≤ (2 * Real.cos phi - A) * A := mul_le_mul hgap hA_lb (by positivity) (by linarith)
        _ = A * (2 * Real.cos phi - A) := by ring
    calc
      ‖1 - ((A : ℂ) * Complex.exp ((phi : ℂ) * Complex.I))‖ ^ 2
        = 1 - A * (2 * Real.cos phi - A) := hnorm_sq
      _ ≤ 1 - sibuyaDecayConst α * |ξ| ^ α := by linarith
      _ ≤ Real.exp (-(sibuyaDecayConst α * |ξ| ^ α)) := by
          linarith [Real.add_one_le_exp (-(sibuyaDecayConst α * |ξ| ^ α))]
      _ = Real.exp (-sibuyaDecayConst α * |ξ| ^ α) := by ring_nf
  have hsqrt := Real.sqrt_le_sqrt hnorm_sq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow, ← Real.exp_mul] at hsqrt
  refine hsqrt.trans_eq ?_
  congr 1
  ring

private lemma norm_one_sub_cpow_pow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : |u| ≤ π * (k : ℝ) ^ (1 / α)) :
    ‖(1 - (1 - Complex.exp (((u / (k : ℝ) ^ (1 / α) : ℝ) : ℂ) * Complex.I)) ^ (α : ℂ)) ^ k‖ ≤
      Real.exp (-(sibuyaDecayConst α / 2) * |u| ^ α) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkr_pos : (0 : ℝ) < (k : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hk_pos _
  have hξ_le : |u / (k : ℝ) ^ (1 / α)| ≤ π := by
    rw [abs_div, abs_of_pos hkr_pos]
    exact (div_le_iff₀ hkr_pos).mpr hu
  have h1 := norm_one_sub_cpow_le_exp hα0 hα1 hξ_le
  rw [norm_pow]
  calc
    ‖1 - (1 - Complex.exp (((u / (k : ℝ) ^ (1 / α) : ℝ) : ℂ) * Complex.I)) ^ (α : ℂ)‖ ^ k
      ≤ (Real.exp (-(sibuyaDecayConst α / 2) * |u / (k : ℝ) ^ (1 / α)| ^ α)) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) h1 k
    _ = Real.exp ((k : ℝ) * (-(sibuyaDecayConst α / 2) * |u / (k : ℝ) ^ (1 / α)| ^ α)) := by
        rw [← Real.exp_nat_mul]
    _ = Real.exp (-(sibuyaDecayConst α / 2) * |u| ^ α) := by
        congr 1
        rw [abs_div, abs_of_pos hkr_pos, Real.div_rpow (abs_nonneg u) hkr_pos.le,
          ← Real.rpow_mul hk_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
        field_simp [hk_pos.ne']

private lemma stableSubCharExp_neg_eq {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : u ≠ 0) :
    -stableSubCharExp (2 * α) u =
      ((|u| ^ α : ℝ) : ℂ) *
        Complex.exp (((-Real.sign u * (α * π / 2) : ℝ) : ℂ) * Complex.I) := by
  have hhalf : (2 * α) / 2 = α := by ring
  have hcos_ne : Real.cos (α * π / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
  have htan : Real.cos (α * π / 2) * Real.tan (α * π / 2) = Real.sin (α * π / 2) := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_ne]
  have hsign_pm : Real.sign u = 1 ∨ Real.sign u = -1 := by
    rcases lt_trichotomy u 0 with h | h | h
    · exact Or.inr (Real.sign_of_neg h)
    · exact absurd h hu
    · exact Or.inl (Real.sign_of_pos h)
  rw [stableSubCharExp, hhalf, show π * α / 2 = α * π / 2 by ring]
  apply Complex.ext
  · simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, mul_zero, Complex.I_im, zero_mul, sub_zero, add_zero,
      Complex.exp_ofReal_mul_I_re]
    rcases hsign_pm with hs | hs <;> simp [hs, Real.cos_neg] <;> ring
  · simp only [Complex.neg_im, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero,
      Complex.exp_ofReal_mul_I_im, zero_mul]
    rw [show Real.sign u * (Real.cos (α * π / 2) * |u| ^ α) * Real.tan (α * π / 2) =
        Real.sign u * (Real.cos (α * π / 2) * Real.tan (α * π / 2)) * |u| ^ α by ring, htan]
    rcases hsign_pm with hs | hs <;> simp [hs, Real.sin_neg] <;> ring

private lemma tendsto_one_sub_div_pow_exp_neg {z : ℂ} {zseq : ℕ → ℂ}
    (hz : Tendsto zseq atTop (𝓝 z)) :
    Tendsto (fun k : ℕ ↦ (1 - zseq k / (k : ℂ)) ^ k) atTop (𝓝 (Complex.exp (-z))) := by
  have hdiv : Tendsto (fun k : ℕ ↦ -zseq k / (k : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_div, norm_neg, Complex.norm_natCast]
    exact (tendsto_norm.comp hz).div_atTop tendsto_natCast_atTop_atTop
  have hnorm_half : ∀ᶠ k in atTop, ‖-zseq k / (k : ℂ)‖ < (1 / 2 : ℝ) :=
    (tendsto_norm.comp hdiv).eventually (Iio_mem_nhds (by norm_num))
  have hk1 : ∀ᶠ k : ℕ in atTop, 1 ≤ k := eventually_ge_atTop 1
  have harg_lim : Tendsto (fun k : ℕ ↦ (k : ℂ) * Complex.log (1 + (-zseq k / (k : ℂ))))
      atTop (𝓝 (-z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hz) (ε / 2) (half_pos hε)
    have hnorm_bd : ∃ C : ℝ, 0 < C ∧ ∀ k ≥ N₁, ‖zseq k‖ ≤ C := by
      refine ⟨‖z‖ + ε / 2 + 1, by positivity, fun k hk ↦ ?_⟩
      have hk_d : ‖zseq k - z‖ < ε / 2 := by simpa [dist_eq_norm] using hN₁ k hk
      calc
        ‖zseq k‖ = ‖(zseq k - z) + z‖ := by ring_nf
        _ ≤ ‖zseq k - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + ε / 2 + 1 := by linarith
    rcases hnorm_bd with ⟨C, hC_pos, hC⟩
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * C ^ 2 / ε)
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hnorm_half
    refine ⟨max 1 (max N₁ (max N₂ N₃)), fun k hk ↦ ?_⟩
    have hk_1 : 1 ≤ k := le_trans (le_max_left _ _) hk
    have hk_N1 : N₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have hk_N2 : N₂ ≤ k := le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hk
    have hk_N3 : N₃ ≤ k := le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hk
    have hw_lt : ‖-zseq k / (k : ℂ)‖ < 1 / 2 := hN₃ k hk_N3
    have hlog := Complex.norm_log_one_add_sub_self_le (z := -zseq k / (k : ℂ))
      (lt_trans hw_lt (by norm_num))
    have hinv_le : (1 - ‖-zseq k / (k : ℂ)‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm1 :
        ‖(k : ℂ) * (Complex.log (1 + (-zseq k / (k : ℂ))) - (-zseq k / (k : ℂ)))‖ < ε / 2 := by
      rw [norm_mul, Complex.norm_natCast]
      have hw_norm : ‖-zseq k / (k : ℂ)‖ = ‖zseq k‖ / (k : ℝ) := by
        rw [norm_div, norm_neg, Complex.norm_natCast]
      calc
        (k : ℝ) * ‖Complex.log (1 + (-zseq k / (k : ℂ))) - (-zseq k / (k : ℂ))‖
          ≤ (k : ℝ) * (‖-zseq k / (k : ℂ)‖ ^ 2 * (1 - ‖-zseq k / (k : ℂ)‖)⁻¹ / 2) :=
              mul_le_mul_of_nonneg_left hlog hk_pos.le
        _ ≤ (k : ℝ) * ((‖zseq k‖ / (k : ℝ)) ^ 2 * 2 / 2) := by
              rw [← hw_norm]
              gcongr
        _ = ‖zseq k‖ ^ 2 / (k : ℝ) := by field_simp [hk_pos.ne']
        _ ≤ C ^ 2 / (k : ℝ) := by gcongr; exact hC k hk_N1
        _ < ε / 2 := by
              rw [div_lt_iff₀ hk_pos]
              have : 2 * C ^ 2 / ε < (k : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hk_N2)
              have hmul := (div_lt_iff₀ hε).mp this
              linarith
    have hterm2 : ‖-zseq k - (-z)‖ < ε / 2 := by
      rw [show -zseq k - (-z) = -(zseq k - z) by ring, norm_neg]
      simpa [dist_eq_norm] using hN₁ k hk_N1
    have hid : (k : ℂ) * Complex.log (1 + (-zseq k / (k : ℂ))) - (-z) =
        (k : ℂ) * (Complex.log (1 + (-zseq k / (k : ℂ))) - (-zseq k / (k : ℂ))) +
          (-zseq k - (-z)) := by
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk_ne]
      ring
    rw [dist_eq_norm, hid]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hexp_lim : Tendsto
      (fun k : ℕ ↦ Complex.exp ((k : ℂ) * Complex.log (1 + (-zseq k / (k : ℂ)))))
      atTop (𝓝 (Complex.exp (-z))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp harg_lim
  refine hexp_lim.congr' ?_
  filter_upwards [hnorm_half, hk1] with k hwk hk
  have h1w_ne : 1 + (-zseq k / (k : ℂ)) ≠ 0 := by
    intro h0
    have hnorm1 : ‖-zseq k / (k : ℂ)‖ = 1 := by
      have : -zseq k / (k : ℂ) = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    linarith
  rw [Complex.exp_nat_mul, Complex.exp_log h1w_ne]
  congr 1
  ring

private lemma tendsto_one_sub_cpow_pow {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : u ≠ 0) :
    Tendsto (fun k : ℕ ↦
        (1 - (1 - Complex.exp (((u / (k : ℝ) ^ (1 / α) : ℝ) : ℂ) * Complex.I)) ^ (α : ℂ)) ^ k)
      atTop (𝓝 (Complex.exp (stableSubCharExp (2 * α) u))) := by
  let ξ : ℕ → ℝ := fun k ↦ u / (k : ℝ) ^ (1 / α)
  have hkr_top : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 / α)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / α)).comp tendsto_natCast_atTop_atTop
  have hξ_lim : Tendsto ξ atTop (𝓝 0) := tendsto_const_nhds.div_atTop hkr_top
  have hξ_le_pi : ∀ᶠ k in atTop, |ξ k| ≤ π :=
    ((by simpa using hξ_lim.abs : Tendsto (fun k ↦ |ξ k|) atTop (𝓝 0)).eventually
      (Iic_mem_nhds Real.pi_pos))
  have hk1 : ∀ᶠ k : ℕ in atTop, 1 ≤ k := eventually_ge_atTop 1
  have h_sinc : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) ^ (1 / α) * Real.sin (|ξ k| / 2))
      atTop (𝓝 |u|) := by
    have hhalf : Tendsto (fun k : ℕ ↦ |ξ k| / 2) atTop (𝓝 0) := by
      simpa using (hξ_lim.abs.div_const 2)
    have hsin_div : Tendsto (fun k : ℕ ↦ Real.sin (|ξ k| / 2) / (|ξ k| / 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun y : ℝ ↦ Real.sin y / y) (𝓝[≠] 0) (𝓝 1) := by
        have hd : Tendsto (slope Real.sin 0) (𝓝[≠] 0) (𝓝 1) :=
          hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_sin 0)
        exact hd.congr fun y ↦ by simp [slope_def_field]
      refine h0.comp (tendsto_nhdsWithin_iff.mpr ⟨hhalf, ?_⟩)
      filter_upwards [hk1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) ^ (1 / α) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ξ, abs_div, abs_of_pos hk_pos]
      positivity
    have hmul := hsin_div.const_mul |u|
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hk1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) ^ (1 / α) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    simp only [ξ, abs_div, abs_of_pos hk_pos]
    field_simp [hk_pos.ne']
  have hamp : Tendsto (fun k : ℕ ↦ (k : ℝ) * (2 * Real.sin (|ξ k| / 2)) ^ α)
      atTop (𝓝 (|u| ^ α)) := by
    have hrpow := (Real.continuousAt_rpow_const |u| α (Or.inl (abs_ne_zero.mpr hu))).tendsto.comp
      h_sinc
    refine hrpow.congr' ?_
    filter_upwards [hk1, hξ_le_pi] with k hk hle
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkr_pos : (0 : ℝ) < (k : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hk_pos _
    have hsin_nn : 0 ≤ Real.sin (|ξ k| / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    dsimp only [Function.comp_def]
    rw [show 2 * (k : ℝ) ^ (1 / α) * Real.sin (|ξ k| / 2) =
        (k : ℝ) ^ (1 / α) * (2 * Real.sin (|ξ k| / 2)) by ring,
      Real.mul_rpow hkr_pos.le (by positivity), ← Real.rpow_mul hk_pos.le,
      one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hphase : Tendsto (fun k : ℕ ↦ α * (-Real.sign (ξ k) * ((π - |ξ k|) / 2)))
      atTop (𝓝 (-Real.sign u * (α * π / 2))) := by
    have h_inner : Tendsto (fun k : ℕ ↦ α * (-Real.sign u * ((π - |ξ k|) / 2)))
        atTop (𝓝 (α * (-Real.sign u * ((π - 0) / 2)))) := by
      simpa [abs_zero] using tendsto_const_nhds.mul
        (tendsto_const_nhds.mul (((tendsto_const_nhds (x := π)).sub hξ_lim.abs).div_const 2))
    rw [sub_zero, show α * (-Real.sign u * (π / 2)) = -Real.sign u * (α * π / 2) by ring] at h_inner
    refine h_inner.congr' ?_
    filter_upwards [hk1] with k hk
    have hkr_pos : (0 : ℝ) < (k : ℝ) ^ (1 / α) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    have hsgn : Real.sign (ξ k) = Real.sign u := by
      dsimp only [ξ]
      rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
      · rw [Real.sign_of_neg hu_neg, Real.sign_of_neg (div_neg_of_neg_of_pos hu_neg hkr_pos)]
      · exact absurd rfl hu
      · rw [Real.sign_of_pos hu_pos, Real.sign_of_pos (div_pos hu_pos hkr_pos)]
    rw [hsgn]
  let zseq : ℕ → ℂ := fun k ↦
    (k : ℂ) * (1 - Complex.exp ((ξ k : ℂ) * Complex.I)) ^ (α : ℂ)
  have hz_lim : Tendsto zseq atTop (𝓝 (-stableSubCharExp (2 * α) u)) := by
    have hprod := (Complex.continuous_ofReal.continuousAt.tendsto.comp hamp).mul
      (Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hphase).mul_const Complex.I))
    rw [← stableSubCharExp_neg_eq hα0 hα1 hu] at hprod
    refine hprod.congr' ?_
    filter_upwards [hk1, hξ_le_pi] with k hk hle
    have hkr_pos : (0 : ℝ) < (k : ℝ) ^ (1 / α) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    have hξ_ne : ξ k ≠ 0 := div_ne_zero hu hkr_pos.ne'
    dsimp only [zseq, Function.comp_def]
    rw [one_sub_exp_mul_I_cpow (α := α) hξ_ne hle]
    push_cast
    ring_nf
  have hexp_lim := tendsto_one_sub_div_pow_exp_neg hz_lim
  rw [neg_neg] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [hk1] with k hk
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [zseq, ξ]
  rw [mul_div_cancel_left₀ _ hk_ne]

private lemma integrable_charFun_stableSub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Integrable (fun u : ℝ ↦ Complex.exp (stableSubCharExp (2 * α) u)) volume := by
  have hs_pos : 0 < stableSubScale (2 * α) 1 :=
    stableSubScale_pos (by linarith) (by linarith) one_pos
  have hint := TauCeti.Probability.integrable_charFun_stableMeasure
    α 1 hs_pos (stableSubLoc (2 * α) 1)
  have h2a : (2 * α) / 2 = α := by ring
  refine hint.congr (ae_of_all _ fun u ↦ ?_)
  have hc := charFun_stableSubMeasure_eq_exp (α := 2 * α) (t := 1)
    (by linarith) (by linarith) zero_le_one u
  rw [stableSubMeasure_def, h2a] at hc
  simpa using hc

private lemma integrable_exp_neg_const_mul_abs_rpow {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ Real.exp (-c * |u| ^ α)) volume := by
  have hcos_pos : 0 < Real.cos (α * π / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let s : ℝ := (c / Real.cos (α * π / 2)) ^ (1 / α)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hc hcos_pos) _
  have hs_pow : Real.cos (α * π / 2) * s ^ α = c := by
    dsimp only [s]
    rw [← Real.rpow_mul (div_pos hc hcos_pos).le, one_div_mul_cancel hα0.ne', Real.rpow_one,
      mul_div_cancel₀ _ hcos_pos.ne']
  have hnorm_int :
      Integrable (fun u : ℝ ↦ ‖Complex.exp (stableSubCharExp (2 * α) u)‖) volume :=
    (integrable_charFun_stableSub hα0 hα1).norm
  have hcomp := hnorm_int.comp_mul_left' hs_pos.ne'
  refine hcomp.congr (ae_of_all _ fun u ↦ ?_)
  have hre : (stableSubCharExp (2 * α) (s * u)).re = -(Real.cos (α * π / 2) * |s * u| ^ α) := by
    rw [stableSubCharExp, show (2 * α) / 2 = α by ring]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.ofReal_im]
    rw [mul_comm π α]
  dsimp only
  rw [Complex.norm_exp, hre, abs_mul, abs_of_pos hs_pos, Real.mul_rpow hs_pos.le (abs_nonneg u)]
  congr 1
  rw [← mul_assoc, hs_pow]
  ring

private lemma posStableDensity_eq_fourier {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    posStableDensity α x =
      (2 * π)⁻¹ *
        (∫ u : ℝ,
          Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I)) *
            Complex.exp (stableSubCharExp (2 * α) u)).re := by
  rw [posStableDensity_def, stableSubDensity_def, ite_eq_left one_pos,
    TauCeti.Probability.stablePDFReal_def, ← stableSubMeasure_def, Measure.charFunDensity_def]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hc := charFun_stableSubMeasure_eq_exp (α := 2 * α) (t := 1) (by linarith) (by linarith)
    zero_le_one u
  rw [hc]
  simp [mul_comm (x : ℂ) (u : ℂ)]

private lemma tendsto_sibuya_llt_uniform_forall {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ,
      |(k : ℝ) ^ (1 / α) * ((k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α) -
        posStableDensity α ((n : ℝ) / (k : ℝ) ^ (1 / α))| < ε := by
  let F : ℕ → ℝ → ℂ := fun k u ↦
    if |u| ≤ π * (k : ℝ) ^ (1 / α) then
      (1 - (1 - Complex.exp (((u / (k : ℝ) ^ (1 / α) : ℝ) : ℂ) * Complex.I)) ^ (α : ℂ)) ^ k
    else 0
  let G : ℝ → ℂ := fun u ↦ Complex.exp (stableSubCharExp (2 * α) u)
  let dom : ℝ → ℝ := fun u ↦ Real.exp (-(sibuyaDecayConst α / 2) * |u| ^ α) + ‖G u‖
  have hG_int : Integrable G volume := integrable_charFun_stableSub hα0 hα1
  have hdom_int : Integrable dom volume :=
    (integrable_exp_neg_const_mul_abs_rpow hα0 hα1 (half_pos (sibuyaDecayConst_pos hα0 hα1))).add
      hG_int.norm
  have hcpow_meas : Measurable (fun z : ℂ ↦ z ^ (α : ℂ)) := by
    have hdef : (fun z : ℂ ↦ z ^ (α : ℂ)) = fun z ↦
        if z = 0 then (if (α : ℂ) = 0 then 1 else 0) else Complex.exp (Complex.log z * α) := by
      ext z; exact Complex.cpow_def z (α : ℂ)
    rw [hdef]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul measurable_const))
  have hF_meas_fn : ∀ k : ℕ, Measurable (F k) := by
    intro k
    have hset : MeasurableSet {u : ℝ | |u| ≤ π * (k : ℝ) ^ (1 / α)} :=
      measurableSet_le continuous_abs.measurable measurable_const
    have hinner : Measurable fun u : ℝ ↦
        (1 - (1 - Complex.exp (((u / (k : ℝ) ^ (1 / α) : ℝ) : ℂ) * Complex.I)) ^ (α : ℂ)) ^ k :=
      (measurable_const.sub
        (hcpow_meas.comp (measurable_const.sub
          (Complex.continuous_exp.measurable.comp
            (((Complex.continuous_ofReal.measurable.comp
              (measurable_id.div_const _))).mul_const Complex.I))))).pow_const k
    exact hinner.ite hset measurable_const
  have hG_meas : Measurable G := by
    have hsgn : Measurable (Real.sign : ℝ → ℝ) := by
      have hdef : (Real.sign : ℝ → ℝ) =
          fun x ↦ if 0 < x then 1 else if x < 0 then -1 else 0 := by
        ext x
        rcases lt_trichotomy x 0 with h | rfl | h
        · simp [Real.sign_of_neg h, h, not_lt.mpr h.le]
        · simp
        · simp [Real.sign_of_pos h, h]
      rw [hdef]
      exact Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    have hGexp : Measurable fun u : ℝ ↦ stableSubCharExp (2 * α) u := by
      dsimp only [stableSubCharExp]
      refine Measurable.add ?_ ?_
      · exact Complex.continuous_ofReal.measurable.comp
          (Measurable.neg (measurable_const.mul (continuous_abs.measurable.pow_const _)))
      · exact (Complex.continuous_ofReal.measurable.comp
          ((hsgn.mul (measurable_const.mul (continuous_abs.measurable.pow_const _))).mul
            measurable_const)).mul measurable_const
    exact Complex.continuous_exp.measurable.comp hGexp
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (fun u : ℝ ↦ ‖F k u - G u‖) volume :=
    fun k ↦ ((hF_meas_fn k).sub hG_meas).norm.aestronglyMeasurable
  have hF_int : ∀ k : ℕ, 1 ≤ k → Integrable (F k) volume := by
    intro k hk
    refine hdom_int.mono (hF_meas_fn k).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    have h_bd : ‖F k u‖ ≤ Real.exp (-(sibuyaDecayConst α / 2) * |u| ^ α) := by
      dsimp only [F]
      split_ifs with hu
      · exact norm_one_sub_cpow_pow_le hα0 hα1 hk hu
      · rw [norm_zero]; exact (Real.exp_pos _).le
    calc
      ‖F k u‖ ≤ Real.exp (-(sibuyaDecayConst α / 2) * |u| ^ α) := h_bd
      _ ≤ dom u := le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ ‖dom u‖ := le_abs_self _
  have hF_bound : ∀ᶠ k : ℕ in atTop, ∀ᵐ u ∂volume, ‖‖F k u - G u‖‖ ≤ dom u := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    refine ae_of_all _ fun u ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h_bd : ‖F k u‖ ≤ Real.exp (-(sibuyaDecayConst α / 2) * |u| ^ α) := by
      dsimp only [F]
      split_ifs with hu
      · exact norm_one_sub_cpow_pow_le hα0 hα1 hk hu
      · rw [norm_zero]; exact (Real.exp_pos _).le
    exact (norm_sub_le _ _).trans (add_le_add h_bd le_rfl)
  have hF_lim : ∀ᵐ u ∂volume, Tendsto (fun k : ℕ ↦ ‖F k u - G u‖) atTop (𝓝 0) := by
    have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu
    have hu_ne : u ≠ 0 := by simpa using hu
    have hkr_top : Tendsto (fun k : ℕ ↦ π * (k : ℝ) ^ (1 / α)) atTop atTop :=
      Tendsto.const_mul_atTop Real.pi_pos
        ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / α)).comp tendsto_natCast_atTop_atTop)
    have h_ev : ∀ᶠ k : ℕ in atTop, |u| ≤ π * (k : ℝ) ^ (1 / α) :=
      hkr_top.eventually_ge_atTop |u|
    have hlim_F : Tendsto (fun k : ℕ ↦ F k u) atTop (𝓝 (G u)) := by
      refine (tendsto_one_sub_cpow_pow hα0 hα1 hu_ne).congr' ?_
      filter_upwards [h_ev] with k hle
      dsimp only [F]
      rw [ite_eq_left hle]
    simpa [sub_self] using (hlim_F.sub (tendsto_const_nhds (x := G u))).norm
  have hdct : Tendsto (fun k : ℕ ↦ (2 * π)⁻¹ * ∫ u : ℝ, ‖F k u - G u‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ∫ u : ℝ, ‖F k u - G u‖) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) :=
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence dom
        (Eventually.of_forall hF_meas) hF_bound hdom_int hF_lim
    rw [integral_zero] at h0
    simpa using h0.const_mul (2 * π)⁻¹
  have h_pt_le : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      |(k : ℝ) ^ (1 / α) * ((k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α) -
          posStableDensity α ((n : ℝ) / (k : ℝ) ^ (1 / α))| ≤
        (2 * π)⁻¹ * ∫ u : ℝ, ‖F k u - G u‖ := by
    intro k hk n
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkr_pos : (0 : ℝ) < (k : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hk_pos _
    let x : ℝ := (n : ℝ) / (k : ℝ) ^ (1 / α)
    have hleft :
        (k : ℝ) ^ (1 / α) * ((k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α) =
          (2 * π)⁻¹ *
            (∫ u : ℝ, Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I)) * F k u).re := by
      rw [factorial_div_mul_genFactCoeff_eq_integral hα0 hα1 n k]
      let h : ℝ → ℂ := fun ξ ↦
        Complex.exp (-((n : ℂ) * (ξ : ℂ) * Complex.I)) *
          (1 - (1 - Complex.exp ((ξ : ℂ) * Complex.I)) ^ (α : ℂ)) ^ k
      have hdiv : (∫ ξ in (-π)..π, h ξ) =
          ((k : ℝ) ^ (1 / α))⁻¹ • ∫ u in (-π * (k : ℝ) ^ (1 / α))..(π * (k : ℝ) ^ (1 / α)),
            h (u / (k : ℝ) ^ (1 / α)) := by
        have hcomp := intervalIntegral.integral_comp_div
          (a := -π * (k : ℝ) ^ (1 / α)) (b := π * (k : ℝ) ^ (1 / α)) h hkr_pos.ne'
        rw [show -π * (k : ℝ) ^ (1 / α) / (k : ℝ) ^ (1 / α) = -π by field_simp [hkr_pos.ne'],
          mul_div_cancel_right₀ _ hkr_pos.ne'] at hcomp
        rw [hcomp, smul_smul, inv_mul_cancel₀ hkr_pos.ne', one_smul]
      have hre_scale :
          (k : ℝ) ^ (1 / α) * ((2 * π)⁻¹ * (∫ ξ in (-π)..π, h ξ).re) =
            (2 * π)⁻¹ *
              (∫ u in (-π * (k : ℝ) ^ (1 / α))..(π * (k : ℝ) ^ (1 / α)),
                h (u / (k : ℝ) ^ (1 / α))).re := by
        rw [hdiv, Complex.real_smul, Complex.re_ofReal_mul]
        field_simp [hkr_pos.ne']
      rw [hre_scale]
      congr 2
      have hle : -π * (k : ℝ) ^ (1 / α) ≤ π * (k : ℝ) ^ (1 / α) := by
        nlinarith [Real.pi_pos, hkr_pos]
      rw [intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hmem : u ∈ Set.Icc (-π * (k : ℝ) ^ (1 / α)) (π * (k : ℝ) ^ (1 / α)) ↔
          |u| ≤ π * (k : ℝ) ^ (1 / α) := by
        simp [Set.mem_Icc, abs_le]
      by_cases hu : |u| ≤ π * (k : ℝ) ^ (1 / α)
      · have hI : u ∈ Set.Icc (-π * (k : ℝ) ^ (1 / α)) (π * (k : ℝ) ^ (1 / α)) := hmem.mpr hu
        simp only [Set.indicator_of_mem hI, F, hu, ↓reduceIte, h]
        congr 2
        push_cast [x]
        field_simp [hkr_pos.ne']
      · have hI : u ∉ Set.Icc (-π * (k : ℝ) ^ (1 / α)) (π * (k : ℝ) ^ (1 / α)) :=
          fun hm ↦ hu (hmem.mp hm)
        rw [Set.indicator_of_notMem hI]
        dsimp only [F]
        rw [ite_eq_right hu]
        simp [mul_zero]
    have hright :
        posStableDensity α x =
          (2 * π)⁻¹ *
            (∫ u : ℝ, Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I)) * G u).re :=
      posStableDensity_eq_fourier hα0 hα1 x
    have hint_Fk :
        Integrable (fun u : ℝ ↦ Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I)) * F k u) volume := by
      refine (hF_int k hk).mono ?_ (ae_of_all _ fun u ↦ ?_)
      · exact (Complex.continuous_exp.measurable.comp (by fun_prop)).aestronglyMeasurable.mul
          (hF_meas_fn k).aestronglyMeasurable
      · have hexp : ‖Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I))‖ = 1 := by
          have : -((x : ℂ) * (u : ℂ) * Complex.I) = (((-(x * u) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp, one_mul]
    have hint_G :
        Integrable (fun u : ℝ ↦ Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I)) * G u) volume := by
      refine hG_int.mono ?_ (ae_of_all _ fun u ↦ ?_)
      · exact (Complex.continuous_exp.measurable.comp (by fun_prop)).aestronglyMeasurable.mul
          hG_meas.aestronglyMeasurable
      · have hexp : ‖Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I))‖ = 1 := by
          have : -((x : ℂ) * (u : ℂ) * Complex.I) = (((-(x * u) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp, one_mul]
    rw [hleft, hright, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
      ← Complex.sub_re, ← MeasureTheory.integral_sub hint_Fk hint_G]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      |(∫ u : ℝ,
          Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I)) * F k u -
            Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I)) * G u).re|
        ≤ ‖∫ u : ℝ,
            Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I)) * F k u -
              Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I)) * G u‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∫ u : ℝ,
            ‖Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I)) * F k u -
              Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I)) * G u‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, ‖F k u - G u‖ := by
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          have hexp : ‖Complex.exp (-((x : ℂ) * (u : ℂ) * Complex.I))‖ = 1 := by
            have : -((x : ℂ) * (u : ℂ) * Complex.I) = (((-(x * u) : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          dsimp only
          rw [← mul_sub, norm_mul, hexp, one_mul]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdct) ε hε
  refine ⟨max 1 N, fun k hk n ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hkN : N ≤ k := le_trans (le_max_right _ _) hk
  have hbd : (2 * π)⁻¹ * ∫ u : ℝ, ‖F k u - G u‖ < ε := by
    have hd := hN k hkN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ norm_nonneg _))] at hd
    exact hd
  exact lt_of_le_of_lt (h_pt_le k hk1 n) hbd

/-- **Uniform Sibuya local limit theorem** (`arXiv:2111.02731v1`, Section 2): for every
$\alpha \in (0, 1)$, as $k \to \infty$ we have
$$\sup_{n \in \mathbb{N}} \left| k^{1/\alpha} \frac{k!}{n!}\,\mathscr{C}(n, k; \alpha) -
  f_\alpha\!\left(\frac{n}{k^{1/\alpha}}\right) \right| \longrightarrow 0.$$ -/
theorem tendsto_sibuya_llt_uniform {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun k : ℕ ↦ ⨆ n : ℕ,
        |(k : ℝ) ^ (1 / α) * ((k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α) -
          posStableDensity α ((n : ℝ) / (k : ℝ) ^ (1 / α))|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := tendsto_sibuya_llt_uniform_forall hα0 hα1 (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hle : ⨆ n : ℕ,
      |(k : ℝ) ^ (1 / α) * ((k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α) -
        posStableDensity α ((n : ℝ) / (k : ℝ) ^ (1 / α))| ≤ ε / 2 :=
    ciSup_le fun n ↦ (hK k hk n).le
  have hnn : 0 ≤ ⨆ n : ℕ,
      |(k : ℝ) ^ (1 / α) * ((k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α) -
        posStableDensity α ((n : ℝ) / (k : ℝ) ^ (1 / α))| :=
    Real.iSup_nonneg fun _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-! ### 3. Total-Variation Approximation Eq. (24) -/

private lemma nbSamplingMeasure_map_blockCount_real_singleton {α z : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hz : 0 < z) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ((nbSamplingMeasure α z n).map blockCount).real {k} =
      z ^ k * genFactCoeff n k α / nbNormalizer α z n := by
  have hmap : ((nbSamplingMeasure α z n).map blockCount) {k} =
      nbSamplingMeasure α z n (blockCount ⁻¹' {k}) :=
    Measure.map_apply (measurable_of_countable blockCount) (measurableSet_singleton k)
  have hpre : nbSamplingMeasure α z n (blockCount ⁻¹' {k}) =
      ENNReal.ofReal (z ^ k * genFactCoeff n k α / nbNormalizer α z n) := by
    rw [nbSamplingMeasure_def, Measure.sum_apply _ (measurableSet_preimage
      (measurable_of_countable blockCount) (measurableSet_singleton k))]
    have hterm : ∀ x : Fin n → ℕ,
        (ENNReal.ofReal (nbSamplingProb α z n x) • Measure.dirac x) (blockCount ⁻¹' {k}) =
          if x ∈ freqVecsWithBlocks n k then
            ENNReal.ofReal (nbSamplingProb α z n x)
          else 0 := by
      intro x
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' x
        (measurableSet_preimage (measurable_of_countable blockCount) (measurableSet_singleton k))]
      by_cases hx_mem : x ∈ freqVecs n <;> by_cases hblk : blockCount x = k
      · have hfw : x ∈ freqVecsWithBlocks n k :=
          mem_freqVecsWithBlocks_iff.mpr ⟨mem_freqVecs_iff.mp hx_mem, hblk⟩
        simp [hfw, hblk]
      · have hfw : x ∉ freqVecsWithBlocks n k := fun h ↦ hblk (mem_freqVecsWithBlocks_iff.mp h).2
        simp [hfw, hblk]
      · have hfw : x ∉ freqVecsWithBlocks n k :=
          fun h ↦ hx_mem (mem_freqVecs_iff.mpr (mem_freqVecsWithBlocks_iff.mp h).1)
        simp [hfw, hblk, nbSamplingProb_of_not_mem hx_mem]
      · have hfw : x ∉ freqVecsWithBlocks n k :=
          fun h ↦ hx_mem (mem_freqVecs_iff.mpr (mem_freqVecsWithBlocks_iff.mp h).1)
        simp [hfw, hblk]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := freqVecsWithBlocks n k) (fun x hx ↦ ite_eq_right hx)]
    have hsum_ite :
        (∑ x ∈ freqVecsWithBlocks n k,
          if x ∈ freqVecsWithBlocks n k then ENNReal.ofReal (nbSamplingProb α z n x) else 0) =
        ∑ x ∈ freqVecsWithBlocks n k, ENNReal.ofReal (nbSamplingProb α z n x) :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx
    rw [hsum_ite]
    have hnn : ∀ x ∈ freqVecsWithBlocks n k, 0 ≤ nbSamplingProb α z n x :=
      fun x _ ↦ nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn x
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    congr 1
    have hsum_eq : ∑ x ∈ freqVecsWithBlocks n k, nbSamplingProb α z n x =
        ∑ x ∈ freqVecsWithBlocks n k,
          ((n.factorial : ℝ) / nbNormalizer α z n) * (z ^ k * epBlockWeight α x) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := mem_freqVecsWithBlocks_iff.mp hx
      rw [nbSamplingProb_def, ite_eq_left (mem_freqVecs_iff.mpr hx'.1), hx'.2]
    rw [hsum_eq, ← Finset.mul_sum, ← Finset.mul_sum, sum_freqVecsWithBlocks_eq_genFactCoeff n k α]
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn_ne]
  rw [Measure.real_def, hmap, hpre, ENNReal.toReal_ofReal]
  have hB : 0 < nbNormalizer α z n := nbNormalizer_pos_of_pos hα0 hα1 hz hn
  have hgen : 0 ≤ genFactCoeff n k α := by
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp
    · by_cases hkn : k ≤ n
      · exact genFactCoeff_nonneg_of_mem_Ioo n k hα0.le hα1.le
      · rw [genFactCoeff_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
  exact div_nonneg (mul_nonneg (pow_nonneg hz.le k) hgen) hB.le

private lemma tvDist_nat_eq_two_tsum_pos_sub {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.tvDist μ ν = 2 * ∑' k : ℕ, max 0 (ν.real {k} - μ.real {k}) := by
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton]
  have hsum_μ : HasSum (fun k : ℕ ↦ μ.real {k}) 1 := by
    have hsum_e : ∑' k : ℕ, μ {k} = 1 := by
      rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
        (fun i ↦ measurableSet_singleton i), iUnion_of_singleton, measure_univ]
    have hs : Summable fun k : ℕ ↦ μ.real {k} :=
      ENNReal.summable_toReal (by rw [hsum_e]; exact ENNReal.one_ne_top)
    have hts : ∑' k : ℕ, μ.real {k} = 1 := by
      simp_rw [Measure.real_def]
      rw [← ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top μ {k}), hsum_e, ENNReal.toReal_one]
    exact hts ▸ hs.hasSum
  have hsum_ν : HasSum (fun k : ℕ ↦ ν.real {k}) 1 := by
    have hsum_e : ∑' k : ℕ, ν {k} = 1 := by
      rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
        (fun i ↦ measurableSet_singleton i), iUnion_of_singleton, measure_univ]
    have hs : Summable fun k : ℕ ↦ ν.real {k} :=
      ENNReal.summable_toReal (by rw [hsum_e]; exact ENNReal.one_ne_top)
    have hts : ∑' k : ℕ, ν.real {k} = 1 := by
      simp_rw [Measure.real_def]
      rw [← ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top ν {k}), hsum_e, ENNReal.toReal_one]
    exact hts ▸ hs.hasSum
  have hsum_sub : ∑' k : ℕ, (μ.real {k} - ν.real {k}) = 0 := by
    simpa using (hsum_μ.sub hsum_ν).tsum_eq
  have hsum_max : Summable fun k : ℕ ↦ max 0 (ν.real {k} - μ.real {k}) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ le_max_left _ _) (fun k ↦ ?_) hsum_ν.summable
    exact max_le (measureReal_nonneg) (sub_le_self _ measureReal_nonneg)
  have h_pt : ∀ k : ℕ, |μ.real {k} - ν.real {k}| =
      2 * max 0 (ν.real {k} - μ.real {k}) + (μ.real {k} - ν.real {k}) := by
    intro k
    rcases le_or_gt (μ.real {k}) (ν.real {k}) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le), max_eq_left (sub_nonpos.mpr h.le)]; ring
  simp_rw [h_pt]
  rw [Summable.tsum_add (hsum_max.mul_left 2) (hsum_μ.summable.sub hsum_ν.summable),
    hsum_sub, add_zero, tsum_mul_left]

private lemma poissonMeasure_real_abs_sub_gt_le {r : ℝ≥0} (hr : 0 < (r : ℝ)) {M : ℝ}
    (hM : 0 < M) :
    (ProbabilityTheory.poissonMeasure r).real
        {m : ℕ | M * Real.sqrt (r : ℝ) < |(m : ℝ) - (r : ℝ)|} ≤ 1 / M ^ 2 := by
  let S : Set ℕ := {m : ℕ | M * Real.sqrt (r : ℝ) < |(m : ℝ) - (r : ℝ)|}
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hint_sq : Integrable (fun m : ℕ ↦ ((m : ℝ) - (r : ℝ)) ^ 2)
      (ProbabilityTheory.poissonMeasure r) := by
    have h2 := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 2) (by norm_num)
    have h1 := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 1) (by norm_num)
    have h0 : Integrable (fun _ : ℕ ↦ (r : ℝ) ^ 2) (ProbabilityTheory.poissonMeasure r) :=
      integrable_const _
    have hsub : (fun m : ℕ ↦ ((m : ℝ) - (r : ℝ)) ^ 2) =
        fun m : ℕ ↦ (m : ℝ) ^ (2 : ℝ) - 2 * (r : ℝ) * (m : ℝ) ^ (1 : ℝ) + (r : ℝ) ^ 2 := by
      ext m
      simp only [Real.rpow_two, Real.rpow_one]
      ring
    rw [hsub]
    exact (h2.sub (h1.const_mul _)).add h0
  have hint_val : ∫ m : ℕ, ((m : ℝ) - (r : ℝ)) ^ 2 ∂(ProbabilityTheory.poissonMeasure r) =
      (r : ℝ) := by
    have hmean : ∫ m : ℕ, (m : ℝ) ∂(ProbabilityTheory.poissonMeasure r) = (r : ℝ) :=
      TauCeti.Probability.integral_natCast_poissonMeasure r
    have hvar : ProbabilityTheory.variance (fun m : ℕ ↦ (m : ℝ))
        (ProbabilityTheory.poissonMeasure r) = (r : ℝ) :=
      TauCeti.Probability.variance_natCast_poissonMeasure r
    have hint2 : Integrable (fun m : ℕ ↦ (m : ℝ) ^ 2) (ProbabilityTheory.poissonMeasure r) := by
      refine (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 2)
        (by norm_num)).congr (ae_of_all _ fun m ↦ ?_)
      simp
    rw [ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable, hmean] at hvar
    exact hvar
  have hmarkov : (M ^ 2 * (r : ℝ)) * (ProbabilityTheory.poissonMeasure r).real S ≤
      ∫ m : ℕ, ((m : ℝ) - (r : ℝ)) ^ 2 ∂(ProbabilityTheory.poissonMeasure r) := by
    calc
      (M ^ 2 * (r : ℝ)) * (ProbabilityTheory.poissonMeasure r).real S
        = ∫ _ in S, (M ^ 2 * (r : ℝ)) ∂(ProbabilityTheory.poissonMeasure r) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ m in S, ((m : ℝ) - (r : ℝ)) ^ 2 ∂(ProbabilityTheory.poissonMeasure r) := by
            refine setIntegral_mono_on (integrableOn_const) hint_sq.integrableOn hS_meas ?_
            intro m hm
            have hlt : M * Real.sqrt (r : ℝ) < |(m : ℝ) - (r : ℝ)| := hm
            have hsq := pow_le_pow_left₀ (by positivity) hlt.le 2
            simpa [mul_pow, Real.sq_sqrt hr.le, sq_abs] using hsq
      _ ≤ ∫ m : ℕ, ((m : ℝ) - (r : ℝ)) ^ 2 ∂(ProbabilityTheory.poissonMeasure r) :=
            setIntegral_le_integral hint_sq (ae_of_all _ fun m ↦ sq_nonneg _)
  rw [hint_val] at hmarkov
  have hpos : 0 < M ^ 2 * (r : ℝ) := mul_pos (sq_pos_of_pos hM) hr
  calc
    (ProbabilityTheory.poissonMeasure r).real S
      ≤ (r : ℝ) / (M ^ 2 * (r : ℝ)) := (le_div_iff₀' hpos).mpr hmarkov
    _ = 1 / M ^ 2 := by field_simp [hr.ne', hM.ne']

/-- **Equation (24) of `arXiv:2111.02731v1`**: for $\alpha \in (0, 1)$ and $t > 0$,
$$d_{\mathrm{TV}}\!\left(K(\alpha, t n^\alpha, n),\, 1 + P_{t n^\alpha}\right)
  \longrightarrow 0 \qquad (n \to \infty).$$ -/
theorem tendsto_tvDist_nbBlockCount_shifted_poisson {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦
        MeasureTheory.tvDist
          ((nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map blockCount)
          ((ProbabilityTheory.poissonMeasure
            (Real.toNNReal (t * (n : ℝ) ^ α))).map (fun k : ℕ ↦ 1 + k)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := Real.sqrt (8 / ε) + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : 2 * (1 / M ^ 2) < ε / 2 := by
    have hgt : Real.sqrt (8 / ε) < M := lt_add_one _
    have hsq : 8 / ε < M ^ 2 := by
      calc
        8 / ε = (Real.sqrt (8 / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < M ^ 2 := by gcongr
    have hlt : 2 / M ^ 2 < 2 / (8 / ε) := by
      gcongr
    have h_eq : 2 / (8 / ε) = ε / 4 := by field_simp [hε.ne']; ring
    linarith [show 2 * (1 / M ^ 2) = 2 / M ^ 2 by ring]
  let δ : ℝ := min (1 / 2 : ℝ) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : 2 * δ ≤ ε / 2 := by linarith [min_le_right (1 / 2 : ℝ) (ε / 4)]
  let lam : ℕ → ℝ := fun n ↦ t * (n : ℝ) ^ α
  have hlam_top : Tendsto lam atTop atTop :=
    Tendsto.const_mul_atTop ht
      ((tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop)
  have hlam_ev : ∀ᶠ n : ℕ in atTop,
      4 ≤ lam n ∧ 1 + M * Real.sqrt (lam n) ≤ lam n / 2 := by
    have hsqrt_div : Tendsto (fun x : ℝ ↦ (1 + M * Real.sqrt x) / x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun x : ℝ ↦ M * (Real.sqrt x / x)) atTop (𝓝 0) := by
        have hs : Tendsto (fun x : ℝ ↦ Real.sqrt x / x) atTop (𝓝 0) := by
          have : Tendsto (fun x : ℝ ↦ (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop)
          refine this.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hs_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
          field_simp [hs_ne]
          exact (Real.sq_sqrt hx.le).symm
        simpa using hs.const_mul M
      simpa [add_div, mul_div_assoc] using h1.add h2
    have h_half : ∀ᶠ n : ℕ in atTop, (1 + M * Real.sqrt (lam n)) / lam n ≤ 1 / 2 :=
      (hsqrt_div.comp hlam_top).eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [hlam_top.eventually_ge_atTop 4, h_half] with n hn4 hhalf
    have hlam_pos : 0 < lam n := by linarith
    exact ⟨hn4, (div_le_iff₀ hlam_pos).mp hhalf |>.trans_eq (by ring)⟩
  have hratio_ev : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      |(k : ℝ) - (1 + lam n)| ≤ M * Real.sqrt (lam n) →
        (1 - δ) * (((ProbabilityTheory.poissonMeasure (Real.toNNReal (lam n))).map
            (fun m : ℕ ↦ 1 + m)).real {k}) ≤
          (((nbSamplingMeasure α (lam n) n).map blockCount).real {k}) := by
    let target : ℝ := t ^ (-(1 / α))
    have htarget_pos : 0 < target := Real.rpow_pos_of_pos ht _
    let fdens : ℝ := posStableDensity α target
    have hfdens_pos : 0 < fdens := (posStableDensity_pos_iff hα0 hα1).mpr htarget_pos
    have h_cont_dens := (continuous_posStableDensity α).continuousAt (x := target)
    have h_cont_rpow := (Real.continuousAt_rpow_const (1 : ℝ) (-(1 / α)) (Or.inl one_ne_zero))
    have h_prod_cont :
        ContinuousAt (fun q : ℝ ↦
          (q ^ (-(1 / α)) * posStableDensity α (q ^ (-(1 / α)) * target)) /
            (q * fdens)) 1 := by
      have h1 : ContinuousAt (fun q : ℝ ↦ q ^ (-(1 / α))) 1 := h_cont_rpow
      have h2 : ContinuousAt (fun q : ℝ ↦ posStableDensity α (q ^ (-(1 / α)) * target)) 1 := by
        have hcomp : ContinuousAt (fun q : ℝ ↦ q ^ (-(1 / α)) * target) 1 :=
          h1.mul continuousAt_const
        have hcomp_val : (1 : ℝ) ^ (-(1 / α)) * target = target := by simp
        exact h_cont_dens.comp_of_eq hcomp hcomp_val
      have hden : (1 : ℝ) * fdens ≠ 0 := by simpa using hfdens_pos.ne'
      exact (h1.mul h2).div (continuousAt_id.mul continuousAt_const) hden
    have h_prod_val :
        (((1 : ℝ) ^ (-(1 / α)) * posStableDensity α ((1 : ℝ) ^ (-(1 / α)) * target)) /
          ((1 : ℝ) * fdens)) = 1 := by
      simp [fdens, hfdens_pos.ne']
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp h_prod_cont (δ / 4) (by linarith)
    let η₁ : ℝ := min (η / 2) (1 / 2)
    have hη₁_pos : 0 < η₁ := lt_min (half_pos hη_pos) (by norm_num)
    have hη₁_half : η₁ ≤ 1 / 2 := min_le_right _ _
    have hη₁_eta : η₁ < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
    have h_prod_near : ∀ q : ℝ, |q - 1| ≤ η₁ →
        1 - δ / 4 ≤ (q ^ (-(1 / α)) * posStableDensity α (q ^ (-(1 / α)) * target)) / (q * fdens) ∧
        1 / (q * fdens) ≤ 2 / fdens ∧
        q ^ (-(1 / α)) ≤ (2 : ℝ) ^ (1 / α) := by
      intro q hq
      have hq_dist : dist q 1 < η := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt hq hη₁_eta
      have hclose := hη hq_dist
      rw [h_prod_val, Real.dist_eq] at hclose
      have hq_half : 1 / 2 ≤ q := by linarith [(abs_le.mp (hq.trans hη₁_half)).1]
      have h1 : 1 - δ / 4 ≤
          (q ^ (-(1 / α)) * posStableDensity α (q ^ (-(1 / α)) * target)) / (q * fdens) := by
        linarith [(abs_lt.mp hclose).1]
      have h2 : 1 / (q * fdens) ≤ 2 / fdens := by
        rw [div_le_div_iff₀ (mul_pos (by linarith) hfdens_pos) hfdens_pos]
        nlinarith [hfdens_pos]
      have h3 : q ^ (-(1 / α)) ≤ (2 : ℝ) ^ (1 / α) := by
        rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith), inv_eq_one_div]
        have hq_inv : (1 / q) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        exact Real.rpow_le_rpow (by positivity) hq_inv (by positivity)
      exact ⟨h1, h2, h3⟩
    let C₀ : ℝ := (2 : ℝ) ^ (1 / α) * (2 / fdens)
    have hC₀_pos : 0 < C₀ := by positivity
    obtain ⟨K₀, hK₀⟩ := tendsto_sibuya_llt_uniform_forall hα0 hα1 (δ / (4 * C₀)) (by positivity)
    have hq_ev : ∀ᶠ n : ℕ in atTop, (1 + M * Real.sqrt (lam n)) / lam n ≤ η₁ := by
      have hsqrt_div : Tendsto (fun x : ℝ ↦ (1 + M * Real.sqrt x) / x) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h2 : Tendsto (fun x : ℝ ↦ M * (Real.sqrt x / x)) atTop (𝓝 0) := by
          have hs : Tendsto (fun x : ℝ ↦ Real.sqrt x / x) atTop (𝓝 0) := by
            have : Tendsto (fun x : ℝ ↦ (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
            refine this.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
            have hs_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
            field_simp [hs_ne]
            exact Real.sq_sqrt hx.le |>.symm
          simpa using hs.const_mul M
        simpa [add_div, mul_div_assoc] using h1.add h2
      exact (hsqrt_div.comp hlam_top).eventually (Iic_mem_nhds hη₁_pos)
    have hK_ev : ∀ᶠ n : ℕ in atTop, (K₀ : ℝ) ≤ lam n / 2 :=
      hlam_top.eventually_ge_atTop (2 * (K₀ : ℝ)) |>.mono fun n hn ↦ by linarith
    have hBrat_ev : ∀ᶠ n : ℕ in atTop,
        1 - δ / 2 ≤ dStar α t n / nbNormalizer α (lam n) n := by
      have hinv : Tendsto (fun n : ℕ ↦ (nbNormalizer α (lam n) n / dStar α t n)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_nbNormalizer_div_dStar hα0 hα1 ht).inv₀ one_ne_zero
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hinv) (δ / 2) (half_pos hδ_pos)
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hn' := hN n hn
      rw [Real.dist_eq, inv_div] at hn'
      linarith [(abs_lt.mp hn').1]
    filter_upwards [eventually_ge_atTop 1, hlam_ev, hq_ev, hK_ev, hBrat_ev] with
      n hn1 ⟨hlam4, hlam_half⟩ hq_le hK_le hBrat
    intro k hk1 hwin
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlam_pos : 0 < lam n := by linarith
    let q : ℝ := (k : ℝ) / lam n
    have hq_close : |q - 1| ≤ η₁ := by
      have hsub : q - 1 = ((k : ℝ) - lam n) / lam n := by
        dsimp only [q]; field_simp [hlam_pos.ne']
      rw [hsub, abs_div, abs_of_pos hlam_pos]
      have hk_diff : |(k : ℝ) - lam n| ≤ 1 + M * Real.sqrt (lam n) := by
        calc
          |(k : ℝ) - lam n| = |((k : ℝ) - (1 + lam n)) + 1| := by ring_nf
          _ ≤ |(k : ℝ) - (1 + lam n)| + 1 := by simpa using abs_add_le ((k : ℝ) - (1 + lam n)) 1
          _ ≤ 1 + M * Real.sqrt (lam n) := by linarith
      exact (div_le_div_of_nonneg_right hk_diff hlam_pos.le).trans hq_le
    obtain ⟨h_main_lb, h_qfdens_ub, h_qrpow_ub⟩ := h_prod_near q hq_close
    have hq_pos : 0 < q := by
      have : 1 / 2 ≤ q := by linarith [(abs_le.mp (hq_close.trans hη₁_half)).1]
      linarith
    have hk_ge_K : K₀ ≤ k := by
      have hk_real : lam n / 2 ≤ (k : ℝ) := by
        linarith [(abs_le.mp hwin).1, hlam_half]
      exact_mod_cast hK_le.trans hk_real
    have hx_eq : (n : ℝ) / (k : ℝ) ^ (1 / α) = q ^ (-(1 / α)) * target := by
      dsimp only [q, target, lam]
      have hkr_ne : ((k : ℝ) ^ (1 / α)) ≠ 0 :=
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne'
      have ht_ne : (t ^ (1 / α)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [Real.rpow_neg (div_nonneg hk_nn hlam_pos.le),
        Real.div_rpow hk_nn hlam_pos.le, inv_div,
        Real.mul_rpow ht.le (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le, one_div, mul_inv_cancel₀ hα0.ne', Real.rpow_one,
        Real.rpow_neg ht.le]
      field_simp [hkr_ne, ht_ne]
    have hllt_k := hK₀ k hk_ge_K n
    rw [hx_eq] at hllt_k
    let S_nk : ℝ := (k : ℝ) ^ (1 / α) * ((k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α)
    let E_nk : ℝ := S_nk - posStableDensity α (q ^ (-(1 / α)) * target)
    have hE_abs : |E_nk| < δ / (4 * C₀) := hllt_k
    have h_inner_lb :
        1 - δ / 2 ≤ (q ^ (-(1 / α)) * S_nk) / (q * fdens) := by
      have hsplit : (q ^ (-(1 / α)) * S_nk) / (q * fdens) =
          (q ^ (-(1 / α)) * posStableDensity α (q ^ (-(1 / α)) * target)) / (q * fdens) +
            (q ^ (-(1 / α)) / (q * fdens)) * E_nk := by
        dsimp only [E_nk]
        ring
      have hcoeff_nn : 0 ≤ q ^ (-(1 / α)) / (q * fdens) :=
        div_nonneg (Real.rpow_nonneg hq_pos.le _) (mul_pos hq_pos hfdens_pos).le
      have hcoeff_ub : q ^ (-(1 / α)) / (q * fdens) ≤ C₀ := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul h_qrpow_ub h_qfdens_ub (by positivity) (by positivity)
      have herr_bd : -(δ / 4) ≤ (q ^ (-(1 / α)) / (q * fdens)) * E_nk := by
        have h1 : -|E_nk| ≤ E_nk := neg_abs_le _
        have h2 : -(C₀ * (δ / (4 * C₀))) ≤ (q ^ (-(1 / α)) / (q * fdens)) * (-|E_nk|) := by
          have : q ^ (-(1 / α)) / (q * fdens) * |E_nk| ≤ C₀ * (δ / (4 * C₀)) :=
            mul_le_mul hcoeff_ub hE_abs.le (abs_nonneg _) hC₀_pos.le
          linarith
        have h3 : (q ^ (-(1 / α)) / (q * fdens)) * (-|E_nk|) ≤
            (q ^ (-(1 / α)) / (q * fdens)) * E_nk :=
          mul_le_mul_of_nonneg_left h1 hcoeff_nn
        have h4 : C₀ * (δ / (4 * C₀)) = δ / 4 := by field_simp [hC₀_pos.ne']
        linarith
      rw [hsplit]
      linarith
    have h_nu_eq :
        ((ProbabilityTheory.poissonMeasure (Real.toNNReal (lam n))).map
            (fun m : ℕ ↦ 1 + m)).real {k} =
          Real.exp (-(lam n)) * (lam n) ^ (k - 1) / (((k - 1)! : ℝ)) := by
      rw [Measure.real_def,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k)]
      have hpre : ((fun m : ℕ ↦ 1 + m) ⁻¹' {k}) = {k - 1} := by
        ext m
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        omega
      rw [hpre, ProbabilityTheory.poissonMeasure_singleton]
      simp only [Real.coe_toNNReal _ hlam_pos.le, ENNReal.toReal_ofReal
        (by positivity : 0 ≤ Real.exp (-(lam n)) * (lam n) ^ (k - 1) / (((k - 1)! : ℝ)))]
    have h_mu_eq : ((nbSamplingMeasure α (lam n) n).map blockCount).real {k} =
        (lam n) ^ k * genFactCoeff n k α / nbNormalizer α (lam n) n :=
      nbSamplingMeasure_map_blockCount_real_singleton hα0 hα1 hlam_pos hn1 k
    have h_fact :
        ((nbSamplingMeasure α (lam n) n).map blockCount).real {k} =
          (dStar α t n / nbNormalizer α (lam n) n) *
            ((q ^ (-(1 / α)) * S_nk) / (q * fdens)) *
            ((ProbabilityTheory.poissonMeasure (Real.toNNReal (lam n))).map
              (fun m : ℕ ↦ 1 + m)).real {k} := by
      rw [h_mu_eq, h_nu_eq]
      dsimp only [S_nk, q]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_fac : (k ! : ℝ) = (k : ℝ) * (((k - 1)! : ℝ)) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      have hn_fac : (n ! : ℝ) = (n : ℝ) * (((n - 1)! : ℝ)) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
      have hk_pow : (lam n) ^ k = (lam n) * (lam n) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hkr_ne : (k : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      have hqr_eq : ((k : ℝ) / lam n) ^ (-(1 / α)) = (lam n) ^ (1 / α) / (k : ℝ) ^ (1 / α) := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow hk_pos.le hlam_pos.le, inv_div]
      have hlam_rpow : (lam n) ^ (1 / α) = t ^ (1 / α) * (n : ℝ) := by
        dsimp only [lam]
        rw [Real.mul_rpow ht.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
          mul_one_div_cancel hα0.ne', Real.rpow_one]
      have h_dstar :
          dStar α t n =
            Real.exp (lam n) * (((n - 1)! : ℝ)) * (t ^ (1 / α))⁻¹ * fdens := by
        rw [dStar_def]
        exact congrArg
          (fun z : ℝ ↦ Real.exp (t * (n : ℝ) ^ α) * (((n - 1)! : ℝ)) * z * fdens)
          (Real.rpow_neg ht.le (1 / α))
      have hexp_ne : Real.exp (lam n) ≠ 0 := (Real.exp_pos _).ne'
      have hexp_neg : Real.exp (-(lam n)) = (Real.exp (lam n))⁻¹ := Real.exp_neg _
      have hB_ne : nbNormalizer α (lam n) n ≠ 0 :=
        (nbNormalizer_pos_of_pos hα0 hα1 hlam_pos hn1).ne'
      have hk1f_ne : (((k - 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hn1f_ne : (((n - 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have ht_ne : t ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      rw [hqr_eq, hlam_rpow, h_dstar, hexp_neg, hk_fac, hn_fac, hk_pow]
      field_simp [hk_pos.ne', hn_pos.ne', hlam_pos.ne', hkr_ne, hexp_ne, hB_ne, hk1f_ne, hn1f_ne,
        ht_ne, hfdens_pos.ne']
    rw [h_fact]
    have h_nu_nn : 0 ≤ ((ProbabilityTheory.poissonMeasure (Real.toNNReal (lam n))).map
        (fun m : ℕ ↦ 1 + m)).real {k} := measureReal_nonneg
    have h_prod_lb : 1 - δ ≤ (dStar α t n / nbNormalizer α (lam n) n) *
        ((q ^ (-(1 / α)) * S_nk) / (q * fdens)) := by
      have hd1 : 0 ≤ 1 - δ / 2 := by linarith
      have hmul := mul_le_mul hBrat h_inner_lb hd1 (by linarith)
      nlinarith [sq_nonneg δ]
    exact mul_le_mul_of_nonneg_right h_prod_lb h_nu_nn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_ge_atTop 1 |>.and (hlam_ev.and hratio_ev))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, ⟨hlam4, _⟩, hratio⟩ := hN n hn
  have hlam_pos : 0 < lam n := by linarith
  let μ_n : Measure ℕ := (nbSamplingMeasure α (lam n) n).map blockCount
  let ν_n : Measure ℕ := (ProbabilityTheory.poissonMeasure (Real.toNNReal (lam n))).map
    (fun m : ℕ ↦ 1 + m)
  have : IsProbabilityMeasure (nbSamplingMeasure α (lam n) n) :=
    isProbabilityMeasure_nbSamplingMeasure
      (nbSamplingProb_nonneg_of_pos hα0 hα1 hlam_pos hn1)
      (nbNormalizer_pos_of_pos hα0 hα1 hlam_pos hn1).ne'
  have : IsProbabilityMeasure μ_n := isProbabilityMeasure_map_of_discrete _ inferInstance _
  have : IsProbabilityMeasure ν_n := isProbabilityMeasure_map_of_discrete _ inferInstance _
  have hsum_nu : Summable fun k : ℕ ↦ ν_n.real {k} := by
    have hsum_e : ∑' k : ℕ, ν_n {k} = 1 := by
      rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
        (fun i ↦ measurableSet_singleton i), iUnion_of_singleton, measure_univ]
    exact ENNReal.summable_toReal (by rw [hsum_e]; exact ENNReal.one_ne_top)
  let Good : ℕ → Prop := fun k ↦ 1 ≤ k ∧ |(k : ℝ) - (1 + lam n)| ≤ M * Real.sqrt (lam n)
  let term_good : ℕ → ℝ := fun k ↦ if Good k then max 0 (ν_n.real {k} - μ_n.real {k}) else 0
  let term_bad : ℕ → ℝ := fun k ↦ if Good k then 0 else max 0 (ν_n.real {k} - μ_n.real {k})
  have h_split : (∑' k : ℕ, max 0 (ν_n.real {k} - μ_n.real {k})) =
      (∑' k : ℕ, term_good k) + (∑' k : ℕ, term_bad k) := by
    have hs1 : Summable term_good :=
      Summable.of_nonneg_of_le (fun k ↦ by dsimp [term_good]; split_ifs <;> positivity)
        (fun k ↦ by
          dsimp [term_good]
          split_ifs
          · exact max_le measureReal_nonneg (sub_le_self _ measureReal_nonneg)
          · exact measureReal_nonneg)
        hsum_nu
    have hs2 : Summable term_bad :=
      Summable.of_nonneg_of_le (fun k ↦ by dsimp [term_bad]; split_ifs <;> positivity)
        (fun k ↦ by
          dsimp [term_bad]
          split_ifs
          · exact measureReal_nonneg
          · exact max_le measureReal_nonneg (sub_le_self _ measureReal_nonneg))
        hsum_nu
    rw [← Summable.tsum_add hs1 hs2]
    refine tsum_congr fun k ↦ ?_
    dsimp [term_good, term_bad]
    split_ifs <;> ring
  have hgood_bound : ∑' k : ℕ, term_good k ≤ δ := by
    have hpt : ∀ k : ℕ, term_good k ≤ δ * ν_n.real {k} := by
      intro k
      dsimp [term_good]
      split_ifs with hg
      · have hle := hratio k hg.1 hg.2
        exact max_le (mul_nonneg hδ_pos.le measureReal_nonneg) (by linarith)
      · exact mul_nonneg hδ_pos.le measureReal_nonneg
    calc
      ∑' k : ℕ, term_good k ≤ ∑' k : ℕ, δ * ν_n.real {k} := by
        refine Summable.tsum_le_tsum hpt ?_ (hsum_nu.mul_left δ)
        refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [term_good]; split_ifs <;> positivity)
          (fun k ↦ (hpt k).trans_eq rfl) (hsum_nu.mul_left δ)
      _ = δ * ∑' k : ℕ, ν_n.real {k} := tsum_mul_left
      _ = δ * 1 := by
          congr 1
          have hsum_e : ∑' k : ℕ, ν_n {k} = 1 := by
            rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
              (fun i ↦ measurableSet_singleton i), iUnion_of_singleton, measure_univ]
          simp_rw [Measure.real_def]
          rw [← ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top ν_n {k}), hsum_e, ENNReal.toReal_one]
      _ = δ := mul_one δ
  have hbad_bound : ∑' k : ℕ, term_bad k ≤ 1 / M ^ 2 := by
    let Bset : Set ℕ := {k : ℕ | ¬Good k}
    have hpt : ∀ k : ℕ, term_bad k ≤ if k ∈ Bset then ν_n.real {k} else 0 := by
      intro k
      dsimp [term_bad, Bset]
      split_ifs with hg
      · rfl
      · exact max_le measureReal_nonneg (sub_le_self _ measureReal_nonneg)
    have hs_ind : Summable fun k : ℕ ↦ if k ∈ Bset then ν_n.real {k} else 0 :=
      Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
        (fun k ↦ by split_ifs <;> [exact le_rfl; exact measureReal_nonneg]) hsum_nu
    have hsum_B : (∑' k : ℕ, if k ∈ Bset then ν_n.real {k} else 0) = ν_n.real Bset := by
      have hsum_e : ∑' k : ℕ, (if k ∈ Bset then ν_n {k} else 0) = ν_n Bset := by
        have hUnion : (⋃ k ∈ Bset, ({k} : Set ℕ)) = Bset := by
          ext k; simp
        have hbi := measure_biUnion (μ := ν_n) Bset.to_countable
          (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
          (fun _ _ ↦ measurableSet_singleton _)
        rw [hUnion] at hbi
        rw [hbi, tsum_subtype Bset fun k ↦ ν_n {k}]
        refine tsum_congr fun k ↦ ?_
        by_cases hk : k ∈ Bset <;> simp [hk]
      rw [Measure.real_def, ← hsum_e, ENNReal.tsum_toReal_eq (fun k ↦ by
        split_ifs <;> simp [measure_ne_top])]
      refine tsum_congr fun k ↦ ?_
      split_ifs <;> simp [Measure.real_def]
    have hbad_le_B : ∑' k : ℕ, term_bad k ≤ ν_n.real Bset := by
      rw [← hsum_B]
      refine Summable.tsum_le_tsum hpt ?_ hs_ind
      exact Summable.of_nonneg_of_le (fun k ↦ by dsimp [term_bad]; split_ifs <;> positivity)
        hpt hs_ind
    have hnu_pre : ν_n.real Bset ≤ (ProbabilityTheory.poissonMeasure (Real.toNNReal (lam n))).real
        {m : ℕ | M * Real.sqrt (lam n) < |(m : ℝ) - lam n|} := by
      dsimp only [ν_n]
      rw [Measure.real_def, Measure.real_def, Measure.map_apply (measurable_of_countable _)
        MeasurableSet.of_discrete]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun m hm ↦ ?_)
      simp only [Set.mem_preimage, Bset, Set.mem_ofPred_eq, Good, not_and, not_le] at hm
      have hm1 : 1 ≤ 1 + m := by omega
      have hlt := hm hm1
      simpa using hlt
    have hchev := poissonMeasure_real_abs_sub_gt_le (r := Real.toNNReal (lam n))
      (by simpa [Real.coe_toNNReal _ hlam_pos.le] using hlam_pos) hM_pos
    simp only [Real.coe_toNNReal _ hlam_pos.le] at hchev
    exact hbad_le_B.trans (hnu_pre.trans hchev)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg MeasureTheory.tvDist_nonneg]
  rw [tvDist_nat_eq_two_tsum_pos_sub, h_split]
  linarith

end

end Papers.arxiv_2111_02731
