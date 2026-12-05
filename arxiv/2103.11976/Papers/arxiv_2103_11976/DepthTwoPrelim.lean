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
public import Papers.arxiv_2103_11976.DepthOne

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Depth $p = 2$ QAOA Recurrence, Analytic Bounds, and Quadratic-Form Identities

This module defines the two-layer amplitude `g2` and overlap `F2` (eq. (11), `main.tex:190`),
proves their match with `qaoaAmplitude` and `qaoaOverlap`, and develops the elementary 1D
trigonometric bounds, Hilbert-space matrix-element Cauchy--Schwarz bound, 5-term limiting
amplitude `s2Inf`, and exact complete-the-square quadratic form `Q2` used in `DepthTwoLoc` and
`DepthTwo`.
-/

public section

namespace Papers.arxiv_2103_11976

open Complex Cslib.Quantum Filter
open scoped InnerProductSpace Matrix Real

/-! ### Two-layer amplitude `g2`, overlap `F2`, and exact recurrence (eq. (11)) -/

/-- Two-layer target amplitude $g_2(\gamma_1, \beta_1, \gamma_2, \beta_2) =
g_1(\gamma_1, \beta_1 + \beta_2) + g_1(\gamma_1, \beta_1) \cos^n\beta_2 (e^{-i\gamma_2} - 1)$
(eq. (11), `main.tex:190`). -/
noncomputable def g2 (n : ℕ) (γ₁ β₁ γ₂ β₂ : ℝ) : ℂ :=
  g1 n γ₁ (β₁ + β₂) +
    g1 n γ₁ β₁ * ((Real.cos β₂ : ℂ) ^ n) * (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1)

/-- Two-layer target overlap $F_2(\gamma_1, \beta_1, \gamma_2, \beta_2) =
|g_2(\gamma_1, \beta_1, \gamma_2, \beta_2)|^2$ (`main.tex:192`). -/
noncomputable def F2 (n : ℕ) (γ₁ β₁ γ₂ β₂ : ℝ) : ℝ :=
  ‖g2 n γ₁ β₁ γ₂ β₂‖ ^ 2

/-- Equation (11) (`main.tex:190`): `qaoaAmplitude t (ofTwo γ₁ β₁ γ₂ β₂) = g2 n γ₁ β₁ γ₂ β₂`. -/
theorem qaoaAmplitude_ofTwo {n : ℕ} (t : Fin n → Bool) (γ₁ β₁ γ₂ β₂ : ℝ) :
    qaoaAmplitude t (QAOAParams.ofTwo γ₁ β₁ γ₂ β₂) = g2 n γ₁ β₁ γ₂ β₂ := by
  rw [QAOAParams.ofTwo_eq_snoc_ofOne, qaoaAmplitude_succ]
  have hshift :
      ({ gamma := (QAOAParams.ofOne γ₁ β₁).gamma
         beta := Function.update (QAOAParams.ofOne γ₁ β₁).beta (Fin.last 0)
           ((QAOAParams.ofOne γ₁ β₁).beta (Fin.last 0) + β₂) } : QAOAParams 1) =
        QAOAParams.ofOne γ₁ (β₁ + β₂) := by
    ext k
    · fin_cases k; simp
    · fin_cases k; simp
  rw [hshift, qaoaAmplitude_ofOne, qaoaAmplitude_ofOne, g2]

/-- Two-layer overlap identity: `qaoaOverlap t (ofTwo γ₁ β₁ γ₂ β₂) = F2 n γ₁ β₁ γ₂ β₂`. -/
theorem qaoaOverlap_ofTwo {n : ℕ} (t : Fin n → Bool) (γ₁ β₁ γ₂ β₂ : ℝ) :
    qaoaOverlap t (QAOAParams.ofTwo γ₁ β₁ γ₂ β₂) = F2 n γ₁ β₁ γ₂ β₂ := by
  rw [qaoaOverlap_eq_norm_sq, qaoaAmplitude_ofTwo, F2]

/-- Reflection symmetry of the $p = 2$ overlap:
$F_2(2\pi - \gamma_1, \pi - \beta_1, 2\pi - \gamma_2, \pi - \beta_2) =
F_2(\gamma_1, \beta_1, \gamma_2, \beta_2)$. -/
theorem F2_reflect (n : ℕ) (γ₁ β₁ γ₂ β₂ : ℝ) :
    F2 n (2 * Real.pi - γ₁) (Real.pi - β₁) (2 * Real.pi - γ₂) (Real.pi - β₂) =
      F2 n γ₁ β₁ γ₂ β₂ := by
  have h := qaoaOverlap_reflect (fun _ : Fin n ↦ false) (QAOAParams.ofTwo γ₁ β₁ γ₂ β₂)
  have hrefl : (QAOAParams.ofTwo γ₁ β₁ γ₂ β₂).reflect =
      QAOAParams.ofTwo (2 * Real.pi - γ₁) (Real.pi - β₁) (2 * Real.pi - γ₂) (Real.pi - β₂) := by
    ext k <;> fin_cases k <;> simp
  rw [hrefl, qaoaOverlap_ofTwo, qaoaOverlap_ofTwo] at h
  exact h

/-! ### Elementary 1D analytic and trigonometric estimates -/

/-- Fourth-order Taylor upper bound for cosine. -/
theorem cos_le_one_sub_sq_add_fourth (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s
    have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt g (-s + s ^ 3 / 6 + Real.sin s) (Set.Ici 0) s := by
      intro s _
      have hd : HasDerivAt g (-s + s ^ 3 / 6 + Real.sin s) s := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24)
            (0 - (2 * s ^ (2 - 1) * 1) / 2 + (4 * s ^ (4 - 1) * 1) / 24) s := by
          exact (((hasDerivAt_const s (1 : ℝ)).sub (((hasDerivAt_id s).pow 2).div_const 2)).add
            (((hasDerivAt_id s).pow 4).div_const 24))
        have h2 := h1.sub (Real.hasDerivAt_cos s)
        convert h2 using 1
        ring
      exact hd.hasDerivWithinAt
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun s hs ↦ (hderiv s hs).continuousWithinAt)
        (fun s hs ↦ (hderiv s (interior_subset hs)).mono interior_subset)
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := interior_subset hs
          linarith [Real.sin_ge_sub_cube hs0])
    have h0 : g 0 ≤ g t := hmono (le_refl 0) ht ht
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at h0
    dsimp only [g] at h0
    linarith
  rcases le_or_gt 0 x with hx | hx
  · linarith [hnn x hx]
  · have h := hnn (-x) (by linarith)
    rw [Real.cos_neg] at h
    have h1 : (-x) ^ 2 = x ^ 2 := by ring
    have h2 : (-x) ^ 4 = x ^ 4 := by ring
    linarith

/-- Second-order Taylor upper bound for `Real.exp (-y)` on `0 ≤ y`. -/
theorem exp_neg_le_one_sub_add_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  let g : ℝ → ℝ := fun s ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s)
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt g (-1 + s + Real.exp (-s)) (Set.Ici 0) s := by
    intro s _
    have hd : HasDerivAt g (-1 + s + Real.exp (-s)) s := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2)
          (0 - 1 + (2 * s ^ (2 - 1) * 1) / 2) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
          (((hasDerivAt_id s).pow 2).div_const 2)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-s) * (-1)) s :=
        ((hasDerivAt_id s).neg).exp
      convert h1.sub h2 using 1
      ring
    exact hd.hasDerivWithinAt
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs ↦ (hderiv s hs).continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).mono interior_subset)
      (fun s _ ↦ by linarith [Real.add_one_le_exp (-s)])
  have h0 : g 0 ≤ g y := hmono (le_refl 0) hy hy
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp only [g] at h0
  linarith

/-- Lower bound `1 - t^2 / (2n) ≤ cos(t/n)^n` for `|t| ≤ n`. -/
theorem cos_pow_div_lower {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| ≤ (n : ℝ)) :
    1 - t ^ 2 / (2 * (n : ℝ)) ≤ Real.cos (t / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiv : |t / (n : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]; exact ht
  have hsq : (t / (n : ℝ)) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (t / (n : ℝ))]
  have hbase_nn : 0 ≤ 1 - (t / (n : ℝ)) ^ 2 / 2 := by linarith
  have h1 : (1 - (t / (n : ℝ)) ^ 2 / 2) ^ n ≤ Real.cos (t / (n : ℝ)) ^ n :=
    pow_le_pow_left₀ hbase_nn Real.one_sub_sq_div_two_le_cos n
  have hbern : 1 - (n : ℝ) * ((t / (n : ℝ)) ^ 2 / 2) ≤ (1 - (t / (n : ℝ)) ^ 2 / 2) ^ n := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : -2 ≤ -((t / (n : ℝ)) ^ 2 / 2)) n
  have halg : (n : ℝ) * ((t / (n : ℝ)) ^ 2 / 2) = t ^ 2 / (2 * (n : ℝ)) := by field_simp
  linarith

/-- Upper bound `cos(t/n)^n ≤ 1 - t^2/(2n) + t^4/(4n^2)` for `|t| ≤ n`. -/
theorem cos_pow_div_upper {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| ≤ (n : ℝ)) :
    Real.cos (t / (n : ℝ)) ^ n ≤ 1 - t ^ 2 / (2 * (n : ℝ)) + t ^ 4 / (4 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set x := t / (n : ℝ)
  have hx1 : |x| ≤ 1 := by
    dsimp [x]; rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]; exact ht
  have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hcos_nn : 0 ≤ Real.cos x := by
    apply Real.cos_nonneg_of_mem_Icc
    have h1 : -1 ≤ x := (abs_le.mp hx1).1
    have h2 : x ≤ 1 := (abs_le.mp hx1).2
    exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  set a := x ^ 2 / 2 - x ^ 4 / 24
  have ha0 : 0 ≤ a := by dsimp [a]; nlinarith [sq_nonneg x]
  have hcos_le : Real.cos x ≤ 1 - a := by
    dsimp [a]; linarith [cos_le_one_sub_sq_add_fourth x]
  have hexp1 : Real.cos x ≤ Real.exp (-a) := by
    have := Real.add_one_le_exp (-a)
    linarith
  have hpow : Real.cos x ^ n ≤ Real.exp (-((n : ℝ) * a)) := by
    calc Real.cos x ^ n ≤ (Real.exp (-a)) ^ n := pow_le_pow_left₀ hcos_nn hexp1 n
      _ = Real.exp ((n : ℝ) * (-a)) := (Real.exp_nat_mul (-a) n).symm
      _ = Real.exp (-((n : ℝ) * a)) := by ring_nf
  have hna0 : 0 ≤ (n : ℝ) * a := by positivity
  have hexp2 := exp_neg_le_one_sub_add_sq hna0
  have hna_eq : (n : ℝ) * a = t ^ 2 / (2 * (n : ℝ)) - t ^ 4 / (24 * (n : ℝ) ^ 3) := by
    dsimp [a, x]; field_simp
  have hna_le : (n : ℝ) * a ≤ t ^ 2 / (2 * (n : ℝ)) := by
    rw [hna_eq]; linarith [show 0 ≤ t ^ 4 / (24 * (n : ℝ) ^ 3) by positivity]
  have hsq_le : ((n : ℝ) * a) ^ 2 / 2 ≤ t ^ 4 / (8 * (n : ℝ) ^ 2) := by
    calc ((n : ℝ) * a) ^ 2 / 2 ≤ (t ^ 2 / (2 * (n : ℝ))) ^ 2 / 2 := by gcongr
      _ = t ^ 4 / (8 * (n : ℝ) ^ 2) := by ring
  have h3_le : t ^ 4 / (24 * (n : ℝ) ^ 3) ≤ t ^ 4 / (24 * (n : ℝ) ^ 2) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hcombine : 1 - (n : ℝ) * a + ((n : ℝ) * a) ^ 2 / 2 ≤
      1 - t ^ 2 / (2 * (n : ℝ)) + t ^ 4 / (4 * (n : ℝ) ^ 2) := by
    have hcoeff : t ^ 4 / (24 * (n : ℝ) ^ 2) + t ^ 4 / (8 * (n : ℝ) ^ 2) ≤
        t ^ 4 / (4 * (n : ℝ) ^ 2) := by
      have : 0 ≤ t ^ 4 / (n : ℝ) ^ 2 := by positivity
      linarith [show t ^ 4 / (24 * (n : ℝ) ^ 2) + t ^ 4 / (8 * (n : ℝ) ^ 2) =
          (1 / 6) * (t ^ 4 / (n : ℝ) ^ 2) by ring,
        show t ^ 4 / (4 * (n : ℝ) ^ 2) = (1 / 4) * (t ^ 4 / (n : ℝ) ^ 2) by ring]
    linarith
  exact le_trans (le_trans hpow hexp2) hcombine

/-- Bernoulli bound `1 - a^k ≤ k (1 - a)` for `0 ≤ a`. -/
theorem one_sub_pow_le_mul {k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) :
    1 - a ^ k ≤ (k : ℝ) * (1 - a) := by
  have hbern := one_add_mul_le_pow (by linarith : -2 ≤ -(1 - a)) k
  have heq : 1 + -(1 - a) = a := by ring
  rw [heq] at hbern
  linarith

/-- 1D Lipschitz bound for the $O(1/n^2)$ remainder of $1 - \cos^n(t/n) - t^2/(2n)$. -/
theorem abs_cos_pow_rem_sub_le {n : ℕ} (hn : 1 ≤ n) {B t₁ t₂ : ℝ}
    (hB0 : 0 ≤ B) (hBn : B ≤ (n : ℝ)) (ht₁ : |t₁| ≤ B) (ht₂ : |t₂| ≤ B) :
    |(1 - Real.cos (t₁ / (n : ℝ)) ^ n - t₁ ^ 2 / (2 * (n : ℝ))) -
        (1 - Real.cos (t₂ / (n : ℝ)) ^ n - t₂ ^ 2 / (2 * (n : ℝ)))| ≤
      B ^ 3 / (n : ℝ) ^ 2 * |t₁ - t₂| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let f : ℝ → ℝ := fun t ↦ 1 - Real.cos (t / (n : ℝ)) ^ n - t ^ 2 / (2 * (n : ℝ))
  let f' : ℝ → ℝ := fun t ↦ Real.cos (t / (n : ℝ)) ^ (n - 1) * Real.sin (t / (n : ℝ)) - t / (n : ℝ)
  have hderiv : ∀ t ∈ Set.Icc (-B) B, HasDerivWithinAt f (f' t) (Set.Icc (-B) B) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ Real.cos (s / (n : ℝ)))
        (-Real.sin (t / (n : ℝ)) * ((n : ℝ))⁻¹) t := by
      have ha : HasDerivAt (fun s ↦ s / (n : ℝ)) ((n : ℝ))⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((n : ℝ))⁻¹
      exact ha.cos
    have h2 : HasDerivAt (fun s ↦ Real.cos (s / (n : ℝ)) ^ n)
        ((n : ℝ) * Real.cos (t / (n : ℝ)) ^ (n - 1) * (-Real.sin (t / (n : ℝ)) * ((n : ℝ))⁻¹)) t :=
      h1.pow n
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * (n : ℝ)))
        ((2 * t ^ (2 - 1) * 1) / (2 * (n : ℝ))) t :=
      ((hasDerivAt_id t).pow 2).div_const _
    have hd := ((hasDerivAt_const t (1 : ℝ)).sub h2).sub h3
    have hEq : 0 - (n : ℝ) * Real.cos (t / (n : ℝ)) ^ (n - 1) *
        (-Real.sin (t / (n : ℝ)) * (n : ℝ)⁻¹) - (2 * t ^ (2 - 1) * 1) / (2 * (n : ℝ)) = f' t := by
      dsimp [f']; field_simp; ring
    rw [hEq] at hd
    exact hd.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (-B) B, ‖f' t‖ ≤ B ^ 3 / (n : ℝ) ^ 2 := by
    intro t ht
    rw [Real.norm_eq_abs]
    have ht_abs : |t| ≤ B := abs_le.mpr ht
    have hdiv : |t / (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]; exact le_trans ht_abs hBn
    have hcos_nn : 0 ≤ Real.cos (t / (n : ℝ)) := by
      apply Real.cos_nonneg_of_mem_Icc
      have h1 := (abs_le.mp hdiv).1; have h2 := (abs_le.mp hdiv).2
      exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have h1sub : 1 - Real.cos (t / (n : ℝ)) ^ (n - 1) ≤ B ^ 2 / (2 * (n : ℝ)) := by
      calc 1 - Real.cos (t / (n : ℝ)) ^ (n - 1)
          ≤ ((n - 1 : ℕ) : ℝ) * (1 - Real.cos (t / (n : ℝ))) :=
            one_sub_pow_le_mul hcos_nn
        _ ≤ (n : ℝ) * ((t / (n : ℝ)) ^ 2 / 2) := by
            apply mul_le_mul
            · exact_mod_cast Nat.sub_le n 1
            · linarith [Real.one_sub_sq_div_two_le_cos (x := t / (n : ℝ))]
            · linarith [Real.cos_le_one (t / (n : ℝ))]
            · positivity
        _ = t ^ 2 / (2 * (n : ℝ)) := by field_simp
        _ ≤ B ^ 2 / (2 * (n : ℝ)) := by
            have hsq : t ^ 2 ≤ B ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
            exact div_le_div_of_nonneg_right hsq (by positivity)
    have hsin_le : |Real.sin (t / (n : ℝ))| ≤ B / (n : ℝ) := by
      calc |Real.sin (t / (n : ℝ))| ≤ |t / (n : ℝ)| := Real.abs_sin_le_abs
        _ = |t| / (n : ℝ) := by rw [abs_div, abs_of_pos hn_pos]
        _ ≤ B / (n : ℝ) := by gcongr
    have hsin_err : |Real.sin (t / (n : ℝ)) - t / (n : ℝ)| ≤ B ^ 3 / (6 * (n : ℝ) ^ 3) := by
      rw [abs_sub_comm]
      calc |t / (n : ℝ) - Real.sin (t / (n : ℝ))| ≤ |t / (n : ℝ)| ^ 3 / 6 := Real.abs_sub_sin_le _
        _ = (|t| / (n : ℝ)) ^ 3 / 6 := by rw [abs_div, abs_of_pos hn_pos]
        _ ≤ (B / (n : ℝ)) ^ 3 / 6 := by gcongr
        _ = B ^ 3 / (6 * (n : ℝ) ^ 3) := by ring
    have hsplit : f' t = -(1 - Real.cos (t / (n : ℝ)) ^ (n - 1)) * Real.sin (t / (n : ℝ)) +
        (Real.sin (t / (n : ℝ)) - t / (n : ℝ)) := by dsimp [f']; ring
    rw [hsplit]
    have hnn1 : 0 ≤ 1 - Real.cos (t / (n : ℝ)) ^ (n - 1) := by
      linarith [pow_le_one₀ (n := n - 1) hcos_nn (Real.cos_le_one _)]
    have hc3 : B ^ 3 / (6 * (n : ℝ) ^ 3) ≤ B ^ 3 / (6 * (n : ℝ) ^ 2) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    calc |-(1 - Real.cos (t / (n : ℝ)) ^ (n - 1)) * Real.sin (t / (n : ℝ)) +
            (Real.sin (t / (n : ℝ)) - t / (n : ℝ))|
        ≤ |-(1 - Real.cos (t / (n : ℝ)) ^ (n - 1)) * Real.sin (t / (n : ℝ))| +
            |Real.sin (t / (n : ℝ)) - t / (n : ℝ)| := abs_add_le _ _
      _ = (1 - Real.cos (t / (n : ℝ)) ^ (n - 1)) * |Real.sin (t / (n : ℝ))| +
            |Real.sin (t / (n : ℝ)) - t / (n : ℝ)| := by
          rw [abs_mul, abs_neg, abs_of_nonneg hnn1]
      _ ≤ (B ^ 2 / (2 * (n : ℝ))) * (B / (n : ℝ)) + B ^ 3 / (6 * (n : ℝ) ^ 2) := by
          have := mul_le_mul h1sub hsin_le (abs_nonneg _) (by positivity)
          linarith
      _ = (2 / 3) * (B ^ 3 / (n : ℝ) ^ 2) := by ring
      _ ≤ B ^ 3 / (n : ℝ) ^ 2 := by
          have : 0 ≤ B ^ 3 / (n : ℝ) ^ 2 := by positivity
          linarith
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc (-B) B)
    (abs_le.mp ht₂) (abs_le.mp ht₁)
  simpa only [Real.norm_eq_abs, f] using hmv

/-- 1D Lipschitz bound for the quartic remainder $t^2 - 4\sin^2(t/2)$. -/
theorem abs_sin_sq_rem_sub_le {r t₁ t₂ : ℝ} (ht₁ : |t₁| ≤ r) (ht₂ : |t₂| ≤ r) :
    |(t₁ ^ 2 - 4 * Real.sin (t₁ / 2) ^ 2) - (t₂ ^ 2 - 4 * Real.sin (t₂ / 2) ^ 2)| ≤
      r ^ 3 / 3 * |t₁ - t₂| := by
  let h : ℝ → ℝ := fun t ↦ t ^ 2 - 4 * Real.sin (t / 2) ^ 2
  let h' : ℝ → ℝ := fun t ↦ 2 * (t - Real.sin t)
  have hderiv : ∀ t ∈ Set.Icc (-r) r, HasDerivWithinAt h (h' t) (Set.Icc (-r) r) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ (2 - 1) * 1) t := (hasDerivAt_id t).pow 2
    have h2 : HasDerivAt (fun s ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (2 : ℝ)⁻¹) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ s / 2) (2 : ℝ)⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2 : ℝ)⁻¹
      exact ha.sin
    have h3 : HasDerivAt (fun s ↦ 4 * Real.sin (s / 2) ^ 2)
        (4 * (2 * Real.sin (t / 2) ^ (2 - 1) * (Real.cos (t / 2) * (2 : ℝ)⁻¹))) t :=
      (h2.pow 2).const_mul 4
    have hd := h1.sub h3
    have hEq : 2 * t ^ (2 - 1) * 1 -
        4 * (2 * Real.sin (t / 2) ^ (2 - 1) * (Real.cos (t / 2) * (2 : ℝ)⁻¹)) = h' t := by
      dsimp [h']
      have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        conv_lhs => rw [show t = 2 * (t / 2) by ring, Real.sin_two_mul]
      rw [hs]; ring
    rw [hEq] at hd
    exact hd.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (-r) r, ‖h' t‖ ≤ r ^ 3 / 3 := by
    intro t ht
    rw [Real.norm_eq_abs]
    have ht_abs : |t| ≤ r := abs_le.mpr ht
    calc |2 * (t - Real.sin t)| = 2 * |t - Real.sin t| := by
          rw [abs_mul, abs_of_nonneg zero_le_two]
      _ ≤ 2 * (|t| ^ 3 / 6) := by gcongr; exact Real.abs_sub_sin_le t
      _ ≤ 2 * (r ^ 3 / 6) := by gcongr
      _ = r ^ 3 / 3 := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc (-r) r)
    (abs_le.mp ht₂) (abs_le.mp ht₁)
  simpa only [Real.norm_eq_abs, h] using hmv

/-- 1D Lipschitz bound for $1 - \cos t$ on $[-r, r]$. -/
theorem abs_cos_sub_cos_le_mul {r t₁ t₂ : ℝ} (ht₁ : |t₁| ≤ r) (ht₂ : |t₂| ≤ r) :
    |Real.cos t₁ - Real.cos t₂| ≤ r * |t₁ - t₂| := by
  have hderiv : ∀ t ∈ Set.Icc (-r) r,
      HasDerivWithinAt Real.cos (-Real.sin t) (Set.Icc (-r) r) t :=
    fun t _ ↦ (Real.hasDerivAt_cos t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (-r) r, ‖-Real.sin t‖ ≤ r := by
    intro t ht
    rw [Real.norm_eq_abs, abs_neg]
    exact le_trans Real.abs_sin_le_abs (abs_le.mpr ht)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc (-r) r)
    (abs_le.mp ht₂) (abs_le.mp ht₁)
  simpa only [Real.norm_eq_abs] using hmv

/-- Lipschitz bound `‖e^{-it₁} - e^{-it₂}‖ ≤ |t₁ - t₂|`. -/
theorem norm_exp_neg_I_sub_le (t₁ t₂ : ℝ) :
    ‖Complex.exp (-Complex.I * (t₁ : ℂ)) - Complex.exp (-Complex.I * (t₂ : ℂ))‖ ≤ |t₁ - t₂| := by
  have hfac : Complex.exp (-Complex.I * (t₁ : ℂ)) - Complex.exp (-Complex.I * (t₂ : ℂ)) =
      Complex.exp (-Complex.I * (t₂ : ℂ)) *
        (Complex.exp (Complex.I * ((t₂ - t₁ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfac, norm_mul,
    show -Complex.I * (t₂ : ℂ) = ((-t₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t₂ - t₁)
  simpa only [Real.norm_eq_abs, abs_sub_comm] using h

/-- Modulus identity `‖e^{-iγ} - 1‖ = 2 |sin(γ/2)|`. -/
theorem norm_exp_neg_I_sub_one_eq (γ : ℝ) :
    ‖Complex.exp (-Complex.I * (γ : ℂ)) - 1‖ = 2 * |Real.sin (γ / 2)| := by
  have hfac : Complex.exp (-Complex.I * (γ : ℂ)) - 1 =
      Complex.exp (-Complex.I * ((γ / 2 : ℝ) : ℂ)) *
        ((-2 : ℂ) * Complex.I * (Real.sin (γ / 2) : ℂ)) := by
    have hsin : (Real.sin (γ / 2) : ℂ) =
        (Complex.exp (((γ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-((γ / 2 : ℝ) : ℂ) * Complex.I)) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [hI]
      rw [show -(((γ / 2 : ℝ) : ℂ) * Complex.I) = -((γ / 2 : ℝ) : ℂ) * Complex.I by ring]
      ring_nf; simp [Complex.I_sq]
    rw [hsin]
    have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hmul1 : Complex.exp (-Complex.I * ((γ / 2 : ℝ) : ℂ)) *
        Complex.exp (((γ / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * ((γ / 2 : ℝ) : ℂ) +
        ((γ / 2 : ℝ) : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
    have hmul2 : Complex.exp (-Complex.I * ((γ / 2 : ℝ) : ℂ)) *
        Complex.exp (-((γ / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-Complex.I * (γ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hcancel : (-2 : ℂ) * Complex.I *
        ((Complex.exp (((γ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-((γ / 2 : ℝ) : ℂ) * Complex.I)) / (2 * Complex.I)) =
        -(Complex.exp (((γ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-((γ / 2 : ℝ) : ℂ) * Complex.I)) := by
      field_simp [hI]
    rw [hcancel, mul_neg, mul_sub, hmul1, hmul2]; ring
  rw [hfac, norm_mul,
    show -Complex.I * ((γ / 2 : ℝ) : ℂ) = ((-(γ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-! ### Exact 3-term decomposition and Hilbert-space matrix-element bound -/

/-- Scaled two-layer amplitude `s₂(n, γ₁, β₁, γ₂, β₂)`. -/
noncomputable def s2 (n : ℕ) (γ₁ β₁ γ₂ β₂ : ℝ) : ℂ :=
  scaledAmplitude n (QAOAParams.ofTwo γ₁ β₁ γ₂ β₂)

theorem s2_eq (n : ℕ) (γ₁ β₁ γ₂ β₂ : ℝ) :
    s2 n γ₁ β₁ γ₂ β₂ = scaledAmplitude n (QAOAParams.ofTwo γ₁ β₁ γ₂ β₂) := by rfl

/-- Exact 3-term BBBV decomposition of `s2`. -/
theorem s2_eq_three_terms (n : ℕ) (γ₁ β₁ γ₂ β₂ : ℝ) :
    s2 n γ₁ β₁ γ₂ β₂ =
      Complex.exp (-Complex.I * (n : ℂ) * ((β₁ + β₂ : ℝ) : ℂ)) +
      Complex.exp (-Complex.I * (n : ℂ) * (β₁ : ℂ)) * ((Real.cos β₂ : ℂ) ^ n) *
        (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1) +
      (Complex.exp (-Complex.I * (γ₁ : ℂ)) - 1) *
        (((Real.cos (β₁ + β₂) : ℂ) ^ n) +
          ((Real.cos β₁ : ℂ) ^ n) * ((Real.cos β₂ : ℂ) ^ n) *
            (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1)) := by
  have hamp := qaoaAmplitude_ofTwo (fun _ : Fin n ↦ false) γ₁ β₁ γ₂ β₂
  rw [qaoaAmplitude_eq_scaledAmplitude, g2, g1_eq, g1_eq] at hamp
  have hne : ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  have hs : s2 n γ₁ β₁ γ₂ β₂ =
      (Complex.exp (-Complex.I * (n : ℂ) * ((β₁ + β₂ : ℝ) : ℂ)) +
        ((Real.cos (β₁ + β₂) : ℂ) ^ n) * (Complex.exp (-Complex.I * (γ₁ : ℂ)) - 1)) +
      (Complex.exp (-Complex.I * (n : ℂ) * (β₁ : ℂ)) +
        ((Real.cos β₁ : ℂ) ^ n) * (Complex.exp (-Complex.I * (γ₁ : ℂ)) - 1)) *
        ((Real.cos β₂ : ℂ) ^ n) * (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1) := by
    apply mul_left_cancel₀ hne
    rw [s2, hamp]; ring
  rw [hs]; ring

/-- Exact Cauchy–Schwarz bound on the inner transition matrix element
$w = \bra{t} e^{-i\beta_2 \mathcal{H}_x} e^{-i\gamma_2 \ketbra{t}{t}} e^{-i\beta_1 \mathcal{H}_x}
\ket{t} = \cos^n(\beta_1 + \beta_2) + \cos^n\beta_1 \cos^n\beta_2 (e^{-i\gamma_2} - 1)$:
$|w| \le |\cos^n\beta_1||\cos^n\beta_2| + \sqrt{1 - \cos^{2n}\beta_1}\sqrt{1 - \cos^{2n}\beta_2}
\le 1$. -/
theorem norm_transition_le (n : ℕ) (β₁ γ₂ β₂ : ℝ) :
    ‖((Real.cos (β₁ + β₂) : ℂ) ^ n) +
        ((Real.cos β₁ : ℂ) ^ n) * ((Real.cos β₂ : ℂ) ^ n) *
          (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1)‖ ≤
      |Real.cos β₁ ^ n| * |Real.cos β₂ ^ n| +
        Real.sqrt (1 - (Real.cos β₁ ^ n) ^ 2) * Real.sqrt (1 - (Real.cos β₂ ^ n) ^ 2) := by
  let t0 : Fin n → Bool := fun _ ↦ false
  let a : Qubits n := WithLp.toLp 2 (mixerUnitary n (-β₂) *ᵥ (ket t0).ofLp)
  let b : Qubits n := WithLp.toLp 2 (mixerUnitary n β₁ *ᵥ (ket t0).ofLp)
  have hket_mul : ∀ (β : ℝ) (x : Fin n → Bool),
      (mixerUnitary n β *ᵥ (ket t0).ofLp) x = mixerUnitary n β x t0 := by
    intro β x
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single t0]
    · simp [ket_apply]
    · intro y _ hy; simp [ket_apply, hy]
    · intro h; exact (h (Finset.mem_univ t0)).elim
  have ha0 : a.ofLp t0 = (Real.cos β₂ : ℂ) ^ n := by
    change (mixerUnitary n (-β₂) *ᵥ (ket t0).ofLp) t0 = _
    rw [hket_mul, mixerUnitary_apply_diag, Real.cos_neg]
  have hb0 : b.ofLp t0 = (Real.cos β₁ : ℂ) ^ n := by
    change (mixerUnitary n β₁ *ᵥ (ket t0).ofLp) t0 = _
    rw [hket_mul, mixerUnitary_apply_diag]
  have hnorm_vec : ∀ β : ℝ, ‖WithLp.toLp 2 (mixerUnitary n β *ᵥ (ket t0).ofLp)‖ = 1 := by
    intro β
    have hsq : ‖WithLp.toLp 2 (mixerUnitary n β *ᵥ (ket t0).ofLp)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ((∑ x : Fin n → Bool, ‖(mixerUnitary n β *ᵥ (ket t0).ofLp) x‖ ^ 2 : ℝ) : ℂ) =
          ((mixerUnitary n β)ᴴ * mixerUnitary n β) t0 t0 := by
        rw [Matrix.mul_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hket_mul, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
          Complex.ofReal_pow]
      rw [mixerUnitary_conjTranspose_mul, Matrix.one_apply_eq] at h1
      exact Complex.ofReal_injective (by simpa using h1)
    nlinarith [norm_nonneg (WithLp.toLp 2 (mixerUnitary n β *ᵥ (ket t0).ofLp))]
  have ha_norm : ‖a‖ = 1 := hnorm_vec (-β₂)
  have hb_norm : ‖b‖ = 1 := hnorm_vec β₁
  -- Express the transition matrix element `w` as `⟪a, phaseUnitary t0 γ₂ b⟫`.
  let Pb : Qubits n := WithLp.toLp 2 (phaseUnitary t0 γ₂ *ᵥ b.ofLp)
  have hw_eq : ⟪a, Pb⟫_ℂ =
      ((Real.cos (β₁ + β₂) : ℂ) ^ n) +
        ((Real.cos β₁ : ℂ) ^ n) * ((Real.cos β₂ : ℂ) ^ n) *
          (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def]
    have hPb : ∀ x, Pb.ofLp x = b.ofLp x +
        (if x = t0 then (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1) * b.ofLp t0 else 0) := by
      intro x
      change (phaseUnitary t0 γ₂ *ᵥ b.ofLp) x = _
      rw [phaseUnitary_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
    simp_rw [hPb, add_mul, Finset.sum_add_distrib]
    have hfirst : ∑ x : Fin n → Bool, b.ofLp x * star (a.ofLp x) =
        (Real.cos (β₁ + β₂) : ℂ) ^ n := by
      have hct : ∀ x, star (a.ofLp x) = mixerUnitary n β₂ t0 x := by
        intro x
        change star ((mixerUnitary n (-β₂) *ᵥ (ket t0).ofLp) x) = _
        rw [hket_mul]
        have h := congrArg (fun M : Matrix _ _ ℂ ↦ M t0 x) (mixerUnitary_conjTranspose n (-β₂))
        rw [neg_neg] at h
        simpa [Matrix.conjTranspose_apply] using h
      simp_rw [hct]
      have hmul : ∑ x : Fin n → Bool, b.ofLp x * mixerUnitary n β₂ t0 x =
          (mixerUnitary n β₂ * mixerUnitary n β₁) t0 t0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change (mixerUnitary n β₁ *ᵥ (ket t0).ofLp) x * mixerUnitary n β₂ t0 x = _
        rw [hket_mul, mul_comm]
      rw [hmul, ← mixerUnitary_add, add_comm β₂ β₁, mixerUnitary_apply_diag]
    have hsecond : ∑ x : Fin n → Bool,
        (if x = t0 then (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1) * b.ofLp t0 else 0) *
          star (a.ofLp x) =
        ((Real.cos β₁ : ℂ) ^ n) * ((Real.cos β₂ : ℂ) ^ n) *
          (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1) := by
      rw [Finset.sum_eq_single t0]
      · simp only [↓reduceIte, ha0, hb0, map_pow, Complex.star_def, Complex.conj_ofReal]
        ring
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ t0)).elim
    rw [hfirst, hsecond]
  -- Orthogonal decomposition `a = a_0 |t0⟩ + a_perp`, `b = b_0 |t0⟩ + b_perp`.
  let a_perp : Qubits n := a - a.ofLp t0 • ket t0
  let b_perp : Qubits n := b - b.ofLp t0 • ket t0
  have hap_t0 : a_perp.ofLp t0 = 0 := by simp [a_perp, ket_apply]
  have hbp_t0 : b_perp.ofLp t0 = 0 := by simp [b_perp, ket_apply]
  have hap_norm : ‖a_perp‖ = Real.sqrt (1 - (Real.cos β₂ ^ n) ^ 2) := by
    have hsq : ‖a_perp‖ ^ 2 = 1 - (Real.cos β₂ ^ n) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have ha_sq : ∑ x : Fin n → Bool, ‖a.ofLp x‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, ha_norm]; norm_num
      have hsum_eq : ∑ x : Fin n → Bool, ‖a_perp.ofLp x‖ ^ 2 + ‖a.ofLp t0‖ ^ 2 =
          ∑ x : Fin n → Bool, ‖a.ofLp x‖ ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ t0), hap_t0, norm_zero, zero_pow two_ne_zero,
          zero_add, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ t0 := Finset.ne_of_mem_erase hx
        simp [a_perp, ket_apply, hne]
      have h0 : ‖a.ofLp t0‖ ^ 2 = (Real.cos β₂ ^ n) ^ 2 := by
        rw [ha0, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← abs_pow, sq_abs]
      linarith
    rw [← hsq, Real.sqrt_sq (norm_nonneg a_perp)]
  have hbp_norm : ‖b_perp‖ = Real.sqrt (1 - (Real.cos β₁ ^ n) ^ 2) := by
    have hsq : ‖b_perp‖ ^ 2 = 1 - (Real.cos β₁ ^ n) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hb_sq : ∑ x : Fin n → Bool, ‖b.ofLp x‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hb_norm]; norm_num
      have hsum_eq : ∑ x : Fin n → Bool, ‖b_perp.ofLp x‖ ^ 2 + ‖b.ofLp t0‖ ^ 2 =
          ∑ x : Fin n → Bool, ‖b.ofLp x‖ ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ t0), hbp_t0, norm_zero, zero_pow two_ne_zero,
          zero_add, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ t0 := Finset.ne_of_mem_erase hx
        simp [b_perp, ket_apply, hne]
      have h0 : ‖b.ofLp t0‖ ^ 2 = (Real.cos β₁ ^ n) ^ 2 := by
        rw [hb0, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← abs_pow, sq_abs]
      linarith
    rw [← hsq, Real.sqrt_sq (norm_nonneg b_perp)]
  have hinner_split : ⟪a, Pb⟫_ℂ =
      Complex.exp (-Complex.I * (γ₂ : ℂ)) * ((Real.cos β₁ : ℂ) ^ n) * ((Real.cos β₂ : ℂ) ^ n) +
        ⟪a_perp, b_perp⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ t0), hap_t0, hbp_t0, zero_mul, zero_add]
    have hPb_t0 : Pb.ofLp t0 = Complex.exp (-Complex.I * (γ₂ : ℂ)) * b.ofLp t0 := by
      change (phaseUnitary t0 γ₂ *ᵥ b.ofLp) t0 = _
      rw [phaseUnitary_mulVec]; simp [ket_apply]; ring
    have hPb_ne : ∀ x ≠ t0, Pb.ofLp x = b.ofLp x := by
      intro x hx
      change (phaseUnitary t0 γ₂ *ᵥ b.ofLp) x = _
      rw [phaseUnitary_mulVec]; simp [ket_apply, hx]
    congr 1
    · rw [hPb_t0, ha0, hb0, Complex.star_def, map_pow, Complex.conj_ofReal]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ t0 := Finset.ne_of_mem_erase hx
      rw [hPb_ne x hne]
      simp [a_perp, b_perp, ket_apply, hne]
  rw [← hw_eq, hinner_split]
  calc ‖Complex.exp (-Complex.I * (γ₂ : ℂ)) * ((Real.cos β₁ : ℂ) ^ n) * ((Real.cos β₂ : ℂ) ^ n) +
          ⟪a_perp, b_perp⟫_ℂ‖
      ≤ ‖Complex.exp (-Complex.I * (γ₂ : ℂ)) * ((Real.cos β₁ : ℂ) ^ n) * ((Real.cos β₂ : ℂ) ^ n)‖ +
          ‖⟪a_perp, b_perp⟫_ℂ‖ := norm_add_le _ _
    _ ≤ |Real.cos β₁ ^ n| * |Real.cos β₂ ^ n| + ‖a_perp‖ * ‖b_perp‖ := by
        have h1 : ‖Complex.exp (-Complex.I * (γ₂ : ℂ)) * ((Real.cos β₁ : ℂ) ^ n) *
            ((Real.cos β₂ : ℂ) ^ n)‖ = |Real.cos β₁ ^ n| * |Real.cos β₂ ^ n| := by
          rw [norm_mul, norm_mul,
            show -Complex.I * (γ₂ : ℂ) = ((-γ₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, norm_pow, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
        rw [h1]
        gcongr
        exact norm_inner_le_norm _ _
    _ = |Real.cos β₁ ^ n| * |Real.cos β₂ ^ n| +
          Real.sqrt (1 - (Real.cos β₁ ^ n) ^ 2) * Real.sqrt (1 - (Real.cos β₂ ^ n) ^ 2) := by
        rw [hap_norm, hbp_norm, mul_comm (Real.sqrt (1 - (Real.cos β₂ ^ n) ^ 2))]

/-- Cauchy-Schwarz bound `|c₁||c₂| + √(1-c₁²)√(1-c₂²) ≤ 1`. -/
theorem cauchy_le_one {c₁ c₂ : ℝ} (h1 : |c₁| ≤ 1) (h2 : |c₂| ≤ 1) :
    |c₁| * |c₂| + Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2) ≤ 1 := by
  have hc1 : 0 ≤ 1 - c₁ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg c₁]
  have hc2 : 0 ≤ 1 - c₂ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg c₂]
  have hnn : 0 ≤ |c₁| * |c₂| + Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2) := by positivity
  have hsq : (|c₁| * |c₂| + Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2)) ^ 2 +
      (|c₁| * Real.sqrt (1 - c₂ ^ 2) - |c₂| * Real.sqrt (1 - c₁ ^ 2)) ^ 2 = 1 := by
    have hA : |c₁| ^ 2 + Real.sqrt (1 - c₁ ^ 2) ^ 2 = 1 := by
      rw [sq_abs, Real.sq_sqrt hc1]; ring
    have hB : |c₂| ^ 2 + Real.sqrt (1 - c₂ ^ 2) ^ 2 = 1 := by
      rw [sq_abs, Real.sq_sqrt hc2]; ring
    linear_combination (|c₂| ^ 2 + Real.sqrt (1 - c₂ ^ 2) ^ 2) * hA + hB
  nlinarith [sq_nonneg (|c₁| * Real.sqrt (1 - c₂ ^ 2) - |c₂| * Real.sqrt (1 - c₁ ^ 2))]

/-! ### Exact 5-term quadratic form `Q` and complete-the-square identity -/

/-- Exact 5-term limiting amplitude $s_{2,\infty}(x_1, x_2, y_1, y_2) =
e^{-i(x_1+x_2)} + e^{-i(y_1+y_2)} + e^{-iy_2} + e^{-i(x_1+y_2)} + e^{-ix_1}$. -/
noncomputable def s2Inf (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) +
  Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) +
  Complex.exp (-Complex.I * (y₂ : ℂ)) +
  Complex.exp (-Complex.I * ((x₁ + y₂ : ℝ) : ℂ)) +
  Complex.exp (-Complex.I * (x₁ : ℂ))

theorem s2Inf_eq (x₁ x₂ y₁ y₂ : ℝ) :
    s2Inf x₁ x₂ y₁ y₂ =
      Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) +
      Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) +
      Complex.exp (-Complex.I * (y₂ : ℂ)) +
      Complex.exp (-Complex.I * ((x₁ + y₂ : ℝ) : ℂ)) +
      Complex.exp (-Complex.I * (x₁ : ℂ)) := by rfl

/-- Exact positive-definite Hessian quadratic form $Q(x_1, x_2, y_1, y_2) =
\sum_{1 \le j < k \le 5} (\theta_j - \theta_k)^2$ of $|s_{2,\infty}|^2$ at the origin. -/
def Q2 (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  (x₁ + x₂ - (y₁ + y₂)) ^ 2 + (x₁ + x₂ - y₂) ^ 2 + (x₂ - y₂) ^ 2 + x₂ ^ 2 +
  y₁ ^ 2 + (y₁ - x₁) ^ 2 + (y₁ + y₂ - x₁) ^ 2 + x₁ ^ 2 + (y₂ - x₁) ^ 2 + y₂ ^ 2

theorem Q2_eq (x₁ x₂ y₁ y₂ : ℝ) :
    Q2 x₁ x₂ y₁ y₂ =
      (x₁ + x₂ - (y₁ + y₂)) ^ 2 + (x₁ + x₂ - y₂) ^ 2 + (x₂ - y₂) ^ 2 + x₂ ^ 2 +
      y₁ ^ 2 + (y₁ - x₁) ^ 2 + (y₁ + y₂ - x₁) ^ 2 + x₁ ^ 2 + (y₂ - x₁) ^ 2 + y₂ ^ 2 := by rfl

/-- Positive-definite coercivity `Q2 u ≥ (1/3) ‖u‖²`. -/
theorem Q2_ge (x₁ x₂ y₁ y₂ : ℝ) :
    (1 / 3 : ℝ) * (x₁ ^ 2 + x₂ ^ 2 + y₁ ^ 2 + y₂ ^ 2) ≤ Q2 x₁ x₂ y₁ y₂ := by
  unfold Q2
  nlinarith [sq_nonneg (x₁ + x₂ - (y₁ + y₂)), sq_nonneg (x₁ + x₂ - y₂), sq_nonneg (x₂ - y₂),
    sq_nonneg (y₁ - x₁), sq_nonneg (y₁ + y₂ - x₁), sq_nonneg (y₂ - x₁),
    sq_nonneg x₁, sq_nonneg x₂, sq_nonneg y₁, sq_nonneg y₂]

/-- Exact complete-the-square identity around $u^*_n = (0, -4\pi/n, 0, -2\pi/n)$:
$-(20\pi/n)(x_2 + 4\pi/n) - (Q_2(x_1, x_2, y_1, y_2) - Q_2(0, -4\pi/n, 0, -2\pi/n)) =
-Q_2(x_1, x_2 + 4\pi/n, y_1, y_2 + 2\pi/n)$. -/
theorem Q2_complete_square (n : ℕ) (x₁ x₂ y₁ y₂ : ℝ) :
    -(20 * Real.pi / (n : ℝ)) * (x₂ - (-4 * Real.pi / (n : ℝ))) -
        (Q2 x₁ x₂ y₁ y₂ - Q2 0 (-4 * Real.pi / (n : ℝ)) 0 (-2 * Real.pi / (n : ℝ))) =
      -Q2 x₁ (x₂ - (-4 * Real.pi / (n : ℝ))) y₁ (y₂ - (-2 * Real.pi / (n : ℝ))) := by
  unfold Q2
  ring

/-- Exact norm-squared expansion of a sum of five unit phases. -/
theorem norm_sq_sum_five_exp (θ₁ θ₂ θ₃ θ₄ θ₅ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ₁ : ℂ)) + Complex.exp (-Complex.I * (θ₂ : ℂ)) +
        Complex.exp (-Complex.I * (θ₃ : ℂ)) + Complex.exp (-Complex.I * (θ₄ : ℂ)) +
        Complex.exp (-Complex.I * (θ₅ : ℂ))‖ ^ 2 =
      25 - (4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 + 4 * Real.sin ((θ₁ - θ₃) / 2) ^ 2 +
            4 * Real.sin ((θ₁ - θ₄) / 2) ^ 2 + 4 * Real.sin ((θ₁ - θ₅) / 2) ^ 2 +
            4 * Real.sin ((θ₂ - θ₃) / 2) ^ 2 + 4 * Real.sin ((θ₂ - θ₄) / 2) ^ 2 +
            4 * Real.sin ((θ₂ - θ₅) / 2) ^ 2 + 4 * Real.sin ((θ₃ - θ₄) / 2) ^ 2 +
            4 * Real.sin ((θ₃ - θ₅) / 2) ^ 2 + 4 * Real.sin ((θ₄ - θ₅) / 2) ^ 2) := by
  have he : ∀ t : ℝ, Complex.exp (-Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := fun t ↦ by
    have h := Complex.exp_mul_I ((-t : ℝ) : ℂ)
    rw [show ((-t : ℝ) : ℂ) * Complex.I = -Complex.I * (t : ℂ) by push_cast; ring] at h
    rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hpair : ∀ a b : ℝ,
      2 * (Real.cos a * Real.cos b + Real.sin a * Real.sin b) =
        2 - 4 * Real.sin ((a - b) / 2) ^ 2 := fun a b ↦ by
    conv_lhs => rw [← Real.cos_sub, show a - b = 2 * ((a - b) / 2) by ring, Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq ((a - b) / 2)
    linarith
  rw [he θ₁, he θ₂, he θ₃, he θ₄, he θ₅, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    Complex.add_im, Complex.sub_im, Complex.mul_im, one_mul, zero_sub]
  have hs1 := Real.sin_sq_add_cos_sq θ₁
  have hs2 := Real.sin_sq_add_cos_sq θ₂
  have hs3 := Real.sin_sq_add_cos_sq θ₃
  have hs4 := Real.sin_sq_add_cos_sq θ₄
  have hs5 := Real.sin_sq_add_cos_sq θ₅
  linear_combination
    hs1 + hs2 + hs3 + hs4 + hs5 +
    hpair θ₁ θ₂ + hpair θ₁ θ₃ + hpair θ₁ θ₄ + hpair θ₁ θ₅ +
    hpair θ₂ θ₃ + hpair θ₂ θ₄ + hpair θ₂ θ₅ +
    hpair θ₃ θ₄ + hpair θ₃ θ₅ + hpair θ₄ θ₅

/-- Exact decomposition `s2 = s2Inf + Δ_ε s2` in odd-multiple coordinates
`n β₁ = (2m + 1)π + x₁`, `n β₂ = π + x₂`, `γ₁ = π + y₁`, `γ₂ = π + y₂`. -/
theorem s2_shifted_decomp (n : ℕ) (hn : 1 ≤ n) (m : ℤ) (x₁ x₂ y₁ y₂ : ℝ) :
    let β₁ := ((2 * (m : ℝ) + 1) * Real.pi + x₁) / (n : ℝ)
    let β₂ := (Real.pi + x₂) / (n : ℝ)
    let ε₁ := 1 - Real.cos β₁ ^ n
    let ε₂ := 1 - Real.cos β₂ ^ n
    let ε₁₂ := 1 - Real.cos (β₁ + β₂) ^ n
    let E₁ : ℂ := -Complex.exp (-Complex.I * (y₁ : ℂ)) - 1
    let E₂ : ℂ := -Complex.exp (-Complex.I * (y₂ : ℂ)) - 1
    s2 n (Real.pi + y₁) β₁ (Real.pi + y₂) β₂ =
      s2Inf x₁ x₂ y₁ y₂ +
        (-(ε₁₂ : ℂ) * E₁ + (ε₂ : ℂ) * Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ -
          ((ε₁ + ε₂ - ε₁ * ε₂ : ℝ) : ℂ) * E₁ * E₂) := by
  intro β₁ β₂ ε₁ ε₂ ε₁₂ E₁ E₂
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [s2_eq_three_terms]
  have hexp_odd : Complex.exp (-Complex.I * (n : ℂ) * (β₁ : ℂ)) =
      -Complex.exp (-Complex.I * (x₁ : ℂ)) := by
    have harg : -Complex.I * (n : ℂ) * (β₁ : ℂ) =
        -Complex.I * (x₁ : ℂ) - (Real.pi * Complex.I) + (-m : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp [β₁]; push_cast; field_simp; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_sub,
      Complex.exp_pi_mul_I]
    ring
  have hexp_even : Complex.exp (-Complex.I * (n : ℂ) * ((β₁ + β₂ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) := by
    have harg : -Complex.I * (n : ℂ) * ((β₁ + β₂ : ℝ) : ℂ) =
        -Complex.I * ((x₁ + x₂ : ℝ) : ℂ) + (-(m + 1) : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp [β₁, β₂]; push_cast; field_simp; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hE1 : Complex.exp (-Complex.I * ((Real.pi + y₁ : ℝ) : ℂ)) - 1 = E₁ := by
    dsimp [E₁]
    have harg : -Complex.I * ((Real.pi + y₁ : ℝ) : ℂ) =
        -Complex.I * (y₁ : ℂ) - Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have hE2 : Complex.exp (-Complex.I * ((Real.pi + y₂ : ℝ) : ℂ)) - 1 = E₂ := by
    dsimp [E₂]
    have harg : -Complex.I * ((Real.pi + y₂ : ℝ) : ℂ) =
        -Complex.I * (y₂ : ℂ) - Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have hc1 : (Real.cos β₁ : ℂ) ^ n = 1 - (ε₁ : ℂ) := by dsimp [ε₁]; push_cast; ring
  have hc2 : (Real.cos β₂ : ℂ) ^ n = 1 - (ε₂ : ℂ) := by dsimp [ε₂]; push_cast; ring
  have hc12 : (Real.cos (β₁ + β₂) : ℂ) ^ n = 1 - (ε₁₂ : ℂ) := by dsimp [ε₁₂]; push_cast; ring
  rw [hexp_odd, hexp_even, hE1, hE2, hc1, hc2, hc12]
  have hinf : s2Inf x₁ x₂ y₁ y₂ =
      Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) +
      E₁ - Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + E₁ * E₂ := by
    unfold s2Inf; dsimp [E₁, E₂]
    have he_y : Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (y₁ : ℂ)) * Complex.exp (-Complex.I * (y₂ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he_xy : Complex.exp (-Complex.I * ((x₁ + y₂ : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (x₁ : ℂ)) * Complex.exp (-Complex.I * (y₂ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [he_y, he_xy]; ring
  rw [hinf]
  push_cast
  ring

/-! ### Step 1–4: Global localization to the two symmetric branches -/

/-- Test-point lower bound at `(π, π/n, π, π/n)`:
`5 - π^2 / n - 800 / n^2 ≤ ‖s2 n π (π/n) π (π/n)‖` for `n ≥ 10`. -/
theorem test_lower_bound_two {n : ℕ} (hn : 10 ≤ n) :
    5 - Real.pi ^ 2 / (n : ℝ) - 800 / (n : ℝ) ^ 2 ≤
      ‖s2 n Real.pi (Real.pi / (n : ℝ)) Real.pi (Real.pi / (n : ℝ))‖ := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hval : s2 n Real.pi (Real.pi / (n : ℝ)) Real.pi (Real.pi / (n : ℝ)) =
      ((1 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) ^ n +
        2 * Real.cos (Real.pi / (n : ℝ)) ^ n +
        4 * (Real.cos (Real.pi / (n : ℝ)) ^ n) ^ 2 : ℝ) : ℂ) := by
    have h := s2_shifted_decomp n hn1 0 0 0 0 0
    simp only [Int.cast_zero, mul_zero, zero_add, one_mul, add_zero,
      show Real.pi / (n : ℝ) + Real.pi / (n : ℝ) = 2 * Real.pi / (n : ℝ) by ring] at h
    rw [h]
    simp [s2Inf]
    ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs]
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc1 : 1 - Real.pi ^ 2 / (2 * (n : ℝ)) ≤ Real.cos (Real.pi / (n : ℝ)) ^ n :=
    cos_pow_div_lower hn1 (by rw [abs_of_pos Real.pi_pos]; linarith)
  have hc2 : Real.cos (2 * Real.pi / (n : ℝ)) ^ n ≤
      1 - (2 * Real.pi) ^ 2 / (2 * (n : ℝ)) + (2 * Real.pi) ^ 4 / (4 * (n : ℝ) ^ 2) :=
    cos_pow_div_upper hn1 (by rw [abs_of_pos (by positivity)]; linarith)
  have h2pi : 2 * (Real.pi ^ 2 / (2 * (n : ℝ))) = Real.pi ^ 2 / (n : ℝ) := by ring
  have hc1_sq : 1 - Real.pi ^ 2 / (n : ℝ) ≤ (Real.cos (Real.pi / (n : ℝ)) ^ n) ^ 2 := by
    have hnn : 0 ≤ 1 - Real.pi ^ 2 / (2 * (n : ℝ)) := by
      have : Real.pi ^ 2 / (2 * (n : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [Real.pi_pos]
      linarith
    have hsq : (1 - Real.pi ^ 2 / (2 * (n : ℝ))) ^ 2 ≤ (Real.cos (Real.pi / (n : ℝ)) ^ n) ^ 2 := by
      nlinarith
    nlinarith [sq_nonneg (Real.pi ^ 2 / (2 * (n : ℝ)))]
  have hpi4_ub : (2 * Real.pi) ^ 4 / 2 ≤ 800 := by
    have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
    have h2pi_sq : (2 * Real.pi) ^ 2 < 40 := by nlinarith [Real.pi_pos]
    have hpow4 : (2 * Real.pi) ^ 4 = ((2 * Real.pi) ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * Real.pi)]
  have hbound : 5 - Real.pi ^ 2 / (n : ℝ) - 800 / (n : ℝ) ^ 2 ≤
      1 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) ^ n +
        2 * Real.cos (Real.pi / (n : ℝ)) ^ n +
        4 * (Real.cos (Real.pi / (n : ℝ)) ^ n) ^ 2 := by
    have h1 : 2 * ((2 * Real.pi) ^ 4 / (4 * (n : ℝ) ^ 2)) ≤ 800 / (n : ℝ) ^ 2 := by
      have : 2 * ((2 * Real.pi) ^ 4 / (4 * (n : ℝ) ^ 2)) =
          ((2 * Real.pi) ^ 4 / 2) / (n : ℝ) ^ 2 := by ring
      rw [this]; gcongr
    have h2 : 2 * ((2 * Real.pi) ^ 2 / (2 * (n : ℝ))) = 4 * (Real.pi ^ 2 / (n : ℝ)) := by ring
    linarith
  exact le_trans hbound (le_abs_self _)

/-- Complex phase alignment lemma: for unit complex numbers `a, b`,
`‖2 + a + 2 * b‖^2 ≤ 25 - 4 * (1 - a.re) - 8 * (1 - b.re)`. -/
theorem norm_sq_two_add_unit_le {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖(2 : ℂ) + a + 2 * b‖ ^ 2 ≤ 25 - 4 * (1 - a.re) - 8 * (1 - b.re) := by
  have hre_ab : a.re * b.re + a.im * b.im ≤ 1 := by
    have h1 : (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 ≥ 0 := by positivity
    have hna : a.re ^ 2 + a.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq a; rw [ha, Complex.normSq_apply] at this; linarith
    have hnb : b.re ^ 2 + b.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq b; rw [hb, Complex.normSq_apply] at this; linarith
    linarith
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hna : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq a; rw [ha, Complex.normSq_apply] at this; linarith
  have hnb : b.re ^ 2 + b.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq b; rw [hb, Complex.normSq_apply] at this; linarith
  simp only [Complex.add_re, Complex.mul_re,
    Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, add_zero, zero_add]
  linarith

/-- Helper: given `1 - cos θ ≤ δ` with `0 ≤ δ`, find an integer `k` such that
`|θ - 2π k| ≤ 3 * √δ`. -/
theorem exists_int_two_pi_close_of_one_sub_cos_le {θ δ : ℝ} (hδ0 : 0 ≤ δ)
    (hcos : 1 - Real.cos θ ≤ δ) :
    ∃ k : ℤ, |θ - (k : ℝ) * (2 * Real.pi)| ≤ 3 * Real.sqrt δ := by
  let k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  refine ⟨k, ?_⟩
  set r := θ - (k : ℝ) * (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : (k : ℝ) ≤ (θ + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have h2 : (θ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hr_lo : -Real.pi ≤ r := by
    have := (le_div_iff₀ hpi).mp h1; dsimp [r]; linarith
  have hr_hi : r < Real.pi := by
    have := (div_lt_iff₀ hpi).mp h2; dsimp [r]; linarith
  have hr_abs : |r| ≤ Real.pi := abs_le.mpr ⟨hr_lo, hr_hi.le⟩
  have hcos_r : Real.cos r = Real.cos θ := by
    have heq : θ = r + (k : ℤ) * (2 * Real.pi) := by dsimp [r]; ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  have hsq := Real.cos_le_one_sub_mul_cos_sq hr_abs
  rw [hcos_r] at hsq
  have hr2 : r ^ 2 ≤ Real.pi ^ 2 / 2 * δ := by
    have hpi2 : 0 < Real.pi ^ 2 := by positivity
    have hstep : 2 / Real.pi ^ 2 * r ^ 2 ≤ δ := by linarith
    have := mul_le_mul_of_nonneg_left hstep (show 0 ≤ Real.pi ^ 2 / 2 by positivity)
    have hcancel : (Real.pi ^ 2 / 2) * (2 / Real.pi ^ 2 * r ^ 2) = r ^ 2 := by field_simp
    linarith
  have hpi_ub : Real.pi ^ 2 / 2 ≤ 9 := by nlinarith [Real.pi_lt_four]
  have hr2' : r ^ 2 ≤ 9 * δ := by nlinarith
  have hsq_rhs : (3 * Real.sqrt δ) ^ 2 = 9 * δ := by
    rw [mul_pow, Real.sq_sqrt hδ0]; norm_num
  have hnn : 0 ≤ 3 * Real.sqrt δ := by positivity
  rw [← sq_abs] at hr2'
  nlinarith [abs_nonneg r]


end Papers.arxiv_2103_11976
