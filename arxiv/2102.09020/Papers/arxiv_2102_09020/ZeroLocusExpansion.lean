module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lyons, J. J. P. Veerman, "Linear Nearest
   Neighbor Flocks with All Distinct Agents", arXiv:2102.09020,
   https://arxiv.org/abs/2102.09020, DOI: https://doi.org/10.1140/epjb/s10051-021-00163-2.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09020.ZeroLocusImplicit

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Low-Frequency Root Locus Expansion, Signal Velocity, and Dispersion Relation

Formalization of Section 5 Theorem 5.1 (`\label{cpolyzero!thm_secorder}`, lines 1025–1165) of R.
Lyons
and J. J. P. Veerman, *Linear Nearest Neighbor Flocks with All Distinct Agents*
(`arXiv:2102.09020v1`, `Symm-Lapl-distinct-Gs-Body.tex`).

## Main declarations

- **Theorem 5.1**:
  `Papers.arxiv_2102_09020.rootMultiplicity_zero_charPolyPhi_symm_zero`,
  `Papers.arxiv_2102_09020.symm_a02_div_a20`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_first_deriv_sq`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_first_deriv`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_second_deriv`.
- **Remark on imaginary first derivative and negative real second derivative (line 1105)**:
  `Papers.arxiv_2102_09020.symm_zeroLocus_first_deriv_re_eq_zero`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_second_deriv_im_eq_zero`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_second_deriv_re_nonpos`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_second_deriv_re_neg`.
- **Wave-speed & dispersion identities and second-order Taylor approximation**:
  `Papers.arxiv_2102_09020.symmWaveSpeed_eq_norm_deriv`,
  `Papers.arxiv_2102_09020.symmDispersionCoeff_eq_half_norm_second_deriv`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_taylor_polynomial_eq`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_hasLittleO_remainder`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_second_order_approx`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_taylor_polynomial_at_mode_eq_symmModeApprox`.

## Source correspondence

Corresponds to `Symm-Lapl-distinct-Gs-Body.tex`
(`arXiv:2102.09020v1`, lines 1025–1165):
- `\label{cpolyzero!thm_secorder}`,
  `\label{cpolyzero!eq_zerolocus_secorder}` (lines 1025–1107):
  `Papers.arxiv_2102_09020.rootMultiplicity_zero_charPolyPhi_symm_zero`,
  `Papers.arxiv_2102_09020.symm_a02_div_a20`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_first_deriv_sq`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_first_deriv`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_second_deriv`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_first_deriv_re_eq_zero`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_second_deriv_im_eq_zero`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_second_deriv_re_nonpos`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_second_deriv_re_neg`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_taylor_polynomial_eq`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_hasLittleO_remainder`,
  `Papers.arxiv_2102_09020.symm_zeroLocus_second_order_approx`.
- `\label{cpolyzero!eq_def_c1}`, `\label{cpolyzero!eq_def_c2}` (lines 1109–1119):
  `Papers.arxiv_2102_09020.symmWaveSpeed_eq_norm_deriv`,
  `Papers.arxiv_2102_09020.symmDispersionCoeff_eq_half_norm_second_deriv`.
- `\label{cpolyzero!eq_gamma_hats_N}` (lines 1124–1133):
  `Papers.arxiv_2102_09020.symm_zeroLocus_taylor_polynomial_at_mode_eq_symmModeApprox`.

## Formalization Notes

- `Symm-Lapl-distinct-Gs-Body.tex:1116–1118` (`arXiv:2102.09020v1`): the display writes `c_2 =
  p^2 |\gamma''(0)|` alongside the
  second-order coefficient formula `Avg(g_v^{(k)} / (g_x^{(k)})^2) / (2 Avg(1 / g_x^{(k)}))^2`,
  omitting the Taylor factor `1 / 2` from `(1 / 2) \gamma''(0) \phi^2`; the exact relation is
  `c_2 = (1 / 2) p^2 ‖\gamma''(0)‖` (`symmDispersionCoeff_eq_half_norm_second_deriv`).
-/

@[expose] public section

open Matrix Polynomial Topology Filter
namespace Papers.arxiv_2102_09020

section SecondOrderExpansion

private lemma symmCharPolyCoeffTaylor_two_zero_ne_zero {p : ℕ} [NeZero p]
    (gx gv : Fin p → ℝ) (hgx : ∀ α, 0 < gx α) :
    symmCharPolyCoeffTaylor gx gv 2 0 ≠ 0 := by
  rw [symmCharPolyCoeffTaylor_two_zero_avg gx gv (fun α ↦ (hgx α).ne')]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hprod_ne : (∏ α : Fin p, (gx α : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α _ ↦ Complex.ofReal_ne_zero.mpr (hgx α).ne'
  have havg_ne : ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (agentAvg_inv_pos hgx).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp_ne)
    (pow_ne_zero _ (by norm_num))) hprod_ne) havg_ne

/-- In the symmetric coupling regime with `0 < g_x^{(α)}` for all `α`, the zero-frequency
characteristic polynomial `P_0(ν)` has an exact double root at `ν = 0`. -/
theorem rootMultiplicity_zero_charPolyPhi_symm_zero {p : ℕ} [NeZero p]
    (gx gv : Fin p → ℝ) (hgx : ∀ α, 0 < gx α) :
    (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p)
      0).rootMultiplicity 0 = 2 := by
  set P₀ := charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 0
  have hP₀_ne : P₀ ≠ 0 :=
    (monic_charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 0).ne_zero
  have hdvd2 : (X - C (0 : ℂ)) ^ 2 ∣ P₀ := by
    simpa only [map_zero, sub_zero] using
      X_sq_dvd_charPolyPhi_zero gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p)
        (symmRatio_rowSum p) (symmRatio_rowSum p)
  have hle : 2 ≤ P₀.rootMultiplicity 0 := (Polynomial.le_rootMultiplicity_iff hP₀_ne).2 hdvd2
  have hnotdvd3 : ¬ (X - C (0 : ℂ)) ^ 3 ∣ P₀ := by
    intro h3
    simp only [map_zero, sub_zero] at h3
    rcases h3 with ⟨Q, hQ⟩
    have hc2 : P₀.coeff 2 = 0 := by
      rw [hQ, Polynomial.coeff_X_pow_mul']
      simp
    have hc2_ne : P₀.coeff 2 ≠ 0 := by
      rw [← symmCharPolyCoeffTaylor_zero gx gv 2]
      exact symmCharPolyCoeffTaylor_two_zero_ne_zero gx gv hgx
    exact hc2_ne hc2
  have hlt : P₀.rootMultiplicity 0 < 3 := by
    by_contra hge
    exact hnotdvd3 ((Polynomial.le_rootMultiplicity_iff hP₀_ne).1 (not_lt.mp hge))
  omega

/-- Ratio `a_{02} / a_{20} = 1 / (2 p^2 Avg(1 / g_x^{(k)}))` in the symmetric coupling regime when
`0 < g_x^{(α)}` for all `α`. -/
theorem symm_a02_div_a20 {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ) (hgx : ∀ α, 0 < gx α) :
    symmCharPolyCoeffTaylor gx gv 0 2 / symmCharPolyCoeffTaylor gx gv 2 0 =
      1 / (2 * (p : ℂ) ^ 2 * ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ)) := by
  rw [symmCharPolyCoeffTaylor_zero_two,
    symmCharPolyCoeffTaylor_two_zero_avg gx gv (fun α ↦ (hgx α).ne')]
  have hp_pos : 0 < p := NeZero.pos p
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hprod_ne : (∏ α : Fin p, (gx α : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α _ ↦ Complex.ofReal_ne_zero.mpr (hgx α).ne'
  have havg_ne : ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (agentAvg_inv_pos hgx).ne'
  have hpow : (2⁻¹ : ℂ) ^ p = (2⁻¹ : ℂ) ^ (p - 1) * (2⁻¹ : ℂ) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
  rw [hpow]
  field_simp [hp_ne, hprod_ne, havg_ne]

/-- Squared first derivative `(γ'(0))^2 = -1 / (2 p^2 Avg(1 / g_x^{(k)}))` of any `C^3` zero-locus
branch `γ` in the symmetric coupling regime. -/
theorem symm_zeroLocus_first_deriv_sq {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, 0 < gx α) {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
        0) :
    (deriv γ 0) ^ 2 = -(1 / (2 * (p : ℂ) ^ 2 * ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ))) := by
  have ha11 :
      charPolyCoeffTaylor gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 1 1 =
        0 := by
    rw [← symmCharPolyCoeffTaylor_def]
    exact symmCharPolyCoeffTaylor_eq_zero_of_odd gx gv 1 odd_one
  have ha20_ne :
      charPolyCoeffTaylor gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 2 0 ≠
        0 := by
    rw [← symmCharPolyCoeffTaylor_def]
    exact symmCharPolyCoeffTaylor_two_zero_ne_zero gx gv hgx
  rw [charPolyPhi_zeroLocus_deriv_sq gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p)
    (symmRatio_rowSum p) (symmRatio_rowSum p) hγ hγ0 hzero ha11 ha20_ne, neg_div,
    ← symmCharPolyCoeffTaylor_def, ← symmCharPolyCoeffTaylor_def]
  exact congrArg Neg.neg (symm_a02_div_a20 gx gv hgx)

/-- First derivative formula `γ'(0) = ± (i / p) sqrt(1 / (2 Avg(1 / g_x^{(k)})))` for any `C^3`
zero-locus branch `γ` in the symmetric coupling regime. -/
theorem symm_zeroLocus_first_deriv {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, 0 < gx α) {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
        0) :
    deriv γ 0 =
        (Complex.I / (p : ℂ)) *
          ((Real.sqrt (1 / (2 * agentAvg (fun k ↦ 1 / gx k))) : ℝ) : ℂ) ∨
      deriv γ 0 =
        -((Complex.I / (p : ℂ)) *
          ((Real.sqrt (1 / (2 * agentAvg (fun k ↦ 1 / gx k))) : ℝ) : ℂ)) := by
  have hsq := symm_zeroLocus_first_deriv_sq gx gv hgx hγ hγ0 hzero
  let c₁ := symmWaveSpeed gx
  let w₀ : ℂ := (Complex.I / (p : ℂ)) * (c₁ : ℂ)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have havg_ne : ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (agentAvg_inv_pos hgx).ne'
  have hc₁_sq : (c₁ : ℂ) ^ 2 = 1 / (2 * ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ)) := by
    have h : c₁ ^ 2 = 1 / (2 * agentAvg (fun k ↦ 1 / gx k)) :=
      Real.sq_sqrt (one_div_pos.mpr (mul_pos two_pos (agentAvg_inv_pos hgx))).le
    exact_mod_cast h
  have hw₀_sq : w₀ ^ 2 = -(1 / (2 * (p : ℂ) ^ 2 * ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ))) := by
    dsimp only [w₀]
    rw [mul_pow, div_pow, Complex.I_sq, hc₁_sq]
    field_simp [hp_ne, havg_ne]
  have hdiff : (deriv γ 0 - w₀) * (deriv γ 0 + w₀) = 0 := by
    calc
      (deriv γ 0 - w₀) * (deriv γ 0 + w₀) = (deriv γ 0) ^ 2 - w₀ ^ 2 := by ring
      _ = 0 := by rw [hsq, hw₀_sq, sub_self]
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- Second derivative formula
`γ''(0) = -Avg(g_v^{(k)} / (g_x^{(k)})^2) / (2 (p Avg(1 / g_x^{(k)}))^2)` for any `C^3`
zero-locus branch `γ` in the symmetric coupling regime. -/
theorem symm_zeroLocus_second_deriv {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, 0 < gx α) {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
        0) :
    iteratedDeriv 2 γ 0 =
      -((agentAvg (fun k ↦ gv k / (gx k * gx k)) : ℝ) : ℂ) /
        (2 * ((p : ℂ) * ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ)) ^ 2) := by
  have hp_pos : 0 < p := NeZero.pos p
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hgx_ne : ∀ α, gx α ≠ 0 := fun α ↦ (hgx α).ne'
  have hprod_ne : (∏ α : Fin p, (gx α : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α _ ↦ Complex.ofReal_ne_zero.mpr (hgx_ne α)
  have havg_ne : ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (agentAvg_inv_pos hgx).ne'
  have ha11 :
      charPolyCoeffTaylor gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 1 1 =
        0 := by
    rw [← symmCharPolyCoeffTaylor_def]
    exact symmCharPolyCoeffTaylor_eq_zero_of_odd gx gv 1 odd_one
  have ha21 :
      charPolyCoeffTaylor gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 2 1 =
        0 := by
    rw [← symmCharPolyCoeffTaylor_def]
    exact symmCharPolyCoeffTaylor_eq_zero_of_odd gx gv 2 odd_one
  have ha03 :
      charPolyCoeffTaylor gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 0 3 =
        0 := by
    rw [← symmCharPolyCoeffTaylor_def]
    exact symmCharPolyCoeffTaylor_eq_zero_of_odd gx gv 0 (by decide : Odd 3)
  have ha20_ne :
      charPolyCoeffTaylor gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 2 0 ≠
        0 := by
    rw [← symmCharPolyCoeffTaylor_def, symmCharPolyCoeffTaylor_two_zero_avg gx gv hgx_ne]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp_ne)
      (pow_ne_zero _ (by norm_num))) hprod_ne) havg_ne
  have hsq := symm_zeroLocus_first_deriv_sq gx gv hgx hγ hγ0 hzero
  have hγ1_ne : deriv γ 0 ≠ 0 := by
    intro h0
    rw [h0, sq, zero_mul] at hsq
    have hrhs : -(1 / (2 * (p : ℂ) ^ 2 * ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ))) ≠ 0 := by
      exact neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 hp_ne)) havg_ne))
    exact hrhs hsq.symm
  rw [charPolyPhi_zeroLocus_second_deriv gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio
      p)
    (symmRatio_rowSum p) (symmRatio_rowSum p) hγ hγ0 hzero ha11 ha20_ne hγ1_ne, ha21, ha03]
  have hcubic : (deriv γ 0) ^ 3 = (deriv γ 0) ^ 2 * deriv γ 0 := by ring
  simp only [zero_mul, add_zero]
  rw [hcubic,
    show charPolyCoeffTaylor gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 3 0 *
        ((deriv γ 0) ^ 2 * deriv γ 0) +
      charPolyCoeffTaylor gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 1 2 *
        deriv γ 0 =
      (charPolyCoeffTaylor gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 3 0 *
        (deriv γ 0) ^ 2 +
        charPolyCoeffTaylor gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 1 2) *
        deriv γ 0 by ring,
    neg_div, mul_div_mul_right _ _ hγ1_ne, ← symmCharPolyCoeffTaylor_def,
    ← symmCharPolyCoeffTaylor_def, ← symmCharPolyCoeffTaylor_def, hsq,
    symmCharPolyCoeffTaylor_three_zero gx gv hgx_ne,
    symmCharPolyCoeffTaylor_one_two gx gv hgx_ne,
    symmCharPolyCoeffTaylor_two_zero_avg gx gv hgx_ne]
  have hsum_inv :
      (∑ k : Fin p, (1 : ℂ) / (gx k : ℂ)) =
        (p : ℂ) * ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ) := by
    rw [agentAvg_def]
    push_cast
    field_simp [hp_ne]
  have hsum_sq :
      (∑ k : Fin p, (gv k : ℂ) / ((gx k : ℂ) * (gx k : ℂ))) =
        (p : ℂ) * ((agentAvg (fun k ↦ gv k / (gx k * gx k)) : ℝ) : ℂ) := by
    rw [agentAvg_def]
    push_cast
    field_simp [hp_ne]
  have hpow : (2⁻¹ : ℂ) ^ p = (2⁻¹ : ℂ) ^ (p - 1) * (2⁻¹ : ℂ) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
  rw [hsum_inv, hsum_sq, hpow]
  field_simp [hp_ne, hprod_ne, havg_ne]
  ring

/-- The first derivative `γ'(0)` of any symmetric zero-locus branch is purely imaginary
(`Re(γ'(0)) = 0`). -/
theorem symm_zeroLocus_first_deriv_re_eq_zero {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, 0 < gx α) {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
        0) :
    (deriv γ 0).re = 0 := by
  rcases symm_zeroLocus_first_deriv gx gv hgx hγ hγ0 hzero with h | h <;> rw [h] <;>
    simp [div_eq_mul_inv]

private lemma symm_zeroLocus_second_deriv_ofReal {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, 0 < gx α) {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
        0) :
    iteratedDeriv 2 γ 0 =
      ((-agentAvg (fun k ↦ gv k / (gx k * gx k)) /
        (2 * ((p : ℝ) * agentAvg (fun k ↦ 1 / gx k)) ^ 2) : ℝ) : ℂ) := by
  rw [symm_zeroLocus_second_deriv gx gv hgx hγ hγ0 hzero]
  push_cast
  rfl

/-- The second derivative `γ''(0)` of any symmetric zero-locus branch is real (`Im(γ''(0)) = 0`). -/
theorem symm_zeroLocus_second_deriv_im_eq_zero {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, 0 < gx α) {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
        0) :
    (iteratedDeriv 2 γ 0).im = 0 := by
  rw [symm_zeroLocus_second_deriv_ofReal gx gv hgx hγ hγ0 hzero, Complex.ofReal_im]

/-- Non-positivity `Re(γ''(0)) ≤ 0` of the second derivative whenever `0 ≤ g_v^{(α)}` for all
`α`. -/
theorem symm_zeroLocus_second_deriv_re_nonpos {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, 0 < gx α) (hgv : ∀ α, 0 ≤ gv α) {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0)
    (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
        0) :
    (iteratedDeriv 2 γ 0).re ≤ 0 := by
  rw [symm_zeroLocus_second_deriv_ofReal gx gv hgx hγ hγ0 hzero, Complex.ofReal_re, neg_div,
    Right.neg_nonpos_iff]
  have hnum : 0 ≤ agentAvg (fun k ↦ gv k / (gx k * gx k)) := by
    rw [agentAvg_def]
    exact div_nonneg (Finset.sum_nonneg fun k _ ↦ div_nonneg (hgv k) (mul_self_nonneg _))
      (Nat.cast_nonneg p)
  exact div_nonneg hnum (by positivity)

/-- Strict negativity `Re(γ''(0)) < 0` of the second derivative whenever `0 ≤ g_v^{(α)}` and at
least one `0 < g_v^{(α₀)}`. -/
theorem symm_zeroLocus_second_deriv_re_neg {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, 0 < gx α) (hgv : ∀ α, 0 ≤ gv α) (hgv_pos : ∃ α, 0 < gv α)
    {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
        0) :
    (iteratedDeriv 2 γ 0).re < 0 := by
  rw [symm_zeroLocus_second_deriv_ofReal gx gv hgx hγ hγ0 hzero, Complex.ofReal_re, neg_div,
    Right.neg_neg_iff]
  obtain ⟨α₀, hα₀⟩ := hgv_pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hnum : 0 < agentAvg (fun k ↦ gv k / (gx k * gx k)) := by
    rw [agentAvg_def]
    have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin p)), 0 ≤ gv k / (gx k * gx k) :=
      fun k _ ↦ div_nonneg (hgv k) (mul_pos (hgx k) (hgx k)).le
    have hterm_pos : 0 < gv α₀ / (gx α₀ * gx α₀) :=
      div_pos hα₀ (mul_pos (hgx α₀) (hgx α₀))
    exact div_pos (lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn (Finset.mem_univ α₀))) hp
  have hden : 0 < 2 * ((p : ℝ) * agentAvg (fun k ↦ 1 / gx k)) ^ 2 :=
    mul_pos two_pos (sq_pos_of_pos (mul_pos hp (agentAvg_inv_pos hgx)))
  exact div_pos hnum hden

/-- Identity `c_1 = p ‖γ'(0)‖` relating the signal velocity `c_1` to the first derivative of a
symmetric zero-locus branch. -/
theorem symmWaveSpeed_eq_norm_deriv {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, 0 < gx α) {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
        0) :
    symmWaveSpeed gx = (p : ℝ) * ‖deriv γ 0‖ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hc₁_nn : 0 ≤ symmWaveSpeed gx := (symmWaveSpeed_pos hgx).le
  have hnorm : ‖(Complex.I / (p : ℂ)) * ((symmWaveSpeed gx : ℝ) : ℂ)‖ =
      symmWaveSpeed gx / (p : ℝ) := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_natCast, Complex.norm_of_nonneg hc₁_nn]
    ring
  rcases symm_zeroLocus_first_deriv gx gv hgx hγ hγ0 hzero with h | h <;>
    rw [h] <;> simp only [norm_neg, symmWaveSpeed_def] at hnorm ⊢ <;>
    rw [hnorm, mul_div_cancel₀ _ hp_pos.ne']

/-- Identity `c_2 = (1 / 2) p^2 ‖γ''(0)‖` relating the dispersion coefficient `c_2` to the
second derivative of a symmetric zero-locus branch when `0 ≤ g_v^{(α)}`. -/
theorem symmDispersionCoeff_eq_half_norm_second_deriv {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, 0 < gx α) (hgv : ∀ α, 0 ≤ gv α) {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0)
    (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
        0) :
    symmDispersionCoeff gx gv = (1 / 2 : ℝ) * (p : ℝ) ^ 2 * ‖iteratedDeriv 2 γ 0‖ := by
  rw [symm_zeroLocus_second_deriv gx gv hgx hγ hγ0 hzero, symmDispersionCoeff_def]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hnum_nn : 0 ≤ agentAvg (fun k ↦ gv k / (gx k * gx k)) := by
    rw [agentAvg_def]
    exact div_nonneg (Finset.sum_nonneg fun k _ ↦ div_nonneg (hgv k) (mul_self_nonneg _))
      (Nat.cast_nonneg p)
  have hden_pos : 0 < 2 * ((p : ℝ) * agentAvg (fun k ↦ 1 / gx k)) ^ 2 :=
    mul_pos two_pos (sq_pos_of_pos (mul_pos hp_pos (agentAvg_inv_pos hgx)))
  have hcoe :
      -((agentAvg (fun k ↦ gv k / (gx k * gx k)) : ℝ) : ℂ) /
          (2 * ((p : ℂ) * ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ)) ^ 2) =
        ((-agentAvg (fun k ↦ gv k / (gx k * gx k)) /
          (2 * ((p : ℝ) * agentAvg (fun k ↦ 1 / gx k)) ^ 2) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcoe, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hnum_nn,
    abs_of_pos hden_pos]
  field_simp [hp_pos.ne', (agentAvg_inv_pos hgx).ne']

/-- Unconditional counterexample on genuine parameters (`p = 1`, `g_x = ![1]`, `g_v = ![1]`,
`γ` a smooth zero-locus branch through `(0, 0)`) showing `c_2 ≠ p^2 ‖γ''(0)‖`. -/
theorem exists_symmDispersionCoeff_ne_sq_norm_second_deriv :
    ∃ γ : ℝ → ℂ, ContDiffAt ℝ 3 γ 0 ∧ γ 0 = 0 ∧
      (∀ᶠ φ in 𝓝 (0 : ℝ),
        (charPolyPhi (![(1 : ℝ)]) (![(1 : ℝ)]) (symmRatio 1) (symmRatio 1) (symmRatio 1)
          (symmRatio 1) φ).eval (γ φ) = 0) ∧
      symmDispersionCoeff (![(1 : ℝ)]) (![(1 : ℝ)]) ≠
        ((1 : ℕ) : ℝ) ^ 2 * ‖iteratedDeriv 2 γ 0‖ := by
  obtain ⟨γ, hγ_inf, hγ0, hzero, _⟩ :=
    exists_symm_zeroLocus_branch (![(1 : ℝ)]) (![(1 : ℝ)]) (fun _ ↦ by simp) (Or.inl rfl)
  have hγ3 : ContDiffAt ℝ 3 γ 0 := hγ_inf.of_le le_top
  refine ⟨γ, hγ3, hγ0, hzero, ?_⟩
  have heq := symmDispersionCoeff_eq_half_norm_second_deriv (![(1 : ℝ)]) (![(1 : ℝ)])
    (fun _ ↦ by simp) (fun _ ↦ by simp) hγ3 hγ0 hzero
  have hc2 : symmDispersionCoeff (![(1 : ℝ)]) (![(1 : ℝ)]) = 1 / 4 := by
    simp [symmDispersionCoeff_def, agentAvg_def]
    norm_num
  intro ha
  norm_num at heq ha
  linarith

/-- Closed-form second-order Taylor polynomial `γ'(0) φ + (1 / 2) γ''(0) φ^2` in powers of `φ / p`
for any `C^3` symmetric zero-locus branch `γ`. -/
theorem symm_zeroLocus_taylor_polynomial_eq {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, 0 < gx α) {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
        0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ φ : ℝ,
      deriv γ 0 * (φ : ℂ) + (1 / 2 : ℂ) * iteratedDeriv 2 γ 0 * (φ : ℂ) ^ 2 =
        (s : ℂ) * Complex.I *
            ((Real.sqrt (1 / (2 * agentAvg (fun k ↦ 1 / gx k))) : ℝ) : ℂ) *
            ((φ : ℂ) / (p : ℂ)) -
          (((agentAvg (fun k ↦ gv k / (gx k * gx k)) : ℝ) : ℂ) /
            ((2 * ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ)) ^ 2)) *
            (((φ : ℂ) / (p : ℂ)) ^ 2) := by
  have h2 := symm_zeroLocus_second_deriv gx gv hgx hγ hγ0 hzero
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have havg_ne : ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (agentAvg_inv_pos hgx).ne'
  rcases symm_zeroLocus_first_deriv gx gv hgx hγ hγ0 hzero with h1 | h1
  · refine ⟨1, Or.inl rfl, fun φ ↦ ?_⟩
    rw [h1, h2]
    push_cast
    field_simp [hp_ne, havg_ne]
    ring
  · refine ⟨-1, Or.inr rfl, fun φ ↦ ?_⟩
    rw [h1, h2]
    push_cast
    field_simp [hp_ne, havg_ne]
    ring

/-- Asymptotic second-order Taylor remainder `γ(φ) - (γ'(0) φ + (1 / 2) γ''(0) φ^2) = o(φ^2)` as
`φ → 0` for any `C^3` curve `γ` with `γ(0) = 0`. -/
theorem symm_zeroLocus_hasLittleO_remainder {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0) :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun φ : ℝ ↦ γ φ - (deriv γ 0 * (φ : ℂ) + (1 / 2 : ℂ) * iteratedDeriv 2 γ 0 * (φ : ℂ) ^ 2))
      (fun φ : ℝ ↦ φ ^ 2) := by
  have hγ1_cd : ContDiffAt ℝ 2 (deriv γ) 0 :=
    (hγ.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hγ_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ t := by
    filter_upwards [hγ.eventually (by norm_num)] with t ht
    exact ht.differentiableAt (by norm_num)
  have hγ2_hasDeriv : HasDerivAt (deriv γ) (iteratedDeriv 2 γ 0) 0 := by
    have h : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 :=
      (hγ1_cd.differentiableAt (by norm_num)).hasDerivAt
    have heq : deriv (deriv γ) 0 = iteratedDeriv 2 γ 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [heq] at h
  let ψ : ℝ → ℂ := fun φ ↦
    γ φ - (deriv γ 0 * (φ : ℂ) + (1 / 2 : ℂ) * iteratedDeriv 2 γ 0 * (φ : ℂ) ^ 2)
  have hψ_deriv : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt ψ (deriv γ t - deriv γ 0 - iteratedDeriv 2 γ 0 * (t : ℂ)) t := by
    filter_upwards [hγ_diff] with t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ deriv γ 0 * (s : ℂ) +
        (1 / 2 : ℂ) * iteratedDeriv 2 γ 0 * (s : ℂ) ^ 2)
        (deriv γ 0 + iteratedDeriv 2 γ 0 * (t : ℂ)) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have hsq : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (t : ℂ) ^ 1 * 1) t := by
        convert (hasDerivAt_pow 2 (t : ℂ)).scomp t hs using 1
        · rfl
        · simp
      have h := (hs.const_mul (deriv γ 0)).add (hsq.const_mul ((1 / 2 : ℂ) * iteratedDeriv 2 γ 0))
      convert h using 1
      ring
    convert ht.hasDerivAt.sub hlin using 1
    ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlittle := hγ2_hasDeriv.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlittle
  have hev_g : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖deriv γ t - deriv γ 0 - iteratedDeriv 2 γ 0 * (t : ℂ)‖ ≤ c * ‖t‖ := by
    filter_upwards [hlittle hc] with t ht
    simpa [Complex.real_smul, sub_zero, mul_comm] using ht
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp (hψ_deriv.and hev_g)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun φ hφ ↦ ?_⟩
  let I := Set.Icc (min (0 : ℝ) φ) (max (0 : ℝ) φ)
  have hφ_abs : |φ| < δ := by simpa [Real.dist_eq, sub_zero] using hφ
  have hseg : ∀ t ∈ I,
      HasDerivWithinAt ψ (deriv γ t - deriv γ 0 - iteratedDeriv 2 γ 0 * (t : ℂ)) I t ∧
        ‖deriv γ t - deriv γ 0 - iteratedDeriv 2 γ 0 * (t : ℂ)‖ ≤ c * |φ| := by
    intro t ht
    have htabs : |t| ≤ |φ| := by
      rcases le_total (0 : ℝ) φ with h0φ | hφ0
      · have ht0 : 0 ≤ t := by simpa [I, min_eq_left h0φ] using ht.1
        have htφ : t ≤ φ := by simpa [I, max_eq_right h0φ] using ht.2
        rw [abs_of_nonneg ht0, abs_of_nonneg h0φ]
        exact htφ
      · have htφ : φ ≤ t := by simpa [I, min_eq_right hφ0] using ht.1
        have ht0 : t ≤ 0 := by simpa [I, max_eq_left hφ0] using ht.2
        rw [abs_of_nonpos ht0, abs_of_nonpos hφ0]
        linarith
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact htabs.trans_lt hφ_abs
    have hpair := hδ_ball ht_dist
    exact ⟨hpair.1.hasDerivWithinAt, hpair.2.trans (mul_le_mul_of_nonneg_left htabs hc.le)⟩
  have h0I : (0 : ℝ) ∈ I := ⟨min_le_left 0 φ, le_max_left 0 φ⟩
  have hφI : φ ∈ I := ⟨min_le_right 0 φ, le_max_right 0 φ⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hseg t ht).1) (fun t ht ↦ (hseg t ht).2) (convex_Icc _ _) h0I hφI
  have hψ0 : ψ 0 = 0 := by simp [ψ, hγ0]
  rw [hψ0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
  dsimp only [ψ] at hmvt
  calc
    ‖γ φ - (deriv γ 0 * (φ : ℂ) + (1 / 2 : ℂ) * iteratedDeriv 2 γ 0 * (φ : ℂ) ^ 2)‖ ≤
        c * |φ| * |φ| := hmvt
    _ = c * ‖φ ^ 2‖ := by rw [Real.norm_eq_abs, abs_pow, sq]; ring

/-- Second-order asymptotic expansion of any `C^3` symmetric zero-locus branch `γ` at `φ = 0` in
powers of `φ / p` up to `o(φ^2)`. -/
theorem symm_zeroLocus_second_order_approx {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, 0 < gx α) {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
        0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Asymptotics.IsLittleO (𝓝 (0 : ℝ))
        (fun φ : ℝ ↦ γ φ -
          ((s : ℂ) * Complex.I *
              ((Real.sqrt (1 / (2 * agentAvg (fun k ↦ 1 / gx k))) : ℝ) : ℂ) *
              ((φ : ℂ) / (p : ℂ)) -
            (((agentAvg (fun k ↦ gv k / (gx k * gx k)) : ℝ) : ℂ) /
              ((2 * ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ)) ^ 2)) *
              (((φ : ℂ) / (p : ℂ)) ^ 2)))
        (fun φ : ℝ ↦ φ ^ 2) := by
  obtain ⟨s, hs, htaylor⟩ := symm_zeroLocus_taylor_polynomial_eq gx gv hgx hγ hγ0 hzero
  refine ⟨s, hs, ?_⟩
  simpa only [← htaylor] using symm_zeroLocus_hasLittleO_remainder hγ hγ0

/-- Specialization of the second-order Taylor polynomial of a `C^3` symmetric zero-locus branch `γ`
at the discrete wave-number `φ = 2 π m / q`, matching `symmModeApprox gx gv q m s`. -/
theorem symm_zeroLocus_taylor_polynomial_at_mode_eq_symmModeApprox {p : ℕ} [NeZero p]
    (gx gv : Fin p → ℝ) (hgx : ∀ α, 0 < gx α) {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0)
    (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
        0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ (q m : ℕ),
      deriv γ 0 * ((2 * Real.pi * m / q : ℝ) : ℂ) +
          (1 / 2 : ℂ) * iteratedDeriv 2 γ 0 * ((2 * Real.pi * m / q : ℝ) : ℂ) ^ 2 =
        symmModeApprox gx gv q m s := by
  obtain ⟨s, hs, htaylor⟩ := symm_zeroLocus_taylor_polynomial_eq gx gv hgx hγ hγ0 hzero
  refine ⟨s, hs, fun q m ↦ ?_⟩
  rw [htaylor (2 * Real.pi * m / q), symmModeApprox_def, symmWaveSpeed_def, symmDispersionCoeff_def]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have havg_ne : ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (agentAvg_inv_pos hgx).ne'
  by_cases hq : q = 0
  · subst hq
    simp
  · have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    push_cast
    field_simp [hp_ne, hq_ne, havg_ne]

end SecondOrderExpansion

end Papers.arxiv_2102_09020
