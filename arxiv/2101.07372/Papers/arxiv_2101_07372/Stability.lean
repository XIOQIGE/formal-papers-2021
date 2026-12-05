module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik A Dawi, Jose J Munoz, "Stability
   bounds of a delay visco-elastic rheological model with substrate friction", arXiv:2101.07372
   (v1), https://arxiv.org/abs/2101.07372. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07372.Characteristic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic

/-!
# Analytical Stability Theorem, Spectral Gap, and Modal Convergence

This module proves Proposition 1 of Dawi and Muñoz (`arXiv:2101.07372v1`, Section 3.1): whenever
`k₁, k₂, η, γ > 0`, `τ ≥ 0`, and `k₁ + k₂ - γ η - k₁ γ τ > 0`, all roots of the characteristic
quasipolynomial `f(m)` lie strictly in the open left half-plane `Re(m) < 0`. It further proves the
existence of a uniform spectral gap `Re(m) ≤ -σ < 0`, exponential convergence of all modal
solutions to the equilibrium `(l₀, l₀)ᵀ`, non-necessity of Proposition 1 at strictly positive
delay, and parameter monotonicity of the stability margin.

## Main declarations

- `Papers.arxiv_2101_07372.norm_lt_of_charFun_eq_zero_of_re_nonneg`: uniform a priori norm bound
  for any characteristic root in the closed right half-plane `Re(m) ≥ 0`.
- `Papers.arxiv_2101_07372.charFun_zero_delay_re_neg`: Hurwitz stability at zero delay `τ = 0`.
- `Papers.arxiv_2101_07372.charFun_re_neg_of_stabilityMargin_pos`: main stability theorem
  (Proposition 1): `k₁ + k₂ - γ η - k₁ γ τ > 0 → ∀ m, charFun k₁ k₂ η γ τ m = 0 → m.re < 0`.
- `Papers.arxiv_2101_07372.exists_stable_pos_delay_with_neg_stabilityMargin`: proof that
  Proposition 1 is sufficient but not necessary even for strictly positive delay `τ > 0`.
- `Papers.arxiv_2101_07372.exists_spectral_gap_of_stabilityMargin_pos`: uniform spectral abscissa
  bound `∃ σ > 0, ∀ m, charFun k₁ k₂ η γ τ m = 0 → m.re ≤ -σ`.
- `Papers.arxiv_2101_07372.tendsto_steady_state_of_modal_solution`: exponential convergence of
  characteristic exponential-mode solutions to `(l₀, l₀)ᵀ`.

## Source correspondence

- `MalikMunoz_DDE.tex` Section 3.1, Proposition 1 (``, ``,
  ``).

## Formalization Notes

- None.
-/

namespace Papers.arxiv_2101_07372

@[expose] public section

/-- Upper bound radius `(k₁ + k₂) / η + γ + (γ * k₁) / η + 1` enclosing all possible
right-half-plane roots of the characteristic quasipolynomial. -/
noncomputable def rightHalfPlaneRootBound (k₁ k₂ η γ : ℝ) : ℝ :=
  (k₁ + k₂) / η + γ + (γ * k₁) / η + 1

theorem rightHalfPlaneRootBound_def (k₁ k₂ η γ : ℝ) :
    rightHalfPlaneRootBound k₁ k₂ η γ = (k₁ + k₂) / η + γ + (γ * k₁) / η + 1 :=
  rfl

@[simp]
theorem rightHalfPlaneRootBound_apply (k₁ k₂ η γ : ℝ) :
    rightHalfPlaneRootBound k₁ k₂ η γ = (k₁ + k₂) / η + γ + (γ * k₁) / η + 1 :=
  rfl

theorem rightHalfPlaneRootBound_pos {k₁ k₂ η γ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hγ : 0 < γ) :
    0 < rightHalfPlaneRootBound k₁ k₂ η γ := by
  simp only [rightHalfPlaneRootBound_apply]
  have h1 : 0 < (k₁ + k₂) / η := div_pos (add_pos hk₁ hk₂) hη
  have h2 : 0 < (γ * k₁) / η := div_pos (mul_pos hγ hk₁) hη
  linarith

/-- Every root `m` of `charFun` in the closed right half-plane `m.re ≥ 0` satisfies
`‖m‖ < rightHalfPlaneRootBound k₁ k₂ η γ`. -/
theorem norm_lt_of_charFun_eq_zero_of_re_nonneg {k₁ k₂ η γ τ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    {m : ℂ} (hre : 0 ≤ m.re) (hroot : charFun k₁ k₂ η γ τ m = 0) :
    ‖m‖ < rightHalfPlaneRootBound k₁ k₂ η γ := by
  have hsq : m ^ 2 = -((((k₁ + k₂) / η : ℝ) : ℂ) * m +
      ((γ : ℂ) * m + (((γ * k₁) / η : ℝ) : ℂ)) * Complex.exp (-m * (τ : ℂ))) := by
    simp only [charFun_apply] at hroot
    linear_combination hroot
  have hexp_le : ‖Complex.exp (-m * (τ : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have harg_re : (-m * (τ : ℂ)).re ≤ 0 := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      nlinarith
    exact Real.exp_le_one_iff.mpr harg_re
  have h1 : 0 ≤ (k₁ + k₂) / η := (div_pos (add_pos hk₁ hk₂) hη).le
  have h2 : 0 ≤ (γ * k₁) / η := (div_pos (mul_pos hγ hk₁) hη).le
  have hnorm_sq : ‖m‖ ^ 2 ≤ ((k₁ + k₂) / η + γ) * ‖m‖ + (γ * k₁) / η := by
    calc
      ‖m‖ ^ 2 = ‖m ^ 2‖ := by rw [norm_pow]
      _ = ‖(((k₁ + k₂) / η : ℝ) : ℂ) * m +
            ((γ : ℂ) * m + (((γ * k₁) / η : ℝ) : ℂ)) * Complex.exp (-m * (τ : ℂ))‖ := by
          rw [hsq, norm_neg]
      _ ≤ ‖(((k₁ + k₂) / η : ℝ) : ℂ) * m‖ +
            ‖((γ : ℂ) * m + (((γ * k₁) / η : ℝ) : ℂ)) * Complex.exp (-m * (τ : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ ((k₁ + k₂) / η) * ‖m‖ + (γ * ‖m‖ + (γ * k₁) / η) * 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1, norm_mul]
          refine add_le_add_right ?_ _
          have hlin : ‖(γ : ℂ) * m + (((γ * k₁) / η : ℝ) : ℂ)‖ ≤ γ * ‖m‖ + (γ * k₁) / η := by
            calc
              ‖(γ : ℂ) * m + (((γ * k₁) / η : ℝ) : ℂ)‖
                  ≤ ‖(γ : ℂ) * m‖ + ‖(((γ * k₁) / η : ℝ) : ℂ)‖ := norm_add_le _ _
              _ = γ * ‖m‖ + (γ * k₁) / η := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le,
                    Complex.norm_real, Real.norm_of_nonneg h2]
          exact mul_le_mul hlin hexp_le (norm_nonneg _) (by positivity)
      _ = ((k₁ + k₂) / η + γ) * ‖m‖ + (γ * k₁) / η := by ring
  by_contra hnot
  push Not at hnot
  unfold rightHalfPlaneRootBound at hnot
  have hm_ge_one : 1 ≤ ‖m‖ := by linarith
  have hm_le_sq : ‖m‖ ≤ ‖m‖ ^ 2 := by nlinarith
  have hlin_lt : ((k₁ + k₂) / η + γ) * ‖m‖ + (γ * k₁) / η <
      ((k₁ + k₂) / η + γ + (γ * k₁) / η + 1) * ‖m‖ := by
    nlinarith
  nlinarith

/-- At zero delay `τ = 0`, every characteristic root satisfies `m.re < 0`. -/
theorem charFun_zero_delay_re_neg {k₁ k₂ η γ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hγ : 0 < γ)
    {m : ℂ} (hroot : charFun k₁ k₂ η γ 0 m = 0) :
    m.re < 0 := by
  by_contra hnot
  push Not at hnot
  have hm : m = (m.re : ℂ) + (m.im : ℂ) * Complex.I := (Complex.re_add_im m).symm
  have hre_eq : (charFun k₁ k₂ η γ 0 ((m.re : ℂ) + (m.im : ℂ) * Complex.I)).re = 0 := by
    rw [← hm, hroot, Complex.zero_re]
  have him_eq : (charFun k₁ k₂ η γ 0 ((m.re : ℂ) + (m.im : ℂ) * Complex.I)).im = 0 := by
    rw [← hm, hroot, Complex.zero_im]
  rw [charFun_re] at hre_eq
  rw [charFun_im] at him_eq
  simp only [mul_zero, Real.exp_zero, mul_one, Real.cos_zero, Real.sin_zero] at hre_eq him_eq
  have hcoeff : 0 < 2 * m.re + (k₁ + k₂) / η + γ := by
    have hdiv : 0 < (k₁ + k₂) / η := div_pos (add_pos hk₁ hk₂) hη
    linarith
  have him_prod : (2 * m.re + (k₁ + k₂) / η + γ) * m.im = 0 := by linarith
  have him_zero : m.im = 0 := (mul_eq_zero.mp him_prod).resolve_left hcoeff.ne'
  rw [him_zero] at hre_eq
  have hpos1 : 0 < (k₁ + k₂) / η := div_pos (add_pos hk₁ hk₂) hη
  have hpos2 : 0 < γ * (k₁ / η) := mul_pos hγ (div_pos hk₁ hη)
  nlinarith

private lemma stabilityMargin_mono_delay {k₁ k₂ η γ τ s : ℝ}
    (hk₁ : 0 < k₁) (hγ : 0 < γ) (hτ : 0 ≤ τ) (hs : s ≤ 1) :
    stabilityMargin k₁ k₂ η γ τ ≤ stabilityMargin k₁ k₂ η γ (s * τ) := by
  simp only [stabilityMargin_apply]
  have h1 : k₁ * γ * (s * τ) ≤ k₁ * γ * τ :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hτ hs) (mul_pos hk₁ hγ).le
  linarith

private lemma charFun_diff_norm_le {k₁ k₂ η γ τ R₀ s₁ s₂ : ℝ}
    (hk₁ : 0 < k₁) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    {z : ℂ} (hzre : 0 ≤ z.re) (hznorm : ‖z‖ ≤ 2 * R₀) :
    ‖charFun k₁ k₂ η γ (s₁ * τ) z - charFun k₁ k₂ η γ (s₂ * τ) z‖ ≤
      (γ * (2 * R₀) + (γ * k₁) / η) * (2 * R₀ * τ) * |s₁ - s₂| := by
  have hdiff : charFun k₁ k₂ η γ (s₁ * τ) z - charFun k₁ k₂ η γ (s₂ * τ) z =
      ((γ : ℂ) * z + (((γ * k₁) / η : ℝ) : ℂ)) *
        (Complex.exp (-z * ((s₁ * τ : ℝ) : ℂ)) - Complex.exp (-z * ((s₂ * τ : ℝ) : ℂ))) := by
    simp only [charFun_apply]
    ring
  rw [hdiff, norm_mul]
  have h1 : 0 ≤ (γ * k₁) / η := (div_pos (mul_pos hγ hk₁) hη).le
  have hpref : ‖(γ : ℂ) * z + (((γ * k₁) / η : ℝ) : ℂ)‖ ≤ γ * (2 * R₀) + (γ * k₁) / η := by
    calc
      ‖(γ : ℂ) * z + (((γ * k₁) / η : ℝ) : ℂ)‖
          ≤ ‖(γ : ℂ) * z‖ + ‖(((γ * k₁) / η : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = γ * ‖z‖ + (γ * k₁) / η := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le,
            Complex.norm_real, Real.norm_of_nonneg h1]
      _ ≤ γ * (2 * R₀) + (γ * k₁) / η := by nlinarith
  have hconv : Convex ℝ {w : ℂ | w.re ≤ 0} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    nlinarith
  have hw1 : -z * ((s₁ * τ : ℝ) : ℂ) ∈ {w : ℂ | w.re ≤ 0} := by
    simp only [Set.mem_ofPred_eq, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have : 0 ≤ z.re * (s₁ * τ) := mul_nonneg hzre (mul_nonneg hs₁ hτ)
    linarith
  have hw2 : -z * ((s₂ * τ : ℝ) : ℂ) ∈ {w : ℂ | w.re ≤ 0} := by
    simp only [Set.mem_ofPred_eq, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have : 0 ≤ z.re * (s₂ * τ) := mul_nonneg hzre (mul_nonneg hs₂ hτ)
    linarith
  have hexp_lip : ‖Complex.exp (-z * ((s₁ * τ : ℝ) : ℂ)) -
      Complex.exp (-z * ((s₂ * τ : ℝ) : ℂ))‖ ≤ 2 * R₀ * τ * |s₁ - s₂| := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Complex.exp) (f' := Complex.exp) (C := 1)
      (fun w _ ↦ (Complex.hasDerivAt_exp w).hasDerivWithinAt)
      (fun w hw ↦ by
        simp only [Set.mem_ofPred_eq] at hw
        rw [Complex.norm_exp]
        exact Real.exp_le_one_iff.mpr hw)
      hconv hw2 hw1
    have harg : -z * ((s₁ * τ : ℝ) : ℂ) - -z * ((s₂ * τ : ℝ) : ℂ) =
        -z * (((s₁ - s₂) * τ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [one_mul, harg, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hτ] at hmv
    calc
      ‖Complex.exp (-z * ((s₁ * τ : ℝ) : ℂ)) - Complex.exp (-z * ((s₂ * τ : ℝ) : ℂ))‖
          ≤ ‖z‖ * (|s₁ - s₂| * τ) := hmv
      _ ≤ (2 * R₀) * (|s₁ - s₂| * τ) :=
          mul_le_mul_of_nonneg_right hznorm (mul_nonneg (abs_nonneg _) hτ)
      _ = 2 * R₀ * τ * |s₁ - s₂| := by ring
  calc
    ‖(γ : ℂ) * z + (((γ * k₁) / η : ℝ) : ℂ)‖ *
        ‖Complex.exp (-z * ((s₁ * τ : ℝ) : ℂ)) - Complex.exp (-z * ((s₂ * τ : ℝ) : ℂ))‖
      ≤ (γ * (2 * R₀) + (γ * k₁) / η) * (2 * R₀ * τ * |s₁ - s₂|) := by
        have hR0 : 0 ≤ R₀ := by linarith [norm_nonneg z]
        exact mul_le_mul hpref hexp_lip (norm_nonneg _) (by positivity)
    _ = (γ * (2 * R₀) + (γ * k₁) / η) * (2 * R₀ * τ) * |s₁ - s₂| := by ring

private lemma mem_rectangle_bounds {R₀ : ℝ} (hR₀ : 0 < R₀) {z : ℂ}
    (hz : z ∈ Complex.Rectangle (-(R₀ : ℂ) * Complex.I) ((R₀ : ℂ) + (R₀ : ℂ) * Complex.I)) :
    0 ≤ z.re ∧ z.re ≤ R₀ ∧ -R₀ ≤ z.im ∧ z.im ≤ R₀ ∧ ‖z‖ ≤ 2 * R₀ := by
  have hzre_le : (-(R₀ : ℂ) * Complex.I).re ≤ ((R₀ : ℂ) + (R₀ : ℂ) * Complex.I).re := by
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero, Complex.add_re, add_zero]
    exact hR₀.le
  have hzim_le : (-(R₀ : ℂ) * Complex.I).im ≤ ((R₀ : ℂ) + (R₀ : ℂ) * Complex.I).im := by
    simp
    linarith
  rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hzre_le,
    Set.uIcc_of_le hzim_le] at hz
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero, Complex.add_re, add_zero,
    Complex.neg_im, Complex.mul_im, zero_add, Complex.add_im, Set.mem_Icc] at hz
  rcases hz with ⟨⟨hre0, hre1⟩, ⟨him0, him1⟩⟩
  refine ⟨hre0, hre1, him0, him1, ?_⟩
  have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have habs_im : |z.im| ≤ R₀ := abs_le.mpr ⟨him0, him1⟩
  rw [abs_of_nonneg hre0] at hnorm
  linarith

private lemma charFun_ne_zero_on_frontier {k₁ k₂ η γ τ s : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hs0 : 0 ≤ s)
    (himag : ∀ m : ℂ, m.re = 0 → charFun k₁ k₂ η γ (s * τ) m ≠ 0)
    {z : ℂ}
    (hz : z ∈ frontier (Complex.Rectangle
      (-(rightHalfPlaneRootBound k₁ k₂ η γ : ℂ) * Complex.I)
      ((rightHalfPlaneRootBound k₁ k₂ η γ : ℂ) +
        (rightHalfPlaneRootBound k₁ k₂ η γ : ℂ) * Complex.I))) :
    charFun k₁ k₂ η γ (s * τ) z ≠ 0 := by
  set R₀ := rightHalfPlaneRootBound k₁ k₂ η γ
  have hR₀ : 0 < R₀ := rightHalfPlaneRootBound_pos hk₁ hk₂ hη hγ
  have hrect : z ∈ Complex.Rectangle (-(R₀ : ℂ) * Complex.I) ((R₀ : ℂ) + (R₀ : ℂ) * Complex.I) :=
    (Complex.isClosed_rectangle _ _).frontier_subset hz
  rcases mem_rectangle_bounds hR₀ hrect with ⟨hre0, _, _, _, _⟩
  rw [Complex.frontier_rectangle, Set.mem_union, Complex.mem_reProdIm, Complex.mem_reProdIm] at hz
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero, Complex.add_re, add_zero,
    Complex.neg_im, Complex.mul_im, zero_add, Complex.add_im, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  have hst : 0 ≤ s * τ := mul_nonneg hs0 hτ
  intro hroot
  have hlt : ‖z‖ < R₀ :=
    norm_lt_of_charFun_eq_zero_of_re_nonneg hk₁ hk₂ hη hγ hst hre0 hroot
  rcases hz with ⟨_, him⟩ | ⟨hre, _⟩
  · rcases him with him | him
    · have habs : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      rw [him, abs_neg, abs_of_pos hR₀] at habs
      linarith
    · have habs : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      rw [him, abs_of_pos hR₀] at habs
      linarith
  · rcases hre with hre | hre
    · exact himag z hre hroot
    · have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      rw [hre, abs_of_pos hR₀] at habs
      linarith

private lemma charFun_re_neg_of_homotopy_imag_ne_zero {k₁ k₂ η γ τ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (himag : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℂ, m.re = 0 → charFun k₁ k₂ η γ (s * τ) m ≠ 0)
    {m : ℂ} (hroot : charFun k₁ k₂ η γ τ m = 0) :
    m.re < 0 := by
  classical
  by_contra hnot
  push Not at hnot
  set R₀ := rightHalfPlaneRootBound k₁ k₂ η γ
  have hR₀ : 0 < R₀ := rightHalfPlaneRootBound_pos hk₁ hk₂ hη hγ
  set z₀ : ℂ := -(R₀ : ℂ) * Complex.I
  set w₀ : ℂ := (R₀ : ℂ) + (R₀ : ℂ) * Complex.I
  set Rect : Set ℂ := Complex.Rectangle z₀ w₀
  set F : Set ℂ := frontier Rect
  have hF_comp : IsCompact F := by
    refine IsCompact.of_isClosed_subset ?_ isClosed_frontier
      (Complex.isClosed_rectangle z₀ w₀).frontier_subset
    rw [Complex.Rectangle]
    exact isCompact_uIcc.reProdIm isCompact_uIcc
  have hF_ne : F.Nonempty := ⟨z₀, by
    rw [show F = frontier (Complex.Rectangle z₀ w₀) from rfl, Complex.frontier_rectangle]
    left
    refine ⟨Set.left_mem_uIcc, ?_⟩
    simp⟩
  have hcont : ContinuousOn (fun p : ℝ × ℂ ↦ ‖charFun k₁ k₂ η γ (p.1 * τ) p.2‖)
      (Set.Icc (0 : ℝ) 1 ×ˢ F) := by
    refine Continuous.continuousOn ?_
    refine Continuous.norm ?_
    simp only [charFun_def]
    fun_prop
  obtain ⟨⟨s_min, z_min⟩, ⟨hs_min, hz_min⟩, hmin⟩ :=
    (isCompact_Icc.prod hF_comp).exists_isMinOn
      ((Set.nonempty_Icc.mpr zero_le_one).prod hF_ne) hcont
  set δ : ℝ := ‖charFun k₁ k₂ η γ (s_min * τ) z_min‖
  have hδ : 0 < δ := norm_pos_iff.mpr
    (charFun_ne_zero_on_frontier hk₁ hk₂ hη hγ hτ hs_min.1 (himag s_min hs_min) hz_min)
  set C : ℝ := (γ * (2 * R₀) + (γ * k₁) / η) * (2 * R₀ * τ) + 1
  have hC : 0 < C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C / δ)
  have hstep : C / ((N : ℝ) + 1) < δ := by
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hN1]
    have h1 : C < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    nlinarith
  have hwinding_eq : ∀ n : ℕ, n ≤ N + 1 →
      TauCeti.Contour.windingNumber
        (charFun k₁ k₂ η γ (0 * τ) ∘ Complex.rectBoundary z₀ w₀) 0 4 0 =
      TauCeti.Contour.windingNumber
        (charFun k₁ k₂ η γ (((n : ℝ) / ((N : ℝ) + 1)) * τ) ∘ Complex.rectBoundary z₀ w₀) 0 4 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk)]
      set s₁ : ℝ := (k : ℝ) / ((N : ℝ) + 1)
      set s₂ : ℝ := ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hs₁0 : 0 ≤ s₁ := div_nonneg (Nat.cast_nonneg k) hN1.le
      have hs₁1 : s₁ ≤ 1 := by
        rw [div_le_one hN1]
        exact_mod_cast (Nat.le_of_succ_le hk)
      have hs₂0 : 0 ≤ s₂ := div_nonneg (Nat.cast_nonneg (k + 1)) hN1.le
      refine TauCeti.rouche_windingNumber_comp
        (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
        ((Complex.rectBoundary_zero z₀ w₀).trans (Complex.rectBoundary_four z₀ w₀).symm)
        (fun t _ ↦ (differentiable_charFun k₁ k₂ η γ (s₁ * τ)).analyticAt _)
        (fun t _ ↦ (differentiable_charFun k₁ k₂ η γ (s₂ * τ)).analyticAt _) ?_
      intro t _
      have htF : Complex.rectBoundary z₀ w₀ t ∈ F := Complex.rectBoundary_mem_frontier t
      have htRect : Complex.rectBoundary z₀ w₀ t ∈ Rect :=
        (Complex.isClosed_rectangle z₀ w₀).frontier_subset htF
      rcases mem_rectangle_bounds hR₀ htRect with ⟨hre_t, _, _, _, hnorm_t⟩
      have hdiff_s : |s₁ - s₂| = 1 / ((N : ℝ) + 1) := by
        have hsub : s₁ - s₂ = -(1 / ((N : ℝ) + 1)) := by
          dsimp [s₁, s₂]
          push_cast
          ring
        rw [hsub, abs_neg, abs_of_pos (one_div_pos.mpr hN1)]
      have hle1 : ‖charFun k₁ k₂ η γ (s₁ * τ) (Complex.rectBoundary z₀ w₀ t) -
          charFun k₁ k₂ η γ (s₂ * τ) (Complex.rectBoundary z₀ w₀ t)‖ ≤ C / ((N : ℝ) + 1) := by
        have hlip := charFun_diff_norm_le (k₂ := k₂) hk₁ hη hγ hτ hs₁0 hs₂0 hre_t hnorm_t
        rw [hdiff_s] at hlip
        have hC_ge : (γ * (2 * R₀) + (γ * k₁) / η) * (2 * R₀ * τ) ≤ C := by
          dsimp [C]
          linarith
        calc
          ‖charFun k₁ k₂ η γ (s₁ * τ) (Complex.rectBoundary z₀ w₀ t) -
              charFun k₁ k₂ η γ (s₂ * τ) (Complex.rectBoundary z₀ w₀ t)‖
            ≤ (γ * (2 * R₀) + (γ * k₁) / η) * (2 * R₀ * τ) * (1 / ((N : ℝ) + 1)) := hlip
          _ ≤ C * (1 / ((N : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hC_ge (one_div_nonneg.mpr hN1.le)
          _ = C / ((N : ℝ) + 1) := by ring
      have hle2 : δ ≤ ‖charFun k₁ k₂ η γ (s₁ * τ) (Complex.rectBoundary z₀ w₀ t)‖ := by
        dsimp [δ]
        exact hmin (a := (s₁, Complex.rectBoundary z₀ w₀ t)) ⟨⟨hs₁0, hs₁1⟩, htF⟩
      linarith
  have hw_end := hwinding_eq (N + 1) le_rfl
  have hN1_ne : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hs_end : (((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) * τ = τ := by
    push_cast
    rw [div_self hN1_ne, one_mul]
  rw [zero_mul, hs_end] at hw_end
  have hint_eq :
      ∫ t in (0 : ℝ)..4, deriv (Complex.rectBoundary z₀ w₀) t •
        logDeriv (charFun k₁ k₂ η γ 0) (Complex.rectBoundary z₀ w₀ t) =
      ∫ t in (0 : ℝ)..4, deriv (Complex.rectBoundary z₀ w₀) t •
        logDeriv (charFun k₁ k₂ η γ τ) (Complex.rectBoundary z₀ w₀ t) := by
    have hw0 := TauCeti.Contour.windingNumber_comp_eq_integral_logDeriv
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun t _ ↦ (differentiable_charFun k₁ k₂ η γ 0).analyticAt _)
      (fun t _ ↦ by
        have hne0 := charFun_ne_zero_on_frontier hk₁ hk₂ hη hγ hτ le_rfl
          (himag 0 ⟨le_rfl, zero_le_one⟩)
          (Complex.rectBoundary_mem_frontier (z := z₀) (w := w₀) t)
        simpa [zero_mul] using hne0)
    have hw1 := TauCeti.Contour.windingNumber_comp_eq_integral_logDeriv
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun t _ ↦ (differentiable_charFun k₁ k₂ η γ τ).analyticAt _)
      (fun t _ ↦ by
        have hne1 := charFun_ne_zero_on_frontier hk₁ hk₂ hη hγ hτ zero_le_one
          (himag 1 ⟨zero_le_one, le_rfl⟩)
          (Complex.rectBoundary_mem_frontier (z := z₀) (w := w₀) t)
        simpa [one_mul] using hne1)
    rw [hw0, hw1] at hw_end
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact mul_left_cancel₀ (inv_ne_zero h2pi) hw_end
  set U : Set ℂ := Metric.ball (0 : ℂ) (2 * R₀ + 2)
  have hRU : Rect ⊆ U := by
    intro p hp
    rcases mem_rectangle_bounds hR₀ hp with ⟨_, _, _, _, hnorm_p⟩
    simp only [U, Metric.mem_ball, dist_zero_right]
    linarith
  have hz_re_le : z₀.re ≤ w₀.re := by simp [z₀, w₀, hR₀.le]
  have hz_im_le : z₀.im ≤ w₀.im := by simp [z₀, w₀]; linarith
  have h0_at_zero : charFun k₁ k₂ η γ τ 0 ≠ 0 := by
    simp only [charFun_apply, ne_eq, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_mul, neg_zero, Complex.exp_zero, mul_one, zero_add]
    rw [Complex.ofReal_eq_zero]
    exact (div_pos (mul_pos hγ hk₁) hη).ne'
  have hsub_ball : Metric.closedBall (0 : ℂ) (2 * R₀ + 2) ⊆ Metric.ball (0 : ℂ) (2 * R₀ + 3) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨S, hS_mem, _⟩ :=
    ((analyticOnNhd_charFun k₁ k₂ η γ τ Metric.isOpen_ball).mono
      hsub_ball).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
      (a := 0) (Metric.mem_closedBall_self (by positivity)) h0_at_zero
  have h0_at_zero_0 : charFun k₁ k₂ η γ 0 0 ≠ 0 := by
    simp only [charFun_apply, ne_eq, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_mul, neg_zero, Complex.exp_zero, mul_one, zero_add]
    rw [Complex.ofReal_eq_zero]
    exact (div_pos (mul_pos hγ hk₁) hη).ne'
  obtain ⟨S₀, hS₀_mem, _⟩ :=
    ((analyticOnNhd_charFun k₁ k₂ η γ 0 Metric.isOpen_ball).mono
      hsub_ball).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
      (a := 0) (Metric.mem_closedBall_self (by positivity)) h0_at_zero_0
  have harg0 := TauCeti.Contour.argumentPrinciple_rectBoundary_of_analyticOnNhd
    (S := S₀) hz_re_le hz_im_le Metric.isOpen_ball hRU
    (analyticOnNhd_charFun k₁ k₂ η γ 0 Metric.isOpen_ball)
    (fun x hxU hx0 ↦ (hS₀_mem x).mpr ⟨hxU, hx0⟩)
    (fun x hx ↦ by
      have hne0 := charFun_ne_zero_on_frontier hk₁ hk₂ hη hγ hτ le_rfl
        (himag 0 ⟨le_rfl, zero_le_one⟩) hx
      simpa [zero_mul] using hne0)
  have harg1 := TauCeti.Contour.argumentPrinciple_rectBoundary_of_analyticOnNhd
    (S := S) hz_re_le hz_im_le Metric.isOpen_ball hRU
    (analyticOnNhd_charFun k₁ k₂ η γ τ Metric.isOpen_ball)
    (fun x hxU hx0 ↦ (hS_mem x).mpr ⟨hxU, hx0⟩)
    (fun x hx ↦ by
      have hne1 := charFun_ne_zero_on_frontier hk₁ hk₂ hη hγ hτ zero_le_one
        (himag 1 ⟨zero_le_one, le_rfl⟩) hx
      simpa [one_mul] using hne1)
  rw [harg0, harg1] at hint_eq
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsum_eq := mul_left_cancel₀ h2pi hint_eq
  have hsum0_zero :
      (∑ s ∈ S₀ with s ∈ Rect, (analyticOrderNatAt (charFun k₁ k₂ η γ 0) s : ℂ)) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_filter] at hs
    have hs_zero : charFun k₁ k₂ η γ 0 s = 0 := ((hS₀_mem s).mp hs.1).2
    have hs_re_neg : s.re < 0 := charFun_zero_delay_re_neg hk₁ hk₂ hη hγ hs_zero
    rcases mem_rectangle_bounds hR₀ hs.2 with ⟨hs_re_nonneg, _, _, _, _⟩
    linarith
  rw [hsum0_zero] at hsum_eq
  have hm_norm : ‖m‖ < R₀ :=
    norm_lt_of_charFun_eq_zero_of_re_nonneg hk₁ hk₂ hη hγ hτ hnot hroot
  have hm_rect : m ∈ Rect := by
    rw [show Rect = Complex.Rectangle z₀ w₀ from rfl, Complex.Rectangle, Complex.mem_reProdIm,
      Set.uIcc_of_le hz_re_le, Set.uIcc_of_le hz_im_le]
    have habs_re : |m.re| ≤ ‖m‖ := Complex.abs_re_le_norm m
    have habs_im : |m.im| ≤ ‖m‖ := Complex.abs_im_le_norm m
    rw [abs_le] at habs_re habs_im
    simp only [z₀, w₀, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero, Complex.add_re, add_zero,
      Complex.neg_im, Complex.mul_im, zero_add, Complex.add_im, Set.mem_Icc]
    exact ⟨⟨hnot, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hm_mem_S : m ∈ S := (hS_mem m).mpr ⟨hRU hm_rect, hroot⟩
  have hm_filt : m ∈ S.filter (fun s ↦ s ∈ Rect) := Finset.mem_filter.mpr ⟨hm_mem_S, hm_rect⟩
  have hord_pos : 1 ≤ analyticOrderNatAt (charFun k₁ k₂ η γ τ) m := by
    have hana_all : AnalyticOnNhd ℂ (charFun k₁ k₂ η γ τ) Set.univ :=
      analyticOnNhd_charFun k₁ k₂ η γ τ isOpen_univ
    have htop : analyticOrderAt (charFun k₁ k₂ η γ τ) m ≠ ⊤ :=
      hana_all.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
        (Set.mem_univ 0) (Set.mem_univ m)
        (by simp [(hana_all 0 (Set.mem_univ 0)).analyticOrderAt_eq_zero.2 h0_at_zero])
    have hne0 : analyticOrderAt (charFun k₁ k₂ η γ τ) m ≠ 0 := by
      rw [ne_eq, (hana_all m (Set.mem_univ m)).analyticOrderAt_eq_zero]
      exact not_not.mpr hroot
    rw [analyticOrderNatAt]
    cases hord : analyticOrderAt (charFun k₁ k₂ η γ τ) m with
    | top => exact False.elim (htop hord)
    | coe n =>
      cases n with
      | zero => exact False.elim (hne0 hord)
      | succ k => exact Nat.le_add_left 1 k
  have hre_sum := congr_arg Complex.re hsum_eq
  rw [Complex.zero_re, Complex.re_sum] at hre_sum
  have hle_sum : (analyticOrderNatAt (charFun k₁ k₂ η γ τ) m : ℝ) ≤
      ∑ s ∈ S with s ∈ Rect, ((analyticOrderNatAt (charFun k₁ k₂ η γ τ) s : ℂ)).re := by
    simpa only [Complex.natCast_re] using
      (Finset.single_le_sum (f := fun s ↦ ((analyticOrderNatAt (charFun k₁ k₂ η γ τ) s : ℂ)).re)
        (fun s _ ↦ by simp) hm_filt)
  have hord_real : (1 : ℝ) ≤ (analyticOrderNatAt (charFun k₁ k₂ η γ τ) m : ℝ) := by
    exact_mod_cast hord_pos
  linarith

/-- **Proposition 1 (Dawi & Muñoz, `arXiv:2101.07372v1`, Section 3.1).**
For strictly positive stiffnesses `k₁, k₂ > 0`, substrate viscosity `η > 0`, rest-length adaptation
rate `γ > 0`, and non-negative delay `τ ≥ 0`, if the stability condition
`k₁ + k₂ - γ η - k₁ γ τ > 0` holds, then every root `m ∈ ℂ` of the characteristic
quasipolynomial `f(m)` has strictly negative real part `Re(m) < 0`. -/
theorem charFun_re_neg_of_stabilityMargin_pos {k₁ k₂ η γ τ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hmargin : 0 < stabilityMargin k₁ k₂ η γ τ)
    {m : ℂ} (hroot : charFun k₁ k₂ η γ τ m = 0) :
    m.re < 0 := by
  refine charFun_re_neg_of_homotopy_imag_ne_zero hk₁ hk₂ hη hγ hτ ?_ hroot
  intro s hs m' hre
  have hms : 0 < stabilityMargin k₁ k₂ η γ (s * τ) :=
    lt_of_lt_of_le hmargin (stabilityMargin_mono_delay hk₁ hγ hτ hs.2)
  exact charFun_ne_zero_of_re_eq_zero hk₁ hη hγ (mul_nonneg hs.1 hτ) hms hre

/-- Proposition 1 (``) is sufficient but not necessary for Hurwitz stability
even for strictly positive delay `τ > 0` (`MalikMunoz_DDE.tex:292-293`): at
`(k₁, k₂, η, γ, τ) = (1, 1, 3, 1, 1 / 10)`, `stabilityMargin 1 1 3 1 (1 / 10) = -11 / 10 < 0`,
yet every root of `charFun 1 1 3 1 (1 / 10)` still lies in the open left half-plane `Re(m) < 0`. -/
theorem exists_stable_pos_delay_with_neg_stabilityMargin :
    ∃ k₁ k₂ η γ τ : ℝ,
      0 < k₁ ∧ 0 < k₂ ∧ 0 < η ∧ 0 < γ ∧ 0 < τ ∧
      stabilityMargin k₁ k₂ η γ τ < 0 ∧
      ∀ m : ℂ, charFun k₁ k₂ η γ τ m = 0 → m.re < 0 := by
  refine ⟨1, 1, 3, 1, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp only [stabilityMargin_apply]; norm_num, ?_⟩
  intro m hroot
  refine charFun_re_neg_of_homotopy_imag_ne_zero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ hroot
  intro s hs z hre
  set τ' : ℝ := s * (1 / 10)
  have hτ'0 : 0 ≤ τ' := by dsimp [τ']; linarith [hs.1]
  have hτ'1 : τ' ≤ 1 / 10 := by dsimp [τ']; linarith [hs.2]
  have hz : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  rw [hz]
  have hpos : ∀ ω : ℝ, 0 < ω → charFun 1 1 3 1 τ' ((ω : ℂ) * Complex.I) ≠ 0 := by
    intro ω hω hzero
    by_cases hωle : ω ≤ 2
    · have him := congr_arg Complex.im hzero
      rw [← dCurveIm_eq_charFun_im, Complex.zero_im, dCurveIm_apply] at him
      have harg0 : 0 ≤ ω * τ' := mul_nonneg hω.le hτ'0
      have harg1 : ω * τ' ≤ 1 / 5 := by nlinarith
      have hcos : 0 ≤ Real.cos (ω * τ') :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      have hsin : Real.sin (ω * τ') ≤ ω * τ' := Real.sin_le harg0
      have hsin' : Real.sin (ω * τ') ≤ ω / 10 := by nlinarith
      nlinarith
    · push Not at hωle
      have hre0 := congr_arg Complex.re hzero
      rw [← dCurveRe_eq_charFun_re, Complex.zero_re, dCurveRe_apply] at hre0
      have hcos : Real.cos (ω * τ') ≤ 1 := Real.cos_le_one _
      have hsin : Real.sin (ω * τ') ≤ 1 := Real.sin_le_one _
      nlinarith
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos_im
  · intro hroot'
    have hconj : charFun 1 1 3 1 τ' (starRingEnd ℂ ((z.im : ℂ) * Complex.I)) = 0 := by
      rw [charFun_conj, hroot', map_zero]
    have hstar : starRingEnd ℂ ((z.im : ℂ) * Complex.I) = ((-z.im : ℝ) : ℂ) * Complex.I := by
      simp [map_mul, Complex.conj_ofReal]
    rw [hstar] at hconj
    exact hpos (-z.im) (neg_pos.mpr hneg) hconj
  · rw [hzero, Complex.ofReal_zero, zero_mul]
    intro hroot'
    have h0 : charFun 1 1 3 1 τ' 0 = (((1 * 1) / 3 : ℝ) : ℂ) := by
      simp [charFun_apply]
    rw [h0, Complex.ofReal_eq_zero] at hroot'
    norm_num at hroot'
  · exact hpos z.im hpos_im

/-- Uniform spectral gap: under `k₁ + k₂ - γ η - k₁ γ τ > 0`, there exists `σ > 0` such that
every characteristic root `m` satisfies `Re(m) ≤ -σ`. -/
theorem exists_spectral_gap_of_stabilityMargin_pos {k₁ k₂ η γ τ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hmargin : 0 < stabilityMargin k₁ k₂ η γ τ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ m : ℂ, charFun k₁ k₂ η γ τ m = 0 → m.re ≤ -σ := by
  set R₁ : ℝ := (k₁ + k₂) / η + γ * Real.exp τ + ((γ * k₁) / η) * Real.exp τ + 1
  set K : Set ℂ := Metric.closedBall (0 : ℂ) R₁ ∩ {z : ℂ | -1 ≤ z.re ∧ charFun k₁ k₂ η γ τ z = 0}
  have hK_comp : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) R₁).inter_right ?_
    refine IsClosed.and (isClosed_le continuous_const Complex.continuous_re) ?_
    exact isClosed_eq (differentiable_charFun k₁ k₂ η γ τ).continuous continuous_const
  have hbound_strip : ∀ m : ℂ, -1 ≤ m.re → charFun k₁ k₂ η γ τ m = 0 → ‖m‖ ≤ R₁ := by
    intro m hm_re hroot
    have hsq : m ^ 2 = -((((k₁ + k₂) / η : ℝ) : ℂ) * m +
        ((γ : ℂ) * m + (((γ * k₁) / η : ℝ) : ℂ)) * Complex.exp (-m * (τ : ℂ))) := by
      simp only [charFun_apply] at hroot
      linear_combination hroot
    have hexp_le : ‖Complex.exp (-m * (τ : ℂ))‖ ≤ Real.exp τ := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      nlinarith
    have h1 : 0 ≤ (k₁ + k₂) / η := (div_pos (add_pos hk₁ hk₂) hη).le
    have h2 : 0 ≤ (γ * k₁) / η := (div_pos (mul_pos hγ hk₁) hη).le
    have hexp_pos : 0 ≤ Real.exp τ := (Real.exp_pos τ).le
    have hnorm_sq : ‖m‖ ^ 2 ≤ ((k₁ + k₂) / η + γ * Real.exp τ) * ‖m‖ +
        ((γ * k₁) / η) * Real.exp τ := by
      calc
        ‖m‖ ^ 2 = ‖m ^ 2‖ := by rw [norm_pow]
        _ = ‖(((k₁ + k₂) / η : ℝ) : ℂ) * m +
              ((γ : ℂ) * m + (((γ * k₁) / η : ℝ) : ℂ)) * Complex.exp (-m * (τ : ℂ))‖ := by
            rw [hsq, norm_neg]
        _ ≤ ‖(((k₁ + k₂) / η : ℝ) : ℂ) * m‖ +
              ‖((γ : ℂ) * m + (((γ * k₁) / η : ℝ) : ℂ)) * Complex.exp (-m * (τ : ℂ))‖ :=
            norm_add_le _ _
        _ ≤ ((k₁ + k₂) / η) * ‖m‖ + (γ * ‖m‖ + (γ * k₁) / η) * Real.exp τ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1, norm_mul]
            refine add_le_add_right ?_ _
            have hlin : ‖(γ : ℂ) * m + (((γ * k₁) / η : ℝ) : ℂ)‖ ≤ γ * ‖m‖ + (γ * k₁) / η := by
              calc
                ‖(γ : ℂ) * m + (((γ * k₁) / η : ℝ) : ℂ)‖
                    ≤ ‖(γ : ℂ) * m‖ + ‖(((γ * k₁) / η : ℝ) : ℂ)‖ := norm_add_le _ _
                _ = γ * ‖m‖ + (γ * k₁) / η := by
                    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le,
                      Complex.norm_real, Real.norm_of_nonneg h2]
            exact mul_le_mul hlin hexp_le (norm_nonneg _) (by positivity)
        _ = ((k₁ + k₂) / η + γ * Real.exp τ) * ‖m‖ + ((γ * k₁) / η) * Real.exp τ := by ring
    by_contra hnot
    push Not at hnot
    dsimp [R₁] at hnot
    have hnonneg : 0 ≤ (k₁ + k₂) / η + γ * Real.exp τ + ((γ * k₁) / η) * Real.exp τ := by
      positivity
    have hpos3 : 0 ≤ ((γ * k₁) / η) * Real.exp τ := by positivity
    have hm_ge_one : 1 ≤ ‖m‖ := by linarith
    have hm_le_sq : ‖m‖ ≤ ‖m‖ ^ 2 := by nlinarith
    have hlin_lt : ((k₁ + k₂) / η + γ * Real.exp τ) * ‖m‖ + ((γ * k₁) / η) * Real.exp τ <
        ((k₁ + k₂) / η + γ * Real.exp τ + ((γ * k₁) / η) * Real.exp τ + 1) * ‖m‖ := by
      nlinarith
    nlinarith
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1, zero_lt_one, fun m hroot ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have hmK : m ∈ K := ⟨Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact hbound_strip m (by linarith) hroot), ⟨by linarith, hroot⟩⟩
    rw [hK_empty] at hmK
    exact Set.notMem_empty m hmK
  · obtain ⟨m₀, hm₀K, hm₀_min⟩ := hK_comp.exists_isMinOn hK_ne
      (Continuous.continuousOn (continuous_neg.comp Complex.continuous_re))
    have hm₀_neg : m₀.re < 0 :=
      charFun_re_neg_of_stabilityMargin_pos hk₁ hk₂ hη hγ hτ hmargin hm₀K.2.2
    refine ⟨min (-m₀.re) 1, lt_min (neg_pos.mpr hm₀_neg) zero_lt_one, fun m hroot ↦ ?_⟩
    by_cases hm_re : -1 ≤ m.re
    · have hmK : m ∈ K := ⟨Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact hbound_strip m hm_re hroot), ⟨hm_re, hroot⟩⟩
      have hle : -m₀.re ≤ -m.re := hm₀_min hmK
      have hmin_le : min (-m₀.re) 1 ≤ -m₀.re := min_le_left _ _
      linarith
    · push Not at hm_re
      have hmin_le : min (-m₀.re) 1 ≤ 1 := min_le_right _ _
      linarith

/-- Every exponential modal solution `(l(t), L(t)) = (l₀, l₀) + Re(exp(m t) v)` converges
exponentially to the equilibrium `(l₀, l₀)` as `t → +∞` when `k₁ + k₂ - γ η - k₁ γ τ > 0`. -/
theorem tendsto_steady_state_of_modal_solution {k₁ k₂ η γ τ l₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hmargin : 0 < stabilityMargin k₁ k₂ η γ τ)
    {m : ℂ} (hroot : charFun k₁ k₂ η γ τ m = 0) (v : Fin 2 → ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ l₀ + (Complex.exp (m * (t : ℂ)) * v 0).re)
      Filter.atTop (nhds l₀) ∧
    Filter.Tendsto (fun t : ℝ ↦ l₀ + (Complex.exp (m * (t : ℂ)) * v 1).re)
      Filter.atTop (nhds l₀) := by
  have hm_neg : m.re < 0 :=
    charFun_re_neg_of_stabilityMargin_pos hk₁ hk₂ hη hγ hτ hmargin hroot
  have hcomp : ∀ w : ℂ, Filter.Tendsto (fun t : ℝ ↦ l₀ + (Complex.exp (m * (t : ℂ)) * w).re)
      Filter.atTop (nhds l₀) := by
    intro w
    have hnorm0 : Filter.Tendsto (fun t : ℝ ↦ ‖Complex.exp (m * (t : ℂ)) * w‖)
        Filter.atTop (nhds 0) := by
      have hexp_eq : (fun t : ℝ ↦ ‖Complex.exp (m * (t : ℂ)) * w‖) =
          (fun t : ℝ ↦ Real.exp (m.re * t) * ‖w‖) := by
        ext t
        rw [norm_mul, Complex.norm_exp]
        simp [Complex.mul_re]
      rw [hexp_eq]
      have hlin : Filter.Tendsto (fun t : ℝ ↦ m.re * t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg hm_neg Filter.tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const ‖w‖
    have hzero : Filter.Tendsto (fun t : ℝ ↦ (Complex.exp (m * (t : ℂ)) * w).re)
        Filter.atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hnorm0
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (Complex.exp (m * (t : ℂ)) * w)
    simpa using tendsto_const_nhds.add hzero
  exact ⟨hcomp (v 0), hcomp (v 1)⟩

/-- Increasing the delay `τ` strictly decreases the analytical stability margin for `k₁, γ > 0`. -/
theorem stabilityMargin_strictAnti_tau {k₁ k₂ η γ τ₁ τ₂ : ℝ}
    (hk₁ : 0 < k₁) (hγ : 0 < γ) (hτ : τ₁ < τ₂) :
    stabilityMargin k₁ k₂ η γ τ₂ < stabilityMargin k₁ k₂ η γ τ₁ := by
  simp only [stabilityMargin_apply]
  have hpos : 0 < k₁ * γ := mul_pos hk₁ hγ
  nlinarith

/-- Increasing the adaptation rate `γ` strictly decreases the analytical stability margin for
`η > 0`, `k₁ > 0`, `τ ≥ 0`. -/
theorem stabilityMargin_strictAnti_gamma {k₁ k₂ η γ₁ γ₂ τ : ℝ}
    (hk₁ : 0 < k₁) (hη : 0 < η) (hτ : 0 ≤ τ) (hγ : γ₁ < γ₂) :
    stabilityMargin k₁ k₂ η γ₂ τ < stabilityMargin k₁ k₂ η γ₁ τ := by
  simp only [stabilityMargin_apply]
  have hpos : 0 < η + k₁ * τ := by positivity
  nlinarith

/-- Increasing substrate viscosity `η` strictly decreases the analytical stability margin for
`γ > 0`. -/
theorem stabilityMargin_strictAnti_eta {k₁ k₂ η₁ η₂ γ τ : ℝ}
    (hγ : 0 < γ) (hη : η₁ < η₂) :
    stabilityMargin k₁ k₂ η₂ γ τ < stabilityMargin k₁ k₂ η₁ γ τ := by
  simp only [stabilityMargin_apply]
  nlinarith

/-- Increasing active stiffness `k₂` strictly increases the analytical stability margin. -/
theorem stabilityMargin_strictMono_k2 {k₁ k₂₁ k₂₂ η γ τ : ℝ} (hk₂ : k₂₁ < k₂₂) :
    stabilityMargin k₁ k₂₁ η γ τ < stabilityMargin k₁ k₂₂ η γ τ := by
  simp only [stabilityMargin_apply]
  linarith

end

end Papers.arxiv_2101_07372
