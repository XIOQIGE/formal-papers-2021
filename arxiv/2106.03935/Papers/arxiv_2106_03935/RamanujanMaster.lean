module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Inversion
public import Papers.arxiv_2106_03935.Defs

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Papers.arxiv_2106_03935.GammaResidues
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Ramanujan's Master Theorem (`arXiv:2106.03935v1`, Section 2)

This module formalizes Ramanujan's Master Theorem (`thmRAM`) from Section 2 of James David Nixon,
*A Family of Bounded and Analytic Hyper-Operators* (`arXiv:2106.03935v1`), exhibiting the literal
counterexample at $\theta = 0$ and proving the Mellin–Barnes contour-shift theorem under Hardy's
exponential strip growth bound under standard Lean axioms.

## Main declarations

* `ram_literal_counterexample`: counterexample to the literal unquantified `thmRAM` statement via
  `H z := (Complex.Gamma (-z))⁻¹` (`f ≡ 0`).
* `mellinInv_Gamma_mul_eq_series`: Mellin–Barnes contour-shift series identity expressing
  `mellinInv σ (fun s ↦ Complex.Gamma s * H (-s)) t` as `∑' n, H n * (-t) ^ n / n!`.
* `ram_mellin_eq`: Mellin transform identity for Hardy–Ramanujan functions.
* `ram_master_on_strip`, `ram_master_repaired`, `ram_differintegral_repaired`: strip, half-plane,
  and full differintegral forms of the repaired Master Theorem.

## Source correspondence

* `arXiv:2106.03935v1`, Section 2 (`main.tex` lines 195–247): `\label{thmRAM}`.

* `thmRAM` (`main.tex:195-219`) omits `0 < θ` and pole-avoidance growth; repaired under Hardy's
  strip growth bound.
-/

public section

open Filter Set Topology MeasureTheory
open scoped Real

namespace Papers.arxiv_2106_03935

private lemma mem_nhds_lt_re {a : ℝ} (z : ℂ) (hz : a < z.re) : {w : ℂ | a < w.re} ∈ 𝓝 z :=
  (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz

private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    (∑' k : ℕ, x ^ k / (k.factorial : ℝ)) = Real.exp x :=
  (congr_fun (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) x).symm

/-- Counterexample to the literal unquantified statement of Ramanujan's Master Theorem:
`H z := (Complex.Gamma (-z))⁻¹` is entire and satisfies
`‖Gamma (-z) * H z‖ ≤ 1 * exp ((δ - 0) * |z.im|)` for all `δ > 0`, yet `f ≡ 0` so
`rayDifferintegral 1 (-1 / 2) f 0 = 0 ≠ H (-1 / 2)`. -/
theorem ram_literal_counterexample :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {z : ℂ | -1 < z.re} ∧
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
        ∀ z : ℂ, |(z + 1).arg| ≤ Real.pi / 2 →
          ‖Complex.Gamma (-z) * H z‖ ≤ C * Real.exp ((δ - 0) * |z.im|)) ∧
      let f : ℂ → ℂ := fun w ↦ ∑' n : ℕ, H (n : ℂ) * w ^ n / (n.factorial : ℂ)
      rayDifferintegral 1 (-1 / 2) f 0 ≠ H (-1 / 2) := by
  let H : ℂ → ℂ := fun z ↦ (Complex.Gamma (-z))⁻¹
  refine ⟨H, (Complex.differentiable_one_div_Gamma.comp differentiable_neg).differentiableOn,
    fun δ hδ ↦ ⟨1, one_pos, fun z _ ↦ ?_⟩, ?_⟩
  · have hmul : ‖Complex.Gamma (-z) * H z‖ ≤ 1 := by
      by_cases hg : Complex.Gamma (-z) = 0 <;> simp [H, hg]
    exact hmul.trans (by
      rw [one_mul, Real.one_le_exp_iff]; exact mul_nonneg (sub_nonneg.mpr hδ.le) (abs_nonneg _))
  · intro f
    have hf0 : f = 0 := by ext w; simp [f, H, Complex.Gamma_neg_nat_eq_zero]
    have hne : H (-1 / 2) ≠ 0 := by
      dsimp only [H]; rw [show -(-1 / 2 : ℂ) = 1 / 2 by ring]
      exact inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
    simpa [rayDifferintegral_def, rayIntegral_def, hf0] using hne.symm

private lemma abs_mul_exp_neg_le {η : ℝ} (hη : 0 < η) (τ : ℝ) :
    |τ| * Real.exp (-η * |τ|) ≤ 1 / η := by
  refine (le_div_iff₀' hη).mpr ?_
  calc η * (|τ| * Real.exp (-η * |τ|)) = (η * |τ|) * Real.exp (-(η * |τ|)) := by rw [neg_mul]; ring
    _ ≤ Real.exp (η * |τ|) * Real.exp (-(η * |τ|)) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (η * |τ|)]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma integrable_exp_neg_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun τ : ℝ ↦ Real.exp (-η * |τ|)) volume := by
  have hIoi : IntegrableOn (fun τ : ℝ ↦ Real.exp (-η * |τ|)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun τ (hτ : 0 < τ) ↦ by rw [abs_of_pos hτ]) measurableSet_Ioi
  have hIic : IntegrableOn (fun τ : ℝ ↦ Real.exp (-η * |τ|)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun τ (hτ : τ ≤ 0) ↦ by rw [abs_of_nonpos hτ, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi

private lemma gamma_mul_H_strip_tail_bound {θ δ₀ C P a₀ a₁ : ℝ} {H : ℂ → ℂ}
    (hθ : 0 < θ) (hC : 0 < C)
    (hH_bd : ∀ z : ℂ, -δ₀ < z.re →
      ‖H z‖ ≤ C * Real.exp (P * z.re + (Real.pi / 2 - θ) * |z.im|))
    (ha₁ : a₁ < δ₀) (ha₁_le : a₁ ≤ 3 / 2) :
    ∃ M > 0, ∀ σ ∈ Set.Icc a₀ a₁, ∀ τ : ℝ, 1 ≤ |τ| →
      ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I) *
          H (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤ M * Real.exp (-(θ / 2) * |τ|) := by
  obtain ⟨_, c₂, _, hc₂, hgam⟩ := Complex.exists_vertical_strip_Gamma_bounds a₀ a₁
  let K_P : ℝ := Real.exp (|P| * max (|a₀|) (|a₁|))
  refine ⟨c₂ * C * K_P * (2 / θ), by positivity, fun σ hσ τ hτ ↦ ?_⟩
  have hrpow_le : |τ| ^ (σ - 1 / 2) ≤ |τ| := by
    simpa using Real.rpow_le_rpow_of_exponent_le hτ (by linarith [hσ.2, ha₁_le] : σ - 1 / 2 ≤ 1)
  have hH_le := hH_bd (-((σ : ℂ) + (τ : ℂ) * Complex.I)) (by simp; linarith [hσ.2])
  rw [show (-((σ : ℂ) + (τ : ℂ) * Complex.I)).re = -σ by simp,
    show |(-((σ : ℂ) + (τ : ℂ) * Complex.I)).im| = |τ| by simp] at hH_le
  have hKP_le : Real.exp (P * (-σ)) ≤ K_P := Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [neg_abs_le a₀, hσ.1, le_max_left (|a₀|) (|a₁|)],
        by linarith [le_abs_self a₁, hσ.2, le_max_right (|a₀|) (|a₁|)]⟩) (abs_nonneg P)
  have hτ_exp : |τ| * Real.exp (-(θ / 2) * |τ|) ≤ 2 / θ := by
    simpa [one_div] using abs_mul_exp_neg_le (half_pos hθ) τ
  have h1 : ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I) *
      H (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤
      c₂ * C * Real.exp (P * (-σ)) * (|τ| * Real.exp (-(θ / 2) * |τ|)) *
        Real.exp (-(θ / 2) * |τ|) := by
    rw [norm_mul]
    refine (mul_le_mul ((hgam σ hσ τ hτ).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_le hc₂.le) (Real.exp_pos _).le)) hH_le
      (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.exp_add (P * -σ)]
    calc c₂ * |τ| * Real.exp (-Real.pi * |τ| / 2) *
          (C * (Real.exp (P * -σ) * Real.exp ((Real.pi / 2 - θ) * |τ|)))
        = c₂ * C * Real.exp (P * (-σ)) * (|τ| * (Real.exp (-Real.pi * |τ| / 2) *
            Real.exp ((Real.pi / 2 - θ) * |τ|))) := by ring
      _ = _ := by
          rw [← Real.exp_add, show -Real.pi * |τ| / 2 + (Real.pi / 2 - θ) * |τ| =
            -(θ / 2) * |τ| + -(θ / 2) * |τ| by ring, Real.exp_add]; ring
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hKP_le (by positivity)) hτ_exp (by positivity) (by positivity))
    (Real.exp_pos _).le)

private lemma gamma_mul_H_verticalIntegrable {θ δ₀ C P σ : ℝ} {H : ℂ → ℂ}
    (hθ : 0 < θ) (hδ₀ : δ₀ ≤ 1)
    (hH_diff : DifferentiableOn ℂ H {z : ℂ | -δ₀ < z.re}) (hC : 0 < C)
    (hH_bd : ∀ z : ℂ, -δ₀ < z.re →
      ‖H z‖ ≤ C * Real.exp (P * z.re + (Real.pi / 2 - θ) * |z.im|))
    (hσ : σ ∈ Set.Ioo (0 : ℝ) δ₀) :
    Complex.VerticalIntegrable (fun s ↦ Complex.Gamma s * H (-s)) σ := by
  obtain ⟨M₀, _, htail⟩ :=
    gamma_mul_H_strip_tail_bound (a₀ := σ) (a₁ := σ) hθ hC hH_bd hσ.2 (by linarith [hσ.2])
  have hcont : Continuous (fun τ : ℝ ↦
      Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I) * H (-((σ : ℂ) + (τ : ℂ) * Complex.I))) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (ContinuousAt.comp (g := Complex.Gamma)
        (Complex.hasDerivAt_Gamma_of_re_pos (by simp [hσ.1])).differentiableAt.continuousAt
        (by fun_prop)).mul
      (ContinuousAt.comp (g := H) (hH_diff.differentiableAt (mem_nhds_lt_re
        (-((σ : ℂ) + (τ : ℂ) * Complex.I)) (by simp; linarith [hσ.2]))).continuousAt
        (by fun_prop))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ((integrable_exp_neg_abs (half_pos hθ)).const_mul
    (max M₀ (max B 1 * Real.exp (θ / 2)))).mono' hcont.aestronglyMeasurable (.of_forall fun τ ↦ ?_)
  rcases le_or_gt 1 |τ| with h1 | h1
  · exact (htail σ ⟨le_rfl, le_rfl⟩ τ h1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hexp1 : (1 : ℝ) ≤ Real.exp (θ / 2) * Real.exp (-(θ / 2) * |τ|) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [hθ]
    calc ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I) * H (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖
        ≤ max B 1 * 1 :=
          ((hB τ (abs_le.mp h1.le)).trans (le_max_left B 1)).trans_eq (mul_one _).symm
      _ ≤ max B 1 * (Real.exp (θ / 2) * Real.exp (-(θ / 2) * |τ|)) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ max M₀ (max B 1 * Real.exp (θ / 2)) * Real.exp (-(θ / 2) * |τ|) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma vertical_inv_add_integral {c : ℝ} (hc : c ≠ 0) (R : ℝ) :
    (∫ y : ℝ in (-R)..R, ((c : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
      ((2 * Real.arctan (R / c) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun y ↦
    ((Real.arctan (y / c) : ℝ) : ℂ) - Complex.I * ((Real.log (c ^ 2 + y ^ 2) / 2 : ℝ) : ℂ)
  have hd : ∀ y ∈ Set.uIcc (-R) R, HasDerivAt F (((c : ℂ) + (y : ℂ) * Complex.I)⁻¹) y := by
    intro y _; have hd_pos : 0 < c ^ 2 + y ^ 2 := by positivity
    have hd_arc : HasDerivAt (fun x : ℝ ↦ Real.arctan (x / c)) (c / (c ^ 2 + y ^ 2)) y := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_arctan (y / c)).comp y
        ((hasDerivAt_id' y).div_const c)).congr_deriv (by field_simp [hc])
    have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (c ^ 2 + x ^ 2) / 2)
        (y / (c ^ 2 + y ^ 2)) y := by
      have h1 : HasDerivAt (fun x : ℝ ↦ c ^ 2 + x ^ 2) (2 * y) y := by
        simpa using ((hasDerivAt_id' y).pow 2).const_add (c ^ 2)
      simpa [Function.comp_def] using
        (((Real.hasDerivAt_log hd_pos.ne').comp y h1).div_const 2).congr_deriv (by field_simp)
    convert hd_arc.ofReal_comp.sub (hd_log.ofReal_comp.const_mul Complex.I) using 1
    refine inv_eq_of_mul_eq_one_right ?_
    have hd_c : ((c : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hid : ((c : ℂ) + (y : ℂ) * Complex.I) * ((c : ℂ) / ((c : ℂ) ^ 2 + (y : ℂ) ^ 2) -
        Complex.I * ((y : ℂ) / ((c : ℂ) ^ 2 + (y : ℂ) ^ 2))) =
        ((c : ℂ) ^ 2 - Complex.I ^ 2 * (y : ℂ) ^ 2) / ((c : ℂ) ^ 2 + (y : ℂ) ^ 2) := by ring
    push_cast; rw [hid, Complex.I_sq]; field_simp [hd_c]; ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ ((c : ℂ) + (y : ℂ) * Complex.I)⁻¹) volume (-R) R :=
    (continuousOn_of_forall_continuousAt fun y _ ↦
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt.inv₀
        fun h0 ↦ hc (by simpa using congrArg Complex.re h0)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp only [F]; rw [neg_sq, neg_div, Real.arctan_neg]; push_cast; ring

private lemma integral_boundary_rect_inv_add {a b : ℝ} {n : ℕ} {R : ℝ}
    (ha : a < -(n : ℝ)) (hb : -(n : ℝ) < b) (hR : 0 < R) :
    (((∫ x : ℝ in a..b, ((x : ℂ) + (-R : ℝ) * Complex.I + (n : ℂ))⁻¹) -
        (∫ x : ℝ in a..b, ((x : ℂ) + (R : ℝ) * Complex.I + (n : ℂ))⁻¹)) +
        Complex.I • (∫ y : ℝ in (-R)..R, ((b : ℂ) + (y : ℂ) * Complex.I + (n : ℂ))⁻¹)) -
      Complex.I • (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * Complex.I + (n : ℂ))⁻¹) =
        2 * Real.pi * Complex.I := by
  have hv : ∀ c : ℝ, c + (n : ℝ) ≠ 0 →
      (∫ y : ℝ in (-R)..R, ((c : ℂ) + (y : ℂ) * Complex.I + (n : ℂ))⁻¹) =
        ((2 * Real.arctan (R / (c + (n : ℝ))) : ℝ) : ℂ) := fun c hc ↦ by
    simpa only [show ∀ y : ℝ, (c : ℂ) + (y : ℂ) * Complex.I + (n : ℂ) =
      (((c + (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) by intro y; push_cast; ring] using
      vertical_inv_add_integral hc R
  have hne_im : ∀ (x s : ℝ), s ≠ 0 → (x : ℂ) + (s : ℂ) * Complex.I + (n : ℂ) ≠ 0 :=
    fun x s hs h0 ↦ hs (by simpa using congrArg Complex.im h0)
  have hint_im : ∀ s : ℝ, s ≠ 0 → IntervalIntegrable
      (fun x : ℝ ↦ ((x : ℂ) + (s : ℂ) * Complex.I + (n : ℂ))⁻¹) volume a b := fun s hs ↦
    (continuousOn_of_forall_continuousAt fun x _ ↦
      ((Complex.continuous_ofReal.add continuous_const).add continuous_const).continuousAt.inv₀
        (hne_im x s hs)).intervalIntegrable
  have hbot := hint_im (-R) (neg_ne_zero.mpr hR.ne'); have htop := hint_im R hR.ne'
  have hhoriz_eq : (∫ x : ℝ in a..b, ((x : ℂ) + (-R : ℝ) * Complex.I + (n : ℂ))⁻¹) -
        (∫ x : ℝ in a..b, ((x : ℂ) + (R : ℝ) * Complex.I + (n : ℂ))⁻¹) =
      Complex.I * ((2 * (Real.arctan ((b + (n : ℝ)) / R) -
        Real.arctan ((a + (n : ℝ)) / R)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub hbot htop]
    let F : ℝ → ℂ := fun x ↦ Complex.I * ((2 * Real.arctan ((x + (n : ℝ)) / R) : ℝ) : ℂ)
    have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt F
        (((x : ℂ) + (-R : ℝ) * Complex.I + (n : ℂ))⁻¹ -
          ((x : ℂ) + (R : ℝ) * Complex.I + (n : ℂ))⁻¹) x := fun x _ ↦ by
      have hd_arc : HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan ((t + (n : ℝ)) / R))
          (2 * R / ((x + (n : ℝ)) ^ 2 + R ^ 2)) x := by
        simpa [Function.comp_def] using (((Real.hasDerivAt_arctan ((x + (n : ℝ)) / R)).comp x
          (((hasDerivAt_id' x).add_const (n : ℝ)).div_const R)).const_mul 2).congr_deriv
          (by field_simp [hR.ne']; ring)
      convert hd_arc.ofReal_comp.const_mul Complex.I using 1
      have hne1 := hne_im x (-R) (neg_ne_zero.mpr hR.ne'); have hne2 := hne_im x R hR.ne'
      have hden_c : ((x : ℂ) + (n : ℂ)) ^ 2 + (R : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by positivity : 0 < (x + (n : ℝ)) ^ 2 + R ^ 2).ne'
      simp only [← one_div]; rw [div_sub_div 1 1 hne1 hne2, div_eq_iff (mul_ne_zero hne1 hne2)]
      have hden_eq : ((x : ℂ) + (n : ℂ)) ^ 2 + (R : ℂ) ^ 2 =
          ((x : ℂ) + (-R : ℝ) * Complex.I + (n : ℂ)) *
            ((x : ℂ) + (R : ℝ) * Complex.I + (n : ℂ)) := by
        rw [show ((x : ℂ) + (n : ℂ)) ^ 2 + (R : ℂ) ^ 2 =
          ((x : ℂ) + (n : ℂ)) ^ 2 - Complex.I ^ 2 * (R : ℂ) ^ 2 by rw [Complex.I_sq]; ring]
        push_cast; ring
      push_cast
      calc 1 * (↑x + ↑R * Complex.I + ↑n) - (↑x + (-↑R) * Complex.I + ↑n) * 1
          = Complex.I * (2 * (R : ℂ)) / ((↑x + ↑n) ^ 2 + ↑R ^ 2) * ((↑x + ↑n) ^ 2 + ↑R ^ 2) := by
            rw [div_mul_cancel₀ _ hden_c]; ring
        _ = _ := by rw [hden_eq]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hbot.sub htop)]
    dsimp only [F]; push_cast; ring
  rw [hhoriz_eq, hv b (by linarith), hv a (by linarith), smul_eq_mul, smul_eq_mul]
  let p : ℝ := -(a + (n : ℝ)); let q : ℝ := b + (n : ℝ)
  have harc : ∀ u > 0, Real.arctan (u / R) + Real.arctan (R / u) = Real.pi / 2 := fun u hu ↦ by
    rw [show u / R = (R / u)⁻¹ by field_simp, Real.arctan_inv_of_pos (div_pos hR hu)]; ring
  have h1 := harc q (by dsimp only [q]; linarith); have h2 := harc p (by dsimp only [p]; linarith)
  rw [show a + (n : ℝ) = -p by dsimp only [p]; ring, show b + (n : ℝ) = q from rfl]
  simp only [neg_div, div_neg, Real.arctan_neg]
  have hsum : ((Real.arctan (q / R) + Real.arctan (R / q) +
      (Real.arctan (p / R) + Real.arctan (R / p)) : ℝ) : ℂ) = Real.pi := by
    exact_mod_cast (by linarith : Real.arctan (q / R) + Real.arctan (R / q) +
      (Real.arctan (p / R) + Real.arctan (R / p)) = Real.pi)
  push_cast at hsum ⊢; linear_combination 2 * Complex.I * hsum

private lemma prod_neg_natCast_add_range (n : ℕ) :
    (∏ k ∈ Finset.range n, (-(n : ℂ) + (k : ℂ))) = (-1 : ℂ) ^ n * (n.factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift : (∏ k ∈ Finset.range n, (-((n + 1 : ℕ) : ℂ) + ((k + 1 : ℕ) : ℂ))) =
        ∏ k ∈ Finset.range n, (-(n : ℂ) + (k : ℂ)) :=
      Finset.prod_congr rfl fun k _ ↦ by push_cast; ring
    rw [Finset.prod_range_succ', hshift, ih, Nat.factorial_succ]; push_cast; ring

private lemma add_nat_ne_zero_of_ball {n : ℕ} {s : ℂ} (hs : s ∈ Metric.ball (-(n : ℂ)) 1)
    {k : ℕ} (hk : k < n) : s + (k : ℂ) ≠ 0 := fun h0 ↦ by
  have hdist : ‖s + (n : ℂ)‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hs
  rw [show s + (n : ℂ) = ((n : ℂ) - (k : ℂ)) by linear_combination h0,
    ← Nat.cast_sub hk.le, Complex.norm_natCast] at hdist
  have : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  linarith

private lemma norm_Gamma_mul_H_neg_half_int_le {θ δ₀ C P C_G t : ℝ} {H : ℂ → ℂ}
    (hδ₀ : 0 < δ₀) (hH_bd : ∀ z : ℂ, -δ₀ < z.re →
      ‖H z‖ ≤ C * Real.exp (P * z.re + (Real.pi / 2 - θ) * |z.im|)) (ht : 0 < t)
    (hgam_N : ∀ (N : ℕ) (τ : ℝ),
      ‖Complex.Gamma (-((N : ℂ) + 1 / 2) + (τ : ℂ) * Complex.I)‖ ≤
        C_G * Real.exp N / ((N + 1 : ℝ) ^ (N + 1)) * Real.exp (-Real.pi * |τ| / 2))
    (N : ℕ) (y : ℝ) :
    ‖Complex.Gamma (-((N : ℂ) + 1 / 2) + (y : ℂ) * Complex.I) *
        H (-(-((N : ℂ) + 1 / 2) + (y : ℂ) * Complex.I)) *
        (t : ℂ) ^ (-(-((N : ℂ) + 1 / 2) + (y : ℂ) * Complex.I))‖ ≤
      C_G * Real.exp N / ((N + 1 : ℝ) ^ (N + 1)) * C *
        Real.exp (P * ((N : ℝ) + 1 / 2)) * t ^ ((N : ℝ) + 1 / 2) * Real.exp (-θ * |y|) := by
  have hg_le := hgam_N N y
  have hH_le := hH_bd (-(-((N : ℂ) + 1 / 2) + (y : ℂ) * Complex.I))
    (by simp; linarith [hδ₀, Nat.cast_nonneg (α := ℝ) N])
  rw [show (-(-((N : ℂ) + 1 / 2) + (y : ℂ) * Complex.I)).re = (N : ℝ) + 1 / 2 by simp,
    show |(-(-((N : ℂ) + 1 / 2) + (y : ℂ) * Complex.I)).im| = |y| by simp] at hH_le
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    show (-(-((N : ℂ) + 1 / 2) + (y : ℂ) * Complex.I)).re = (N : ℝ) + 1 / 2 by simp]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hg_le hH_le (norm_nonneg _) ((norm_nonneg _).trans hg_le))
    (Real.rpow_nonneg ht.le _)).trans_eq ?_
  rw [Real.exp_add (P * ((N : ℝ) + 1 / 2))]
  calc C_G * Real.exp N / ((N + 1 : ℝ) ^ (N + 1)) * Real.exp (-Real.pi * |y| / 2) *
        (C * (Real.exp (P * ((N : ℝ) + 1 / 2)) * Real.exp ((Real.pi / 2 - θ) * |y|))) *
        t ^ ((N : ℝ) + 1 / 2)
      = C_G * Real.exp N / ((N + 1 : ℝ) ^ (N + 1)) * C * Real.exp (P * ((N : ℝ) + 1 / 2)) *
          t ^ ((N : ℝ) + 1 / 2) *
          (Real.exp (-Real.pi * |y| / 2) * Real.exp ((Real.pi / 2 - θ) * |y|)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Contour-shift series identity for Ramanujan's Master Theorem: under Hardy's vertical strip
bound on `{z : ℂ | -δ₀ < z.re}`, `mellinInv σ (fun s ↦ Gamma s * H (-s)) t` equals
`∑' n : ℕ, H n * (-t) ^ n / n!` for every `σ ∈ Ioo 0 δ₀` and `t > 0`. -/
theorem mellinInv_Gamma_mul_eq_series {θ δ₀ C P σ t : ℝ} {H : ℂ → ℂ}
    (hθ : 0 < θ) (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hH_diff : DifferentiableOn ℂ H {z : ℂ | -δ₀ < z.re}) (hC : 0 < C)
    (hH_bd : ∀ z : ℂ, -δ₀ < z.re →
      ‖H z‖ ≤ C * Real.exp (P * z.re + (Real.pi / 2 - θ) * |z.im|))
    (hσ : σ ∈ Set.Ioo (0 : ℝ) δ₀) (ht : 0 < t) :
    mellinInv σ (fun s ↦ Complex.Gamma s * H (-s)) t =
      ∑' n : ℕ, H (n : ℂ) * (-t : ℂ) ^ n / (n.factorial : ℂ) := by
  classical
  let φ : ℂ → ℂ := fun s ↦ Complex.Gamma s * H (-s)
  let G : ℂ → ℂ := fun s ↦ φ s * (t : ℂ) ^ (-s)
  let res : ℕ → ℂ := fun n ↦ ((-1 : ℂ) ^ n / (n.factorial : ℂ)) * H (n : ℂ) * (t : ℂ) ^ n
  let M : ℕ → ℂ → ℂ := fun k u ↦
    (Complex.Gamma (u + ((k + 1 : ℕ) : ℂ)) / ∏ j ∈ Finset.range k, (u + (j : ℂ))) *
      H (-u) * (t : ℂ) ^ (-u)
  have hpow_diff : Differentiable ℂ (fun u : ℂ ↦ (t : ℂ) ^ (-u)) :=
    differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
  have hG_diff_at : ∀ {s : ℂ}, s.re < δ₀ → (∀ n : ℕ, s ≠ -(n : ℂ)) →
      DifferentiableAt ℂ G s := fun {s} hs hs_ne ↦
    ((Complex.differentiableAt_Gamma s hs_ne).mul ((hH_diff.differentiableAt (mem_nhds_lt_re (-s)
      (by simp only [Complex.neg_re, neg_lt_neg_iff]; exact hs))).comp s
      differentiableAt_id.neg)).mul (hpow_diff s)
  have hM_val : ∀ k : ℕ, M k (-(k : ℂ)) = res k := fun k ↦ by
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hpole : Complex.Gamma 1 / ((-1 : ℂ) ^ k * (k.factorial : ℂ)) =
        (-1 : ℂ) ^ k / (k.factorial : ℂ) := by
      rw [Complex.Gamma_one, div_eq_div_iff (mul_ne_zero (pow_ne_zero k (by norm_num)) hfac) hfac]
      linear_combination -(k.factorial : ℂ) * hsq
    dsimp only [M, res]
    rw [show -(k : ℂ) + ((k + 1 : ℕ) : ℂ) = 1 by push_cast; ring, prod_neg_natCast_add_range,
      hpole, neg_neg, Complex.cpow_natCast]
  have hM_diff : ∀ k : ℕ, DifferentiableAt ℂ (M k) (-(k : ℂ)) := fun k ↦ by
    have hgam := (Complex.hasDerivAt_Gamma_of_re_pos (s := -(k : ℂ) + ((k + 1 : ℕ) : ℂ))
      (by simp)).differentiableAt.comp (-(k : ℂ))
      (differentiableAt_id.add (differentiableAt_const _))
    have hden_ne : (∏ j ∈ Finset.range k, (-(k : ℂ) + (j : ℂ))) ≠ 0 := by
      rw [prod_neg_natCast_add_range]
      exact mul_ne_zero (pow_ne_zero k (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    have hH_at := (hH_diff.differentiableAt (mem_nhds_lt_re (-(-(k : ℂ)))
      (by simp; linarith [hδ₀.1, Nat.cast_nonneg (α := ℝ) k]))).comp _ differentiableAt_id.neg
    exact ((hgam.div (by fun_prop) hden_ne).mul hH_at).mul (hpow_diff _)
  have hG_pole_eq : ∀ (k : ℕ) {u : ℂ}, u ∈ Metric.ball (-(k : ℂ)) 1 → u ≠ -(k : ℂ) →
      G u - res k / (u + (k : ℂ)) = slope (M k) (-(k : ℂ)) u := fun k {u} hu hne ↦ by
    have huk : u + (k : ℂ) ≠ 0 := fun h0 ↦ hne (by linear_combination h0)
    have hrec := Gamma_add_nat_eq_prod_mul_Gamma (k + 1) fun j hj ↦
      (Nat.lt_succ_iff.mp hj).lt_or_eq.elim (add_nat_ne_zero_of_ball hu) (fun h ↦ h ▸ huk)
    rw [Finset.prod_range_succ] at hrec
    have hprod_ne : (∏ j ∈ Finset.range k, (u + (j : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ add_nat_ne_zero_of_ball hu (Finset.mem_range.mp hj)
    have hGu : (u + (k : ℂ)) * G u = M k u := by
      dsimp only [G, φ, M]; rw [← show (u + (k : ℂ)) * Complex.Gamma u =
        Complex.Gamma (u + ((k + 1 : ℕ) : ℂ)) / ∏ j ∈ Finset.range k, (u + (j : ℂ)) by
        rw [eq_div_iff hprod_ne, hrec]; ring]; ring
    rw [slope_def_field, sub_neg_eq_add, hM_val k, ← hGu]; field_simp [huk]
  obtain ⟨C_G, _, hgam_N⟩ := exists_norm_Gamma_neg_half_int_le
  have hvert_step : ∀ N : ℕ,
      mellinInv σ φ t - (2 * (Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ, G (-((N : ℝ) + 1 / 2) + (y : ℂ) * Complex.I) =
        ∑ n ∈ Finset.range (N + 1), res n := by
    intro N; let a : ℝ := -((N : ℝ) + 1 / 2)
    let S_fin : Finset ℂ := (Finset.range (N + 1)).image (fun k : ℕ ↦ -(k : ℂ))
    let G_reg : ℂ → ℂ := fun s ↦
      if h : ∃ k : ℕ, k ∈ Finset.range (N + 1) ∧ s = -(k : ℂ) then
        deriv (M (Classical.choose h)) (-((Classical.choose h : ℕ) : ℂ)) -
          ∑ n ∈ (Finset.range (N + 1)).erase (Classical.choose h), res n / (s + (n : ℂ))
      else G s - ∑ n ∈ Finset.range (N + 1), res n / (s + (n : ℂ))
    let U : Set ℂ := {s : ℂ | -((N : ℝ) + 3 / 4) < s.re ∧ s.re < δ₀}
    have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
    have hnot_nat_of_US : ∀ {s : ℂ}, s ∈ U → s ∉ (S_fin : Set ℂ) → ∀ n : ℕ, s ≠ -(n : ℂ) := by
      intro s hsU hsS n hsn
      rcases le_or_gt n N with hnN | hnN
      · exact hsS (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨n, Finset.mem_range.mpr (by omega), hsn.symm⟩))
      · have hre := congrArg Complex.re hsn; simp at hre
        have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnN
        linarith [hsU.1]
    have hdiff_US : ∀ s ∈ U \ (S_fin : Set ℂ), DifferentiableAt ℂ G_reg s := by
      rintro s ⟨hsU, hsS⟩
      have hev : G_reg =ᶠ[𝓝 s] fun u ↦
          G u - ∑ n ∈ Finset.range (N + 1), res n / (u + (n : ℂ)) := by
        filter_upwards [(hU_open.sdiff S_fin.finite_toSet.isClosed).mem_nhds ⟨hsU, hsS⟩] with u hu
        have hnot : ¬ ∃ k ∈ Finset.range (N + 1), u = -(k : ℂ) := fun ⟨k, hk, huk⟩ ↦
          hu.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hk, huk.symm⟩))
        simp only [G_reg, dite_eq_right hnot]
      have hsum_diff : DifferentiableAt ℂ
          (fun u ↦ ∑ n ∈ Finset.range (N + 1), res n / (u + (n : ℂ))) s :=
        DifferentiableAt.fun_sum fun n _ ↦ (differentiableAt_const _).div
          (differentiableAt_id.add (differentiableAt_const _))
          (fun h0 ↦ hnot_nat_of_US hsU hsS n (by linear_combination h0))
      exact ((hG_diff_at hsU.2 (hnot_nat_of_US hsU hsS)).sub hsum_diff).congr_of_eventuallyEq hev
    have hcont_US : ∀ s ∈ U, ContinuousAt G_reg s := fun s hsU ↦ by
      by_cases hsS : s ∈ (S_fin : Set ℂ)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hsS)
        have hval_k : G_reg (-(k : ℂ)) = deriv (M k) (-(k : ℂ)) -
            ∑ n ∈ (Finset.range (N + 1)).erase k, res n / (-(k : ℂ) + (n : ℂ)) := by
          have hex : ∃ m : ℕ, m ∈ Finset.range (N + 1) ∧ -(k : ℂ) = -(m : ℂ) := ⟨k, hk, rfl⟩
          dsimp only [G_reg]
          rw [dite_eq_left hex,
            (Nat.cast_injective (neg_inj.mp (Classical.choose_spec hex).2)).symm]
        let S_er : Finset ℂ := ((Finset.range (N + 1)).erase k).image (fun n : ℕ ↦ -(n : ℂ))
        have hk_mem_er : -(k : ℂ) ∈ U \ (S_er : Set ℂ) := by
          have hkn : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          refine ⟨⟨by simp; linarith, by simp; linarith [hδ₀.1, Nat.cast_nonneg (α := ℝ) k]⟩,
            fun hmem ↦ ?_⟩
          obtain ⟨n, hn, hnk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
          exact (Finset.mem_erase.mp hn).1 (Nat.cast_injective (neg_inj.mp hnk))
        have hlim_sum : Tendsto
            (fun u ↦ ∑ n ∈ (Finset.range (N + 1)).erase k, res n / (u + (n : ℂ)))
            (𝓝[≠] (-(k : ℂ)))
            (𝓝 (∑ n ∈ (Finset.range (N + 1)).erase k, res n / (-(k : ℂ) + (n : ℂ)))) :=
          (DifferentiableAt.fun_sum fun n hn ↦ (differentiableAt_const _).div
            (differentiableAt_id.add (differentiableAt_const _)) fun h0 ↦
              (Finset.mem_erase.mp hn).1
                (Nat.cast_injective (by linear_combination h0))).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        refine continuousWithinAt_compl_self.mp <| by
          rw [ContinuousWithinAt, hval_k]
          refine (((hM_diff k).hasDerivAt.tendsto_slope).sub hlim_sum).congr' ?_
          filter_upwards [nhdsWithin_le_nhds
            (((hU_open.sdiff S_er.finite_toSet.isClosed).inter Metric.isOpen_ball).mem_nhds
              ⟨hk_mem_er, Metric.mem_ball_self one_pos⟩), self_mem_nhdsWithin] with u hu hune
          have hnot_u : ¬ ∃ m ∈ Finset.range (N + 1), u = -(m : ℂ) := by
            rintro ⟨m, hm, hum⟩
            by_cases hmk : m = k
            · exact hune (by simpa [hmk] using hum)
            · exact hu.1.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨m, Finset.mem_erase.mpr ⟨hmk, hm⟩, hum.symm⟩))
          dsimp only [G_reg]; rw [dite_eq_right hnot_u, ← hG_pole_eq k hu.2 hune]
          rw [← Finset.add_sum_erase _ (fun n ↦ res n / (u + (n : ℂ))) hk]; ring
      · exact (hdiff_US s ⟨hsU, hsS⟩).continuousAt
    have hrect : ∀ R : ℝ, 1 ≤ R →
        (((∫ x : ℝ in a..σ, G ((x : ℂ) + (-R : ℝ) * Complex.I)) -
            (∫ x : ℝ in a..σ, G ((x : ℂ) + (R : ℝ) * Complex.I))) +
            Complex.I * (∫ y : ℝ in (-R)..R, G ((σ : ℂ) + (y : ℂ) * Complex.I))) -
          Complex.I * (∫ y : ℝ in (-R)..R, G ((a : ℂ) + (y : ℂ) * Complex.I)) =
            (2 * Real.pi * Complex.I) * ∑ n ∈ Finset.range (N + 1), res n := by
      intro R hR
      let z₀ : ℂ := (a : ℂ) + (-R : ℝ) * Complex.I; let w₀ : ℂ := (σ : ℂ) + (R : ℝ) * Complex.I
      have hre_z : z₀.re = a := by simp [z₀]
      have hre_w : w₀.re = σ := by simp [w₀]
      have him_z : z₀.im = -R := by simp [z₀]
      have him_w : w₀.im = R := by simp [w₀]
      have hsub_U : (Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im) ⊆ U := by
        rintro s ⟨hsre, _⟩
        rw [hre_z, hre_w, Set.uIcc_of_le (by dsimp only [a]; linarith [hσ.1])] at hsre
        exact ⟨by dsimp only [a] at hsre; linarith [hsre.1], hsre.2.trans_lt hσ.2⟩
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        G_reg z₀ w₀ (S_fin : Set ℂ) S_fin.countable_toSet
        (continuousOn_of_forall_continuousAt fun s hs ↦ hcont_US s (hsub_U hs))
        fun s hs ↦ hdiff_US s ⟨hsub_U ⟨Set.Ioo_subset_Icc_self hs.1.1,
          Set.Ioo_subset_Icc_self hs.1.2⟩, hs.2⟩
      rw [hre_z, hre_w, him_z, him_w, smul_eq_mul, smul_eq_mul] at hcauchy
      have hseg : ∀ (p : ℝ → ℂ) (c d : ℝ), Continuous p →
          (∀ x ∈ Set.uIcc c d, p x ∈ U ∧ p x ∉ (S_fin : Set ℂ)) →
          (∫ x : ℝ in c..d, G_reg (p x)) = (∫ x : ℝ in c..d, G (p x)) -
            ∑ n ∈ Finset.range (N + 1), res n * ∫ x : ℝ in c..d, (p x + (n : ℂ))⁻¹ := by
        intro p c d hp hp_mem
        have hcong : Set.EqOn (fun x ↦ G_reg (p x))
            (fun x ↦ G (p x) - ∑ n ∈ Finset.range (N + 1), res n / (p x + (n : ℂ)))
            (Set.uIcc c d) := fun x hx ↦ by
          have hnot : ¬ ∃ k ∈ Finset.range (N + 1), p x = -(k : ℂ) := fun ⟨k, hk, heq⟩ ↦
            (hp_mem x hx).2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hk, heq.symm⟩))
          simp only [G_reg, dite_eq_right hnot]
        have hG_int : IntervalIntegrable (fun x ↦ G (p x)) volume c d :=
          (continuousOn_of_forall_continuousAt fun x hx ↦ ContinuousAt.comp (g := G)
            (hG_diff_at (hp_mem x hx).1.2 (hnot_nat_of_US (hp_mem x hx).1
              (hp_mem x hx).2)).continuousAt hp.continuousAt).intervalIntegrable
        have hterm_int : ∀ n ∈ Finset.range (N + 1),
            IntervalIntegrable (fun x ↦ res n / (p x + (n : ℂ))) volume c d := fun n _ ↦
          (continuousOn_of_forall_continuousAt fun x hx ↦
            continuousAt_const.div (hp.continuousAt.fun_add continuousAt_const) fun h0 ↦
              hnot_nat_of_US (hp_mem x hx).1 (hp_mem x hx).2 n
                (by linear_combination h0)).intervalIntegrable
        have hsum_int : IntervalIntegrable
            (fun x : ℝ ↦ ∑ n ∈ Finset.range (N + 1), res n / (p x + (n : ℂ))) volume c d := by
          convert IntervalIntegrable.sum (Finset.range (N + 1)) hterm_int using 1
          ext x; simp only [Finset.sum_apply]
        rw [intervalIntegral.integral_congr hcong, intervalIntegral.integral_sub hG_int hsum_int,
          intervalIntegral.integral_finsetSum hterm_int]
        congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
      have hhoriz_seg : ∀ s_im : ℝ, s_im = -R ∨ s_im = R →
          (∫ x : ℝ in a..σ, G_reg ((x : ℂ) + (s_im : ℂ) * Complex.I)) =
            (∫ x : ℝ in a..σ, G ((x : ℂ) + (s_im : ℂ) * Complex.I)) -
              ∑ n ∈ Finset.range (N + 1), res n *
                ∫ x : ℝ in a..σ, ((x : ℂ) + (s_im : ℂ) * Complex.I + (n : ℂ))⁻¹ :=
        fun s_im hs_im ↦ hseg (fun x : ℝ ↦ (x : ℂ) + (s_im : ℂ) * Complex.I) a σ (by fun_prop)
          fun x hx ↦ ⟨hsub_U ⟨by simpa [hre_z, hre_w] using hx,
            by rcases hs_im with rfl | rfl <;> simp [him_z, him_w]⟩, fun hmem ↦ by
            obtain ⟨k, _, hkeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
            have him := congrArg Complex.im hkeq; simp at him
            rcases hs_im with rfl | rfl <;> linarith⟩
      have hright := hseg (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I) (-R) R (by fun_prop)
        fun y hy ↦ ⟨hsub_U ⟨by simp [hre_z, hre_w], by simpa [him_z, him_w] using hy⟩,
          fun hmem ↦ by
            obtain ⟨k, _, hkeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
            have hre := congrArg Complex.re hkeq; simp at hre
            linarith [hσ.1, Nat.cast_nonneg (α := ℝ) k]⟩
      have hleft := hseg (fun y : ℝ ↦ (a : ℂ) + (y : ℂ) * Complex.I) (-R) R (by fun_prop)
        fun y hy ↦ ⟨hsub_U ⟨by simp [hre_z, hre_w], by simpa [him_z, him_w] using hy⟩,
          fun hmem ↦ by
            obtain ⟨k, _, hkeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
            have hre : -((N : ℝ) + 1 / 2) = -(k : ℝ) := by
              simpa [a] using (congrArg Complex.re hkeq).symm
            have : 2 * N + 1 = 2 * k := by
              exact_mod_cast neg_inj.mp (by linarith : -(2 * (N : ℝ) + 1) = -(2 * (k : ℝ)))
            omega⟩
      rw [hhoriz_seg (-R) (Or.inl rfl), hhoriz_seg R (Or.inr rfl), hright, hleft] at hcauchy
      have hsum_eq :
          (((∑ n ∈ Finset.range (N + 1), res n * ∫ x in a..σ, (↑x + ↑(-R) * Complex.I + ↑n)⁻¹) -
            (∑ n ∈ Finset.range (N + 1), res n * ∫ x in a..σ, (↑x + ↑R * Complex.I + ↑n)⁻¹)) +
            Complex.I *
              (∑ n ∈ Finset.range (N + 1), res n * ∫ y in -R..R, (↑σ + ↑y * Complex.I + ↑n)⁻¹) -
            Complex.I *
              (∑ n ∈ Finset.range (N + 1), res n * ∫ y in -R..R, (↑a + ↑y * Complex.I + ↑n)⁻¹)) =
          (2 * Real.pi * Complex.I) * ∑ n ∈ Finset.range (N + 1), res n := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hle : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hrect_n := integral_boundary_rect_inv_add (a := a) (b := σ) (n := n)
          (by dsimp only [a]; linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n, hσ.1])
          (zero_lt_one.trans_le hR)
        rw [smul_eq_mul, smul_eq_mul] at hrect_n; linear_combination (res n) * hrect_n
      linear_combination hcauchy + hsum_eq
    have hR_horiz : ∀ s_fn : ℝ → ℝ, (∀ R : ℝ, 1 ≤ R → s_fn R = R ∨ s_fn R = -R) →
        Tendsto (fun R : ℝ ↦ ∫ x : ℝ in a..σ, G ((x : ℂ) + (s_fn R : ℂ) * Complex.I))
          atTop (𝓝 0) := by
      intro s_fn hs_fn
      obtain ⟨M_h, _, hbd⟩ := gamma_mul_H_strip_tail_bound
        (a₀ := a) (a₁ := σ) hθ hC hH_bd hσ.2 (by linarith [hσ.2, hδ₀.2])
      let M_t : ℝ := max (t ^ (-a)) (t ^ (-σ))
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (g := fun R : ℝ ↦ M_h * M_t * |σ - a| * Real.exp (-(θ / 2) * R))
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        have hs_abs : |s_fn R| = R := by
          rcases hs_fn R hR with h | h <;> simp [h, abs_of_pos (zero_lt_one.trans_le hR)]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := M_h * Real.exp (-(θ / 2) * R) * M_t) (a := a) (b := σ) fun x hx ↦ ?_).trans
          (le_of_eq (by ring))
        rw [Set.uIoc_of_le (by dsimp only [a]; linarith [hσ.1])] at hx
        have hxm : x ∈ Set.Icc a σ := ⟨hx.1.le, hx.2⟩
        have hφ_le := (hbd x hxm (s_fn R) (by linarith [hs_abs])).trans (by rw [hs_abs])
        have ht_le : ‖(t : ℂ) ^ (-((x : ℂ) + (s_fn R : ℂ) * Complex.I))‖ ≤ M_t := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos ht,
            show (-((x : ℂ) + (s_fn R : ℂ) * Complex.I)).re = -x by simp]
          rcases le_or_gt 1 t with ht1 | ht1
          · exact (Real.rpow_le_rpow_of_exponent_le ht1 (neg_le_neg hxm.1)).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow_of_exponent_ge ht ht1.le (neg_le_neg hxm.2)).trans
              (le_max_right _ _)
        dsimp only [G]; rw [norm_mul]
        exact (mul_le_mul hφ_le ht_le (norm_nonneg _) (by positivity)).trans
          (by rw [mul_right_comm])
      · have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-(θ / 2) * R)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp <|
            (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop (half_pos hθ))).congr
              fun _ ↦ by rw [id_eq]; ring
        simpa using h0.const_mul (M_h * M_t * |σ - a|)
    have hG_left_int : Integrable (fun y : ℝ ↦ G ((a : ℂ) + (y : ℂ) * Complex.I)) volume := by
      have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ G ((a : ℂ) + (y : ℂ) * Complex.I)) volume := by
        refine (continuous_iff_continuousAt.mpr fun y ↦ ?_).aestronglyMeasurable
        refine (hG_diff_at (by dsimp only [a]; simp; linarith [hδ₀.1, Nat.cast_nonneg (α := ℝ) N])
          fun n h0 ↦ ?_).continuousAt.comp (by fun_prop : Continuous fun τ : ℝ ↦
            (a : ℂ) + (τ : ℂ) * Complex.I).continuousAt
        have hre : -((N : ℝ) + 1 / 2) = -(n : ℝ) := by simpa [a] using congrArg Complex.re h0
        have : 2 * N + 1 = 2 * n := by
          exact_mod_cast neg_inj.mp (by linarith : -(2 * (N : ℝ) + 1) = -(2 * (n : ℝ)))
        omega
      refine ((integrable_exp_neg_abs hθ).const_mul (C_G * Real.exp N / ((N + 1 : ℝ) ^ (N + 1)) *
        C * Real.exp (P * ((N : ℝ) + 1 / 2)) * t ^ ((N : ℝ) + 1 / 2))).mono' hmeas
        (.of_forall fun y ↦ by
          simpa only [G, φ, a, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_natCast,
            Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
            norm_Gamma_mul_H_neg_half_int_le hδ₀.1 hH_bd ht hgam_N N y)
    have hV_right : Tendsto (fun R : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-R)..R, G ((σ : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 (mellinInv σ φ t)) := by
      refine (tendsto_verticalSegmentIntegral_mellinInv ht
        (gamma_mul_H_verticalIntegrable hθ hδ₀.2.le hH_diff hC hH_bd hσ)).congr fun R ↦ ?_
      rw [mul_comm Complex.I, ← intervalIntegral.integral_mul_const]
    have hV_left : Tendsto (fun R : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-R)..R, G ((a : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 ((2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, G ((a : ℂ) + (y : ℂ) * Complex.I))) := by
      refine ((MeasureTheory.intervalIntegral_tendsto_integral hG_left_int
        tendsto_neg_atTop_atBot tendsto_id).const_mul (2 * (Real.pi : ℂ))⁻¹).congr fun R ↦ ?_
      have hpiI : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I = (2 * (Real.pi : ℂ))⁻¹ := by
        field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [id_eq, ← mul_assoc, hpiI]
    have hrect_lim := ((((hR_horiz (fun R ↦ -R) (fun _ _ ↦ Or.inr rfl)).const_mul
      (2 * Real.pi * Complex.I)⁻¹).sub
      ((hR_horiz (fun R ↦ R) (fun _ _ ↦ Or.inl rfl)).const_mul
        (2 * Real.pi * Complex.I)⁻¹)).add hV_right).sub hV_left
    rw [sub_self, zero_add] at hrect_lim
    have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hrect_const : Tendsto (fun _ : ℝ ↦ ∑ n ∈ Finset.range (N + 1), res n) atTop
        (𝓝 (mellinInv σ φ t -
          (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, G ((a : ℂ) + (y : ℂ) * Complex.I))) := by
      refine hrect_lim.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_)
      rw [← mul_sub, ← mul_add, ← mul_sub, hrect R hR, ← mul_assoc, inv_mul_cancel₀ h2piI_ne,
        one_mul]
    simp only [a, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] at hrect_const
    exact tendsto_nhds_unique hrect_const tendsto_const_nhds
  have hrem_zero : Tendsto (fun N : ℕ ↦
      (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, G (-((N : ℝ) + 1 / 2) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    let I_θ : ℝ := ∫ y : ℝ, Real.exp (-θ * |y|)
    let K₀ : ℝ := (2 * Real.pi)⁻¹ * (C_G * C * Real.exp (P / 2) * t ^ (1 / 2 : ℝ) * I_θ)
    let A : ℝ := t * Real.exp (P + 1)
    have hK₀_nn : 0 ≤ K₀ := mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (g := fun N : ℕ ↦ K₀ * (A ^ N / ((N + 1 : ℝ) ^ (N + 1)))) (fun _ ↦ norm_nonneg _) ?_ ?_)
    · intro N
      have h_int_le : ‖∫ y : ℝ, G (-((N : ℝ) + 1 / 2) + (y : ℂ) * Complex.I)‖ ≤
          C_G * C * Real.exp (P / 2) * t ^ (1 / 2 : ℝ) *
            (A ^ N / ((N + 1 : ℝ) ^ (N + 1))) * I_θ := by
        refine (norm_integral_le_integral_norm _).trans ?_; rw [← integral_const_mul]
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_exp_neg_abs hθ).const_mul _) (.of_forall fun y ↦ ?_)
        refine (norm_Gamma_mul_H_neg_half_int_le hδ₀.1 hH_bd ht hgam_N N y).trans_eq ?_
        rw [Real.rpow_add ht, Real.rpow_natCast,
          show P * ((N : ℝ) + 1 / 2) = (N : ℝ) * P + P / 2 by ring, Real.exp_add,
          Real.exp_nat_mul, show Real.exp (N : ℝ) = (Real.exp 1) ^ N by
            rw [← Real.exp_nat_mul, mul_one]]
        dsimp only [A]; rw [mul_pow, Real.exp_add, mul_pow]; ring
      rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact (mul_le_mul_of_nonneg_left h_int_le (by positivity)).trans_eq (by dsimp only [K₀]; ring)
    · obtain ⟨N₀, hN₀⟩ := exists_nat_ge A
      have hinv_nat : Tendsto (fun N : ℕ ↦ K₀ * ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul K₀
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hinv_nat
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hq_le : (A / ((N : ℝ) + 1)) ^ N ≤ 1 := pow_le_one₀ (by positivity)
        ((div_le_one (by positivity)).mpr ((hN₀.trans (Nat.cast_le.mpr hN)).trans (by linarith)))
      calc K₀ * (A ^ N / ((N : ℝ) + 1) ^ (N + 1))
          = K₀ * ((A / ((N : ℝ) + 1)) ^ N * ((N : ℝ) + 1)⁻¹) := by
            rw [pow_succ, div_pow]; field_simp
        _ ≤ K₀ * (1 * ((N : ℝ) + 1)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq_le (by positivity)) hK₀_nn
        _ = K₀ * ((N : ℝ) + 1)⁻¹ := by rw [one_mul]
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), res n)
      atTop (𝓝 (mellinInv σ φ t)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := mellinInv σ φ t)).sub hrem_zero).congr
      hvert_step
  have hres_summable : Summable res := by
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (t * Real.exp P)).mul_left C) fun n ↦ ?_
    have hHn : ‖H (n : ℂ)‖ ≤ C * Real.exp (P * (n : ℝ)) := by
      simpa using hH_bd (n : ℂ) (by simp; linarith [hδ₀.1, Nat.cast_nonneg (α := ℝ) n])
    dsimp only [res]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Complex.norm_natCast, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHn (by positivity))
      (by positivity)).trans_eq (by rw [mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) P]; ring)
  rw [tendsto_nhds_unique hsum_lim (hres_summable.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1))]
  refine tsum_congr fun n ↦ ?_; dsimp only [res]
  rw [show (-t : ℂ) ^ n = (-1 : ℂ) ^ n * (t : ℂ) ^ n by
    rw [show (-t : ℂ) = (-1 : ℂ) * (t : ℂ) by ring, mul_pow]]; ring

/-- Mellin transform identity for Hardy–Ramanujan functions: under Hardy's vertical strip bound on
`{z : ℂ | -δ₀ < z.re}`, `HasMellin (fun t : ℝ ↦ ∑' n : ℕ, H n * (-t) ^ n / n!) μ
(Gamma μ * H (-μ))` for every `0 < μ.re < δ₀`. -/
theorem ram_mellin_eq {θ δ₀ C P : ℝ} {H : ℂ → ℂ} {μ : ℂ}
    (hθ : 0 < θ) (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hH_diff : DifferentiableOn ℂ H {z : ℂ | -δ₀ < z.re}) (hC : 0 < C)
    (hH_bd : ∀ z : ℂ, -δ₀ < z.re →
      ‖H z‖ ≤ C * Real.exp (P * z.re + (Real.pi / 2 - θ) * |z.im|))
    (hμ0 : 0 < μ.re) (hμδ : μ.re < δ₀) :
    let f : ℂ → ℂ := fun w ↦ ∑' n : ℕ, H (n : ℂ) * w ^ n / (n.factorial : ℂ)
    HasMellin (fun t : ℝ ↦ f (-t)) μ (Complex.Gamma μ * H (-μ)) := by
  intro f; let φ : ℂ → ℂ := fun s ↦ Complex.Gamma s * H (-s)
  have hφ_diff : DifferentiableOn ℂ φ {z : ℂ | 0 < z.re ∧ z.re < δ₀} := fun z hz ↦
    ((Complex.hasDerivAt_Gamma_of_re_pos hz.1).differentiableAt.mul
      ((hH_diff.differentiableAt (mem_nhds_lt_re (-z)
        (by simp only [Complex.neg_re, neg_lt_neg_iff]; exact hz.2))).comp z
        differentiableAt_id.neg)).differentiableWithinAt
  have hφ_decay : ∀ σ₁ σ₂, 0 < σ₁ → σ₂ < δ₀ → ∀ ε > 0, ∃ T₀ : ℝ,
      ∀ τ : ℝ, T₀ ≤ |τ| → ∀ σ ∈ Set.Icc σ₁ σ₂, ‖φ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ ε := by
    intro σ₁ σ₂ _ hσ₂ ε hε
    obtain ⟨M, hM, hbd⟩ := gamma_mul_H_strip_tail_bound (a₀ := σ₁) (a₁ := σ₂) hθ hC hH_bd
      hσ₂ (by linarith [hσ₂, hδ₀.2])
    refine ⟨max 1 (-(Real.log (ε / M)) / (θ / 2)), fun τ hτ σ hσ ↦ ?_⟩
    have hlog : -(θ / 2) * |τ| ≤ Real.log (ε / M) := by
      have h1 : -(Real.log (ε / M)) / (θ / 2) ≤ |τ| := (le_max_right _ _).trans hτ
      nlinarith [(div_le_iff₀ (half_pos hθ)).mp h1]
    exact (hbd σ hσ τ ((le_max_left _ _).trans hτ)).trans <|
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) hM.le).trans_eq
        (by rw [Real.exp_log (div_pos hε hM)]; field_simp [hM.ne'])
  have hinv := hasMellin_mellinInv_of_strip (a := 0) (b := δ₀) (c := δ₀ / 2)
    ⟨half_pos hδ₀.1, half_lt_self hδ₀.1⟩ hμ0 hμδ hφ_diff
    (fun σ hσ ↦ gamma_mul_H_verticalIntegrable hθ hδ₀.2.le hH_diff hC hH_bd hσ) hφ_decay
  have heq_Ioi : Set.EqOn (fun t : ℝ ↦ f (-t)) (mellinInv (δ₀ / 2) φ) (Set.Ioi 0) := fun t ht ↦
    (mellinInv_Gamma_mul_eq_series hθ hδ₀ hH_diff hC hH_bd
      ⟨half_pos hδ₀.1, half_lt_self hδ₀.1⟩ ht).symm
  refine ⟨hinv.1.congr_fun (fun t ht ↦ by rw [heq_Ioi ht]) measurableSet_Ioi, ?_⟩
  change mellin (fun t : ℝ ↦ f (-t)) μ = φ μ
  rw [← hinv.2]; exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [heq_Ioi ht]

/-- Strip form of Hardy–Ramanujan's Master Theorem: for `-δ₀ < z.re < 0`,
`rayDifferintegral 1 z f 0 = H z`. -/
theorem ram_master_on_strip {θ δ₀ C P : ℝ} {H : ℂ → ℂ} {z : ℂ}
    (hθ : 0 < θ) (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hH_diff : DifferentiableOn ℂ H {z : ℂ | -δ₀ < z.re}) (hC : 0 < C)
    (hH_bd : ∀ z : ℂ, -δ₀ < z.re →
      ‖H z‖ ≤ C * Real.exp (P * z.re + (Real.pi / 2 - θ) * |z.im|))
    (hz0 : -δ₀ < z.re) (hz1 : z.re < 0) :
    let f : ℂ → ℂ := fun w ↦ ∑' n : ℕ, H (n : ℂ) * w ^ n / (n.factorial : ℂ)
    rayDifferintegral 1 z f 0 = H z := by
  intro f
  have hm := (ram_mellin_eq hθ hδ₀ hH_diff hC hH_bd (μ := -z) (by simp [hz1]) (by simp; linarith)).2
  rw [neg_neg] at hm; rw [rayDifferintegral_def, rayIntegral_def]
  have hint_eq : (∫ t : ℝ in Set.Ioi (0 : ℝ),
      f (0 - (t : ℂ) * 1) * ((t : ℂ) * 1) ^ (-z - 1) * 1) = mellin (fun t : ℝ ↦ f (-t)) (-z) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [zero_sub, mul_one, smul_eq_mul]; ring
  rw [hint_eq, hm, ← mul_assoc,
    inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos (by simp [hz1])), one_mul]

/-- Repaired Hardy–Ramanujan Master Theorem on `{z : ℂ | -1 < z.re}`:
if `H` is holomorphic on `{Re z > -1}` and satisfies Hardy's exponential strip growth on each
`{Re z > -δ₀}` (`δ₀ ∈ (0, 1)`), then `rayDifferintegral 1 z f 0 = H z` for `-1 < z.re < 0`. -/
theorem ram_master_repaired {θ : ℝ} {H : ℂ → ℂ} {z : ℂ}
    (hθ : 0 < θ) (hH_diff : DifferentiableOn ℂ H {z : ℂ | -1 < z.re})
    (hH_bd : ∀ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C P : ℝ, 0 < C ∧
      ∀ w : ℂ, -δ₀ < w.re →
        ‖H w‖ ≤ C * Real.exp (P * w.re + (Real.pi / 2 - θ) * |w.im|))
    (hz0 : -1 < z.re) (hz1 : z.re < 0) :
    let f : ℂ → ℂ := fun w ↦ ∑' n : ℕ, H (n : ℂ) * w ^ n / (n.factorial : ℂ)
    rayDifferintegral 1 z f 0 = H z := by
  let δ₀ : ℝ := (1 - z.re) / 2
  have hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [δ₀]; linarith, by dsimp only [δ₀]; linarith⟩
  obtain ⟨C, P, hC, hbd⟩ := hH_bd δ₀ hδ₀
  exact ram_master_on_strip hθ hδ₀
    (hH_diff.mono fun w hw ↦ (neg_lt_neg hδ₀.2).trans hw) hC hbd
    (by dsimp only [δ₀]; linarith) hz1

/-- Full differintegral form of Ramanujan's Master Theorem: for all `w : ℂ` and
`-δ₀ < z.re < 0`, `rayDifferintegral 1 z f w = ∑' k : ℕ, H (z + k) * w ^ k / k!`. -/
theorem ram_differintegral_repaired {θ δ₀ C P : ℝ} {H : ℂ → ℂ} {z w : ℂ}
    (hθ : 0 < θ) (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hH_diff : DifferentiableOn ℂ H {z : ℂ | -δ₀ < z.re}) (hC : 0 < C)
    (hH_bd : ∀ z : ℂ, -δ₀ < z.re →
      ‖H z‖ ≤ C * Real.exp (P * z.re + (Real.pi / 2 - θ) * |z.im|))
    (hz0 : -δ₀ < z.re) (hz1 : z.re < 0) :
    let f : ℂ → ℂ := fun u ↦ ∑' n : ℕ, H (n : ℂ) * u ^ n / (n.factorial : ℂ)
    rayDifferintegral 1 z f w = ∑' k : ℕ, H (z + (k : ℂ)) * w ^ k / (k.factorial : ℂ) := by
  intro f
  let H_w : ℂ → ℂ := fun ζ ↦ ∑' k : ℕ, H (ζ + (k : ℂ)) * w ^ k / (k.factorial : ℂ)
  let C_w : ℝ := C * Real.exp (Real.exp P * ‖w‖)
  have hk_bd : ∀ (ζ : ℂ) (k : ℕ), -δ₀ < ζ.re →
      ‖H (ζ + (k : ℂ)) * w ^ k / (k.factorial : ℂ)‖ ≤
        C * Real.exp (P * ζ.re + (Real.pi / 2 - θ) * |ζ.im|) *
          ((Real.exp P * ‖w‖) ^ k / (k.factorial : ℝ)) := fun ζ k hζ ↦ by
    have hk_le := hH_bd (ζ + (k : ℂ)) (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [show (ζ + (k : ℂ)).re = ζ.re + k by simp, show (ζ + (k : ℂ)).im = ζ.im by simp] at hk_le
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le (by positivity))
      (by positivity)).trans_eq (by
        rw [mul_add, add_right_comm (P * ζ.re), Real.exp_add, mul_pow,
          ← Real.exp_nat_mul, mul_comm (k : ℝ) P]; ring)
  have hH_w_bd : ∀ ζ : ℂ, -δ₀ < ζ.re →
      ‖H_w ζ‖ ≤ C_w * Real.exp (P * ζ.re + (Real.pi / 2 - θ) * |ζ.im|) := fun ζ hζ ↦ by
    have hs := (Real.summable_pow_div_factorial (Real.exp P * ‖w‖)).mul_left
      (C * Real.exp (P * ζ.re + (Real.pi / 2 - θ) * |ζ.im|))
    have hsm : Summable fun k : ℕ ↦ ‖H (ζ + (k : ℂ)) * w ^ k / (k.factorial : ℂ)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hk_bd ζ k hζ) hs
    refine (norm_tsum_le_tsum_norm hsm).trans <| (hsm.tsum_le_tsum (fun k ↦ hk_bd ζ k hζ)
      hs).trans_eq ?_
    rw [tsum_mul_left, tsum_pow_div_factorial_eq_exp]; dsimp only [C_w]; ring
  have hH_w_diff : DifferentiableOn ℂ H_w {ζ : ℂ | -δ₀ < ζ.re} := by
    intro ζ₀ (hζ₀ : -δ₀ < ζ₀.re)
    let r : ℝ := (ζ₀.re + δ₀) / 2; have hr : 0 < r := by dsimp only [r]; linarith
    let M₀ : ℝ := C * Real.exp (|P| * (|ζ₀.re| + r) + |Real.pi / 2 - θ| * (|ζ₀.im| + r))
    have hζ_mem : ∀ ζ ∈ Metric.ball ζ₀ r, -δ₀ < ζ.re ∧ |ζ.re| ≤ |ζ₀.re| + r ∧
        |ζ.im| ≤ |ζ₀.im| + r := fun ζ hζ ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hζ
      have hre := abs_le.mp ((Complex.abs_re_le_norm (ζ - ζ₀)).trans hζ.le)
      have him := abs_le.mp ((Complex.abs_im_le_norm (ζ - ζ₀)).trans hζ.le)
      rw [Complex.sub_re] at hre; rw [Complex.sub_im] at him
      exact ⟨by dsimp only [r] at *; linarith,
        abs_le.mpr ⟨by linarith [neg_abs_le ζ₀.re], by linarith [le_abs_self ζ₀.re]⟩,
        abs_le.mpr ⟨by linarith [neg_abs_le ζ₀.im], by linarith [le_abs_self ζ₀.im]⟩⟩
    exact (Complex.differentiableOn_tsum_of_summable_norm
      ((Real.summable_pow_div_factorial (Real.exp P * ‖w‖)).mul_left M₀)
      (fun k ζ hζ ↦ (((hH_diff.differentiableAt (mem_nhds_lt_re (ζ + (k : ℂ))
        (by simp; linarith [(hζ_mem ζ hζ).1, Nat.cast_nonneg (α := ℝ) k]))).comp ζ
        (differentiableAt_id.add (differentiableAt_const _))).mul_const _).div_const
        _|>.differentiableWithinAt)
      Metric.isOpen_ball fun k ζ hζ ↦ by
        obtain ⟨hζ0, hre_bd, him_bd⟩ := hζ_mem ζ hζ
        have hexp_le : Real.exp (P * ζ.re + (Real.pi / 2 - θ) * |ζ.im|) ≤
            Real.exp (|P| * (|ζ₀.re| + r) + |Real.pi / 2 - θ| * (|ζ₀.im| + r)) :=
          Real.exp_le_exp.mpr <| add_le_add
            ((le_abs_self (P * ζ.re)).trans
              (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hre_bd (abs_nonneg _)))
            ((le_abs_self ((Real.pi / 2 - θ) * |ζ.im|)).trans
              (by rw [abs_mul, abs_abs]; exact mul_le_mul_of_nonneg_left him_bd (abs_nonneg _)))
        exact (hk_bd ζ k hζ0).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le hC.le) (by positivity))).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) |>.differentiableWithinAt
  have hseries_eq : ∀ u : ℂ, (∑' n : ℕ, H_w (n : ℂ) * u ^ n / (n.factorial : ℂ)) = f (w + u) := by
    intro u
    let g : ℕ × ℕ → ℂ := fun p ↦
      H ((p.1 + p.2 : ℕ) : ℂ) * (u ^ p.1 / (p.1.factorial : ℂ)) * (w ^ p.2 / (p.2.factorial : ℂ))
    have hg_sum : Summable g := by
      refine Summable.of_norm_bounded
        (((Real.summable_pow_div_factorial (Real.exp P * ‖u‖)).mul_left C).mul_of_nonneg
          (Real.summable_pow_div_factorial (Real.exp P * ‖w‖))
          (fun _ ↦ by positivity) (fun _ ↦ by positivity)) fun p ↦ ?_
      have hp_le := hH_bd ((p.1 + p.2 : ℕ) : ℂ)
        (by simp; linarith [hδ₀.1, Nat.cast_nonneg (α := ℝ) (p.1 + p.2)])
      rw [show ((p.1 + p.2 : ℕ) : ℂ).re = (p.1 : ℝ) + (p.2 : ℝ) by simp,
        show ((p.1 + p.2 : ℕ) : ℂ).im = 0 by simp, abs_zero, mul_zero, add_zero] at hp_le
      dsimp only [g]; rw [norm_mul, norm_mul, norm_div, norm_div, norm_pow, norm_pow,
        Complex.norm_natCast, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_le (by positivity))
        (by positivity)).trans_eq (by rw [mul_add, Real.exp_add, mul_pow, mul_pow,
          ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_comm (p.1 : ℝ) P, mul_comm (p.2 : ℝ) P]; ring)
    have hlhs : (∑' p : ℕ × ℕ, g p) = ∑' n : ℕ, H_w (n : ℂ) * u ^ n / (n.factorial : ℂ) := by
      rw [hg_sum.tsum_prod' (fun b ↦ hg_sum.comp_injective (Prod.mk_right_injective b))]
      refine tsum_congr fun n ↦ ?_; dsimp only [H_w]
      have hmul : (∑' k : ℕ, H (n + k : ℂ) * w ^ k / k.factorial) * (u ^ n / n.factorial) =
          ∑' k : ℕ, (H ((n + k : ℕ) : ℂ) * (u ^ n / n.factorial) * (w ^ k / k.factorial)) := by
        rw [← tsum_mul_right]; exact tsum_congr fun k ↦ by push_cast; ring
      rw [← hmul]; ring
    have hrhs : (∑' p : ℕ × ℕ, g p) = f (w + u) := by
      let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
      rw [(e.tsum_eq g).symm.trans ((hg_sum.comp_injective e.injective).tsum_sigma'
        fun m ↦ (hasSum_fintype _).summable)]
      dsimp only [f]; refine tsum_congr fun m ↦ ?_
      simp only [e, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply,
        tsum_fintype, Finset.sum_coe_sort]
      have hbinom : (w + u) ^ m / (m.factorial : ℂ) = ∑ p ∈ Finset.antidiagonal m,
          (u ^ p.1 / (p.1.factorial : ℂ)) * (w ^ p.2 / (p.2.factorial : ℂ)) := by
        rw [add_comm w u, add_pow, Finset.sum_div,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ (u ^ i / (i.factorial : ℂ)) * (w ^ j / (j.factorial : ℂ))) m]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hc : ((m.choose k : ℕ) : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) =
            (m.factorial : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hfmk : ((m - k).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
        have hfm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hfk, hfmk, hfm]; rw [← hc]; ring
      calc ∑ p ∈ Finset.antidiagonal m, g p
          = ∑ p ∈ Finset.antidiagonal m,
              H (m : ℂ) * (u ^ p.1 / (p.1.factorial : ℂ) * (w ^ p.2 / (p.2.factorial : ℂ))) :=
            Finset.sum_congr rfl fun p hp ↦ by
              dsimp only [g]; rw [Finset.mem_antidiagonal.mp hp, mul_assoc]
        _ = H (m : ℂ) * (w + u) ^ m / (m.factorial : ℂ) := by
            rw [← Finset.mul_sum, ← hbinom, mul_div_assoc]
    exact hlhs.symm.trans hrhs
  have hmain := ram_master_on_strip hθ hδ₀ hH_w_diff (by positivity) hH_w_bd hz0 hz1
  refine Eq.trans ?_ hmain
  simp only [rayDifferintegral_def, rayIntegral_def]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [hseries_eq (0 - (t : ℂ) * 1), show w + (0 - (t : ℂ) * 1) = w - (t : ℂ) * 1 by ring]

end Papers.arxiv_2106_03935
