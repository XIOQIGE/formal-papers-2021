module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Diethelm, Hoang The Tuan, "Upper and
   lower estimates for the separation of solutions to fractional differential equations",
   arXiv:2110.13147, https://arxiv.org/abs/2110.13147, DOI:
   https://doi.org/10.1007/s13540-021-00007-x. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_2110_13147.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Papers.arxiv_2110_13147.Estimates
import Papers.arxiv_2110_13147.Fundamental
import Papers.arxiv_2110_13147.LinearVariation
import Papers.arxiv_2110_13147.MittagLefflerAsymptotics

/-!
# Application Example (Section 5)

Formalizes the concrete application example in Section 5 of Diethelm and Tuan
(`arXiv:2110.13147`), namely the non-autonomous linear equation
$${}^C D_{0+}^\alpha x(t) = a(t) x(t), \qquad a(t) = -\frac{1}{2}(1 + 4t + 3\cos(4t))$$
on $[0, \infty)$:

- `exCoeff`: coefficient function $a(t)$, continuity, and strict negativity $a(t) < 0$ for all
  $t \ge 0$.
- `exASupVal`: global supremum $A^* = \sup_{t \ge 0} a^*(t) = \sup_{t \ge 0} a(t) =
  \frac{1}{2}(\sqrt{8} - 1 - \pi + \arcsin \frac{1}{3}) < 0$.
- `ex_stability`: asymptotic stability of all solutions on $[0, \infty)$.
- `ex_linAInf_six`: exact running minimum at $T = 6$, $a_*(6) = -\frac{25}{2} - \frac{3}{2}\cos 24$.
- `ex_lStar_eq_neg_linAInf` and `ex_bounds_comparison`: identity $L(t) = -a(t)$, coincidence of the
  classical and new lower bounds, and for $\alpha = 0.65$, $x_{10} = 1$, $x_{20} = 2$, decay of
  the new upper bound to $0$ versus divergence of the classical upper bound to $+\infty$.

## Source correspondence

- `arXiv:2110.13147` (`Diethelm-Tuan-arxiv.tex`): Section 5, eq.
  `\label{eq:ex1}`, calculation of $a_*(6)$ and $A^*$, asymptotic stability, and comparison of the
  lower and upper bounds for $\alpha = 0.65$, $x_1(0) = 1$, $x_2(0) = 2$.

## Formalization Notes

- None in Section 5.
-/

public section

namespace Papers.arxiv_2110_13147

open Filter MeasureTheory Set
open scoped Topology

/-! ### Coefficient Function, Global Maximum `A*`, and Minimum `a_*(6)` -/

/-- Coefficient function $a(t) = -\frac{1}{2}(1 + 4t + 3\cos(4t))$ from the application
example. -/
noncomputable def exCoeff (t : ℝ) : ℝ :=
  -(1 + 4 * t + 3 * Real.cos (4 * t)) / 2

/-- Definitional unfolding for `exCoeff`. -/
lemma exCoeff_def (t : ℝ) :
    exCoeff t = -(1 + 4 * t + 3 * Real.cos (4 * t)) / 2 := by rfl

@[simp] theorem exCoeff_zero : exCoeff 0 = -2 := by
  rw [exCoeff_def, mul_zero, add_zero, Real.cos_zero]
  ring

theorem continuous_exCoeff : Continuous exCoeff := by
  have h : exCoeff = fun t ↦ -(1 + 4 * t + 3 * Real.cos (4 * t)) / 2 := funext exCoeff_def
  rw [h]
  fun_prop

theorem continuousOn_exCoeff (s : Set ℝ) : ContinuousOn exCoeff s :=
  continuous_exCoeff.continuousOn

/-- Strict negativity $a(t) < 0$ for all $t \ge 0$. -/
theorem exCoeff_neg {t : ℝ} (ht : 0 ≤ t) : exCoeff t < 0 := by
  have hpos : 0 < 1 + 4 * t + 3 * Real.cos (4 * t) := by
    rcases lt_or_ge (1 / 2 : ℝ) t with ht_hi | ht_lo
    · have hcos : -1 ≤ Real.cos (4 * t) := Real.neg_one_le_cos _
      linarith
    · rcases le_or_gt (4 * t) (Real.pi / 2) with hpi | hpi
      · have hcos : 0 ≤ Real.cos (4 * t) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩
        linarith
      · have hw_nn : 0 ≤ 4 * t - Real.pi / 2 := by linarith
        have hsin_le : Real.sin (4 * t - Real.pi / 2) ≤ 4 * t - Real.pi / 2 :=
          Real.sin_le hw_nn
        have hcos_eq : Real.cos (4 * t) = -Real.sin (4 * t - Real.pi / 2) := by
          rw [Real.sin_sub_pi_div_two, neg_neg]
        have hcos_ge : Real.pi / 2 - 4 * t ≤ Real.cos (4 * t) := by linarith
        have hpi3 : 3 < Real.pi := Real.pi_gt_three
        linarith
  rw [exCoeff_def]
  linarith

/-- Explicit global supremum constant
$A^* = \frac{1}{2}(\sqrt{8} - 1 - \pi + \arcsin \frac{1}{3})$. -/
noncomputable def exASupVal : ℝ :=
  (Real.sqrt 8 - 1 - Real.pi + Real.arcsin (1 / 3)) / 2

/-- Definitional unfolding for `exASupVal`. -/
lemma exASupVal_def :
    exASupVal = (Real.sqrt 8 - 1 - Real.pi + Real.arcsin (1 / 3)) / 2 := by rfl

private lemma three_mul_sqrt_eq_sqrt_eight :
    3 * Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) = Real.sqrt 8 := by
  calc 3 * Real.sqrt (1 - (1 / 3 : ℝ) ^ 2)
      = Real.sqrt (3 ^ 2) * Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) := by
        rw [Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt (3 ^ 2 * (1 - (1 / 3 : ℝ) ^ 2)) := by
        rw [← Real.sqrt_mul (by norm_num)]
    _ = Real.sqrt 8 := by norm_num

/-- Evaluation $a\big(\frac{1}{4}(\pi - \arcsin\frac{1}{3})\big) = A^*$. -/
theorem exCoeff_argmax_eq :
    exCoeff ((Real.pi - Real.arcsin (1 / 3)) / 4) = exASupVal := by
  rw [exCoeff_def, exASupVal_def,
    show 4 * ((Real.pi - Real.arcsin (1 / 3)) / 4) = Real.pi - Real.arcsin (1 / 3) by ring,
    Real.cos_pi_sub, Real.cos_arcsin]
  linarith [three_mul_sqrt_eq_sqrt_eight]

/-- Strict negativity $A^* < 0$. -/
theorem exASupVal_neg : exASupVal < 0 := by
  have hsqrt : Real.sqrt 8 < 2.83 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have harc : Real.arcsin (1 / 3) ≤ Real.pi / 6 := by
    have hle := Real.arcsin_le_arcsin (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    rwa [← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hle
  have hpi_lo : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  rw [exASupVal_def]
  linarith

private noncomputable def exAux (u : ℝ) : ℝ :=
  u + 3 * Real.cos u

private lemma continuous_exAux : Continuous exAux := by
  have h : exAux = fun u : ℝ ↦ u + 3 * Real.cos u := rfl
  rw [h]
  fun_prop

private lemma exAux_hasDerivAt (u : ℝ) :
    HasDerivAt exAux (1 - 3 * Real.sin u) u := by
  have h1 := hasDerivAt_id u
  have h2 := (Real.hasDerivAt_cos u).const_mul (3 : ℝ)
  have h : HasDerivAt (fun y : ℝ ↦ y + 3 * Real.cos y) (1 + 3 * -Real.sin u) u := h1.add h2
  refine h.congr_deriv ?_
  ring

private lemma exAux_argmin_neg :
    exAux (Real.pi - Real.arcsin (1 / 3)) < 0 := by
  have hval : exAux (Real.pi - Real.arcsin (1 / 3)) =
      Real.pi - Real.arcsin (1 / 3) - Real.sqrt 8 := by
    dsimp only [exAux]
    rw [Real.cos_pi_sub, Real.cos_arcsin]
    linarith [three_mul_sqrt_eq_sqrt_eight]
  have hsqrt_gt : 2.8284 < Real.sqrt 8 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have harc_gt : 1 / 3 < Real.arcsin (1 / 3) := by
    by_contra hle
    push Not at hle
    have hsin : Real.sin (Real.arcsin (1 / 3)) ≤ Real.sin (1 / 3) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (Real.arcsin_mem_Icc _).1
        (by linarith [Real.pi_gt_three]) hle
    rw [Real.sin_arcsin (by norm_num) (by norm_num)] at hsin
    have hsin_lt : Real.sin (1 / 3) < 1 / 3 := Real.sin_lt (by norm_num)
    linarith
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  linarith

private lemma exAux_ge_argmin {u : ℝ} (hu : 0 ≤ u) :
    exAux (Real.pi - Real.arcsin (1 / 3)) ≤ exAux u := by
  let uStar : ℝ := Real.pi - Real.arcsin (1 / 3)
  change exAux uStar ≤ exAux u
  have hneg_star : exAux uStar < 0 := exAux_argmin_neg
  have harc_pos : 0 < Real.arcsin (1 / 3) := by
    by_contra hle
    push Not at hle
    have hsin : Real.sin (Real.arcsin (1 / 3)) ≤ Real.sin 0 :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (Real.arcsin_mem_Icc _).1
        (by linarith [Real.pi_pos]) hle
    rw [Real.sin_arcsin (by norm_num) (by norm_num), Real.sin_zero] at hsin
    linarith
  have harc_lt_pi2 : Real.arcsin (1 / 3) < Real.pi / 2 := by
    have hle : Real.arcsin (1 / 3) ≤ Real.pi / 6 := by
      have h1 := Real.arcsin_le_arcsin (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
      rw [← Real.sin_pi_div_six,
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
      exact h1
    linarith [Real.pi_pos]
  have huStar_lo : Real.pi / 2 < uStar := by dsimp only [uStar]; linarith
  have huStar_hi : uStar ≤ Real.pi := by dsimp only [uStar]; linarith [harc_pos]
  rcases le_or_gt u (Real.pi / 2) with h1 | h1
  · have hcos : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
    have hnn : 0 ≤ exAux u := by dsimp only [exAux]; linarith
    exact hneg_star.le.trans hnn
  · rcases le_or_gt u uStar with h2 | h2
    · have hanti : AntitoneOn exAux (Icc (Real.pi / 2) uStar) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) continuous_exAux.continuousOn
          (fun v _ ↦ (exAux_hasDerivAt v).differentiableAt.differentiableWithinAt)
          fun v hv ↦ ?_
        rw [interior_Icc] at hv
        rw [(exAux_hasDerivAt v).deriv]
        have hv_Icc : Real.pi - v ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hv.2, huStar_hi, Real.pi_pos], by linarith [hv.1]⟩
        have hsin_ge : 1 / 3 ≤ Real.sin (Real.pi - v) := by
          have hle : Real.arcsin (1 / 3) ≤ Real.pi - v := by
            dsimp only [uStar] at hv; linarith [hv.2]
          have hm := Real.sin_le_sin_of_le_of_le_pi_div_two (Real.arcsin_mem_Icc _).1
            hv_Icc.2 hle
          rwa [Real.sin_arcsin (by norm_num) (by norm_num)] at hm
        rw [Real.sin_pi_sub] at hsin_ge
        linarith
      exact hanti ⟨h1.le, h2⟩ ⟨huStar_lo.le, le_rfl⟩ h2
    · rcases le_or_gt u Real.pi with h3 | h3
      · have hmono : MonotoneOn exAux (Icc uStar Real.pi) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_exAux.continuousOn
            (fun v _ ↦ (exAux_hasDerivAt v).differentiableAt.differentiableWithinAt)
            fun v hv ↦ ?_
          rw [interior_Icc] at hv
          rw [(exAux_hasDerivAt v).deriv]
          have hv_Icc : Real.pi - v ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by linarith [hv.2, Real.pi_pos],
              by dsimp only [uStar] at hv; linarith [hv.1, harc_lt_pi2]⟩
          have hsin_le : Real.sin (Real.pi - v) ≤ 1 / 3 := by
            have hle : Real.pi - v ≤ Real.arcsin (1 / 3) := by
              dsimp only [uStar] at hv; linarith [hv.1]
            have hm := Real.sin_le_sin_of_le_of_le_pi_div_two hv_Icc.1
              (Real.arcsin_mem_Icc _).2 hle
            rwa [Real.sin_arcsin (by norm_num) (by norm_num)] at hm
          rw [Real.sin_pi_sub] at hsin_le
          linarith
        exact hmono ⟨le_rfl, huStar_hi⟩ ⟨h2.le, h3⟩ h2.le
      · have hcos : -1 ≤ Real.cos u := Real.neg_one_le_cos u
        have hpi3 : 3 < Real.pi := Real.pi_gt_three
        have hpos : 0 ≤ exAux u := by dsimp only [exAux]; linarith
        exact hneg_star.le.trans hpos

/-- Sharp global upper bound $a(t) \le A^*$ for all $t \ge 0$. -/
theorem exCoeff_le_exASupVal {t : ℝ} (ht : 0 ≤ t) :
    exCoeff t ≤ exASupVal := by
  rw [← exCoeff_argmax_eq, exCoeff_def, exCoeff_def]
  have h1 := exAux_ge_argmin (show 0 ≤ 4 * t by linarith)
  dsimp only [exAux] at h1
  rw [show 4 * ((Real.pi - Real.arcsin (1 / 3)) / 4) = Real.pi - Real.arcsin (1 / 3) by ring]
  linarith

/-- Exact supremum identity $A^* = \sup_{t \ge 0} a^*(t) = \sup_{t \ge 0} a(t)$ for
$a(t) = -\frac{1}{2}(1 + 4t + 3\cos(4t))$. -/
theorem ex_sup_eq_exASupVal :
    sSup (exCoeff '' Ici 0) = exASupVal ∧
      sSup (linASup exCoeff '' Ici 0) = exASupVal := by
  have harc_le : Real.arcsin (1 / 3) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have htStar_nn : (Real.pi - Real.arcsin (1 / 3)) / 4 ∈ Ici (0 : ℝ) := by
    rw [mem_Ici]; linarith [Real.pi_pos]
  have hmem : exASupVal ∈ exCoeff '' Ici 0 :=
    ⟨(Real.pi - Real.arcsin (1 / 3)) / 4, htStar_nn, exCoeff_argmax_eq⟩
  have h1 : sSup (exCoeff '' Ici 0) = exASupVal :=
    le_antisymm (csSup_le ⟨exCoeff 0, 0, le_rfl, rfl⟩ fun _ ⟨t, ht, hEq⟩ ↦
        hEq ▸ exCoeff_le_exASupVal ht)
      (le_csSup ⟨exASupVal, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ exCoeff_le_exASupVal ht⟩ hmem)
  exact ⟨h1, (sSup_linASup_eq_sSup (continuousOn_exCoeff (Ici 0))).trans h1⟩

/-- Exact computation of $a_*(6) = -\frac{25}{2} - \frac{3}{2}\cos(24)$. -/
theorem ex_linAInf_six :
    linAInf exCoeff 6 = -25 / 2 - (3 / 2) * Real.cos 24 := by
  have h24_gt : 24 < exAux 24 := by
    have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi_lo : 3.14 < Real.pi := Real.pi_gt_d2
    have hshift : 24 - 6 * Real.pi ∈ Ioo (3 * Real.pi / 2) (2 * Real.pi) :=
      ⟨by linarith, by linarith⟩
    have hcos_pos : 0 < Real.cos 24 := by
      have hper : Real.cos 24 = Real.cos (2 * Real.pi - (24 - 6 * Real.pi)) := by
        rw [Real.cos_two_pi_sub,
          show 24 - 6 * Real.pi = 24 - ((3 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_sub_int_mul_two_pi]
      rw [hper]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hshift.2], by linarith [hshift.1]⟩
    dsimp only [exAux]
    linarith
  have hmax : ∀ t ∈ Icc (0 : ℝ) 6, exCoeff 6 ≤ exCoeff t := by
    intro t ht
    rw [exCoeff_def, exCoeff_def]
    suffices h : exAux (4 * t) ≤ exAux 24 by
      dsimp only [exAux] at h
      linarith
    have hu_nn : 0 ≤ 4 * t := by linarith [ht.1]
    have hu_hi : 4 * t ≤ 24 := by linarith [ht.2]
    rcases le_or_gt (4 * t) 21 with h1 | h1
    · have hcos : Real.cos (4 * t) ≤ 1 := Real.cos_le_one _
      have hle24 : exAux (4 * t) ≤ 24 := by dsimp only [exAux]; linarith
      exact hle24.trans h24_gt.le
    · have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
      have hpi_lo : 3.14 < Real.pi := Real.pi_gt_d2
      rcases le_or_gt (4 * t) (7 * Real.pi) with h2 | h2
      · have hshift : 4 * t - 6 * Real.pi ∈ Icc (Real.pi / 2) Real.pi :=
          ⟨by linarith, by linarith⟩
        have hcos_np : Real.cos (4 * t) ≤ 0 := by
          have hper : Real.cos (4 * t) = Real.cos (4 * t - 6 * Real.pi) := by
            rw [show 4 * t - 6 * Real.pi = 4 * t - ((3 : ℤ) : ℝ) * (2 * Real.pi) by
              push_cast; ring, Real.cos_sub_int_mul_two_pi]
          rw [hper]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le hshift.1
            (by linarith [Real.pi_pos, hshift.2])
        have hle24 : exAux (4 * t) ≤ 24 := by
          dsimp only [exAux]
          linarith
        exact hle24.trans h24_gt.le
      · have hmono : MonotoneOn exAux (Icc (7 * Real.pi) 24) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_exAux.continuousOn
            (fun v _ ↦ (exAux_hasDerivAt v).differentiableAt.differentiableWithinAt)
            fun v hv ↦ ?_
          rw [interior_Icc] at hv
          rw [(exAux_hasDerivAt v).deriv]
          have hshift : v - 8 * Real.pi ∈ Icc (-Real.pi) 0 :=
            ⟨by linarith [hv.1], by linarith [hv.2]⟩
          have hsin_np : Real.sin v ≤ 0 := by
            have hper : Real.sin v = Real.sin (v - 8 * Real.pi) := by
              rw [show v - 8 * Real.pi = v - ((4 : ℤ) : ℝ) * (2 * Real.pi) by
                push_cast; ring, Real.sin_sub_int_mul_two_pi]
            rw [hper]
            exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hshift.2 hshift.1
          linarith
        exact hmono ⟨h2.le, hu_hi⟩ ⟨by linarith, le_rfl⟩ hu_hi
  have heq : linAInf exCoeff 6 = exCoeff 6 :=
    le_antisymm (linAInf_le (continuousOn_exCoeff (Icc 0 6)) ⟨by norm_num, le_rfl⟩)
      (le_linAInf (by norm_num) hmax)
  rw [heq, exCoeff_def]
  ring

/-! ### Asymptotic Stability and Comparison of Classical vs New Bounds -/

/-- Asymptotic stability of the non-autonomous linear equation ${}^C D_{0+}^\alpha x(t) = a(t)x(t)$
on $[0, \infty)$ for $a(t) = -\frac{1}{2}(1 + 4t + 3\cos(4t))$: every solution satisfies
$\lim_{t \to \infty} x(t) = 0$. -/
theorem ex_stability {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x₀ : ℝ) {x : ℝ → ℝ}
    (hx : IsCaputoIVPSol α (Ici 0) (fun s y ↦ exCoeff s * y) x₀ x) :
    Tendsto x atTop (𝓝 0) :=
  cor_stability_lin hα0 hα1 (continuousOn_exCoeff (Ici 0))
    (ex_sup_eq_exASupVal.1 ▸ exASupVal_neg) hx

/-- Lipschitz bound $L(t) = |a(t)| = -a(t)$ and running extremum identity $L^*(t) = -a_*(t)$
for all $t \ge 0$. -/
theorem ex_lStar_eq_neg_linAInf {t : ℝ} (ht : 0 ≤ t) :
    (∀ s : ℝ, 0 ≤ s → |exCoeff s| = -exCoeff s) ∧
    (∀ s ∈ Ici (0 : ℝ), ∀ u v : ℝ, |exCoeff s * u - exCoeff s * v| ≤ (-exCoeff s) * |u - v|) ∧
    lStar (fun s ↦ -exCoeff s) t = -linAInf exCoeff t := by
  refine ⟨fun s hs ↦ abs_of_neg (exCoeff_neg hs), ?_, ?_⟩
  · intro s hs u v
    rw [← mul_sub, abs_mul, abs_of_neg (exCoeff_neg (mem_Ici.mp hs))]
  · refine le_antisymm ?_ ?_
    · refine lStar_le ht fun s hs ↦ ?_
      exact neg_le_neg (linAInf_le (continuousOn_exCoeff (Icc 0 t)) hs)
    · rw [neg_le]
      refine le_linAInf ht fun s hs ↦ ?_
      rw [neg_le]
      exact le_lStar ht (continuousOn_exCoeff (Icc 0 t)).neg hs

/-- Quantitative comparison for the application example on $[0, \infty)$: existence of
trajectories $x_1, x_2$ with $x_1(0) = 1$, $x_2(0) = 2$ (including $\alpha = 0.65$), exact
coincidence of the classical and new lower bounds for all $t \ge 0$, decay of the new upper
bound to $0$, and divergence of the classical upper bound to $+\infty$. -/
theorem ex_bounds_comparison {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∃ x₁ x₂ : ℝ → ℝ,
      IsCaputoIVPSol α (Ici 0) (fun s y ↦ exCoeff s * y) 1 x₁ ∧
      IsCaputoIVPSol α (Ici 0) (fun s y ↦ exCoeff s * y) 2 x₂ ∧
      (∀ t ∈ Ici (0 : ℝ),
        |(1 : ℝ) - 2| * Real.mittagLefflerOne α (-lStar (fun s ↦ -exCoeff s) t * t ^ α) =
          |(2 : ℝ) - 1| * Real.mittagLefflerOne α (linAInf exCoeff t * t ^ α)) ∧
      (∀ t ∈ Ici (0 : ℝ),
        Real.mittagLefflerOne α (linAInf exCoeff t * t ^ α) ≤ x₂ t - x₁ t ∧
        x₂ t - x₁ t ≤ Real.mittagLefflerOne α (linASup exCoeff t * t ^ α))) ∧
    Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (linASup exCoeff t * t ^ α)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (lStar (fun s ↦ -exCoeff s) t * t ^ α))
      atTop atTop := by
  have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ exCoeff p.1) (Ici 0 ×ˢ univ) :=
    (continuousOn_exCoeff (Ici 0)).comp continuousOn_fst fun p hp ↦ hp.1
  have hf : ContinuousOn (Function.uncurry fun s y : ℝ ↦ exCoeff s * y) (Ici 0 ×ˢ univ) :=
    hfst.mul continuousOn_snd
  have hL_cont : ContinuousOn (fun s ↦ -exCoeff s) (Ici 0) :=
    (continuousOn_exCoeff (Ici 0)).neg
  have hLip : ∀ s ∈ Ici (0 : ℝ), ∀ u v : ℝ,
      |exCoeff s * u - exCoeff s * v| ≤ (-exCoeff s) * |u - v| :=
    (ex_lStar_eq_neg_linAInf le_rfl).2.1
  obtain ⟨x₁, hx₁⟩ := caputoIVPSol_exists hα0 hα1 isSolInterval_Ici hf hL_cont hLip 1
  obtain ⟨x₂, hx₂⟩ := caputoIVPSol_exists hα0 hα1 isSolInterval_Ici hf hL_cont hLip 2
  refine ⟨⟨x₁, x₂, hx₁, hx₂, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    rw [(ex_lStar_eq_neg_linAInf (mem_Ici.mp ht)).2.2, neg_neg,
      show |(1 : ℝ) - 2| = |(2 : ℝ) - 1| by norm_num]
  · intro t ht
    have hlt := caputoIVPSol_lt_of_lt hα0 hα1 isSolInterval_Ici hf hL_cont hLip hx₁ hx₂
      (by norm_num) t ht
    have hlo := thm_convergence_rate hα0 hα1 isSolInterval_Ici (continuousOn_exCoeff (Ici 0))
      hx₁ hx₂ t ht
    have hhi := thm_divergence_rate hα0 hα1 isSolInterval_Ici (continuousOn_exCoeff (Ici 0))
      hx₁ hx₂ t ht
    rw [abs_of_pos (sub_pos.mpr hlt), show |(2 : ℝ) - 1| = 1 by norm_num, one_mul] at hlo hhi
    exact ⟨hlo, hhi⟩
  · have hpos_lim : Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (exASupVal * t ^ α))
        atTop (𝓝 0) :=
      tendsto_mittagLefflerOne_neg_atTop_zero hα0 hα1 exASupVal_neg
    refine squeeze_zero' (Eventually.of_forall fun t ↦
        (mittagLefflerOne_pos_of_le_one hα0 hα1 _).le) ?_ hpos_lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsup_le : linASup exCoeff t ≤ exASupVal :=
      linASup_le ht fun s hs ↦ exCoeff_le_exASupVal hs.1
    exact mittagLefflerOne_monotone_of_le hα0 hα1
      (mul_le_mul_of_nonneg_right hsup_le (Real.rpow_nonneg ht α))
  · have hgrow := tendsto_mittagLefflerOne_pos_atTop hα0 hα1 (by norm_num : (0 : ℝ) < 2)
    refine tendsto_atTop_mono' atTop ?_ hgrow
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h2_le : 2 ≤ lStar (fun s ↦ -exCoeff s) t := by
      have h0 : -exCoeff 0 = 2 := by simp [exCoeff_zero]
      rw [← h0]
      exact le_lStar ht (hL_cont.mono fun s hs ↦ hs.1) ⟨le_rfl, ht⟩
    exact mittagLefflerOne_monotone_of_le hα0 hα1
      (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg ht α))

end Papers.arxiv_2110_13147
