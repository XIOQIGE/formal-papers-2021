module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00756.EvansFunctionS2

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Translational Zero Mode and Vanishing $D_{\mathrm{S2}}(\alpha, \kappa, 0) = 0$ for Wave S2

This module formalizes under standard Lean axioms the smooth right-branch continuation of the S2
wave profile across $[0, \infty)$, the piecewise translational zero mode
$(R_2'(z), V_2'(z), A_2'(z))^T$, the closed-form identity for $X^+_{\mathrm{S2}}(0, 0)$ via
Levinson–Jost asymptotic uniqueness, the unconditional vanishing
$D_{\mathrm{S2}}(\alpha, \kappa, 0) = 0$, the nonvanishing of the printed `\eqref{equ_XY_2}`
determinant at $\zeta = 0$, and the half-line ODE, interface jump, and unweighted/weighted $L^2$
integrability of `translationalModeS2` from Nizhum Rahman, Robert Marangell, and Dietmar Oelz,
*Classification and stability analysis of polarising and depolarising travelling wave solutions for
a model of collective cell migration* (`arXiv:2103.00756v1`), Appendix B.

## Main declarations

- **Smooth right-branch continuation & translational mode on $[0, \infty)$**:
  `densityS2Right`, `polarityS2Right`, `one_lt_densityS2Right`,
  `densityS2Right_eq_densityS2_of_nonneg`, `polarityS2Right_eq_polarityS2_of_nonneg`,
  `hasDerivAt_densityS2Right`, `hasDerivAt_polarityS2Right`, `translationalModeS2Pos`,
  `translationalModeS2`, `hasDerivAt_translationalModeS2Pos`,
  `tendsto_exp_neg_smul_translationalModeS2Pos_atTop`, `translationalModeS2Pos_zero_eq`,
  `evansVecXPlusS2_zero_eq`.
- **Unconditional vanishing $D_{\mathrm{S2}}(\alpha, \kappa, 0) = 0$ vs `\eqref{equ_XY_2}`**:
  `evansFunctionS2_zero`, `evansFunctionS2Printed`, `evansFunctionS2Printed_zero_eq`,
  `evansFunctionS2Printed_zero_ne_zero`, `speedS2_one_fifth_one`,
  `evansFunctionS2Printed_counterexample`.
- **Half-line ODE, interface jump, and $L^2$ / weighted $L^2$ integrability**:
  `translationalModeS2_eq_negHalfLineSolS2`, `hasDerivAt_translationalModeS2_neg`,
  `hasDerivAt_translationalModeS2_pos`, `translationalModeS2_jump`,
  `memLp_two_weighted_translationalModeS2_neg`, `memLp_two_weighted_translationalModeS2_pos`,
  `memLp_two_translationalModeS2`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Appendix B (``, `lines 729, 808–878`, ``,
  ``): translational eigenvalue $\lambda = 0$ (`line 877`), jump matching across
  $z = 0$, and square-integrability of `translationalModeS2`.

## Formalization Notes

1. **Printed `\eqref{equ_XY_2}` determinant at $\lambda = 0$ (`arXiv:2103.00756v1`, `main.tex`
   lines 838–841, 877)**:
   Substituting the printed vector `evansVecXMinusS2Printed` from `\eqref{equ_XY_2}` (which drops
   the minus signs on the first two components of $X^-(0, \lambda)$) into `\eqref{equ_evans2}`
   yields `evansFunctionS2Printed α κ 0 = -4 s₂^3 / ((s₂ - 1)^3 κ exp(N - 1)) ≠ 0` for all
   $\alpha \in (0, 1)$, $\kappa > 0$, and $s_2 > 1$ (`evansFunctionS2Printed_zero_ne_zero`,
   specialized at $\alpha = 1 / 5, \kappa = 1, s_2 = 2$ in `evansFunctionS2Printed_counterexample`),
   whereas `evansVecXMinusS2` gives `evansFunctionS2 α κ 0 = 0` (`evansFunctionS2_zero`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval Matrix Real

namespace Papers.arxiv_2103_00756

/-! ### 1. Smooth Right-Branch Continuation on `[0, ∞)` and Global `translationalModeS2` -/

/-- Smooth right-branch continuation $R_{2,+}(z) = h^{-1}(N - z s_2 / \kappa)$ of the
positive-half-line density profile of wave S2 across an open neighborhood of $[0, \infty)$. -/
noncomputable def densityS2Right (α κ z : ℝ) : ℝ :=
  collidingAuxInv (collidingConstS2 α κ - z * speedS2 α κ / κ)

theorem densityS2Right_def (α κ z : ℝ) :
    densityS2Right α κ z = collidingAuxInv (collidingConstS2 α κ - z * speedS2 α κ / κ) := by rfl

/-- Smooth right-branch continuation $A_{2,+}(z) = s_2 \alpha (1 - 1 / R_{2,+}(z))$ of the
positive-half-line polarity profile of wave S2 across an open neighborhood of $[0, \infty)$. -/
noncomputable def polarityS2Right (α κ z : ℝ) : ℝ :=
  speedS2 α κ * α * (1 - 1 / densityS2Right α κ z)

theorem polarityS2Right_def (α κ z : ℝ) :
    polarityS2Right α κ z = speedS2 α κ * α * (1 - 1 / densityS2Right α κ z) := by rfl

private noncomputable def s2RightThreshold (α κ : ℝ) : ℝ :=
  κ * collidingConstS2 α κ / speedS2 α κ

private theorem s2RightThreshold_neg {α κ : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) :
    s2RightThreshold α κ < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hκ (collidingConstS2_neg hs₂))
    (zero_lt_one.trans hs₂)

private theorem s2RightArg_neg_of_gt {α κ u : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ)
    (hu : s2RightThreshold α κ < u) :
    collidingConstS2 α κ - u * speedS2 α κ / κ < 0 := by
  have hs_pos : 0 < speedS2 α κ := zero_lt_one.trans hs₂
  rw [s2RightThreshold, div_lt_iff₀ hs_pos] at hu
  have hdiv : collidingConstS2 α κ < u * speedS2 α κ / κ := (lt_div_iff₀ hκ).mpr (by linarith)
  linarith

private theorem one_lt_densityS2Right_of_gt {α κ u : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ)
    (hu : s2RightThreshold α κ < u) :
    1 < densityS2Right α κ u :=
  one_lt_collidingAuxInv (s2RightArg_neg_of_gt hκ hs₂ hu)

/-- For $\kappa > 0$, $s_2 > 1$, and $z \ge 0$, `1 < densityS2Right α κ z`. -/
theorem one_lt_densityS2Right {α κ z : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (hz : 0 ≤ z) :
    1 < densityS2Right α κ z :=
  one_lt_densityS2Right_of_gt hκ hs₂ ((s2RightThreshold_neg hκ hs₂).trans_le hz)

theorem densityS2Right_pos {α κ z : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (hz : 0 ≤ z) :
    0 < densityS2Right α κ z :=
  zero_lt_one.trans (one_lt_densityS2Right hκ hs₂ hz)

/-- On $[0, \infty)$, `densityS2Right` agrees identically with `densityS2`. -/
theorem densityS2Right_eq_densityS2_of_nonneg {α κ z : ℝ} (hz : 0 ≤ z) :
    densityS2Right α κ z = densityS2 α κ z := by
  rw [densityS2Right_def, densityS2_of_nonneg hz]

/-- On $[0, \infty)$, `polarityS2Right` agrees identically with `polarityS2`. -/
theorem polarityS2Right_eq_polarityS2_of_nonneg {α κ z : ℝ} (hz : 0 ≤ z) :
    polarityS2Right α κ z = polarityS2 α κ z := by
  rw [polarityS2Right_def, densityS2Right_def, polarityS2_of_nonneg hz]

/-- At $z = 0$, `densityS2Right α κ 0 = s₂ / (s₂ - 1)` when $s_2 > 1$. -/
theorem densityS2Right_zero {α κ : ℝ} (hs₂ : 1 < speedS2 α κ) :
    densityS2Right α κ 0 = speedS2 α κ / (speedS2 α κ - 1) := by
  rw [densityS2Right_eq_densityS2_of_nonneg le_rfl, densityS2_zero hs₂]

private theorem hasDerivAt_densityS2Right_of_gt {α κ u : ℝ} (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (hu : s2RightThreshold α κ < u) :
    HasDerivAt (densityS2Right α κ)
      ((densityS2Right α κ u) ^ 2 / κ * (-speedS2 α κ * densityS2Right α κ u + speedS2 α κ)) u := by
  have hinner : HasDerivAt (fun v ↦ collidingConstS2 α κ - v * speedS2 α κ / κ)
      (-speedS2 α κ / κ) u := by
    have hmul : HasDerivAt (fun v ↦ v * speedS2 α κ / κ) (speedS2 α κ / κ) u := by
      simpa using ((hasDerivAt_id u).mul_const (speedS2 α κ)).div_const κ
    convert (hasDerivAt_const u (collidingConstS2 α κ)).sub hmul using 1; ring
  refine ((hasDerivAt_collidingAuxInv (s2RightArg_neg_of_gt hκ hs₂ hu)).comp u
    hinner).congr_deriv ?_
  have hκ_ne : κ ≠ 0 := hκ.ne'
  rw [← densityS2Right_def α κ u]; field_simp; ring

/-- Two-sided derivative of `densityS2Right` at every $z \ge 0$ (including $z = 0$):
$R_{2,+}'(z) = (R_{2,+}(z)^2 / \kappa)(-s_2 R_{2,+}(z) + s_2)$. -/
theorem hasDerivAt_densityS2Right {α κ z : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (hz : 0 ≤ z) :
    HasDerivAt (densityS2Right α κ)
      ((densityS2Right α κ z) ^ 2 / κ * (-speedS2 α κ * densityS2Right α κ z + speedS2 α κ)) z :=
  hasDerivAt_densityS2Right_of_gt hκ hs₂ ((s2RightThreshold_neg hκ hs₂).trans_le hz)

private theorem hasDerivAt_polarityS2Right_of_gt {α κ u : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (hu : s2RightThreshold α κ < u) :
    HasDerivAt (polarityS2Right α κ) ((1 - α) * (1 - densityS2Right α κ u)) u := by
  have hy_ne : densityS2Right α κ u ≠ 0 :=
    (zero_lt_one.trans (one_lt_densityS2Right_of_gt hκ hs₂ hu)).ne'
  have hd := hasDerivAt_waveVelocity (s := speedS2 α κ * α) hy_ne
    (hasDerivAt_densityS2Right_of_gt hκ hs₂ hu)
  have heq : waveVelocity (speedS2 α κ * α) (densityS2Right α κ) = polarityS2Right α κ :=
    funext fun v ↦ by rw [waveVelocity_def, polarityS2Right_def]
  rw [heq] at hd
  refine hd.congr_deriv ?_
  have hsq : (speedS2 α κ) ^ 2 = κ * (1 / α - 1) := speedS2_sq hα₀ hα₁ hκ
  have hα_ne : α ≠ 0 := hα₀.ne'
  have hκ_ne : κ ≠ 0 := hκ.ne'
  calc
    speedS2 α κ * α *
        ((densityS2Right α κ u) ^ 2 / κ * (-speedS2 α κ * densityS2Right α κ u + speedS2 α κ)) /
        (densityS2Right α κ u) ^ 2
      = (speedS2 α κ) ^ 2 * α / κ * (1 - densityS2Right α κ u) := by field_simp; ring
    _ = κ * (1 / α - 1) * α / κ * (1 - densityS2Right α κ u) := by rw [hsq]
    _ = (1 - α) * (1 - densityS2Right α κ u) := by field_simp

/-- Two-sided derivative of `polarityS2Right` at every $z \ge 0$ (including $z = 0$):
$A_{2,+}'(z) = (1 - \alpha)(1 - R_{2,+}(z))$. -/
theorem hasDerivAt_polarityS2Right {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (hz : 0 ≤ z) :
    HasDerivAt (polarityS2Right α κ) ((1 - α) * (1 - densityS2Right α κ z)) z :=
  hasDerivAt_polarityS2Right_of_gt hα₀ hα₁ hκ hs₂ ((s2RightThreshold_neg hκ hs₂).trans_le hz)

/-- On $z > 0$, `deriv (densityS2Right α κ) z = deriv (densityS2 α κ) z`. -/
theorem deriv_densityS2Right_eq_of_gt_zero {α κ z : ℝ} (hz : 0 < z) :
    deriv (densityS2Right α κ) z = deriv (densityS2 α κ) z := by
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hz] with u (hu : 0 < u)
  exact densityS2Right_eq_densityS2_of_nonneg hu.le

/-- On $z > 0$, `deriv (polarityS2Right α κ) z = deriv (polarityS2 α κ) z`. -/
theorem deriv_polarityS2Right_eq_of_gt_zero {α κ z : ℝ} (hz : 0 < z) :
    deriv (polarityS2Right α κ) z = deriv (polarityS2 α κ) z := by
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hz] with u (hu : 0 < u)
  exact polarityS2Right_eq_polarityS2_of_nonneg hu.le

/-- Smooth positive-branch derivative vector
$(R_{2,+}'(z), s_2 R_{2,+}'(z) / R_{2,+}(z)^2, A_{2,+}'(z))^T$ generating the S2 translational
eigenmode at $\zeta = 0$ on $[0, \infty)$. -/
noncomputable def translationalModeS2Pos (α κ z : ℝ) : Fin 3 → ℂ :=
  ![((deriv (densityS2Right α κ) z : ℝ) : ℂ),
    ((speedS2 α κ * deriv (densityS2Right α κ) z / (densityS2Right α κ z) ^ 2 : ℝ) : ℂ),
    ((deriv (polarityS2Right α κ) z : ℝ) : ℂ)]

theorem translationalModeS2Pos_def (α κ z : ℝ) :
    translationalModeS2Pos α κ z =
      ![((deriv (densityS2Right α κ) z : ℝ) : ℂ),
        ((speedS2 α κ * deriv (densityS2Right α κ) z / (densityS2Right α κ z) ^ 2 : ℝ) : ℂ),
        ((deriv (polarityS2Right α κ) z : ℝ) : ℂ)] := by rfl

/-- Full piecewise translational zero mode $(R_2'(z), V_2'(z), A_2'(z))^T$ on $\mathbb{R}$
associated with spatial translation of the S2 travelling wave (`main.tex` line 877). -/
noncomputable def translationalModeS2 (α κ z : ℝ) : Fin 3 → ℂ :=
  if z < 0 then
    ![0, 0, (((α - 1) / (speedS2 α κ - 1) * Real.exp (z / (speedS2 α κ - 1)) : ℝ) : ℂ)]
  else
    translationalModeS2Pos α κ z

theorem translationalModeS2_def (α κ z : ℝ) :
    translationalModeS2 α κ z =
      if z < 0 then
        ![0, 0, (((α - 1) / (speedS2 α κ - 1) * Real.exp (z / (speedS2 α κ - 1)) : ℝ) : ℂ)]
      else
        translationalModeS2Pos α κ z := by rfl

/-- For $\alpha \in (0, 1)$, $\kappa > 0$, $s_2 > 1$, and $z \ge 0$, `translationalModeS2Pos α κ`
has two-sided derivative $A_{\mathrm{S2},+}(z, 0) *ᵥ y_{0,+}(z)$ at $z$. -/
theorem hasDerivAt_translationalModeS2Pos {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (hz : 0 ≤ z) :
    HasDerivAt (translationalModeS2Pos α κ)
      (evansGeneratorS2Pos α κ 0 z *ᵥ translationalModeS2Pos α κ z) z := by
  set s := speedS2 α κ
  have hs_pos : 0 < s := speedS2_pos hα₀ hα₁ hκ
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hsq : s ^ 2 = κ * (1 / α - 1) := speedS2_sq hα₀ hα₁ hκ
  have hz_gt : s2RightThreshold α κ < z := (s2RightThreshold_neg hκ hs₂).trans_le hz
  have hR_deriv_ev : deriv (densityS2Right α κ) =ᶠ[𝓝 z]
      fun u ↦ (densityS2Right α κ u) ^ 2 / κ * (-s * densityS2Right α κ u + s) := by
    filter_upwards [Ioi_mem_nhds hz_gt] with u hu
    exact (hasDerivAt_densityS2Right_of_gt hκ hs₂ hu).deriv
  have hA_deriv_ev : deriv (polarityS2Right α κ) =ᶠ[𝓝 z]
      fun u ↦ (1 - α) * (1 - densityS2Right α κ u) := by
    filter_upwards [Ioi_mem_nhds hz_gt] with u hu
    exact (hasDerivAt_polarityS2Right_of_gt hα₀ hα₁ hκ hs₂ hu).deriv
  set R := densityS2Right α κ z
  have hR_eq : R = densityS2 α κ z := densityS2Right_eq_densityS2_of_nonneg hz
  have hR_ne : R ≠ 0 := (densityS2Right_pos hκ hs₂ hz).ne'
  set R' := R ^ 2 / κ * (-s * R + s)
  have hdR : HasDerivAt (densityS2Right α κ) R' z := hasDerivAt_densityS2Right hκ hs₂ hz
  have hR_deriv_z : deriv (densityS2Right α κ) z = R' := hdR.deriv
  have hA_deriv_z : deriv (polarityS2Right α κ) z = (1 - α) * (1 - R) :=
    (hasDerivAt_polarityS2Right hα₀ hα₁ hκ hs₂ hz).deriv
  have hsub : HasDerivAt (fun u ↦ 1 - densityS2Right α κ u) (-R') z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub hdR using 1; ring
  have hd0_real : HasDerivAt (deriv (densityS2Right α κ))
      ((2 * R * R') / κ * (-s * R + s) + R ^ 2 / κ * (-s * R')) z := by
    have hp1 : HasDerivAt (fun u ↦ (densityS2Right α κ u) ^ 2 / κ) (2 * R * R' / κ) z := by
      convert (hdR.pow 2).div_const κ using 1; dsimp [R]; ring
    have hp2 : HasDerivAt (fun u ↦ -s * densityS2Right α κ u + s) (-s * R') z := by
      simpa using (hdR.const_mul (-s)).add_const s
    exact (hp1.mul hp2).congr_of_eventuallyEq hR_deriv_ev
  have hd1_real : HasDerivAt
      (fun u ↦ s * deriv (densityS2Right α κ) u / (densityS2Right α κ u) ^ 2)
      ((s ^ 2 / κ) * (-R')) z := by
    have hev1 : (fun u ↦ s * deriv (densityS2Right α κ) u / (densityS2Right α κ u) ^ 2) =ᶠ[𝓝 z]
        fun u ↦ (s ^ 2 / κ) * (1 - densityS2Right α κ u) := by
      filter_upwards [Ioi_mem_nhds hz_gt] with u hu
      rw [(hasDerivAt_densityS2Right_of_gt hκ hs₂ hu).deriv]
      have hu_ne : densityS2Right α κ u ≠ 0 :=
        (zero_lt_one.trans (one_lt_densityS2Right_of_gt hκ hs₂ hu)).ne'
      field_simp [hu_ne, hκ_ne]; ring
    exact (hsub.const_mul (s ^ 2 / κ)).congr_of_eventuallyEq hev1
  have hd2_real : HasDerivAt (deriv (polarityS2Right α κ)) ((1 - α) * (-R')) z :=
    (hsub.const_mul (1 - α)).congr_of_eventuallyEq hA_deriv_ev
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  · refine (hd0_real.ofReal_comp.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [translationalModeS2Pos_def])).congr_deriv ?_
    rw [evansGeneratorS2Pos_def, translationalModeS2Pos_def, ← hR_eq, hR_deriv_z, hA_deriv_z]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.sum_univ_three, zero_mul, add_zero]
    dsimp [s, R, R']; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hR_ne, Complex.ofReal_ne_zero.mpr hκ_ne]; ring
  · refine (hd1_real.ofReal_comp.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [translationalModeS2Pos_def, s])).congr_deriv ?_
    rw [evansGeneratorS2Pos_def, translationalModeS2Pos_def, ← hR_eq, hR_deriv_z, hA_deriv_z]
    simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.sum_univ_three, mul_zero, sub_zero, zero_mul, add_zero]
    dsimp [s, R, R']; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hR_ne, Complex.ofReal_ne_zero.mpr hκ_ne]; ring
  · refine (hd2_real.ofReal_comp.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [translationalModeS2Pos_def])).congr_deriv ?_
    rw [evansGeneratorS2Pos_def, translationalModeS2Pos_def, ← hR_eq, hR_deriv_z, hA_deriv_z]
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.sum_univ_three, zero_mul, zero_add, mul_one]
    have hα_ne : α ≠ 0 := hα₀.ne'
    have hsq' : κ * (1 - α) = s ^ 2 * α := by rw [hsq]; field_simp [hα_ne]
    have hreal_id : (1 - α) * (-R') =
        (((1 - α) * (1 - R) - 1) * R / s) * (s * R' / R ^ 2) +
          (R / s) * ((1 - α) * (1 - R)) := by
      dsimp [R']; field_simp [hR_ne, hs_ne, hκ_ne]
      linear_combination (R - 1) * hsq'
    dsimp [s, R, R'] at hreal_id ⊢
    have hcast := congrArg Complex.ofReal hreal_id
    push_cast at hcast ⊢; exact hcast

/-- Downstream asymptotic limit of `translationalModeS2Pos` as $z \to +\infty$:
$e^{-\mu_3^-(0) z} y_{0,+}(z) \to (-(s_2^2 / \kappa) e^{N - 1}) v_3(0)$. -/
theorem tendsto_exp_neg_smul_translationalModeS2Pos_atTop {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) :
    Tendsto (fun z : ℝ ↦
      Complex.exp (-spatialEigMinus3 (speedS2 α κ) κ 0 * (z : ℂ)) •
        translationalModeS2Pos α κ z)
      atTop
      (𝓝 (((-(speedS2 α κ) ^ 2 / κ * Real.exp (collidingConstS2 α κ - 1) : ℝ) : ℂ) •
        asymptoticEigvecS2 (speedS2 α κ) κ 0)) := by
  set s := speedS2 α κ
  have hs_pos : 0 < s := speedS2_pos hα₀ hα₁ hκ
  have hsq : s ^ 2 = κ * (1 / α - 1) := speedS2_sq hα₀ hα₁ hκ
  have hμ3_zero : spatialEigMinus3 s κ 0 = -(s : ℂ) / (κ : ℂ) := by
    rw [spatialEigMinus3_def, principalSqrt_spectralDisc_zero, abs_of_pos hs_pos]
    ring
  have hexp_eq : ∀ z : ℝ, Complex.exp (-spatialEigMinus3 s κ 0 * (z : ℂ)) =
      ((Real.exp (s * z / κ) : ℝ) : ℂ) := fun z ↦ by
    rw [hμ3_zero, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hR_lim := tendsto_densityS2_atTop (α := α) hκ hs₂
  have hsub_lim := tendsto_exp_mul_densityS2_sub_one_atTop (α := α) hκ hs₂
  set E := Real.exp (collidingConstS2 α κ - 1)
  have h0_real : Tendsto (fun z : ℝ ↦ Real.exp (s * z / κ) * deriv (densityS2Right α κ) z)
      atTop (𝓝 (-s / κ * E)) := by
    have hprod : Tendsto (fun z : ℝ ↦ (-s / κ * (densityS2 α κ z) ^ 2) *
        (Real.exp (s * z / κ) * (densityS2 α κ z - 1))) atTop (𝓝 (-s / κ * E)) := by
      simpa using ((hR_lim.pow 2).const_mul (-s / κ)).mul hsub_lim
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    rw [(hasDerivAt_densityS2Right hκ hs₂ hz).deriv, densityS2Right_eq_densityS2_of_nonneg hz]
    ring
  have h1_real : Tendsto (fun z : ℝ ↦ Real.exp (s * z / κ) *
      (s * deriv (densityS2Right α κ) z / (densityS2Right α κ z) ^ 2))
      atTop (𝓝 (-s ^ 2 / κ * E)) := by
    have hR_pos : Tendsto (densityS2Right α κ) atTop (𝓝 1) :=
      hR_lim.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
        exact (densityS2Right_eq_densityS2_of_nonneg hz).symm)
    have hprod : Tendsto (fun z : ℝ ↦
        s * (Real.exp (s * z / κ) * deriv (densityS2Right α κ) z) / (densityS2Right α κ z) ^ 2)
        atTop (𝓝 (s * (-s / κ * E) / 1 ^ 2)) :=
      (h0_real.const_mul s).div (hR_pos.pow 2) (by norm_num)
    rw [show s * (-s / κ * E) / 1 ^ 2 = -s ^ 2 / κ * E by ring] at hprod
    exact hprod.congr fun z ↦ by ring
  have h2_real : Tendsto (fun z : ℝ ↦ Real.exp (s * z / κ) * deriv (polarityS2Right α κ) z)
      atTop (𝓝 (-(1 - α) * E)) := by
    refine (hsub_lim.const_mul (-(1 - α))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    rw [(hasDerivAt_polarityS2Right hα₀ hα₁ hκ hs₂ hz).deriv,
      densityS2Right_eq_densityS2_of_nonneg hz]
    ring
  have hv0 : asymptoticEigvecS2 s κ 0 = ![1 / (s : ℂ), 1, (κ : ℂ) / ((s : ℂ) ^ 2 + (κ : ℂ))] := by
    rw [asymptoticEigvecS2_def, asymptoticEigvecS1_def, ite_eq_left rfl]
  rw [hv0, tendsto_pi_nhds]
  intro i; fin_cases i
  · have hval : (((-s / κ * E : ℝ) : ℂ)) =
        (((-s ^ 2 / κ * E : ℝ) : ℂ) •
          (![1 / (s : ℂ), 1, (κ : ℂ) / ((s : ℂ) ^ 2 + (κ : ℂ))] : Fin 3 → ℂ)) 0 := by
      simp only [Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne']
    refine (((Complex.continuous_ofReal.tendsto _).comp h0_real).congr fun z ↦ ?_).trans
      (by rw [hval]; rfl)
    simp only [Function.comp_apply, Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul,
      hexp_eq z, translationalModeS2Pos_def, Matrix.cons_val_zero]; push_cast; rfl
  · refine (((Complex.continuous_ofReal.tendsto _).comp h1_real).congr fun z ↦ ?_).trans
      (by simp)
    simp only [Function.comp_apply, Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul,
      hexp_eq z, translationalModeS2Pos_def, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast; rfl
  · have hval : (((-(1 - α) * E : ℝ) : ℂ)) =
        (((-s ^ 2 / κ * E : ℝ) : ℂ) •
          (![1 / (s : ℂ), 1, (κ : ℂ) / ((s : ℂ) ^ 2 + (κ : ℂ))] : Fin 3 → ℂ)) 2 := by
      simp only [Fin.isValue, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, smul_eq_mul]
      have hs2kc : (s : ℂ) ^ 2 + (κ : ℂ) = (κ : ℂ) / (α : ℂ) := by
        exact_mod_cast (show s ^ 2 + κ = κ / α by rw [hsq]; field_simp [hα₀.ne']; ring)
      have hsqc : (s : ℂ) ^ 2 = (κ : ℂ) * (1 / (α : ℂ) - 1) := by exact_mod_cast hsq
      rw [hs2kc]; push_cast; rw [hsqc]
      field_simp [Complex.ofReal_ne_zero.mpr hα₀.ne', Complex.ofReal_ne_zero.mpr hκ.ne']
    refine (((Complex.continuous_ofReal.tendsto _).comp h2_real).congr fun z ↦ ?_).trans
      (by rw [hval]; rfl)
    simp only [Function.comp_apply, Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul,
      hexp_eq z, translationalModeS2Pos_def, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; push_cast; rfl

/-- At $z = 0$, `translationalModeS2Pos α κ 0 = ((α - 1) / (s₂ - 1)) • evansVecXMinusS2 α s₂ κ`.
-/
theorem translationalModeS2Pos_zero_eq {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    translationalModeS2Pos α κ 0 =
      (((α - 1) / (speedS2 α κ - 1) : ℝ) : ℂ) • evansVecXMinusS2 α (speedS2 α κ) κ := by
  set s := speedS2 α κ
  have hs_pos : 0 < s := speedS2_pos hα₀ hα₁ hκ
  have hs1_ne : s - 1 ≠ 0 := by linarith
  have hα1_ne : α - 1 ≠ 0 := by linarith
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hR0 : densityS2Right α κ 0 = s / (s - 1) := densityS2Right_zero hs₂
  have hR'0 : deriv (densityS2Right α κ) 0 = -s ^ 3 / (κ * (s - 1) ^ 3) := by
    rw [(hasDerivAt_densityS2Right hκ hs₂ le_rfl).deriv, hR0]; field_simp [hs1_ne, hκ_ne]; ring
  have hA'0 : deriv (polarityS2Right α κ) 0 = (α - 1) / (s - 1) := by
    rw [(hasDerivAt_polarityS2Right hα₀ hα₁ hκ hs₂ le_rfl).deriv, hR0]; field_simp [hs1_ne]; ring
  ext i
  rw [translationalModeS2Pos_def, evansVecXMinusS2_def, hR0, hR'0, hA'0]
  have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : s ≠ 1))
  have hα1c : (α : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : α ≠ 1))
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_ne
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
    push_cast; field_simp [hs1c, hα1c, hκc]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
      smul_eq_mul]
    dsimp [s] at hs_pos hs1c ⊢
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne', hs1c, hα1c, hκc]
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.smul_apply, smul_eq_mul, mul_one]

private theorem translationalModeS2Pos_eq_smul_evansModePosS2 {α κ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) {z : ℝ} (hz : 0 ≤ z) :
    translationalModeS2Pos α κ z =
      (((-(speedS2 α κ) ^ 2 / κ * Real.exp (collidingConstS2 α κ - 1) : ℝ) : ℂ)) •
        evansModePosS2 α κ 0 z := by
  have hs_pos : 0 < speedS2 α κ := speedS2_pos hα₀ hα₁ hκ
  have h0_mem : (0 : ℂ) ∈ evansDomain (-speedS2 α κ) κ := by
    rw [← evansDomain_speedS1_eq]
    exact zero_mem_evansDomain (speedS1_neg hα₀ hα₁ hκ) hκ
  obtain ⟨C_R, hCR, htail⟩ := exists_ball_tail_bound_evansGeneratorS2Pos hα₀ hα₁ hκ hs₂ 0
  have hv : asymptoticMatrixMinus (speedS2 α κ) κ 0 *ᵥ asymptoticEigvecS2 (speedS2 α κ) κ 0 =
      spatialEigMinus3 (speedS2 α κ) κ 0 • asymptoticEigvecS2 (speedS2 α κ) κ 0 := by
    simpa only [asymptoticMatrixS2Plus_eq] using
      asymptoticMatrixS2Plus_mulVec_asymptoticEigvecS2 hs₂ hκ h0_mem
  rw [evansModePosS2_def]
  exact eq_smul_jostModePos_of_tendsto
    (continuous_evansGeneratorS2Pos hκ hs₂ 0)
    (cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs_pos.ne' 0)
    (mem_evansDomain_neg_iff.mp h0_mem) hv hCR (div_pos hs_pos hκ)
    (fun u hu ↦ by
      simpa only [asymptoticMatrixS2Plus_eq, neg_mul] using
        htail 0 (Metric.mem_ball_self zero_lt_one) u hu)
    (fun u hu ↦ (hasDerivAt_translationalModeS2Pos hα₀ hα₁ hκ hs₂ hu).hasDerivWithinAt)
    (tendsto_exp_neg_smul_translationalModeS2Pos_atTop hα₀ hα₁ hκ hs₂) z hz

/-- Exact closed-form identity for `evansVecXPlusS2 α κ 0` at $\zeta = 0$: `X⁺(0, 0)` is an
explicit positive real multiple of `evansVecXMinusS2 α s₂ κ`. -/
theorem evansVecXPlusS2_zero_eq {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    evansVecXPlusS2 α κ 0 =
      (((1 - α) * κ /
        ((speedS2 α κ - 1) * (speedS2 α κ) ^ 2 *
          Real.exp (collidingConstS2 α κ - 1)) : ℝ) : ℂ) •
        evansVecXMinusS2 α (speedS2 α κ) κ := by
  set s := speedS2 α κ
  have hs_pos : 0 < s := speedS2_pos hα₀ hα₁ hκ
  set c_scale : ℝ := -s ^ 2 / κ * Real.exp (collidingConstS2 α κ - 1)
  have hc_neg : c_scale < 0 := by
    dsimp [c_scale]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hs_pos)) hκ)
      (Real.exp_pos _)
  have heq := translationalModeS2Pos_eq_smul_evansModePosS2 hα₀ hα₁ hκ hs₂ (z := 0) le_rfl
  rw [← evansVecXPlusS2_def, translationalModeS2Pos_zero_eq hα₀ hα₁ hκ hs₂] at heq
  have hc_ne : (c_scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_neg.ne
  have heq' : (((α - 1) / (s - 1) : ℝ) : ℂ) • evansVecXMinusS2 α s κ =
      (c_scale : ℂ) • evansVecXPlusS2 α κ 0 := heq
  have hsol : evansVecXPlusS2 α κ 0 =
      ((c_scale : ℂ)⁻¹ * (((α - 1) / (s - 1) : ℝ) : ℂ)) • evansVecXMinusS2 α s κ := by
    rw [mul_smul, heq', inv_smul_smul₀ hc_ne]
  rw [hsol]
  congr 1
  dsimp [c_scale]
  have hs1_ne : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : s ≠ 1))
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hexpc : (Real.exp (collidingConstS2 α κ - 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  push_cast; field_simp [hs1_ne, hs_ne, hκc, hexpc]; ring

/-! ### 2. Unconditional Vanishing `evansFunctionS2_zero` vs Printed `\eqref{equ_XY_2}` -/

/-- **Unconditional translational zero of the S2 Evans function**: for all $\alpha \in (0, 1)$,
$\kappa > 0$, and $s_2 > 1$, `evansFunctionS2 α κ 0 = 0` (`main.tex` line 877). -/
theorem evansFunctionS2_zero {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    evansFunctionS2 α κ 0 = 0 := by
  rw [evansFunctionS2_def, Matrix.det_transpose, evansVecXPlusS2_zero_eq hα₀ hα₁ hκ hs₂,
    Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
  ring

/-- Printed S2 Evans function obtained by substituting `evansVecXMinusS2Printed` from
`\eqref{equ_XY_2}` (`main.tex` lines 838–841) into `\eqref{equ_evans2}`. -/
noncomputable def evansFunctionS2Printed (α κ : ℝ) (ζ : ℂ) : ℂ :=
  Matrix.det (Matrix.of
    ![evansVecXPlusS2 α κ ζ,
      evansVecXMinusS2Printed α (speedS2 α κ) κ,
      evansVecYMinusS2 (speedS2 α κ) κ ζ])ᵀ

theorem evansFunctionS2Printed_def (α κ : ℝ) (ζ : ℂ) :
    evansFunctionS2Printed α κ ζ =
      Matrix.det (Matrix.of
        ![evansVecXPlusS2 α κ ζ,
          evansVecXMinusS2Printed α (speedS2 α κ) κ,
          evansVecYMinusS2 (speedS2 α κ) κ ζ])ᵀ := by rfl

/-- Exact closed-form evaluation of `evansFunctionS2Printed` at $\zeta = 0$: for $\alpha \in
(0, 1)$, $\kappa > 0$, and $s_2 > 1$,
`evansFunctionS2Printed α κ 0 = -4 s₂^3 / ((s₂ - 1)^3 κ exp(N - 1))`. -/
theorem evansFunctionS2Printed_zero_eq {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    evansFunctionS2Printed α κ 0 =
      ((-4 * (speedS2 α κ) ^ 3 /
        ((speedS2 α κ - 1) ^ 3 * κ * Real.exp (collidingConstS2 α κ - 1)) : ℝ) : ℂ) := by
  set s := speedS2 α κ
  have hs_pos : 0 < s := speedS2_pos hα₀ hα₁ hκ
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : s ≠ 1))
  have hα1c : (α : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : α ≠ 1))
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hexpc : (Real.exp (collidingConstS2 α κ - 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [evansFunctionS2Printed_def, Matrix.det_transpose, evansVecXPlusS2_zero_eq hα₀ hα₁ hκ hs₂,
    evansVecXMinusS2_def, evansVecXMinusS2Printed_def, evansVecYMinusS2_def,
    principalSqrt_spectralDisc_zero, abs_of_pos hs_pos, Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, mul_zero]
  dsimp [s] at hs_ne hs1c ⊢
  push_cast
  field_simp [hs_ne, hs1c, hα1c, hκc, hexpc]
  ring

/-- **General nonvanishing of `evansFunctionS2Printed` at $\zeta = 0$**: for all $\alpha \in
(0, 1)$, $\kappa > 0$, and $s_2 > 1$, `evansFunctionS2Printed α κ 0 ≠ 0`. -/
theorem evansFunctionS2Printed_zero_ne_zero {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    evansFunctionS2Printed α κ 0 ≠ 0 := by
  rw [evansFunctionS2Printed_zero_eq hα₀ hα₁ hκ hs₂, Ne, Complex.ofReal_eq_zero]
  have hs_pos : 0 < speedS2 α κ := speedS2_pos hα₀ hα₁ hκ
  have hs1_pos : 0 < speedS2 α κ - 1 := sub_pos.mpr hs₂
  exact (div_neg_of_neg_of_pos (by nlinarith [pow_pos hs_pos 3]) (by positivity)).ne

/-- Concrete parameter evaluation: for $\alpha = 1 / 5 \in (0, 1)$ and $\kappa = 1 > 0$,
`speedS2 (1 / 5) 1 = 2`. -/
theorem speedS2_one_fifth_one : speedS2 (1 / 5) 1 = 2 := by
  rw [speedS2_eq_neg_speedS1, speedS1_one_fifth_one, neg_neg]

/-- Concrete standing-assumption specialization at $\alpha = 1 / 5 \in (0, 1)$, $\kappa = 1 > 0$
($s_2 = 2 > 1$): `evansFunctionS2 (1 / 5) 1 0 = 0`, whereas `evansFunctionS2Printed (1 / 5) 1 0
≠ 0`. -/
theorem evansFunctionS2Printed_counterexample :
    speedS2 (1 / 5) 1 = 2 ∧
      (1 : ℝ) < speedS2 (1 / 5) 1 ∧
      evansFunctionS2 (1 / 5) 1 0 = 0 ∧
      evansFunctionS2Printed (1 / 5) 1 0 ≠ 0 := by
  have hs₂ : 1 < speedS2 (1 / 5) 1 := by rw [speedS2_one_fifth_one]; norm_num
  exact ⟨speedS2_one_fifth_one, hs₂,
    evansFunctionS2_zero (by norm_num) (by norm_num) (by norm_num) hs₂,
    evansFunctionS2Printed_zero_ne_zero (by norm_num) (by norm_num) (by norm_num) hs₂⟩

/-! ### 3. Half-Line ODE, Interface Jump, and `L²` / Weighted `L²` Integrability -/

/-- On $z < 0$, `translationalModeS2 α κ` equals `negHalfLineSolS2` with $C_1 = A_2'(0)$ and
$C_2 = 0$. -/
theorem translationalModeS2_eq_negHalfLineSolS2 {α κ z : ℝ} (hz : z < 0) :
    translationalModeS2 α κ z =
      negHalfLineSolS2 α (speedS2 α κ) κ 0 (((α - 1) / (speedS2 α κ - 1) : ℝ) : ℂ) 0 z := by
  rw [translationalModeS2_def, ite_eq_left hz, negHalfLineSolS2_def, spatialEigPlus1_def]
  ext i; fin_cases i
  · simp
  · simp
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero,
      zero_div, zero_mul, add_zero, zero_add, one_div]
    push_cast; congr 2; ring

/-- On $z < 0$, `translationalModeS2 α κ` solves `constDensityMatrix α s₂ κ 0 z`. -/
theorem hasDerivAt_translationalModeS2_neg {α κ z : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ)
    (hz : z < 0) :
    HasDerivAt (translationalModeS2 α κ)
      (constDensityMatrix α (speedS2 α κ) κ 0 z *ᵥ translationalModeS2 α κ z) z := by
  have hev : translationalModeS2 α κ =ᶠ[𝓝 z]
      negHalfLineSolS2 α (speedS2 α κ) κ 0 (((α - 1) / (speedS2 α κ - 1) : ℝ) : ℂ) 0 := by
    filter_upwards [Iio_mem_nhds hz] with u (hu : u < 0)
    exact translationalModeS2_eq_negHalfLineSolS2 hu
  have hd := hasDerivAt_negHalfLineSolS2 (α := α) (by linarith) hs₂.ne' hκ.ne' 0
    (((α - 1) / (speedS2 α κ - 1) : ℝ) : ℂ) 0 z
  rw [← translationalModeS2_eq_negHalfLineSolS2 hz] at hd
  exact hd.congr_of_eventuallyEq hev

/-- On $z > 0$, `translationalModeS2 α κ` solves `evansGeneratorS2Pos α κ 0 z`. -/
theorem hasDerivAt_translationalModeS2_pos {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (hz : 0 < z) :
    HasDerivAt (translationalModeS2 α κ)
      (evansGeneratorS2Pos α κ 0 z *ᵥ translationalModeS2 α κ z) z := by
  have hev : translationalModeS2 α κ =ᶠ[𝓝 z] translationalModeS2Pos α κ := by
    filter_upwards [Ioi_mem_nhds hz] with u (hu : 0 < u)
    rw [translationalModeS2_def, ite_eq_right (not_lt.mpr hu.le)]
  have hd := hasDerivAt_translationalModeS2Pos hα₀ hα₁ hκ hs₂ hz.le
  rw [← show translationalModeS2 α κ z = translationalModeS2Pos α κ z by
    rw [translationalModeS2_def, ite_eq_right (not_lt.mpr hz.le)] ] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Interface jump condition for `translationalModeS2` across $z = 0$. -/
theorem translationalModeS2_jump {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    Tendsto (translationalModeS2 α κ) (𝓝[<] 0)
        (𝓝 ![0, 0, (((α - 1) / (speedS2 α κ - 1) : ℝ) : ℂ)]) ∧
      Tendsto (translationalModeS2 α κ) (𝓝[>] 0) (𝓝 (translationalModeS2 α κ 0)) ∧
      translationalModeS2 α κ 0 - ![0, 0, (((α - 1) / (speedS2 α κ - 1) : ℝ) : ℂ)] =
        jumpVector (speedS2 α κ) κ (densityS2 α κ 0) (deriv (polarityS2 α κ) 0)
          (translationalModeS2 α κ 0 2) := by
  set C₁ : ℂ := (((α - 1) / (speedS2 α κ - 1) : ℝ) : ℂ)
  have hneg0 : negHalfLineSolS2 α (speedS2 α κ) κ 0 C₁ 0 0 = ![0, 0, C₁] := by
    rw [negHalfLineSolS2_zero]; simp
  have hleft : Tendsto (translationalModeS2 α κ) (𝓝[<] 0) (𝓝 ![0, 0, C₁]) := by
    have hc : Tendsto (negHalfLineSolS2 α (speedS2 α κ) κ 0 C₁ 0) (𝓝[<] 0) (𝓝 ![0, 0, C₁]) := by
      rw [← hneg0]
      exact (hasDerivAt_negHalfLineSolS2 (α := α) (by linarith) hs₂.ne' hκ.ne' 0 C₁ 0
        0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z < 0)
    exact (translationalModeS2_eq_negHalfLineSolS2 hz).symm
  have h0_eq : translationalModeS2 α κ 0 = translationalModeS2Pos α κ 0 := by
    rw [translationalModeS2_def, ite_eq_right (not_lt.mpr le_rfl)]
  have hright : Tendsto (translationalModeS2 α κ) (𝓝[>] 0) (𝓝 (translationalModeS2 α κ 0)) := by
    rw [h0_eq]
    have hc : Tendsto (translationalModeS2Pos α κ) (𝓝[>] 0) (𝓝 (translationalModeS2Pos α κ 0)) :=
      (hasDerivAt_translationalModeS2Pos hα₀ hα₁ hκ hs₂ le_rfl).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    rw [translationalModeS2_def, ite_eq_right (not_lt.mpr hz.le)]
  refine ⟨hleft, hright, ?_⟩
  rw [h0_eq, translationalModeS2Pos_zero_eq hα₀ hα₁ hκ hs₂, densityS2_zero hs₂,
    deriv_polarityS2_zero hα₀ hα₁ hκ hs₂]
  have h2_eq : (C₁ • evansVecXMinusS2 α (speedS2 α κ) κ) 2 = C₁ := by
    rw [evansVecXMinusS2_def]; simp
  rw [h2_eq, ← hneg0]
  have hjump := negHalfLineSolS2_add_jumpVector_eq hα₁ hs₂ hκ 0 C₁ 0
  rw [zero_smul, zero_add] at hjump
  ext i
  have hi := congrFun hjump i
  dsimp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
  linear_combination -hi

/-- Exponentially weighted $L^2(-\infty, 0)$ membership of `translationalModeS2` with weight
$e^{-\eta z}$ for every $\eta < 1 / (s_2 - 1)$. -/
theorem memLp_two_weighted_translationalModeS2_neg {α κ η : ℝ}
    (hη : η < 1 / (speedS2 α κ - 1)) :
    MemLp (fun z : ℝ ↦ Real.exp (-η * z) • translationalModeS2 α κ z) 2
      (volume.restrict (Set.Iio 0)) := by
  set s := speedS2 α κ
  let g_neg : ℝ → Fin 3 → ℂ := fun z ↦
    Real.exp (-η * z) • ![0, 0, (((α - 1) / (s - 1) * Real.exp (z / (s - 1)) : ℝ) : ℂ)]
  have hg_cont : Continuous g_neg := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const _)))
  suffices hLp_g : MemLp g_neg 2 (volume.restrict (Set.Iio 0)) by
    refine hLp_g.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with z (hz : z < 0)
    dsimp only [g_neg]; rw [translationalModeS2_def, ite_eq_left hz]
  rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable.restrict]
  set γ : ℝ := 1 / (s - 1) - η
  have hγ_pos : 0 < γ := sub_pos.mpr hη
  let K : ℝ := |(α - 1) / (s - 1)|
  have hint : IntegrableOn (fun z : ℝ ↦ K ^ 2 * Real.exp ((2 * γ) * z)) (Set.Iio 0) :=
    IntegrableOn.mono_set ((integrableOn_exp_mul_Iic (by linarith : 0 < 2 * γ) 0).const_mul (K ^ 2))
      Set.Iio_subset_Iic_self
  refine hint.mono' (hg_cont.norm.pow 2).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with z _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hgz : ‖g_neg z‖ ≤ K * Real.exp (γ * z) := by
    dsimp only [g_neg]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hv : ‖(![0, 0, (((α - 1) / (s - 1) * Real.exp (z / (s - 1)) : ℝ) : ℂ)] : Fin 3 → ℂ)‖ ≤
        K * Real.exp (z / (s - 1)) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, norm_zero]
        exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, norm_zero]
        exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact le_rfl
    calc
      Real.exp (-η * z) *
          ‖(![0, 0, (((α - 1) / (s - 1) * Real.exp (z / (s - 1)) : ℝ) : ℂ)] : Fin 3 → ℂ)‖
        ≤ Real.exp (-η * z) * (K * Real.exp (z / (s - 1))) :=
          mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
      _ = K * (Real.exp (-η * z) * Real.exp (z / (s - 1))) := by ring
      _ = K * Real.exp (γ * z) := by rw [← Real.exp_add]; congr 2; dsimp [γ]; ring
  calc
    ‖g_neg z‖ ^ 2 ≤ (K * Real.exp (γ * z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgz 2
    _ = K ^ 2 * Real.exp ((2 * γ) * z) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- Exponentially weighted $L^2(0, \infty)$ membership of `translationalModeS2` for every open
downstream weight $\eta_+ \in (0, s_2 / \kappa)$ with weight $e^{\eta_+ z}$. -/
theorem memLp_two_weighted_translationalModeS2_pos {α κ η : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (hη : η ∈ Set.Ioo 0 (speedS2 α κ / κ)) :
    MemLp (fun z : ℝ ↦ Real.exp (η * z) • translationalModeS2 α κ z) 2
      (volume.restrict (Set.Ioi 0)) := by
  set s := speedS2 α κ
  have hs_pos : 0 < s := speedS2_pos hα₀ hα₁ hκ
  have h0_mem : (0 : ℂ) ∈ evansDomain (speedS1 α κ) κ :=
    zero_mem_evansDomain (speedS1_neg hα₀ hα₁ hκ) hκ
  obtain ⟨M, _, hdecay⟩ := exists_exp_decay_evansModePosS2 hα₀ hα₁ hκ hs₂ h0_mem
  have hμ3_re : (spatialEigMinus3 s κ 0).re = -s / κ := by
    rw [re_spatialEigMinus3, principalSqrt_spectralDisc_zero, Complex.ofReal_re, abs_of_pos hs_pos]
    ring
  set c_scale : ℝ := -s ^ 2 / κ * Real.exp (collidingConstS2 α κ - 1)
  let g_pos : ℝ → Fin 3 → ℂ := fun z ↦
    Real.exp (η * z) • ((c_scale : ℂ) • evansModePosS2 α κ 0 z)
  have hg_cont : Continuous g_pos :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      ((continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_evansModePosS2 hκ hs₂ 0 z).continuousAt).const_smul (c_scale : ℂ))
  suffices hLp_g : MemLp g_pos 2 (volume.restrict (Set.Ioi 0)) by
    refine hLp_g.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    dsimp only [g_pos]
    rw [translationalModeS2_def, ite_eq_right (not_lt.mpr hz.le),
      translationalModeS2Pos_eq_smul_evansModePosS2 hα₀ hα₁ hκ hs₂ hz.le]
  rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable.restrict]
  set γ : ℝ := η - s / κ
  have hγ_neg : γ < 0 := sub_neg.mpr hη.2
  let K : ℝ := |c_scale| * M
  have hint : IntegrableOn (fun z : ℝ ↦ K ^ 2 * Real.exp ((2 * γ) * z)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : 2 * γ < 0) 0).const_mul (K ^ 2)
  refine hint.mono' (hg_cont.norm.pow 2).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hgz : ‖g_pos z‖ ≤ K * Real.exp (γ * z) := by
    dsimp only [g_pos]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_smul, Complex.norm_real,
      Real.norm_eq_abs]
    have hd := hdecay z hz.le; rw [hμ3_re] at hd
    calc
      Real.exp (η * z) * (|c_scale| * ‖evansModePosS2 α κ 0 z‖)
        ≤ Real.exp (η * z) * (|c_scale| * (M * Real.exp ((-s / κ) * z))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) (Real.exp_pos _).le
      _ = K * (Real.exp (η * z) * Real.exp ((-s / κ) * z)) := by dsimp [K]; ring
      _ = K * Real.exp (γ * z) := by rw [← Real.exp_add]; congr 2; dsimp [γ]; ring
  calc
    ‖g_pos z‖ ^ 2 ≤ (K * Real.exp (γ * z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgz 2
    _ = K ^ 2 * Real.exp ((2 * γ) * z) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- Unweighted global square-integrability `MemLp (translationalModeS2 α κ) 2 volume` on
$\mathbb{R}$. -/
theorem memLp_two_translationalModeS2 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    MemLp (translationalModeS2 α κ) 2 volume := by
  have hLp_neg : MemLp (translationalModeS2 α κ) 2 (volume.restrict (Set.Iio 0)) := by
    simpa using memLp_two_weighted_translationalModeS2_neg (α := α) (κ := κ) (η := 0)
      (one_div_pos.mpr (sub_pos.mpr hs₂))
  have h0_mem : (0 : ℂ) ∈ evansDomain (speedS1 α κ) κ :=
    zero_mem_evansDomain (speedS1_neg hα₀ hα₁ hκ) hκ
  set c_scale : ℝ := -(speedS2 α κ) ^ 2 / κ * Real.exp (collidingConstS2 α κ - 1)
  have hLp_pos : MemLp (translationalModeS2 α κ) 2 (volume.restrict (Set.Iio 0)ᶜ) := by
    rw [Set.compl_Iio, ← restrict_Ioi_eq_restrict_Ici]
    refine ((memLp_two_evansModePosS2 hα₀ hα₁ hκ hs₂ h0_mem).const_smul (c_scale : ℂ)).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    rw [translationalModeS2_def, ite_eq_right (not_lt.mpr hz.le),
      translationalModeS2Pos_eq_smul_evansModePosS2 hα₀ hα₁ hκ hs₂ hz.le]
    rfl
  have hpiece : Set.piecewise (Set.Iio 0) (translationalModeS2 α κ) (translationalModeS2 α κ) =
      translationalModeS2 α κ := by
    ext z i; by_cases hz : z < 0 <;> simp [Set.piecewise, hz]
  rw [← hpiece]
  exact MemLp.piecewise measurableSet_Iio.nullMeasurableSet hLp_neg hLp_pos

end Papers.arxiv_2103_00756

end
