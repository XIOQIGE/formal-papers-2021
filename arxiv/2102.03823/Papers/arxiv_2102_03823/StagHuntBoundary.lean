module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Miȩkisz and Marek Bodnar,
"Evolution of populations with strategy-dependent time delays", arXiv:2102.03823 (v1),
https://arxiv.org/abs/2102.03823, published in Phys. Rev. E 103, 012414 (2021),
https://doi.org/10.1103/PhysRevE.103.012414. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2102_03823.StagHunt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stag-Hunt Boundary Curve, Delay-Monotonicity, and Panel B Regimes

This module continues `Papers.arxiv_2102_03823.StagHunt`, formalizing the boundary curve
$\tau_D^*(\tau_C^*)$ (Eq. (18) / (A.6)), full delay-plane coverage, Appendix B slope formulas
(Eqs. (A.7)–(A.11)), delay-monotonicity of the interior stationary frequency and shrinking basins
of attraction (Section III.A, line 329; Section IV, line 524), and Figure 1 Panel B ($\tau_D = 4$
fixed, varying $\tau_C$) from Jacek Miȩkisz and Marek Bodnar, *"Evolution of populations with
strategy-dependent time delays"* (`arXiv:2102.03823v1`).

## Main declarations

* `Papers.arxiv_2102_03823.stagHuntCritTauC0`,
  `Papers.arxiv_2102_03823.stagHuntBoundaryCurve`,
  `Papers.arxiv_2102_03823.existsUnique_stagHuntFun_eq_zero_Ioo_fullPlane_iff`,
  `Papers.arxiv_2102_03823.existsUnique_stagHuntFun_eq_zero_and_eigenvalue_pos_fullPlane_iff`:
  threshold $\tau_{A,0}^*$, boundary curve (Eq. (18) / (A.6)), and full $(\tau_C, \tau_D)$-plane
  classification.
* `Papers.arxiv_2102_03823.hasDerivAt_stagHuntBoundaryCurve_stagHuntCritTauC0`,
  `Papers.arxiv_2102_03823.tendsto_stagHuntBoundaryCurve_div_atTop`:
  Appendix B initial and asymptotic boundary-curve slopes (Eqs. (A.7)–(A.11)).
* `Papers.arxiv_2102_03823.stagHuntCritEigenvalue`,
  `Papers.arxiv_2102_03823.stagHuntStationaryFreq_eq_beta_mul_exp`,
  `Papers.arxiv_2102_03823.stagHunt_interiorRoot_strictMono_in_tauC`,
  `Papers.arxiv_2102_03823.stagHunt_interiorRoot_strictAnti_in_tauD`:
  strict monotonicity of $\bar x$ in $\tau_C$ and strict anti-monotonicity in $\tau_D$
  (shrinking basins of attraction).
* `Papers.arxiv_2102_03823.stagHuntCritTauCOfTauD`,
  `Papers.arxiv_2102_03823.existsUnique_stagHuntFun_eq_zero_Ioo_fixed_tauD_iff`,
  `Papers.arxiv_2102_03823.classicalStagHunt_panelBCritTau_bounds`,
  `Papers.arxiv_2102_03823.classicalStagHunt_panelB_regimes`:
  fixed-$\tau_D$ extinction threshold $\tau_C^*(\tau_D)$ and Figure 1 Panel B ($\tau_D = 4$).
* `Papers.arxiv_2102_03823.classicalStagHunt_critTauC0_bounds`,
  `Papers.arxiv_2102_03823.figureStagHunt_six_lt_panelCCritTau`,
  `Papers.arxiv_2102_03823.nonVacuity_classicalStagHuntMatrix`:
  rational enclosures, Figure 1 caption discrepancy, and non-vacuity witness.

## Source correspondence

* Eq. (18) / (A.6) (``, lines 335–340, 806–818) & full-plane coverage:
  `stagHuntCritTauC0`, `stagHuntBoundaryCurve`, `lambertW_stagHuntCritTauC0`,
  `stagHuntFun_one_pos_iff_stagHuntBoundaryCurve_lt`,
  `existsUnique_stagHuntFun_eq_zero_Ioo_fullPlane_iff`,
  `existsUnique_stagHuntFun_eq_zero_and_eigenvalue_pos_fullPlane_iff`.
* Appendix B (``), Eqs. (A.7)–(A.11) (lines 340–350, 819–871):
  `hasDerivAt_stagHuntAuxY`, `stagHuntAuxY_deriv_ne_printed`, `one_add_stagHuntCritTauC0`,
  `mul_sub_sub_log_ne_printed`, `hasDerivAt_stagHuntBoundaryCurve_stagHuntCritTauC0`,
  `deriv_stagHuntBoundaryCurve_stagHuntCritTauC0`, `tendsto_stagHuntBoundaryCurve_div_atTop`.
* Delay-monotonicity & shrinking basins (lines 329, 524): `stagHuntCritEigenvalue`,
  `stagHuntCritEigenvalue_pos`, `stagHuntCritEigenvalue_mul_exp`,
  `stagHuntCritEigenvalue_strictAnti`, `stagHuntStationaryFreq_eq_beta_mul_exp`,
  `stagHuntFun_eq_zero_iff_eq_beta_mul_exp`, `stagHunt_interiorRoot_strictMono_in_tauC`,
  `stagHuntStationaryFreq_strictMono_in_tauC`, `stagHunt_interiorRoot_strictAnti_in_tauD`,
  `stagHuntStationaryFreq_strictAnti_in_tauD`.
* Figure 1, Panel B ($\tau_D = 4$, line 359): `stagHuntCritTauCOfTauD`,
  `stagHuntCritTauCOfTauD_zero`, `tauD_lt_stagHuntCritTauCOfTauD`,
  `existsUnique_stagHuntFun_eq_zero_Ioo_fixed_tauD_iff`,
  `critTauCOfTauD_lt_iff_stagHuntBoundaryCurve_lt`, `classicalStagHunt_panelBCritTau_bounds`,
  `classicalStagHunt_panelB_regimes`.
* Figure 1 rational bounds & non-vacuity: `classicalStagHunt_sqrt_three_div_five_bounds`,
  `classicalStagHunt_critTauC0_bounds`, `classicalStagHunt_initialSlope_bounds`,
  `classicalStagHunt_asymptoticSlope_bounds`, `classicalStagHunt_panelCCritTau_bounds`,
  `figureStagHunt_six_lt_panelCCritTau`, `nonVacuity_classicalStagHuntMatrix`.

## Formalization Notes

* In the caption of Figure 1 (line 358), the text states $a = 3$ (`figureStagHuntMatrix`),
  whereas the text (line 327) and plotted curves (Panels A–D) use $a = 5$
  (`classicalStagHuntMatrix`), confirmed by `classicalStagHunt_panelCCritTau_bounds` vs
  `figureStagHunt_six_lt_panelCCritTau` and `classicalStagHunt_panelBCritTau_bounds`.
* In Appendix B, lines 843, 847, and 851, intermediate displays write
  $e^{\tau_{A,0}^*} = \beta^{1 - a\beta}$ instead of $\beta^{-1 / (a\beta - 1)}$, omit $a$ in
  $y'(\tau_{A,0}^*)$, and write $\beta - 1 - \ln \beta$ in place of $a\beta - 1 - \ln \beta$;
  nevertheless $a$ and $e^{\tau_{A,0}^*}$ cancel cleanly, so Eq. (A.11) on line 855 holds
  verbatim (`hasDerivAt_stagHuntBoundaryCurve_stagHuntCritTauC0`, `hasDerivAt_stagHuntAuxY`,
  `stagHuntAuxY_deriv_ne_printed`, `one_add_stagHuntCritTauC0`, `mul_sub_sub_log_ne_printed`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2102_03823

/-! ### 1. Critical boundary curve $\tau_D^*(\tau_C^*)$ and full delay-plane coverage -/

/-- Critical lower threshold $\tau_{A,0}^* = \frac{-\ln \beta}{a \beta - 1}$. -/
def stagHuntCritTauC0 (a β : ℝ) : ℝ := -Real.log β / (a * β - 1)

/-- Definitional unfolding of `stagHuntCritTauC0`. -/
theorem stagHuntCritTauC0_def (a β : ℝ) :
    stagHuntCritTauC0 a β = -Real.log β / (a * β - 1) := by rfl

/-- Critical boundary curve
$\tau_D^*(\tau_C^*) = \tau_C^* (1 + \frac{\ln \beta}{W_0(a \tau_C^* e^{\tau_C^*}) - \tau_C^*})$
separating existence and non-existence of an interior stationary state for $\tau_C > \tau_D$. -/
def stagHuntBoundaryCurve (a β τC : ℝ) : ℝ :=
  τC * (1 + Real.log β / (Real.lambertW (a * τC * Real.exp τC) - τC))

/-- Definitional unfolding of `stagHuntBoundaryCurve`. -/
theorem stagHuntBoundaryCurve_def (a β τC : ℝ) :
    stagHuntBoundaryCurve a β τC =
      τC * (1 + Real.log β / (Real.lambertW (a * τC * Real.exp τC) - τC)) := by rfl

/-- For $\beta \in (0, 1)$ and $1 < a \beta$, `stagHuntCritTauC0 a β > 0`. -/
theorem stagHuntCritTauC0_pos {a β : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β) :
    0 < stagHuntCritTauC0 a β :=
  div_pos (neg_pos.mpr (Real.log_neg hβ.1 hβ.2)) (sub_pos.mpr hab)

/-- Exact evaluation $W_0(a \tau_{A,0}^* e^{\tau_{A,0}^*}) = \tau_{A,0}^* - \ln \beta$. -/
theorem lambertW_stagHuntCritTauC0 {a β : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β) :
    Real.lambertW (a * stagHuntCritTauC0 a β * Real.exp (stagHuntCritTauC0 a β)) =
      stagHuntCritTauC0 a β - Real.log β := by
  set τ₀ := stagHuntCritTauC0 a β
  have hw_ge : -1 ≤ τ₀ - Real.log β := by
    linarith [stagHuntCritTauC0_pos hβ hab, Real.log_neg hβ.1 hβ.2]
  have hw_eq : τ₀ - Real.log β = a * β * τ₀ := by
    dsimp [τ₀]; rw [stagHuntCritTauC0_def]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hmul_exp :
      (τ₀ - Real.log β) * Real.exp (τ₀ - Real.log β) = a * τ₀ * Real.exp τ₀ := by
    rw [Real.exp_sub, Real.exp_log hβ.1, hw_eq]; field_simp [hβ.1.ne']
  rw [← hmul_exp, Real.lambertW_mul_exp_self hw_ge]

/-- The boundary curve vanishes at $\tau_{A,0}^*$: $\tau_D^*(\tau_{A,0}^*) = 0$. -/
@[simp, grind =]
theorem stagHuntBoundaryCurve_stagHuntCritTauC0
    {a β : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β) :
    stagHuntBoundaryCurve a β (stagHuntCritTauC0 a β) = 0 := by
  rw [stagHuntBoundaryCurve_def, lambertW_stagHuntCritTauC0 hβ hab]
  have hsub : stagHuntCritTauC0 a β - Real.log β - stagHuntCritTauC0 a β = -Real.log β := by ring
  rw [hsub, div_neg, div_self (Real.log_neg hβ.1 hβ.2).ne, add_neg_cancel, mul_zero]

private lemma mul_exp_sub_mul_exp_eq {a β τC : ℝ} (hβ : 0 < β) (hab : 1 < a * β) :
    (τC - Real.log β) * Real.exp (τC - Real.log β) - a * τC * Real.exp τC =
      (Real.exp τC / β) * ((a * β - 1) * (stagHuntCritTauC0 a β - τC)) := by
  have hcancel :
      (a * β - 1) * (stagHuntCritTauC0 a β - τC) = -Real.log β - (a * β - 1) * τC := by
    rw [stagHuntCritTauC0_def, mul_sub, mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
  rw [Real.exp_sub, Real.exp_log hβ, hcancel]; field_simp [hβ.ne']; ring

/-- For $\beta \in (0, 1)$, $1 < a \beta$, and $0 < \tau_C < \tau_{A,0}^*$,
$\tau_D^*(\tau_C) < 0$. -/
theorem stagHuntBoundaryCurve_neg_of_lt
    {a β τC : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β) (hτC0 : 0 < τC)
    (hτC : τC < stagHuntCritTauC0 a β) :
    stagHuntBoundaryCurve a β τC < 0 := by
  have hlog : Real.log β < 0 := Real.log_neg hβ.1 hβ.2
  have hexp_lt1 : τC * Real.exp τC < a * τC * Real.exp τC := by
    linarith [mul_lt_mul_of_pos_right (one_lt_a_of_one_lt_mul_beta hβ hab)
      (mul_pos hτC0 (Real.exp_pos τC))]
  have hexp_lt2 : a * τC * Real.exp τC < (τC - Real.log β) * Real.exp (τC - Real.log β) := by
    have hdiff := mul_exp_sub_mul_exp_eq (τC := τC) hβ.1 hab
    have hpos : 0 < (Real.exp τC / β) * ((a * β - 1) * (stagHuntCritTauC0 a β - τC)) :=
      mul_pos (div_pos (Real.exp_pos τC) hβ.1) (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hτC))
    linarith
  have harg1 : -Real.exp (-1) ≤ τC * Real.exp τC := by
    linarith [Real.exp_pos (-1), mul_pos hτC0 (Real.exp_pos τC)]
  have harg2 : -Real.exp (-1) ≤ (τC - Real.log β) * Real.exp (τC - Real.log β) := by
    linarith [Real.exp_pos (-1), mul_pos (by linarith : 0 < τC - Real.log β)
      (Real.exp_pos (τC - Real.log β))]
  have hW1 := Real.lambertW_strictMonoOn harg1 (harg1.trans hexp_lt1.le) hexp_lt1
  have hW2 := Real.lambertW_strictMonoOn (harg1.trans hexp_lt1.le) harg2 hexp_lt2
  rw [Real.lambertW_mul_exp_self (by linarith)] at hW1
  rw [Real.lambertW_mul_exp_self (by linarith)] at hW2
  have hdiv : Real.log β / (Real.lambertW (a * τC * Real.exp τC) - τC) < -1 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  rw [stagHuntBoundaryCurve_def]; exact mul_neg_of_pos_of_neg hτC0 (by linarith)

/-- For $\beta \in (0, 1)$, $1 < a \beta$, and $\tau_C > \tau_{A,0}^*$,
$W_0(a \tau_C e^{\tau_C}) - \tau_C > -\ln \beta$. -/
theorem neg_log_lt_lambertW_sub_of_stagHuntCritTauC0_lt
    {a β τC : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β) (hτC : stagHuntCritTauC0 a β < τC) :
    -Real.log β < Real.lambertW (a * τC * Real.exp τC) - τC := by
  have hlog : Real.log β < 0 := Real.log_neg hβ.1 hβ.2
  have hw_pos : 0 < τC - Real.log β := by linarith [stagHuntCritTauC0_pos hβ hab]
  have hexp_lt : (τC - Real.log β) * Real.exp (τC - Real.log β) < a * τC * Real.exp τC := by
    have hdiff := mul_exp_sub_mul_exp_eq (τC := τC) hβ.1 hab
    have hneg : (Real.exp τC / β) * ((a * β - 1) * (stagHuntCritTauC0 a β - τC)) < 0 :=
      mul_neg_of_pos_of_neg (div_pos (Real.exp_pos τC) hβ.1)
        (mul_neg_of_pos_of_neg (sub_pos.mpr hab) (sub_neg.mpr hτC))
    linarith
  have harg1 : -Real.exp (-1) ≤ (τC - Real.log β) * Real.exp (τC - Real.log β) := by
    linarith [Real.exp_pos (-1), mul_pos hw_pos (Real.exp_pos (τC - Real.log β))]
  have hW_lt := Real.lambertW_strictMonoOn harg1 (harg1.trans hexp_lt.le) hexp_lt
  rw [Real.lambertW_mul_exp_self (by linarith)] at hW_lt; linarith

/-- For $\beta \in (0, 1)$, $1 < a \beta$, and $\tau_C > \tau_{A,0}^*$,
$\tau_D^*(\tau_C) > 0$. -/
theorem stagHuntBoundaryCurve_pos
    {a β τC : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β) (hτC : stagHuntCritTauC0 a β < τC) :
    0 < stagHuntBoundaryCurve a β τC := by
  rw [stagHuntBoundaryCurve_def]
  have hW_sub := neg_log_lt_lambertW_sub_of_stagHuntCritTauC0_lt hβ hab hτC
  have hden_pos : 0 < Real.lambertW (a * τC * Real.exp τC) - τC := by
    linarith [Real.log_neg hβ.1 hβ.2]
  have hdiv : -1 < Real.log β / (Real.lambertW (a * τC * Real.exp τC) - τC) := by
    rw [lt_div_iff₀ hden_pos]; linarith
  exact mul_pos ((stagHuntCritTauC0_pos hβ hab).trans hτC) (by linarith)

/-- For $\beta \in (0, 1)$, $1 < a \beta$, and $\tau_C > \tau_{A,0}^*$,
$\tau_D^*(\tau_C) < \tau_C$. -/
theorem stagHuntBoundaryCurve_lt_self
    {a β τC : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β) (hτC : stagHuntCritTauC0 a β < τC) :
    stagHuntBoundaryCurve a β τC < τC := by
  rw [stagHuntBoundaryCurve_def]
  have hτC_pos : 0 < τC := (stagHuntCritTauC0_pos hβ hab).trans hτC
  have hW_sub := neg_log_lt_lambertW_sub_of_stagHuntCritTauC0_lt hβ hab hτC
  have hdiv_neg : Real.log β / (Real.lambertW (a * τC * Real.exp τC) - τC) < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg hβ.1 hβ.2) (by linarith [Real.log_neg hβ.1 hβ.2])
  linarith [mul_lt_mul_of_pos_left (by linarith : 1 +
    Real.log β / (Real.lambertW (a * τC * Real.exp τC) - τC) < 1) hτC_pos]

private lemma mul_stagHuntFun_one_eq_exp_mul {a β τC τD : ℝ} (hβ : 0 < β) :
    τC * stagHuntFun a β τC τD 1 =
      Real.exp (-(τC - τC * Real.log β / (τC - τD))) *
        ((τC - τC * Real.log β / (τC - τD)) *
          Real.exp (τC - τC * Real.log β / (τC - τD)) - a * τC * Real.exp τC) := by
  rw [stagHuntFun_one]
  set w := τC - τC * Real.log β / (τC - τD)
  have h1 : Real.exp (-w) * (w * Real.exp w) = w := by
    rw [← mul_assoc, mul_comm (Real.exp (-w)) w, mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one]
  have hexp : Real.exp (-w) * Real.exp τC = β ^ (stagHuntAlpha τC τD) := by
    rw [← Real.exp_add, Real.rpow_def_of_pos hβ, stagHuntAlpha_def]; congr 1; dsimp [w]; ring
  symm; rw [mul_sub, h1, show Real.exp (-w) * (a * τC * Real.exp τC) =
    a * τC * β ^ stagHuntAlpha τC τD by rw [← hexp]; ring]
  dsimp [w]; ring

private lemma stagHuntFun_one_boundary_aux
    {a β τC τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτC : stagHuntCritTauC0 a β < τC) (hτ : τD < τC) :
    (stagHuntFun a β τC τD 1 = 0 ↔ τD = stagHuntBoundaryCurve a β τC) ∧
      (0 < stagHuntFun a β τC τD 1 ↔ stagHuntBoundaryCurve a β τC < τD) := by
  have ha : 0 < a := zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)
  have hτC_pos : 0 < τC := (stagHuntCritTauC0_pos hβ hab).trans hτC
  have hΔ : 0 < τC - τD := sub_pos.mpr hτ
  have hlog : Real.log β < 0 := Real.log_neg hβ.1 hβ.2
  set w := τC - τC * Real.log β / (τC - τD)
  set W := Real.lambertW (a * τC * Real.exp τC)
  have hw_ge : -1 ≤ w := by
    have : τC * Real.log β / (τC - τD) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hτC_pos hlog) hΔ
    dsimp [w]; linarith
  have hy_ge : -Real.exp (-1) ≤ a * τC * Real.exp τC := by
    linarith [Real.exp_pos (-1), mul_pos (mul_pos ha hτC_pos) (Real.exp_pos τC)]
  have hW_den : 0 < W - τC := by
    linarith [neg_log_lt_lambertW_sub_of_stagHuntCritTauC0_lt hβ hab hτC]
  have hrew2 : stagHuntBoundaryCurve a β τC = τC - (-τC * Real.log β) / (W - τC) := by
    rw [stagHuntBoundaryCurve_def]; ring
  have hw_eq : w = τC + (-τC * Real.log β) / (τC - τD) := by dsimp [w]; ring
  refine ⟨?_, ?_⟩
  · rw [← mul_eq_zero_iff_left hτC_pos.ne', mul_stagHuntFun_one_eq_exp_mul hβ.1,
      mul_eq_zero_iff_left (Real.exp_ne_zero (-w)), sub_eq_zero,
      ← Real.lambertW_eq_iff hy_ge hw_ge, hrew2,
      show (W = w ↔ W - τC = (-τC * Real.log β) / (τC - τD)) by
        rw [hw_eq]; constructor <;> intro h <;> linarith,
      eq_div_iff hΔ.ne', mul_comm (W - τC), ← eq_div_iff hW_den.ne']
    constructor <;> intro h <;> linarith
  · rw [← mul_pos_iff_of_pos_left hτC_pos, mul_stagHuntFun_one_eq_exp_mul hβ.1,
      mul_pos_iff_of_pos_left (Real.exp_pos (-w)), sub_pos,
      ← not_le, ← Real.le_lambertW_iff hy_ge hw_ge, not_le, hrew2,
      show (W < w ↔ W - τC < (-τC * Real.log β) / (τC - τD)) by
        rw [hw_eq]; constructor <;> intro h <;> linarith,
      lt_div_iff₀ hΔ, mul_comm (W - τC), ← lt_div_iff₀ hW_den]
    constructor <;> intro h <;> linarith

/-- For $\beta \in (0, 1)$, $1 < a \beta$, $\tau_C > \tau_{A,0}^*$, and $\tau_D < \tau_C$,
$F(1) = 0 \iff \tau_D = \mathrm{stagHuntBoundaryCurve}\;a\;\beta\;\tau_C$. -/
theorem stagHuntFun_one_eq_zero_iff_eq_stagHuntBoundaryCurve
    {a β τC τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτC : stagHuntCritTauC0 a β < τC) (hτ : τD < τC) :
    stagHuntFun a β τC τD 1 = 0 ↔ τD = stagHuntBoundaryCurve a β τC :=
  (stagHuntFun_one_boundary_aux hβ hab hτC hτ).1

/-- For $\beta \in (0, 1)$, $1 < a \beta$, $\tau_C > \tau_{A,0}^*$, and $\tau_D < \tau_C$,
$F(1) > 0 \iff \tau_D > \mathrm{stagHuntBoundaryCurve}\;a\;\beta\;\tau_C$. -/
theorem stagHuntFun_one_pos_iff_stagHuntBoundaryCurve_lt
    {a β τC τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτC : stagHuntCritTauC0 a β < τC) (hτ : τD < τC) :
    0 < stagHuntFun a β τC τD 1 ↔ stagHuntBoundaryCurve a β τC < τD :=
  (stagHuntFun_one_boundary_aux hβ hab hτC hτ).2

/-- Above $\tau_D^*(\tau_C)$ there exists an interior stationary state in $(0, 1)$, and on or
below it there is none. -/
theorem exists_stagHuntFun_eq_zero_Ioo_iff_stagHuntBoundaryCurve_lt
    {a β τC τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτC : stagHuntCritTauC0 a β < τC) (hτD : 0 ≤ τD) (hτ : τD < τC) :
    (∃ x ∈ Ioo 0 1, stagHuntFun a β τC τD x = 0) ↔ stagHuntBoundaryCurve a β τC < τD := by
  have ha : 0 < a := zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)
  rw [exists_stagHuntFun_eq_zero_Ioo_iff_of_lt ha hβ.1 hτD hτ,
    stagHuntFun_one_pos_iff_stagHuntBoundaryCurve_lt hβ hab hτC hτ]

/-- Unique-root form of `exists_stagHuntFun_eq_zero_Ioo_iff_stagHuntBoundaryCurve_lt`. -/
theorem existsUnique_stagHuntFun_eq_zero_Ioo_iff_stagHuntBoundaryCurve_lt
    {a β τC τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτC : stagHuntCritTauC0 a β < τC) (hτD : 0 ≤ τD) (hτ : τD < τC) :
    (∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β τC τD x = 0) ↔ stagHuntBoundaryCurve a β τC < τD := by
  have ha : 0 < a := zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)
  rw [existsUnique_stagHuntFun_eq_zero_Ioo_iff_of_lt ha hβ.1 hτD hτ,
    stagHuntFun_one_pos_iff_stagHuntBoundaryCurve_lt hβ hab hτC hτ]

/-- For $\beta \in (0, 1)$, $1 < a \beta$, and $0 \le \tau_D < \tau_C < \tau_{A,0}^*$,
$F(1) > 0$. -/
theorem stagHuntFun_one_pos_of_lt_critTauC0
    {a β τC τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτD : 0 ≤ τD) (hτ : τD < τC) (hτC : τC < stagHuntCritTauC0 a β) :
    0 < stagHuntFun a β τC τD 1 := by
  have hτC_pos : 0 < τC := hτD.trans_lt hτ
  have hΔ : 0 < τC - τD := sub_pos.mpr hτ
  have hlog : Real.log β < 0 := Real.log_neg hβ.1 hβ.2
  set w := τC - τC * Real.log β / (τC - τD)
  have hw_ge : τC - Real.log β ≤ w := by
    have hdiff : w - (τC - Real.log β) = (-Real.log β) * (τD / (τC - τD)) := by
      dsimp [w]; field_simp [hΔ.ne']; ring
    linarith [mul_nonneg (neg_nonneg.mpr hlog.le) (div_nonneg hτD hΔ.le)]
  have hmul1 : a * τC * Real.exp τC < (τC - Real.log β) * Real.exp (τC - Real.log β) := by
    have hdiff := mul_exp_sub_mul_exp_eq (τC := τC) hβ.1 hab
    have hpos : 0 < (Real.exp τC / β) * ((a * β - 1) * (stagHuntCritTauC0 a β - τC)) :=
      mul_pos (div_pos (Real.exp_pos τC) hβ.1) (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hτC))
    linarith
  have hmul2 : (τC - Real.log β) * Real.exp (τC - Real.log β) ≤ w * Real.exp w :=
    mul_le_mul hw_ge (Real.exp_le_exp.mpr hw_ge) (Real.exp_pos _).le (by linarith)
  rw [← mul_pos_iff_of_pos_left hτC_pos, mul_stagHuntFun_one_eq_exp_mul hβ.1]
  exact mul_pos (Real.exp_pos (-w)) (by dsimp [w] at hmul1 hmul2 ⊢; linarith)

/-- For $\beta \in (0, 1)$, $1 < a \beta$, and $0 \le \tau_D < \tau_C < \tau_{A,0}^*$, a unique
interior root in $(0, 1)$ with positive leading eigenvalue always exists. -/
theorem existsUnique_stagHuntFun_eq_zero_Ioo_of_lt_critTauC0
    {a β τC τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτD : 0 ≤ τD) (hτ : τD < τC) (hτC : τC < stagHuntCritTauC0 a β) :
    ∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β τC τD x = 0 ∧
      0 < stagHuntEigenvalue β τC τD x :=
  (existsUnique_stagHuntFun_eq_zero_and_eigenvalue_pos_iff_of_lt
    (zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)) hβ hτD hτ).mpr
    ⟨hab, stagHuntFun_one_pos_of_lt_critTauC0 hβ hab hτD hτ hτC⟩

/-- At $\tau_C = \tau_{A,0}^*$ and $\tau_D = 0$, $F(1) = 0$. -/
theorem stagHuntFun_one_critTauC0_zero {a β : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β) :
    stagHuntFun a β (stagHuntCritTauC0 a β) 0 1 = 0 := by
  have hτ₀ := stagHuntCritTauC0_pos hβ hab
  rw [← mul_eq_zero_iff_left hτ₀.ne', mul_stagHuntFun_one_eq_exp_mul hβ.1, sub_zero,
    mul_div_cancel_left₀ _ hτ₀.ne', mul_exp_sub_mul_exp_eq hβ.1 hab, sub_self, mul_zero,
    mul_zero, mul_zero]

/-- At $\tau_C = \tau_{A,0}^*$ with $0 \le \tau_D < \tau_{A,0}^*$, $F(1) > 0 \iff 0 < \tau_D$. -/
theorem stagHuntFun_one_pos_at_critTauC0_iff
    {a β τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτD : 0 ≤ τD) (hτ : τD < stagHuntCritTauC0 a β) :
    0 < stagHuntFun a β (stagHuntCritTauC0 a β) τD 1 ↔ 0 < τD := by
  rcases eq_or_lt_of_le hτD with rfl | hτD_pos
  · simp [stagHuntFun_one_critTauC0_zero hβ hab]
  · refine ⟨fun _ ↦ hτD_pos, fun _ ↦ ?_⟩
    set τ₀ := stagHuntCritTauC0 a β
    have hτ₀ := stagHuntCritTauC0_pos hβ hab
    have hΔ : 0 < τ₀ - τD := sub_pos.mpr hτ
    have hlog : Real.log β < 0 := Real.log_neg hβ.1 hβ.2
    set w := τ₀ - τ₀ * Real.log β / (τ₀ - τD)
    have hw_lt : τ₀ - Real.log β < w := by
      have hdiff : w - (τ₀ - Real.log β) = (-Real.log β) * (τD / (τ₀ - τD)) := by
        dsimp [w]; field_simp [hΔ.ne']; ring
      linarith [mul_pos (neg_pos.mpr hlog) (div_pos hτD_pos hΔ)]
    have hmul_eq : a * τ₀ * Real.exp τ₀ = (τ₀ - Real.log β) * Real.exp (τ₀ - Real.log β) := by
      have hdiff := mul_exp_sub_mul_exp_eq (τC := τ₀) hβ.1 hab
      simp only [τ₀, sub_self, mul_zero] at hdiff; linarith
    have hmul_lt : (τ₀ - Real.log β) * Real.exp (τ₀ - Real.log β) < w * Real.exp w :=
      (mul_lt_mul_of_pos_right hw_lt (Real.exp_pos _)).trans
        (mul_lt_mul_of_pos_left (Real.exp_strictMono hw_lt) (by linarith))
    rw [← mul_pos_iff_of_pos_left hτ₀, mul_stagHuntFun_one_eq_exp_mul hβ.1]
    exact mul_pos (Real.exp_pos (-w)) (by dsimp [w] at hmul_lt ⊢; linarith)

/-- At $\tau_C = \tau_{A,0}^*$ with $0 \le \tau_D < \tau_{A,0}^*$, a unique interior root in
$(0, 1)$ exists if and only if $\tau_D > 0$. -/
theorem existsUnique_stagHuntFun_eq_zero_Ioo_at_critTauC0_iff
    {a β τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτD : 0 ≤ τD) (hτ : τD < stagHuntCritTauC0 a β) :
    (∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β (stagHuntCritTauC0 a β) τD x = 0) ↔ 0 < τD := by
  have ha : 0 < a := zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)
  rw [existsUnique_stagHuntFun_eq_zero_Ioo_iff_of_lt ha hβ.1 hτD hτ,
    stagHuntFun_one_pos_at_critTauC0_iff hβ hab hτD hτ]

/-- Complete characterization across the off-diagonal delay quadrant $\tau_C, \tau_D \ge 0$,
$\tau_C \neq \tau_D$ for $\beta \in (0, 1)$ and $1 < a \beta$: a unique interior root in $(0, 1)$
exists if and only if $\tau_C < \tau_D$ or
$\tau_D > \mathrm{stagHuntBoundaryCurve}\;a\;\beta\;\tau_C$. -/
theorem existsUnique_stagHuntFun_eq_zero_Ioo_fullPlane_iff
    {a β τC τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hne : τC ≠ τD) :
    (∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β τC τD x = 0) ↔
      τC < τD ∨ stagHuntBoundaryCurve a β τC < τD := by
  have ha1 : 1 ≤ a := (one_lt_a_of_one_lt_mul_beta hβ hab).le
  have ha : 0 < a := zero_lt_one.trans_le ha1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦
      existsUnique_stagHuntFun_eq_zero_Ioo_of_lt_one_le ha1 hβ hτC hlt⟩
  · have hnot : ¬(τC < τD) := not_lt_of_gt hgt
    rcases lt_trichotomy τC (stagHuntCritTauC0 a β) with h1 | rfl | h3
    · have hbd := (stagHuntBoundaryCurve_neg_of_lt hβ hab (hτD.trans_lt hgt) h1).trans_le hτD
      exact ⟨fun _ ↦ Or.inr hbd, fun _ ↦
        (existsUnique_stagHuntFun_eq_zero_Ioo_iff_of_lt ha hβ.1 hτD hgt).mpr
          (stagHuntFun_one_pos_of_lt_critTauC0 hβ hab hτD hgt h1)⟩
    · rw [stagHuntBoundaryCurve_stagHuntCritTauC0 hβ hab,
        existsUnique_stagHuntFun_eq_zero_Ioo_at_critTauC0_iff hβ hab hτD hgt]
      exact ⟨Or.inr, fun h ↦ h.elim (fun hbad ↦ absurd hbad hnot) id⟩
    · rw [existsUnique_stagHuntFun_eq_zero_Ioo_iff_stagHuntBoundaryCurve_lt hβ hab h3 hτD hgt]
      exact ⟨Or.inr, fun h ↦ h.elim (fun hbad ↦ absurd hbad hnot) id⟩

/-- Complete characterization across the off-diagonal delay quadrant $\tau_C, \tau_D \ge 0$,
$\tau_C \neq \tau_D$ for $\beta \in (0, 1)$ and $1 < a \beta$, including positivity of the
leading eigenvalue $\bar\lambda > 0$. -/
theorem existsUnique_stagHuntFun_eq_zero_and_eigenvalue_pos_fullPlane_iff
    {a β τC τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hne : τC ≠ τD) :
    (∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β τC τD x = 0 ∧
      0 < stagHuntEigenvalue β τC τD x) ↔
      τC < τD ∨ stagHuntBoundaryCurve a β τC < τD := by
  have ha : 0 < a := zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)
  rw [← existsUnique_stagHuntFun_eq_zero_Ioo_fullPlane_iff hβ hab hτC hτD hne]
  refine ⟨fun ⟨x, ⟨hx, hFx, _⟩, _⟩ ↦ ?_, fun ⟨x, ⟨hx, hFx⟩, _⟩ ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact existsUnique_stagHuntFun_eq_zero_Ioo_of_lt_one_le
        (one_lt_a_of_one_lt_mul_beta hβ hab).le hβ hτC hlt
    · exact ⟨x, ⟨hx, hFx⟩, fun y ⟨hy, hFy⟩ ↦
        (strictMonoOn_stagHuntFun ha hβ.1 hτD hgt).injOn hy.1 hx.1 (hFy.trans hFx.symm)⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact existsUnique_stagHuntFun_eq_zero_and_eigenvalue_pos_Ioo_of_lt hβ hab hτC hlt
    · exact (existsUnique_stagHuntFun_eq_zero_and_eigenvalue_pos_iff_of_lt ha hβ hτD hgt).mpr
        ⟨hab, (exists_stagHuntFun_eq_zero_Ioo_iff_of_lt ha hβ.1 hτD hgt).mp ⟨x, hx, hFx⟩⟩

/-! ### 2. Slope of the boundary curve and asymptotics -/

/-- Derivative of $y(t) = a t e^t$: $y'(t) = a (1 + t) e^t$. -/
theorem hasDerivAt_stagHuntAuxY (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s * Real.exp s) (a * (1 + t) * Real.exp t) t :=
  (((hasDerivAt_id t).const_mul a).mul (Real.hasDerivAt_exp t)).congr_deriv (by rw [id_eq]; ring)

/-- For $a \neq 1$ and $t \neq -1$, $a(1 + t)e^t \neq (1 + t)e^t$. -/
theorem stagHuntAuxY_deriv_ne_printed {a t : ℝ} (ha : a ≠ 1) (ht : t ≠ -1) :
    a * (1 + t) * Real.exp t ≠ (1 + t) * Real.exp t := fun h ↦
  ha (mul_right_cancel₀ (mul_ne_zero (show 1 + t ≠ 0 from fun h0 ↦ ht (by linarith))
    (Real.exp_ne_zero t)) (by linarith))

/-- Exact identity $1 + \tau_{A,0}^* = \frac{a \beta - 1 - \ln \beta}{a \beta - 1}$ when
$a \beta \neq 1$. -/
theorem one_add_stagHuntCritTauC0 {a β : ℝ} (hab : a * β ≠ 1) :
    1 + stagHuntCritTauC0 a β = (a * β - 1 - Real.log β) / (a * β - 1) := by
  rw [stagHuntCritTauC0_def]; field_simp [sub_ne_zero.mpr hab]; ring

/-- For $a \neq 1$ and $\beta \neq 0$, $a \beta - 1 - \ln \beta \neq \beta - 1 - \ln \beta$. -/
theorem mul_sub_sub_log_ne_printed {a β : ℝ} (ha : a ≠ 1) (hβ : β ≠ 0) :
    a * β - 1 - Real.log β ≠ β - 1 - Real.log β := fun h ↦
  ha (mul_right_cancel₀ hβ (by linarith : a * β = 1 * β))

/-- Derivative of the boundary curve $\tau_D^*(\tau_C^*)$ at $\tau_{A,0}^*$:
$g'(\tau_{A,0}^*) = \frac{a \beta - 1}{a \beta - 1 - a \beta \ln \beta}$. -/
theorem hasDerivAt_stagHuntBoundaryCurve_stagHuntCritTauC0
    {a β : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β) :
    HasDerivAt (stagHuntBoundaryCurve a β)
      ((a * β - 1) / (a * β - 1 - a * β * Real.log β)) (stagHuntCritTauC0 a β) := by
  have ha : 0 < a := zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)
  set τ₀ := stagHuntCritTauC0 a β
  have hτ₀ : 0 < τ₀ := stagHuntCritTauC0_pos hβ hab
  have hlog : Real.log β < 0 := Real.log_neg hβ.1 hβ.2
  have hhab : 0 < a * β - 1 := sub_pos.mpr hab
  have hy_pos : 0 < a * τ₀ * Real.exp τ₀ := mul_pos (mul_pos ha hτ₀) (Real.exp_pos τ₀)
  have hW_eq : Real.lambertW (a * τ₀ * Real.exp τ₀) = τ₀ - Real.log β :=
    lambertW_stagHuntCritTauC0 hβ hab
  have hW1_pos : 0 < 1 + τ₀ - Real.log β := by linarith
  have hW_deriv : HasDerivAt (fun t : ℝ ↦ Real.lambertW (a * t * Real.exp t))
      ((τ₀ - Real.log β) * (1 + τ₀) / (τ₀ * (1 + τ₀ - Real.log β))) τ₀ := by
    refine ((Real.hasDerivAt_lambertW_of_ne_zero ((neg_lt_zero.mpr (Real.exp_pos (-1))).trans
      hy_pos) hy_pos.ne').comp τ₀ (hasDerivAt_stagHuntAuxY a τ₀)).congr_deriv ?_
    rw [hW_eq, show 1 + (τ₀ - Real.log β) = 1 + τ₀ - Real.log β by ring]
    field_simp [ha.ne', hτ₀.ne', Real.exp_ne_zero τ₀, hW1_pos.ne']
  have hsub_deriv : HasDerivAt (fun t : ℝ ↦ Real.lambertW (a * t * Real.exp t) - t)
      (-Real.log β / (τ₀ * (1 + τ₀ - Real.log β))) τ₀ := by
    refine (hW_deriv.sub (hasDerivAt_id τ₀)).congr_deriv ?_
    field_simp [hτ₀.ne', hW1_pos.ne']; ring
  have hsub_at : Real.lambertW (a * τ₀ * Real.exp τ₀) - τ₀ = -Real.log β := by rw [hW_eq]; ring
  have hquot_deriv :
      HasDerivAt (fun t : ℝ ↦ 1 + Real.log β / (Real.lambertW (a * t * Real.exp t) - t))
        (1 / (τ₀ * (1 + τ₀ - Real.log β))) τ₀ := by
    refine ((hasDerivAt_const τ₀ (1 : ℝ)).add ((hasDerivAt_const τ₀ (Real.log β)).div
      hsub_deriv (by linarith [hsub_at, hlog]))).congr_deriv ?_
    rw [hsub_at]; field_simp [hlog.ne, hτ₀.ne', hW1_pos.ne']; ring
  refine ((hasDerivAt_id τ₀).mul hquot_deriv).congr_deriv ?_
  rw [id_eq, show 1 + Real.log β / (Real.lambertW (a * τ₀ * Real.exp τ₀) - τ₀) = 0 by
    rw [hsub_at, div_neg, div_self hlog.ne, add_neg_cancel], one_mul, zero_add]
  have hden2 : 0 < a * β - 1 - a * β * Real.log β := by
    linarith [mul_neg_of_pos_of_neg (zero_lt_one.trans hab) hlog]
  dsimp [τ₀] at hτ₀ hW1_pos ⊢; rw [stagHuntCritTauC0_def] at hτ₀ hW1_pos ⊢
  field_simp [hhab.ne', hden2.ne', hlog.ne]; ring

/-- Derivative value form of `hasDerivAt_stagHuntBoundaryCurve_stagHuntCritTauC0`. -/
theorem deriv_stagHuntBoundaryCurve_stagHuntCritTauC0
    {a β : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β) :
    deriv (stagHuntBoundaryCurve a β) (stagHuntCritTauC0 a β) =
      (a * β - 1) / (a * β - 1 - a * β * Real.log β) :=
  (hasDerivAt_stagHuntBoundaryCurve_stagHuntCritTauC0 hβ hab).deriv

/-- Asymptotic slope of the boundary curve $\tau_D^*(\tau_C^*)$ as $\tau_C^* \to +\infty$:
$\lim_{\tau_C^* \to +\infty} \frac{\tau_D^*(\tau_C^*)}{\tau_C^*} =
1 + \frac{\ln \beta}{\ln a}$. -/
theorem tendsto_stagHuntBoundaryCurve_div_atTop
    {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (β : ℝ) :
    Tendsto (fun τC : ℝ ↦ stagHuntBoundaryCurve a β τC / τC)
      atTop (𝓝 (1 + Real.log β / Real.log a)) := by
  have hlim : Tendsto
      (fun τC : ℝ ↦ 1 + Real.log β / (Real.lambertW (a * τC * Real.exp τC) - τC))
      atTop (𝓝 (1 + Real.log β / Real.log a)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div (tendsto_lambertW_mul_exp_sub_atTop ha)
      (Real.log_ne_zero_of_pos_of_ne_one ha ha1))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τC hτC
  rw [stagHuntBoundaryCurve_def]; exact (mul_div_cancel_left₀ _ hτC.ne').symm

/-! ### 3. Delay-monotonicity of the interior stationary frequency and shrinking basins -/

/-- Critical eigenvalue $\lambda(\tau_D) = \frac{W_0(a \beta \tau_D e^{\tau_D})}{\tau_D} - 1$
(with $\lambda(0) = a \beta - 1$), satisfying $(\lambda(\tau_D) + 1) e^{\lambda(\tau_D) \tau_D}
= a \beta$ and $\bar x(\tau_C, \tau_D) = \beta e^{\lambda(\tau_D) (\tau_C - \tau_D)}$. -/
def stagHuntCritEigenvalue (a β τD : ℝ) : ℝ :=
  if τD = 0 then a * β - 1 else Real.lambertW (a * β * τD * Real.exp τD) / τD - 1

/-- Definitional unfolding of `stagHuntCritEigenvalue`. -/
theorem stagHuntCritEigenvalue_def (a β τD : ℝ) :
    stagHuntCritEigenvalue a β τD =
      if τD = 0 then a * β - 1 else Real.lambertW (a * β * τD * Real.exp τD) / τD - 1 := by rfl

/-- At $\tau_D = 0$, `stagHuntCritEigenvalue a β 0 = a * β - 1`. -/
@[simp, grind =]
theorem stagHuntCritEigenvalue_zero (a β : ℝ) :
    stagHuntCritEigenvalue a β 0 = a * β - 1 := by
  rw [stagHuntCritEigenvalue_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- For $\tau_D \neq 0$, `stagHuntCritEigenvalue` equals
$W_0(a \beta \tau_D e^{\tau_D}) / \tau_D - 1$. -/
@[simp]
theorem stagHuntCritEigenvalue_of_ne_zero {a β τD : ℝ} (hτD : τD ≠ 0) :
    stagHuntCritEigenvalue a β τD = Real.lambertW (a * β * τD * Real.exp τD) / τD - 1 := by
  rw [stagHuntCritEigenvalue_def, ite_eq_right_iff.mpr fun h ↦ absurd h hτD]

/-- For $1 < a \beta$ and $\tau_D \ge 0$, `stagHuntCritEigenvalue a β τD > 0`. -/
theorem stagHuntCritEigenvalue_pos
    {a β τD : ℝ} (hab : 1 < a * β) (hτD : 0 ≤ τD) :
    0 < stagHuntCritEigenvalue a β τD := by
  rcases eq_or_lt_of_le hτD with rfl | hτD_pos
  · rw [stagHuntCritEigenvalue_zero]; linarith
  · rw [stagHuntCritEigenvalue_of_ne_zero hτD_pos.ne']
    have htexp : 0 < τD * Real.exp τD := mul_pos hτD_pos (Real.exp_pos τD)
    have hlt : τD * Real.exp τD < a * β * τD * Real.exp τD := by
      simpa [mul_assoc] using mul_lt_mul_of_pos_right hab htexp
    have harg1 : -Real.exp (-1) ≤ τD * Real.exp τD := by linarith [Real.exp_pos (-1)]
    have hW := Real.lambertW_strictMonoOn harg1 (harg1.trans hlt.le) hlt
    rw [Real.lambertW_mul_exp_self (by linarith)] at hW
    rwa [sub_pos, one_lt_div hτD_pos]

/-- Characteristic identity $(\lambda(\tau_D) + 1) e^{\lambda(\tau_D) \tau_D} = a \beta$ for
$a \beta \ge 0$ and $\tau_D \ge 0$. -/
theorem stagHuntCritEigenvalue_mul_exp
    {a β τD : ℝ} (hab : 0 ≤ a * β) (hτD : 0 ≤ τD) :
    (stagHuntCritEigenvalue a β τD + 1) *
      Real.exp (stagHuntCritEigenvalue a β τD * τD) = a * β := by
  rcases eq_or_lt_of_le hτD with rfl | hτD_pos
  · simp
  · rw [stagHuntCritEigenvalue_of_ne_zero hτD_pos.ne']
    set W := Real.lambertW (a * β * τD * Real.exp τD)
    have hy : -Real.exp (-1) ≤ a * β * τD * Real.exp τD := by
      linarith [Real.exp_pos (-1), mul_nonneg (mul_nonneg hab hτD_pos.le) (Real.exp_pos τD).le]
    have hW := Real.lambertW_mul_exp hy
    have hexp_sub : Real.exp ((W / τD - 1) * τD) = Real.exp W / Real.exp τD := by
      rw [← Real.exp_sub]; congr 1; field_simp [hτD_pos.ne']
    rw [show W / τD - 1 + 1 = W / τD by ring, hexp_sub,
      show (W / τD) * (Real.exp W / Real.exp τD) = (W * Real.exp W) / (τD * Real.exp τD) by ring,
      hW, show a * β * τD * Real.exp τD = a * β * (τD * Real.exp τD) by ring,
      mul_div_cancel_right₀ _ (mul_pos hτD_pos (Real.exp_pos τD)).ne']

/-- For $1 < a \beta$, `stagHuntCritEigenvalue a β` is strictly decreasing on $[0, \infty)$. -/
theorem stagHuntCritEigenvalue_strictAnti
    {a β τD₁ τD₂ : ℝ} (hab : 1 < a * β) (hτD₁ : 0 ≤ τD₁) (hτ : τD₁ < τD₂) :
    stagHuntCritEigenvalue a β τD₂ < stagHuntCritEigenvalue a β τD₁ := by
  have hτD₂ : 0 ≤ τD₂ := hτD₁.trans hτ.le
  have hlam₁ : 0 < stagHuntCritEigenvalue a β τD₁ := stagHuntCritEigenvalue_pos hab hτD₁
  have hlam₂ : 0 < stagHuntCritEigenvalue a β τD₂ := stagHuntCritEigenvalue_pos hab hτD₂
  have hab0 : 0 ≤ a * β := (zero_lt_one.trans hab).le
  have heq₁ := stagHuntCritEigenvalue_mul_exp hab0 hτD₁
  have heq₂ := stagHuntCritEigenvalue_mul_exp hab0 hτD₂
  by_contra! hle
  have hexp_arg : stagHuntCritEigenvalue a β τD₁ * τD₁ <
      stagHuntCritEigenvalue a β τD₂ * τD₂ :=
    (mul_le_mul_of_nonneg_right hle hτD₁).trans_lt (mul_lt_mul_of_pos_left hτ hlam₂)
  have h1 : (stagHuntCritEigenvalue a β τD₁ + 1) *
        Real.exp (stagHuntCritEigenvalue a β τD₁ * τD₁) ≤
      (stagHuntCritEigenvalue a β τD₂ + 1) *
        Real.exp (stagHuntCritEigenvalue a β τD₁ * τD₁) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have h2 : (stagHuntCritEigenvalue a β τD₂ + 1) *
        Real.exp (stagHuntCritEigenvalue a β τD₁ * τD₁) <
      (stagHuntCritEigenvalue a β τD₂ + 1) *
        Real.exp (stagHuntCritEigenvalue a β τD₂ * τD₂) :=
    mul_lt_mul_of_pos_left (Real.exp_strictMono hexp_arg) (by linarith)
  linarith

/-- Evaluation `stagHuntFun a β τC τD (β * exp (λ(τD) * (τC - τD))) = 0` for $a > 0$,
$\beta > 0$, $\tau_D \ge 0$, and $\tau_C \neq \tau_D$. -/
theorem stagHuntFun_beta_mul_exp_critEigenvalue
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτD : 0 ≤ τD) (hτ : τC ≠ τD) :
    stagHuntFun a β τC τD (β * Real.exp (stagHuntCritEigenvalue a β τD * (τC - τD))) = 0 := by
  set lam := stagHuntCritEigenvalue a β τD
  set α := stagHuntAlpha τC τD
  have hΔ : τC - τD ≠ 0 := sub_ne_zero.mpr hτ
  have hlog_div : (1 / (τC - τD)) *
      Real.log (β * Real.exp (lam * (τC - τD)) / β) = lam := by
    rw [mul_div_cancel_left₀ _ hβ.ne', Real.log_exp]; field_simp [hΔ]
  have hrpow : (β * Real.exp (lam * (τC - τD))) ^ (1 - α) =
      β ^ (1 - α) * Real.exp (-(lam * τD)) := by
    rw [Real.mul_rpow hβ.le (Real.exp_pos _).le, Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp]
    congr 2
    rw [show α = stagHuntAlpha τC τD by rfl, one_sub_stagHuntAlpha hτ]
    field_simp [hΔ]
  have hβ_pow : β ^ α * β ^ (1 - α) = β := by
    rw [← Real.rpow_add hβ, add_sub_cancel, Real.rpow_one]
  have heq : a * β * Real.exp (-(lam * τD)) = lam + 1 := by
    have hmul := stagHuntCritEigenvalue_mul_exp (mul_pos ha hβ).le hτD
    have hexp_inv : Real.exp (-(lam * τD)) = (Real.exp (lam * τD))⁻¹ := Real.exp_neg (lam * τD)
    rw [← hmul, mul_assoc, hexp_inv, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]
  rw [stagHuntFun_def, hlog_div, ← show α = stagHuntAlpha τC τD by rfl, hrpow,
    show a * β ^ α * (β ^ (1 - α) * Real.exp (-(lam * τD))) =
      a * (β ^ α * β ^ (1 - α)) * Real.exp (-(lam * τD)) by ring,
    hβ_pow, heq]
  ring

/-- Exponential representation of the Lambert $W$ stationary frequency (Eq. (17)): for $a > 0$,
$\beta > 0$, $\tau_D > 0$, and $\tau_C \neq \tau_D$,
`stagHuntStationaryFreq a β τC τD = β * exp (λ(τD) * (τC - τD))`. -/
theorem stagHuntStationaryFreq_eq_beta_mul_exp
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτD : 0 < τD) (hτ : τC ≠ τD) :
    stagHuntStationaryFreq a β τC τD =
      β * Real.exp (stagHuntCritEigenvalue a β τD * (τC - τD)) := by
  have hxpos : 0 < β * Real.exp (stagHuntCritEigenvalue a β τD * (τC - τD)) :=
    mul_pos hβ (Real.exp_pos _)
  exact ((stagHuntFun_eq_zero_iff_eq_stagHuntStationaryFreq ha hβ hτD hτ hxpos).mp
    (stagHuntFun_beta_mul_exp_critEigenvalue ha hβ hτD.le hτ)).symm

/-- General zero characterization covering $\tau_D = 0$ as well as $\tau_D > 0$: for $a > 0$,
$\beta > 0$, $\tau_C \ge 0$, $\tau_D \ge 0$, $\tau_C \neq \tau_D$, and $x > 0$,
`stagHuntFun a β τC τD x = 0 ↔ x = β * exp (λ(τD) * (τC - τD))`. -/
theorem stagHuntFun_eq_zero_iff_eq_beta_mul_exp
    {a β τC τD x : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD)
    (hτ : τC ≠ τD) (hx : 0 < x) :
    stagHuntFun a β τC τD x = 0 ↔
      x = β * Real.exp (stagHuntCritEigenvalue a β τD * (τC - τD)) := by
  set x₀ := β * Real.exp (stagHuntCritEigenvalue a β τD * (τC - τD))
  have hx₀ : 0 < x₀ := mul_pos hβ (Real.exp_pos _)
  have hF0 : stagHuntFun a β τC τD x₀ = 0 :=
    stagHuntFun_beta_mul_exp_critEigenvalue ha hβ hτD hτ
  refine ⟨fun hFx ↦ ?_, fun h ↦ h ▸ hF0⟩
  rcases lt_or_gt_of_ne hτ with hlt | hgt
  · exact (strictAntiOn_stagHuntFun ha hβ hτC hlt).injOn hx hx₀ (hFx.trans hF0.symm)
  · exact (strictMonoOn_stagHuntFun ha hβ hτD hgt).injOn hx hx₀ (hFx.trans hF0.symm)

private lemma interiorRoot_eq_beta_mul_exp
    {a β τC τD x : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hx : 0 < x)
    (hstat : (τC = τD ∧ x = β) ∨ (τC ≠ τD ∧ stagHuntFun a β τC τD x = 0)) :
    x = β * Real.exp (stagHuntCritEigenvalue a β τD * (τC - τD)) := by
  rcases hstat with ⟨rfl, rfl⟩ | ⟨hne, hF⟩
  · simp
  · exact (stagHuntFun_eq_zero_iff_eq_beta_mul_exp ha hβ hτC hτD hne hx).mp hF

private lemma beta_mul_exp_critEigenvalue_strictAnti_in_tauD
    {a β τC τD₁ τD₂ : ℝ} (hβ : 0 < β) (hab : 1 < a * β) (hτC : 0 ≤ τC)
    (hτD₁ : 0 ≤ τD₁) (hτ : τD₁ < τD₂) :
    β * Real.exp (stagHuntCritEigenvalue a β τD₂ * (τC - τD₂)) <
      β * Real.exp (stagHuntCritEigenvalue a β τD₁ * (τC - τD₁)) := by
  have hτD₂ : 0 ≤ τD₂ := hτD₁.trans hτ.le
  set lam₁ := stagHuntCritEigenvalue a β τD₁
  set lam₂ := stagHuntCritEigenvalue a β τD₂
  have hlam₁ : 0 < lam₁ := stagHuntCritEigenvalue_pos hab hτD₁
  have hlam₂ : 0 < lam₂ := stagHuntCritEigenvalue_pos hab hτD₂
  have hlam_lt : lam₂ < lam₁ := stagHuntCritEigenvalue_strictAnti hab hτD₁ hτ
  have hab0 : 0 ≤ a * β := (zero_lt_one.trans hab).le
  have hlog₁ : Real.log (lam₁ + 1) + lam₁ * τD₁ = Real.log (a * β) := by
    have hmul := stagHuntCritEigenvalue_mul_exp hab0 hτD₁
    rw [← hmul, Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp]
  have hlog₂ : Real.log (lam₂ + 1) + lam₂ * τD₂ = Real.log (a * β) := by
    have hmul := stagHuntCritEigenvalue_mul_exp hab0 hτD₂
    rw [← hmul, Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp]
  have hexp_lt : lam₂ * (τC - τD₂) < lam₁ * (τC - τD₁) := by
    have hterm1 : lam₂ * τC ≤ lam₁ * τC := mul_le_mul_of_nonneg_right hlam_lt.le hτC
    have hterm2 : Real.log (lam₂ + 1) < Real.log (lam₁ + 1) :=
      Real.log_lt_log (by linarith) (by linarith)
    linarith
  exact mul_lt_mul_of_pos_left (Real.exp_strictMono hexp_lt) hβ

/-- Strict monotonicity of the interior stationary frequency $\bar x$ in $\tau_C$ (for fixed
$\tau_D \ge 0$): as $\tau_C$ increases, $\bar x$ strictly increases and $C$'s basin length
$1 - \bar x$ strictly decreases. -/
theorem stagHunt_interiorRoot_strictMono_in_tauC
    {a β τD τC₁ τC₂ x₁ x₂ : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτD : 0 ≤ τD) (hτC₁ : 0 ≤ τC₁) (hτ : τC₁ < τC₂)
    (hx₁ : x₁ ∈ Ioo 0 1) (hx₂ : x₂ ∈ Ioo 0 1)
    (h₁ : (τC₁ = τD ∧ x₁ = β) ∨ (τC₁ ≠ τD ∧ stagHuntFun a β τC₁ τD x₁ = 0))
    (h₂ : (τC₂ = τD ∧ x₂ = β) ∨ (τC₂ ≠ τD ∧ stagHuntFun a β τC₂ τD x₂ = 0)) :
    x₁ < x₂ ∧ 1 - x₂ < 1 - x₁ := by
  have ha : 0 < a := zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)
  have hx₁_eq := interiorRoot_eq_beta_mul_exp ha hβ.1 hτC₁ hτD hx₁.1 h₁
  have hx₂_eq := interiorRoot_eq_beta_mul_exp ha hβ.1 (hτC₁.trans hτ.le) hτD hx₂.1 h₂
  have hlam : 0 < stagHuntCritEigenvalue a β τD := stagHuntCritEigenvalue_pos hab hτD
  have hlt : x₁ < x₂ := by
    rw [hx₁_eq, hx₂_eq]
    exact mul_lt_mul_of_pos_left
      (Real.exp_strictMono (mul_lt_mul_of_pos_left (by linarith) hlam)) hβ.1
  exact ⟨hlt, by linarith⟩

/-- Direct monotonicity of `stagHuntStationaryFreq a β · τD` in $\tau_C$ for fixed
$\tau_D > 0$. -/
theorem stagHuntStationaryFreq_strictMono_in_tauC
    {a β τD τC₁ τC₂ : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτD : 0 < τD) (hτC₁ : τC₁ ≠ τD) (hτC₂ : τC₂ ≠ τD) (hτ : τC₁ < τC₂) :
    stagHuntStationaryFreq a β τC₁ τD < stagHuntStationaryFreq a β τC₂ τD := by
  have ha : 0 < a := zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)
  rw [stagHuntStationaryFreq_eq_beta_mul_exp ha hβ.1 hτD hτC₁,
    stagHuntStationaryFreq_eq_beta_mul_exp ha hβ.1 hτD hτC₂]
  have hlam : 0 < stagHuntCritEigenvalue a β τD := stagHuntCritEigenvalue_pos hab hτD.le
  exact mul_lt_mul_of_pos_left
    (Real.exp_strictMono (mul_lt_mul_of_pos_left (by linarith) hlam)) hβ.1

/-- Strict anti-monotonicity of the interior stationary frequency $\bar x$ in $\tau_D$ (for fixed
$\tau_C \ge 0$): as $\tau_D$ increases, $\bar x$ (and hence $D$'s basin $(0, \bar x)$) strictly
decreases. -/
theorem stagHunt_interiorRoot_strictAnti_in_tauD
    {a β τC τD₁ τD₂ x₁ x₂ : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτC : 0 ≤ τC) (hτD₁ : 0 ≤ τD₁) (hτ : τD₁ < τD₂)
    (hx₁ : x₁ ∈ Ioo 0 1) (hx₂ : x₂ ∈ Ioo 0 1)
    (h₁ : (τC = τD₁ ∧ x₁ = β) ∨ (τC ≠ τD₁ ∧ stagHuntFun a β τC τD₁ x₁ = 0))
    (h₂ : (τC = τD₂ ∧ x₂ = β) ∨ (τC ≠ τD₂ ∧ stagHuntFun a β τC τD₂ x₂ = 0)) :
    x₂ < x₁ := by
  have ha : 0 < a := zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)
  rw [interiorRoot_eq_beta_mul_exp ha hβ.1 hτC hτD₁ hx₁.1 h₁,
    interiorRoot_eq_beta_mul_exp ha hβ.1 hτC (hτD₁.trans hτ.le) hx₂.1 h₂]
  exact beta_mul_exp_critEigenvalue_strictAnti_in_tauD hβ.1 hab hτC hτD₁ hτ

/-- Direct anti-monotonicity of `stagHuntStationaryFreq a β τC ·` in $\tau_D$ for fixed
$\tau_C \ge 0$. -/
theorem stagHuntStationaryFreq_strictAnti_in_tauD
    {a β τC τD₁ τD₂ : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτC : 0 ≤ τC) (hτD₁ : 0 < τD₁) (hτ : τD₁ < τD₂)
    (hne₁ : τC ≠ τD₁) (hne₂ : τC ≠ τD₂) :
    stagHuntStationaryFreq a β τC τD₂ < stagHuntStationaryFreq a β τC τD₁ := by
  have ha : 0 < a := zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)
  rw [stagHuntStationaryFreq_eq_beta_mul_exp ha hβ.1 hτD₁ hne₁,
    stagHuntStationaryFreq_eq_beta_mul_exp ha hβ.1 (hτD₁.trans hτ) hne₂]
  exact beta_mul_exp_critEigenvalue_strictAnti_in_tauD hβ.1 hab hτC hτD₁.le hτ

/-! ### 4. Figure 1 Panel B: fixed $\tau_D \ge 0$, varying $\tau_C$ -/

/-- Critical upper $\tau_C$-threshold
$\tau_C^*(\tau_D) = \tau_D - \frac{\ln \beta}{\lambda(\tau_D)}$ for fixed $\tau_D \ge 0$, where
$\bar x(\tau_C, \tau_D)$ reaches $1$ (Figure 1 Panel B). -/
def stagHuntCritTauCOfTauD (a β τD : ℝ) : ℝ :=
  τD - Real.log β / stagHuntCritEigenvalue a β τD

/-- Definitional unfolding of `stagHuntCritTauCOfTauD`. -/
theorem stagHuntCritTauCOfTauD_def (a β τD : ℝ) :
    stagHuntCritTauCOfTauD a β τD = τD - Real.log β / stagHuntCritEigenvalue a β τD := by rfl

/-- At $\tau_D = 0$, `stagHuntCritTauCOfTauD` coincides with `stagHuntCritTauC0`. -/
@[simp, grind =]
theorem stagHuntCritTauCOfTauD_zero (a β : ℝ) :
    stagHuntCritTauCOfTauD a β 0 = stagHuntCritTauC0 a β := by
  rw [stagHuntCritTauCOfTauD_def, stagHuntCritEigenvalue_zero, zero_sub, ← neg_div,
    stagHuntCritTauC0_def]

/-- For $\beta \in (0, 1)$, $1 < a \beta$, and $\tau_D \ge 0$,
$\tau_D < \mathrm{stagHuntCritTauCOfTauD}\;a\;\beta\;\tau_D$. -/
theorem tauD_lt_stagHuntCritTauCOfTauD
    {a β τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β) (hτD : 0 ≤ τD) :
    τD < stagHuntCritTauCOfTauD a β τD := by
  rw [stagHuntCritTauCOfTauD_def, lt_sub_iff_add_lt]
  have hdiv : Real.log β / stagHuntCritEigenvalue a β τD < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg hβ.1 hβ.2) (stagHuntCritEigenvalue_pos hab hτD)
  linarith

/-- Fixed-$\tau_D$ existence and uniqueness characterization (Panel B): for $\beta \in (0, 1)$,
$1 < a \beta$, $\tau_D \ge 0$, $\tau_C \ge 0$, and $\tau_C \neq \tau_D$, a unique interior root
of `stagHuntFun a β τC τD` in $(0, 1)$ exists if and only if
$\tau_C < \mathrm{stagHuntCritTauCOfTauD}\;a\;\beta\;\tau_D$. -/
theorem existsUnique_stagHuntFun_eq_zero_Ioo_fixed_tauD_iff
    {a β τC τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτD : 0 ≤ τD) (hτC : 0 ≤ τC) (hne : τC ≠ τD) :
    (∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β τC τD x = 0) ↔
      τC < stagHuntCritTauCOfTauD a β τD := by
  have ha : 0 < a := zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)
  set lam := stagHuntCritEigenvalue a β τD
  have hlam : 0 < lam := stagHuntCritEigenvalue_pos hab hτD
  set x₀ := β * Real.exp (lam * (τC - τD))
  have hx₀_pos : 0 < x₀ := mul_pos hβ.1 (Real.exp_pos _)
  have hx₀_root : stagHuntFun a β τC τD x₀ = 0 :=
    stagHuntFun_beta_mul_exp_critEigenvalue ha hβ.1 hτD hne
  have hroot_lt : (∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β τC τD x = 0) ↔ x₀ < 1 := by
    constructor
    · rintro ⟨x, ⟨hx, hFx⟩, _⟩
      have hx_eq := (stagHuntFun_eq_zero_iff_eq_beta_mul_exp ha hβ.1 hτC hτD hne hx.1).mp hFx
      rw [← show x = x₀ from hx_eq]
      exact hx.2
    · intro hx₀1
      refine ⟨x₀, ⟨⟨hx₀_pos, hx₀1⟩, hx₀_root⟩, fun y ⟨hy, hFy⟩ ↦ ?_⟩
      exact (stagHuntFun_eq_zero_iff_eq_beta_mul_exp ha hβ.1 hτC hτD hne hy.1).mp hFy
  rw [hroot_lt, stagHuntCritTauCOfTauD_def]
  have hlog_iff : x₀ < 1 ↔ Real.log β + lam * (τC - τD) < 0 := by
    dsimp [x₀]
    rw [← Real.log_lt_log_iff hx₀_pos zero_lt_one, Real.log_one,
      Real.log_mul hβ.1.ne' (Real.exp_ne_zero _), Real.log_exp]
  rw [hlog_iff]
  constructor
  · intro h
    have hlt : τC - τD < (-Real.log β) / lam := (lt_div_iff₀ hlam).mpr (by linarith)
    change τC < τD - Real.log β / lam
    linarith [show τD - Real.log β / lam = τD + (-Real.log β) / lam by ring]
  · intro h
    change τC < τD - Real.log β / lam at h
    have hlt : τC - τD < (-Real.log β) / lam := by
      linarith [show (-Real.log β) / lam = (τD - Real.log β / lam) - τD by ring]
    have hlt2 : (τC - τD) * lam < -Real.log β := (lt_div_iff₀ hlam).mp hlt
    linarith

/-- Equivalence between the fixed-$\tau_D$ threshold $\tau_C^*(\tau_D)$ and the boundary curve
$\tau_D^*(\tau_C)$ when $\tau_C > \tau_{A,0}^*$ and $0 \le \tau_D < \tau_C$. -/
theorem critTauCOfTauD_lt_iff_stagHuntBoundaryCurve_lt
    {a β τC τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτD : 0 ≤ τD) (hτC : stagHuntCritTauC0 a β < τC) (hτ : τD < τC) :
    τC < stagHuntCritTauCOfTauD a β τD ↔ stagHuntBoundaryCurve a β τC < τD := by
  have hτC_nonneg : 0 ≤ τC := ((stagHuntCritTauC0_pos hβ hab).trans hτC).le
  rw [← existsUnique_stagHuntFun_eq_zero_Ioo_fixed_tauD_iff hβ hab hτD hτC_nonneg hτ.ne',
    existsUnique_stagHuntFun_eq_zero_Ioo_iff_stagHuntBoundaryCurve_lt hβ hab hτC hτD hτ]

/-- For $\tau_C \ge \mathrm{stagHuntCritTauCOfTauD}\;a\;\beta\;\tau_D$, `stagHuntFun a β τC τD`
is strictly negative on $(0, 1)$, so no interior stationary root exists. -/
theorem stagHuntFun_neg_of_critTauCOfTauD_le
    {a β τC τD x : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β)
    (hτD : 0 ≤ τD) (hτC : stagHuntCritTauCOfTauD a β τD ≤ τC) (hx : x ∈ Ioo 0 1) :
    stagHuntFun a β τC τD x < 0 := by
  have ha : 0 < a := zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)
  have hτ : τD < τC := (tauD_lt_stagHuntCritTauCOfTauD hβ hab hτD).trans_le hτC
  have hF1 : stagHuntFun a β τC τD 1 ≤ 0 := by
    rw [← not_lt, ← existsUnique_stagHuntFun_eq_zero_Ioo_iff_of_lt ha hβ.1 hτD hτ,
      existsUnique_stagHuntFun_eq_zero_Ioo_fixed_tauD_iff hβ hab hτD (hτD.trans hτ.le) hτ.ne']
    exact not_lt_of_ge hτC
  exact (strictMonoOn_stagHuntFun ha hβ.1 hτD hτ hx.1 zero_lt_one hx.2).trans_le hF1

/-! ### 5. Rational bounds, Panel B enclosure/regimes, and non-vacuity witness -/

private lemma log_five_div_three_gt : (5108 / 10000 : ℝ) < Real.log (5 / 3) := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [Real.log_five_gt_d9, Real.log_three_lt_d9]

private lemma log_five_div_three_lt : Real.log (5 / 3) < (5109 / 10000 : ℝ) := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [Real.log_five_lt_d9, Real.log_three_gt_d9]

private lemma log_three_div_five_eq : Real.log (3 / 5 : ℝ) = -Real.log (5 / 3) := by
  rw [← Real.log_inv]; norm_num

/-- Tight rational enclosure $\frac{346}{1000} < \frac{\sqrt{3}}{5} < \frac{347}{1000}$. -/
theorem classicalStagHunt_sqrt_three_div_five_bounds :
    Real.sqrt 3 / 5 ∈ Ioo (346 / 1000 : ℝ) (347 / 1000) := by
  have h1 := Real.lt_sqrt_of_sq_lt (by norm_num : (346 / 200 : ℝ) ^ 2 < 3)
  have h2 : Real.sqrt 3 < 347 / 200 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Tight rational enclosure for $\tau_{A,0}^* = \frac{1}{2} \ln(5 / 3)$ at $a = 5$,
$\beta = 3 / 5$. -/
theorem classicalStagHunt_critTauC0_bounds :
    stagHuntCritTauC0 5 (3 / 5) ∈ Ioo (255 / 1000 : ℝ) (256 / 1000) := by
  rw [stagHuntCritTauC0_def, log_three_div_five_eq]; norm_num
  exact ⟨by linarith [log_five_div_three_gt], by linarith [log_five_div_three_lt]⟩

/-- Tight rational enclosure for the initial boundary-curve slope $g'(\tau_{A,0}^*)$ at $a = 5$,
$\beta = 3 / 5$. -/
theorem classicalStagHunt_initialSlope_bounds :
    (5 * (3 / 5 : ℝ) - 1) / (5 * (3 / 5) - 1 - 5 * (3 / 5) * Real.log (3 / 5)) ∈
      Ioo (566 / 1000 : ℝ) (567 / 1000) := by
  rw [log_three_div_five_eq]; norm_num
  have hden : 0 < 2 + 3 * Real.log (5 / 3) := by linarith [log_five_div_three_gt]
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith [log_five_div_three_lt]),
    (div_lt_iff₀ hden).mpr (by linarith [log_five_div_three_gt])⟩

/-- Tight rational enclosure for the asymptotic boundary-curve slope
$1 + \frac{\ln(3 / 5)}{\ln 5}$ at $a = 5$, $\beta = 3 / 5$. -/
theorem classicalStagHunt_asymptoticSlope_bounds :
    1 + Real.log (3 / 5 : ℝ) / Real.log 5 ∈ Ioo (682 / 1000 : ℝ) (683 / 1000) := by
  rw [log_three_div_five_eq, neg_div, ← sub_eq_add_neg]
  have hlog5 : 0 < Real.log 5 := by linarith [Real.log_five_gt_d9]
  refine ⟨lt_sub_iff_add_lt.mpr ?_, sub_lt_iff_lt_add.mpr ?_⟩
  · have := (div_lt_iff₀ hlog5).mpr (by linarith [log_five_div_three_lt, Real.log_five_gt_d9] :
      Real.log (5 / 3) < (318 / 1000) * Real.log 5)
    linarith
  · have := (lt_div_iff₀ hlog5).mpr (by linarith [log_five_div_three_gt, Real.log_five_lt_d9] :
      (317 / 1000) * Real.log 5 < Real.log (5 / 3))
    linarith

/-- Tight rational enclosure $\mathrm{stagHuntPanelCCritTau}\;5\;(3 / 5) \in (0.63, 0.65)$. -/
theorem classicalStagHunt_panelCCritTau_bounds :
    stagHuntPanelCCritTau 5 (3 / 5) ∈ Ioo (63 / 100 : ℝ) (65 / 100) := by
  rw [stagHuntPanelCCritTau_def, log_three_div_five_eq]; norm_num
  exact ⟨by linarith [log_five_div_three_gt], by linarith [log_five_div_three_lt]⟩

/-- For `figureStagHuntMatrix` ($a = 3$, $\beta = 3 / 5$), the critical delay along
$(2\tau, \tau)$ satisfies $\tau^* > 6$. -/
theorem figureStagHunt_six_lt_panelCCritTau :
    (6 : ℝ) < stagHuntPanelCCritTau 3 (3 / 5) := by
  rw [stagHuntPanelCCritTau_def, log_three_div_five_eq]
  norm_num; linarith [log_five_div_three_gt]

/-- For `classicalStagHuntMatrix` ($a = 5, \beta = 3 / 5$) at fixed $\tau_D = 4$ (Figure 1 Panel B),
the critical $\tau_C$-threshold satisfies $\tau_C^*(4) > 4$. -/
theorem classicalStagHunt_four_lt_panelBCritTau :
    (4 : ℝ) < stagHuntCritTauCOfTauD 5 (3 / 5) 4 :=
  tauD_lt_stagHuntCritTauCOfTauD ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)

/-- Tight rational enclosure for the Figure 1 Panel B critical extinction threshold
($a = 5, \beta = 3 / 5, \tau_D = 4$): $\tau_C^*(4) \in (6.2, 6.4)$. -/
theorem classicalStagHunt_panelBCritTau_bounds :
    stagHuntCritTauCOfTauD 5 (3 / 5) 4 ∈ Ioo (62 / 10 : ℝ) (64 / 10) := by
  have hexp_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_lt : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp6 : Real.exp (6 / 7 : ℝ) < 42 / 17 := by
    have hpow : (Real.exp (6 / 7 : ℝ)) ^ 7 < (42 / 17 : ℝ) ^ 7 := by
      rw [← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * (6 / 7 : ℝ) = (6 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp hpow
  have hexp9 : (120 / 49 : ℝ) < Real.exp (9 / 10 : ℝ) := by
    have hpow : (120 / 49 : ℝ) ^ 10 < (Real.exp (9 / 10 : ℝ)) ^ 10 := by
      rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * (9 / 10 : ℝ) = (9 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
      exact (by norm_num : (120 / 49 : ℝ) ^ 10 < (2718 / 1000 : ℝ) ^ 9).trans
        (pow_lt_pow_left₀ hexp_gt (by norm_num) (by norm_num))
    exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num)).mp hpow
  have harg_lo : (34 / 7 : ℝ) * Real.exp (34 / 7) < 12 * Real.exp 4 := by
    rw [show (34 / 7 : ℝ) = 6 / 7 + 4 by norm_num, Real.exp_add, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos 4)
  have harg_hi : 12 * Real.exp 4 < (49 / 10 : ℝ) * Real.exp (49 / 10) := by
    rw [show (49 / 10 : ℝ) = 9 / 10 + 4 by norm_num, Real.exp_add, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos 4)
  have hW_lo : (34 / 7 : ℝ) < Real.lambertW (12 * Real.exp 4) := by
    have ha1 : -Real.exp (-1) ≤ (34 / 7 : ℝ) * Real.exp (34 / 7) := by
      linarith [Real.exp_pos (-1), Real.exp_pos (34 / 7 : ℝ)]
    have hW := Real.lambertW_strictMonoOn ha1 (ha1.trans harg_lo.le) harg_lo
    rwa [Real.lambertW_mul_exp_self (by norm_num)] at hW
  have hW_hi : Real.lambertW (12 * Real.exp 4) < 49 / 10 := by
    have ha1 : -Real.exp (-1) ≤ 12 * Real.exp 4 := by
      linarith [Real.exp_pos (-1), Real.exp_pos (4 : ℝ)]
    have ha2 : -Real.exp (-1) ≤ (49 / 10 : ℝ) * Real.exp (49 / 10) := by
      linarith [Real.exp_pos (-1), Real.exp_pos (49 / 10 : ℝ)]
    have hW := Real.lambertW_strictMonoOn ha1 ha2 harg_hi
    rwa [Real.lambertW_mul_exp_self (by norm_num)] at hW
  have hlam_eq : stagHuntCritEigenvalue 5 (3 / 5) 4 =
      Real.lambertW (12 * Real.exp 4) / 4 - 1 := by
    rw [stagHuntCritEigenvalue_of_ne_zero (by norm_num)]; norm_num
  have hlam_lo : (3 / 14 : ℝ) < stagHuntCritEigenvalue 5 (3 / 5) 4 := by rw [hlam_eq]; linarith
  have hlam_hi : stagHuntCritEigenvalue 5 (3 / 5) 4 < 9 / 40 := by rw [hlam_eq]; linarith
  have hlam_pos : 0 < stagHuntCritEigenvalue 5 (3 / 5) 4 := lt_trans (by norm_num) hlam_lo
  rw [stagHuntCritTauCOfTauD_def, log_three_div_five_eq, neg_div, sub_neg_eq_add]
  refine ⟨?_, ?_⟩
  · have h1 : (5108 / 10000 : ℝ) / (9 / 40) <
        (5108 / 10000 : ℝ) / stagHuntCritEigenvalue 5 (3 / 5) 4 :=
      div_lt_div_of_pos_left (by norm_num) hlam_pos hlam_hi
    have h2 : (5108 / 10000 : ℝ) / stagHuntCritEigenvalue 5 (3 / 5) 4 <
        Real.log (5 / 3) / stagHuntCritEigenvalue 5 (3 / 5) 4 :=
      div_lt_div_of_pos_right log_five_div_three_gt hlam_pos
    linarith
  · have h1 : Real.log (5 / 3) / stagHuntCritEigenvalue 5 (3 / 5) 4 <
        (5109 / 10000 : ℝ) / stagHuntCritEigenvalue 5 (3 / 5) 4 :=
      div_lt_div_of_pos_right log_five_div_three_lt hlam_pos
    have h2 : (5109 / 10000 : ℝ) / stagHuntCritEigenvalue 5 (3 / 5) 4 <
        (5109 / 10000 : ℝ) / (3 / 14) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hlam_lo
    linarith

/-- Full regime characterization for Figure 1 Panel B (`classicalStagHuntMatrix`: $a = 5$,
$\beta = 3 / 5$, fixed $\tau_D = 4$):
1. For $\tau_C \in [0, 4)$, a unique interior root exists and lies in $(0, 3 / 5)$;
2. At $\tau_C = 4$, the unique interior stationary frequency is $3 / 5$ with positive population
   eigenvalue;
3. For $\tau_C \in (4, \tau_C^*(4))$, a unique interior root exists and lies in $(3 / 5, 1)$;
4. The interior root is strictly increasing in $\tau_C$ across $[0, \tau_C^*(4))$;
5. For $\tau_C \ge \tau_C^*(4)$, $F(x) < 0$ on $(0, 1)$ and no interior stationary root exists. -/
theorem classicalStagHunt_panelB_regimes :
    (∀ τC ∈ Ico (0 : ℝ) 4,
      (∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun 5 (3 / 5) τC 4 x = 0) ∧
      ∀ x ∈ Ioo 0 1, stagHuntFun 5 (3 / 5) τC 4 x = 0 → x ∈ Ioo 0 (3 / 5)) ∧
    (∀ x μ : ℝ,
      IsInteriorStationaryPair classicalStagHuntMatrix 4 4 x μ ↔ x = 3 / 5) ∧
    (∃ μ > 0, IsInteriorStationaryPair classicalStagHuntMatrix 4 4 (3 / 5) μ ∧
      IsStationaryPopEigenvalue classicalStagHuntMatrix 4 4 (3 / 5) μ) ∧
    (∀ τC ∈ Ioo (4 : ℝ) (stagHuntCritTauCOfTauD 5 (3 / 5) 4),
      (∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun 5 (3 / 5) τC 4 x = 0) ∧
      ∀ x ∈ Ioo 0 1, stagHuntFun 5 (3 / 5) τC 4 x = 0 → x ∈ Ioo (3 / 5) 1) ∧
    StrictMonoOn (fun τC : ℝ ↦ stagHuntStationaryFreq 5 (3 / 5) τC 4)
      (Ioo 4 (stagHuntCritTauCOfTauD 5 (3 / 5) 4)) ∧
    (∀ τC₁ τC₂ x₁ x₂ : ℝ, 0 ≤ τC₁ → τC₁ < τC₂ →
      τC₂ < stagHuntCritTauCOfTauD 5 (3 / 5) 4 →
      x₁ ∈ Ioo 0 1 → x₂ ∈ Ioo 0 1 →
      ((τC₁ = 4 ∧ x₁ = 3 / 5) ∨ (τC₁ ≠ 4 ∧ stagHuntFun 5 (3 / 5) τC₁ 4 x₁ = 0)) →
      ((τC₂ = 4 ∧ x₂ = 3 / 5) ∨ (τC₂ ≠ 4 ∧ stagHuntFun 5 (3 / 5) τC₂ 4 x₂ = 0)) →
      x₁ < x₂) ∧
    (∀ τC : ℝ, stagHuntCritTauCOfTauD 5 (3 / 5) 4 ≤ τC →
      (∀ x ∈ Ioo 0 1, stagHuntFun 5 (3 / 5) τC 4 x < 0) ∧
      ¬ ∃ x ∈ Ioo 0 1, stagHuntFun 5 (3 / 5) τC 4 x = 0) := by
  have hβ : (3 / 5 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hab : (1 : ℝ) < 5 * (3 / 5) := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τC hτC
    refine ⟨existsUnique_stagHuntFun_eq_zero_Ioo_of_lt_one_le
        (by norm_num) hβ hτC.1 hτC.2, fun x hx hFx ↦ ⟨hx.1, ?_⟩⟩
    exact (stagHunt_interiorRoot_strictMono_in_tauC hβ hab (by norm_num) hτC.1 hτC.2
      hx hβ (Or.inr ⟨hτC.2.ne, hFx⟩) (Or.inl ⟨rfl, rfl⟩)).1
  · intro x μ
    rw [classicalStagHuntMatrix_def]
    exact isInteriorStationaryPair_stagHuntMatrix_same_delay_iff (by norm_num) 4 x μ
  · obtain ⟨μ, hμ, hpop⟩ := exists_pos_isStationaryPopEigenvalue_stagHuntMatrix_same_delay_iff
      (a := 5) (β := 3 / 5) (τ := 4) (by norm_num) hβ.1 (by norm_num) |>.mpr hab
    rw [← classicalStagHuntMatrix_def] at hpop
    exact ⟨μ, hμ, (by rw [classicalStagHuntMatrix_def]; exact
      (isInteriorStationaryPair_stagHuntMatrix_same_delay_iff (by norm_num) 4 (3 / 5) μ).mpr rfl),
      hpop⟩
  · intro τC hτC
    refine ⟨(existsUnique_stagHuntFun_eq_zero_Ioo_fixed_tauD_iff hβ hab
        (by norm_num) (by linarith [hτC.1]) hτC.1.ne').mpr hτC.2, fun x hx hFx ↦ ⟨?_, hx.2⟩⟩
    exact (stagHunt_interiorRoot_strictMono_in_tauC hβ hab (by norm_num) (by norm_num) hτC.1
      hβ hx (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨hτC.1.ne', hFx⟩)).1
  · intro τC₁ hτC₁ τC₂ hτC₂ hlt
    exact stagHuntStationaryFreq_strictMono_in_tauC hβ hab (by norm_num)
      hτC₁.1.ne' hτC₂.1.ne' hlt
  · intro τC₁ τC₂ x₁ x₂ hτC₁ hτ _ hx₁ hx₂ h₁ h₂
    exact (stagHunt_interiorRoot_strictMono_in_tauC hβ hab (by norm_num) hτC₁ hτ
      hx₁ hx₂ h₁ h₂).1
  · intro τC hτC
    refine ⟨fun x hx ↦ stagHuntFun_neg_of_critTauCOfTauD_le hβ hab (by norm_num) hτC hx, ?_⟩
    rintro ⟨x, hx, hFx⟩
    exact (stagHuntFun_neg_of_critTauCOfTauD_le hβ hab (by norm_num) hτC hx).ne hFx

/-- Standing-hypothesis non-vacuity witness on `classicalStagHuntMatrix` at $(\tau_C, \tau_D) =
(1 / 2, 1)$: nonnegative payoff matrix, $a > 0$, $\beta \in (0, 1)$, $1 < a \beta$, and unique
interior stationary frequency $\bar x \in (0, 1)$ with positive leading eigenvalue and exact DDE
solution. -/
theorem nonVacuity_classicalStagHuntMatrix :
    IsNonnegPayoffMatrix classicalStagHuntMatrix ∧
      (0 : ℝ) < 5 ∧ (3 / 5 : ℝ) ∈ Ioo 0 1 ∧ (1 : ℝ) < 5 * (3 / 5) ∧
      ∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun 5 (3 / 5) (1 / 2) 1 x = 0 ∧
        stationaryFun classicalStagHuntMatrix (1 / 2) 1 x = 0 ∧
        0 < stagHuntEigenvalue (3 / 5) (1 / 2) 1 x ∧
        0 < stationaryEigenvalue classicalStagHuntMatrix (1 / 2) 1 x ∧
        IsDelayedReplicatorSol classicalStagHuntMatrix (1 / 2) 1
          (fun _ ↦ x)
          (fun t ↦ 1 * Real.exp
            (stationaryEigenvalue classicalStagHuntMatrix (1 / 2) 1 x * t))
          (fun _ ↦ x)
          (fun t ↦ 1 * Real.exp
            (stationaryEigenvalue classicalStagHuntMatrix (1 / 2) 1 x * t)) := by
  have hβ : (3 / 5 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hab : (1 : ℝ) < 5 * (3 / 5) := by norm_num
  obtain ⟨x, ⟨hx, hFx, hlam⟩, huniq⟩ :=
    existsUnique_stagHuntFun_eq_zero_and_eigenvalue_pos_Ioo_of_lt (τC := 1 / 2) (τD := 1)
      hβ hab (by norm_num) (by norm_num)
  have heig : stationaryEigenvalue classicalStagHuntMatrix (1 / 2) 1 x =
      stagHuntEigenvalue (3 / 5) (1 / 2) 1 x := by
    rw [classicalStagHuntMatrix_def,
      stationaryEigenvalue_stagHuntMatrix_eq_stagHuntEigenvalue (by norm_num)]
  have hsol := isDelayedReplicatorSol_stagHuntMatrix (by norm_num) hβ.1 (by norm_num) hx.1
    one_ne_zero hFx
  rw [← classicalStagHuntMatrix_def, ← heig] at hsol
  refine ⟨classicalStagHuntMatrix_nonneg, by norm_num, hβ, hab, x,
    ⟨hx, hFx, ?_, hlam, heig ▸ hlam, hsol⟩,
    fun y ⟨hy, hFy, _, hlamy, _⟩ ↦ huniq y ⟨hy, hFy, hlamy⟩⟩
  rw [classicalStagHuntMatrix_def,
    stationaryFun_stagHuntMatrix_eq_stagHuntFun (by norm_num) hβ.1 hx.1 (by norm_num), hFx]

end Papers.arxiv_2102_03823

end

end
