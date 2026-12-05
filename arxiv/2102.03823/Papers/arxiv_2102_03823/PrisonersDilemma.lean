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
public import Papers.arxiv_2102_03823.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Prisoner's Dilemma with Strategy-Dependent Time Delays

This module formalizes Section III.C ("Prisoner's Dilemma game", lines 444–508) of
Jacek Miȩkisz and Marek Bodnar, *"Evolution of populations with strategy-dependent time delays"*
(`arXiv:2102.03823v1`), covering the payoff matrix $U_4$, the stationary state function $F(x)$
(eq. (19)), the Lambert $W$ boundary curve $\tau_D^*(\tau_C^*)$ (eqs. (20)–(22)), strict
anti-monotonicity and full-quadrant root classification, the $\tau_C = 0$ reduction
(eqs. (23)–(24)), rational enclosures for Figure 4, and concrete DDE stationary witnesses.

## Main declarations

* `Papers.arxiv_2102_03823.prisonersDilemmaFun`,
  `Papers.arxiv_2102_03823.stationaryFun_prisonersDilemmaMatrix_eq_prisonersDilemmaFun`,
  `Papers.arxiv_2102_03823.prisonersDilemmaFun_one`: stationary state function $F(x)$ for
  `prisonersDilemmaMatrix` (eq. (19)) and endpoint evaluation $F(1)$ (eq. (20)).
* `Papers.arxiv_2102_03823.prisonersDilemmaFun_lt_zero_of_lt`,
  `Papers.arxiv_2102_03823.not_exists_isInteriorStationaryPair_prisonersDilemmaMatrix_same_delay`,
  `Papers.arxiv_2102_03823.tendsto_prisonersDilemmaFun_nhdsWithin_zero_atTop`,
  `Papers.arxiv_2102_03823.tendsto_prisonersDilemmaFun_one_atTop_tauD`,
  `Papers.arxiv_2102_03823.eventually_prisonersDilemmaFun_one_lt_zero`: nonexistence of
  interior roots when $\tau_D \le \tau_C$, limit $F(x) \to +\infty$ as $x \to 0^+$ when
  $\tau_C < \tau_D$, and refutation of the prose claim $F(1) > 0$ for large $\tau_D$.
* `Papers.arxiv_2102_03823.pdBoundaryCurve`, `Papers.arxiv_2102_03823.pdBoundaryCurvePrinted`,
  `Papers.arxiv_2102_03823.prisonersDilemmaFun_one_eq_zero_iff`,
  `Papers.arxiv_2102_03823.prisonersDilemmaFun_one_lt_zero_iff`,
  `Papers.arxiv_2102_03823.counterexample_pdBoundaryCurvePrinted`: repaired and printed
  Lambert $W$ boundary curves (eq. (21)) and sign-erratum disproof.
* `Papers.arxiv_2102_03823.tendsto_pdBoundaryCurve_div_atTop`,
  `Papers.arxiv_2102_03823.tendsto_pdBoundaryCurvePrinted_div_atTop`,
  `Papers.arxiv_2102_03823.tendsto_pdBoundaryCurve_nhdsWithin_zero`: asymptotic slope
  $\ln 5 / \ln 3$ as $\tau_C \to \infty$ (eq. (22)) and $\tau_C \to 0^+$ intercept
  $\frac{1}{2}\ln\frac{5}{3}$.
* `Papers.arxiv_2102_03823.strictAntiOn_prisonersDilemmaFun_of_lt`,
  `Papers.arxiv_2102_03823.existsUnique_interior_root_prisonersDilemmaFun_iff`,
  `Papers.arxiv_2102_03823.existsUnique_Ioc_root_prisonersDilemmaFun_iff`: global strict
  anti-monotonicity on $(0, \infty)$ for all $0 \le \tau_C < \tau_D$ and exact root existence and
  uniqueness characterization across the nonnegative delay quadrant.
* `Papers.arxiv_2102_03823.prisonersDilemmaFun_zero_tauC`,
  `Papers.arxiv_2102_03823.existsUnique_root_prisonersDilemmaFun_zero_tauC_Ioo_iff`,
  `Papers.arxiv_2102_03823.existsUnique_root_prisonersDilemmaFun_zero_tauC_Ioc_iff`: exact
  thresholds for $\tau_C = 0$ (eqs. (23)–(24)).
* `Papers.arxiv_2102_03823.log_five_div_log_three_mem_Ioo`,
  `Papers.arxiv_2102_03823.half_log_five_thirds_mem_Ioo`,
  `Papers.arxiv_2102_03823.pdCritTauCAtOne`,
  `Papers.arxiv_2102_03823.existsUnique_interior_root_prisonersDilemmaFun_tauD_one_iff`,
  `Papers.arxiv_2102_03823.nonVacuity_prisonersDilemmaMatrix`: rational enclosures, Figure 4
  Panel A critical delay at $\tau_D = 1$, and concrete stationary DDE witnesses.

## Source correspondence

* Equation (19) (``, lines 455–457): `prisonersDilemmaFun`,
  `stationaryFun_prisonersDilemmaMatrix_eq_prisonersDilemmaFun`.
* Equation (20) (``, lines 461–463): `prisonersDilemmaFun_one`,
  `prisonersDilemmaFun_lt_zero_of_lt`, `prisonersDilemmaFun_ne_zero_of_lt`,
  `tendsto_prisonersDilemmaFun_nhdsWithin_zero_atTop`.
* Equation (21) (``, lines 468–470): `pdBoundaryCurve`,
  `pdBoundaryCurvePrinted`, `prisonersDilemmaFun_one_eq_zero_iff`,
  `prisonersDilemmaFun_one_lt_zero_iff`, `counterexample_pdBoundaryCurvePrinted`.
* Equation (22) (``, lines 474–478): `tendsto_pdBoundaryCurve_div_atTop`,
  `tendsto_pdBoundaryCurvePrinted_div_atTop`, `tendsto_pdBoundaryCurve_nhdsWithin_zero`,
  `exists_interior_root_prisonersDilemmaFun`, `strictAntiOn_prisonersDilemmaFun_of_lt`,
  `existsUnique_interior_root_prisonersDilemmaFun_iff`,
  `existsUnique_Ioc_root_prisonersDilemmaFun_iff`.
* Equations (23)–(24) (``, ``, lines 484–494):
  `prisonersDilemmaFun_zero_tauC`, `strictAntiOn_prisonersDilemmaFun_zero_tauC`,
  `existsUnique_root_prisonersDilemmaFun_zero_tauC_Ioo_iff`,
  `existsUnique_root_prisonersDilemmaFun_zero_tauC_Ioc_iff`.
* Figure 4 (lines 496–504): `log_five_div_log_three_mem_Ioo`, `half_log_five_thirds_mem_Ioo`,
  `pdCritTauCAtOne`, `pdCritTauCAtOne_mem_Ioo_bounds`,
  `existsUnique_interior_root_prisonersDilemmaFun_tauD_one_iff`,
  `nonVacuity_prisonersDilemmaMatrix`.

## Formalization Notes

* In Section III.C (line 465), the prose asserts "$F(1) > 0$ if $\tau_D$ is sufficiently large".
  In fact, for every $\tau_C \in \mathbb{R}$, $\lim_{\tau_D \to +\infty} F(1) = -2 < 0$
  (`tendsto_prisonersDilemmaFun_one_atTop_tauD`, `eventually_prisonersDilemmaFun_one_lt_zero`,
  with concrete witnesses `prisonersDilemmaFun_zero_one_lt_zero` and
  `prisonersDilemmaFun_one_one_lt_zero`). Combined with $\lim_{x \to 0^+} F(x) = +\infty$ for
  $\tau_C < \tau_D$, the sign change $F(0^+) > 0 > F(1)$ yields the interior root via the
  Intermediate Value Theorem.
* In Section III.C, equations (21) (``, line 469) and (22) (``,
  line 475), the printed formula writes $1 - \frac{\ln(3/5)}{\ln(W_0(3\tau_C e^{\tau_C}) /
  (3\tau_C))}$ with a minus sign instead of a plus sign (a sign slip between $\ln(5/3)$ and
  $\ln(3/5) = -\ln(5/3)$). Both the printed formula `pdBoundaryCurvePrinted` (with counterexample
  `counterexample_pdBoundaryCurvePrinted` and limit `tendsto_pdBoundaryCurvePrinted_div_atTop`)
  and the repaired formula `pdBoundaryCurve` are formalized.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2102_03823

/-! ### 1. Stationary function, sign for $\tau_D \le \tau_C$, and endpoint limits -/

/-- Stationary state function
$F(x) = \frac{1}{\tau_C - \tau_D} \ln\left(\frac{3x}{4x + 1}\right) +
1 - 3x \left(\frac{4x + 1}{3x}\right)^{\frac{\tau_C}{\tau_C - \tau_D}}$ for the Prisoner's Dilemma
game $U_4 = \begin{pmatrix} 3 & 0 \\ 5 & 1 \end{pmatrix}$ (Section III.C, eq. (19),
``). -/
def prisonersDilemmaFun (τC τD x : ℝ) : ℝ :=
  (1 / (τC - τD)) * Real.log (3 * x / (4 * x + 1)) + 1 -
    3 * x * ((4 * x + 1) / (3 * x)) ^ (τC / (τC - τD))

/-- Definitional unfolding of `prisonersDilemmaFun`. -/
theorem prisonersDilemmaFun_def (τC τD x : ℝ) :
    prisonersDilemmaFun τC τD x =
      (1 / (τC - τD)) * Real.log (3 * x / (4 * x + 1)) + 1 -
        3 * x * ((4 * x + 1) / (3 * x)) ^ (τC / (τC - τD)) := by rfl

/-- For $\tau_C \neq \tau_D$ and $x > 0$, `stationaryFun prisonersDilemmaMatrix τC τD x` coincides
with `prisonersDilemmaFun τC τD x` (Section III.C, eq. (19), ``). -/
theorem stationaryFun_prisonersDilemmaMatrix_eq_prisonersDilemmaFun
    {τC τD x : ℝ} (hτ : τC ≠ τD) (hx : 0 < x) :
    stationaryFun prisonersDilemmaMatrix τC τD x = prisonersDilemmaFun τC τD x := by
  rw [stationaryFun_def, prisonersDilemmaFun_def,
    payoffC_prisonersDilemmaMatrix, payoffD_prisonersDilemmaMatrix]
  have h3x : 0 < 3 * x := by positivity
  have h4x1 : 0 < 4 * x + 1 := by linarith
  have hexp : τC / (τC - τD) = 1 + τD / (τC - τD) := by
    field_simp [sub_ne_zero.mpr hτ]; ring
  rw [Real.div_rpow h4x1.le h3x.le]; nth_rw 3 [hexp]
  rw [Real.rpow_add h3x, Real.rpow_one]
  field_simp [h3x.ne', (Real.rpow_pos_of_pos h3x _).ne']

/-- Value of `prisonersDilemmaFun` at $x = 1$:
$F(1) = 1 - \frac{1}{\tau_C - \tau_D} \ln\frac{5}{3} -
3 \left(\frac{5}{3}\right)^{\frac{\tau_C}{\tau_C - \tau_D}}$
(Section III.C, eq. (20), ``). -/
theorem prisonersDilemmaFun_one (τC τD : ℝ) :
    prisonersDilemmaFun τC τD 1 =
      1 - (1 / (τC - τD)) * Real.log (5 / 3) - 3 * (5 / 3) ^ (τC / (τC - τD)) := by
  rw [prisonersDilemmaFun_def]
  rw [show (3 * (1 : ℝ)) / (4 * 1 + 1) = (5 / 3 : ℝ)⁻¹ by norm_num,
    show (4 * (1 : ℝ) + 1) / (3 * 1) = 5 / 3 by norm_num, Real.log_inv]; ring

/-- When $0 \le \tau_D < \tau_C$, `prisonersDilemmaFun τC τD x < 0` for all $x > 0$
(in particular on $(0, 1]$; Section III.C). -/
theorem prisonersDilemmaFun_lt_zero_of_lt
    {τC τD x : ℝ} (hτD : 0 ≤ τD) (hτ : τD < τC) (hx : 0 < x) :
    prisonersDilemmaFun τC τD x < 0 := by
  rw [prisonersDilemmaFun_def]
  have hΔ : 0 < τC - τD := sub_pos.mpr hτ
  have h3x : 0 < 3 * x := by positivity
  have h4x1 : 0 < 4 * x + 1 := by linarith
  have hterm1 : (1 / (τC - τD)) * Real.log (3 * x / (4 * x + 1)) < 0 :=
    mul_neg_of_pos_of_neg (one_div_pos.mpr hΔ)
      (Real.log_neg (div_pos h3x h4x1) ((div_lt_one h4x1).mpr (by linarith)))
  have hratio_gt : 1 < (4 * x + 1) / (3 * x) := (one_lt_div h3x).mpr (by linarith)
  have hrpow_ge : (4 * x + 1) / (3 * x) ≤ ((4 * x + 1) / (3 * x)) ^ (τC / (τC - τD)) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hratio_gt.le ((one_le_div hΔ).mpr (by linarith))
  have hprod_ge : 4 * x + 1 ≤ 3 * x * ((4 * x + 1) / (3 * x)) ^ (τC / (τC - τD)) := by
    calc 4 * x + 1 = 3 * x * ((4 * x + 1) / (3 * x)) := (mul_div_cancel₀ _ h3x.ne').symm
      _ ≤ 3 * x * ((4 * x + 1) / (3 * x)) ^ (τC / (τC - τD)) :=
        mul_le_mul_of_nonneg_left hrpow_ge h3x.le
  linarith

/-- When $0 \le \tau_D < \tau_C$, `prisonersDilemmaFun τC τD` has no zeros in $(0, 1]$
(Section III.C). -/
theorem prisonersDilemmaFun_ne_zero_of_lt
    {τC τD x : ℝ} (hτD : 0 ≤ τD) (hτ : τD < τC) (hx : x ∈ Ioc 0 1) :
    prisonersDilemmaFun τC τD x ≠ 0 :=
  (prisonersDilemmaFun_lt_zero_of_lt hτD hτ hx.1).ne

/-- For the Prisoner's Dilemma payoff matrix $U_4$, defection strictly dominates cooperation on
$[0, \infty)$: $U_C(x) < U_D(x)$ for every $x \ge 0$ (in particular on $[0, 1]$). -/
theorem payoffC_prisonersDilemmaMatrix_lt_payoffD {x : ℝ} (hx : 0 ≤ x) :
    payoffC prisonersDilemmaMatrix x < payoffD prisonersDilemmaMatrix x := by
  rw [payoffC_prisonersDilemmaMatrix, payoffD_prisonersDilemmaMatrix]; linarith

/-- For equal delays $\tau_C = \tau_D = \tau$, `prisonersDilemmaMatrix` admits no stationary pair
`IsInteriorStationaryPair` on $[0, 1]$, since $U_C(\bar x) < U_D(\bar x)$ everywhere on $[0, 1]$.
-/
theorem not_exists_isInteriorStationaryPair_prisonersDilemmaMatrix_same_delay (τ μ : ℝ) :
    ¬ ∃ xBar ∈ Icc 0 1, IsInteriorStationaryPair prisonersDilemmaMatrix τ τ xBar μ := by
  rintro ⟨xBar, hxBar, hpair⟩
  rw [isInteriorStationaryPair_same_delay_iff] at hpair
  exact (payoffC_prisonersDilemmaMatrix_lt_payoffD hxBar.1).ne hpair

/-- Whenever $\tau_C < \tau_D$ and $x > 0$, the Prisoner's Dilemma stationary growth rate
$\bar\lambda(x) = \frac{1}{\tau_C - \tau_D} \ln\left(\frac{3x}{4x + 1}\right)$ is strictly
positive. -/
theorem stationaryEigenvalue_prisonersDilemmaMatrix_pos
    {τC τD x : ℝ} (hτ : τC < τD) (hx : 0 < x) :
    0 < stationaryEigenvalue prisonersDilemmaMatrix τC τD x := by
  rw [stationaryEigenvalue_def, payoffC_prisonersDilemmaMatrix, payoffD_prisonersDilemmaMatrix]
  have h1 : 1 / (τC - τD) < 0 := one_div_neg.mpr (sub_neg.mpr hτ)
  have h2 : Real.log (3 * x / (4 * x + 1)) < 0 :=
    Real.log_neg (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))
  exact mul_pos_of_neg_of_neg h1 h2

/-- When $0 \le \tau_C < \tau_D$, $\lim_{x \to 0^+} F(x) = +\infty$ (Section III.C). -/
theorem tendsto_prisonersDilemmaFun_nhdsWithin_zero_atTop
    {τC τD : ℝ} (hτC : 0 ≤ τC) (hτ : τC < τD) :
    Tendsto (prisonersDilemmaFun τC τD) (𝓝[>] 0) atTop := by
  have hΔ : 0 < τD - τC := sub_pos.mpr hτ
  have h3x_cont : Continuous fun x : ℝ ↦ 3 * x := by fun_prop
  have h3x_zero : Tendsto (fun x : ℝ ↦ 3 * x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h3x_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3x_pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < 3 * x := by
    filter_upwards [self_mem_nhdsWithin] with x hx; rw [mem_Ioi] at hx; positivity
  have h4x1_cont : Continuous fun x : ℝ ↦ 4 * x + 1 := by fun_prop
  have h4x1_one : Tendsto (fun x : ℝ ↦ 4 * x + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using (h4x1_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hratio_atTop : Tendsto (fun x : ℝ ↦ (4 * x + 1) / (3 * x)) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using h4x1_one.pos_mul_atTop zero_lt_one
      (tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h3x_zero h3x_pos))
  have hlog_part :
      Tendsto (fun x : ℝ ↦ (1 / (τC - τD)) * Real.log (3 * x / (4 * x + 1)))
        (𝓝[>] 0) atTop := by
    refine (Tendsto.const_mul_atTop (one_div_pos.mpr hΔ)
      (Real.tendsto_log_atTop.comp hratio_atTop)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    dsimp only [Function.comp_def]
    rw [show 3 * x / (4 * x + 1) = ((4 * x + 1) / (3 * x))⁻¹ by rw [inv_div],
      show 1 / (τC - τD) = -(1 / (τD - τC)) by rw [← neg_sub τD τC, div_neg], Real.log_inv]
    ring
  have hpow_zero :
      Tendsto (fun x : ℝ ↦ 3 * x * ((4 * x + 1) / (3 * x)) ^ (τC / (τC - τD)))
        (𝓝[>] 0) (𝓝 0) := by
    set α : ℝ := τC / (τD - τC)
    have h1α : 0 < 1 + α := by linarith [div_nonneg hτC hΔ.le]
    have hrpow1 : Tendsto (fun x : ℝ ↦ (3 * x) ^ (1 + α)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuous_rpow_const h1α.le).tendsto 0
      rw [Real.zero_rpow h1α.ne'] at h; exact h.comp h3x_zero
    have hrpow2 : Tendsto (fun x : ℝ ↦ (4 * x + 1) ^ (-α)) (𝓝[>] 0) (𝓝 1) := by
      have h := (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp h4x1_one
      simpa [Function.comp_def] using h
    have hprod : Tendsto (fun x : ℝ ↦ (3 * x) ^ (1 + α) * (4 * x + 1) ^ (-α))
        (𝓝[>] 0) (𝓝 0) := by simpa using hrpow1.mul hrpow2
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [mem_Ioi] at hx
    have h3x : 0 < 3 * x := by positivity
    have h4x1 : 0 < 4 * x + 1 := by linarith
    have hexp_eq : τC / (τC - τD) = -α := by simp only [α]; rw [← neg_sub τD τC, div_neg]
    rw [hexp_eq, Real.div_rpow h4x1.le h3x.le, div_eq_mul_inv, ← Real.rpow_neg h3x.le,
      neg_neg, Real.rpow_add h3x, Real.rpow_one]; ring
  have hrest : Tendsto
      (fun x : ℝ ↦ 1 - 3 * x * ((4 * x + 1) / (3 * x)) ^ (τC / (τC - τD))) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow_zero
  refine (hlog_part.atTop_add hrest).congr fun x ↦ ?_
  rw [prisonersDilemmaFun_def]; ring

/-- Refutation of the prose claim that $F(1) > 0$ for large $\tau_D$: for every fixed
$\tau_C \in \mathbb{R}$, $\lim_{\tau_D \to +\infty} F(\tau_C, \tau_D, 1) = -2$ (Section III.C). -/
theorem tendsto_prisonersDilemmaFun_one_atTop_tauD (τC : ℝ) :
    Tendsto (fun τD ↦ prisonersDilemmaFun τC τD 1) atTop (𝓝 (-2)) := by
  have hsub : Tendsto (fun τD : ℝ ↦ τD - τC) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-τC) tendsto_id
  have hinv : Tendsto (fun τD : ℝ ↦ 1 / (τC - τD)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (-1 : ℝ))).div_atTop hsub
    refine h.congr fun τD ↦ ?_
    rw [← neg_div_neg_eq, neg_neg, neg_sub]
  have hexp : Tendsto (fun τD : ℝ ↦ τC / (τC - τD)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := -τC)).div_atTop hsub
    refine h.congr fun τD ↦ ?_
    rw [← neg_div_neg_eq, neg_neg, neg_sub]
  have hlog : Tendsto (fun τD : ℝ ↦ (1 / (τC - τD)) * Real.log (5 / 3)) atTop (𝓝 0) := by
    simpa using hinv.mul_const (Real.log (5 / 3))
  have hrpow : Tendsto (fun τD : ℝ ↦ (5 / 3 : ℝ) ^ (τC / (τC - τD))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_const_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)).tendsto.comp hexp
  have hcomb : Tendsto
      (fun τD : ℝ ↦ 1 - (1 / (τC - τD)) * Real.log (5 / 3) -
        3 * (5 / 3 : ℝ) ^ (τC / (τC - τD)))
      atTop (𝓝 (-2)) := by
    rw [show (-2 : ℝ) = 1 - 0 - 3 * 1 by norm_num]
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub hlog).sub
      ((tendsto_const_nhds (x := (3 : ℝ))).mul hrpow)
  exact hcomb.congr fun τD ↦ (prisonersDilemmaFun_one τC τD).symm

/-- For every fixed $\tau_C \in \mathbb{R}$, $F(\tau_C, \tau_D, 1) < 0$ for all sufficiently large
$\tau_D$, directly refuting the prose assertion "$F(1) > 0$ if $\tau_D$ is sufficiently large"
(Section III.C). -/
theorem eventually_prisonersDilemmaFun_one_lt_zero (τC : ℝ) :
    ∀ᶠ τD in atTop, prisonersDilemmaFun τC τD 1 < 0 :=
  (tendsto_prisonersDilemmaFun_one_atTop_tauD τC).eventually
    (Iio_mem_nhds (by norm_num : (-2 : ℝ) < 0))

/-- Concrete witness refuting $F(1) > 0$ at $\tau_C = 0$: for all $\tau_D \ge 1$,
`prisonersDilemmaFun 0 τD 1 < 0`. -/
theorem prisonersDilemmaFun_zero_one_lt_zero {τD : ℝ} (hτD : 1 ≤ τD) :
    prisonersDilemmaFun 0 τD 1 < 0 := by
  rw [prisonersDilemmaFun_one, zero_sub, zero_div, Real.rpow_zero, mul_one,
    one_div, inv_neg, neg_mul, sub_neg_eq_add]
  have hlog_lt : Real.log (5 / 3) < 2 / 3 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 3)
      (by norm_num : (5 / 3 : ℝ) ≠ 1)]
  have hinv_le : τD⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hτD
  have hprod_lt : τD⁻¹ * Real.log (5 / 3) < 2 / 3 := by
    calc τD⁻¹ * Real.log (5 / 3) ≤ 1 * Real.log (5 / 3) :=
          mul_le_mul_of_nonneg_right hinv_le (Real.log_nonneg (by norm_num))
      _ = Real.log (5 / 3) := one_mul _
      _ < 2 / 3 := hlog_lt
  linarith

/-- Concrete witness refuting $F(1) > 0$ at $\tau_C = 1$: for all $\tau_D \ge 2$,
`prisonersDilemmaFun 1 τD 1 < 0`. -/
theorem prisonersDilemmaFun_one_one_lt_zero {τD : ℝ} (hτD : 2 ≤ τD) :
    prisonersDilemmaFun 1 τD 1 < 0 := by
  rw [prisonersDilemmaFun_one]
  have hΔ : 1 ≤ τD - 1 := by linarith
  have hinv_eq : -(1 / (1 - τD)) = (τD - 1)⁻¹ := by
    rw [← neg_sub τD 1, one_div, inv_neg, neg_neg]
  have hlog_lt : Real.log (5 / 3) < 2 / 3 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 3)
      (by norm_num : (5 / 3 : ℝ) ≠ 1)]
  have hterm1 : -(1 / (1 - τD) * Real.log (5 / 3)) < 2 / 3 := by
    rw [← neg_mul, hinv_eq]
    calc (τD - 1)⁻¹ * Real.log (5 / 3) ≤ 1 * Real.log (5 / 3) :=
          mul_le_mul_of_nonneg_right ((inv_le_one₀ (by linarith)).mpr hΔ)
            (Real.log_nonneg (by norm_num))
      _ = Real.log (5 / 3) := one_mul _
      _ < 2 / 3 := hlog_lt
  have hexp_ge : (-1 : ℝ) ≤ 1 / (1 - τD) := by
    rw [← neg_sub τD 1, div_neg, neg_le_neg_iff, one_div]
    exact (inv_le_one₀ (by linarith)).mpr hΔ
  have hrpow_ge : (3 / 5 : ℝ) ≤ (5 / 3 : ℝ) ^ (1 / (1 - τD)) := by
    calc (3 / 5 : ℝ) = (5 / 3 : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]; norm_num
      _ ≤ (5 / 3 : ℝ) ^ (1 / (1 - τD)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  linarith

/-! ### 2. Boundary curve $\tau_D^*(\tau_C^*)$ solving $F(1) = 0$ via the Lambert $W$ function -/

/-- The printed boundary curve formula from equation (21) (``) with a minus sign:
$\tau_D^{*,\mathrm{printed}}(\tau_C) =
\tau_C \left(1 - \frac{\ln(3/5)}{\ln(W_0(3\tau_C e^{\tau_C}) / (3\tau_C))}\right)$. -/
def pdBoundaryCurvePrinted (τC : ℝ) : ℝ :=
  τC * (1 - Real.log (3 / 5) / Real.log (Real.lambertW (3 * τC * Real.exp τC) / (3 * τC)))

/-- Definitional unfolding of `pdBoundaryCurvePrinted`. -/
theorem pdBoundaryCurvePrinted_def (τC : ℝ) :
    pdBoundaryCurvePrinted τC =
      τC * (1 - Real.log (3 / 5) /
        Real.log (Real.lambertW (3 * τC * Real.exp τC) / (3 * τC))) := by rfl

/-- The repaired boundary curve formula for equation (21) (``) solving
$F(1) = 0$ for $0 < \tau_C < \tau_D$: $\tau_D^*(\tau_C) =
\tau_C \left(1 + \frac{\ln(3/5)}{\ln(W_0(3\tau_C e^{\tau_C}) / (3\tau_C))}\right)$. -/
def pdBoundaryCurve (τC : ℝ) : ℝ :=
  τC * (1 + Real.log (3 / 5) / Real.log (Real.lambertW (3 * τC * Real.exp τC) / (3 * τC)))

/-- Definitional unfolding of `pdBoundaryCurve`. -/
theorem pdBoundaryCurve_def (τC : ℝ) :
    pdBoundaryCurve τC =
      τC * (1 + Real.log (3 / 5) /
        Real.log (Real.lambertW (3 * τC * Real.exp τC) / (3 * τC))) := by rfl

/-- Sandwich bounds $\tau_C < W_0(3\tau_C e^{\tau_C}) < \tau_C + \ln 3$ for all $\tau_C > 0$. -/
theorem lambertW_three_mul_exp_bounds {τC : ℝ} (hτC : 0 < τC) :
    τC < Real.lambertW (3 * τC * Real.exp τC) ∧
      Real.lambertW (3 * τC * Real.exp τC) < τC + Real.log 3 := by
  have harg_pos : 0 < 3 * τC * Real.exp τC := by positivity
  have hneg_le : -Real.exp (-1) ≤ 0 := by linarith [Real.exp_pos (-1)]
  have h1 : τC * Real.exp τC < 3 * τC * Real.exp τC := by
    linarith [show 0 < τC * Real.exp τC by positivity]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2 : 3 * τC * Real.exp τC < (τC + Real.log 3) * Real.exp (τC + Real.log 3) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    have hexp : 0 < Real.exp τC := Real.exp_pos τC; nlinarith
  refine ⟨?_, ?_⟩
  · nth_rw 1 [← Real.lambertW_mul_exp_self (by linarith : -1 ≤ τC)]
    exact Real.lambertW_strictMonoOn
      (hneg_le.trans (by positivity)) (hneg_le.trans harg_pos.le) h1
  · rw [← Real.lambertW_mul_exp_self (by linarith : -1 ≤ τC + Real.log 3)]
    exact Real.lambertW_strictMonoOn
      (hneg_le.trans harg_pos.le) (hneg_le.trans (by positivity)) h2

/-- Exponential quotient identity for $\tau_C > 0$:
$\frac{W_0(3\tau_C e^{\tau_C})}{3\tau_C} = e^{\tau_C - W_0(3\tau_C e^{\tau_C})}$. -/
theorem lambertW_div_three_mul_eq_exp {τC : ℝ} (hτC : 0 < τC) :
    Real.lambertW (3 * τC * Real.exp τC) / (3 * τC) =
      Real.exp (τC - Real.lambertW (3 * τC * Real.exp τC)) := by
  have harg_ge : -Real.exp (-1) ≤ 3 * τC * Real.exp τC := by
    linarith [Real.exp_pos (-1), show 0 < 3 * τC * Real.exp τC by positivity]
  have hW := Real.lambertW_mul_exp harg_ge
  rw [Real.exp_sub, div_eq_div_iff (by positivity) (Real.exp_ne_zero _)]; linarith

/-- Logarithmic simplification for $\tau_C > 0$:
$\ln\left(\frac{W_0(3\tau_C e^{\tau_C})}{3\tau_C}\right) =
\tau_C - W_0(3\tau_C e^{\tau_C}) < 0$. -/
theorem log_lambertW_div_three_mul_eq {τC : ℝ} (hτC : 0 < τC) :
    Real.log (Real.lambertW (3 * τC * Real.exp τC) / (3 * τC)) =
      τC - Real.lambertW (3 * τC * Real.exp τC) ∧
      τC - Real.lambertW (3 * τC * Real.exp τC) < 0 :=
  ⟨by rw [lambertW_div_three_mul_eq_exp hτC, Real.log_exp],
    by linarith [(lambertW_three_mul_exp_bounds hτC).1]⟩

/-- Explicit additive form of `pdBoundaryCurve τC` for $\tau_C > 0$:
$\mathrm{pdBoundaryCurve}\;\tau_C =
\tau_C + \frac{\tau_C \ln(5/3)}{W_0(3\tau_C e^{\tau_C}) - \tau_C}$. -/
theorem pdBoundaryCurve_eq_add_div {τC : ℝ} (hτC : 0 < τC) :
    pdBoundaryCurve τC =
      τC + Real.log (5 / 3) * τC / (Real.lambertW (3 * τC * Real.exp τC) - τC) := by
  rw [pdBoundaryCurve_def, (log_lambertW_div_three_mul_eq hτC).1,
    show (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv,
    show τC - Real.lambertW (3 * τC * Real.exp τC) =
      -(Real.lambertW (3 * τC * Real.exp τC) - τC) by ring,
    neg_div_neg_eq]; ring

/-- For every $\tau_C > 0$, $\tau_C < \mathrm{pdBoundaryCurve}\;\tau_C$. -/
theorem lt_pdBoundaryCurve {τC : ℝ} (hτC : 0 < τC) : τC < pdBoundaryCurve τC := by
  rw [pdBoundaryCurve_eq_add_div hτC]
  have hW : 0 < Real.lambertW (3 * τC * Real.exp τC) - τC := by
    linarith [(lambertW_three_mul_exp_bounds hτC).1]
  have hlog : 0 < Real.log (5 / 3) := Real.log_pos (by norm_num)
  linarith [show 0 < Real.log (5 / 3) * τC / (Real.lambertW (3 * τC * Real.exp τC) - τC) by
    positivity]

/-- For every $\tau_C > 0$, $\mathrm{pdBoundaryCurvePrinted}\;\tau_C < \tau_C$. -/
theorem pdBoundaryCurvePrinted_lt {τC : ℝ} (hτC : 0 < τC) : pdBoundaryCurvePrinted τC < τC := by
  have hsum : pdBoundaryCurvePrinted τC + pdBoundaryCurve τC = 2 * τC := by
    rw [pdBoundaryCurvePrinted_def, pdBoundaryCurve_def]; ring
  linarith [lt_pdBoundaryCurve hτC]

/-- Exact factorization of `prisonersDilemmaFun τC τD 1` for $0 < \tau_C < \tau_D$:
with $w = \tau_C + \frac{\ln(5/3) \tau_C}{\tau_D - \tau_C}$,
$F(1) = \frac{w e^w - 3\tau_C e^{\tau_C}}{\tau_C e^w}$. -/
theorem prisonersDilemmaFun_one_eq_div {τC τD : ℝ} (hτC : 0 < τC) (hτ : τC < τD) :
    let w := τC + Real.log (5 / 3) * τC / (τD - τC)
    prisonersDilemmaFun τC τD 1 =
      (w * Real.exp w - 3 * τC * Real.exp τC) / (τC * Real.exp w) := by
  intro w
  rw [prisonersDilemmaFun_one]
  have hΔ : 0 < τD - τC := sub_pos.mpr hτ
  have h1 : 1 - 1 / (τC - τD) * Real.log (5 / 3) = w / τC := by
    simp only [w]
    rw [show τC - τD = -(τD - τC) by ring, one_div, inv_neg]; field_simp [hτC.ne', hΔ.ne']; ring
  have hrpow : (5 / 3 : ℝ) ^ (τC / (τC - τD)) = Real.exp τC / Real.exp w := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5 / 3), ← Real.exp_sub]
    congr 1; simp only [w]
    rw [show τC - τD = -(τD - τC) by ring, div_neg]; field_simp [hΔ.ne']; ring
  rw [h1, hrpow]; field_simp [hτC.ne', Real.exp_ne_zero w]

/-- Exact solution of $F(1) = 0$ for $0 < \tau_C < \tau_D$:
`prisonersDilemmaFun τC τD 1 = 0` if and only if $\tau_D = \mathrm{pdBoundaryCurve}\;\tau_C$
(repaired equation (21), ``). -/
theorem prisonersDilemmaFun_one_eq_zero_iff {τC τD : ℝ} (hτC : 0 < τC) (hτ : τC < τD) :
    prisonersDilemmaFun τC τD 1 = 0 ↔ τD = pdBoundaryCurve τC := by
  rw [prisonersDilemmaFun_one_eq_div hτC hτ, pdBoundaryCurve_eq_add_div hτC]
  set k : ℝ := Real.log (5 / 3)
  set w : ℝ := τC + k * τC / (τD - τC)
  have hk : 0 < k := Real.log_pos (by norm_num)
  have hΔ : 0 < τD - τC := sub_pos.mpr hτ
  have hW_pos : 0 < Real.lambertW (3 * τC * Real.exp τC) - τC := by
    linarith [(lambertW_three_mul_exp_bounds hτC).1]
  have hw_ge : -1 ≤ w := by linarith [show 0 < k * τC / (τD - τC) by positivity]
  have harg_ge : -Real.exp (-1) ≤ 3 * τC * Real.exp τC := by
    linarith [Real.exp_pos (-1), show 0 < 3 * τC * Real.exp τC by positivity]
  rw [div_eq_zero_iff, or_iff_left (mul_ne_zero hτC.ne' (Real.exp_ne_zero w)), sub_eq_zero,
    ← Real.lambertW_eq_iff harg_ge hw_ge, eq_comm (a := Real.lambertW _)]
  simp only [w]
  have hadd : (τC + k * τC / (τD - τC) = Real.lambertW (3 * τC * Real.exp τC)) ↔
      k * τC / (τD - τC) = Real.lambertW (3 * τC * Real.exp τC) - τC :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hadd2 : (τD = τC + k * τC / (Real.lambertW (3 * τC * Real.exp τC) - τC)) ↔
      τD - τC = k * τC / (Real.lambertW (3 * τC * Real.exp τC) - τC) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hadd, hadd2, div_eq_iff hΔ.ne', eq_div_iff hW_pos.ne', mul_comm (τD - τC), eq_comm]

/-- For $0 < \tau_C < \tau_D$, `prisonersDilemmaFun τC τD 1 < 0` if and only if
$\mathrm{pdBoundaryCurve}\;\tau_C < \tau_D$. -/
theorem prisonersDilemmaFun_one_lt_zero_iff {τC τD : ℝ} (hτC : 0 < τC) (hτ : τC < τD) :
    prisonersDilemmaFun τC τD 1 < 0 ↔ pdBoundaryCurve τC < τD := by
  rw [prisonersDilemmaFun_one_eq_div hτC hτ, pdBoundaryCurve_eq_add_div hτC]
  set k : ℝ := Real.log (5 / 3)
  set w : ℝ := τC + k * τC / (τD - τC)
  have hk : 0 < k := Real.log_pos (by norm_num)
  have hΔ : 0 < τD - τC := sub_pos.mpr hτ
  have hW_pos : 0 < Real.lambertW (3 * τC * Real.exp τC) - τC := by
    linarith [(lambertW_three_mul_exp_bounds hτC).1]
  have hw_ge : -1 ≤ w := by linarith [show 0 < k * τC / (τD - τC) by positivity]
  have harg_ge : -Real.exp (-1) ≤ 3 * τC * Real.exp τC := by
    linarith [Real.exp_pos (-1), show 0 < 3 * τC * Real.exp τC by positivity]
  rw [div_lt_iff₀ (mul_pos hτC (Real.exp_pos w)), zero_mul, sub_lt_zero,
    ← not_le, ← Real.lambertW_le_iff harg_ge hw_ge, not_le]
  simp only [w]
  have hlt1 : (τC + k * τC / (τD - τC) < Real.lambertW (3 * τC * Real.exp τC)) ↔
      k * τC / (τD - τC) < Real.lambertW (3 * τC * Real.exp τC) - τC :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hlt2 : (τC + k * τC / (Real.lambertW (3 * τC * Real.exp τC) - τC) < τD) ↔
      k * τC / (Real.lambertW (3 * τC * Real.exp τC) - τC) < τD - τC :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hlt1, hlt2, div_lt_iff₀ hΔ, div_lt_iff₀ hW_pos, mul_comm (τD - τC)]

/-- For $0 < \tau_C < \tau_D$, `0 < prisonersDilemmaFun τC τD 1` if and only if
$\tau_D < \mathrm{pdBoundaryCurve}\;\tau_C$. -/
theorem zero_lt_prisonersDilemmaFun_one_iff {τC τD : ℝ} (hτC : 0 < τC) (hτ : τC < τD) :
    0 < prisonersDilemmaFun τC τD 1 ↔ τD < pdBoundaryCurve τC := by
  rw [← not_le, ← not_le]
  refine not_congr ?_
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, prisonersDilemmaFun_one_lt_zero_iff hτC hτ,
    prisonersDilemmaFun_one_eq_zero_iff hτC hτ, eq_comm (a := τD)]

/-- Concrete counterexample showing that the printed formula `pdBoundaryCurvePrinted` at
$\tau_C = 1$ gives $\tau_D^{*,\mathrm{printed}}(1) < 1$ and does not solve $F(1) = 0$. -/
theorem counterexample_pdBoundaryCurvePrinted :
    pdBoundaryCurvePrinted 1 < 1 ∧
      prisonersDilemmaFun 1 (pdBoundaryCurvePrinted 1) 1 ≠ 0 := by
  have hlt : pdBoundaryCurvePrinted 1 < 1 := pdBoundaryCurvePrinted_lt zero_lt_one
  refine ⟨hlt, ?_⟩
  rw [prisonersDilemmaFun_one]
  have hΔ : 0 < 1 - pdBoundaryCurvePrinted 1 := sub_pos.mpr hlt
  have hterm1 : 0 < (1 / (1 - pdBoundaryCurvePrinted 1)) * Real.log (5 / 3) :=
    mul_pos (one_div_pos.mpr hΔ) (Real.log_pos (by norm_num))
  have hrpow : 1 ≤ (5 / 3 : ℝ) ^ (1 / (1 - pdBoundaryCurvePrinted 1)) :=
    Real.one_le_rpow (by norm_num) (one_div_nonneg.mpr hΔ.le)
  linarith

/-! ### 3. Asymptotic slope as $\tau_C \to +\infty$ and limit as $\tau_C \to 0^+$ -/

/-- As $\tau_C \to +\infty$, $W_0(3\tau_C e^{\tau_C}) / \tau_C \to 1$. -/
theorem tendsto_lambertW_three_mul_exp_div_atTop :
    Tendsto (fun τC : ℝ ↦ Real.lambertW (3 * τC * Real.exp τC) / τC) atTop (𝓝 1) := by
  have hup : Tendsto (fun τC : ℝ ↦ 1 + Real.log 3 / τC) atTop (𝓝 1) := by
    have : Tendsto (fun τC : ℝ ↦ Real.log 3 / τC) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using tendsto_const_nhds.add this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τC hτC
    exact (one_le_div hτC).mpr (lambertW_three_mul_exp_bounds hτC).1.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τC hτC
    rw [div_le_iff₀ hτC,
      show (1 + Real.log 3 / τC) * τC = τC + Real.log 3 by field_simp [hτC.ne']]
    exact (lambertW_three_mul_exp_bounds hτC).2.le

/-- As $\tau_C \to +\infty$,
$\ln\left(\frac{W_0(3\tau_C e^{\tau_C})}{3\tau_C}\right) \to -\ln 3$. -/
theorem tendsto_log_lambertW_div_three_mul_atTop :
    Tendsto (fun τC : ℝ ↦ Real.log (Real.lambertW (3 * τC * Real.exp τC) / (3 * τC)))
      atTop (𝓝 (-Real.log 3)) := by
  have h2 : Tendsto (fun τC : ℝ ↦ Real.lambertW (3 * τC * Real.exp τC) / (3 * τC))
      atTop (𝓝 (1 / 3)) :=
    (tendsto_lambertW_three_mul_exp_div_atTop.div_const 3).congr fun _ ↦ by ring
  have h3 := (Real.continuousAt_log (by norm_num : (1 / 3 : ℝ) ≠ 0)).tendsto.comp h2
  have hlog13 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
  simpa [Function.comp_def, hlog13] using h3

/-- Asymptotic slope of the boundary curve as $\tau_C \to +\infty$
(repaired equation (22), ``):
$1 + \frac{\ln(3/5)}{\ln(W_0(3\tau_C e^{\tau_C}) / (3\tau_C))} =
\frac{\mathrm{pdBoundaryCurve}\;\tau_C}{\tau_C} \to \frac{\ln 5}{\ln 3}$. -/
theorem tendsto_pdBoundaryCurve_div_atTop :
    Tendsto
      (fun τC : ℝ ↦ 1 + Real.log (3 / 5) /
        Real.log (Real.lambertW (3 * τC * Real.exp τC) / (3 * τC)))
      atTop (𝓝 (Real.log 5 / Real.log 3)) := by
  have hlog3_ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1 : Tendsto
      (fun τC : ℝ ↦ 1 + Real.log (3 / 5) /
        Real.log (Real.lambertW (3 * τC * Real.exp τC) / (3 * τC)))
      atTop (𝓝 (1 + Real.log (3 / 5) / (-Real.log 3))) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div tendsto_log_lambertW_div_three_mul_atTop (neg_ne_zero.mpr hlog3_ne))
  have htarget : 1 + Real.log (3 / 5) / (-Real.log 3) = Real.log 5 / Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]; field_simp [hlog3_ne]; ring
  rwa [htarget] at h1

/-- The printed expression in equation (22) (``) with a minus sign
converges to $2 - \frac{\ln 5}{\ln 3} \neq \frac{\ln 5}{\ln 3}$ as $\tau_C \to +\infty$. -/
theorem tendsto_pdBoundaryCurvePrinted_div_atTop :
    Tendsto
      (fun τC : ℝ ↦ 1 - Real.log (3 / 5) /
        Real.log (Real.lambertW (3 * τC * Real.exp τC) / (3 * τC)))
      atTop (𝓝 (2 - Real.log 5 / Real.log 3)) ∧
      2 - Real.log 5 / Real.log 3 ≠ Real.log 5 / Real.log 3 := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_ne : Real.log 3 ≠ 0 := hlog3_pos.ne'
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto
        (fun τC : ℝ ↦ 1 - Real.log (3 / 5) /
          Real.log (Real.lambertW (3 * τC * Real.exp τC) / (3 * τC)))
        atTop (𝓝 (1 - Real.log (3 / 5) / (-Real.log 3))) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div tendsto_log_lambertW_div_three_mul_atTop
          (neg_ne_zero.mpr hlog3_ne))
    have htarget : 1 - Real.log (3 / 5) / (-Real.log 3) = 2 - Real.log 5 / Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num)]; field_simp [hlog3_ne]; ring
    rwa [htarget] at h1
  · have hgt1 : 1 < Real.log 5 / Real.log 3 :=
      (one_lt_div hlog3_pos).mpr (Real.log_lt_log (by norm_num) (by norm_num))
    linarith

/-- As $\tau_C \to 0^+$, the boundary curve `pdBoundaryCurve τC` converges to
$\frac{1}{2}\ln\frac{5}{3}$ (Section III.C). -/
theorem tendsto_pdBoundaryCurve_nhdsWithin_zero :
    Tendsto pdBoundaryCurve (𝓝[>] 0) (𝓝 ((1 / 2) * Real.log (5 / 3))) := by
  have harg_cont : Continuous fun τC : ℝ ↦ 3 * τC * Real.exp τC := by fun_prop
  have harg0 : Tendsto (fun τC : ℝ ↦ 3 * τC * Real.exp τC) (𝓝 0) (𝓝 0) := by
    simpa using harg_cont.tendsto 0
  have hW0 : Tendsto (fun τC : ℝ ↦ Real.lambertW (3 * τC * Real.exp τC)) (𝓝 0) (𝓝 0) := by
    have h := (Real.continuousAt_lambertW (by linarith [Real.exp_pos (-1)] : -Real.exp (-1) < 0))
      |>.tendsto.comp harg0
    simpa [Function.comp_def, Real.lambertW_zero] using h
  have hdiff0 : Tendsto
      (fun τC : ℝ ↦ τC - Real.lambertW (3 * τC * Real.exp τC)) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.tendsto (0 : ℝ)).sub hW0
  have h3exp_cont : Continuous fun u : ℝ ↦ 3 * Real.exp u - 1 := by fun_prop
  have hexp3 : Tendsto
      (fun τC : ℝ ↦ 3 * Real.exp (τC - Real.lambertW (3 * τC * Real.exp τC)) - 1)
      (𝓝 0) (𝓝 2) := by
    have h := (h3exp_cont.tendsto 0).comp hdiff0
    norm_num at h; simpa [Function.comp_def] using h
  have hlim_nhds : Tendsto
      (fun τC : ℝ ↦ τC + Real.log (5 / 3) /
        (3 * Real.exp (τC - Real.lambertW (3 * τC * Real.exp τC)) - 1))
      (𝓝 0) (𝓝 ((1 / 2) * Real.log (5 / 3))) := by
    have h := (continuous_id.tendsto (0 : ℝ)).add
      ((tendsto_const_nhds (x := Real.log (5 / 3))).div hexp3 (by norm_num : (2 : ℝ) ≠ 0))
    simpa [one_div, mul_comm, div_eq_inv_mul] using h
  refine (hlim_nhds.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τC hτC
  rw [mem_Ioi] at hτC; rw [pdBoundaryCurve_eq_add_div hτC]
  have hW_sub : Real.lambertW (3 * τC * Real.exp τC) - τC =
      (3 * Real.exp (τC - Real.lambertW (3 * τC * Real.exp τC)) - 1) * τC := by
    linarith [(div_eq_iff (by positivity : 3 * τC ≠ 0)).mp (lambertW_div_three_mul_eq_exp hτC)]
  rw [hW_sub, mul_div_mul_right _ _ hτC.ne']

/-! ### 4. Continuity, global strict anti-monotonicity, and full-quadrant root classification -/

/-- Continuity of `prisonersDilemmaFun τC τD` on $(0, \infty)$. -/
theorem continuousOn_prisonersDilemmaFun (τC τD : ℝ) :
    ContinuousOn (prisonersDilemmaFun τC τD) (Ioi 0) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ 3 * x / (4 * x + 1)) (Ioi 0) :=
    (continuousOn_const.mul continuousOn_id).div
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      (fun x hx ↦ by linarith [mem_Ioi.mp hx])
  have h2 : ContinuousOn (fun x : ℝ ↦ Real.log (3 * x / (4 * x + 1))) (Ioi 0) :=
    Real.continuousOn_log.comp h1 fun x hx ↦ by
      rw [mem_compl_singleton_iff]; have : 0 < x := mem_Ioi.mp hx; positivity
  have h3 : ContinuousOn (fun x : ℝ ↦ (4 * x + 1) / (3 * x)) (Ioi 0) :=
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const).div
      (continuousOn_const.mul continuousOn_id) (fun x hx ↦ by linarith [mem_Ioi.mp hx])
  have h4 : ContinuousOn
      (fun x : ℝ ↦ ((4 * x + 1) / (3 * x)) ^ (τC / (τC - τD))) (Ioi 0) :=
    ContinuousOn.rpow_const h3 fun x hx ↦ Or.inl <| by
      have : 0 < x := mem_Ioi.mp hx; positivity
  exact ContinuousOn.congr
    (((continuousOn_const.mul h2).add continuousOn_const).sub
      ((continuousOn_const.mul continuousOn_id).mul h4))
    (fun x _ ↦ prisonersDilemmaFun_def τC τD x)

/-- For every pair of delays with $0 \le \tau_C < \tau_D$, `prisonersDilemmaFun τC τD` is
strictly decreasing on $(0, \infty)$ (Section III.C). -/
theorem strictAntiOn_prisonersDilemmaFun_of_lt
    {τC τD : ℝ} (hτC : 0 ≤ τC) (hτ : τC < τD) :
    StrictAntiOn (prisonersDilemmaFun τC τD) (Ioi 0) := by
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  set Δ : ℝ := τD - τC
  set α : ℝ := τC / Δ
  have hΔ : 0 < Δ := sub_pos.mpr hτ
  have hα : 0 ≤ α := div_nonneg hτC hΔ.le
  have hrew : ∀ z : ℝ, 0 < z →
      prisonersDilemmaFun τC τD z =
        (1 / Δ) * Real.log ((4 * z + 1) / (3 * z)) + 1 -
          3 * z * (3 * z / (4 * z + 1)) ^ α := by
    intro z hz
    rw [prisonersDilemmaFun_def]
    have h3z : 0 < 3 * z := by positivity
    have h4z1 : 0 < 4 * z + 1 := by linarith
    have hinv_ratio : 3 * z / (4 * z + 1) = ((4 * z + 1) / (3 * z))⁻¹ := by rw [inv_div]
    have hlog : (1 / (τC - τD)) * Real.log (3 * z / (4 * z + 1)) =
        (1 / Δ) * Real.log ((4 * z + 1) / (3 * z)) := by
      rw [hinv_ratio, Real.log_inv, show τC - τD = -Δ by simp only [Δ]; ring, one_div, inv_neg]
      ring
    have hexp : τC / (τC - τD) = -α := by
      simp only [α, Δ]; rw [← neg_sub τD τC, div_neg]
    have hrpow : ((4 * z + 1) / (3 * z)) ^ (τC / (τC - τD)) = (3 * z / (4 * z + 1)) ^ α := by
      rw [hexp, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [hlog, hrpow]
  rw [hrew x hx, hrew y hy]
  have hfrac_gt : (4 * y + 1) / (3 * y) < (4 * x + 1) / (3 * x) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hterm1 : (1 / Δ) * Real.log ((4 * y + 1) / (3 * y)) <
      (1 / Δ) * Real.log ((4 * x + 1) / (3 * x)) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) hfrac_gt) (one_div_pos.mpr hΔ)
  have hratio_lt : 3 * x / (4 * x + 1) < 3 * y / (4 * y + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hrpow_le : (3 * x / (4 * x + 1)) ^ α ≤ (3 * y / (4 * y + 1)) ^ α :=
    Real.rpow_le_rpow (by positivity) hratio_lt.le hα
  have hrpow_x_pos : 0 < (3 * x / (4 * x + 1)) ^ α := Real.rpow_pos_of_pos (by positivity) α
  have hterm2 : 3 * x * (3 * x / (4 * x + 1)) ^ α < 3 * y * (3 * y / (4 * y + 1)) ^ α := by
    calc 3 * x * (3 * x / (4 * x + 1)) ^ α
        < 3 * y * (3 * x / (4 * x + 1)) ^ α :=
          mul_lt_mul_of_pos_right (by linarith) hrpow_x_pos
      _ ≤ 3 * y * (3 * y / (4 * y + 1)) ^ α :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  linarith

/-- Whenever $0 < \tau_C < \tau_D$ and $\tau_D > \mathrm{pdBoundaryCurve}\;\tau_C$ (so
$(\tau_C, \tau_D)$ lies above the boundary curve $\tau_D^*(\tau_C^*)$), there exists an interior
stationary frequency $\bar x \in (0, 1)$ with `prisonersDilemmaFun τC τD xBar = 0`
(Section III.C). -/
theorem exists_interior_root_prisonersDilemmaFun
    {τC τD : ℝ} (hτC : 0 < τC) (hbd : pdBoundaryCurve τC < τD) :
    ∃ xBar ∈ Ioo 0 1, prisonersDilemmaFun τC τD xBar = 0 := by
  have hτ : τC < τD := lt_trans (lt_pdBoundaryCurve hτC) hbd
  have hF1 : prisonersDilemmaFun τC τD 1 < 0 :=
    (prisonersDilemmaFun_one_lt_zero_iff hτC hτ).mpr hbd
  have hev_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < prisonersDilemmaFun τC τD x :=
    (tendsto_prisonersDilemmaFun_nhdsWithin_zero_atTop hτC.le hτ).eventually_gt_atTop 0
  have hev_Ioo : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)] with x hx0 hx1
    exact ⟨hx0, hx1⟩
  obtain ⟨x₀, hx₀_pos_F, hx₀_Ioo⟩ := (hev_pos.and hev_Ioo).exists
  have hcont : ContinuousOn (prisonersDilemmaFun τC τD) (Icc x₀ 1) :=
    (continuousOn_prisonersDilemmaFun τC τD).mono fun x hx ↦ lt_of_lt_of_le hx₀_Ioo.1 hx.1
  obtain ⟨xBar, hxBar_Ioo, hFxBar⟩ :=
    intermediate_value_Ioo' hx₀_Ioo.2.le hcont ⟨hF1, hx₀_pos_F⟩
  exact ⟨xBar, ⟨lt_trans hx₀_Ioo.1 hxBar_Ioo.1, hxBar_Ioo.2⟩, hFxBar⟩

/-- Complete classification of interior roots in $(0, 1)$ across the off-diagonal nonnegative
delay quadrant ($0 < \tau_C$, $0 \le \tau_D$, $\tau_C \neq \tau_D$): a unique interior root
exists if and only if $\mathrm{pdBoundaryCurve}\;\tau_C < \tau_D$ (Section III.C). -/
theorem existsUnique_interior_root_prisonersDilemmaFun_iff
    {τC τD : ℝ} (hτC : 0 < τC) (hτD : 0 ≤ τD) (hne : τC ≠ τD) :
    (∃! xBar : ℝ, xBar ∈ Ioo 0 1 ∧ prisonersDilemmaFun τC τD xBar = 0) ↔
      pdBoundaryCurve τC < τD := by
  constructor
  · rintro ⟨xBar, ⟨hxBar, hFx⟩, _⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hF1 : prisonersDilemmaFun τC τD 1 < 0 := by
        linarith [(strictAntiOn_prisonersDilemmaFun_of_lt hτC.le hlt)
          hxBar.1 zero_lt_one hxBar.2]
      exact (prisonersDilemmaFun_one_lt_zero_iff hτC hlt).mp hF1
    · exact False.elim (prisonersDilemmaFun_ne_zero_of_lt hτD hgt ⟨hxBar.1, hxBar.2.le⟩ hFx)
  · intro hbd
    have hτ : τC < τD := lt_trans (lt_pdBoundaryCurve hτC) hbd
    obtain ⟨xBar, hxBar, hFx⟩ := exists_interior_root_prisonersDilemmaFun hτC hbd
    refine ⟨xBar, ⟨hxBar, hFx⟩, fun y ⟨hy, hFy⟩ ↦ ?_⟩
    exact (strictAntiOn_prisonersDilemmaFun_of_lt hτC.le hτ).injOn
      hy.1 hxBar.1 (hFy.trans hFx.symm)

/-- Complete classification of roots in $(0, 1]$ for $0 < \tau_C < \tau_D$: a unique root in
$(0, 1]$ exists if and only if $\mathrm{pdBoundaryCurve}\;\tau_C \le \tau_D$ (Section III.C). -/
theorem existsUnique_Ioc_root_prisonersDilemmaFun_iff
    {τC τD : ℝ} (hτC : 0 < τC) (hτ : τC < τD) :
    (∃! xBar : ℝ, xBar ∈ Ioc 0 1 ∧ prisonersDilemmaFun τC τD xBar = 0) ↔
      pdBoundaryCurve τC ≤ τD := by
  constructor
  · rintro ⟨xBar, ⟨hxBar, hFx⟩, _⟩
    have hF1 : prisonersDilemmaFun τC τD 1 ≤ 0 := by
      have hle := (strictAntiOn_prisonersDilemmaFun_of_lt hτC.le hτ).antitoneOn
        hxBar.1 zero_lt_one hxBar.2
      linarith
    rcases lt_or_eq_of_le hF1 with hlt | heq
    · exact ((prisonersDilemmaFun_one_lt_zero_iff hτC hτ).mp hlt).le
    · exact ((prisonersDilemmaFun_one_eq_zero_iff hτC hτ).mp heq).symm.le
  · intro hbd
    rcases eq_or_lt_of_le hbd with hEq | hLt
    · have hF1 : prisonersDilemmaFun τC τD 1 = 0 :=
        (prisonersDilemmaFun_one_eq_zero_iff hτC hτ).mpr hEq.symm
      refine ⟨1, ⟨⟨zero_lt_one, le_rfl⟩, hF1⟩, fun y ⟨hy, hFy⟩ ↦ ?_⟩
      exact (strictAntiOn_prisonersDilemmaFun_of_lt hτC.le hτ).injOn
        hy.1 zero_lt_one (hFy.trans hF1.symm)
    · obtain ⟨xBar, ⟨hxBar, hFx⟩, _⟩ :=
        (existsUnique_interior_root_prisonersDilemmaFun_iff hτC
          (le_trans hτC.le hτ.le) hτ.ne).mpr hLt
      refine ⟨xBar, ⟨⟨hxBar.1, hxBar.2.le⟩, hFx⟩, fun y ⟨hy, hFy⟩ ↦ ?_⟩
      exact (strictAntiOn_prisonersDilemmaFun_of_lt hτC.le hτ).injOn
        hy.1 hxBar.1 (hFy.trans hFx.symm)

/-- Equivalence of the full-quadrant classification in terms of the general stationary function
`stationaryFun prisonersDilemmaMatrix`. -/
theorem existsUnique_interior_root_stationaryFun_prisonersDilemmaMatrix_iff
    {τC τD : ℝ} (hτC : 0 < τC) (hτD : 0 ≤ τD) (hne : τC ≠ τD) :
    (∃! xBar : ℝ, xBar ∈ Ioo 0 1 ∧ stationaryFun prisonersDilemmaMatrix τC τD xBar = 0) ↔
      pdBoundaryCurve τC < τD := by
  rw [← existsUnique_interior_root_prisonersDilemmaFun_iff hτC hτD hne]
  refine existsUnique_congr fun xBar ↦ ?_
  constructor <;> rintro ⟨hxBar, hFx⟩
  · exact ⟨hxBar, by
      rwa [← stationaryFun_prisonersDilemmaMatrix_eq_prisonersDilemmaFun hne hxBar.1]⟩
  · exact ⟨hxBar, by
      rwa [stationaryFun_prisonersDilemmaMatrix_eq_prisonersDilemmaFun hne hxBar.1]⟩

/-! ### 5. Zero-cooperation-delay case $\tau_C = 0$ -/

/-- For $\tau_C = 0$, `prisonersDilemmaFun 0 τD x` simplifies to
$\frac{1}{\tau_D} \ln\frac{4x + 1}{3x} + 1 - 3x$ (Section III.C, eq. (23), ``). -/
theorem prisonersDilemmaFun_zero_tauC (τD x : ℝ) :
    prisonersDilemmaFun 0 τD x =
      (1 / τD) * Real.log ((4 * x + 1) / (3 * x)) + 1 - 3 * x := by
  rw [prisonersDilemmaFun_def, zero_sub, zero_div, Real.rpow_zero, mul_one,
    show 3 * x / (4 * x + 1) = ((4 * x + 1) / (3 * x))⁻¹ by rw [inv_div], Real.log_inv]; ring

/-- For $\tau_C = 0$ and $\tau_D > 0$, `prisonersDilemmaFun 0 τD` is strictly decreasing on
$(0, \infty)$ (Section III.C). -/
theorem strictAntiOn_prisonersDilemmaFun_zero_tauC {τD : ℝ} (hτD : 0 < τD) :
    StrictAntiOn (prisonersDilemmaFun 0 τD) (Ioi 0) :=
  strictAntiOn_prisonersDilemmaFun_of_lt le_rfl hτD

/-- Any positive root $x \in (0, 1]$ of `prisonersDilemmaFun 0 τD x = 0` with $\tau_D > 0$
satisfies $1 / 3 < x$ (Section III.C, Figure 4 Panel B). -/
theorem one_third_lt_of_prisonersDilemmaFun_zero_tauC_eq_zero
    {τD x : ℝ} (hτD : 0 < τD) (hx : 0 < x) (hF : prisonersDilemmaFun 0 τD x = 0) :
    1 / 3 < x := by
  rw [prisonersDilemmaFun_zero_tauC] at hF
  have hlog : 0 < (1 / τD) * Real.log ((4 * x + 1) / (3 * x)) :=
    mul_pos (one_div_pos.mpr hτD) (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith)))
  linarith

/-- For $\tau_C = 0$ and $\tau_D > 0$, there exists a unique interior root $\bar x \in (0, 1)$ of
$\frac{1}{\tau_D} \ln\frac{4x + 1}{3x} + 1 - 3x = 0$ (Section III.C, eq. (24),
``) if and only if $\frac{1}{2}\ln\frac{5}{3} < \tau_D$. -/
theorem existsUnique_root_prisonersDilemmaFun_zero_tauC_Ioo_iff {τD : ℝ} (hτD : 0 < τD) :
    (∃! x : ℝ, x ∈ Ioo 0 1 ∧ prisonersDilemmaFun 0 τD x = 0) ↔
      (1 / 2) * Real.log (5 / 3) < τD := by
  have hF1 : prisonersDilemmaFun 0 τD 1 = (1 / τD) * Real.log (5 / 3) - 2 := by
    rw [prisonersDilemmaFun_zero_tauC τD 1]; norm_num; ring
  have hF1_lt_iff : prisonersDilemmaFun 0 τD 1 < 0 ↔ (1 / 2) * Real.log (5 / 3) < τD := by
    rw [hF1, sub_lt_zero, one_div, inv_mul_lt_iff₀ hτD]; constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨x, ⟨hxIoo, hFx⟩, _⟩
    rw [← hF1_lt_iff]
    linarith [(strictAntiOn_prisonersDilemmaFun_zero_tauC hτD) hxIoo.1 zero_lt_one hxIoo.2]
  · intro hτD_gt
    have hF1_lt : prisonersDilemmaFun 0 τD 1 < 0 := hF1_lt_iff.mpr hτD_gt
    have hF13_pos : 0 < prisonersDilemmaFun 0 τD (1 / 3) := by
      rw [prisonersDilemmaFun_zero_tauC τD (1 / 3),
        show (4 * (1 / 3 : ℝ) + 1) / (3 * (1 / 3)) = 7 / 3 by norm_num]
      linarith [mul_pos (one_div_pos.mpr hτD) (Real.log_pos (by norm_num : (1 : ℝ) < 7 / 3))]
    have hcont : ContinuousOn (prisonersDilemmaFun 0 τD) (Icc (1 / 3) 1) :=
      (continuousOn_prisonersDilemmaFun 0 τD).mono fun x hx ↦
        mem_Ioi.mpr (lt_of_lt_of_le (by norm_num) hx.1)
    obtain ⟨x, hxIoo, hFx⟩ := intermediate_value_Ioo' (by norm_num) hcont ⟨hF1_lt, hF13_pos⟩
    have hx_mem : x ∈ Ioo 0 1 := ⟨by linarith [hxIoo.1], hxIoo.2⟩
    refine ⟨x, ⟨hx_mem, hFx⟩, fun y ⟨hy_mem, hFy⟩ ↦ ?_⟩
    exact (strictAntiOn_prisonersDilemmaFun_zero_tauC hτD).injOn
      hy_mem.1 hx_mem.1 (hFy.trans hFx.symm)

/-- For $\tau_C = 0$ and $\tau_D > 0$, there exists a unique root $\bar x \in (0, 1]$ of
`prisonersDilemmaFun 0 τD x = 0` if and only if $\frac{1}{2}\ln\frac{5}{3} \le \tau_D$
(Section III.C). -/
theorem existsUnique_root_prisonersDilemmaFun_zero_tauC_Ioc_iff {τD : ℝ} (hτD : 0 < τD) :
    (∃! x : ℝ, x ∈ Ioc 0 1 ∧ prisonersDilemmaFun 0 τD x = 0) ↔
      (1 / 2) * Real.log (5 / 3) ≤ τD := by
  have hF1 : prisonersDilemmaFun 0 τD 1 = (1 / τD) * Real.log (5 / 3) - 2 := by
    rw [prisonersDilemmaFun_zero_tauC τD 1]; norm_num; ring
  have hF1_le_iff : prisonersDilemmaFun 0 τD 1 ≤ 0 ↔ (1 / 2) * Real.log (5 / 3) ≤ τD := by
    rw [hF1, sub_nonpos, one_div, inv_mul_le_iff₀ hτD]; constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨x, ⟨hxIoc, hFx⟩, _⟩
    rw [← hF1_le_iff]
    linarith [(strictAntiOn_prisonersDilemmaFun_zero_tauC hτD).antitoneOn
      hxIoc.1 zero_lt_one hxIoc.2]
  · intro hτD_ge
    rcases eq_or_lt_of_le hτD_ge with hEq | hLt
    · have hF1_zero : prisonersDilemmaFun 0 τD 1 = 0 := by
        rw [hF1, ← hEq]
        have hlog : Real.log (5 / 3) ≠ 0 := (Real.log_pos (by norm_num)).ne'
        field_simp [hlog]; ring
      refine ⟨1, ⟨⟨zero_lt_one, le_rfl⟩, hF1_zero⟩, fun y ⟨hy_mem, hFy⟩ ↦ ?_⟩
      exact (strictAntiOn_prisonersDilemmaFun_zero_tauC hτD).injOn
        hy_mem.1 zero_lt_one (hFy.trans hF1_zero.symm)
    · obtain ⟨x, ⟨hxIoo, hFx⟩, _⟩ :=
        (existsUnique_root_prisonersDilemmaFun_zero_tauC_Ioo_iff hτD).mpr hLt
      refine ⟨x, ⟨⟨hxIoo.1, hxIoo.2.le⟩, hFx⟩, fun y ⟨hyIoc, hFy⟩ ↦ ?_⟩
      exact (strictAntiOn_prisonersDilemmaFun_zero_tauC hτD).injOn
        hyIoc.1 hxIoo.1 (hFy.trans hFx.symm)

/-! ### 6. Numerical enclosures, Figure 4 Panel A ($\tau_D = 1$) threshold, and non-vacuity -/

private lemma log_five_thirds_gt : (5108256235 / 10000000000 : ℝ) < Real.log (5 / 3) := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [Real.log_five_gt_d9, Real.log_three_lt_d9]

private lemma log_five_thirds_lt : Real.log (5 / 3) < (5108256241 / 10000000000 : ℝ) := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [Real.log_five_lt_d9, Real.log_three_gt_d9]

/-- Rational enclosure $\frac{\ln 5}{\ln 3} \in (1.464, 1.465)$ for the asymptotic boundary-curve
slope in equation (22) (``). -/
theorem log_five_div_log_three_mem_Ioo :
    Real.log 5 / Real.log 3 ∈ Ioo (1464 / 1000 : ℝ) (1465 / 1000) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hlog3]
    linarith [Real.log_five_gt_d9, Real.log_three_lt_d9]
  · rw [div_lt_iff₀ hlog3]
    linarith [Real.log_five_lt_d9, Real.log_three_gt_d9]

/-- Rational enclosure $\frac{1}{2}\ln\frac{5}{3} \in (0.255, 0.256)$ for the $\tau_C = 0$
intercept of the boundary curve (Section III.C). -/
theorem half_log_five_thirds_mem_Ioo :
    (1 / 2 : ℝ) * Real.log (5 / 3) ∈ Ioo (255 / 1000 : ℝ) (256 / 1000) :=
  ⟨by linarith [log_five_thirds_gt], by linarith [log_five_thirds_lt]⟩

/-- Fine rational enclosure $\frac{1}{2}\ln\frac{5}{3} \in (0.2554, 0.2555)$ matching the
threshold reported in the Figure 4 Panel B caption. -/
theorem half_log_five_thirds_mem_Ioo_fine :
    (1 / 2 : ℝ) * Real.log (5 / 3) ∈ Ioo (2554 / 10000 : ℝ) (2555 / 10000) :=
  ⟨by linarith [log_five_thirds_gt], by linarith [log_five_thirds_lt]⟩

private lemma prisonersDilemmaFun_one_left_eq {τC : ℝ} (hτC : τC < 1) :
    prisonersDilemmaFun τC 1 1 =
      1 + Real.log (5 / 3) / (1 - τC) - 3 * (3 / 5 : ℝ) ^ (τC / (1 - τC)) := by
  rw [prisonersDilemmaFun_one]
  have hΔ : 0 < 1 - τC := sub_pos.mpr hτC
  have hinv : -(1 / (τC - 1) * Real.log (5 / 3)) = Real.log (5 / 3) / (1 - τC) := by
    rw [show τC - 1 = -(1 - τC) by ring, one_div, inv_neg]; ring
  have hrpow : (5 / 3 : ℝ) ^ (τC / (τC - 1)) = (3 / 5 : ℝ) ^ (τC / (1 - τC)) := by
    rw [show τC / (τC - 1) = -(τC / (1 - τC)) by rw [← neg_sub 1 τC, div_neg],
      Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
    norm_num
  rw [← hinv, hrpow]; ring

/-- On $\tau_C \in [0, 1)$ with $\tau_D = 1$, the endpoint value $\tau_C \mapsto F(\tau_C, 1, 1)$
is strictly increasing. -/
theorem strictMonoOn_prisonersDilemmaFun_one_left :
    StrictMonoOn (fun τC ↦ prisonersDilemmaFun τC 1 1) (Ico 0 1) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  rw [mem_Ico] at hτ₁ hτ₂
  dsimp only
  rw [prisonersDilemmaFun_one_left_eq hτ₁.2, prisonersDilemmaFun_one_left_eq hτ₂.2]
  have hΔ₁ : 0 < 1 - τ₁ := sub_pos.mpr hτ₁.2
  have hΔ₂ : 0 < 1 - τ₂ := sub_pos.mpr hτ₂.2
  have hinv_lt : 1 / (1 - τ₁) < 1 / (1 - τ₂) := one_div_lt_one_div_of_lt hΔ₂ (by linarith)
  have hlog_lt : Real.log (5 / 3) / (1 - τ₁) < Real.log (5 / 3) / (1 - τ₂) := by
    simpa [div_eq_mul_inv, mul_comm] using
      mul_lt_mul_of_pos_left hinv_lt (Real.log_pos (by norm_num))
  have hexp_lt : τ₁ / (1 - τ₁) < τ₂ / (1 - τ₂) := by
    have h1 : τ₁ / (1 - τ₁) = 1 / (1 - τ₁) - 1 := by field_simp [hΔ₁.ne']; ring
    have h2 : τ₂ / (1 - τ₂) = 1 / (1 - τ₂) - 1 := by field_simp [hΔ₂.ne']; ring
    linarith
  have hrpow_lt : (3 / 5 : ℝ) ^ (τ₂ / (1 - τ₂)) < (3 / 5 : ℝ) ^ (τ₁ / (1 - τ₁)) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hexp_lt
  linarith

/-- On $\tau_C \in [0, 1)$ with $\tau_D = 1$, the endpoint function
$\tau_C \mapsto F(\tau_C, 1, 1)$ is continuous. -/
theorem continuousOn_prisonersDilemmaFun_one_left :
    ContinuousOn (fun τC ↦ prisonersDilemmaFun τC 1 1) (Ico 0 1) := by
  have hne : ∀ τC ∈ Ico (0 : ℝ) 1, τC - 1 ≠ 0 := fun τC h ↦ (sub_ne_zero.mpr h.2.ne)
  have hcont1 : ContinuousOn (fun τC : ℝ ↦ 1 - (1 / (τC - 1)) * Real.log (5 / 3)) (Ico 0 1) :=
    continuousOn_const.sub
      ((continuousOn_const.div (continuousOn_id.sub continuousOn_const) hne).mul
        continuousOn_const)
  have hcont_exp : ContinuousOn (fun τC : ℝ ↦ τC / (τC - 1)) (Ico 0 1) :=
    continuousOn_id.div (continuousOn_id.sub continuousOn_const) hne
  have hcont2 : ContinuousOn (fun τC : ℝ ↦ 3 * (5 / 3 : ℝ) ^ (τC / (τC - 1))) (Ico 0 1) :=
    continuousOn_const.mul
      (continuousOn_const.rpow hcont_exp (fun _ _ ↦ Or.inl (by norm_num)))
  exact (hcont1.sub hcont2).congr fun τC _ ↦ by
    rw [Pi.sub_apply]
    exact prisonersDilemmaFun_one τC 1

/-- At $\tau_C = 0.459$ and $\tau_D = 1$, $F(0.459, 1, 1) < 0$. -/
theorem prisonersDilemmaFun_459_one_lt_zero :
    prisonersDilemmaFun (459 / 1000) 1 1 < 0 := by
  rw [prisonersDilemmaFun_one_left_eq (by norm_num)]
  set y : ℝ := (459 / 541 : ℝ) * Real.log (5 / 3)
  have hy_lt : y < 4334 / 10000 := by
    dsimp only [y]
    linarith [log_five_thirds_lt]
  have hexp_bound := Real.exp_bound' (x := (4334 / 10000 : ℝ)) (by norm_num) (by norm_num)
    (n := 6) (by norm_num)
  have hexp_num :
      (∑ m ∈ Finset.range 6, (4334 / 10000 : ℝ) ^ m / m.factorial) +
        (4334 / 10000 : ℝ) ^ 6 * ((6 : ℕ) + 1) / ((6 : ℕ).factorial * (6 : ℕ)) <
        154251 / 100000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_y_lt : Real.exp y < 154251 / 100000 :=
    (Real.exp_le_exp.mpr hy_lt.le).trans_lt (hexp_bound.trans_lt hexp_num)
  have hrpow_eq : (3 / 5 : ℝ) ^ ((459 / 1000 : ℝ) / (1 - 459 / 1000)) = (Real.exp y)⁻¹ := by
    rw [show (459 / 1000 : ℝ) / (1 - 459 / 1000) = 459 / 541 by norm_num,
      show (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hinv_gt : 100000 / 154251 < (Real.exp y)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos y)]
    simpa using hexp_y_lt
  have hterm1 : Real.log (5 / 3) / (1 - (459 / 1000 : ℝ)) < 94423 / 100000 := by
    have h1 : Real.log (5 / 3) / (1 - (459 / 1000 : ℝ)) =
        (1000 / 541 : ℝ) * Real.log (5 / 3) := by ring
    rw [h1]
    linarith [log_five_thirds_lt]
  rw [hrpow_eq]
  linarith

/-- At $\tau_C = 0.460$ and $\tau_D = 1$, $0 < F(0.460, 1, 1)$. -/
theorem zero_lt_prisonersDilemmaFun_460_one :
    0 < prisonersDilemmaFun (460 / 1000) 1 1 := by
  rw [prisonersDilemmaFun_one_left_eq (by norm_num)]
  set y : ℝ := (23 / 27 : ℝ) * Real.log (5 / 3)
  have hy_gt : 4351 / 10000 < y := by
    dsimp only [y]
    linarith [log_five_thirds_gt]
  have hsum_le := Real.sum_le_exp_of_nonneg (x := (4351 / 10000 : ℝ)) (by norm_num) 4
  have hsum_gt : (15434 / 10000 : ℝ) <
      ∑ i ∈ Finset.range 4, (4351 / 10000 : ℝ) ^ i / i.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_y_gt : (15434 / 10000 : ℝ) < Real.exp y :=
    hsum_gt.trans_le (hsum_le.trans (Real.exp_le_exp.mpr hy_gt.le))
  have hrpow_eq : (3 / 5 : ℝ) ^ ((460 / 1000 : ℝ) / (1 - 460 / 1000)) = (Real.exp y)⁻¹ := by
    rw [show (460 / 1000 : ℝ) / (1 - 460 / 1000) = 23 / 27 by norm_num,
      show (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hinv_lt : (Real.exp y)⁻¹ < 10000 / 15434 := by
    rw [inv_lt_comm₀ (Real.exp_pos y) (by norm_num)]
    simpa using hexp_y_gt
  have hterm1 : (94592 / 100000 : ℝ) < Real.log (5 / 3) / (1 - (460 / 1000 : ℝ)) := by
    have h1 : Real.log (5 / 3) / (1 - (460 / 1000 : ℝ)) = (50 / 27 : ℝ) * Real.log (5 / 3) := by
      ring
    rw [h1]
    linarith [log_five_thirds_gt]
  rw [hrpow_eq]
  linarith

/-- At $\tau_C = 0.459$, the boundary curve satisfies $\tau_D^*(0.459) < 1$ (Figure 4 Panel A). -/
theorem pdBoundaryCurve_459_lt_one : pdBoundaryCurve (459 / 1000) < 1 :=
  (prisonersDilemmaFun_one_lt_zero_iff (by norm_num) (by norm_num)).mp
    prisonersDilemmaFun_459_one_lt_zero

/-- At $\tau_C = 0.460$, the boundary curve satisfies $1 < \tau_D^*(0.460)$ (Figure 4 Panel A). -/
theorem one_lt_pdBoundaryCurve_460 : 1 < pdBoundaryCurve (460 / 1000) :=
  (zero_lt_prisonersDilemmaFun_one_iff (by norm_num) (by norm_num)).mp
    zero_lt_prisonersDilemmaFun_460_one

private theorem exists_pdCritTauCAtOne_Ioo :
    ∃ τC ∈ Ioo (459 / 1000 : ℝ) (460 / 1000), prisonersDilemmaFun τC 1 1 = 0 := by
  have hsub : Icc (459 / 1000 : ℝ) (460 / 1000) ⊆ Ico 0 1 := fun τ h ↦
    ⟨by linarith [h.1], by linarith [h.2]⟩
  exact intermediate_value_Ioo (by norm_num) (continuousOn_prisonersDilemmaFun_one_left.mono hsub)
    ⟨prisonersDilemmaFun_459_one_lt_zero, zero_lt_prisonersDilemmaFun_460_one⟩

/-- Existence and uniqueness of the critical cooperation delay $\tau_C^* \in [0, 1)$ at
$\tau_D = 1$ solving $F(\tau_C^*, 1, 1) = 0$ (Section III.C, Figure 4 Panel A). -/
theorem existsUnique_pdCritTauCAtOne :
    ∃! τC : ℝ, τC ∈ Ico 0 1 ∧ prisonersDilemmaFun τC 1 1 = 0 := by
  obtain ⟨τ₀, hτ₀_Ioo, hτ₀_eq⟩ := exists_pdCritTauCAtOne_Ioo
  have hτ₀_Ico : τ₀ ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hτ₀_Ioo.1], by linarith [hτ₀_Ioo.2]⟩
  refine ⟨τ₀, ⟨hτ₀_Ico, hτ₀_eq⟩, fun τ ⟨hτ_Ico, hτ_eq⟩ ↦ ?_⟩
  exact strictMonoOn_prisonersDilemmaFun_one_left.injOn hτ_Ico hτ₀_Ico (hτ_eq.trans hτ₀_eq.symm)

/-- Critical cooperation delay $\tau_C^* \in (0.459, 0.460) \subset (0, 1)$ for $\tau_D = 1$
satisfying $F(\tau_C^*, 1, 1) = 0$ (Section III.C, Figure 4 Panel A). -/
def pdCritTauCAtOne : ℝ := existsUnique_pdCritTauCAtOne.choose

/-- Definitional unfolding of `pdCritTauCAtOne`. -/
theorem pdCritTauCAtOne_def : pdCritTauCAtOne = existsUnique_pdCritTauCAtOne.choose := by rfl

/-- Membership of `pdCritTauCAtOne` in $[0, 1)$. -/
theorem pdCritTauCAtOne_mem_Ico : pdCritTauCAtOne ∈ Ico (0 : ℝ) 1 :=
  existsUnique_pdCritTauCAtOne.choose_spec.1.1

/-- Defining equation $F(\tau_C^*, 1, 1) = 0$ for `pdCritTauCAtOne`. -/
@[simp, grind =]
theorem prisonersDilemmaFun_pdCritTauCAtOne :
    prisonersDilemmaFun pdCritTauCAtOne 1 1 = 0 :=
  existsUnique_pdCritTauCAtOne.choose_spec.1.2

/-- Tight rational enclosure `pdCritTauCAtOne ∈ Ioo (459 / 1000) (460 / 1000)` for Figure 4
Panel A. -/
theorem pdCritTauCAtOne_mem_Ioo_bounds :
    pdCritTauCAtOne ∈ Ioo (459 / 1000 : ℝ) (460 / 1000) := by
  obtain ⟨τ₀, hτ₀_Ioo, hτ₀_eq⟩ := exists_pdCritTauCAtOne_Ioo
  have hτ₀_Ico : τ₀ ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hτ₀_Ioo.1], by linarith [hτ₀_Ioo.2]⟩
  have heq : τ₀ = pdCritTauCAtOne :=
    existsUnique_pdCritTauCAtOne.choose_spec.2 τ₀ ⟨hτ₀_Ico, hτ₀_eq⟩
  rwa [← heq]

/-- Membership of `pdCritTauCAtOne` in $(0, 1)$. -/
theorem pdCritTauCAtOne_mem_Ioo : pdCritTauCAtOne ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [pdCritTauCAtOne_mem_Ioo_bounds.1], by linarith [pdCritTauCAtOne_mem_Ioo_bounds.2]⟩

/-- At $\tau_C = \tau_C^*$, the boundary curve evaluates to
$\mathrm{pdBoundaryCurve}\;\tau_C^* = 1$. -/
@[simp, grind =]
theorem pdBoundaryCurve_pdCritTauCAtOne : pdBoundaryCurve pdCritTauCAtOne = 1 :=
  ((prisonersDilemmaFun_one_eq_zero_iff pdCritTauCAtOne_mem_Ioo.1
    pdCritTauCAtOne_mem_Ioo.2).mp prisonersDilemmaFun_pdCritTauCAtOne).symm

/-- For $\tau_C \in [0, 1)$, $F(\tau_C, 1, 1) < 0$ if and only if $\tau_C < \tau_C^*$. -/
theorem prisonersDilemmaFun_one_one_lt_zero_iff {τC : ℝ} (hτC : τC ∈ Ico 0 1) :
    prisonersDilemmaFun τC 1 1 < 0 ↔ τC < pdCritTauCAtOne := by
  rw [← prisonersDilemmaFun_pdCritTauCAtOne]
  exact strictMonoOn_prisonersDilemmaFun_one_left.lt_iff_lt hτC pdCritTauCAtOne_mem_Ico

/-- For $\tau_C \in (0, 1)$, $\mathrm{pdBoundaryCurve}\;\tau_C < 1$ if and only if
$\tau_C < \tau_C^*$. -/
theorem pdBoundaryCurve_lt_one_iff {τC : ℝ} (hτC : τC ∈ Ioo 0 1) :
    pdBoundaryCurve τC < 1 ↔ τC < pdCritTauCAtOne := by
  rw [← prisonersDilemmaFun_one_lt_zero_iff hτC.1 hτC.2]
  exact prisonersDilemmaFun_one_one_lt_zero_iff ⟨hτC.1.le, hτC.2⟩

/-- Figure 4 Panel A ($\tau_D = 1$) classification: for $\tau_C \in [0, 1)$, a unique interior
stationary frequency $\bar x \in (0, 1)$ with `prisonersDilemmaFun τC 1 xBar = 0` exists if and
only if $\tau_C < \mathrm{pdCritTauCAtOne}$. -/
theorem existsUnique_interior_root_prisonersDilemmaFun_tauD_one_iff
    {τC : ℝ} (hτC : τC ∈ Ico 0 1) :
    (∃! xBar : ℝ, xBar ∈ Ioo 0 1 ∧ prisonersDilemmaFun τC 1 xBar = 0) ↔
      τC < pdCritTauCAtOne := by
  rcases eq_or_lt_of_le hτC.1 with rfl | hτC_pos
  · have hlt_crit : (0 : ℝ) < pdCritTauCAtOne := pdCritTauCAtOne_mem_Ioo.1
    have hlt_one : (1 / 2 : ℝ) * Real.log (5 / 3) < 1 := by
      linarith [half_log_five_thirds_mem_Ioo.2]
    exact ⟨fun _ ↦ hlt_crit,
      fun _ ↦ (existsUnique_root_prisonersDilemmaFun_zero_tauC_Ioo_iff zero_lt_one).mpr hlt_one⟩
  · rw [existsUnique_interior_root_prisonersDilemmaFun_iff hτC_pos zero_le_one hτC.2.ne,
      pdBoundaryCurve_lt_one_iff ⟨hτC_pos, hτC.2⟩]

/-- Any root $\bar x \in (0, 1)$ of `prisonersDilemmaFun τC τD` with $\tau_C \neq \tau_D$ and
$p_0 \neq 0$ yields an exact stationary solution of the delayed replicator DDE system
`IsDelayedReplicatorSol prisonersDilemmaMatrix`. -/
theorem isDelayedReplicatorSol_prisonersDilemmaMatrix
    {τC τD xBar p₀ : ℝ} (hτ : τC ≠ τD) (hx : xBar ∈ Ioo 0 1) (hp₀ : p₀ ≠ 0)
    (hF : prisonersDilemmaFun τC τD xBar = 0) :
    IsDelayedReplicatorSol prisonersDilemmaMatrix τC τD
      (fun _ ↦ xBar)
      (fun t ↦ p₀ * Real.exp (stationaryEigenvalue prisonersDilemmaMatrix τC τD xBar * t))
      (fun _ ↦ xBar)
      (fun t ↦ p₀ * Real.exp (stationaryEigenvalue prisonersDilemmaMatrix τC τD xBar * t)) := by
  have hstat : stationaryFun prisonersDilemmaMatrix τC τD xBar = 0 := by
    rw [stationaryFun_prisonersDilemmaMatrix_eq_prisonersDilemmaFun hτ hx.1, hF]
  exact isDelayedReplicatorSol_stationary hτ
    (payoffC_prisonersDilemmaMatrix_pos hx)
    (payoffD_prisonersDilemmaMatrix_pos ⟨hx.1.le, hx.2.le⟩) hp₀ hstat

private theorem existsUnique_stationarySol_witness
    {τC τD : ℝ} (hτ : τC < τD)
    (huniq : ∃! xBar : ℝ, xBar ∈ Ioo 0 1 ∧ prisonersDilemmaFun τC τD xBar = 0) :
    ∃! xBar : ℝ, xBar ∈ Ioo 0 1 ∧ prisonersDilemmaFun τC τD xBar = 0 ∧
      stationaryFun prisonersDilemmaMatrix τC τD xBar = 0 ∧
      0 < stationaryEigenvalue prisonersDilemmaMatrix τC τD xBar ∧
      IsDelayedReplicatorSol prisonersDilemmaMatrix τC τD
        (fun _ ↦ xBar)
        (fun t ↦ 1 * Real.exp (stationaryEigenvalue prisonersDilemmaMatrix τC τD xBar * t))
        (fun _ ↦ xBar)
        (fun t ↦ 1 * Real.exp (stationaryEigenvalue prisonersDilemmaMatrix τC τD xBar * t)) := by
  obtain ⟨xBar, ⟨hx, hF⟩, huniq'⟩ := huniq
  have hstat : stationaryFun prisonersDilemmaMatrix τC τD xBar = 0 := by
    rw [stationaryFun_prisonersDilemmaMatrix_eq_prisonersDilemmaFun hτ.ne hx.1, hF]
  have hlam : 0 < stationaryEigenvalue prisonersDilemmaMatrix τC τD xBar :=
    stationaryEigenvalue_prisonersDilemmaMatrix_pos hτ hx.1
  have hsol := isDelayedReplicatorSol_prisonersDilemmaMatrix hτ.ne hx one_ne_zero hF
  refine ⟨xBar, ⟨hx, hF, hstat, hlam, hsol⟩, ?_⟩
  rintro y ⟨hy, hFy, _⟩
  exact huniq' y ⟨hy, hFy⟩

/-- Standing-hypothesis non-vacuity witness on `prisonersDilemmaMatrix` ($U_4$):
`IsNonnegPayoffMatrix prisonersDilemmaMatrix` holds, and at $(\tau_C, \tau_D) = (0, 1)$,
$(1/4, 1)$, and $(1, 3)$ there exists a unique interior stationary frequency $\bar x \in (0, 1)$
with positive population growth rate $\bar\lambda > 0$ and exact DDE solution via
`isDelayedReplicatorSol_stationary`. -/
theorem nonVacuity_prisonersDilemmaMatrix :
    IsNonnegPayoffMatrix prisonersDilemmaMatrix ∧
      (∃! xBar : ℝ, xBar ∈ Ioo 0 1 ∧ prisonersDilemmaFun 0 1 xBar = 0 ∧
        stationaryFun prisonersDilemmaMatrix 0 1 xBar = 0 ∧
        0 < stationaryEigenvalue prisonersDilemmaMatrix 0 1 xBar ∧
        IsDelayedReplicatorSol prisonersDilemmaMatrix 0 1
          (fun _ ↦ xBar)
          (fun t ↦ 1 * Real.exp (stationaryEigenvalue prisonersDilemmaMatrix 0 1 xBar * t))
          (fun _ ↦ xBar)
          (fun t ↦ 1 * Real.exp (stationaryEigenvalue prisonersDilemmaMatrix 0 1 xBar * t))) ∧
      (∃! xBar : ℝ, xBar ∈ Ioo 0 1 ∧ prisonersDilemmaFun (1 / 4) 1 xBar = 0 ∧
        stationaryFun prisonersDilemmaMatrix (1 / 4) 1 xBar = 0 ∧
        0 < stationaryEigenvalue prisonersDilemmaMatrix (1 / 4) 1 xBar ∧
        IsDelayedReplicatorSol prisonersDilemmaMatrix (1 / 4) 1
          (fun _ ↦ xBar)
          (fun t ↦ 1 * Real.exp
            (stationaryEigenvalue prisonersDilemmaMatrix (1 / 4) 1 xBar * t))
          (fun _ ↦ xBar)
          (fun t ↦ 1 * Real.exp
            (stationaryEigenvalue prisonersDilemmaMatrix (1 / 4) 1 xBar * t))) ∧
      (∃! xBar : ℝ, xBar ∈ Ioo 0 1 ∧ prisonersDilemmaFun 1 3 xBar = 0 ∧
        stationaryFun prisonersDilemmaMatrix 1 3 xBar = 0 ∧
        0 < stationaryEigenvalue prisonersDilemmaMatrix 1 3 xBar ∧
        IsDelayedReplicatorSol prisonersDilemmaMatrix 1 3
          (fun _ ↦ xBar)
          (fun t ↦ 1 * Real.exp (stationaryEigenvalue prisonersDilemmaMatrix 1 3 xBar * t))
          (fun _ ↦ xBar)
          (fun t ↦ 1 * Real.exp (stationaryEigenvalue prisonersDilemmaMatrix 1 3 xBar * t))) := by
  have hw01 := existsUnique_stationarySol_witness (by norm_num : (0 : ℝ) < 1)
    ((existsUnique_interior_root_prisonersDilemmaFun_tauD_one_iff ⟨le_rfl, zero_lt_one⟩).mpr
      pdCritTauCAtOne_mem_Ioo.1)
  have h14_lt : (1 / 4 : ℝ) < pdCritTauCAtOne := by linarith [pdCritTauCAtOne_mem_Ioo_bounds.1]
  have hw14 := existsUnique_stationarySol_witness (by norm_num : (1 / 4 : ℝ) < 1)
    ((existsUnique_interior_root_prisonersDilemmaFun_tauD_one_iff
      ⟨by norm_num, by norm_num⟩).mpr h14_lt)
  have hbd13 : pdBoundaryCurve 1 < 3 :=
    (prisonersDilemmaFun_one_lt_zero_iff zero_lt_one (by norm_num : (1 : ℝ) < 3)).mp
      (prisonersDilemmaFun_one_one_lt_zero (by norm_num : (2 : ℝ) ≤ 3))
  have hw13 := existsUnique_stationarySol_witness (by norm_num : (1 : ℝ) < 3)
    ((existsUnique_interior_root_prisonersDilemmaFun_iff zero_lt_one
      (by norm_num) (by norm_num)).mpr hbd13)
  exact ⟨prisonersDilemmaMatrix_nonneg, hw01, hw14, hw13⟩

end Papers.arxiv_2102_03823

end

end
