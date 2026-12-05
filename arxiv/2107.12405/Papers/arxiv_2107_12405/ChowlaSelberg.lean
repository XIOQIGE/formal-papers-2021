module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Caldararu, Yunfan He, Shengyuan Huang, "Moonshine at Landau-Ginzburg points",
arXiv:2107.12405v1, https://arxiv.org/abs/2107.12405 (DOI: https://doi.org/10.1090/proc/16667).
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2107_12405.Foundations
public import Papers.arxiv_2107_12405.HypergeometricTransform
public import Papers.arxiv_2107_12405.ModularRays

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Chowla–Selberg Special Values and Statement Discrepancy Witnesses

This module proves the Chowla–Selberg special values of the level-one Eisenstein series `E₄` and
`E₆` at the square elliptic point `tauSq = i` and the hexagonal elliptic point
`tauHex = e^{π i / 3}`, together with the leading cubic Taylor derivatives of `j ∘ s⁻¹` and
explicit evaluations documenting two statement discrepancies in `arXiv:2107.12405v1`.

1. **Chowla–Selberg evaluations**: vanishing of `E₆(i)` and `E₄(e^{π i / 3})`, and the exact
   period formulas `E₄(i) = 12 Ω_sq⁴` and `E₆(e^{π i / 3}) = 24 √3 Ω_hex⁶` obtained by passing to
   the endpoint limit along the vertical fundamental-domain rays via Fricke–Klein hypergeometric
   identities and Gauss's summation theorem at `1⁻`.
2. **Cubic elliptic derivatives and hexagonal sign comparison**: exact evaluation of the third
   Taylor coefficient of `w ↦ j(s⁻¹(w))` at `w = 0`, giving `-13824` at `tauHex = e^{π i / 3}` and
   `+13824` at the `SL₂(ℤ)`-equivalent point `tauHexAlt = 1/2 + i √3 / 6`, together with the sign
   comparison for the Cayley–Zagier modular-derivative formula and a point evaluation at `t = 1/4`.
3. **Square-point rational numerator comparison**: formalization of the rational expression
   `literalRhsSq t = (192 + 256 t) ((3 + 4 t) / (1 - 4 t²))²`, showing that its derivative at
   `t = 0` is `6912` whereas `t ↦ j(s_sq⁻¹(hSq t / gSq t))` has vanishing derivative at `t = 0` and
   differs from `literalRhsSq` on `{1/8, -1/8}`.

## Main declarations

- `Papers.arxiv_2107_12405.E₆_tauSq_eq_zero`,
  `Papers.arxiv_2107_12405.E₄_tauSq_eq_omegaSq`,
  `Papers.arxiv_2107_12405.E₄_tauHex_eq_zero`,
  `Papers.arxiv_2107_12405.E₆_tauHex_eq_omegaHex`
- `Papers.arxiv_2107_12405.iteratedDeriv_three_j_rescaledInvHex_zero`,
  `Papers.arxiv_2107_12405.iteratedDeriv_three_j_rescaledInvHexAlt_zero`,
  `Papers.arxiv_2107_12405.zagier_cubic_sign_counterexample`,
  `Papers.arxiv_2107_12405.norm_hHex_div_gHex_quarter_lt`,
  `Papers.arxiv_2107_12405.j_rescaledInvHex_ne_hesseJ_quarter`
- `Papers.arxiv_2107_12405.literalRhsSq`,
  `Papers.arxiv_2107_12405.literalRhsSq_def`,
  `Papers.arxiv_2107_12405.deriv_literalRhsSq_zero`,
  `Papers.arxiv_2107_12405.deriv_j_rescaledInvSq_ratio_zero`,
  `Papers.arxiv_2107_12405.norm_hSq_div_gSq_eighth_lt`,
  `Papers.arxiv_2107_12405.literalRhsSq_not_eq_j_rescaledInvSq`

## Source correspondence

- `main.tex` (`arXiv:2107.12405v1`):
  - Cayley–Zagier modular-derivative expansion (`main.tex` lines 99–100):
    `zagier_cubic_sign_counterexample`.
  - Chowla–Selberg periods and rescaled elliptic expansions (`\label{subsec:rescale}`,
    `main.tex` lines 103–120): `E₆_tauSq_eq_zero`, `E₄_tauSq_eq_omegaSq`, `E₄_tauHex_eq_zero`,
    `E₆_tauHex_eq_omegaHex`, `iteratedDeriv_three_j_rescaledInvHex_zero`,
    `iteratedDeriv_three_j_rescaledInvHexAlt_zero`.
  - Conjecture 1(a)–(b) discrepancy witnesses (`\label{conj:main}`, `main.tex` lines 149–168):
    `norm_hHex_div_gHex_quarter_lt`, `j_rescaledInvHex_ne_hesseJ_quarter`, `literalRhsSq`,
    `deriv_literalRhsSq_zero`, `deriv_j_rescaledInvSq_ratio_zero`,
    `norm_hSq_div_gSq_eighth_lt`, `literalRhsSq_not_eq_j_rescaledInvSq`.

## Formalization Notes

1. **Odd-order sign in the Cayley–Zagier expansion and hexagonal series at `τ_* = e^{π i / 3}`**
   (`main.tex` lines 99–100, 115–117, 154–157 in `arXiv:2107.12405v1`): Because
   `(S⁻¹)'(0) = τ_* - τ̄_* = 2 i Im τ_*` contributes a factor `(-1)^n` under Zagier's normalized
   Maass operator `∂`, the Taylor expansion of `j(S⁻¹(w))` carries `(-4π Im τ_*)^n` rather than
   `(4π Im τ_*)^n` (`zagier_cubic_sign_counterexample`). Consequently, at `tauHex = e^{π i / 3}` the
   cubic coefficient of `j(s⁻¹(w))` is `-13824` rather than `+13824`
   (`iteratedDeriv_three_j_rescaledInvHex_zero`), and at `t = 1/4` one has
   `j(s⁻¹(h(1/4)/g(1/4))) ≠ hesseJ(1/4)` (`j_rescaledInvHex_ne_hesseJ_quarter`). Replacing `w` by
   `-w`, or expanding around the `SL₂(ℤ)`-equivalent point `tauHexAlt = 1/2 + i √3 / 6`, yields the
   displayed `+13824` sign (`iteratedDeriv_three_j_rescaledInvHexAlt_zero`).
2. **Linear versus quadratic `t` powers in the Conjecture 1(b) numerator** (`\label{conj:main}`,
   `main.tex` line 164 in `arXiv:2107.12405v1`): The first displayed line of Conjecture 1(b) prints
   `(192 + 256 t) ((3 + 4 t) / (1 - 4 t²))²` (`literalRhsSq`), which has nonvanishing first
   derivative `6912` at `t = 0` (`deriv_literalRhsSq_zero`), whereas `t ↦ j(s⁻¹(h(t)/g(t)))`
   around `tauSq = i` is even with vanishing first derivative at `t = 0`
   (`deriv_j_rescaledInvSq_ratio_zero`) and differs from `literalRhsSq` on `{1/8, -1/8}`
   (`literalRhsSq_not_eq_j_rescaledInvSq`). The expanded even series on line 165 corresponds to
   `quarticJ t = (192 + 256 t²) ((3 + 4 t²) / (1 - 4 t²))²`.
-/

public noncomputable section

namespace Papers.arxiv_2107_12405

open Complex EisensteinSeries Filter Function ModularForm Topology UpperHalfPlane
open scoped Derivative Manifold MatrixGroups ModularForm

/-! ### 1. Chowla–Selberg Special Values at `tauSq` and `tauHex` -/

section ChowlaSelberg

private def csJSqParam (z : ℝ) : ℝ := 64 * (3 + z) ^ 3 / (1 - z) ^ 2
private def csJHexParam (u : ℝ) : ℝ := -27 * u * (8 + u) ^ 3 / (1 - u) ^ 3

private lemma csJSqParam_props {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    1728 < csJSqParam z ∧ 1728 / csJSqParam z = 27 * (1 - z) ^ 2 / (3 + z) ^ 3 := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  have hpos : 0 < 64 * z * (9 - z) ^ 2 := by
    nlinarith [hz.1, hz.2, sq_pos_of_pos (by linarith [hz.2] : 0 < 9 - z)]
  refine ⟨by rw [csJSqParam, lt_div_iff₀ (sq_pos_of_pos h1z)]; linarith, ?_⟩
  rw [csJSqParam]; field_simp [h1z.ne', (by linarith [hz.1] : 3 + z ≠ 0)]; ring

private lemma csJHexParam_props {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    csJHexParam u < 0 ∧ 1728 / csJHexParam u = -64 * (1 - u) ^ 3 / (u * (8 + u) ^ 3) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have h8u : 0 < 8 + u := by linarith [hu.1]
  have hneg : csJHexParam u < 0 := by
    rw [csJHexParam]
    exact div_neg_of_neg_of_pos (by nlinarith [hu.1, pow_pos h8u 3]) (pow_pos h1u 3)
  exact ⟨hneg, by rw [csJHexParam]; field_simp [h1u.ne', h8u.ne', hu.1.ne']; ring⟩

private lemma E₄SqRay_eq_hypergeom_on_Ioi {y : ℝ} (hy : 1 < y) :
    E₄SqRay y = (ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (1728 / jSqRay y)) ^ 4 := by
  obtain ⟨Y₀, hY₀1, hY₀⟩ := exists_gt_E₄SqRay_eq_ordinaryHypergeometric
  let g : ℝ → ℝ := fun t ↦ (ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (1728 / jSqRay t)) ^ 4
  have hg_an : AnalyticOnNhd ℝ g (Set.Ioi 1) := fun t ht ↦ by
    have hj_gt : 1728 < jSqRay t := jSqRay_gt ht
    have hj_pos : 0 < jSqRay t := by linarith
    have hmem : 1728 / jSqRay t ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (div_pos (by norm_num) hj_pos),
        div_lt_one hj_pos]; exact hj_gt
    exact (AnalyticAt.comp (f := fun x ↦ 1728 / jSqRay x)
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 12 : ℝ) (5 / 12) 1 _ hmem)
      (analyticAt_const.div (analyticOnNhd_jSqRay t ht) hj_pos.ne')).pow 4
  exact analyticOnNhd_E₄SqRay.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_Ioi
    (Set.mem_Ioi.mpr (by linarith : 1 < Y₀ + 1))
    (eventually_of_mem (Ioi_mem_nhds (by linarith : Y₀ < Y₀ + 1)) fun t ht ↦ (hY₀ t ht).2) hy

private lemma tendsto_one_sub_zero_right :
    Tendsto (fun z : ℝ ↦ 1 - z) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  have hc : ContinuousAt (fun z : ℝ ↦ 1 - z) 0 := by fun_prop
  refine ⟨by simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz; change 1 - z < 1; linarith [Set.mem_Ioi.mp hz]

private lemma tendsto_ray_endpoint {F : ℍ → ℂ} (hF : MDiff F) {x₀ y₀ : ℝ} {τ₀ : ℍ}
    (hy₀ : 0 < y₀) (hpt : (x₀ : ℂ) + (y₀ : ℂ) * Complex.I = (τ₀ : ℂ)) :
    Tendsto (fun y : ℝ ↦ F (UpperHalfPlane.ofComplex ((x₀ : ℂ) + (y : ℂ) * Complex.I)))
      (𝓝[>] y₀) (𝓝 (F τ₀)) := by
  have hcomp : ContinuousAt
      (fun y : ℝ ↦ F (UpperHalfPlane.ofComplex ((x₀ : ℂ) + (y : ℂ) * Complex.I))) y₀ :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp (hF τ₀)).continuousAt.comp_of_eq
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt hpt
  have hof : UpperHalfPlane.ofComplex ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) = τ₀ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [hy₀])]; exact UpperHalfPlane.ext hpt
  have h0 := hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi y₀))
  rwa [hof] at h0

private lemma exists_y_jSqRay_eq {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ y > 1, jSqRay y = csJSqParam z := by
  obtain ⟨y₁, hy₁_lt, hy₁_mem⟩ :=
    ((tendsto_jSqRay_one_right.eventually (Iio_mem_nhds (csJSqParam_props hz).1)).and
      self_mem_nhdsWithin).exists
  obtain ⟨y₂, hy₂_gt, hy₂_ge⟩ := ((eventually_gt_atTop y₁).and
    (tendsto_jSqRay_atTop.eventually (eventually_gt_atTop (csJSqParam z)))).exists
  have hsub : Set.Icc y₁ y₂ ⊆ Set.Ioi (1 : ℝ) := fun t ht ↦ lt_of_lt_of_le hy₁_mem ht.1
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hy₂_gt.le
    (analyticOnNhd_jSqRay.continuousOn.mono hsub) ⟨hy₁_lt.le, hy₂_ge.le⟩
  exact ⟨y, hsub hy_mem, hy_eq⟩

private lemma exists_y_jHexRay_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ y > Real.sqrt 3 / 2, jHexRay y = csJHexParam u := by
  obtain ⟨y₁, hy₁_gt, hy₁_mem⟩ :=
    ((tendsto_jHexRay_sqrt_three_div_two.eventually (Ioi_mem_nhds (csJHexParam_props hu).1)).and
      self_mem_nhdsWithin).exists
  obtain ⟨y₂, hy₂_gt, hy₂_lt⟩ := ((eventually_gt_atTop y₁).and
    (tendsto_jHexRay_atTop.eventually (eventually_lt_atBot (csJHexParam u)))).exists
  have hsub : Set.Icc y₁ y₂ ⊆ Set.Ioi (Real.sqrt 3 / 2) := fun t ht ↦ lt_of_lt_of_le hy₁_mem ht.1
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hy₂_gt.le
    (analyticOnNhd_jHexRay.continuousOn.mono hsub) ⟨hy₂_lt.le, hy₁_gt.le⟩
  exact ⟨y, hsub hy_mem, hy_eq⟩

/-- The weight-six Eisenstein series `E₆` vanishes at the square elliptic point `tauSq = i`. -/
theorem E₆_tauSq_eq_zero : E₆ tauSq = 0 :=
  (TauCeti.ModularForm.j_eq_1728_iff tauSq).mp j_tauSq

/-- **Chowla–Selberg special value of `E₄` at `tauSq = i`**:
`E₄(i) = 12 Ω_sq⁴`, where `Ω_sq = (8π)^(-1/2) Γ(1/4) / Γ(3/4)`. -/
theorem E₄_tauSq_eq_omegaSq : E₄ tauSq = ((12 * omegaSq ^ 4 : ℝ) : ℂ) := by
  have htE := tendsto_ray_endpoint (ModularFormClass.holo E₄) one_pos
    (by simp [tauSq_coe] : ((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I = (tauSq : ℂ))
  have hof (y : ℝ) (hy : 0 < y) :
      UpperHalfPlane.ofComplex (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = sqRay y hy := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [hy])]; ext; simp
  have him : (E₄ tauSq).im = 0 := by
    refine tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp htE)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    change 0 = (E₄ (UpperHalfPlane.ofComplex (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I))).im
    rw [hof y (zero_lt_one.trans hy), E₄_sqRay_im hy]
  have hE4_one : Tendsto E₄SqRay (𝓝[>] (1 : ℝ)) (𝓝 (E₄ tauSq).re) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp htE).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    change (E₄ (UpperHalfPlane.ofComplex (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I))).re = E₄SqRay y
    rw [hof y (zero_lt_one.trans hy), E₄SqRay_of_pos (zero_lt_one.trans hy)]
  have hre : (E₄ tauSq).re = 12 * omegaSq ^ 4 := by
    let yOfZ : ℝ → ℝ := fun z ↦
      if hz : z ∈ Set.Ioo (0 : ℝ) 1 then (exists_y_jSqRay_eq hz).choose else 2
    have hyOfZ_spec : ∀ {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1),
        1 < yOfZ z ∧ jSqRay (yOfZ z) = csJSqParam z := fun hz ↦ by
      dsimp only [yOfZ]; rw [dite_eq_left hz]; exact (exists_y_jSqRay_eq hz).choose_spec
    have hj_lim : Tendsto csJSqParam (𝓝[>] (0 : ℝ)) (𝓝 1728) := by
      have hc : ContinuousAt csJSqParam 0 := by
        change ContinuousAt (fun z : ℝ ↦ 64 * (3 + z) ^ 3 / (1 - z) ^ 2) 0
        fun_prop (disch := norm_num)
      rw [← (by rw [csJSqParam]; norm_num : csJSqParam 0 = 1728)]
      exact hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hy_lim : Tendsto yOfZ (𝓝[>] (0 : ℝ)) (𝓝[>] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
        eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ hz ↦ (hyOfZ_spec hz).1⟩
      have hy_gt : 1 < 1 + ε := by linarith
      have hj_gt : 1728 < jSqRay (1 + ε) := jSqRay_gt hy_gt
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
        hj_lim.eventually (Iio_mem_nhds hj_gt)] with z hz hjz
      obtain ⟨hy1, hjeq⟩ := hyOfZ_spec hz
      have hylt : yOfZ z < 1 + ε := by
        by_contra! hle; linarith [strictMonoOn_jSqRay.monotoneOn hy_gt hy1 hle]
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy1)]; linarith
    have hsqY_lim : Tendsto sqYPlus (𝓝[>] (0 : ℝ))
        (𝓝 (Real.Gamma (1 / 2) / (Real.Gamma (3 / 4) * Real.Gamma (3 / 4)))) := by
      have hgauss := Real.tendsto_ordinaryHypergeometric_one_left (a := 1 / 4) (b := 1 / 4) (c := 1)
        (fun n ↦ by positivity) (by norm_num)
      norm_num at hgauss
      exact (hgauss.comp tendsto_one_sub_zero_right).congr fun z ↦ (sqYPlus_def z).symm
    have hlin : Tendsto (fun z : ℝ ↦ (3 + z) / 4) (𝓝[>] (0 : ℝ)) (𝓝 (3 / 4)) := by
      have hc : ContinuousAt (fun z : ℝ ↦ (3 + z) / 4) 0 := by fun_prop
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hEq_ev : (fun z ↦ E₄SqRay (yOfZ z)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun z ↦ ((3 + z) / 4) * sqYPlus z ^ 4 :=
      eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun z hz ↦ by
        obtain ⟨hy1, hjeq⟩ := hyOfZ_spec hz
        change E₄SqRay (yOfZ z) = ((3 + z) / 4) * sqYPlus z ^ 4
        rw [E₄SqRay_eq_hypergeom_on_Ioi hy1, hjeq, (csJSqParam_props hz).2,
          ordinaryHypergeometric_fricke_sq hz, ← sqYPlus_def z, mul_pow,
          ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hz.1])]; norm_num
    have hval := tendsto_nhds_unique (hE4_one.comp hy_lim)
      ((hlin.mul (hsqY_lim.pow 4)).congr' (hEq_ev.mono fun _ h ↦ h.symm))
    rw [hval, Real.Gamma_one_half_eq, omegaSq_def]
    have href := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at href
    have hG34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG14_eq : Real.Gamma (1 / 4) = Real.pi * Real.sqrt 2 / Real.Gamma (3 / 4) := by
      rw [eq_div_iff hG34, href]; field_simp [(by positivity : Real.sqrt 2 ≠ 0)]
      rw [Real.sq_sqrt (by norm_num)]
    rw [hG14_eq, mul_pow, inv_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow,
      show (Real.sqrt (8 * Real.pi)) ^ 4 = (8 * Real.pi) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)],
      show (Real.sqrt Real.pi) ^ 4 = Real.pi ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le],
      show (Real.sqrt 2) ^ 4 = 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num]
    field_simp [Real.pi_pos.ne', hG34]; ring
  exact Complex.ext hre him

private lemma E₆HexRay_sq_eq_hexYPlus {u y : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hy : Real.sqrt 3 / 2 < y) (hjeq : jHexRay y = csJHexParam u) :
    E₆HexRay y ^ 2 = ((8 + 20 * u - u ^ 2) / 27) ^ 2 * hexYPlus u ^ 12 := by
  let yOfU : ℝ → ℝ := fun t ↦
    if ht : t ∈ Set.Ioo (0 : ℝ) 1 then (exists_y_jHexRay_eq ht).choose else 2
  have hyOfU_spec : ∀ {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1),
      Real.sqrt 3 / 2 < yOfU t ∧ jHexRay (yOfU t) = csJHexParam t := fun ht ↦ by
    dsimp only [yOfU]; rw [dite_eq_left ht]; exact (exists_y_jHexRay_eq ht).choose_spec
  have hyOfU_an : AnalyticOnNhd ℝ yOfU (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
    obtain ⟨hy_t, hjeq_t⟩ := hyOfU_spec ht
    have hj_an := analyticOnNhd_jHexRay (yOfU t) hy_t
    have hj_ne : deriv jHexRay (yOfU t) ≠ 0 := (deriv_jHexRay_neg hy_t).ne
    let invJ := hj_an.hasStrictDerivAt.localInverse jHexRay (deriv jHexRay (yOfU t)) (yOfU t) hj_ne
    have hp_an : AnalyticAt ℝ csJHexParam t := by
      change AnalyticAt ℝ (fun s : ℝ ↦ -27 * s * (8 + s) ^ 3 / (1 - s) ^ 3) t
      fun_prop (disch := exact pow_ne_zero 3 (sub_pos.mpr ht.2).ne')
    have hcomp_an : AnalyticAt ℝ (fun s ↦ invJ (csJHexParam s)) t :=
      (hj_an.analyticAt_localInverse hj_ne).comp_of_eq hp_an hjeq_t.symm
    refine hcomp_an.congr ?_
    have hright := hj_an.hasStrictDerivAt.eventually_right_inverse hj_ne
    have hinv_val : invJ (csJHexParam t) = yOfU t := by
      rw [← hjeq_t]; exact HasStrictFDerivAt.localInverse_apply_image ..
    filter_upwards [isOpen_Ioo.mem_nhds ht,
      hp_an.continuousAt.tendsto.eventually (hjeq_t ▸ hright),
      hcomp_an.continuousAt.eventually (Ioi_mem_nhds (hinv_val.symm ▸ hy_t))] with s hs hsr hgt
    exact strictAntiOn_jHexRay.injOn hgt (hyOfU_spec hs).1 (by rw [hsr, (hyOfU_spec hs).2])
  let LHS : ℝ → ℝ := fun t ↦ E₄HexRay (yOfU t)
  let RHS : ℝ → ℝ := fun t ↦ ((8 + t) / 9) * t ^ ((1 : ℝ) / 3) * hexYPlus t ^ 4
  have hLHS_an : AnalyticOnNhd ℝ LHS (Set.Ioo (0 : ℝ) 1) := fun t ht ↦
    (analyticOnNhd_E₄HexRay _ (hyOfU_spec ht).1).comp (hyOfU_an t ht)
  have hRHS_an : AnalyticOnNhd ℝ RHS (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
    have hrpow : AnalyticAt ℝ (fun s ↦ s ^ ((1 : ℝ) / 3)) t :=
      (((analyticAt_id.log ht.1).mul analyticAt_const).rexp').congr
        (eventually_of_mem (Ioi_mem_nhds ht.1) fun s hs ↦ (Real.rpow_def_of_pos hs _).symm)
    have hhyp : AnalyticAt ℝ hexYPlus t := by
      have habs : |1 - t| < 1 := abs_lt.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 := (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 3 : ℝ) (1 / 3) 1 (1 - t)
          (by simpa [Metric.mem_ball, Real.dist_eq] using habs)).comp
          (analyticAt_const.sub analyticAt_id)
      exact h1.congr (Eventually.of_forall fun s ↦ (hexYPlus_def s).symm)
    exact ((by fun_prop : AnalyticAt ℝ (fun s ↦ (8 + s) / 9) t).mul hrpow).mul (hhyp.pow 4)
  obtain ⟨Y₀, _, hY₀⟩ := exists_gt_E₄HexRay_eq_ordinaryHypergeometric
  have hp_atBot : Tendsto csJHexParam (𝓝[<] (1 : ℝ)) atBot := by
    have hnum : Tendsto (fun t : ℝ ↦ -27 * t * (8 + t) ^ 3) (𝓝[<] (1 : ℝ)) (𝓝 (-19683)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ -27 * t * (8 + t) ^ 3) 1 := by fun_prop
      rw [show (-19683 : ℝ) = -27 * 1 * (8 + 1) ^ 3 by norm_num]
      exact hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    have hden : Tendsto (fun t : ℝ ↦ (1 - t) ^ 3) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      have hc : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ 3) 1 := by fun_prop
      refine ⟨by simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ))), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_pos (sub_pos.mpr (Set.mem_Iio.mp ht)) 3
    exact (hnum.neg_mul_atTop (by norm_num : (-19683 : ℝ) < 0)
      (tendsto_inv_nhdsGT_zero.comp hden)).congr fun t ↦ (div_eq_mul_inv _ _).symm
  set Y₁ : ℝ := max Y₀ (Real.sqrt 3 / 2) + 1
  have hY₀_mem : Real.sqrt 3 / 2 < Y₁ := by
    dsimp only [Y₁]; linarith [le_max_right Y₀ (Real.sqrt 3 / 2)]
  have hY₁_gt : Y₀ < Y₁ := by dsimp only [Y₁]; linarith [le_max_left Y₀ (Real.sqrt 3 / 2)]
  obtain ⟨u₀, hu₀_ioo, hu₀_j⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))).and
      (hp_atBot.eventually (eventually_lt_atBot (jHexRay Y₁)))).exists
  have hev : LHS =ᶠ[𝓝 u₀] RHS := by
    have hcont_p : ContinuousAt csJHexParam u₀ := by
      change ContinuousAt (fun s : ℝ ↦ -27 * s * (8 + s) ^ 3 / (1 - s) ^ 3) u₀
      fun_prop (disch := exact pow_ne_zero 3 (sub_pos.mpr hu₀_ioo.2).ne')
    filter_upwards [isOpen_Ioo.mem_nhds hu₀_ioo,
      hcont_p.eventually (Iio_mem_nhds hu₀_j)] with t ht hjt
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    obtain ⟨hy_t, hjeq_t⟩ := hyOfU_spec ht_mem
    have hy_gt_Y1 : Y₁ < yOfU t := by
      by_contra! hle; linarith [strictAntiOn_jHexRay.antitoneOn hy_t hY₀_mem hle]
    dsimp only [LHS, RHS]
    rw [(hY₀ (yOfU t) (hY₁_gt.trans hy_gt_Y1)).2, hjeq_t, (csJHexParam_props ht_mem).2,
      ordinaryHypergeometric_fricke_hex ht.1 ht.2, ← hexYPlus_def t, mul_pow, mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [ht_mem.1]),
      ← Real.rpow_natCast, ← Real.rpow_mul ht_mem.1.le]; norm_num
  have hE4_eq : E₄HexRay (yOfU u) = ((8 + u) / 9) * u ^ ((1 : ℝ) / 3) * hexYPlus u ^ 4 :=
    hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an isPreconnected_Ioo
      ⟨by linarith [hu₀_ioo.1], hu₀_ioo.2⟩ hev hu
  rw [strictAntiOn_jHexRay.injOn (hyOfU_spec hu).1 hy (by rw [(hyOfU_spec hu).2, hjeq])] at hE4_eq
  have hy0 : 0 < y := by linarith [Real.sqrt_nonneg 3]
  have hE4_pos : 0 < E₄HexRay y := by rw [E₄HexRay_of_pos hy0]; exact E₄_hexRay_re_pos hy
  have hrel := E₆HexRay_sq_div_E₄HexRay_cube hy
  have h1sub : 1 - 1728 / csJHexParam u = (8 + 20 * u - u ^ 2) ^ 2 / (u * (8 + u) ^ 3) := by
    rw [(csJHexParam_props hu).2, ← hexFrickeArg_def,
      one_sub_hexFrickeArg hu.1.ne' (by linarith [hu.1])]
  rw [div_eq_iff (pow_ne_zero 3 hE4_pos.ne'), hjeq, h1sub, hE4_eq, mul_pow, mul_pow,
    show (u ^ ((1 : ℝ) / 3)) ^ 3 = u by rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1.le]; norm_num,
    ← pow_mul] at hrel
  rw [hrel]; field_simp [hu.1.ne', (by linarith [hu.1] : 8 + u ≠ 0)]; ring

/-- The weight-four Eisenstein series `E₄` vanishes at the hexagonal elliptic point
`tauHex = e^{π i / 3}`. -/
theorem E₄_tauHex_eq_zero : E₄ tauHex = 0 :=
  (TauCeti.ModularForm.j_eq_zero_iff tauHex).mp j_tauHex

/-- **Chowla–Selberg special value of `E₆` at `tauHex = e^{π i / 3}`**:
`E₆(e^{π i / 3}) = 24 √3 Ω_hex⁶`, where `Ω_hex = (6π)^(-1/2) (Γ(1/3) / Γ(2/3))^(3/2)`. -/
theorem E₆_tauHex_eq_omegaHex :
    E₆ tauHex = ((24 * Real.sqrt 3 * omegaHex ^ 6 : ℝ) : ℂ) := by
  have hpt : ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I = (tauHex : ℂ) := by
    rw [← Complex.re_add_im (tauHex : ℂ), UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      tauHex_re, tauHex_im]
  have htE := tendsto_ray_endpoint (ModularFormClass.holo E₆) (by positivity) hpt
  have hof (y : ℝ) (hy : 0 < y) :
      UpperHalfPlane.ofComplex (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = hexRay y hy := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [hy])]; ext; simp
  have him : (E₆ tauHex).im = 0 := by
    refine tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp htE)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    change 0 = (E₆ (UpperHalfPlane.ofComplex (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))).im
    rw [hof y (by linarith [Real.sqrt_nonneg 3, Set.mem_Ioi.mp hy]), E₆_hexRay_im hy]
  have hE6_end : Tendsto E₆HexRay (𝓝[>] (Real.sqrt 3 / 2)) (𝓝 (E₆ tauHex).re) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp htE).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := by linarith [Real.sqrt_nonneg 3, Set.mem_Ioi.mp hy]
    change (E₆ (UpperHalfPlane.ofComplex (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))).re = E₆HexRay y
    rw [hof y hy0, E₆HexRay_of_pos hy0]
  have hre : (E₆ tauHex).re = 24 * Real.sqrt 3 * omegaHex ^ 6 := by
    let yOfU : ℝ → ℝ := fun u ↦
      if hu : u ∈ Set.Ioo (0 : ℝ) 1 then (exists_y_jHexRay_eq hu).choose else 2
    have hyOfU_spec : ∀ {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1),
        Real.sqrt 3 / 2 < yOfU u ∧ jHexRay (yOfU u) = csJHexParam u := fun hu ↦ by
      dsimp only [yOfU]; rw [dite_eq_left hu]; exact (exists_y_jHexRay_eq hu).choose_spec
    have hj_lim : Tendsto csJHexParam (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt csJHexParam 0 := by
        change ContinuousAt (fun s : ℝ ↦ -27 * s * (8 + s) ^ 3 / (1 - s) ^ 3) 0
        fun_prop (disch := norm_num)
      simpa [show csJHexParam 0 = 0 by rw [csJHexParam]; norm_num] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hy_lim : Tendsto yOfU (𝓝[>] (0 : ℝ)) (𝓝[>] (Real.sqrt 3 / 2)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
        eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ hu ↦ (hyOfU_spec hu).1⟩
      have hy_gt : Real.sqrt 3 / 2 < Real.sqrt 3 / 2 + ε := by linarith
      have hj_neg : jHexRay (Real.sqrt 3 / 2 + ε) < 0 := jHexRay_neg hy_gt
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
        hj_lim.eventually (Ioi_mem_nhds hj_neg)] with u hu hju
      obtain ⟨hy1, hjeq⟩ := hyOfU_spec hu
      have hylt : yOfU u < Real.sqrt 3 / 2 + ε := by
        by_contra! hle; linarith [strictAntiOn_jHexRay.antitoneOn hy_gt hy1 hle]
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy1)]; linarith
    have hE6_lim := hE6_end.comp hy_lim
    have hE6_nonneg : 0 ≤ (E₆ tauHex).re := ge_of_tendsto hE6_lim
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun u hu ↦ by
        have hy1 := (hyOfU_spec hu).1
        rw [Function.comp_apply, E₆HexRay_of_pos (by linarith [Real.sqrt_nonneg 3])]
        exact (E₆_hexRay_re_pos hy1).le)
    have hhexY_lim : Tendsto hexYPlus (𝓝[>] (0 : ℝ))
        (𝓝 (Real.Gamma (1 / 3) / (Real.Gamma (2 / 3) * Real.Gamma (2 / 3)))) := by
      have hgauss := Real.tendsto_ordinaryHypergeometric_one_left (a := 1 / 3) (b := 1 / 3) (c := 1)
        (fun n ↦ by positivity) (by norm_num)
      norm_num at hgauss
      exact (hgauss.comp tendsto_one_sub_zero_right).congr fun u ↦ (hexYPlus_def u).symm
    have hpoly : Tendsto (fun u : ℝ ↦ ((8 + 20 * u - u ^ 2) / 27) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (((8 : ℝ) / 27) ^ 2)) := by
      have hc : ContinuousAt (fun u : ℝ ↦ ((8 + 20 * u - u ^ 2) / 27) ^ 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hsq_val := tendsto_nhds_unique (hE6_lim.pow 2)
      ((hpoly.mul (hhexY_lim.pow 12)).congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
        fun u hu ↦ (E₆HexRay_sq_eq_hexYPlus hu (hyOfU_spec hu).1 (hyOfU_spec hu).2).symm))
    have hG13_pos := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
    have hG23_pos := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    have hre_eq : (E₆ tauHex).re = (8 / 27 : ℝ) *
        (Real.Gamma (1 / 3) / (Real.Gamma (2 / 3) * Real.Gamma (2 / 3))) ^ 6 := by
      have hsq_eq : (E₆ tauHex).re ^ 2 = ((8 / 27 : ℝ) *
          (Real.Gamma (1 / 3) / (Real.Gamma (2 / 3) * Real.Gamma (2 / 3))) ^ 6) ^ 2 := by
        rw [hsq_val]; ring
      nlinarith [hE6_nonneg, show 0 ≤ (8 / 27 : ℝ) *
        (Real.Gamma (1 / 3) / (Real.Gamma (2 / 3) * Real.Gamma (2 / 3))) ^ 6 by positivity]
    rw [hre_eq, omegaHex_def]
    have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
    have hsqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
    have hprod3 : (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) ^ 3 =
        8 * Real.pi ^ 3 / (3 * Real.sqrt 3) := by
      have hprod : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
        rw [href]; field_simp [hsqrt3_ne]
      rw [hprod, div_pow, mul_pow, show (Real.sqrt 3) ^ 3 = (Real.sqrt 3) ^ 2 * Real.sqrt 3 by ring,
        hsqrt3_sq]; ring
    have hGkey : Real.Gamma (1 / 3) ^ 6 / (Real.Gamma (2 / 3) * Real.Gamma (2 / 3)) ^ 6 =
        Real.Gamma (1 / 3) ^ 9 /
          (Real.Gamma (2 / 3) ^ 9 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) ^ 3) := by
      field_simp [hG13_pos.ne', hG23_pos.ne']
    rw [mul_pow, inv_pow, show (Real.sqrt (6 * Real.pi)) ^ 6 = (6 * Real.pi) ^ 3 by
        rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (by positivity)],
      show ((Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) ^ ((3 : ℝ) / 2)) ^ 6 =
        (Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) ^ 9 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num,
      div_pow, div_pow, hGkey, hprod3]
    field_simp [Real.pi_pos.ne', hG23_pos.ne', hsqrt3_ne]; nlinarith [hsqrt3_sq]
  exact Complex.ext hre him

end ChowlaSelberg

/-! ### 2. Cubic Elliptic Derivatives and Sign Comparison at `tauHex` -/

section HexSignCounterexample

private lemma E₆_tauHex_ne_zero : E₆ tauHex ≠ 0 := by
  rw [E₆_tauHex_eq_omegaHex]; have := omegaHex_pos; exact Complex.ofReal_ne_zero.mpr (by positivity)

private lemma iteratedDeriv_comp_const_mul_zero (n : ℕ) {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (c : ℂ) : iteratedDeriv n (fun w : ℂ ↦ F (c * w)) 0 = c ^ n * iteratedDeriv n F 0 := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    have hevD : deriv (fun w : ℂ ↦ F (c * w)) =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦ c * deriv F (c * w) := by
      filter_upwards [((by fun_prop : Continuous fun w : ℂ ↦ c * w).tendsto 0).eventually
        (by simpa using hF.eventually_analyticAt)] with w hw
      have hlin : HasDerivAt (fun u : ℂ ↦ c * u) c w := by simpa using (hasDerivAt_id w).const_mul c
      change deriv (F ∘ fun u : ℂ ↦ c * u) w = _
      rw [(hw.differentiableAt.hasDerivAt.comp w hlin).deriv]; ring
    rw [iteratedDeriv_succ', hevD.iteratedDeriv_eq, iteratedDeriv_const_mul_field, ih hF.deriv,
      ← iteratedDeriv_succ', pow_succ']; ring

private lemma iteratedDeriv_three_of_vanish {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) (hf0 : f z₀ = 0) :
    iteratedDeriv 3 (fun z ↦ f z ^ 3 * g z) z₀ = 6 * (deriv f z₀) ^ 3 * g z₀ := by
  have hmul : iteratedDeriv 3 (fun z ↦ f z ^ 3 * g z) z₀ =
      ∑ i ∈ Finset.range 4, (Nat.choose 3 i : ℂ) *
        iteratedDeriv i (fun z ↦ f z ^ 3) z₀ * iteratedDeriv (3 - i) g z₀ :=
    iteratedDeriv_mul (n := 3) (x := z₀) (f := fun z ↦ f z ^ 3) (g := g)
      ((hf.contDiffAt.of_le le_top).pow 3) (hg.contDiffAt.of_le le_top)
  have h1 : iteratedDeriv 1 (fun z ↦ f z ^ 3) z₀ = 0 := by
    rw [iteratedDeriv_one, deriv_fun_pow hf.differentiableAt 3, hf0]; ring
  have hev2 : deriv (deriv (fun z ↦ f z ^ 3)) =ᶠ[𝓝 z₀]
      fun z ↦ 6 * f z * deriv f z ^ 2 + 3 * f z ^ 2 * deriv (deriv f) z := by
    filter_upwards [hf.eventually_analyticAt] with z hz
    have hloc : deriv (fun w ↦ f w ^ 3) =ᶠ[𝓝 z] fun w ↦ 3 * f w ^ 2 * deriv f w :=
      hz.eventually_analyticAt.mono fun w hw ↦ by
        rw [deriv_fun_pow hw.differentiableAt 3]; push_cast; ring
    rw [hloc.deriv_eq]
    have ha : HasDerivAt (fun w ↦ 3 * f w ^ 2) (6 * f z * deriv f z) z :=
      ((hz.differentiableAt.hasDerivAt.pow 2).const_mul (3 : ℂ)).congr_deriv (by ring)
    have hab : HasDerivAt (fun w ↦ 3 * f w ^ 2 * deriv f w)
        ((6 * f z * deriv f z) * deriv f z + (3 * f z ^ 2) * deriv (deriv f) z) z :=
      ha.mul hz.deriv.differentiableAt.hasDerivAt
    rw [hab.deriv]; ring
  have h2 : iteratedDeriv 2 (fun z ↦ f z ^ 3) z₀ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev2.self_of_nhds]; simp [hf0]
  have h3 : iteratedDeriv 3 (fun z ↦ f z ^ 3) z₀ = 6 * (deriv f z₀) ^ 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hev2.deriv_eq]
    have ha1 := hf.differentiableAt.hasDerivAt.const_mul (6 : ℂ)
    have ha2 : HasDerivAt (fun z ↦ deriv f z ^ 2) (2 * deriv f z₀ * deriv (deriv f) z₀) z₀ :=
      (hf.deriv.differentiableAt.hasDerivAt.pow 2).congr_deriv (by ring)
    have hb1 : HasDerivAt (fun z ↦ 3 * f z ^ 2) (6 * f z₀ * deriv f z₀) z₀ :=
      ((hf.differentiableAt.hasDerivAt.pow 2).const_mul (3 : ℂ)).congr_deriv (by ring)
    have hsum : HasDerivAt (fun z ↦ 6 * f z * deriv f z ^ 2 + 3 * f z ^ 2 * deriv (deriv f) z)
        ((6 * deriv f z₀ * deriv f z₀ ^ 2 + 6 * f z₀ * (2 * deriv f z₀ * deriv (deriv f) z₀)) +
          (6 * f z₀ * deriv f z₀ * deriv (deriv f) z₀ +
            3 * f z₀ ^ 2 * deriv (deriv (deriv f)) z₀)) z₀ :=
      (ha1.mul ha2).add (hb1.mul hf.deriv.deriv.differentiableAt.hasDerivAt)
    rw [hsum.deriv, hf0]; ring
  rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, h1, h2, h3]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero, hf0,
    zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, zero_add]

private lemma iteratedDeriv_three_j_cayleyInvComplex_tauHex_zero :
    iteratedDeriv 3 (fun w ↦ TauCeti.ModularForm.j
        (UpperHalfPlane.ofComplex (cayleyInvComplex tauHex w))) 0 / (Nat.factorial 3 : ℂ) =
      -13824 * (scaleHex : ℂ) ^ 3 := by
  let φ : ℂ → ℂ := cayleyInvComplex tauHex
  have hφ_an : AnalyticAt ℂ φ 0 := analyticAt_cayleyInvComplex tauHex zero_ne_one
  have hφ0 : φ 0 = (tauHex : ℂ) := by simp [φ, cayleyInvComplex_def]
  have hφ'0 : deriv φ 0 = ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (tauHex : ℂ) - starRingEnd ℂ (tauHex : ℂ) * w)
        (-starRingEnd ℂ (tauHex : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ (tauHex : ℂ))).const_sub _
    have h2 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - w) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
    have hq : HasDerivAt (fun w : ℂ ↦ ((tauHex : ℂ) - starRingEnd ℂ (tauHex : ℂ) * w) / (1 - w))
        ((tauHex : ℂ) - starRingEnd ℂ (tauHex : ℂ)) 0 :=
      (h1.div h2 (by norm_num)).congr_deriv (by ring)
    rw [show φ = fun w ↦ ((tauHex : ℂ) - starRingEnd ℂ (tauHex : ℂ) * w) / (1 - w)
        from funext (cayleyInvComplex_def tauHex), hq.deriv, ← Complex.re_add_im (tauHex : ℂ),
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, tauHex_re, tauHex_im]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hdE4 : deriv (⇑E₄ ∘ UpperHalfPlane.ofComplex) (tauHex : ℂ) =
      -(2 * Real.pi * Complex.I / 3) * E₆ tauHex := by
    have hD := congrFun Derivative.normalizedDerivOfComplex_E₄ tauHex
    simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
      E₄_tauHex_eq_zero, mul_zero, zero_sub, smul_eq_mul] at hD
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [inv_mul_eq_iff_eq_mul₀ hpi] at hD; rw [hD]; ring
  let f : ℂ → ℂ := fun w ↦ E₄ (UpperHalfPlane.ofComplex (φ w))
  let g : ℂ → ℂ := fun w ↦ (discriminant (UpperHalfPlane.ofComplex (φ w)))⁻¹
  have hE4_an : AnalyticAt ℂ (⇑E₄ ∘ UpperHalfPlane.ofComplex) (tauHex : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo E₄) tauHex.im_pos
  have hΔ_an : AnalyticAt ℂ (discriminant ∘ UpperHalfPlane.ofComplex) (tauHex : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex CuspForm.discriminant.holo' tauHex.im_pos
  have hf_an : AnalyticAt ℂ f 0 := hE4_an.comp_of_eq hφ_an hφ0
  have hg_an : AnalyticAt ℂ g 0 :=
    (hΔ_an.comp_of_eq hφ_an hφ0).inv (by simp [hφ0, discriminant_ne_zero tauHex])
  have hev : (fun w ↦ TauCeti.ModularForm.j (UpperHalfPlane.ofComplex (φ w))) =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ f w ^ 3 * g w :=
    (hφ_an.continuousAt.eventually
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hφ0.symm ▸ tauHex.im_pos))).mono
      fun w _ ↦ by simp only [f, g, TauCeti.ModularForm.j_apply, div_eq_mul_inv]
  have hdf0 : deriv f 0 = deriv (⇑E₄ ∘ UpperHalfPlane.ofComplex) (tauHex : ℂ) * deriv φ 0 := by
    have h1 : HasDerivAt (⇑E₄ ∘ UpperHalfPlane.ofComplex)
        (deriv (⇑E₄ ∘ UpperHalfPlane.ofComplex) (tauHex : ℂ)) (φ 0) := by
      rw [hφ0]; exact hE4_an.differentiableAt.hasDerivAt
    exact (h1.comp 0 hφ_an.differentiableAt.hasDerivAt).deriv
  have hg0 : g 0 = (-E₆ tauHex ^ 2 / 1728)⁻¹ := by
    simp only [g, hφ0, UpperHalfPlane.ofComplex_apply, discriminant_eq_E₄_cube_sub_E₆_sq,
      E₄_tauHex_eq_zero]; ring
  rw [hev.iteratedDeriv_eq,
    iteratedDeriv_three_of_vanish hf_an hg_an (by simp [f, hφ0, E₄_tauHex_eq_zero]),
    hdf0, hdE4, hφ'0, hg0]
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Complex.I_sq]; norm_num
  have hstep1 :
      6 * (-(2 * (Real.pi : ℂ) * Complex.I / 3) * E₆ tauHex *
        (((Real.sqrt 3 : ℝ) : ℂ) * Complex.I)) ^ 3 * (-E₆ tauHex ^ 2 / 1728)⁻¹ /
        (Nat.factorial 3 : ℂ) =
      -(512 * (Real.pi : ℂ) ^ 3 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 3 * E₆ tauHex) := by
    rw [show (Nat.factorial 3 : ℂ) = 6 by norm_num]; field_simp [E₆_tauHex_ne_zero]; rw [hI6]
    norm_num
  rw [hstep1, E₆_tauHex_eq_omegaHex, scaleHex_def]
  have hreal : -(512 * Real.pi ^ 3 * Real.sqrt 3 ^ 3 * (24 * Real.sqrt 3 * omegaHex ^ 6)) =
      -13824 * (2 * Real.pi * omegaHex ^ 2) ^ 3 := by
    have h4 : Real.sqrt 3 ^ 3 * Real.sqrt 3 = 9 := by
      calc Real.sqrt 3 ^ 3 * Real.sqrt 3 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    linear_combination -12288 * Real.pi ^ 3 * omegaHex ^ 6 * h4
  exact_mod_cast hreal

/-- The cubic Taylor coefficient of `w ↦ j(s_hex⁻¹(w))` at `w = 0` around the hexagonal point
`tauHex = e^{π i / 3}` equals `-13824`. -/
theorem iteratedDeriv_three_j_rescaledInvHex_zero :
    iteratedDeriv 3 (fun w ↦ TauCeti.ModularForm.j
        (UpperHalfPlane.ofComplex (cayleyInvComplex tauHex (w / (scaleHex : ℂ))))) 0 /
      (Nat.factorial 3 : ℂ) = -13824 := by
  let G : ℂ → ℂ := fun u ↦
    TauCeti.ModularForm.j (UpperHalfPlane.ofComplex (cayleyInvComplex tauHex u))
  have hG_an : AnalyticAt ℂ G 0 :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      TauCeti.ModularForm.j_mdifferentiable tauHex.im_pos).comp_of_eq
      (analyticAt_cayleyInvComplex tauHex zero_ne_one) (by simp [cayleyInvComplex_def])
  rw [show (fun w ↦ TauCeti.ModularForm.j
      (UpperHalfPlane.ofComplex (cayleyInvComplex tauHex (w / (scaleHex : ℂ))))) =
      fun w ↦ G ((scaleHex : ℂ)⁻¹ * w) by ext w; simp only [G, div_eq_inv_mul],
    iteratedDeriv_comp_const_mul_zero 3 hG_an ((scaleHex : ℂ)⁻¹), mul_div_assoc,
    iteratedDeriv_three_j_cayleyInvComplex_tauHex_zero]
  field_simp [Complex.ofReal_ne_zero.mpr scaleHex_pos.ne']

/-- The cubic Taylor coefficient of `w ↦ j((s_hex^alt)⁻¹(w))` at `w = 0` around the
`SL₂(ℤ)`-equivalent hexagonal point `tauHexAlt = 1/2 + i √3 / 6` equals `13824`. -/
theorem iteratedDeriv_three_j_rescaledInvHexAlt_zero :
    iteratedDeriv 3 (fun w ↦ TauCeti.ModularForm.j
        (UpperHalfPlane.ofComplex (cayleyInvComplex tauHexAlt (w / (scaleHex : ℂ))))) 0 /
      (Nat.factorial 3 : ℂ) = 13824 := by
  let F : ℂ → ℂ := fun w ↦ TauCeti.ModularForm.j
    (UpperHalfPlane.ofComplex (cayleyInvComplex tauHex (w / (scaleHex : ℂ))))
  have hsc : (scaleHex : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr scaleHex_pos.ne'
  have hF_an : AnalyticAt ℂ F 0 :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      TauCeti.ModularForm.j_mdifferentiable tauHex.im_pos).comp_of_eq
      ((analyticAt_cayleyInvComplex tauHex zero_ne_one).comp_of_eq
        (analyticAt_id.div analyticAt_const hsc) (by simp))
      (by simp [cayleyInvComplex_def])
  have hev : (fun w ↦ TauCeti.ModularForm.j
      (UpperHalfPlane.ofComplex (cayleyInvComplex tauHexAlt (w / (scaleHex : ℂ))))) =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ F (-w) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) scaleHex_pos] with w hw
    have hwn : ‖w‖ < scaleHex := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hA : UpperHalfPlane.ofComplex (cayleyInvComplex tauHexAlt (w / (scaleHex : ℂ))) =
        rescaledInvHexAlt w hwn := by
      have him := (rescaledInvHexAlt w hwn).im_pos
      rw [← UpperHalfPlane.coe_im, coe_rescaledInvHexAlt] at him
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]; ext; simp
    have hB : UpperHalfPlane.ofComplex (cayleyInvComplex tauHex (-w / (scaleHex : ℂ))) =
        rescaledInvHex (-w) (by simpa using hwn) := by
      have him := (rescaledInvHex (-w) (by simpa using hwn)).im_pos
      rw [← UpperHalfPlane.coe_im, coe_rescaledInvHex] at him
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]; ext; simp
    rw [hA, j_rescaledInvHexAlt_eq_j_rescaledInvHex_neg hwn, ← hB]
  rw [hev.iteratedDeriv_eq, show (fun w : ℂ ↦ F (-w)) = fun w ↦ F ((-1 : ℂ) * w) by ext w; simp,
    iteratedDeriv_comp_const_mul_zero 3 hF_an (-1 : ℂ), mul_div_assoc,
    iteratedDeriv_three_j_rescaledInvHex_zero]; norm_num

/-- At `tauHex = e^{π i / 3}`, the third Taylor coefficient of `w ↦ j(S_{tauHex}⁻¹(w))` at `w = 0`
equals `-13824 * scaleHex³`, whereas the unsigned third modular-derivative expression
`(4π Im tauHex)³ ∂³j(tauHex) / 3!` evaluates to `13824 * scaleHex³`, so the two quantities are
distinct and opposite in sign. -/
theorem zagier_cubic_sign_counterexample :
    iteratedDeriv 3 (fun w ↦ TauCeti.ModularForm.j
        (UpperHalfPlane.ofComplex (cayleyInvComplex tauHex w))) 0 / (Nat.factorial 3 : ℂ) =
      -13824 * (scaleHex : ℂ) ^ 3 ∧
    (4 * Real.pi * tauHex.im : ℂ) ^ 3 * iterZagierDeriv 0 3 TauCeti.ModularForm.j tauHex /
        (Nat.factorial 3 : ℂ) =
      13824 * (scaleHex : ℂ) ^ 3 ∧
    iteratedDeriv 3 (fun w ↦ TauCeti.ModularForm.j
        (UpperHalfPlane.ofComplex (cayleyInvComplex tauHex w))) 0 / (Nat.factorial 3 : ℂ) ≠
      (4 * Real.pi * tauHex.im : ℂ) ^ 3 * iterZagierDeriv 0 3 TauCeti.ModularForm.j tauHex /
        (Nat.factorial 3 : ℂ) := by
  have h1 := iteratedDeriv_three_j_cayleyInvComplex_tauHex_zero
  have h2 : (4 * Real.pi * tauHex.im : ℂ) ^ 3 *
      iterZagierDeriv 0 3 TauCeti.ModularForm.j tauHex / (Nat.factorial 3 : ℂ) =
      13824 * (scaleHex : ℂ) ^ 3 := by
    have hz := iteratedDeriv_comp_cayleyInvComplex_zero_zagier
      TauCeti.ModularForm.j_mdifferentiable tauHex 3
    rw [show (-4 * Real.pi * (tauHex.im : ℂ)) ^ 3 = -(4 * Real.pi * (tauHex.im : ℂ)) ^ 3 by ring,
      neg_mul] at hz
    have hdiv := congrArg (fun x : ℂ ↦ -x / (Nat.factorial 3 : ℂ)) hz
    simp only [neg_neg, neg_div] at hdiv; rw [← hdiv, h1]; ring
  have hne : (-13824 : ℂ) * (scaleHex : ℂ) ^ 3 ≠ 13824 * (scaleHex : ℂ) ^ 3 := fun h ↦
    mul_ne_zero (by norm_num : (27648 : ℂ) ≠ 0)
      (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr scaleHex_pos.ne')) (by linear_combination -h)
  exact ⟨h1, h2, by rw [h1, h2]; exact hne⟩

private lemma one_lt_scaleHex : (1 : ℝ) < scaleHex := by
  rw [scaleHex_eq]
  have hG23 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hG23_le : Real.Gamma (2 / 3) ≤ 152 / 100 := by
    have hconv := Real.convexOn_Gamma.2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 2))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
      (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hconv
    rw [show (2 / 3 : ℝ) * (1 / 2) + (1 / 3) * 1 = 2 / 3 by norm_num,
      Real.Gamma_one_half_eq, Real.Gamma_one] at hconv
    have hsqrt_pi : Real.sqrt Real.pi < 178 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
    linarith
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
  have hprod_gt : 36 / 10 < Real.Gamma (1 / 3) * Real.Gamma (2 / 3) := by
    rw [href, lt_div_iff₀ (by positivity)]
    have hsqrt3 : Real.sqrt 3 < 174 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [Real.pi_gt_d2]
  have hratio : (3 / 2 : ℝ) < Real.Gamma (1 / 3) / Real.Gamma (2 / 3) := by
    rw [lt_div_iff₀ hG23]; nlinarith
  have hcube : ((3 / 2 : ℝ)) ^ 3 < (Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) ^ 3 := by gcongr
  linarith [show ((3 / 2 : ℝ)) ^ 3 = 27 / 8 by norm_num]

private lemma hex_quarter_bounds :
    (gHex (1 / 4 : ℂ)).im = 0 ∧ (1 / 2 : ℝ) < (gHex (1 / 4 : ℂ)).re ∧
    (hHex (1 / 4 : ℂ)).im = 0 ∧ (0 : ℝ) < (hHex (1 / 4 : ℂ)).re ∧
      (hHex (1 / 4 : ℂ)).re < 1 / 2 := by
  have hmf : ∀ n : ℕ, |gHexCoeff n| ≤ 1 ∧ |hHexCoeff n| ≤ 1 := fun n ↦ by
    have hnat : multiFactorial 3 (3 * (n : ℤ) - 2) ^ 3 ≤ (3 * n).factorial ∧
        multiFactorial 3 (3 * (n : ℤ) - 1) ^ 3 ≤ (3 * n + 1).factorial := by
      induction n with
      | zero => simp
      | succ k ih =>
        have h1 : multiFactorial 3 (3 * ((k + 1 : ℕ) : ℤ) - 2) =
            (3 * k + 1) * multiFactorial 3 (3 * (k : ℤ) - 2) := by
          rw [multiFactorial_pos (by omega) (by omega),
            show 3 * ((k + 1 : ℕ) : ℤ) - 2 - (3 : ℕ) = 3 * (k : ℤ) - 2 by omega,
            show (3 * ((k + 1 : ℕ) : ℤ) - 2).toNat = 3 * k + 1 by omega]
        have h2 : multiFactorial 3 (3 * ((k + 1 : ℕ) : ℤ) - 1) =
            (3 * k + 2) * multiFactorial 3 (3 * (k : ℤ) - 1) := by
          rw [multiFactorial_pos (by omega) (by omega),
            show 3 * ((k + 1 : ℕ) : ℤ) - 1 - (3 : ℕ) = 3 * (k : ℤ) - 1 by omega,
            show (3 * ((k + 1 : ℕ) : ℤ) - 1).toNat = 3 * k + 2 by omega]
        refine ⟨?_, ?_⟩
        · rw [h1, mul_pow, show 3 * (k + 1) = 3 * k + 2 + 1 by omega,
            Nat.factorial_succ (3 * k + 2), Nat.factorial_succ (3 * k + 1),
            Nat.factorial_succ (3 * k)]
          calc (3 * k + 1) ^ 3 * multiFactorial 3 (3 * (k : ℤ) - 2) ^ 3
              ≤ ((3 * k + 3) * (3 * k + 2) * (3 * k + 1)) * (3 * k).factorial :=
                Nat.mul_le_mul (by nlinarith) ih.1
            _ = (3 * k + 2 + 1) * ((3 * k + 1 + 1) * ((3 * k + 1) * (3 * k).factorial)) := by ring
        · rw [h2, mul_pow, show 3 * (k + 1) + 1 = 3 * k + 3 + 1 by omega,
            Nat.factorial_succ (3 * k + 3), Nat.factorial_succ (3 * k + 2),
            Nat.factorial_succ (3 * k + 1)]
          calc (3 * k + 2) ^ 3 * multiFactorial 3 (3 * (k : ℤ) - 1) ^ 3
              ≤ ((3 * k + 4) * (3 * k + 3) * (3 * k + 2)) * (3 * k + 1).factorial :=
                Nat.mul_le_mul (by nlinarith) ih.2
            _ = (3 * k + 3 + 1) * ((3 * k + 2 + 1) * ((3 * k + 1 + 1) * (3 * k + 1).factorial)) :=
                by ring
    exact ⟨by
        rw [gHexCoeff_def, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity : (0 : ℚ) ≤ (multiFactorial 3 (3 * (n : ℤ) - 2) : ℚ) ^ 3),
          abs_of_nonneg (by positivity : (0 : ℚ) ≤ ((3 * n).factorial : ℚ)),
          div_le_one (by positivity)]; exact_mod_cast hnat.1,
      by rw [hHexCoeff_def, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity : (0 : ℚ) ≤ (multiFactorial 3 (3 * (n : ℤ) - 1) : ℚ) ^ 3),
          abs_of_nonneg (by positivity : (0 : ℚ) ≤ ((3 * n + 1).factorial : ℚ)),
          div_le_one (by positivity)]; exact_mod_cast hnat.2⟩
  have htail : ∀ (a : ℕ → ℝ), (∀ n, |a n| ≤ 1) →
      Summable (fun n : ℕ ↦ a n * (1 / 64 : ℝ) ^ n) ∧
        |∑' n : ℕ, a (n + 1) * (1 / 64 : ℝ) ^ (n + 1)| ≤ 1 / 63 := fun a ha ↦ by
    have hg64 : Summable (fun n : ℕ ↦ (1 / 64 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hbd (n : ℕ) : ‖a n * (1 / 64 : ℝ) ^ n‖ ≤ (1 / 64 : ℝ) ^ n := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64) n)]
      nlinarith [ha n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64) n]
    have hsum := Summable.of_norm_bounded hg64 hbd
    have hsum1 := hsum.comp_injective Nat.succ_injective
    refine ⟨hsum, ?_⟩
    calc |∑' n : ℕ, a (n + 1) * (1 / 64 : ℝ) ^ (n + 1)|
        = ‖∑' n : ℕ, a (n + 1) * (1 / 64 : ℝ) ^ (n + 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖a (n + 1) * (1 / 64 : ℝ) ^ (n + 1)‖ := norm_tsum_le_tsum_norm hsum1.norm
      _ ≤ ∑' n : ℕ, (1 / 64 : ℝ) ^ (n + 1) :=
          hsum1.norm.tsum_le_tsum (fun n ↦ hbd (n + 1)) (hg64.comp_injective Nat.succ_injective)
      _ = 1 / 63 := by
          rw [show (fun n : ℕ ↦ (1 / 64 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 64 : ℝ) * (1 / 64 : ℝ) ^ n
            by ext n; rw [pow_succ'], tsum_mul_left, tsum_geometric_of_lt_one (by norm_num)
            (by norm_num)]; norm_num
  obtain ⟨hsg, htg⟩ := htail (fun n ↦ (gHexCoeff n : ℝ)) fun n ↦ by exact_mod_cast (hmf n).1
  obtain ⟨hsh, hth⟩ := htail (fun n ↦ (hHexCoeff n : ℝ)) fun n ↦ by exact_mod_cast (hmf n).2
  have hgr : gHex (1 / 4 : ℂ) =
      ((∑' n : ℕ, (gHexCoeff n : ℝ) * (1 / 4 : ℝ) ^ (3 * n) : ℝ) : ℂ) := by
    simpa using gHex_ofReal (1 / 4 : ℝ)
  have hhr : hHex (1 / 4 : ℂ) =
      ((∑' n : ℕ, (hHexCoeff n : ℝ) * (1 / 4 : ℝ) ^ (3 * n + 1) : ℝ) : ℂ) := by
    simpa using hHex_ofReal (1 / 4 : ℝ)
  rw [hgr, hhr, Complex.ofReal_im, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_re,
    show (fun n : ℕ ↦ (gHexCoeff n : ℝ) * (1 / 4 : ℝ) ^ (3 * n)) =
      fun n ↦ (gHexCoeff n : ℝ) * (1 / 64 : ℝ) ^ n by ext n; rw [pow_mul]; norm_num,
    show (fun n : ℕ ↦ (hHexCoeff n : ℝ) * (1 / 4 : ℝ) ^ (3 * n + 1)) =
      fun n ↦ (1 / 4 : ℝ) * ((hHexCoeff n : ℝ) * (1 / 64 : ℝ) ^ n) by
      ext n; rw [pow_add, pow_one, pow_mul]; norm_num; ring,
    tsum_mul_left, hsg.tsum_eq_zero_add, hsh.tsum_eq_zero_add]
  have hg0 : (gHexCoeff 0 : ℝ) * (1 / 64 : ℝ) ^ 0 = 1 := by simp [gHexCoeff_zero]
  have hh0 : (hHexCoeff 0 : ℝ) * (1 / 64 : ℝ) ^ 0 = 1 := by simp [hHexCoeff_zero]
  have h1 := neg_abs_le (∑' n : ℕ, (gHexCoeff (n + 1) : ℝ) * (1 / 64 : ℝ) ^ (n + 1))
  have h2 := neg_abs_le (∑' n : ℕ, (hHexCoeff (n + 1) : ℝ) * (1 / 64 : ℝ) ^ (n + 1))
  have h3 := le_abs_self (∑' n : ℕ, (hHexCoeff (n + 1) : ℝ) * (1 / 64 : ℝ) ^ (n + 1))
  exact ⟨rfl, by linarith, rfl, by linarith, by linarith⟩

/-- Norm bound `‖hHex (1 / 4) / gHex (1 / 4)‖ < scaleHex`, placing `hHex (1 / 4) / gHex (1 / 4)`
inside the disc domain of `rescaledInvHex`. -/
theorem norm_hHex_div_gHex_quarter_lt :
    ‖hHex (1 / 4 : ℂ) / gHex (1 / 4 : ℂ)‖ < scaleHex := by
  obtain ⟨hg_im, hg_gt, hh_im, hh_pos, hh_lt⟩ := hex_quarter_bounds
  have hg_eq : gHex (1 / 4 : ℂ) = ((gHex (1 / 4 : ℂ)).re : ℂ) := Complex.ext rfl hg_im
  have hh_eq : hHex (1 / 4 : ℂ) = ((hHex (1 / 4 : ℂ)).re : ℂ) := Complex.ext rfl hh_im
  have hdiv : hHex (1 / 4 : ℂ) / gHex (1 / 4 : ℂ) =
      (((hHex (1 / 4 : ℂ)).re / (gHex (1 / 4 : ℂ)).re : ℝ) : ℂ) := by
    conv_lhs => rw [hh_eq, hg_eq, ← Complex.ofReal_div]
  rw [hdiv, Complex.norm_real, Real.norm_of_nonneg (div_pos hh_pos (by linarith)).le]
  exact ((div_lt_one (by linarith)).mpr (by linarith)).trans one_lt_scaleHex

/-- At `t = 1 / 4`, `rescaledInvHex (hHex (1 / 4) / gHex (1 / 4))` lies on the vertical boundary
ray `Re τ = 1 / 2` above `tauHex`, where `j` has strictly negative real part, whereas
`hesseJ (1 / 4)` is strictly positive; hence the two values are unequal. -/
theorem j_rescaledInvHex_ne_hesseJ_quarter :
    TauCeti.ModularForm.j
        (rescaledInvHex (hHex (1 / 4 : ℂ) / gHex (1 / 4 : ℂ)) norm_hHex_div_gHex_quarter_lt) ≠
      hesseJ (1 / 4 : ℂ) := by
  obtain ⟨hg_im, hg_gt, hh_im, hh_pos, hh_lt⟩ := hex_quarter_bounds
  have hg_eq : gHex (1 / 4 : ℂ) = ((gHex (1 / 4 : ℂ)).re : ℂ) := Complex.ext rfl hg_im
  have hh_eq : hHex (1 / 4 : ℂ) = ((hHex (1 / 4 : ℂ)).re : ℂ) := Complex.ext rfl hh_im
  set w : ℝ := (hHex (1 / 4 : ℂ)).re / (gHex (1 / 4 : ℂ)).re / scaleHex
  have hw_pos : 0 < w := div_pos (div_pos hh_pos (by linarith)) scaleHex_pos
  have hw_lt1 : w < 1 := (div_lt_one scaleHex_pos).mpr
    (((div_lt_one (by linarith)).mpr (by linarith)).trans one_lt_scaleHex)
  have hw_abs : |w| < 1 := by rw [abs_of_pos hw_pos]; exact hw_lt1
  have harg : (hHex (1 / 4 : ℂ) / gHex (1 / 4 : ℂ)) / (scaleHex : ℂ) = (w : ℂ) := by
    conv_lhs => rw [hh_eq, hg_eq, ← Complex.ofReal_div, ← Complex.ofReal_div]
  set y : ℝ := Real.sqrt 3 / 2 * ((1 + w) / (1 - w))
  have hy_gt : Real.sqrt 3 / 2 < y := by
    have hfrac : 1 < (1 + w) / (1 - w) := by rw [one_lt_div (sub_pos.mpr hw_lt1)]; linarith
    have hs3 : 0 < Real.sqrt 3 / 2 := by positivity
    dsimp only [y]; nlinarith
  have hpt : rescaledInvHex (hHex (1 / 4 : ℂ) / gHex (1 / 4 : ℂ)) norm_hHex_div_gHex_quarter_lt =
      hexRay y (by linarith [Real.sqrt_nonneg 3]) := by
    apply UpperHalfPlane.ext
    rw [coe_rescaledInvHex, harg, ← coe_cayleyInv tauHex (w : ℂ) (by simpa using hw_abs),
      cayleyInv_tauHex_ofReal hw_abs, coe_hexRay]
  have hLHS_neg : (TauCeti.ModularForm.j
      (rescaledInvHex (hHex (1 / 4 : ℂ) / gHex (1 / 4 : ℂ))
        norm_hHex_div_gHex_quarter_lt)).re < 0 := by
    rw [hpt, ← jHexRay_of_pos (by linarith [Real.sqrt_nonneg 3])]; exact jHexRay_neg hy_gt
  have hRHS_pos : 0 < (hesseJ (1 / 4 : ℂ)).re := by
    rw [hesseJ_def]
    have hval : (27 : ℂ) * (1 / 4 : ℂ) ^ 3 * ((8 - (1 / 4 : ℂ) ^ 3) / (1 + (1 / 4 : ℂ) ^ 3)) ^ 3 =
        ((27 * (1 / 4 : ℝ) ^ 3 * ((8 - (1 / 4 : ℝ) ^ 3) / (1 + (1 / 4 : ℝ) ^ 3)) ^ 3 : ℝ) : ℂ) :=
      by push_cast; rfl
    rw [hval, Complex.ofReal_re]; norm_num
  exact fun heq ↦ by linarith [congrArg Complex.re heq]

end HexSignCounterexample

/-! ### 3. Parity Comparison for the Square-Point Rational Expression -/

section SqTypoCounterexample

/-- The rational function `(192 + 256 t) ((3 + 4 t) / (1 - 4 t²))²` with linear `t` factors in the
numerator. -/
def literalRhsSq (t : ℂ) : ℂ := (192 + 256 * t) * ((3 + 4 * t) / (1 - 4 * t ^ 2)) ^ 2
/-- Definitional unfolding of `literalRhsSq`. -/
theorem literalRhsSq_def (t : ℂ) :
    literalRhsSq t = (192 + 256 * t) * ((3 + 4 * t) / (1 - 4 * t ^ 2)) ^ 2 := by rfl

/-- The complex derivative of `literalRhsSq` at `t = 0` equals `6912`. -/
theorem deriv_literalRhsSq_zero : deriv literalRhsSq 0 = 6912 := by
  rw [show literalRhsSq = fun t : ℂ ↦ (192 + 256 * t) * ((3 + 4 * t) / (1 - 4 * t ^ 2)) ^ 2
    from funext literalRhsSq_def]
  have h1 : HasDerivAt (fun t : ℂ ↦ 192 + 256 * t) 256 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (256 : ℂ)).const_add (192 : ℂ)
  have h2a : HasDerivAt (fun t : ℂ ↦ 3 + 4 * t) 4 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (4 : ℂ)).const_add (3 : ℂ)
  have h2b : HasDerivAt (fun t : ℂ ↦ 1 - 4 * t ^ 2) 0 0 := by
    simpa using (((hasDerivAt_pow 2 (0 : ℂ)).const_mul (4 : ℂ)).const_sub (1 : ℂ))
  have h2 : HasDerivAt (fun t : ℂ ↦ ((3 + 4 * t) / (1 - 4 * t ^ 2)) ^ 2) 24 0 :=
    ((h2a.div h2b (by norm_num)).pow 2).congr_deriv (by norm_num)
  have hp : HasDerivAt (fun t : ℂ ↦ (192 + 256 * t) * ((3 + 4 * t) / (1 - 4 * t ^ 2)) ^ 2)
      (256 * ((3 + 4 * 0) / (1 - 4 * 0 ^ 2)) ^ 2 + (192 + 256 * 0) * 24) 0 := h1.mul h2
  rw [hp.deriv]; norm_num

/-- Because `t ↦ j(s_sq⁻¹(hSq t / gSq t))` is an even analytic function on a neighborhood of `0`,
its complex derivative at `t = 0` vanishes. -/
theorem deriv_j_rescaledInvSq_ratio_zero :
    deriv (fun t : ℂ ↦ TauCeti.ModularForm.j
        (UpperHalfPlane.ofComplex (cayleyInvComplex tauSq (hSq t / gSq t / (scaleSq : ℂ))))) 0 =
      0 := by
  let F : ℂ → ℂ := fun t ↦ TauCeti.ModularForm.j
    (UpperHalfPlane.ofComplex (cayleyInvComplex tauSq (hSq t / gSq t / (scaleSq : ℂ))))
  have hrat_an : AnalyticAt ℂ (fun t : ℂ ↦ hSq t / gSq t / (scaleSq : ℂ)) 0 :=
    ((analyticOnNhd_hSq 0 (by simp)).div (analyticOnNhd_gSq 0 (by simp)) (by simp)).div
      analyticAt_const (Complex.ofReal_ne_zero.mpr scaleSq_pos.ne')
  have hF_an : AnalyticAt ℂ F 0 :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex TauCeti.ModularForm.j_mdifferentiable
      tauSq.im_pos).comp_of_eq
      ((analyticAt_cayleyInvComplex tauSq zero_ne_one).comp_of_eq hrat_an (by simp))
      (by simp [cayleyInvComplex_def])
  have heven : F =ᶠ[𝓝 (0 : ℂ)] fun t ↦ F (-t) := by
    filter_upwards [hrat_an.continuousAt.norm.tendsto.eventually
      (Iio_mem_nhds (by simp : ‖hSq 0 / gSq 0 / (scaleSq : ℂ)‖ < 1))] with t ht
    have hneg_arg : hSq (-t) / gSq (-t) / (scaleSq : ℂ) = -(hSq t / gSq t / (scaleSq : ℂ)) := by
      rw [hSq_neg, gSq_neg, neg_div, neg_div]
    have h1 : UpperHalfPlane.ofComplex (cayleyInvComplex tauSq (hSq t / gSq t / (scaleSq : ℂ))) =
        cayleyInv tauSq (hSq t / gSq t / (scaleSq : ℂ)) ht := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_cayleyInvComplex_pos tauSq ht)]; ext; simp
    have h2 : UpperHalfPlane.ofComplex (cayleyInvComplex tauSq (-(hSq t / gSq t / (scaleSq : ℂ)))) =
        cayleyInv tauSq (-(hSq t / gSq t / (scaleSq : ℂ))) (by simpa using ht) := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos
        (im_cayleyInvComplex_pos tauSq (by simpa using ht))]; ext; simp
    dsimp only [F]; rw [hneg_arg, h1, h2, j_cayleyInv_tauSq_neg ht]
  have hcomp : HasDerivAt (fun t : ℂ ↦ F (-t)) (-deriv F 0) 0 := by
    have hF0 : HasDerivAt F (deriv F 0) (-0) := by simpa using hF_an.differentiableAt.hasDerivAt
    exact (hF0.comp 0 (hasDerivAt_id (0 : ℂ)).neg).congr_deriv (by ring)
  have hd : deriv F 0 = -deriv F 0 := heven.deriv_eq.trans hcomp.deriv
  have hd2 : (2 : ℂ) * deriv F 0 = 0 := by linear_combination hd
  exact (mul_eq_zero.mp hd2).resolve_left two_ne_zero

/-- Norm bound `‖hSq (1 / 8) / gSq (1 / 8)‖ < scaleSq`, placing `hSq (1 / 8) / gSq (1 / 8)` inside
the disc domain of `rescaledInvSq`. -/
theorem norm_hSq_div_gSq_eighth_lt : ‖hSq (1 / 8 : ℂ) / gSq (1 / 8 : ℂ)‖ < scaleSq := by
  have hhalf : (1 / 2 : ℝ) < scaleSq := by
    rw [scaleSq_eq]
    have hG34 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    have hG34_le : Real.Gamma (3 / 4) ≤ 7 / 5 := by
      have hconv := Real.convexOn_Gamma.2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 2))
        (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at hconv
      rw [show (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * 1 = 3 / 4 by norm_num,
        Real.Gamma_one_half_eq, Real.Gamma_one] at hconv
      have hsqrt_pi : Real.sqrt Real.pi < 18 / 10 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
      linarith
    have href := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at href
    have hprod_gt : 4 < Real.Gamma (1 / 4) * Real.Gamma (3 / 4) := by
      rw [href, lt_div_iff₀ (by positivity)]
      have hsqrt2_gt : 14 / 10 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith [Real.pi_gt_three, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hratio : (2 : ℝ) < Real.Gamma (1 / 4) / Real.Gamma (3 / 4) := by
      rw [lt_div_iff₀ hG34]; nlinarith
    nlinarith
  have hcb : ∀ m : ℕ, gSqCoeff m ≤ 4 ^ m ∧ hSqCoeff m ≤ 4 ^ m := fun m ↦ by
    have hnat : multiFactorial 4 (4 * (m : ℤ) - 3) ^ 2 ≤ 4 ^ m * (2 * m).factorial ∧
        multiFactorial 4 (4 * (m : ℤ) - 1) ^ 2 ≤ 4 ^ m * (2 * m + 1).factorial := by
      induction m with
      | zero => simp
      | succ k ih =>
        have h1 : multiFactorial 4 (4 * ((k + 1 : ℕ) : ℤ) - 3) =
            (4 * k + 1) * multiFactorial 4 (4 * (k : ℤ) - 3) := by
          rw [multiFactorial_pos (by omega) (by omega),
            show 4 * ((k + 1 : ℕ) : ℤ) - 3 - (4 : ℕ) = 4 * (k : ℤ) - 3 by omega,
            show (4 * ((k + 1 : ℕ) : ℤ) - 3).toNat = 4 * k + 1 by omega]
        have h2 : multiFactorial 4 (4 * ((k + 1 : ℕ) : ℤ) - 1) =
            (4 * k + 3) * multiFactorial 4 (4 * (k : ℤ) - 1) := by
          rw [multiFactorial_pos (by omega) (by omega),
            show 4 * ((k + 1 : ℕ) : ℤ) - 1 - (4 : ℕ) = 4 * (k : ℤ) - 1 by omega,
            show (4 * ((k + 1 : ℕ) : ℤ) - 1).toNat = 4 * k + 3 by omega]
        refine ⟨?_, ?_⟩
        · rw [h1, mul_pow, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
            Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k)]
          calc (4 * k + 1) ^ 2 * multiFactorial 4 (4 * (k : ℤ) - 3) ^ 2
              ≤ (4 * ((2 * k + 2) * (2 * k + 1))) * (4 ^ k * (2 * k).factorial) :=
                Nat.mul_le_mul (by nlinarith) ih.1
            _ = 4 ^ (k + 1) * ((2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial)) := by
                rw [pow_succ']; ring
        · rw [h2, mul_pow, show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega,
            Nat.factorial_succ (2 * k + 2), Nat.factorial_succ (2 * k + 1)]
          calc (4 * k + 3) ^ 2 * multiFactorial 4 (4 * (k : ℤ) - 1) ^ 2
              ≤ (4 * ((2 * k + 3) * (2 * k + 2))) * (4 ^ k * (2 * k + 1).factorial) :=
                Nat.mul_le_mul (by nlinarith) ih.2
            _ = 4 ^ (k + 1) * ((2 * k + 2 + 1) * ((2 * k + 1 + 1) * (2 * k + 1).factorial)) := by
                rw [pow_succ']; ring
    exact ⟨by rw [gSqCoeff_def, div_le_iff₀ (by positivity)]; exact_mod_cast hnat.1,
      by rw [hSqCoeff_def, div_le_iff₀ (by positivity)]; exact_mod_cast hnat.2⟩
  have hg_real : gSq (1 / 8 : ℂ) =
      ((∑' n : ℕ, (gSqCoeff n : ℝ) * (1 / 8 : ℝ) ^ (2 * n) : ℝ) : ℂ) := by
    simpa using gSq_ofReal (1 / 8 : ℝ)
  have hh_real : hSq (1 / 8 : ℂ) =
      ((∑' n : ℕ, (hSqCoeff n : ℝ) * (1 / 8 : ℝ) ^ (2 * n + 1) : ℝ) : ℂ) := by
    simpa using hSq_ofReal (1 / 8 : ℝ)
  have hg_nn (n : ℕ) : (0 : ℝ) ≤ gSqCoeff n := by
    exact_mod_cast (by rw [gSqCoeff_def]; positivity : (0 : ℚ) ≤ gSqCoeff n)
  have hh_nn (n : ℕ) : (0 : ℝ) ≤ hSqCoeff n := by
    exact_mod_cast (by rw [hSqCoeff_def]; positivity : (0 : ℚ) ≤ hSqCoeff n)
  have hsum_g : Summable (fun n : ℕ ↦ (gSqCoeff n : ℝ) * (1 / 8 : ℝ) ^ (2 * n)) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hg_nn n) (by positivity)) (fun n ↦ by
      have hc : (gSqCoeff n : ℝ) ≤ 4 ^ n := by exact_mod_cast (hcb n).1
      rw [pow_mul, show ((1 / 8 : ℝ) ^ 2) = 1 / 64 by norm_num]
      calc (gSqCoeff n : ℝ) * (1 / 64 : ℝ) ^ n ≤ (4 : ℝ) ^ n * (1 / 64 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (1 / 16 : ℝ) ^ n := by rw [← mul_pow]; norm_num)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1))
  have hg_ge1 : 1 ≤ ∑' n : ℕ, (gSqCoeff n : ℝ) * (1 / 8 : ℝ) ^ (2 * n) :=
    (by simp [gSqCoeff_zero] : (gSqCoeff 0 : ℝ) * (1 / 8 : ℝ) ^ (2 * 0) = 1) ▸
      hsum_g.le_tsum 0 fun n _ ↦ mul_nonneg (hg_nn n) (by positivity)
  have hh_le_term (n : ℕ) :
      (hSqCoeff n : ℝ) * (1 / 8 : ℝ) ^ (2 * n + 1) ≤ (1 / 8 : ℝ) * (1 / 16 : ℝ) ^ n := by
    have hc : (hSqCoeff n : ℝ) ≤ 4 ^ n := by exact_mod_cast (hcb n).2
    rw [pow_add, pow_one, pow_mul, show ((1 / 8 : ℝ) ^ 2) = 1 / 64 by norm_num]
    calc (hSqCoeff n : ℝ) * ((1 / 64 : ℝ) ^ n * (1 / 8 : ℝ))
        ≤ (4 : ℝ) ^ n * ((1 / 64 : ℝ) ^ n * (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (1 / 8 : ℝ) * ((4 : ℝ) * (1 / 64)) ^ n := by rw [mul_pow]; ring
      _ = (1 / 8 : ℝ) * (1 / 16 : ℝ) ^ n := by norm_num
  have hgeom : Summable (fun n : ℕ ↦ (1 / 8 : ℝ) * (1 / 16 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)).mul_left _
  have hsum_h :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hh_nn n) (by positivity)) hh_le_term hgeom
  have hh_le : ∑' n : ℕ, (hSqCoeff n : ℝ) * (1 / 8 : ℝ) ^ (2 * n + 1) ≤ 1 / 4 := by
    have hle := hsum_h.tsum_le_tsum hh_le_term hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle; linarith
  rw [hh_real, hg_real, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hh_nn n) (by positivity))
      (by linarith))]
  exact ((div_lt_iff₀ (by linarith)).mpr (by linarith)).trans hhalf

/-- There exists `t : ℂ` with `‖t‖ = 1 / 8` and `‖hSq t / gSq t‖ < scaleSq` at which
`j (rescaledInvSq (hSq t / gSq t) ht) ≠ literalRhsSq t`, since the modular composition is even on
`{1 / 8, -1 / 8}` whereas `literalRhsSq (1 / 8) ≠ literalRhsSq (-1 / 8)`. -/
theorem literalRhsSq_not_eq_j_rescaledInvSq :
    ∃ (t : ℂ) (ht : ‖hSq t / gSq t‖ < scaleSq),
      ‖t‖ = 1 / 8 ∧
      TauCeti.ModularForm.j (rescaledInvSq (hSq t / gSq t) ht) ≠ literalRhsSq t := by
  have hpos := norm_hSq_div_gSq_eighth_lt
  have hneg : ‖hSq (-(1 / 8 : ℂ)) / gSq (-(1 / 8 : ℂ))‖ < scaleSq := by
    simpa [hSq_neg, gSq_neg, neg_div] using hpos
  have heven :
      TauCeti.ModularForm.j (rescaledInvSq (hSq (-(1 / 8 : ℂ)) / gSq (-(1 / 8 : ℂ))) hneg) =
        TauCeti.ModularForm.j (rescaledInvSq (hSq (1 / 8 : ℂ) / gSq (1 / 8 : ℂ)) hpos) := by
    have hnorm : ‖hSq (1 / 8 : ℂ) / gSq (1 / 8 : ℂ) / (scaleSq : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleSq_pos.le, div_lt_one scaleSq_pos]
      exact hpos
    have hpt : rescaledInvSq (hSq (-(1 / 8 : ℂ)) / gSq (-(1 / 8 : ℂ))) hneg =
        cayleyInv tauSq (-(hSq (1 / 8 : ℂ) / gSq (1 / 8 : ℂ) / (scaleSq : ℂ)))
          (by simpa using hnorm) := by
      apply UpperHalfPlane.ext
      rw [coe_rescaledInvSq, coe_cayleyInv, hSq_neg, gSq_neg, neg_div, neg_div]
    rw [hpt, j_cayleyInv_tauSq_neg hnorm]; congr 1; apply UpperHalfPlane.ext; simp
  have hlit_ne : literalRhsSq (1 / 8 : ℂ) ≠ literalRhsSq (-(1 / 8 : ℂ)) := by
    rw [literalRhsSq_def, literalRhsSq_def]; norm_num
  by_cases h : TauCeti.ModularForm.j (rescaledInvSq (hSq (1 / 8 : ℂ) / gSq (1 / 8 : ℂ)) hpos) =
      literalRhsSq (1 / 8 : ℂ)
  · exact ⟨-(1 / 8 : ℂ), hneg, by norm_num, by rw [heven, h]; exact hlit_ne⟩
  · exact ⟨1 / 8, hpos, by norm_num, h⟩

end SqTypoCounterexample

end Papers.arxiv_2107_12405

end
