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

public import Papers.arxiv_2106_03935.HexationCert
public import Papers.arxiv_2106_03935.HexationTetCert
public import Papers.arxiv_2106_03935.SchwarzKoenigsLift

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Rigorous Koenigs Certificate for Level-3 Hyper-Operator $F_3$ (`arXiv:2106.03935v1`, Section 5)

This module formalizes the Koenigs-coordinate convexity, MVT quadratic remainder, $M = 3$
telescoping interval evaluator `negPsiM3Bounds`, and verified numerical inequalities for the
tetration linearizer $\psi_2(x) = \Re(\mathrm{koenigsCoord}(\mathrm{tet}_{\sqrt{2}}, w_2, x))$
on $[1.41, w_2]$.

## Main declarations

* `psi2`, `psi2_concaveOn`, `psi2_fixedPtF2`, `deriv_psi2_fixedPtF2`, `psi2_tetReal`,
  `deriv_psi2_ge_one`, `negPsi2_sub_ge`, `negPsi2_le_mul_deriv`: concavity and monotonicity API
  for $\psi_2$ on $[1.41, 2]$.
* `negPsiM3Bounds`, `negPsiM3Bounds_spec`: sound $M = 3$ Koenigs telescoping evaluator for
  $-\psi_2(x)$.
* `w3Lo`, `w3Hi`, `y0Hi`, `z0Hi`, `phi3`, `phi3_strictAntiOn`, `fixedPtF3_mem_Ioo_of_phi3_eq`:
  rigorous bracket $w_3 \in (w_{3,\mathrm{lo}}/D, w_{3,\mathrm{hi}}/D)$ for the unique root of
  $-\psi_2(w) = -\psi_2(\sqrt{2}) \lambda_2^{w - 1}$ in $[1.41, w_2]$.
* `y0_lt_of_psi2_eq`, `z0_lt_of_psi2_eq`, `cert_schwarz_ineq`: certified upper bounds for
  $y_0 = F_3(\sqrt{2})$, $z_0 = F_3(w_2)$, and the final Schwarz contradiction inequality.

## Source correspondence

* `arXiv:2106.03935v1`, Section 5 (`main.tex` lines 647–669, `\label{ALGBND}`).
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators Real

namespace Papers.arxiv_2106_03935

private lemma certScale_eq : certScale = 100000000000 := by decide

private lemma w2_bounds_aux :
    141000000000 < w2Lo ∧ w2Lo < w2Hi ∧ w2Hi < 2 * certScale := by
  decide

private lemma fixedPtF2_gt_141 : (1.41 : ℝ) < fixedPtF2 := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have h141 : ((141000000000 : ℕ) : ℝ) / certScale = 1.41 := by rw [certScale_eq]; norm_num
  have hlt : (1.41 : ℝ) < (w2Lo : ℝ) / certScale := by
    rw [← h141]; exact div_lt_div_of_pos_right (by exact_mod_cast w2_bounds_aux.1) hD
  exact hlt.trans_le fixedPtF2_mem_Icc.1

private lemma fixedPtF2_lt_two : fixedPtF2 < 2 := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hlt : (w2Hi : ℝ) / certScale < 2 := by
    rw [div_lt_iff₀ hD]
    exact_mod_cast (by simpa [mul_comm] using w2_bounds_aux.2.2 : w2Hi < 2 * certScale)
  exact fixedPtF2_mem_Icc.2.trans_lt hlt

private lemma fixedPtF2_pos : 0 < fixedPtF2 := by linarith [fixedPtF2_gt_141]

/-! ### 1. Real Koenigs coordinate `psi2` on `[1.41, 2]` -/

/-- Real Koenigs linearization coordinate of `tet (Real.sqrt 2)` at `fixedPtF2`. -/
noncomputable def psi2 (x : ℝ) : ℝ :=
  (Dynamics.koenigsCoord (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) (x : ℂ)).re

/-- Definitional unfolding of `psi2`. -/
theorem psi2_def (x : ℝ) :
    psi2 x = (Dynamics.koenigsCoord (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) (x : ℂ)).re := by rfl

private lemma deriv_tet_sqrt_two_fixedPt_pos :
    0 < deriv tetReal fixedPtF2 := by
  rw [show tetReal = fun t : ℝ ↦ (tet (Real.sqrt 2) (t : ℂ)).re from funext tetReal_def]
  exact deriv_tet_real_pos sqrt_two_gt_one sqrt_two_lt_etaThreshold fixedPtF2_pos

private lemma deriv_tet_sqrt_two_fixedPt_lt_one :
    deriv tetReal fixedPtF2 < 1 := by
  have hmu : muBound < certScale := by decide
  have hlt : (muBound : ℝ) / certScale < 1 := (div_lt_one certScale_pos).mpr (by exact_mod_cast hmu)
  exact (deriv_tetReal_le_muBound fixedPtF2_gt_141.le).trans_lt hlt

private lemma deriv_tet_sqrt_two_at_w2 :
    deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) = ((deriv tetReal fixedPtF2 : ℝ) : ℂ) :=
  deriv_tet_sqrt_two_ofReal (by linarith [fixedPtF2_pos])

private lemma tet_sqrt_two_attracting_ball_data :
    AnalyticAt ℂ (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) ∧
      0 < ‖deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ)‖ ∧
      ‖deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ)‖ < 1 := by
  have han : AnalyticAt ℂ (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) :=
    analyticOnNhd_tet sqrt_two_gt_one sqrt_two_lt_etaThreshold (fixedPtF2 : ℂ)
      (by simpa using (by linarith [fixedPtF2_pos] : -1 < fixedPtF2))
  have hd_eq := deriv_tet_sqrt_two_at_w2
  have hnorm0 : 0 < ‖deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ)‖ := by
    rw [hd_eq, Complex.norm_real, Real.norm_of_nonneg deriv_tet_sqrt_two_fixedPt_pos.le]
    exact deriv_tet_sqrt_two_fixedPt_pos
  have hnorm1 : ‖deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ)‖ < 1 := by
    rw [hd_eq, Complex.norm_real, Real.norm_of_nonneg deriv_tet_sqrt_two_fixedPt_pos.le]
    exact deriv_tet_sqrt_two_fixedPt_lt_one
  exact ⟨han, hnorm0, hnorm1⟩

private lemma psi2_concaveOn_and_analytic :
    ConcaveOn ℝ (Set.Icc (1.41 : ℝ) 2) psi2 ∧
      ∀ x ∈ Set.Icc (1.41 : ℝ) 2,
        AnalyticAt ℂ (Dynamics.koenigsCoord (tet (Real.sqrt 2)) (fixedPtF2 : ℂ)) (x : ℂ) := by
  have hα1 := sqrt_two_gt_one
  have hαη := sqrt_two_lt_etaThreshold
  have hd_eq := deriv_tet_sqrt_two_at_w2
  have hre_pos : 0 < (deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ)).re := by
    rw [hd_eq, Complex.ofReal_re]; exact deriv_tet_sqrt_two_fixedPt_pos
  have hre_lt : (deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ)).re < 1 := by
    rw [hd_eq, Complex.ofReal_re]; exact deriv_tet_sqrt_two_fixedPt_lt_one
  have him : (deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ)).im = 0 := by
    rw [hd_eq, Complex.ofReal_im]
  exact concaveOn_koenigsCoord_real_Icc (differentiableOn_tet hα1 hαη)
    (tet_mapsTo_rightHalfPlane hα1 hαη)
    (fun x hx ↦ tet_real_im_eq_zero hα1 hαη (by linarith))
    (fun x hx ↦ (by norm_num : (0 : ℝ) < 1).trans
      (one_lt_re_tet hα1 hαη (by simpa [mem_rightHalfPlane_iff] using hx)))
    (fun x hx ↦ deriv_tet_real_pos hα1 hαη hx)
    (fun x hx ↦ (deriv2_tet_real_neg hα1 hαη hx).le)
    tet_sqrt_two_fixedPtF2 fixedPtF2_pos hre_pos hre_lt him (by norm_num)
    fun x hx ↦ tet_iterate_tendsto_w2 hx

/-- `psi2` is concave on `[1.41, 2]`. -/
theorem psi2_concaveOn : ConcaveOn ℝ (Set.Icc (1.41 : ℝ) 2) psi2 :=
  psi2_concaveOn_and_analytic.1

/-- `koenigsCoord` of `tet (Real.sqrt 2)` is analytic at every real `x ∈ [1.41, 2]`. -/
theorem analyticAt_koenigsCoord_tet {x : ℝ} (hx : x ∈ Set.Icc (1.41 : ℝ) 2) :
    AnalyticAt ℂ (Dynamics.koenigsCoord (tet (Real.sqrt 2)) (fixedPtF2 : ℂ)) (x : ℂ) :=
  psi2_concaveOn_and_analytic.2 x hx

private lemma tet_sqrt_two_iterate_real {x : ℝ} (hx : 0 < x) :
    ∀ k : ℕ, 0 < ((tet (Real.sqrt 2))^[k] (x : ℂ)).re ∧
      ((tet (Real.sqrt 2))^[k] (x : ℂ)).im = 0
  | 0 => ⟨by simpa using hx, by simp⟩
  | k + 1 => by
    have ih := tet_sqrt_two_iterate_real hx k
    rw [iterate_succ_apply']
    have hmem : (tet (Real.sqrt 2))^[k] (x : ℂ) ∈ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff]; exact ih.1
    have hreal : (tet (Real.sqrt 2))^[k] (x : ℂ) =
        (((tet (Real.sqrt 2))^[k] (x : ℂ)).re : ℂ) := Complex.ext rfl ih.2
    refine ⟨one_lt_re_tet sqrt_two_gt_one sqrt_two_lt_etaThreshold hmem |>.trans'
      (by norm_num), ?_⟩
    rw [hreal]
    exact tet_real_im_eq_zero sqrt_two_gt_one sqrt_two_lt_etaThreshold (by linarith [ih.1])

/-- For `x ∈ [1.41, 2]`, `Dynamics.koenigsCoord (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) (x : ℂ)` is
real and equals `(psi2 x : ℂ)`. -/
theorem koenigsCoord_tet_ofReal_eq {x : ℝ} (hx : x ∈ Set.Icc (1.41 : ℝ) 2) :
    Dynamics.koenigsCoord (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) (x : ℂ) = (psi2 x : ℂ) := by
  obtain ⟨han, hnorm0, hnorm1⟩ := tet_sqrt_two_attracting_ball_data
  have hd_eq := deriv_tet_sqrt_two_at_w2
  obtain ⟨rK, hrK, _, _, hconv, _, _, _⟩ :=
    Dynamics.exists_koenigs_attracting_ball han tet_sqrt_two_fixedPtF2 hnorm0 hnorm1
  obtain ⟨N, hN⟩ :=
    ((tet_iterate_tendsto_w2 hx).eventually (ball_mem_nhds (fixedPtF2 : ℂ) hrK)).exists
  have htend := (tendsto_koenigsApprox_of_iterate_mem_ball hnorm0 hconv hN).1
  have him_zero : ∀ k : ℕ,
      (Dynamics.koenigsApprox (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) k (x : ℂ)).im = 0 := fun k ↦ by
    rw [Dynamics.koenigsApprox_def, hd_eq]
    have hiter := tet_sqrt_two_iterate_real (by linarith [hx.1] : 0 < x) k
    have hsub : (tet (Real.sqrt 2))^[k] (x : ℂ) - (fixedPtF2 : ℂ) =
        ((((tet (Real.sqrt 2))^[k] (x : ℂ)).re - fixedPtF2 : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hiter.2])
    rw [hsub, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
  have htend_im := Complex.continuous_im.continuousAt.tendsto.comp htend
  have htend_zero : Tendsto
      (Complex.im ∘ fun k : ℕ ↦ Dynamics.koenigsApprox (tet (Real.sqrt 2))
        (fixedPtF2 : ℂ) k (x : ℂ)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (him_zero k).symm)
  have him : (Dynamics.koenigsCoord (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) (x : ℂ)).im = 0 :=
    tendsto_nhds_unique htend_im htend_zero
  exact Complex.ext (psi2_def x).symm (by simpa using him)

/-- `psi2` is differentiable at every `x ∈ [1.41, 2]`. -/
theorem differentiableAt_psi2 {x : ℝ} (hx : x ∈ Set.Icc (1.41 : ℝ) 2) :
    DifferentiableAt ℝ psi2 x := by
  have hc := (analyticAt_koenigsCoord_tet hx).differentiableAt.hasDerivAt.comp_ofReal
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).differentiableAt

/-- Value at the fixed point: `psi2 fixedPtF2 = 0`. -/
theorem psi2_fixedPtF2 : psi2 fixedPtF2 = 0 := by
  rw [psi2_def, Dynamics.koenigsCoord_self (show IsFixedPt (tet (Real.sqrt 2)) (fixedPtF2 : ℂ)
    from tet_sqrt_two_fixedPtF2), Complex.zero_re]

/-- Derivative at the fixed point: `deriv psi2 fixedPtF2 = 1`. -/
theorem deriv_psi2_fixedPtF2 : deriv psi2 fixedPtF2 = 1 := by
  obtain ⟨han, hnorm0, hnorm1⟩ := tet_sqrt_two_attracting_ball_data
  have hK1 := Dynamics.deriv_koenigsCoord_self han tet_sqrt_two_fixedPtF2 hnorm0 hnorm1
  have hw2_mem : fixedPtF2 ∈ Set.Icc (1.41 : ℝ) 2 :=
    ⟨fixedPtF2_gt_141.le, fixedPtF2_lt_two.le⟩
  have hc :=
    (analyticAt_koenigsCoord_tet hw2_mem).differentiableAt.hasDerivAt.comp_ofReal
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt fixedPtF2 hc
  have hfn : (⇑Complex.reCLM ∘ fun y : ℝ ↦ Dynamics.koenigsCoord (tet (Real.sqrt 2))
      (fixedPtF2 : ℂ) (y : ℂ)) = psi2 := funext fun y ↦ (psi2_def y).symm
  rw [hfn] at hr
  simpa [hK1] using hr.deriv

/-- Global Koenigs conjugation identity `psi2 (tetReal x) = deriv tetReal fixedPtF2 * psi2 x` on
`[1.41, 2]`. -/
theorem psi2_tetReal {x : ℝ} (hx : x ∈ Set.Icc (1.41 : ℝ) 2) :
    psi2 (tetReal x) = deriv tetReal fixedPtF2 * psi2 x := by
  obtain ⟨han, hnorm0, hnorm1⟩ := tet_sqrt_two_attracting_ball_data
  have hd_eq := deriv_tet_sqrt_two_at_w2
  obtain ⟨rK, hrK, _, hmaps, hconv, _, _, _⟩ :=
    Dynamics.exists_koenigs_attracting_ball han tet_sqrt_two_fixedPtF2 hnorm0 hnorm1
  obtain ⟨N, hN⟩ :=
    ((tet_iterate_tendsto_w2 hx).eventually (ball_mem_nhds (fixedPtF2 : ℂ) hrK)).exists
  have hN1 : (tet (Real.sqrt 2))^[N] (tet (Real.sqrt 2) (x : ℂ)) ∈ ball (fixedPtF2 : ℂ) rK := by
    rw [← iterate_succ_apply, iterate_succ_apply']
    exact hmaps hN
  have ht1 := (tendsto_koenigsApprox_of_iterate_mem_ball hnorm0 hconv hN).1
  have ht2 := (tendsto_koenigsApprox_of_iterate_mem_ball hnorm0 hconv hN1).1
  have hd_ne : deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) ≠ 0 := norm_pos_iff.mp hnorm0
  have hcomp_eq : (fun k : ℕ ↦ Dynamics.koenigsApprox (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) k
        (tet (Real.sqrt 2) (x : ℂ))) =
      fun k : ℕ ↦ deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) *
        Dynamics.koenigsApprox (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) (k + 1) (x : ℂ) :=
    funext fun k ↦ Dynamics.koenigsApprox_comp_apply hd_ne k (x : ℂ)
  have ht_rhs : Tendsto (fun k : ℕ ↦ deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) *
        Dynamics.koenigsApprox (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) (k + 1) (x : ℂ)) atTop
      (𝓝 (deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) *
        Dynamics.koenigsCoord (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) (x : ℂ))) :=
    ((tendsto_add_atTop_iff_nat 1).mpr ht1).const_mul _
  rw [hcomp_eq] at ht2
  have hkc := tendsto_nhds_unique ht2 ht_rhs
  have htet_c : tet (Real.sqrt 2) (x : ℂ) = (tetReal x : ℂ) :=
    Complex.ext (tetReal_def x).symm
      (tet_real_im_eq_zero sqrt_two_gt_one sqrt_two_lt_etaThreshold (by linarith [hx.1]))
  have hre := congrArg Complex.re hkc
  rw [htet_c, hd_eq, koenigsCoord_tet_ofReal_eq hx,
    koenigsCoord_tet_ofReal_eq (tetReal_mapsTo_Icc hx), Complex.ofReal_re,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact hre

/-- On `[1.41, fixedPtF2]`, `1 ≤ deriv psi2 x`. -/
theorem deriv_psi2_ge_one {x : ℝ} (hx : x ∈ Set.Icc (1.41 : ℝ) fixedPtF2) :
    1 ≤ deriv psi2 x := by
  have hx_Icc : x ∈ Set.Icc (1.41 : ℝ) 2 := ⟨hx.1, hx.2.trans fixedPtF2_lt_two.le⟩
  have hw_Icc : fixedPtF2 ∈ Set.Icc (1.41 : ℝ) 2 :=
    ⟨fixedPtF2_gt_141.le, fixedPtF2_lt_two.le⟩
  have hanti := psi2_concaveOn.antitoneOn_deriv fun t ht ↦ differentiableAt_psi2 ht
  simpa [deriv_psi2_fixedPtF2] using hanti hx_Icc hw_Icc hx.2

/-- Strict concavity lower bound `b - a ≤ (-psi2 a) - (-psi2 b)` for `1.41 ≤ a ≤ b ≤ fixedPtF2`. -/
theorem negPsi2_sub_ge {a b : ℝ} (ha : 1.41 ≤ a) (hab : a ≤ b) (hb : b ≤ fixedPtF2) :
    b - a ≤ (-psi2 a) - (-psi2 b) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  · have ha_Icc : a ∈ Set.Icc (1.41 : ℝ) 2 := ⟨ha, (hab.trans hb).trans fixedPtF2_lt_two.le⟩
    have hb_Icc : b ∈ Set.Icc (1.41 : ℝ) 2 := ⟨ha.trans hab, hb.trans fixedPtF2_lt_two.le⟩
    have hsl := psi2_concaveOn.deriv_le_slope ha_Icc hb_Icc hab_lt (differentiableAt_psi2 hb_Icc)
    rw [slope_def_field] at hsl
    have hd : 1 ≤ deriv psi2 b := deriv_psi2_ge_one ⟨ha.trans hab, hb⟩
    have h1 : 1 ≤ (psi2 b - psi2 a) / (b - a) := hd.trans hsl
    have hpos : 0 < b - a := sub_pos.mpr hab_lt
    have hmul := (le_div_iff₀ hpos).mp h1
    linarith

/-- Strict antitone property of `-psi2` on `[1.41, fixedPtF2]`. -/
theorem negPsi2_lt_of_lt {a b : ℝ} (ha : 1.41 ≤ a) (hab : a < b) (hb : b ≤ fixedPtF2) :
    -psi2 b < -psi2 a := by
  linarith [negPsi2_sub_ge ha hab.le hb]

/-- Positivity of `-psi2 x` on `[1.41, fixedPtF2)`. -/
theorem negPsi2_pos {x : ℝ} (hx1 : 1.41 ≤ x) (hx2 : x < fixedPtF2) :
    0 < -psi2 x := by
  have h := negPsi2_sub_ge hx1 hx2.le le_rfl
  rw [psi2_fixedPtF2, neg_zero, sub_zero] at h
  linarith

/-- Upper bound `-psi2 x ≤ (fixedPtF2 - x) * deriv psi2 x` on `[1.41, fixedPtF2]`. -/
theorem negPsi2_le_mul_deriv {x : ℝ} (hx : x ∈ Set.Icc (1.41 : ℝ) fixedPtF2) :
    -psi2 x ≤ (fixedPtF2 - x) * deriv psi2 x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp [psi2_fixedPtF2]
  · have hx_Icc : x ∈ Set.Icc (1.41 : ℝ) 2 := ⟨hx.1, hx.2.trans fixedPtF2_lt_two.le⟩
    have hw_Icc : fixedPtF2 ∈ Set.Icc (1.41 : ℝ) 2 :=
      ⟨fixedPtF2_gt_141.le, fixedPtF2_lt_two.le⟩
    have hsl := psi2_concaveOn.slope_le_deriv hx_Icc hw_Icc hlt (differentiableAt_psi2 hx_Icc)
    rw [slope_def_field, psi2_fixedPtF2, zero_sub] at hsl
    have hpos : 0 < fixedPtF2 - x := sub_pos.mpr hlt
    exact ((div_le_iff₀ hpos).mp hsl).trans_eq (mul_comm _ _)

/-! ### 2. MVT quadratic remainder bound for `tetReal` on `[1.41, fixedPtF2]` -/

private lemma hasDerivAt_deriv_tetReal {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv tetReal) (deriv (deriv tetReal) x) x := by
  have han := analyticOnNhd_tet sqrt_two_gt_one sqrt_two_lt_etaThreshold
  have hx1 : -1 < (x : ℂ).re := by simp; linarith
  have hdiff2 := (han.deriv (x : ℂ) hx1).differentiableAt.hasDerivAt
  have hre2 : HasDerivAt (fun y : ℝ ↦ (deriv (tet (Real.sqrt 2)) (y : ℂ)).re)
      (deriv (deriv (tet (Real.sqrt 2))) (x : ℂ)).re x := by
    simpa [Function.comp_def] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdiff2.comp_ofReal
  have hev : (fun t : ℝ ↦ (deriv (tet (Real.sqrt 2)) (t : ℂ)).re) =ᶠ[𝓝 x] deriv tetReal := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    have ht_pos : 0 < t := ht
    have h := congrArg Complex.re (deriv_tet_sqrt_two_ofReal (by linarith : -1 < t))
    simpa only [Complex.ofReal_re] using h
  have hd := hre2.congr_of_eventuallyEq hev.symm
  exact hd.congr_deriv hd.deriv.symm

private lemma deriv2_tetReal_neg {x : ℝ} (hx : 0 < x) :
    deriv (deriv tetReal) x < 0 := by
  have h := deriv2_tet_real_neg sqrt_two_gt_one sqrt_two_lt_etaThreshold hx
  have heq : (fun u : ℝ ↦ (tet (Real.sqrt 2) (u : ℂ)).re) = tetReal := funext fun u ↦ by
    rw [tetReal_def]
  rwa [heq] at h

/-- On `[1.41, fixedPtF2]`, the remainder `(fixedPtF2 - tetReal s) - λ₂ (fixedPtF2 - s)` lies in
`[0, (LBound / D) / 2 * (fixedPtF2 - s)^2]`. -/
theorem tetReal_linear_remainder_bounds {s : ℝ} (hs1 : 1.41 ≤ s) (hs2 : s ≤ fixedPtF2) :
    0 ≤ (fixedPtF2 - tetReal s) - deriv tetReal fixedPtF2 * (fixedPtF2 - s) ∧
      (fixedPtF2 - tetReal s) - deriv tetReal fixedPtF2 * (fixedPtF2 - s) ≤
        ((LBound : ℝ) / certScale) / 2 * (fixedPtF2 - s) ^ 2 := by
  set lam : ℝ := deriv tetReal fixedPtF2
  set L : ℝ := (LBound : ℝ) / certScale
  have hderiv_anti : AntitoneOn (deriv tetReal) (Set.Ici (1.41 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1.41) ?_ ?_ fun t ht ↦ ?_
    · exact fun t ht ↦
        (hasDerivAt_deriv_tetReal (by linarith [show 1.41 ≤ t from ht])).continuousAt
          |>.continuousWithinAt
    · rw [interior_Ici]
      exact fun t ht ↦
        (hasDerivAt_deriv_tetReal (by linarith [show 1.41 < t from ht])).differentiableAt
          |>.differentiableWithinAt
    · rw [interior_Ici] at ht
      exact (deriv2_tetReal_neg (by linarith [show 1.41 < t from ht])).le
  have hderiv_lip : ∀ t ∈ Set.Icc (1.41 : ℝ) fixedPtF2,
      deriv tetReal t - lam ≤ L * (fixedPtF2 - t) := fun t ht ↦ by
    let h : ℝ → ℝ := fun u ↦ deriv tetReal u + L * u
    have hmono : MonotoneOn h (Set.Ici (1.41 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1.41) ?_ ?_ fun u hu ↦ ?_
      · exact fun u hu ↦ ((hasDerivAt_deriv_tetReal
          (by linarith [show 1.41 ≤ u from hu])).continuousAt.add
          (continuousAt_const.mul continuousAt_id)).continuousWithinAt
      · rw [interior_Ici]
        exact fun u hu ↦ ((hasDerivAt_deriv_tetReal
          (by linarith [show 1.41 < u from hu])).differentiableAt.add
          (differentiableAt_const _ |>.mul differentiableAt_id)).differentiableWithinAt
      · rw [interior_Ici] at hu
        have hu_lt : 1.41 < u := hu
        have hu_pos : 0 < u := by linarith
        have hd : HasDerivAt (fun x : ℝ ↦ deriv tetReal x + L * x)
            (deriv (deriv tetReal) u + L) u := by
          simpa using (hasDerivAt_deriv_tetReal hu_pos).fun_add ((hasDerivAt_id u).const_mul L)
        change deriv (fun x : ℝ ↦ deriv tetReal x + L * x) u ≥ 0
        rw [hd.deriv]
        have hL := neg_deriv2_tetReal_le_LBound (x := u) hu_lt.le
        linarith
    have hle := hmono ht.1 fixedPtF2_gt_141.le ht.2
    dsimp only [h] at hle
    linarith
  let g₁ : ℝ → ℝ := fun t ↦ (fixedPtF2 - tetReal t) - lam * (fixedPtF2 - t)
  have hg₁_anti : AntitoneOn g₁ (Set.Icc (1.41 : ℝ) fixedPtF2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1.41 fixedPtF2) ?_ ?_ fun t ht ↦ ?_
    · exact fun t ht ↦
        ((continuousAt_const.sub (hasDerivAt_tetReal (by linarith [ht.1])).continuousAt).sub
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))).continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht ↦ ((differentiableAt_const _ |>.sub
        (hasDerivAt_tetReal (by linarith [ht.1])).differentiableAt).sub
        (differentiableAt_const _ |>.mul (differentiableAt_const _ |>.sub differentiableAt_id)))
        |>.differentiableWithinAt
    · rw [interior_Icc] at ht
      have hgt : HasDerivAt g₁ (lam - deriv tetReal t) t := by
        have h1 : HasDerivAt (fun u ↦ fixedPtF2 - tetReal u) (-deriv tetReal t) t := by
          simpa using (hasDerivAt_tetReal (by linarith [ht.1])).const_sub fixedPtF2
        have h2 : HasDerivAt (fun u ↦ lam * (fixedPtF2 - u)) (-lam) t := by
          simpa using ((hasDerivAt_id t).const_sub fixedPtF2).const_mul lam
        convert h1.sub h2 using 1; ring
      rw [hgt.deriv]
      linarith [hderiv_anti ht.1.le fixedPtF2_gt_141.le ht.2.le]
  let g₂ : ℝ → ℝ := fun t ↦ (L / 2) * (fixedPtF2 - t) ^ 2 - g₁ t
  have hg₂_anti : AntitoneOn g₂ (Set.Icc (1.41 : ℝ) fixedPtF2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1.41 fixedPtF2) ?_ ?_ fun t ht ↦ ?_
    · exact fun t ht ↦
        ((continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2)).sub
          ((continuousAt_const.sub (hasDerivAt_tetReal (by linarith [ht.1])).continuousAt).sub
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)))).continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht ↦ ((differentiableAt_const _ |>.mul
        ((differentiableAt_const _ |>.sub differentiableAt_id).pow 2)).sub
        ((differentiableAt_const _ |>.sub
          (hasDerivAt_tetReal (by linarith [ht.1])).differentiableAt).sub
        (differentiableAt_const _ |>.mul (differentiableAt_const _ |>.sub differentiableAt_id))))
        |>.differentiableWithinAt
    · rw [interior_Icc] at ht
      have hsq : HasDerivAt (fun u ↦ (L / 2) * (fixedPtF2 - u) ^ 2)
          (-L * (fixedPtF2 - t)) t := by
        have hsub : HasDerivAt (fun u ↦ fixedPtF2 - u) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub fixedPtF2
        convert ((hsub.pow 2).const_mul (L / 2)) using 1; ring
      have hg₁_d : HasDerivAt g₁ (lam - deriv tetReal t) t := by
        have h1 : HasDerivAt (fun u ↦ fixedPtF2 - tetReal u) (-deriv tetReal t) t := by
          simpa using (hasDerivAt_tetReal (by linarith [ht.1])).const_sub fixedPtF2
        have h2 : HasDerivAt (fun u ↦ lam * (fixedPtF2 - u)) (-lam) t := by
          simpa using ((hasDerivAt_id t).const_sub fixedPtF2).const_mul lam
        convert h1.sub h2 using 1; ring
      change deriv (fun u : ℝ ↦ (L / 2) * (fixedPtF2 - u) ^ 2 - g₁ u) t ≤ 0
      rw [(hsq.fun_sub hg₁_d).deriv]
      linarith [hderiv_lip t ⟨ht.1.le, ht.2.le⟩]
  have hw_mem : fixedPtF2 ∈ Set.Icc (1.41 : ℝ) fixedPtF2 := ⟨fixedPtF2_gt_141.le, le_rfl⟩
  have h1 := hg₁_anti ⟨hs1, hs2⟩ hw_mem hs2
  have h2 := hg₂_anti ⟨hs1, hs2⟩ hw_mem hs2
  have hg₁_w : g₁ fixedPtF2 = 0 := by simp [g₁, tetReal_fixedPtF2]
  have hg₂_w : g₂ fixedPtF2 = 0 := by simp [g₂, hg₁_w]
  rw [hg₁_w] at h1
  rw [hg₂_w] at h2
  dsimp only [g₁, g₂] at h1 h2
  exact ⟨h1, by linarith⟩

/-! ### 3. Sound `M = 3` Koenigs telescoping evaluator `negPsiM3Bounds` -/

private lemma lam2Lo_val : lam2Lo = 20862803726 := by decide
private lemma lam2Hi_val : lam2Hi = 20862812076 := by decide
private lemma LBound_val : LBound = 13009104942 := by decide
private lemma qHi_val : qHi = 24444686870 := by decide

/-- Fixed-point lower bound for $\lambda_2^3$ at scale $10^{11}$. -/
@[expose] def lam3Lo : ℕ := fmulLo (fmulLo lam2Lo lam2Lo) lam2Lo

/-- Fixed-point upper bound for $\lambda_2^3$ at scale $10^{11}$. -/
@[expose] def lam3Hi : ℕ := fmulHi (fmulHi lam2Hi lam2Hi) lam2Hi

/-- Fixed-point lower bound for $\lambda_2^4$ at scale $10^{11}$. -/
@[expose] def lam4Lo : ℕ := fmulLo lam3Lo lam2Lo

private lemma lam3Lo_val : lam3Lo = 908067258 := by
  simp only [lam3Lo, lam2Lo_val]; decide

private lemma lam3Hi_val : lam3Hi = 908068349 := by
  simp only [lam3Hi, lam2Hi_val]; decide

private lemma lam4Lo_val : lam4Lo = 189448289 := by
  simp only [lam4Lo, lam3Lo_val, lam2Lo_val]; decide

/-- Sound `M = 3` Koenigs telescoping interval evaluator for `-psi2 x`. -/
@[expose] def negPsiM3Bounds (xLo xHi : ℕ) : ℕ × ℕ :=
  let y1 := tetBounds xLo xHi
  let y2 := tetBounds y1.1 y1.2
  let y3 := tetBounds y2.1 y2.2
  let dyLo := w2Lo - y3.2
  let dyHi := w2Hi - y3.1
  let nPL := fdivLo dyLo lam3Hi
  let nPH := fdivHi dyHi lam3Lo +
    fdivHi (fmulHi LBound (fmulHi dyHi dyHi)) (2 * fmulLo lam4Lo (certScale - qHi))
  (nPL, nPH)

/-- Sufficient computable interval condition for soundness of `negPsiM3Bounds xLo xHi`. -/
@[expose] def NegPsiCertOk (xLo xHi : ℕ) : Prop :=
  let y1 := tetBounds xLo xHi
  let y2 := tetBounds y1.1 y1.2
  let y3 := tetBounds y2.1 y2.2
  141000000000 ≤ xLo ∧ xLo ≤ xHi ∧ xHi ≤ w2Hi ∧
  fmulHi xHi negLogLn2Hi ≤ 2 * certScale ∧ (rCoordBounds xLo xHi).2 ≤ 70000000000 ∧
  141000000000 ≤ y1.1 ∧ y1.2 ≤ w2Hi ∧
  fmulHi y1.2 negLogLn2Hi ≤ 2 * certScale ∧ (rCoordBounds y1.1 y1.2).2 ≤ 70000000000 ∧
  141000000000 ≤ y2.1 ∧ y2.2 ≤ w2Hi ∧
  fmulHi y2.2 negLogLn2Hi ≤ 2 * certScale ∧ (rCoordBounds y2.1 y2.2).2 ≤ 70000000000 ∧
  y3.1 ≤ w2Hi ∧ y3.2 ≤ w2Hi

private lemma lam3_lam4_bounds :
    (lam3Lo : ℝ) / certScale ≤ (deriv tetReal fixedPtF2) ^ 3 ∧
      (deriv tetReal fixedPtF2) ^ 3 ≤ (lam3Hi : ℝ) / certScale ∧
      (lam4Lo : ℝ) / certScale ≤ (deriv tetReal fixedPtF2) ^ 4 ∧
      0 < lam3Lo ∧ 0 < lam3Hi ∧ 0 < 2 * fmulLo lam4Lo (certScale - qHi) := by
  have hlam := lam2_mem_Icc
  have hlam_pos : 0 < deriv tetReal fixedPtF2 := deriv_tet_sqrt_two_fixedPt_pos
  have hlam2Lo_nn : 0 ≤ (lam2Lo : ℝ) / certScale := by positivity
  have hsq_lo : (fmulLo lam2Lo lam2Lo : ℝ) / certScale ≤ deriv tetReal fixedPtF2 ^ 2 := by
    rw [sq]; exact (fmulLo_le _ _).trans (mul_le_mul hlam.1 hlam.1 hlam2Lo_nn hlam_pos.le)
  have hcb_lo : (lam3Lo : ℝ) / certScale ≤ deriv tetReal fixedPtF2 ^ 3 := by
    rw [pow_succ]
    exact (fmulLo_le _ _).trans (mul_le_mul hsq_lo hlam.1 hlam2Lo_nn (sq_nonneg _))
  have hsq_hi : deriv tetReal fixedPtF2 ^ 2 ≤ (fmulHi lam2Hi lam2Hi : ℝ) / certScale := by
    rw [sq]; exact (mul_le_mul hlam.2 hlam.2 hlam_pos.le (by positivity)).trans (le_fmulHi _ _)
  have hcb_hi : deriv tetReal fixedPtF2 ^ 3 ≤ (lam3Hi : ℝ) / certScale := by
    rw [pow_succ]
    exact (mul_le_mul hsq_hi hlam.2 hlam_pos.le (by positivity)).trans (le_fmulHi _ _)
  have hq_lo : (lam4Lo : ℝ) / certScale ≤ deriv tetReal fixedPtF2 ^ 4 := by
    rw [pow_succ]
    exact (fmulLo_le _ _).trans (mul_le_mul hcb_lo hlam.1 hlam2Lo_nn (by positivity))
  have hpos : 0 < lam3Lo ∧ 0 < lam3Hi ∧ 0 < 2 * fmulLo lam4Lo (certScale - qHi) := by
    simp only [lam3Lo_val, lam3Hi_val, lam4Lo_val, qHi_val, certScale_eq]
    decide
  exact ⟨hcb_lo, hcb_hi, hq_lo, hpos.1, hpos.2.1, hpos.2.2⟩

private lemma tetReal_mapsTo_Icc_w2 {y : ℝ} (hy1 : 1.41 ≤ y) (hy2 : y ≤ fixedPtF2) :
    1.41 ≤ tetReal y ∧ tetReal y ≤ fixedPtF2 := by
  have hy_mem : y ∈ Set.Icc (1.41 : ℝ) 2 := ⟨hy1, hy2.trans fixedPtF2_lt_two.le⟩
  have h1 := (tetReal_mapsTo_Icc hy_mem).1
  have hmono : tetReal y ≤ tetReal fixedPtF2 := by
    rw [tetReal_def, tetReal_def]
    exact (strictMonoOn_tet_real sqrt_two_gt_one sqrt_two_lt_etaThreshold).monotoneOn
      (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith [fixedPtF2_pos])) hy2
  exact ⟨h1, by rwa [tetReal_fixedPtF2] at hmono⟩

private lemma koenigs_negPsi_tail_bounds {y : ℝ} (hy1 : 1.41 ≤ y) (hy2 : y ≤ fixedPtF2) :
    fixedPtF2 - y ≤ -psi2 y ∧
      -psi2 y ≤ (fixedPtF2 - y) +
        (((LBound : ℝ) / certScale) * (fixedPtF2 - y) ^ 2) /
          (2 * deriv tetReal fixedPtF2 * (1 - (qHi : ℝ) / certScale)) := by
  set lam : ℝ := deriv tetReal fixedPtF2
  set L : ℝ := (LBound : ℝ) / certScale
  set mu : ℝ := (muBound : ℝ) / certScale
  set q : ℝ := (qHi : ℝ) / certScale
  have hlam_pos : 0 < lam := deriv_tet_sqrt_two_fixedPt_pos
  have hlam_lt : lam < 1 := deriv_tet_sqrt_two_fixedPt_lt_one
  have hq_b := muBound_sq_div_lam2_le_qHi
  have hq_nn : 0 ≤ mu ^ 2 / lam := div_nonneg (sq_nonneg _) hlam_pos.le
  have hq_lt1 : q < 1 := hq_b.2
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hy_Icc : y ∈ Set.Icc (1.41 : ℝ) 2 := ⟨hy1, hy2.trans fixedPtF2_lt_two.le⟩
  let d : ℕ → ℝ := fun k ↦ fixedPtF2 - tetReal^[k] y
  have hyk_mem : ∀ k : ℕ, 1.41 ≤ tetReal^[k] y ∧ tetReal^[k] y ≤ fixedPtF2 := fun k ↦ by
    induction k with
    | zero => exact ⟨hy1, hy2⟩
    | succ k ih => rw [iterate_succ_apply']; exact tetReal_mapsTo_Icc_w2 ih.1 ih.2
  have hd_nn : ∀ k : ℕ, 0 ≤ d k := fun k ↦ sub_nonneg.mpr (hyk_mem k).2
  have hd_le_mu : ∀ k : ℕ, d k ≤ mu ^ k * d 0 := fun k ↦ by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      dsimp only [d] at ih ⊢
      rw [iterate_succ_apply', pow_succ']
      have hcon := tetReal_contraction (hyk_mem k).1 fixedPtF2_gt_141.le
      rw [tetReal_fixedPtF2] at hcon
      have hab1 : |tetReal (tetReal^[k] y) - fixedPtF2| = fixedPtF2 - tetReal (tetReal^[k] y) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (tetReal_mapsTo_Icc_w2 (hyk_mem k).1
          (hyk_mem k).2).2)]
      have hab2 : |tetReal^[k] y - fixedPtF2| = fixedPtF2 - tetReal^[k] y := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hyk_mem k).2)]
      rw [hab1, hab2] at hcon
      have hmu_eq : ((muBound : ℝ) / certScale) = mu := rfl
      rw [hmu_eq] at hcon
      exact hcon.trans
        ((mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ mu)).trans_eq (mul_assoc _ _ _).symm)
  have hstep : ∀ k : ℕ, 0 ≤ d (k + 1) / lam ^ (k + 1) - d k / lam ^ k ∧
      d (k + 1) / lam ^ (k + 1) - d k / lam ^ k ≤
        (L * d 0 ^ 2 / (2 * lam)) * q ^ k := fun k ↦ by
    have hrem := tetReal_linear_remainder_bounds (hyk_mem k).1 (hyk_mem k).2
    have hrew : d (k + 1) / lam ^ (k + 1) - d k / lam ^ k =
        (d (k + 1) - lam * d k) / lam ^ (k + 1) := by
      dsimp only [d]; rw [pow_succ]; field_simp [hlam_pos.ne']
    have hd_succ : d (k + 1) = fixedPtF2 - tetReal (tetReal^[k] y) := by
      dsimp only [d]; rw [iterate_succ_apply']
    rw [hrew, hd_succ]
    refine ⟨div_nonneg hrem.1 (pow_nonneg hlam_pos.le _), ?_⟩
    have h1 : (fixedPtF2 - tetReal (tetReal^[k] y) - lam * d k) / lam ^ (k + 1) ≤
        (L / 2 * d k ^ 2) / lam ^ (k + 1) :=
      div_le_div_of_nonneg_right hrem.2 (pow_nonneg hlam_pos.le _)
    have h2 : d k ^ 2 ≤ (mu ^ 2) ^ k * d 0 ^ 2 := by
      calc d k ^ 2 ≤ (mu ^ k * d 0) ^ 2 :=
            pow_le_pow_left₀ (hd_nn k) (hd_le_mu k) 2
        _ = (mu ^ 2) ^ k * d 0 ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
    have h3 : (L / 2 * d k ^ 2) / lam ^ (k + 1) ≤
        (L * d 0 ^ 2 / (2 * lam)) * (mu ^ 2 / lam) ^ k := by
      have hdiv_pow : (mu ^ 2) ^ k / lam ^ (k + 1) = (mu ^ 2 / lam) ^ k / lam := by
        rw [div_pow, pow_succ]; ring
      calc (L / 2 * d k ^ 2) / lam ^ (k + 1)
          ≤ (L / 2 * ((mu ^ 2) ^ k * d 0 ^ 2)) / lam ^ (k + 1) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
              (pow_nonneg hlam_pos.le _)
        _ = (L * d 0 ^ 2 / 2) * ((mu ^ 2) ^ k / lam ^ (k + 1)) := by ring
        _ = (L * d 0 ^ 2 / (2 * lam)) * (mu ^ 2 / lam) ^ k := by rw [hdiv_pow]; ring
    have h4 : (L * d 0 ^ 2 / (2 * lam)) * (mu ^ 2 / lam) ^ k ≤
        (L * d 0 ^ 2 / (2 * lam)) * q ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_nn hq_b.1 k) (by positivity)
    exact h1.trans (h3.trans h4)
  have hmono : Monotone (fun k : ℕ ↦ d k / lam ^ k) := monotone_nat_of_le_succ fun k ↦ by
    linarith [(hstep k).1]
  have hsum : ∀ n : ℕ, d n / lam ^ n ≤
      d 0 + (L * d 0 ^ 2 / (2 * lam)) * ∑ k ∈ Finset.range n, q ^ k := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [ih, (hstep n).2]
  have hgeom_le : ∀ n : ℕ, ∑ k ∈ Finset.range n, q ^ k ≤ (1 - q)⁻¹ := fun n ↦
    (summable_geometric_of_lt_one (hq_nn.trans hq_b.1) hq_lt1).sum_le_tsum (Finset.range n)
      (fun _ _ ↦ pow_nonneg (hq_nn.trans hq_b.1) _) |>.trans_eq
      (tsum_geometric_of_lt_one (hq_nn.trans hq_b.1) hq_lt1)
  have htend_d : Tendsto (fun k : ℕ ↦ d k / lam ^ k) atTop (𝓝 (-psi2 y)) := by
    obtain ⟨han_w, hnorm0, hnorm1⟩ := tet_sqrt_two_attracting_ball_data
    have hd_eq := deriv_tet_sqrt_two_at_w2
    obtain ⟨rK, hrK, _, _, hconv, _, _, _⟩ :=
      Dynamics.exists_koenigs_attracting_ball han_w tet_sqrt_two_fixedPtF2 hnorm0 hnorm1
    obtain ⟨N, hN⟩ :=
      ((tet_iterate_tendsto_w2 hy_Icc).eventually (ball_mem_nhds (fixedPtF2 : ℂ) hrK)).exists
    have htend := (tendsto_koenigsApprox_of_iterate_mem_ball hnorm0 hconv hN).1
    have htend_re := Complex.continuous_re.continuousAt.tendsto.comp htend
    have hneg_lim := htend_re.neg
    have hfn_eq : (fun k : ℕ ↦ -(Dynamics.koenigsApprox (tet (Real.sqrt 2))
          (fixedPtF2 : ℂ) k (y : ℂ)).re) = fun k : ℕ ↦ d k / lam ^ k := funext fun k ↦ by
      have hiter_eq : (tet (Real.sqrt 2))^[k] (y : ℂ) = (tetReal^[k] y : ℂ) := by
        induction k with
        | zero => rfl
        | succ m ih =>
          rw [iterate_succ_apply', iterate_succ_apply', ih]
          exact Complex.ext (tetReal_def _).symm
            (tet_real_im_eq_zero sqrt_two_gt_one sqrt_two_lt_etaThreshold
              (by linarith [(hyk_mem m).1]))
      rw [Dynamics.koenigsApprox_def, hd_eq, hiter_eq]
      have hc : (lam : ℂ)⁻¹ ^ k * ((tetReal^[k] y : ℂ) - (fixedPtF2 : ℂ)) =
          ((lam⁻¹ ^ k * (tetReal^[k] y - fixedPtF2) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.ofReal_re]
      dsimp only [d]; rw [inv_pow, div_eq_inv_mul]; ring
    change Tendsto (fun k : ℕ ↦ -(Dynamics.koenigsApprox (tet (Real.sqrt 2))
      (fixedPtF2 : ℂ) k (y : ℂ)).re) atTop (𝓝 (-psi2 y)) at hneg_lim
    rw [hfn_eq] at hneg_lim
    exact hneg_lim
  refine ⟨?_, ?_⟩
  · have hle : d 0 ≤ -psi2 y := by
      have h0 : d 0 / lam ^ 0 = d 0 := by simp
      rw [← h0]
      exact ge_of_tendsto htend_d (Eventually.of_forall fun k ↦ hmono (Nat.zero_le k))
    exact hle
  · have hup : ∀ n : ℕ, d n / lam ^ n ≤ d 0 + (L * d 0 ^ 2) / (2 * lam * (1 - q)) := fun n ↦ by
      have h1 := hsum n
      have h2 := mul_le_mul_of_nonneg_left (hgeom_le n)
        (by positivity : 0 ≤ L * d 0 ^ 2 / (2 * lam))
      have hrew : (L * d 0 ^ 2 / (2 * lam)) * (1 - q)⁻¹ = (L * d 0 ^ 2) / (2 * lam * (1 - q)) := by
        field_simp [hlam_pos.ne', h1q_pos.ne']
      linarith
    exact le_of_tendsto htend_d (Eventually.of_forall hup)

/-- Soundness of `negPsiM3Bounds`: for `x ∈ [xLo / D, xHi / D]` satisfying `NegPsiCertOk xLo xHi`
and `x ≤ fixedPtF2`, `-psi2 x ∈ [nPL / D, nPH / D]`. -/
theorem negPsiM3Bounds_spec {xLo xHi : ℕ} {x : ℝ}
    (hxLo : (xLo : ℝ) / certScale ≤ x) (hxHi : x ≤ (xHi : ℝ) / certScale)
    (hx_w2 : x ≤ fixedPtF2) (hok : NegPsiCertOk xLo xHi) :
    -psi2 x ∈ Set.Icc (((negPsiM3Bounds xLo xHi).1 : ℝ) / certScale)
      (((negPsiM3Bounds xLo xHi).2 : ℝ) / certScale) := by
  dsimp only [NegPsiCertOk] at hok
  rcases hok with ⟨hx_ge, _, hx_le, hprod0, hcap0, hy1_ge, hy1_le, hprod1, hcap1,
    hy2_ge, hy2_le, hprod2, hcap2, hy3_lo_le, hy3_hi_le⟩
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hx141 : (1.41 : ℝ) ≤ x := by
    have h141 : ((141000000000 : ℕ) : ℝ) / certScale = 1.41 := by rw [certScale_eq]; norm_num
    rw [← h141]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hx_ge) hD.le).trans hxLo
  have hy1 := tetReal_mem_Icc hxLo hxHi hprod0 hcap0
  have hy2 := tetReal_mem_Icc hy1.1 hy1.2 hprod1 hcap1
  have hy3 := tetReal_mem_Icc hy2.1 hy2.2 hprod2 hcap2
  set y₃ : ℝ := tetReal (tetReal (tetReal x))
  have hy₃_Icc1 : 1.41 ≤ tetReal x ∧ tetReal x ≤ fixedPtF2 := tetReal_mapsTo_Icc_w2 hx141 hx_w2
  have hy₃_Icc2 : 1.41 ≤ tetReal (tetReal x) ∧ tetReal (tetReal x) ≤ fixedPtF2 :=
    tetReal_mapsTo_Icc_w2 hy₃_Icc1.1 hy₃_Icc1.2
  have hy₃_Icc3 : 1.41 ≤ y₃ ∧ y₃ ≤ fixedPtF2 := tetReal_mapsTo_Icc_w2 hy₃_Icc2.1 hy₃_Icc2.2
  have hpsi1 := psi2_tetReal ⟨hx141, hx_w2.trans fixedPtF2_lt_two.le⟩
  have hpsi2 := psi2_tetReal ⟨hy₃_Icc1.1, hy₃_Icc1.2.trans fixedPtF2_lt_two.le⟩
  have hpsi3 := psi2_tetReal ⟨hy₃_Icc2.1, hy₃_Icc2.2.trans fixedPtF2_lt_two.le⟩
  set lam : ℝ := deriv tetReal fixedPtF2
  have hlam_pos : 0 < lam := deriv_tet_sqrt_two_fixedPt_pos
  have hpsi_rel : -psi2 y₃ = lam ^ 3 * (-psi2 x) := by
    rw [show y₃ = tetReal (tetReal (tetReal x)) from rfl, hpsi3, hpsi2, hpsi1]; ring
  have htail := koenigs_negPsi_tail_bounds hy₃_Icc3.1 hy₃_Icc3.2
  obtain ⟨h3lo, h3hi, h4lo, h3lo_pos, h3hi_pos, hden_pos_nat⟩ := lam3_lam4_bounds
  let y1p := tetBounds xLo xHi
  let y2p := tetBounds y1p.1 y1p.2
  let y3p := tetBounds y2p.1 y2p.2
  let dyLo : ℕ := w2Lo - y3p.2
  let dyHi : ℕ := w2Hi - y3p.1
  have hy3_1 : (y3p.1 : ℝ) / certScale ≤ y₃ := hy3.1
  have hy3_2 : y₃ ≤ (y3p.2 : ℝ) / certScale := hy3.2
  have hdy_lo : (dyLo : ℝ) / certScale ≤ fixedPtF2 - y₃ := by
    by_cases hle : y3p.2 ≤ w2Lo
    · dsimp [dyLo]
      rw [Nat.cast_sub hle, sub_div]
      linarith [fixedPtF2_mem_Icc.1, hy3_2]
    · have h0 : dyLo = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0, Nat.cast_zero, zero_div]
      linarith [hy₃_Icc3.2]
  have hy3_lo_le' : y3p.1 ≤ w2Hi := hy3_lo_le
  have hdy_hi : fixedPtF2 - y₃ ≤ (dyHi : ℝ) / certScale := by
    dsimp [dyHi]
    rw [Nat.cast_sub hy3_lo_le', sub_div]
    linarith [fixedPtF2_mem_Icc.2, hy3_1]
  have hdy_nn : 0 ≤ fixedPtF2 - y₃ := sub_nonneg.mpr hy₃_Icc3.2
  dsimp only [negPsiM3Bounds]
  change -psi2 x ∈ Set.Icc ((fdivLo dyLo lam3Hi : ℝ) / certScale)
    (((fdivHi dyHi lam3Lo +
      fdivHi (fmulHi LBound (fmulHi dyHi dyHi)) (2 * fmulLo lam4Lo (certScale - qHi)) : ℕ) : ℝ) /
      certScale)
  constructor
  · have hdiv :
        ((dyLo : ℝ) / certScale) / ((lam3Hi : ℝ) / certScale) ≤ (fixedPtF2 - y₃) / lam ^ 3 :=
      div_le_div₀ hdy_nn hdy_lo (pow_pos hlam_pos 3) h3hi
    have hmain : (fixedPtF2 - y₃) / lam ^ 3 ≤ -psi2 x := by
      rw [div_le_iff₀ (pow_pos hlam_pos 3), mul_comm (-psi2 x), ← hpsi_rel]
      exact htail.1
    exact (fdivLo_le h3hi_pos).trans (hdiv.trans hmain)
  · have h1q_pos : 0 < 1 - (qHi : ℝ) / certScale := sub_pos.mpr muBound_sq_div_lam2_le_qHi.2
    have hmain : -psi2 x ≤ (fixedPtF2 - y₃) / lam ^ 3 +
        (((LBound : ℝ) / certScale) * (fixedPtF2 - y₃) ^ 2) /
          (2 * lam ^ 4 * (1 - (qHi : ℝ) / certScale)) := by
      have hdiv := div_le_div_of_nonneg_right htail.2 (pow_pos hlam_pos 3).le
      have hrew1 : (-psi2 y₃) / lam ^ 3 = -psi2 x := by
        rw [hpsi_rel, mul_div_cancel_left₀ _ (pow_ne_zero 3 hlam_pos.ne')]
      have hrew2 : ((fixedPtF2 - y₃) + (((LBound : ℝ) / certScale) * (fixedPtF2 - y₃) ^ 2) /
          (2 * lam * (1 - (qHi : ℝ) / certScale))) / lam ^ 3 =
          (fixedPtF2 - y₃) / lam ^ 3 +
            (((LBound : ℝ) / certScale) * (fixedPtF2 - y₃) ^ 2) /
              (2 * lam ^ 4 * (1 - (qHi : ℝ) / certScale)) := by
        have h4 : 2 * lam ^ 4 * (1 - (qHi : ℝ) / certScale) =
            (2 * lam * (1 - (qHi : ℝ) / certScale)) * lam ^ 3 := by ring
        rw [add_div, div_div, h4]
      rw [hrew1, hrew2] at hdiv
      exact hdiv
    have hlam3Lo_pos : (0 : ℝ) < (lam3Lo : ℝ) / certScale :=
      div_pos (by exact_mod_cast h3lo_pos) hD
    have ht1 : (fixedPtF2 - y₃) / lam ^ 3 ≤ (fdivHi dyHi lam3Lo : ℝ) / certScale := by
      have hdiv1 :
          (fixedPtF2 - y₃) / lam ^ 3 ≤ ((dyHi : ℝ) / certScale) / ((lam3Lo : ℝ) / certScale) :=
        div_le_div₀ (by positivity) hdy_hi hlam3Lo_pos h3lo
      exact hdiv1.trans (le_fdivHi h3lo_pos)
    have hsq_hi : (fixedPtF2 - y₃) ^ 2 ≤ (fmulHi dyHi dyHi : ℝ) / certScale := by
      rw [sq]
      exact (mul_le_mul hdy_hi hdy_hi hdy_nn (by positivity)).trans (le_fmulHi _ _)
    have hnum_hi : ((LBound : ℝ) / certScale) * (fixedPtF2 - y₃) ^ 2 ≤
        (fmulHi LBound (fmulHi dyHi dyHi) : ℝ) / certScale :=
      (mul_le_mul_of_nonneg_left hsq_hi (by positivity)).trans (le_fmulHi _ _)
    have hden_lo : ((2 * fmulLo lam4Lo (certScale - qHi) : ℕ) : ℝ) / certScale ≤
        2 * lam ^ 4 * (1 - (qHi : ℝ) / certScale) := by
      have hq_le : qHi ≤ certScale := qHi_lt_certScale.le
      have homq : ((certScale - qHi : ℕ) : ℝ) / certScale = 1 - (qHi : ℝ) / certScale := by
        rw [Nat.cast_sub hq_le, sub_div, div_self hD.ne']
      have hmul_lo : (fmulLo lam4Lo (certScale - qHi) : ℝ) / certScale ≤
          lam ^ 4 * (1 - (qHi : ℝ) / certScale) := by
        calc (fmulLo lam4Lo (certScale - qHi) : ℝ) / certScale
            ≤ ((lam4Lo : ℝ) / certScale) * (((certScale - qHi : ℕ) : ℝ) / certScale) :=
              fmulLo_le _ _
          _ = ((lam4Lo : ℝ) / certScale) * (1 - (qHi : ℝ) / certScale) := by rw [homq]
          _ ≤ lam ^ 4 * (1 - (qHi : ℝ) / certScale) :=
              mul_le_mul_of_nonneg_right h4lo h1q_pos.le
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul_lo (by norm_num : (0 : ℝ) ≤ 2)
    have hden_pos : (0 : ℝ) < ((2 * fmulLo lam4Lo (certScale - qHi) : ℕ) : ℝ) / certScale :=
      div_pos (by exact_mod_cast hden_pos_nat) hD
    have ht2 : (((LBound : ℝ) / certScale) * (fixedPtF2 - y₃) ^ 2) /
          (2 * lam ^ 4 * (1 - (qHi : ℝ) / certScale)) ≤
        (fdivHi (fmulHi LBound (fmulHi dyHi dyHi)) (2 * fmulLo lam4Lo (certScale - qHi)) : ℝ) /
          certScale := by
      have hdiv2 := div_le_div₀ (by positivity) hnum_hi hden_pos hden_lo
      exact hdiv2.trans (le_fdivHi hden_pos_nat)
    rw [Nat.cast_add, add_div]
    exact hmain.trans (add_le_add ht1 ht2)

/-! ### 4. Certified constants `w₃`, `y₀`, `z₀` and Schwarz contradiction inequality -/

/-- Fixed-point lower bound for $w_3$ at scale $10^{11}$. -/
@[expose] def w3Lo : ℕ := 148430000000

/-- Fixed-point upper bound for $w_3$ at scale $10^{11}$. -/
@[expose] def w3Hi : ℕ := 148452000000

/-- Certified upper bound for $y_0 = F_3(\sqrt{2})$ at scale $10^{11}$. -/
@[expose] def y0Hi : ℕ := 147720000000

/-- Certified upper bound for $z_0 = F_3(w_2)$ at scale $10^{11}$. -/
@[expose] def z0Hi : ℕ := 149066000000

private lemma negPsiCertOk_of_steps {xLo xHi : ℕ}
    (y1 y2 y3 : ℕ × ℕ) (hy1 : tetBounds xLo xHi = y1)
    (hy2 : tetBounds y1.1 y1.2 = y2) (hy3 : tetBounds y2.1 y2.2 = y3)
    (h01 : 141000000000 ≤ xLo) (h02 : xLo ≤ xHi) (h03 : xHi ≤ w2Hi)
    (h04 : fmulHi xHi negLogLn2Hi ≤ 2 * certScale) (h05 : (rCoordBounds xLo xHi).2 ≤ 70000000000)
    (h11 : 141000000000 ≤ y1.1) (h12 : y1.2 ≤ w2Hi)
    (h13 : fmulHi y1.2 negLogLn2Hi ≤ 2 * certScale)
    (h14 : (rCoordBounds y1.1 y1.2).2 ≤ 70000000000)
    (h21 : 141000000000 ≤ y2.1) (h22 : y2.2 ≤ w2Hi)
    (h23 : fmulHi y2.2 negLogLn2Hi ≤ 2 * certScale)
    (h24 : (rCoordBounds y2.1 y2.2).2 ≤ 70000000000)
    (h31 : y3.1 ≤ w2Hi) (h32 : y3.2 ≤ w2Hi) :
    NegPsiCertOk xLo xHi := by
  dsimp only [NegPsiCertOk]
  rw [hy1, hy2, hy3]
  exact ⟨h01, h02, h03, h04, h05, h11, h12, h13, h14, h21, h22, h23, h24, h31, h32⟩

private lemma sqrt2_tb1 : tetBounds sqrt2Lo sqrt2Hi = (151994639434, 151994648970) := by
  decide
private lemma sqrt2_tb2 :
    tetBounds 151994639434 151994648970 = (154305994015, 154306005055) := by
  decide
private lemma sqrt2_tb3 :
    tetBounds 154305994015 154306005055 = (154793045994, 154793057218) := by
  decide
private lemma sqrt2_negPsi_val :
    negPsiM3Bounds sqrt2Lo sqrt2Hi = (14168843363, 14179825190) := by
  simp only [negPsiM3Bounds, sqrt2_tb1, sqrt2_tb2, sqrt2_tb3, LBound_val, lam3Lo_val,
    lam3Hi_val, lam4Lo_val, qHi_val]
  decide

private lemma w3Lo_tb1 : tetBounds w3Lo w3Lo = (153542257254, 153542266442) := by decide
private lemma w3Lo_tb2 :
    tetBounds 153542257254 153542266442 = (154632811894, 154632822774) := by
  decide
private lemma w3Lo_tb3 :
    tetBounds 154632811894 154632822774 = (154861403087, 154861414260) := by
  decide
private lemma w3Lo_negPsi_val :
    negPsiM3Bounds w3Lo w3Lo = (6641101417, 6646196988) := by
  simp only [negPsiM3Bounds, w3Lo_tb1, w3Lo_tb2, w3Lo_tb3, LBound_val, lam3Lo_val,
    lam3Hi_val, lam4Lo_val, qHi_val]
  decide

private lemma w3Hi_tb1 : tetBounds w3Hi w3Hi = (153547018366, 153547027546) := by decide
private lemma w3Hi_tb2 :
    tetBounds 153547018366 153547027546 = (154633812928, 154633823806) := by
  decide
private lemma w3Hi_tb3 :
    tetBounds 154633812928 154633823806 = (154861612274, 154861623442) := by
  decide
private lemma w3Hi_negPsi_val :
    negPsiM3Bounds w3Hi w3Hi = (6618065486, 6623148950) := by
  simp only [negPsiM3Bounds, w3Hi_tb1, w3Hi_tb2, w3Hi_tb3, LBound_val, lam3Lo_val,
    lam3Hi_val, lam4Lo_val, qHi_val]
  decide

private lemma y0Hi_tb1 : tetBounds y0Hi y0Hi = (153388283044, 153388292264) := by decide
private lemma y0Hi_tb2 :
    tetBounds 153388283044 153388292264 = (154600424086, 154600434977) := by
  decide
private lemma y0Hi_tb3 :
    tetBounds 154600424086 154600434977 = (154854634480, 154854645654) := by
  decide
private lemma y0Hi_negPsi_val :
    negPsiM3Bounds y0Hi y0Hi = (7386486498, 7391975003) := by
  simp only [negPsiM3Bounds, y0Hi_tb1, y0Hi_tb2, y0Hi_tb3, LBound_val, lam3Lo_val,
    lam3Hi_val, lam4Lo_val, qHi_val]
  decide

private lemma z0Hi_tb1 : tetBounds z0Hi z0Hi = (153679656674, 153679665832) := by decide
private lemma z0Hi_tb2 :
    tetBounds 153679656674 153679665832 = (154661689549, 154661700414) := by
  decide
private lemma z0Hi_tb3 :
    tetBounds 154661689549 154661700414 = (154867437089, 154867448253) := by
  decide
private lemma z0Hi_negPsi_val :
    negPsiM3Bounds z0Hi z0Hi = (5976614762, 5981394161) := by
  simp only [negPsiM3Bounds, z0Hi_tb1, z0Hi_tb2, z0Hi_tb3, LBound_val, lam3Lo_val,
    lam3Hi_val, lam4Lo_val, qHi_val]
  decide

private lemma cert_koenigs_ok :
    NegPsiCertOk sqrt2Lo sqrt2Hi ∧
    NegPsiCertOk w3Lo w3Lo ∧
    NegPsiCertOk w3Hi w3Hi ∧
    NegPsiCertOk y0Hi y0Hi ∧
    NegPsiCertOk z0Hi z0Hi ∧
    u2Hi * (negPsiM3Bounds sqrt2Lo sqrt2Hi).2 < certScale * certScale ∧
    fmulHi (negPsiM3Bounds sqrt2Lo sqrt2Hi).2
      (expNegHalfHorner15Hi (fmulLo (w3Lo - certScale) u2Lo)) <
        (negPsiM3Bounds w3Lo w3Lo).1 ∧
    (negPsiM3Bounds w3Hi w3Hi).2 <
      fmulLo (negPsiM3Bounds sqrt2Lo sqrt2Hi).1
        (expNegHalfHorner15Lo (fmulHi (w3Hi - certScale) u2Hi)) ∧
    (negPsiM3Bounds y0Hi y0Hi).2 <
      fmulLo (negPsiM3Bounds sqrt2Lo sqrt2Hi).1
        (expNegHalfHorner15Lo (fmulHi (sqrt2Hi - certScale) u2Hi)) ∧
    (negPsiM3Bounds z0Hi z0Hi).2 <
      fmulLo (negPsiM3Bounds sqrt2Lo sqrt2Hi).1
        (expNegHalfHorner15Lo (fmulHi (w2Hi - certScale) u2Hi)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact negPsiCertOk_of_steps _ _ _ sqrt2_tb1 sqrt2_tb2 sqrt2_tb3
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact negPsiCertOk_of_steps _ _ _ w3Lo_tb1 w3Lo_tb2 w3Lo_tb3
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact negPsiCertOk_of_steps _ _ _ w3Hi_tb1 w3Hi_tb2 w3Hi_tb3
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact negPsiCertOk_of_steps _ _ _ y0Hi_tb1 y0Hi_tb2 y0Hi_tb3
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact negPsiCertOk_of_steps _ _ _ z0Hi_tb1 z0Hi_tb2 z0Hi_tb3
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · rw [sqrt2_negPsi_val]; decide
  · rw [sqrt2_negPsi_val, w3Lo_negPsi_val]; decide
  · rw [sqrt2_negPsi_val, w3Hi_negPsi_val]; decide
  · rw [sqrt2_negPsi_val, y0Hi_negPsi_val]; decide
  · rw [sqrt2_negPsi_val, z0Hi_negPsi_val]; decide

private lemma cert_scalar_checks_ok :
    141000000000 < w3Lo ∧ w3Lo < w3Hi ∧ w3Hi < w2Lo ∧
    141000000000 < y0Hi ∧ y0Hi < w2Lo ∧
    141000000000 < z0Hi ∧ z0Hi < w2Lo ∧
    certScale ≤ w3Lo ∧ certScale ≤ sqrt2Lo ∧ sqrt2Hi < w2Lo ∧
    fmulHi (w3Lo - certScale) u2Hi ≤ 2 * certScale ∧
    fmulHi (w3Hi - certScale) u2Hi ≤ 2 * certScale ∧
    fmulHi (sqrt2Hi - certScale) u2Hi ≤ 2 * certScale ∧
    fmulHi (w2Hi - certScale) u2Hi ≤ 2 * certScale ∧
    (w2Hi - w3Lo) * u2Hi < certScale * certScale ∧
    2 * y0Hi * z0Hi ≤ 2 * w3Lo ^ 2 ∧
    2 * ((w2Hi - w3Lo) * u2Hi) ^ 4 * (y0Hi + w3Hi) * (z0Hi + w3Hi) <
      (2 * w3Lo ^ 2 - 2 * y0Hi * z0Hi) * certScale ^ 8 := by
  decide

/-- Order relations for certified constants relative to `1.41` and `fixedPtF2`. -/
theorem w3_y0_z0_order :
    (1.41 : ℝ) < (w3Lo : ℝ) / certScale ∧
      (w3Lo : ℝ) / certScale < (w3Hi : ℝ) / certScale ∧
      (w3Hi : ℝ) / certScale < fixedPtF2 ∧
      (1.41 : ℝ) < (y0Hi : ℝ) / certScale ∧ (y0Hi : ℝ) / certScale < fixedPtF2 ∧
      (1.41 : ℝ) < (z0Hi : ℝ) / certScale ∧ (z0Hi : ℝ) / certScale < fixedPtF2 := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have h141 : ((141000000000 : ℕ) : ℝ) / certScale = 1.41 := by rw [certScale_eq]; norm_num
  have hc := cert_scalar_checks_ok
  have hw2 := fixedPtF2_mem_Icc.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h141]; exact div_lt_div_of_pos_right (by exact_mod_cast hc.1) hD
  · exact div_lt_div_of_pos_right (by exact_mod_cast hc.2.1) hD
  · exact (div_lt_div_of_pos_right (by exact_mod_cast hc.2.2.1) hD).trans_le hw2
  · rw [← h141]; exact div_lt_div_of_pos_right (by exact_mod_cast hc.2.2.2.1) hD
  · exact (div_lt_div_of_pos_right (by exact_mod_cast hc.2.2.2.2.1) hD).trans_le hw2
  · rw [← h141]; exact div_lt_div_of_pos_right (by exact_mod_cast hc.2.2.2.2.2.1) hD
  · exact (div_lt_div_of_pos_right (by exact_mod_cast hc.2.2.2.2.2.2.1) hD).trans_le hw2

/-- Certified upper bound `((w2Hi - w3Lo) / D) * (u2Hi / D) < 1` for the multiplier $\lambda_3$. -/
theorem lam3_bound_lt_one :
    (((w2Hi : ℝ) - (w3Lo : ℝ)) / certScale) * ((u2Hi : ℝ) / certScale) < 1 := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hle : w3Lo ≤ w2Hi := by decide
  rw [div_mul_div_comm, div_lt_one (mul_pos hD hD)]
  have hnat : (w2Hi - w3Lo) * u2Hi < certScale * certScale :=
    cert_scalar_checks_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR : (((w2Hi - w3Lo) * u2Hi : ℕ) : ℝ) < ((certScale * certScale : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast [hle] at hR
  exact hR

/-- Verified bracket for `-psi2 (Real.sqrt 2)`. -/
theorem negPsi2_sqrt2_mem_Icc :
    -psi2 (Real.sqrt 2) ∈ Set.Icc (((negPsiM3Bounds sqrt2Lo sqrt2Hi).1 : ℝ) / certScale)
      (((negPsiM3Bounds sqrt2Lo sqrt2Hi).2 : ℝ) / certScale) := by
  have hlt_w2 : Real.sqrt 2 ≤ fixedPtF2 := by
    have h1 : Real.sqrt 2 < (w2Lo : ℝ) / certScale :=
      sqrt2_mem_Icc.2.trans_lt (div_lt_div_of_pos_right
        (by exact_mod_cast cert_scalar_checks_ok.2.2.2.2.2.2.2.2.2.1) certScale_pos)
    exact h1.le.trans fixedPtF2_mem_Icc.1
  exact negPsiM3Bounds_spec sqrt2_mem_Icc.1 sqrt2_mem_Icc.2 hlt_w2 cert_koenigs_ok.1

private lemma negPsi2_sqrt2_pos : 0 < -psi2 (Real.sqrt 2) := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have h141_le : (1.41 : ℝ) ≤ Real.sqrt 2 := by
    have h141 : ((141000000000 : ℕ) : ℝ) / certScale = 1.41 := by rw [certScale_eq]; norm_num
    have hnat : 141000000000 ≤ sqrt2Lo := by decide
    have hdiv : ((141000000000 : ℕ) : ℝ) / certScale ≤ (sqrt2Lo : ℝ) / certScale :=
      div_le_div_of_nonneg_right (by exact_mod_cast hnat) hD.le
    exact (h141.symm.le.trans hdiv).trans sqrt2_mem_Icc.1
  have h1 : Real.sqrt 2 < (w2Lo : ℝ) / certScale :=
    sqrt2_mem_Icc.2.trans_lt (div_lt_div_of_pos_right
      (by exact_mod_cast cert_scalar_checks_ok.2.2.2.2.2.2.2.2.2.1) hD)
  exact negPsi2_pos h141_le (h1.trans_le fixedPtF2_mem_Icc.1)

/-- Certified contraction condition `(-Real.log λ₂) * (-psi2 (Real.sqrt 2)) < 1`. -/
theorem negLogLam2_mul_negPsi2_sqrt2_lt_one :
    (-Real.log (deriv tetReal fixedPtF2)) * (-psi2 (Real.sqrt 2)) < 1 := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hu2 := negLogLam2_mem_Icc
  have hp2 := negPsi2_sqrt2_mem_Icc
  have hsqrt_pos : 0 < -psi2 (Real.sqrt 2) := negPsi2_sqrt2_pos
  have hmul : (-Real.log (deriv tetReal fixedPtF2)) * (-psi2 (Real.sqrt 2)) ≤
      ((u2Hi : ℝ) / certScale) * (((negPsiM3Bounds sqrt2Lo sqrt2Hi).2 : ℝ) / certScale) :=
    mul_le_mul hu2.2 hp2.2 hsqrt_pos.le (by positivity)
  have hchk :
      ((u2Hi : ℝ) / certScale) * (((negPsiM3Bounds sqrt2Lo sqrt2Hi).2 : ℝ) / certScale) < 1 := by
    rw [div_mul_div_comm, div_lt_one (mul_pos hD hD)]
    exact_mod_cast cert_koenigs_ok.2.2.2.2.2.1
  exact hmul.trans_lt hchk

/-- Fixed-point equation difference `phi3 x := -psi2 x - (-psi2 √2) * λ₂^(x - 1)`. -/
noncomputable def phi3 (x : ℝ) : ℝ :=
  -psi2 x - (-psi2 (Real.sqrt 2)) * (deriv tetReal fixedPtF2) ^ (x - 1)

/-- Definitional unfolding of `phi3`. -/
theorem phi3_def (x : ℝ) :
    phi3 x = -psi2 x - (-psi2 (Real.sqrt 2)) * (deriv tetReal fixedPtF2) ^ (x - 1) := by rfl

/-- `phi3` is continuous on `[1.41, fixedPtF2]`. -/
theorem phi3_continuousOn : ContinuousOn phi3 (Set.Icc (1.41 : ℝ) fixedPtF2) := by
  intro x hx
  have hx_Icc : x ∈ Set.Icc (1.41 : ℝ) 2 := ⟨hx.1, hx.2.trans fixedPtF2_lt_two.le⟩
  have hc1 : ContinuousAt (fun t ↦ -psi2 t) x := (differentiableAt_psi2 hx_Icc).continuousAt.neg
  have hlam_pos : 0 < deriv tetReal fixedPtF2 := deriv_tet_sqrt_two_fixedPt_pos
  have hc2 : ContinuousAt (fun t : ℝ ↦ (-psi2 (Real.sqrt 2)) *
      (deriv tetReal fixedPtF2) ^ (t - 1)) x :=
    continuousAt_const.mul (ContinuousAt.rpow continuousAt_const
      (continuousAt_id.sub continuousAt_const) (Or.inl hlam_pos.ne'))
  exact (hc1.sub hc2).continuousWithinAt

/-- `phi3` is strictly antitone on `[1.41, fixedPtF2]`. -/
theorem phi3_strictAntiOn : StrictAntiOn phi3 (Set.Icc (1.41 : ℝ) fixedPtF2) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 1.41 fixedPtF2) phi3_continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx_Icc : x ∈ Set.Icc (1.41 : ℝ) fixedPtF2 := ⟨hx.1.le, hx.2.le⟩
  have hx_2 : x ∈ Set.Icc (1.41 : ℝ) 2 := ⟨hx.1.le, hx.2.le.trans fixedPtF2_lt_two.le⟩
  have hlam_pos : 0 < deriv tetReal fixedPtF2 := deriv_tet_sqrt_two_fixedPt_pos
  have hlam_lt : deriv tetReal fixedPtF2 < 1 := deriv_tet_sqrt_two_fixedPt_lt_one
  have hd_psi := (differentiableAt_psi2 hx_2).hasDerivAt.neg
  have hd_rpow : HasDerivAt (fun t : ℝ ↦ (deriv tetReal fixedPtF2) ^ (t - 1))
      ((deriv tetReal fixedPtF2) ^ (x - 1) * Real.log (deriv tetReal fixedPtF2)) x := by
    simpa using (hasDerivAt_const x (deriv tetReal fixedPtF2)).rpow
      ((hasDerivAt_id x).sub_const 1) hlam_pos
  have hd_phi : HasDerivAt phi3 (-deriv psi2 x -
      (-psi2 (Real.sqrt 2)) *
        ((deriv tetReal fixedPtF2) ^ (x - 1) * Real.log (deriv tetReal fixedPtF2))) x :=
    hd_psi.sub (hd_rpow.const_mul _)
  rw [hd_phi.deriv]
  have hpow_le : (deriv tetReal fixedPtF2) ^ (x - 1) ≤ 1 :=
    Real.rpow_le_one hlam_pos.le hlam_lt.le (by linarith [hx.1])
  have hpow_nn : 0 ≤ (deriv tetReal fixedPtF2) ^ (x - 1) := Real.rpow_nonneg hlam_pos.le _
  have hnl_nn : 0 ≤ -Real.log (deriv tetReal fixedPtF2) :=
    neg_nonneg.mpr (Real.log_nonpos hlam_pos.le hlam_lt.le)
  have hsqrt_nn : 0 ≤ -psi2 (Real.sqrt 2) := negPsi2_sqrt2_pos.le
  have hprod_le : (-Real.log (deriv tetReal fixedPtF2)) * (-psi2 (Real.sqrt 2)) *
      (deriv tetReal fixedPtF2) ^ (x - 1) ≤
      (-Real.log (deriv tetReal fixedPtF2)) * (-psi2 (Real.sqrt 2)) * 1 :=
    mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hnl_nn hsqrt_nn)
  have h1 := deriv_psi2_ge_one hx_Icc
  have h2 := negLogLam2_mul_negPsi2_sqrt2_lt_one
  linarith

private lemma rpow_lam2_bounds_of_Icc {xLo xHi : ℕ} {x : ℝ}
    (hxLo : (xLo : ℝ) / certScale ≤ x) (hxHi : x ≤ (xHi : ℝ) / certScale)
    (hx1 : certScale ≤ xLo) (hx_prod : fmulHi (xHi - certScale) u2Hi ≤ 2 * certScale) :
    (expNegHalfHorner15Lo (fmulHi (xHi - certScale) u2Hi) : ℝ) / certScale ≤
        (deriv tetReal fixedPtF2) ^ (x - 1) ∧
      (deriv tetReal fixedPtF2) ^ (x - 1) ≤
        (expNegHalfHorner15Hi (fmulLo (xLo - certScale) u2Lo) : ℝ) / certScale := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hx_le : xLo ≤ xHi := by
    exact_mod_cast (div_le_div_iff_of_pos_right hD).mp (hxLo.trans hxHi)
  have hdxLo : ((xLo - certScale : ℕ) : ℝ) / certScale ≤ x - 1 := by
    rw [Nat.cast_sub hx1, sub_div, div_self hD.ne']; linarith
  have hdxHi : x - 1 ≤ ((xHi - certScale : ℕ) : ℝ) / certScale := by
    rw [Nat.cast_sub (hx1.trans hx_le), sub_div, div_self hD.ne']; linarith
  have hu2 := negLogLam2_mem_Icc
  have hprodLo : (fmulLo (xLo - certScale) u2Lo : ℝ) / certScale ≤
      (x - 1) * (-Real.log (deriv tetReal fixedPtF2)) := by
    have h0 : 0 ≤ ((xLo - certScale : ℕ) : ℝ) / certScale := by positivity
    have h1 : 0 ≤ (u2Lo : ℝ) / certScale := by positivity
    exact (fmulLo_le _ _).trans (mul_le_mul hdxLo hu2.1 h1 (h0.trans hdxLo))
  have hprodHi : (x - 1) * (-Real.log (deriv tetReal fixedPtF2)) ≤
      (fmulHi (xHi - certScale) u2Hi : ℝ) / certScale := by
    have h0 : 0 ≤ x - 1 := le_trans (by positivity) hdxLo
    have h1 : 0 ≤ -Real.log (deriv tetReal fixedPtF2) := le_trans (by positivity) hu2.1
    exact (mul_le_mul hdxHi hu2.2 h1 (by positivity)).trans (le_fmulHi _ _)
  have hb := expNegHalfHorner15_bounds hprodLo hprodHi hx_prod
  have hrew : (deriv tetReal fixedPtF2) ^ (x - 1) =
      Real.exp (-((x - 1) * (-Real.log (deriv tetReal fixedPtF2)))) := by
    rw [Real.rpow_def_of_pos deriv_tet_sqrt_two_fixedPt_pos]; congr 1; ring
  rw [hrew]
  exact hb

/-- Positive value `0 < phi3 (w3Lo / D)`. -/
theorem phi3_w3Lo_pos : 0 < phi3 ((w3Lo : ℝ) / certScale) := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have ho := w3_y0_z0_order
  have hw := negPsiM3Bounds_spec (xLo := w3Lo) (xHi := w3Lo) le_rfl le_rfl
    (ho.2.1.trans ho.2.2.1).le cert_koenigs_ok.2.1
  have hrp := rpow_lam2_bounds_of_Icc (xLo := w3Lo) (xHi := w3Lo) le_rfl le_rfl
    cert_scalar_checks_ok.2.2.2.2.2.2.2.1 cert_scalar_checks_ok.2.2.2.2.2.2.2.2.2.2.1
  have hp2 := negPsi2_sqrt2_mem_Icc
  have hprod_le : (-psi2 (Real.sqrt 2)) * (deriv tetReal fixedPtF2) ^ ((w3Lo : ℝ) / certScale - 1) ≤
      (fmulHi (negPsiM3Bounds sqrt2Lo sqrt2Hi).2
        (expNegHalfHorner15Hi (fmulLo (w3Lo - certScale) u2Lo)) : ℝ) / certScale := by
    have hrp_nn : 0 ≤ (deriv tetReal fixedPtF2) ^ ((w3Lo : ℝ) / certScale - 1) :=
      Real.rpow_nonneg deriv_tet_sqrt_two_fixedPt_pos.le _
    exact (mul_le_mul hp2.2 hrp.2 hrp_nn (by positivity)).trans (le_fmulHi _ _)
  have hchk : (fmulHi (negPsiM3Bounds sqrt2Lo sqrt2Hi).2
        (expNegHalfHorner15Hi (fmulLo (w3Lo - certScale) u2Lo)) : ℝ) / certScale <
      ((negPsiM3Bounds w3Lo w3Lo).1 : ℝ) / certScale :=
    div_lt_div_of_pos_right (by exact_mod_cast cert_koenigs_ok.2.2.2.2.2.2.1) hD
  rw [phi3_def]
  linarith [hw.1, hprod_le, hchk]

/-- Negative value `phi3 (w3Hi / D) < 0`. -/
theorem phi3_w3Hi_neg : phi3 ((w3Hi : ℝ) / certScale) < 0 := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have ho := w3_y0_z0_order
  have hw := negPsiM3Bounds_spec (xLo := w3Hi) (xHi := w3Hi) le_rfl le_rfl
    ho.2.2.1.le cert_koenigs_ok.2.2.1
  have hrp := rpow_lam2_bounds_of_Icc (xLo := w3Hi) (xHi := w3Hi) le_rfl le_rfl
    (cert_scalar_checks_ok.2.2.2.2.2.2.2.1.trans cert_scalar_checks_ok.2.1.le)
    cert_scalar_checks_ok.2.2.2.2.2.2.2.2.2.2.2.1
  have hp2 := negPsi2_sqrt2_mem_Icc
  have hp2_nn : 0 ≤ -psi2 (Real.sqrt 2) :=
    (div_nonneg (Nat.cast_nonneg _) hD.le).trans hp2.1
  have hprod_ge : (fmulLo (negPsiM3Bounds sqrt2Lo sqrt2Hi).1
        (expNegHalfHorner15Lo (fmulHi (w3Hi - certScale) u2Hi)) : ℝ) / certScale ≤
      (-psi2 (Real.sqrt 2)) * (deriv tetReal fixedPtF2) ^ ((w3Hi : ℝ) / certScale - 1) :=
    (fmulLo_le _ _).trans
      (mul_le_mul hp2.1 hrp.1 (div_nonneg (Nat.cast_nonneg _) hD.le) hp2_nn)
  have hchk : ((negPsiM3Bounds w3Hi w3Hi).2 : ℝ) / certScale <
      (fmulLo (negPsiM3Bounds sqrt2Lo sqrt2Hi).1
        (expNegHalfHorner15Lo (fmulHi (w3Hi - certScale) u2Hi)) : ℝ) / certScale :=
    div_lt_div_of_pos_right (by exact_mod_cast cert_koenigs_ok.2.2.2.2.2.2.2.1) hD
  rw [phi3_def]
  linarith [hw.2, hprod_ge, hchk]

/-- Any root `w ∈ [1.41, fixedPtF2]` of `phi3 w = 0` lies strictly in `(w3Lo / D, w3Hi / D)`. -/
theorem fixedPtF3_mem_Ioo_of_phi3_eq {w : ℝ} (hw1 : 1.41 ≤ w) (hw2 : w ≤ fixedPtF2)
    (heq : phi3 w = 0) :
    w ∈ Set.Ioo ((w3Lo : ℝ) / certScale) ((w3Hi : ℝ) / certScale) := by
  have ho := w3_y0_z0_order
  have hlo_mem : (w3Lo : ℝ) / certScale ∈ Set.Icc (1.41 : ℝ) fixedPtF2 :=
    ⟨ho.1.le, (ho.2.1.trans ho.2.2.1).le⟩
  have hhi_mem : (w3Hi : ℝ) / certScale ∈ Set.Icc (1.41 : ℝ) fixedPtF2 :=
    ⟨(ho.1.trans ho.2.1).le, ho.2.2.1.le⟩
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hphi := phi3_strictAntiOn.antitoneOn ⟨hw1, hw2⟩ hlo_mem hle
    linarith [phi3_w3Lo_pos]
  · by_contra hle; push Not at hle
    have hphi := phi3_strictAntiOn.antitoneOn hhi_mem ⟨hw1, hw2⟩ hle
    linarith [phi3_w3Hi_neg]

/-- Certified upper bound `y < y0Hi / D` when `-psi2 y = (-psi2 √2) * λ₂^(√2 - 1)`. -/
theorem y0_lt_of_psi2_eq {y : ℝ} (hy2 : y ≤ fixedPtF2)
    (heq : -psi2 y = (-psi2 (Real.sqrt 2)) * (deriv tetReal fixedPtF2) ^ (Real.sqrt 2 - 1)) :
    y < (y0Hi : ℝ) / certScale := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have ho := w3_y0_z0_order
  have hy0_b := negPsiM3Bounds_spec (xLo := y0Hi) (xHi := y0Hi) le_rfl le_rfl
    ho.2.2.2.2.1.le cert_koenigs_ok.2.2.2.1
  have hrp := rpow_lam2_bounds_of_Icc sqrt2_mem_Icc.1 sqrt2_mem_Icc.2
    cert_scalar_checks_ok.2.2.2.2.2.2.2.2.1 cert_scalar_checks_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp2 := negPsi2_sqrt2_mem_Icc
  have hp2_nn : 0 ≤ -psi2 (Real.sqrt 2) :=
    (div_nonneg (Nat.cast_nonneg _) hD.le).trans hp2.1
  have hprod_ge : (fmulLo (negPsiM3Bounds sqrt2Lo sqrt2Hi).1
        (expNegHalfHorner15Lo (fmulHi (sqrt2Hi - certScale) u2Hi)) : ℝ) / certScale ≤
      (-psi2 (Real.sqrt 2)) * (deriv tetReal fixedPtF2) ^ (Real.sqrt 2 - 1) :=
    (fmulLo_le _ _).trans
      (mul_le_mul hp2.1 hrp.1 (div_nonneg (Nat.cast_nonneg _) hD.le) hp2_nn)
  have hchk : ((negPsiM3Bounds y0Hi y0Hi).2 : ℝ) / certScale <
      (fmulLo (negPsiM3Bounds sqrt2Lo sqrt2Hi).1
        (expNegHalfHorner15Lo (fmulHi (sqrt2Hi - certScale) u2Hi)) : ℝ) / certScale :=
    div_lt_div_of_pos_right (by exact_mod_cast cert_koenigs_ok.2.2.2.2.2.2.2.2.1) hD
  have hpsi_lt : -psi2 ((y0Hi : ℝ) / certScale) < -psi2 y := by
    rw [heq]; exact hy0_b.2.trans_lt (hchk.trans_le hprod_ge)
  by_contra hle; push Not at hle
  have hle_psi := negPsi2_sub_ge ho.2.2.2.1.le hle hy2
  linarith

/-- Certified upper bound `z < z0Hi / D` when `-psi2 z = (-psi2 √2) * λ₂^(fixedPtF2 - 1)`. -/
theorem z0_lt_of_psi2_eq {z : ℝ} (hz2 : z ≤ fixedPtF2)
    (heq : -psi2 z = (-psi2 (Real.sqrt 2)) * (deriv tetReal fixedPtF2) ^ (fixedPtF2 - 1)) :
    z < (z0Hi : ℝ) / certScale := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have ho := w3_y0_z0_order
  have hz0_b := negPsiM3Bounds_spec (xLo := z0Hi) (xHi := z0Hi) le_rfl le_rfl
    ho.2.2.2.2.2.2.le cert_koenigs_ok.2.2.2.2.1
  have hw2_ge_cert : certScale ≤ w2Lo := by decide
  have hrp := rpow_lam2_bounds_of_Icc fixedPtF2_mem_Icc.1 fixedPtF2_mem_Icc.2
    hw2_ge_cert cert_scalar_checks_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp2 := negPsi2_sqrt2_mem_Icc
  have hp2_nn : 0 ≤ -psi2 (Real.sqrt 2) :=
    (div_nonneg (Nat.cast_nonneg _) hD.le).trans hp2.1
  have hprod_ge : (fmulLo (negPsiM3Bounds sqrt2Lo sqrt2Hi).1
        (expNegHalfHorner15Lo (fmulHi (w2Hi - certScale) u2Hi)) : ℝ) / certScale ≤
      (-psi2 (Real.sqrt 2)) * (deriv tetReal fixedPtF2) ^ (fixedPtF2 - 1) :=
    (fmulLo_le _ _).trans
      (mul_le_mul hp2.1 hrp.1 (div_nonneg (Nat.cast_nonneg _) hD.le) hp2_nn)
  have hchk : ((negPsiM3Bounds z0Hi z0Hi).2 : ℝ) / certScale <
      (fmulLo (negPsiM3Bounds sqrt2Lo sqrt2Hi).1
        (expNegHalfHorner15Lo (fmulHi (w2Hi - certScale) u2Hi)) : ℝ) / certScale :=
    div_lt_div_of_pos_right (by exact_mod_cast cert_koenigs_ok.2.2.2.2.2.2.2.2.2) hD
  have hpsi_lt : -psi2 ((z0Hi : ℝ) / certScale) < -psi2 z := by
    rw [heq]; exact hz0_b.2.trans_lt (hchk.trans_le hprod_ge)
  by_contra hle; push Not at hle
  have hle_psi := negPsi2_sub_ge ho.2.2.2.2.2.1.le hle hz2
  linarith

/-- Certified Schwarz-lemma obstruction inequality for level-4 hexation `F₄`. -/
theorem cert_schwarz_ineq :
    2 * ((((w2Hi : ℝ) - (w3Lo : ℝ)) / certScale * ((u2Hi : ℝ) / certScale)) ^ 4) *
        ((y0Hi : ℝ) / certScale + (w3Hi : ℝ) / certScale) *
        ((z0Hi : ℝ) / certScale + (w3Hi : ℝ) / certScale) <
      2 * (((w3Lo : ℝ) / certScale) ^ 2 -
        ((y0Hi : ℝ) / certScale) * ((z0Hi : ℝ) / certScale)) := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hle : w3Lo ≤ w2Hi := by decide
  have hprod_le : 2 * y0Hi * z0Hi ≤ 2 * w3Lo ^ 2 :=
    cert_scalar_checks_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnat := cert_scalar_checks_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hR : ((2 * ((w2Hi - w3Lo) * u2Hi) ^ 4 * (y0Hi + w3Hi) * (z0Hi + w3Hi) : ℕ) : ℝ) <
      (((2 * w3Lo ^ 2 - 2 * y0Hi * z0Hi) * certScale ^ 8 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast [hle, hprod_le] at hR
  have hdiv := div_lt_div_of_pos_right hR (pow_pos hD 10)
  have hL : ((2 * (((w2Hi : ℝ) - (w3Lo : ℝ)) * (u2Hi : ℝ)) ^ 4 *
        ((y0Hi : ℝ) + (w3Hi : ℝ)) * ((z0Hi : ℝ) + (w3Hi : ℝ))) / (certScale : ℝ) ^ 10) =
      2 * ((((w2Hi : ℝ) - (w3Lo : ℝ)) / certScale * ((u2Hi : ℝ) / certScale)) ^ 4) *
        ((y0Hi : ℝ) / certScale + (w3Hi : ℝ) / certScale) *
        ((z0Hi : ℝ) / certScale + (w3Hi : ℝ) / certScale) := by
    field_simp [hD.ne']
  have hRHS : (((2 * (w3Lo : ℝ) ^ 2 - 2 * (y0Hi : ℝ) * (z0Hi : ℝ)) *
        (certScale : ℝ) ^ 8) / (certScale : ℝ) ^ 10) =
      2 * (((w3Lo : ℝ) / certScale) ^ 2 -
        ((y0Hi : ℝ) / certScale) * ((z0Hi : ℝ) / certScale)) := by
    field_simp [hD.ne']
  rw [hL, hRHS] at hdiv
  exact hdiv

end Papers.arxiv_2106_03935
