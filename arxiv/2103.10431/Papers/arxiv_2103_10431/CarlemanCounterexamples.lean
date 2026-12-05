module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Klibanov, V. A. Khoa, A. V. Smirnov,
   L. H. Nguyen, G. W. Bidney, L. H. Nguyen, A. J. Sullivan, V. N. Astratov, "Convexification
   inversion method for nonlinear SAR imaging with experimentally collected data",
   arXiv:2103.10431 (v1), https://arxiv.org/abs/2103.10431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10431.CarlemanEstimate

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Counterexamples for Literal Misprints in Theorem 4.1 (`H₀²(R)` and Top-Edge Weight)

This module proves two compiling counterexamples documenting literal misprints in the statement and
domain definition of the space-time Carleman estimate (Section 4.2, Theorem 4.1 ``)
in `arXiv:2103.10431v1`.

## Main declarations

* `Papers.arxiv_2103_10431.h02_literal_display_counterexample`: counterexample showing that the
  literal boundary display `u(0, t) = u_y(0, t), u_y(b, t) = 0` for `H₀²(R)` fails the Carleman
  estimate under either top weight `exp (-2 λ β Ttilde)` or `exp (-2 λ Ttilde)`.
* `Papers.arxiv_2103_10431.carleman_literal_top_weight_counterexample`: counterexample showing
  that even on the intended `H₀⁴(R)` domain, the top-edge weight `exp (-2 λ β Ttilde)` cannot be
  replaced by the literal misprint `exp (-2 λ Ttilde)` when `2 b ≤ Ttilde`.

## Source correspondence

* `ex_article.tex` (`arXiv:2103.10431v1`), Section 4.2:
  `H₀²(R)` display (`lines 773–774`) and Theorem 4.1 `` (`lines 789–803`).
-/

public section
noncomputable section

namespace Papers.arxiv_2103_10431

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

local notation "Plane2" => WithLp 2 (ℝ × ℝ)
local notation "shVal(" Ω ", " k ")" => WkpHilbert.valueCLM Ω k
local notation "rectH(" b ", " T ", " k ")" => WkpHilbert (rectOpens b T) k
local notation "rectCl(" b ", " T ")" => closure (rectOpens b T : Set Plane2)
local notation "rectSet(" b ", " T ")" => (rectOpens b T : Set Plane2)
local notation "shCast(" k1 ", " k2 ")" => WkpHilbert.castOrderLECLM (by decide : k1 ≤ k2)

private theorem ceContSq {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ f x ^ 2) := hf.pow 2

private theorem ceIntAdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f g : α → ℝ} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ) :
    IntegrableOn (fun x ↦ f x + g x) s μ := hf.add hg

private theorem ceIntR {b Ttilde : ℝ} {g : Plane2 → ℝ} (hg : Continuous g) :
    IntegrableOn g (rectOpens b Ttilde) volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_closure_rectOpens b Ttilde)).mono_set
    subset_closure

private theorem ceIntIoo {a c : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g (Ioo a c) volume :=
  hg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem ceIntIooL {a c t : ℝ} {g : Plane2 → ℝ} (hg : Continuous g) :
    IntegrableOn (fun y ↦ g (planePt y t)) (Ioo a c) volume :=
  ceIntIoo (hg.comp (contDiff_planePt_left t).continuous)

private theorem ceIntIooR {a c y : ℝ} {g : Plane2 → ℝ} (hg : Continuous g) :
    IntegrableOn (fun t ↦ g (planePt y t)) (Ioo a c) volume :=
  ceIntIoo (hg.comp (contDiff_planePt_right y).continuous)

private theorem ceIntIterYT {b Ttilde : ℝ} {g : Plane2 → ℝ}
    (hg : IntegrableOn g (rectOpens b Ttilde) volume) :
    IntegrableOn (fun y ↦ ∫ t in Ioo 0 Ttilde, g (planePt y t)) (Ioo 0 b) volume := by
  have hp := integrableOn_rectOpens_iff.1 hg
  rw [Measure.volume_eq_prod ℝ ℝ, IntegrableOn, ← Measure.prod_restrict] at hp
  exact hp.integral_prod_left

private theorem ceContBotExp (lam : ℝ) :
    Continuous (fun y : ℝ ↦ Real.exp (-2 * lam * y)) := by fun_prop

private theorem eY_fst : (WithLp.ofLp eY).1 = 1 := rfl
private theorem eY_snd : (WithLp.ofLp eY).2 = 0 := rfl
private theorem eT_fst : (WithLp.ofLp eT).1 = 0 := rfl
private theorem eT_snd : (WithLp.ofLp eT).2 = 1 := rfl

private theorem contDiff_fst_plane2 : ContDiff ℝ ∞ (fun x : Plane2 ↦ (WithLp.ofLp x).1) :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap).contDiff

private theorem contDiff_snd_plane2 : ContDiff ℝ ∞ (fun x : Plane2 ↦ (WithLp.ofLp x).2) :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap).contDiff

private theorem hasDerivAt_fst_line (x v : Plane2) :
    HasDerivAt (fun r : ℝ ↦ (WithLp.ofLp (x + r • v)).1) (WithLp.ofLp v).1 0 := by
  change HasDerivAt (fun r : ℝ ↦ (WithLp.ofLp x).1 + r * (WithLp.ofLp v).1) (WithLp.ofLp v).1 0
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (WithLp.ofLp v).1).const_add (WithLp.ofLp x).1

private theorem hasDerivAt_snd_line (x v : Plane2) :
    HasDerivAt (fun r : ℝ ↦ (WithLp.ofLp (x + r • v)).2) (WithLp.ofLp v).2 0 := by
  change HasDerivAt (fun r : ℝ ↦ (WithLp.ofLp x).2 + r * (WithLp.ofLp v).2) (WithLp.ofLp v).2 0
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (WithLp.ofLp v).2).const_add (WithLp.ofLp x).2

private theorem setIntegral_const_Ioo {a c : ℝ} (hac : a ≤ c) (K : ℝ) :
    (∫ _ in Ioo a c, K) = (c - a) * K := by
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hac,
    intervalIntegral.integral_const, smul_eq_mul]

private def ceLHS {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam C topW : ℝ) (u : rectH(b, Ttilde, 2)) : ℝ :=
  C * (∫ x in rectSet(b, Ttilde),
      (lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
          (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) +
        lam ^ 3 * (shVal(rectOpens b Ttilde, 2) u x) ^ 2) * carlemanWeight β lam x) +
    C * (∫ y in Ioo 0 b,
      (lam * (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
        lam ^ 3 * (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2) * Real.exp (-2 * lam * y)) -
    C * topW * (∫ y in Ioo 0 b,
      (lam * (traceTopCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
        lam ^ 3 * (traceTopCLM hb hT (shCast(1, 2) u) y) ^ 2))

private def ceRHS (b Ttilde β lam : ℝ) (u : rectH(b, Ttilde, 2)) : ℝ :=
  ∫ x in rectSet(b, Ttilde),
    (shVal(rectOpens b Ttilde, 0) (partialYYCLM (rectOpens b Ttilde) 0 u) x -
      2 * shVal(rectOpens b Ttilde, 0) (partialYTCLM (rectOpens b Ttilde) 0 u) x) ^ 2 *
      carlemanWeight β lam x

private theorem ce_ofRectContDiffOn {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {f fy ft fyy fyt : Plane2 → ℝ} (hf2 : ContDiffOn ℝ (2 : ℕ) f rectCl(b, Ttilde))
    (hfy1 : ContDiffOn ℝ (1 : ℕ) fy rectCl(b, Ttilde))
    (hft1 : ContDiffOn ℝ (1 : ℕ) ft rectCl(b, Ttilde))
    (hfyy0 : ContDiffOn ℝ (0 : ℕ) fyy rectCl(b, Ttilde))
    (hfyt0 : ContDiffOn ℝ (0 : ℕ) fyt rectCl(b, Ttilde))
    (hdf_y : ∀ x ∈ rectOpens b Ttilde, HasLineDerivAt ℝ f (fy x) x eY)
    (hdf_t : ∀ x ∈ rectOpens b Ttilde, HasLineDerivAt ℝ f (ft x) x eT)
    (hdfy_y : ∀ x ∈ rectOpens b Ttilde, HasLineDerivAt ℝ fy (fyy x) x eY)
    (hdfy_t : ∀ x ∈ rectOpens b Ttilde, HasLineDerivAt ℝ fy (fyt x) x eT)
    (β lam C topW : ℝ) :
    let v := ofRectContDiffOn b Ttilde 2 f hf2
    ceLHS hb hT β lam C topW v =
      C * (∫ x in rectSet(b, Ttilde),
          (lam * (fy x ^ 2 + ft x ^ 2) + lam ^ 3 * f x ^ 2) * carlemanWeight β lam x) +
        C * (∫ y in Ioo 0 b,
          (lam * fy (planePt y 0) ^ 2 + lam ^ 3 * f (planePt y 0) ^ 2) * Real.exp (-2 * lam * y)) -
        C * topW * (∫ y in Ioo 0 b,
          (lam * fy (planePt y Ttilde) ^ 2 + lam ^ 3 * f (planePt y Ttilde) ^ 2)) ∧
    ceRHS b Ttilde β lam v =
      ∫ x in rectSet(b, Ttilde), (fyy x - 2 * fyt x) ^ 2 * carlemanWeight β lam x := by
  intro v; have hf1 : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde) := hf2.of_le (by decide)
  have hv_py := partialYCLM_ofRectContDiffOn b Ttilde 1 hf2 hfy1 hdf_y
  have hv_pt := partialTCLM_ofRectContDiffOn b Ttilde 1 hf2 hft1 hdf_t
  have hv_pyy : partialYYCLM (rectOpens b Ttilde) 0 v = ofRectContDiffOn b Ttilde 0 fyy hfyy0 := by
    rw [partialYYCLM_apply, hv_py]; exact partialYCLM_ofRectContDiffOn b Ttilde 0 hfy1 hfyy0 hdfy_y
  have hv_pyt : partialYTCLM (rectOpens b Ttilde) 0 v = ofRectContDiffOn b Ttilde 0 fyt hfyt0 := by
    rw [partialYTCLM_apply, hv_py]; exact partialTCLM_ofRectContDiffOn b Ttilde 0 hfy1 hfyt0 hdfy_t
  dsimp only [ceLHS, ceRHS]
  rw [castOrderLECLM_ofRectContDiffOn (by decide : 1 ≤ 2) f hf2, hv_py, hv_pt, hv_pyy, hv_pyt]
  refine ⟨?_, integral_congr_ae ?_⟩
  · refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg (C * ·) ?_) (congrArg (C * ·) ?_))
        (congrArg (C * topW * ·) ?_) <;> refine integral_congr_ae ?_
    · filter_upwards [value_ofRectContDiffOn_ae b Ttilde 1 fy hfy1,
        value_ofRectContDiffOn_ae b Ttilde 1 ft hft1,
        value_ofRectContDiffOn_ae b Ttilde 2 f hf2] with x h1 h2 h3; rw [h1, h2, h3]
    · filter_upwards [traceBottomCLM_ofRectContDiffOn_ae hb hT hfy1,
        traceBottomCLM_ofRectContDiffOn_ae hb hT hf1] with y h1 h2; rw [h1, h2]
    · filter_upwards [traceTopCLM_ofRectContDiffOn_ae hb hT hfy1,
        traceTopCLM_ofRectContDiffOn_ae hb hT hf1] with y h1 h2; rw [h1, h2]
  · filter_upwards [value_ofRectContDiffOn_ae b Ttilde 0 fyy hfyy0,
      value_ofRectContDiffOn_ae b Ttilde 0 fyt hfyt0] with x h1 h2; rw [h1, h2]

/-! ### Left-edge `H₀²(R)` display counterexample -/

private def litDispF (b : ℝ) (x : Plane2) : ℝ :=
  1 + (WithLp.ofLp x).1 - (WithLp.ofLp x).1 ^ 2 / (2 * b)
private def litDispFy (b : ℝ) (x : Plane2) : ℝ := 1 - (WithLp.ofLp x).1 / b

private theorem contDiff_litDispF (b : ℝ) : ContDiff ℝ ∞ (litDispF b) :=
  (contDiff_const.add contDiff_fst_plane2).sub ((contDiff_fst_plane2.pow 2).div_const (2 * b))

private theorem contDiff_litDispFy (b : ℝ) : ContDiff ℝ ∞ (litDispFy b) :=
  contDiff_const.sub (contDiff_fst_plane2.div_const b)

private theorem hasLineDerivAt_litDispF {b : ℝ} (hb : 0 < b) (x v : Plane2) :
    HasLineDerivAt ℝ (litDispF b) (litDispFy b x * (WithLp.ofLp v).1) x v :=
  (((hasDerivAt_fst_line x v).const_add 1).sub
    (((hasDerivAt_fst_line x v).pow 2).div_const (2 * b))).congr_deriv
      (by dsimp only [litDispFy]; simp only [zero_smul, add_zero]; have := hb.ne'; field_simp; ring)

private theorem not_carleman_litDisp {b Ttilde β α : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ0 : 0 < β) (hα : 0 < α) :
    ¬ ∃ C > 0, ∃ lam0 ≥ (1 : ℝ), ∀ lam ≥ lam0,
      ceLHS hb hT β lam C (Real.exp (-2 * lam * α * Ttilde))
          (ofRectSmooth b Ttilde 2 (litDispF b) (contDiff_litDispF b)) ≤
        ceRHS b Ttilde β lam
          (ofRectSmooth b Ttilde 2 (litDispF b) (contDiff_litDispF b)) := by
  rintro ⟨C, hC, lam0, hlam0, hest⟩
  have hf2 : ContDiffOn ℝ (2 : ℕ) (litDispF b) rectCl(b, Ttilde) :=
    ((contDiff_litDispF b).of_le (by simp)).contDiffOn
  have hfy1 : ContDiffOn ℝ (1 : ℕ) (litDispFy b) rectCl(b, Ttilde) :=
    ((contDiff_litDispFy b).of_le (by simp)).contDiffOn
  have hu_cd : ofRectSmooth b Ttilde 2 (litDispF b) (contDiff_litDispF b) =
      ofRectContDiffOn b Ttilde 2 (litDispF b) hf2 :=
    WkpHilbert.valueCLM_injective (rectOpens b Ttilde) 2 <| Lp.ext <|
      (value_ofRectSmooth_ae b Ttilde 2 _ _).trans (value_ofRectContDiffOn_ae b Ttilde 2 _ _).symm
  let s0 := 2 * α * Ttilde / 3; have hs0 : 0 < s0 := by dsimp only [s0]; positivity
  let M_top := b * (1 + (1 + b) ^ 2) / s0 ^ 3
  set lam := max lam0 (max (1 / (4 * b)) (8 * (M_top + (Ttilde / b) / C) + 1))
  have hlam1 : 1 ≤ lam := hlam0.trans (le_max_left _ _)
  have hlam_b : 1 / (4 * b) ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
  have hlam_big : 8 * (M_top + (Ttilde / b) / C) + 1 ≤ lam :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have ⟨hlhs, hrhs⟩ := ce_ofRectContDiffOn hb hT hf2 hfy1
    (contDiff_const (c := (0 : ℝ))).contDiffOn (contDiff_const (c := -b⁻¹)).contDiffOn
    (contDiff_const (c := (0 : ℝ))).contDiffOn
    (fun x _ ↦ (hasLineDerivAt_litDispF hb x eY).congr_deriv (by rw [eY_fst, mul_one]))
    (fun x _ ↦ (hasLineDerivAt_litDispF hb x eT).congr_deriv (by rw [eT_fst, mul_zero]))
    (fun x _ ↦ ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_fst_line x eY).div_const b)).congr_deriv (by rw [eY_fst]; ring))
    (fun x _ ↦ ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_fst_line x eT).div_const b)).congr_deriv (by rw [eT_fst]; ring))
    β lam C (Real.exp (-2 * lam * α * Ttilde))
  have hineq := hest lam (le_max_left _ _); rw [hu_cd, hlhs, hrhs, mul_assoc C] at hineq
  clear hest hu_cd hlhs hrhs hf2 hfy1; clear_value lam
  set I_b := ∫ x in (rectOpens b Ttilde : Set Plane2),
    (lam * (litDispFy b x ^ 2 + (0 : ℝ) ^ 2) + lam ^ 3 * litDispF b x ^ 2) * carlemanWeight β lam x
  set I_0 := ∫ y in Ioo 0 b, (lam * litDispFy b (planePt y 0) ^ 2 +
    lam ^ 3 * litDispF b (planePt y 0) ^ 2) * Real.exp (-2 * lam * y)
  set I_T := ∫ y in Ioo 0 b,
    (lam * litDispFy b (planePt y Ttilde) ^ 2 + lam ^ 3 * litDispF b (planePt y Ttilde) ^ 2)
  set I_r := ∫ x in (rectOpens b Ttilde : Set Plane2),
    (-b⁻¹ - 2 * (0 : ℝ)) ^ 2 * carlemanWeight β lam x
  have hI_b : 0 ≤ I_b := setIntegral_nonneg (rectOpens b Ttilde).isOpen.measurableSet
    fun _ _ ↦ mul_nonneg (by positivity) (Real.exp_nonneg _)
  have hf_ge1 (y t : ℝ) (hy : y ∈ Ioo 0 b) : 1 ≤ litDispF b (planePt y t) := by
    dsimp only [litDispF]; rw [ofLp_planePt_fst]
    have hnn : 0 ≤ y * (2 * b - y) / (2 * b) :=
      div_nonneg (mul_nonneg hy.1.le (by linarith [hy.2])) (by positivity)
    have : 1 + y - y ^ 2 / (2 * b) - 1 = y * (2 * b - y) / (2 * b) := by
      have := hb.ne'; field_simp; ring
    linarith
  have hI_0 : lam / 8 ≤ I_0 := by
    have hsub : Ioo 0 (1 / (4 * lam)) ⊆ Ioo 0 b := fun y hy ↦ ⟨hy.1, hy.2.trans_le <|
      (div_le_iff₀ (by positivity)).2 <| by
        have := (div_le_iff₀ (show 0 < 4 * b by positivity)).1 hlam_b; linarith⟩
    have hfy0 : Continuous fun y ↦ litDispFy b (planePt y 0) ^ 2 :=
      ceContSq ((contDiff_litDispFy b).continuous.comp (contDiff_planePt_left 0).continuous)
    have hf0 : Continuous fun y ↦ litDispF b (planePt y 0) ^ 2 :=
      ceContSq ((contDiff_litDispF b).continuous.comp (contDiff_planePt_left 0).continuous)
    have hi_0 : IntegrableOn (fun y ↦ (lam * litDispFy b (planePt y 0) ^ 2 +
        lam ^ 3 * litDispF b (planePt y 0) ^ 2) * Real.exp (-2 * lam * y)) (Ioo 0 b) volume :=
      ceIntIoo (((continuous_const.mul hfy0).add (continuous_const.mul hf0)).mul (ceContBotExp lam))
    have h1 := setIntegral_mono_set hi_0
      (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (Real.exp_nonneg _))
      (Filter.EventuallySubset.of_subset hsub)
    have h2 : (1 / (4 * lam)) * (lam ^ 3 / 2) ≤ ∫ y in Ioo 0 (1 / (4 * lam)),
        (lam * litDispFy b (planePt y 0) ^ 2 + lam ^ 3 * litDispF b (planePt y 0) ^ 2) *
          Real.exp (-2 * lam * y) := by
      refine (setIntegral_mono_on (ceIntIoo continuous_const) (hi_0.mono_set hsub)
        measurableSet_Ioo fun y hy ↦ ?_).trans_eq'
        (by rw [setIntegral_const_Ioo (by positivity), sub_zero])
      have he : 1 / 2 ≤ Real.exp (-2 * lam * y) := by
        have : -2 * lam * y ≥ -(1 / 2) := by
          have := (lt_div_iff₀ (show 0 < 4 * lam by positivity)).1 hy.2; linarith
        linarith [Real.add_one_le_exp (-2 * lam * y)]
      have hfg : lam ^ 3 ≤ lam * litDispFy b (planePt y 0) ^ 2 +
          lam ^ 3 * litDispF b (planePt y 0) ^ 2 := by
        have hsq : 1 ≤ litDispF b (planePt y 0) ^ 2 := by nlinarith [hf_ge1 y 0 (hsub hy)]
        have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ lam ^ 3 by positivity)
        nlinarith [sq_nonneg (litDispFy b (planePt y 0))]
      exact (mul_le_mul hfg he (by positivity) (by positivity)).trans_eq' (by ring)
    have h3 : (1 / (4 * lam)) * (lam ^ 3 / 2) = lam ^ 2 / 8 := by
      have := hlam_pos.ne'; field_simp; ring
    have : lam ≤ lam ^ 2 := by nlinarith
    linarith
  have hI_T : Real.exp (-2 * lam * α * Ttilde) * I_T ≤ M_top := by
    have hi_top := ceIntAdd
      ((ceIntIooL (a := 0) (c := b) (t := Ttilde)
        (ceContSq (contDiff_litDispFy b).continuous)).const_mul lam)
      ((ceIntIooL (a := 0) (c := b) (t := Ttilde)
        (ceContSq (contDiff_litDispF b).continuous)).const_mul (lam ^ 3))
    have hint_le : I_T ≤ b * (lam ^ 3 * (1 + (1 + b) ^ 2)) := by
      refine (setIntegral_mono_on hi_top (ceIntIoo continuous_const)
        measurableSet_Ioo fun y hy ↦ ?_).trans_eq (by rw [setIntegral_const_Ioo hb.le, sub_zero])
      have hfy_le : litDispFy b (planePt y Ttilde) ^ 2 ≤ 1 := by
        dsimp only [litDispFy]; rw [ofLp_planePt_fst]
        have := div_nonneg hy.1.le hb.le; have := (div_le_one hb).2 hy.2.le; nlinarith
      have hf_le : litDispF b (planePt y Ttilde) ^ 2 ≤ (1 + b) ^ 2 := by
        have hfl : 0 ≤ litDispF b (planePt y Ttilde) := by linarith [hf_ge1 y Ttilde hy]
        have hfu : litDispF b (planePt y Ttilde) ≤ 1 + b := by
          dsimp only [litDispF]; rw [ofLp_planePt_fst]
          have hnn : 0 ≤ y ^ 2 / (2 * b) := by positivity
          linarith [hy.2]
        nlinarith
      have : lam ≤ lam ^ 3 := by nlinarith [sq_nonneg (lam - 1)]
      nlinarith [sq_nonneg (litDispFy b (planePt y Ttilde))]
    have hexp_lam : Real.exp (-2 * lam * α * Ttilde) * lam ^ 3 ≤ 1 / s0 ^ 3 := by
      rw [le_div_iff₀ (pow_pos hs0 3)]
      have h3 := pow_le_pow_left₀ (mul_nonneg hlam_pos.le hs0.le)
        (show lam * s0 ≤ Real.exp (lam * s0) by linarith [Real.add_one_le_exp (lam * s0)]) 3
      have hexp3 : Real.exp (-2 * lam * α * Ttilde) * Real.exp (lam * s0) ^ 3 = 1 := by
        rw [pow_three, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        have : -2 * lam * α * Ttilde + (lam * s0 + (lam * s0 + lam * s0)) = 0 := by
          dsimp only [s0]; ring
        rw [this, Real.exp_zero]
      have := (mul_le_mul_of_nonneg_left h3
        (Real.exp_nonneg (-2 * lam * α * Ttilde))).trans_eq hexp3
      linarith [show (lam * s0) ^ 3 = lam ^ 3 * s0 ^ 3 by ring]
    have h1 := mul_le_mul_of_nonneg_left hint_le (Real.exp_nonneg (-2 * lam * α * Ttilde))
    have h2 := mul_le_mul_of_nonneg_right hexp_lam
      (mul_nonneg hb.le (add_nonneg zero_le_one (sq_nonneg (1 + b))))
    dsimp only [M_top]; rw [show b * (1 + (1 + b) ^ 2) / s0 ^ 3 =
      (1 / s0 ^ 3) * (b * (1 + (1 + b) ^ 2)) by ring]; linarith
  have hI_r : I_r ≤ Ttilde / b := by
    refine (setIntegral_mono_on
      (ceIntR (continuous_const.mul (contDiff_carlemanWeight β lam).continuous))
      (ceIntR (g := fun _ ↦ b⁻¹ ^ 2) continuous_const)
      (rectOpens b Ttilde).isOpen.measurableSet fun x hx ↦ ?_).trans_eq ?_
    · rw [show (-b⁻¹ - 2 * (0 : ℝ)) ^ 2 = b⁻¹ ^ 2 by ring]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (carlemanWeight_le_one_on_closure hb hT hβ0.le hlam_pos.le (subset_closure hx))
    · rw [integral_rectOpens_eq_iterated_yt (ceIntR (g := fun _ ↦ b⁻¹ ^ 2) continuous_const),
        setIntegral_congr_fun measurableSet_Ioo (fun _ _ ↦ setIntegral_const_Ioo hT.le (b⁻¹ ^ 2)),
        setIntegral_const_Ioo hb.le]
      have := hb.ne'; field_simp; ring
  have hcomb : C * (lam / 8 - M_top) ≤ Ttilde / b := by
    have h0 : C * (lam / 8) - C * M_top ≤ Ttilde / b := by
      linarith [mul_nonneg hC.le hI_b, mul_le_mul_of_nonneg_left hI_0 hC.le,
        mul_le_mul_of_nonneg_left hI_T hC.le]
    linarith [show C * (lam / 8 - M_top) = C * (lam / 8) - C * M_top by ring]
  linarith [(le_div_iff₀' hC).2 hcomb]

/-- Counterexample to the space-time Carleman estimate when the homogeneous left-edge condition is
replaced by the literal equality of traces `u(0, t) = u_y(0, t)` alongside `u_y(b, t) = 0`. -/
theorem h02_literal_display_counterexample {b Ttilde β : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ0 : 0 < β) (_hβ : β < 1 / 2) :
    ∃ u : rectH(b, Ttilde, 2),
      traceLeftCLM hb hT (shCast(1, 2) u) =
        traceLeftCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) ∧
      traceRightCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) = 0 ∧
      (¬ ∃ C > 0, ∃ lam0 ≥ (1 : ℝ), ∀ lam ≥ lam0,
        C * (∫ x in rectSet(b, Ttilde),
            (lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
                (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) +
              lam ^ 3 * (shVal(rectOpens b Ttilde, 2) u x) ^ 2) * carlemanWeight β lam x) +
          C * (∫ y in Ioo 0 b,
            (lam * (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
              lam ^ 3 * (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2) *
              Real.exp (-2 * lam * y)) -
          C * Real.exp (-2 * lam * β * Ttilde) * (∫ y in Ioo 0 b,
            (lam * (traceTopCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
              lam ^ 3 * (traceTopCLM hb hT (shCast(1, 2) u) y) ^ 2)) ≤
          ∫ x in rectSet(b, Ttilde),
            (shVal(rectOpens b Ttilde, 0) (partialYYCLM (rectOpens b Ttilde) 0 u) x -
              2 * shVal(rectOpens b Ttilde, 0) (partialYTCLM (rectOpens b Ttilde) 0 u) x) ^ 2 *
              carlemanWeight β lam x) ∧
      (¬ ∃ C > 0, ∃ lam0 ≥ (1 : ℝ), ∀ lam ≥ lam0,
        C * (∫ x in rectSet(b, Ttilde),
            (lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
                (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) +
              lam ^ 3 * (shVal(rectOpens b Ttilde, 2) u x) ^ 2) * carlemanWeight β lam x) +
          C * (∫ y in Ioo 0 b,
            (lam * (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
              lam ^ 3 * (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2) *
              Real.exp (-2 * lam * y)) -
          C * Real.exp (-2 * lam * Ttilde) * (∫ y in Ioo 0 b,
            (lam * (traceTopCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
              lam ^ 3 * (traceTopCLM hb hT (shCast(1, 2) u) y) ^ 2)) ≤
          ∫ x in rectSet(b, Ttilde),
            (shVal(rectOpens b Ttilde, 0) (partialYYCLM (rectOpens b Ttilde) 0 u) x -
              2 * shVal(rectOpens b Ttilde, 0) (partialYTCLM (rectOpens b Ttilde) 0 u) x) ^ 2 *
              carlemanWeight β lam x) := by
  let u := ofRectSmooth b Ttilde 2 (litDispF b) (contDiff_litDispF b)
  have hf2 : ContDiffOn ℝ (2 : ℕ) (litDispF b) rectCl(b, Ttilde) :=
    ((contDiff_litDispF b).of_le (by simp)).contDiffOn
  have hfy1 : ContDiffOn ℝ (1 : ℕ) (litDispFy b) rectCl(b, Ttilde) :=
    ((contDiff_litDispFy b).of_le (by simp)).contDiffOn
  have hu_cd : u = ofRectContDiffOn b Ttilde 2 (litDispF b) hf2 :=
    WkpHilbert.valueCLM_injective (rectOpens b Ttilde) 2 <| Lp.ext <|
      (value_ofRectSmooth_ae b Ttilde 2 _ _).trans (value_ofRectContDiffOn_ae b Ttilde 2 _ _).symm
  have hu_py : partialYCLM (rectOpens b Ttilde) 1 u =
      ofRectContDiffOn b Ttilde 1 (litDispFy b) hfy1 :=
    hu_cd ▸ partialYCLM_ofRectContDiffOn b Ttilde 1 hf2 hfy1 fun x _ ↦
      (hasLineDerivAt_litDispF hb x eY).congr_deriv (by rw [eY_fst, mul_one])
  have htr_l : traceLeftCLM hb hT (shCast(1, 2) u) =
      traceLeftCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) := by
    rw [hu_cd, castOrderLECLM_ofRectContDiffOn (by decide : 1 ≤ 2), ← hu_cd, hu_py]; apply Lp.ext
    filter_upwards [traceLeftCLM_ofRectContDiffOn_ae hb hT (hf2.of_le (by decide)),
      traceLeftCLM_ofRectContDiffOn_ae hb hT hfy1] with t h1 h2
    rw [h1, h2]; dsimp only [litDispF, litDispFy]; rw [ofLp_planePt_fst]; ring
  have htr_r : traceRightCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) = 0 := by
    rw [hu_py]; apply Lp.ext
    filter_upwards [traceRightCLM_ofRectContDiffOn_ae hb hT hfy1, Lp.coeFn_zero ℝ 2 _] with t h1 hz
    rw [h1, hz]; dsimp only [litDispFy, Pi.zero_apply]; rw [ofLp_planePt_fst]
    have := hb.ne'; field_simp; ring
  refine ⟨u, htr_l, htr_r, not_carleman_litDisp hb hT hβ0 hβ0, fun ⟨C, hC, lam0, hlam0, hest⟩ ↦
    not_carleman_litDisp hb hT hβ0 zero_lt_one ⟨C, hC, lam0, hlam0, fun lam hlam ↦ ?_⟩⟩
  dsimp only [ceLHS, ceRHS]; rw [mul_one]; exact hest lam hlam

/-! ### Truncated power splines and top-weight counterexample -/

private def posPow (n : ℕ) (r : ℝ) : ℝ := max r 0 ^ n
private theorem posPow_nonpos {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : r ≤ 0) : posPow n r = 0 := by
  dsimp only [posPow]; rw [max_eq_right hr, zero_pow hn]
private theorem posPow_nonneg_eq (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : posPow n r = r ^ n := by
  dsimp only [posPow]; rw [max_eq_left hr]

private theorem hasDerivAt_posPow {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    HasDerivAt (posPow (n + 1)) ((n + 1 : ℝ) * posPow n r) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · exact ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hr) fun _ hs ↦
        posPow_nonpos (Nat.succ_ne_zero n) hs.le)).congr_deriv
      (by rw [posPow_nonpos (by omega) hr.le, mul_zero])
  · rw [posPow_nonpos (by omega) le_rfl, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with h hh
    rw [mem_ball_zero_iff] at hh
    simp only [zero_add, posPow_nonpos (Nat.succ_ne_zero n) le_rfl, sub_zero, smul_zero,
      Real.norm_of_nonneg (show 0 ≤ posPow (n + 1) h from pow_nonneg (le_max_right _ _) _)]
    exact ((pow_le_pow_left₀ (le_max_right h 0) (max_le (le_abs_self h) (norm_nonneg h)) _).trans_eq
      (pow_succ ‖h‖ n)).trans (mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one (norm_nonneg h) (hh.le.trans (min_le_left _ _)) (by omega)).trans
        (hh.le.trans (min_le_right _ _))) (norm_nonneg h))
  · exact ((hasDerivAt_pow (n + 1) r).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦
        posPow_nonneg_eq (n + 1) hs.le)).congr_deriv (by rw [posPow_nonneg_eq n hr.le]; simp)

private theorem contDiff_posPow : ∀ (k m : ℕ), k + 1 ≤ m → ContDiff ℝ k (posPow m)
  | 0, m, _ => contDiff_zero.2 ((continuous_id.max continuous_const).pow m)
  | k + 1, m, hm => by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hd := hasDerivAt_posPow (n := n) (by omega)
    push_cast; rw [contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hd r).differentiableAt, fun hω ↦ by simp at hω, ?_⟩
    rw [show deriv (posPow (n + 1)) = fun r ↦ (n + 1 : ℝ) * posPow n r from
      funext fun r ↦ (hd r).deriv]
    exact contDiff_const.mul (contDiff_posPow k n (by omega))

private def unitChi (s : ℝ) : ℝ := 1 - 6 * posPow 5 s + 5 * posPow 6 s
private def unitChi1 (s : ℝ) : ℝ := -30 * posPow 4 s + 30 * posPow 5 s
private def unitChi2 (s : ℝ) : ℝ := -120 * posPow 3 s + 150 * posPow 4 s
private def topWEps (β : ℝ) : ℝ := (1 - 2 * β) / 8
private def topWShift (b : ℝ) (x : Plane2) : ℝ := ((WithLp.ofLp x).1 - b / 2) / (b / 2)
private def topWArg (b Ttilde β : ℝ) (x : Plane2) : ℝ :=
  2 * (WithLp.ofLp x).1 + (WithLp.ofLp x).2 - Ttilde - topWEps β * b
private def topWFunc (b Ttilde β : ℝ) (x : Plane2) : ℝ :=
  unitChi (topWShift b x) * posPow 5 (topWArg b Ttilde β x)
private def topWFuncY (b Ttilde β : ℝ) (x : Plane2) : ℝ :=
  (unitChi1 (topWShift b x) / (b / 2)) * posPow 5 (topWArg b Ttilde β x) +
    10 * unitChi (topWShift b x) * posPow 4 (topWArg b Ttilde β x)
private def topWFuncT (b Ttilde β : ℝ) (x : Plane2) : ℝ :=
  5 * unitChi (topWShift b x) * posPow 4 (topWArg b Ttilde β x)
private def topWFuncYY (b Ttilde β : ℝ) (x : Plane2) : ℝ :=
  (unitChi2 (topWShift b x) / (b / 2) ^ 2) * posPow 5 (topWArg b Ttilde β x) +
    (20 * unitChi1 (topWShift b x) / (b / 2)) * posPow 4 (topWArg b Ttilde β x) +
    80 * unitChi (topWShift b x) * posPow 3 (topWArg b Ttilde β x)
private def topWFuncYT (b Ttilde β : ℝ) (x : Plane2) : ℝ :=
  (5 * unitChi1 (topWShift b x) / (b / 2)) * posPow 4 (topWArg b Ttilde β x) +
    40 * unitChi (topWShift b x) * posPow 3 (topWArg b Ttilde β x)

private theorem contDiff_topWFunc_all (b Ttilde β : ℝ) :
    ContDiff ℝ (4 : ℕ) (topWFunc b Ttilde β) ∧ ContDiff ℝ (1 : ℕ) (topWFuncY b Ttilde β) ∧
      ContDiff ℝ (1 : ℕ) (topWFuncT b Ttilde β) ∧ Continuous (topWFuncYY b Ttilde β) ∧
      Continuous (topWFuncYT b Ttilde β) := by
  have hs (k : ℕ) : ContDiff ℝ k (topWShift b) :=
    ((contDiff_fst_plane2.of_le (by simp)).sub contDiff_const).div_const (b / 2)
  have hξ (k : ℕ) : ContDiff ℝ k (topWArg b Ttilde β) :=
    (((contDiff_const.mul (contDiff_fst_plane2.of_le (by simp))).add
      (contDiff_snd_plane2.of_le (by simp))).sub contDiff_const).sub contDiff_const
  have hχ4 : ContDiff ℝ (4 : ℕ) unitChi :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_posPow 4 5 (by omega)))).add
      (contDiff_const.mul (contDiff_posPow 4 6 (by omega)))
  have hχ₁1 : ContDiff ℝ (1 : ℕ) unitChi1 :=
    (contDiff_const.mul (contDiff_posPow 1 4 (by omega))).add
      (contDiff_const.mul (contDiff_posPow 1 5 (by omega)))
  have hχ₂c : Continuous unitChi2 :=
    ((contDiff_posPow 0 3 (by omega)).continuous.const_mul (-120)).add
      ((contDiff_posPow 0 4 (by omega)).continuous.const_mul 150)
  have hχ1 : ContDiff ℝ (1 : ℕ) unitChi := hχ4.of_le (by simp)
  have hΦ5 := (contDiff_posPow 4 5 (by omega)).comp (hξ 4)
  have hΦ4 := (contDiff_posPow 1 4 (by omega)).comp (hξ 1)
  have hΦ3c := (contDiff_posPow 0 3 (by omega)).continuous.comp (hξ 0).continuous
  have hc0 := hχ4.continuous.comp (hs 0).continuous
  have hc1 := hχ₁1.continuous.comp (hs 0).continuous
  have hc2 := hχ₂c.comp (hs 0).continuous
  exact ⟨(hχ4.comp (hs 4)).mul hΦ5,
    (((hχ₁1.comp (hs 1)).div_const (b / 2)).mul (hΦ5.of_le (by simp))).add
      ((contDiff_const.mul (hχ1.comp (hs 1))).mul hΦ4),
    (contDiff_const.mul (hχ1.comp (hs 1))).mul hΦ4,
    (((hc2.div_const ((b / 2) ^ 2)).mul hΦ5.continuous).add
      (((continuous_const.mul hc1).div_const (b / 2)).mul hΦ4.continuous)).add
      ((continuous_const.mul hc0).mul hΦ3c),
    (((continuous_const.mul hc1).div_const (b / 2)).mul hΦ4.continuous).add
      ((continuous_const.mul hc0).mul hΦ3c)⟩

private theorem topWFunc_derivs {b Ttilde β : ℝ} (hb : 0 < b) (x : Plane2) :
    HasLineDerivAt ℝ (topWFunc b Ttilde β) (topWFuncY b Ttilde β x) x eY ∧
      HasLineDerivAt ℝ (topWFunc b Ttilde β) (topWFuncT b Ttilde β x) x eT ∧
      HasLineDerivAt ℝ (topWFuncY b Ttilde β) (topWFuncYY b Ttilde β x) x eY ∧
      HasLineDerivAt ℝ (topWFuncY b Ttilde β) (topWFuncYT b Ttilde β x) x eT := by
  have hχ_d (s : ℝ) : HasDerivAt unitChi (unitChi1 s) s :=
    (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_posPow (by omega : 1 ≤ 4) s).const_mul 6)).add
      ((hasDerivAt_posPow (by omega : 1 ≤ 5) s).const_mul 5)).congr_deriv
      (by dsimp only [unitChi1]; norm_num; ring)
  have hχ1_d (s : ℝ) : HasDerivAt unitChi1 (unitChi2 s) s :=
    (((hasDerivAt_posPow (by omega : 1 ≤ 3) s).const_mul (-30)).add
      ((hasDerivAt_posPow (by omega : 1 ≤ 4) s).const_mul 30)).congr_deriv
      (by dsimp only [unitChi2]; norm_num; ring)
  have hsd (v : Plane2) := ((hasDerivAt_fst_line x v).sub_const (b / 2)).div_const (b / 2)
  have hsd0 (v : Plane2) : (WithLp.ofLp (x + (0 : ℝ) • v)).1 = (WithLp.ofLp x).1 := by simp
  have hξd (v : Plane2) : HasDerivAt (fun r : ℝ ↦ topWArg b Ttilde β (x + r • v))
      (2 * (WithLp.ofLp v).1 + (WithLp.ofLp v).2) 0 :=
    (((((hasDerivAt_fst_line x v).const_mul 2).add (hasDerivAt_snd_line x v)).sub_const
      Ttilde).sub_const _).congr_deriv (by ring)
  have hχd (v : Plane2) : HasDerivAt (fun r : ℝ ↦ unitChi (topWShift b (x + r • v)))
      (unitChi1 (topWShift b x) * ((WithLp.ofLp v).1 / (b / 2))) 0 :=
    (hχ_d (topWShift b x)).comp_of_eq 0 (hsd v)
      (by dsimp only [topWShift]; rw [hsd0 v])
  have hχ1d (v : Plane2) : HasDerivAt (fun r : ℝ ↦ unitChi1 (topWShift b (x + r • v)))
      (unitChi2 (topWShift b x) * ((WithLp.ofLp v).1 / (b / 2))) 0 :=
    (hχ1_d (topWShift b x)).comp_of_eq 0 (hsd v)
      (by dsimp only [topWShift]; rw [hsd0 v])
  have hΦ5d (v : Plane2) : HasDerivAt (fun r : ℝ ↦ posPow 5 (topWArg b Ttilde β (x + r • v)))
      (5 * posPow 4 (topWArg b Ttilde β x) * (2 * (WithLp.ofLp v).1 + (WithLp.ofLp v).2)) 0 := by
    have h0 : topWArg b Ttilde β x = topWArg b Ttilde β (x + (0 : ℝ) • v) := by simp
    exact ((hasDerivAt_posPow (by omega : 1 ≤ 4) (topWArg b Ttilde β x)).comp_of_eq 0 (hξd v)
      h0).congr_deriv (by norm_num)
  have hΦ4d (v : Plane2) : HasDerivAt (fun r : ℝ ↦ posPow 4 (topWArg b Ttilde β (x + r • v)))
      (4 * posPow 3 (topWArg b Ttilde β x) * (2 * (WithLp.ofLp v).1 + (WithLp.ofLp v).2)) 0 := by
    have h0 : topWArg b Ttilde β x = topWArg b Ttilde β (x + (0 : ℝ) • v) := by simp
    exact ((hasDerivAt_posPow (by omega : 1 ≤ 3) (topWArg b Ttilde β x)).comp_of_eq 0 (hξd v)
      h0).congr_deriv (by norm_num)
  have hbne : b ≠ 0 := hb.ne'
  refine ⟨((hχd eY).mul (hΦ5d eY)).congr_deriv ?_, ((hχd eT).mul (hΦ5d eT)).congr_deriv ?_,
    ((((hχ1d eY).div_const (b / 2)).mul (hΦ5d eY)).add
      (((hχd eY).const_mul 10).mul (hΦ4d eY))).congr_deriv ?_,
    ((((hχ1d eT).div_const (b / 2)).mul (hΦ5d eT)).add
      (((hχd eT).const_mul 10).mul (hΦ4d eT))).congr_deriv ?_⟩
  · dsimp only [topWFuncY]; rw [eY_fst, eY_snd]; simp only [zero_smul, add_zero]
    generalize topWShift b x = s; generalize posPow 5 (topWArg b Ttilde β x) = p5
    generalize posPow 4 (topWArg b Ttilde β x) = p4; field_simp; ring
  · dsimp only [topWFuncT]; rw [eT_fst, eT_snd]; norm_num; ring
  · dsimp only [topWFuncYY]; rw [eY_fst, eY_snd]; simp only [zero_smul, add_zero]
    generalize topWShift b x = s; generalize posPow 5 (topWArg b Ttilde β x) = p5
    generalize posPow 4 (topWArg b Ttilde β x) = p4
    generalize posPow 3 (topWArg b Ttilde β x) = p3; field_simp; ring
  · dsimp only [topWFuncYT]; rw [eT_fst, eT_snd]; simp only [zero_smul, add_zero]
    generalize topWShift b x = s; generalize posPow 4 (topWArg b Ttilde β x) = p4
    generalize posPow 3 (topWArg b Ttilde β x) = p3; field_simp; ring

private theorem topWFunc_mem_h04 {b Ttilde β : ℝ}
    (hb : 0 < b) (hTpos : 0 < Ttilde) (hβ : β < 1 / 2) :
    ofRectContDiffOn b Ttilde 4 (topWFunc b Ttilde β)
      (contDiff_topWFunc_all b Ttilde β).1.contDiffOn ∈ h04Submodule hb hTpos := by
  have hall := contDiff_topWFunc_all b Ttilde β
  have hf4 : ContDiffOn ℝ (4 : ℕ) (topWFunc b Ttilde β) rectCl(b, Ttilde) := hall.1.contDiffOn
  have hf2 : ContDiffOn ℝ (2 : ℕ) (topWFunc b Ttilde β) rectCl(b, Ttilde) := hf4.of_le (by decide)
  have hf1 : ContDiffOn ℝ (1 : ℕ) (topWFunc b Ttilde β) rectCl(b, Ttilde) := hf4.of_le (by decide)
  have hfy1 : ContDiffOn ℝ (1 : ℕ) (topWFuncY b Ttilde β) rectCl(b, Ttilde) := hall.2.1.contDiffOn
  rw [mem_h04Submodule_iff, castOrderLECLM_ofRectContDiffOn (by decide : 2 ≤ 4),
    mem_h02Submodule_iff, castOrderLECLM_ofRectContDiffOn (by decide : 1 ≤ 2),
    partialYCLM_ofRectContDiffOn b Ttilde 1 hf2 hfy1 fun x _ ↦ (topWFunc_derivs hb x).1]
  have hξ0 (t : ℝ) (ht : t ∈ Ioo 0 Ttilde) : topWArg b Ttilde β (planePt 0 t) ≤ 0 := by
    dsimp only [topWArg, topWEps]; rw [ofLp_planePt_fst, ofLp_planePt_snd]
    linarith [mul_pos (show 0 < (1 - 2 * β) / 8 by linarith) hb, ht.2]
  have hsb (t : ℝ) : topWShift b (planePt b t) = 1 := by
    dsimp only [topWShift]; rw [ofLp_planePt_fst]; have := hb.ne'; field_simp; ring
  have hχb : unitChi 1 = 0 := by
    dsimp only [unitChi]; rw [posPow_nonneg_eq 5 zero_le_one, posPow_nonneg_eq 6 zero_le_one]; ring
  have hχ1b : unitChi1 1 = 0 := by
    dsimp only [unitChi1]; rw [posPow_nonneg_eq 4 zero_le_one, posPow_nonneg_eq 5 zero_le_one]; ring
  refine ⟨Lp.ext ?_, Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [traceLeftCLM_ofRectContDiffOn_ae hb hTpos hf1, Lp.coeFn_zero ℝ 2 _,
      ae_restrict_mem measurableSet_Ioo] with t h1 hz ht
    rw [h1, hz]; dsimp only [topWFunc, Pi.zero_apply]
    rw [posPow_nonpos (by omega) (hξ0 t ht), mul_zero]
  · filter_upwards [traceLeftCLM_ofRectContDiffOn_ae hb hTpos hfy1, Lp.coeFn_zero ℝ 2 _,
      ae_restrict_mem measurableSet_Ioo] with t h1 hz ht
    rw [h1, hz]; dsimp only [topWFuncY, Pi.zero_apply]
    rw [posPow_nonpos (by omega) (hξ0 t ht), posPow_nonpos (by omega) (hξ0 t ht)]; ring
  · filter_upwards [traceRightCLM_ofRectContDiffOn_ae hb hTpos hfy1,
      Lp.coeFn_zero ℝ 2 _] with t h1 hz
    rw [h1, hz]; dsimp only [topWFuncY, Pi.zero_apply]; rw [hsb, hχb, hχ1b]; ring

private theorem topWFunc_bulk_ge {b Ttilde β lam : ℝ}
    (hb : 0 < b) (hT : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2) (hlam : 0 < lam) :
    let ε := topWEps β
    (2 * (ε * b / 2) ^ 12) * (lam ^ 3 * Real.exp (-2 * lam * (β * Ttilde + 2 * ε * b))) ≤
      ∫ x in rectSet(b, Ttilde),
        (lam * (topWFuncY b Ttilde β x ^ 2 + topWFuncT b Ttilde β x ^ 2) +
          lam ^ 3 * topWFunc b Ttilde β x ^ 2) * carlemanWeight β lam x := by
  intro ε; have hε0 : 0 < ε := by dsimp only [ε, topWEps]; linarith
  have hε8 : ε < 1 / 8 := by dsimp only [ε, topWEps]; linarith
  let E₁ := Real.exp (-2 * lam * (β * Ttilde + 2 * ε * b))
  let B (x : Plane2) := (lam * (topWFuncY b Ttilde β x ^ 2 + topWFuncT b Ttilde β x ^ 2) +
      lam ^ 3 * topWFunc b Ttilde β x ^ 2) * carlemanWeight β lam x
  have hall := contDiff_topWFunc_all b Ttilde β
  have hB_c : Continuous B :=
    ((continuous_const.mul ((ceContSq hall.2.1.continuous).add
      (ceContSq hall.2.2.1.continuous))).add
      (continuous_const.mul (ceContSq hall.1.continuous))).mul
      (contDiff_carlemanWeight β lam).continuous
  have hB_nn (x : Plane2) : 0 ≤ B x := mul_nonneg (by positivity) (Real.exp_nonneg _)
  rw [integral_rectOpens_eq_iterated_yt (ceIntR hB_c)]
  have hy_sub : Ioo (ε * b) (2 * ε * b) ⊆ Ioo 0 b :=
    fun _ h ↦ ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  have ht_sub : Ioo (Ttilde - ε * b / 2) Ttilde ⊆ Ioo 0 Ttilde :=
    fun _ h ↦ ⟨by nlinarith [h.1], h.2⟩
  have hslice_y (y : ℝ) (hy : y ∈ Ioo (ε * b) (2 * ε * b)) :
      (ε * b / 2) * (lam ^ 3 * (ε * b / 2) ^ 10 * E₁) ≤ ∫ t in Ioo 0 Ttilde, B (planePt y t) := by
    let c0 := lam ^ 3 * (ε * b / 2) ^ 10 * E₁
    have hc1 : ∫ _ in Ioo (Ttilde - ε * b / 2) Ttilde, c0 = (ε * b / 2) * c0 := by
      rw [setIntegral_const_Ioo (by linarith [mul_pos hε0 hb])]; ring
    have hmono : ∀ t ∈ Ioo (Ttilde - ε * b / 2) Ttilde, c0 ≤ B (planePt y t) := by
      intro t ht
      have hsy : topWShift b (planePt y t) ≤ 0 := by
        dsimp only [topWShift]; rw [ofLp_planePt_fst]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hy.2]) (by positivity)
      have hχ1 : unitChi (topWShift b (planePt y t)) = 1 := by
        dsimp only [unitChi]; rw [posPow_nonpos (by omega) hsy, posPow_nonpos (by omega) hsy]; ring
      have hξ : ε * b / 2 ≤ topWArg b Ttilde β (planePt y t) := by
        dsimp only [topWArg]; rw [ofLp_planePt_fst, ofLp_planePt_snd]; linarith [hy.1, ht.1]
      have hf2 : (ε * b / 2) ^ 10 ≤ topWFunc b Ttilde β (planePt y t) ^ 2 := by
        dsimp only [topWFunc]; rw [hχ1, one_mul]
        exact (pow_le_pow_left₀ (by positivity) ((posPow_nonneg_eq 5 (by positivity)).symm.trans_le
          (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 hξ) 5)) 2).trans_eq' (by ring)
      have hw : E₁ ≤ carlemanWeight β lam (planePt y t) := by
        dsimp only [E₁]; rw [carlemanWeight_planePt]
        have hyt_le : y + β * t ≤ β * Ttilde + 2 * ε * b := by
          have hβt : β * t ≤ β * Ttilde := mul_le_mul_of_nonneg_left ht.2.le hβ0.le; linarith [hy.2]
        exact Real.exp_le_exp.2 (by nlinarith)
      have hcore : (ε * b / 2) ^ 10 * lam ^ 3 ≤
          lam * (topWFuncY b Ttilde β (planePt y t) ^ 2 + topWFuncT b Ttilde β (planePt y t) ^ 2) +
            lam ^ 3 * topWFunc b Ttilde β (planePt y t) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hf2 (pow_pos hlam 3).le
        have h2 : 0 ≤ lam * (topWFuncY b Ttilde β (planePt y t) ^ 2 +
            topWFuncT b Ttilde β (planePt y t) ^ 2) := by positivity
        linarith
      dsimp only [c0, B]
      exact (mul_le_mul hcore hw (Real.exp_nonneg _) (by positivity)).trans_eq' (by ring)
    exact (hc1 ▸ setIntegral_mono_on (ceIntIoo continuous_const) ((ceIntIooR hB_c).mono_set ht_sub)
      measurableSet_Ioo hmono).trans (setIntegral_mono_set (ceIntIooR (y := y) hB_c)
        (Eventually.of_forall fun _ ↦ hB_nn _) (Filter.EventuallySubset.of_subset ht_sub))
  have hit := ceIntIterYT (ceIntR (b := b) (Ttilde := Ttilde) hB_c)
  exact ((setIntegral_mono_on (ceIntIoo continuous_const) (hit.mono_set hy_sub)
    measurableSet_Ioo hslice_y).trans_eq'
    (by rw [setIntegral_const_Ioo (by nlinarith)]; ring)).trans
    (setIntegral_mono_set hit
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hB_nn _)
      (Filter.EventuallySubset.of_subset hy_sub))

private theorem topWFunc_top_rhs_le {b Ttilde β lam : ℝ}
    (hb : 0 < b) (hT : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2) (hlam : 1 ≤ lam) :
    let ε := topWEps β; let E₁ := Real.exp (-2 * lam * (β * Ttilde + 2 * ε * b))
    let E₂ := Real.exp (-4 * lam * ε * b)
    (Real.exp (-2 * lam * Ttilde) * (∫ y in Ioo 0 b,
        (lam * topWFuncY b Ttilde β (planePt y Ttilde) ^ 2 +
          lam ^ 3 * topWFunc b Ttilde β (planePt y Ttilde) ^ 2)) ≤
      (∫ y in Ioo 0 b, (topWFuncY b Ttilde β (planePt y Ttilde) ^ 2 +
          topWFunc b Ttilde β (planePt y Ttilde) ^ 2)) * (lam ^ 3 * E₁) * E₂) ∧
    ((∫ x in rectSet(b, Ttilde),
        (topWFuncYY b Ttilde β x - 2 * topWFuncYT b Ttilde β x) ^ 2 * carlemanWeight β lam x) ≤
      (∫ x in rectSet(b, Ttilde),
        (topWFuncYY b Ttilde β x - 2 * topWFuncYT b Ttilde β x) ^ 2) * (lam ^ 3 * E₁) * E₂) := by
  intro ε E₁ E₂; have hlam0 : 0 < lam := by linarith
  have hlam3 : 1 ≤ lam ^ 3 := by nlinarith [sq_nonneg (lam - 1)]
  have hall := contDiff_topWFunc_all b Ttilde β
  have hE12_nn : 0 ≤ E₁ * E₂ := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  constructor
  · have hexp_T : Real.exp (-2 * lam * Ttilde) ≤ E₁ * E₂ := by
      dsimp only [E₁, E₂]; rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have : β * Ttilde + 4 * ε * b ≤ Ttilde := by dsimp only [ε, topWEps]; nlinarith
      nlinarith
    have hty := ceIntIooL (a := 0) (c := b) (t := Ttilde) (ceContSq hall.2.1.continuous)
    have htu := ceIntIooL (a := 0) (c := b) (t := Ttilde) (ceContSq hall.1.continuous)
    have hint_t := (setIntegral_mono_on (ceIntAdd (hty.const_mul lam) (htu.const_mul (lam ^ 3)))
      ((ceIntAdd hty htu).const_mul (lam ^ 3)) measurableSet_Ioo fun y _ ↦ by
        have hlam13 : lam ≤ lam ^ 3 := by nlinarith [sq_nonneg (lam - 1)]
        have hy_le := mul_le_mul_of_nonneg_right hlam13
          (sq_nonneg (topWFuncY b Ttilde β (planePt y Ttilde)))
        have hu_nn : 0 ≤ topWFunc b Ttilde β (planePt y Ttilde) ^ 2 := sq_nonneg _
        change lam * topWFuncY b Ttilde β (planePt y Ttilde) ^ 2 +
            lam ^ 3 * topWFunc b Ttilde β (planePt y Ttilde) ^ 2 ≤
          lam ^ 3 * (topWFuncY b Ttilde β (planePt y Ttilde) ^ 2 +
            topWFunc b Ttilde β (planePt y Ttilde) ^ 2)
        linarith).trans_eq (integral_const_mul (lam ^ 3) _)
    exact (mul_le_mul hexp_T hint_t (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
      hE12_nn).trans_eq (by ring)
  · have hq_c : Continuous fun x ↦ (topWFuncYY b Ttilde β x - 2 * topWFuncYT b Ttilde β x) ^ 2 :=
      ceContSq (hall.2.2.2.1.sub (continuous_const.mul hall.2.2.2.2))
    have h1 : (∫ x in rectSet(b, Ttilde),
        (topWFuncYY b Ttilde β x - 2 * topWFuncYT b Ttilde β x) ^ 2 * carlemanWeight β lam x) ≤
        (∫ x in rectSet(b, Ttilde),
          (topWFuncYY b Ttilde β x - 2 * topWFuncYT b Ttilde β x) ^ 2) * (E₁ * E₂) := by
      rw [mul_comm _ (E₁ * E₂), ← integral_const_mul (E₁ * E₂)]
      refine setIntegral_mono_on (ceIntR (hq_c.mul (contDiff_carlemanWeight β lam).continuous))
        ((ceIntR hq_c).const_mul (E₁ * E₂)) (rectOpens b Ttilde).isOpen.measurableSet fun x _ ↦ ?_
      have hP : topWFuncYY b Ttilde β x - 2 * topWFuncYT b Ttilde β x =
          (unitChi2 (topWShift b x) / (b / 2) ^ 2) * posPow 5 (topWArg b Ttilde β x) +
          (10 * unitChi1 (topWShift b x) / (b / 2)) * posPow 4 (topWArg b Ttilde β x) := by
        dsimp only [topWFuncYY, topWFuncYT]; ring
      by_cases hy : (WithLp.ofLp x).1 ≤ b / 2
      · have hs : topWShift b x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        have h0 : topWFuncYY b Ttilde β x - 2 * topWFuncYT b Ttilde β x = 0 := by
          rw [hP]; dsimp only [unitChi1, unitChi2]
          rw [posPow_nonpos (by omega) hs, posPow_nonpos (by omega) hs,
            posPow_nonpos (by omega) hs]; ring
        rw [h0]; simp
      · by_cases hξ : topWArg b Ttilde β x ≤ 0
        · have h0 : topWFuncYY b Ttilde β x - 2 * topWFuncYT b Ttilde β x = 0 := by
            rw [hP, posPow_nonpos (by omega) hξ, posPow_nonpos (by omega) hξ]; ring
          rw [h0]; simp
        · push Not at hy hξ
          have hw : carlemanWeight β lam x ≤ E₁ * E₂ := by
            rw [← planePt_ofLp x, carlemanWeight_planePt]; dsimp only [E₁, E₂, topWArg] at hξ ⊢
            rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
            have : β * Ttilde + 4 * ε * b ≤ (WithLp.ofLp x).1 + β * (WithLp.ofLp x).2 := by
              dsimp only [ε, topWEps] at hξ ⊢; nlinarith [mul_pos hβ0 hb]
            nlinarith
          exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq (mul_comm _ _)
    have hnn : 0 ≤ ∫ x in rectSet(b, Ttilde),
        (topWFuncYY b Ttilde β x - 2 * topWFuncYT b Ttilde β x) ^ 2 :=
      setIntegral_nonneg (rectOpens b Ttilde).isOpen.measurableSet fun _ _ ↦ sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hlam3 (mul_nonneg hnn hE12_nn)]

/-- Counterexample showing that in the space-time Carleman estimate on `H₀⁴(R)`, the top-edge
weight `exp (-2 λ β Ttilde)` cannot be strengthened to `exp (-2 λ Ttilde)` when `2 b ≤ Ttilde`. -/
theorem carleman_literal_top_weight_counterexample {b Ttilde β C lam0 : ℝ}
    (hb : 0 < b) (hT : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hC : 0 < C) (hlam0 : 1 ≤ lam0) :
    let hTpos : 0 < Ttilde := by linarith
    ∃ h ∈ h04Submodule hb hTpos, ∃ lam ≥ lam0,
      let u := shCast(2, 4) h
      ¬ (C * (∫ x in rectSet(b, Ttilde),
            (lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
                (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) +
              lam ^ 3 * (shVal(rectOpens b Ttilde, 2) u x) ^ 2) * carlemanWeight β lam x) +
          C * (∫ y in Ioo 0 b,
            (lam * (traceBottomCLM hb hTpos (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
              lam ^ 3 * (traceBottomCLM hb hTpos (shCast(1, 2) u) y) ^ 2) *
              Real.exp (-2 * lam * y)) -
          C * Real.exp (-2 * lam * Ttilde) * (∫ y in Ioo 0 b,
            (lam * (traceTopCLM hb hTpos (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
              lam ^ 3 * (traceTopCLM hb hTpos (shCast(1, 2) u) y) ^ 2)) ≤
          ∫ x in rectSet(b, Ttilde),
            (shVal(rectOpens b Ttilde, 0) (partialYYCLM (rectOpens b Ttilde) 0 u) x -
              2 * shVal(rectOpens b Ttilde, 0) (partialYTCLM (rectOpens b Ttilde) 0 u) x) ^ 2 *
              carlemanWeight β lam x) := by
  intro hTpos; let ε := topWEps β; have hε0 : 0 < ε := by dsimp only [ε, topWEps]; linarith
  let c_bulk := 2 * (ε * b / 2) ^ 12
  let I_top := ∫ y in Ioo 0 b,
    (topWFuncY b Ttilde β (planePt y Ttilde) ^ 2 + topWFunc b Ttilde β (planePt y Ttilde) ^ 2)
  let I_rhs := ∫ x in rectSet(b, Ttilde),
    (topWFuncYY b Ttilde β x - 2 * topWFuncYT b Ttilde β x) ^ 2
  let D := C * c_bulk * (4 * ε * b); have hD : 0 < D := by dsimp only [D, c_bulk]; positivity
  let lam := max lam0 ((C * I_top + I_rhs + 1) / D)
  have hlam_ge : lam0 ≤ lam := le_max_left _ _
  have hlam1 : 1 ≤ lam := hlam0.trans hlam_ge
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hall := contDiff_topWFunc_all b Ttilde β
  refine ⟨ofRectContDiffOn b Ttilde 4 (topWFunc b Ttilde β) hall.1.contDiffOn,
    topWFunc_mem_h04 hb hTpos hβ, lam, hlam_ge, ?_⟩
  intro u hineq
  have ⟨hlhs, hrhs⟩ := ce_ofRectContDiffOn hb hTpos
    (hall.1.contDiffOn.of_le (by decide)) hall.2.1.contDiffOn hall.2.2.1.contDiffOn
    (contDiffOn_zero.2 hall.2.2.2.1.continuousOn) (contDiffOn_zero.2 hall.2.2.2.2.continuousOn)
    (fun x _ ↦ (topWFunc_derivs hb x).1) (fun x _ ↦ (topWFunc_derivs hb x).2.1)
    (fun x _ ↦ (topWFunc_derivs hb x).2.2.1) (fun x _ ↦ (topWFunc_derivs hb x).2.2.2)
    β lam C (Real.exp (-2 * lam * Ttilde))
  change ceLHS hb hTpos β lam C (Real.exp (-2 * lam * Ttilde)) u ≤ ceRHS b Ttilde β lam u at hineq
  dsimp only [u] at hineq
  rw [castOrderLECLM_ofRectContDiffOn (by decide : 2 ≤ 4), hlhs, hrhs,
    mul_assoc C (Real.exp _)] at hineq
  have hbulk := topWFunc_bulk_ge hb hT hβ0 hβ hlam_pos
  have ⟨htop, hrhs_le⟩ := topWFunc_top_rhs_le hb hT hβ0 hβ hlam1
  have hbot_nn : 0 ≤ ∫ y in Ioo 0 b,
      (lam * topWFuncY b Ttilde β (planePt y 0) ^ 2 +
        lam ^ 3 * topWFunc b Ttilde β (planePt y 0) ^ 2) * Real.exp (-2 * lam * y) :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ mul_nonneg (by positivity) (Real.exp_nonneg _)
  set E₁ := Real.exp (-2 * lam * (β * Ttilde + 2 * ε * b))
  set E₂ := Real.exp (-4 * lam * ε * b)
  have hC_bulk := mul_le_mul_of_nonneg_left hbulk hC.le
  have hC_bot := mul_nonneg hC.le hbot_nn
  have hC_top := mul_le_mul_of_nonneg_left htop hC.le
  have hcomb : (lam ^ 3 * E₁) * (C * c_bulk - (C * I_top + I_rhs) * E₂) ≤ 0 := by
    dsimp only [c_bulk, I_top, I_rhs]
    have h1 : C * (2 * (ε * b / 2) ^ 12 * (lam ^ 3 * E₁)) -
        C * ((∫ y in Ioo 0 b, (topWFuncY b Ttilde β (planePt y Ttilde) ^ 2 +
            topWFunc b Ttilde β (planePt y Ttilde) ^ 2)) * (lam ^ 3 * E₁) * E₂) ≤
        (∫ x in rectSet(b, Ttilde), (topWFuncYY b Ttilde β x - 2 * topWFuncYT b Ttilde β x) ^ 2) *
          (lam ^ 3 * E₁) * E₂ := by linarith
    linarith [h1]
  have hE₂_ge : C * c_bulk ≤ (C * I_top + I_rhs) * E₂ := by
    nlinarith [mul_pos (pow_pos hlam_pos 3) (show 0 < E₁ from Real.exp_pos _)]
  have hmul_exp : (C * c_bulk) * Real.exp (4 * lam * ε * b) ≤ C * I_top + I_rhs := by
    have h1 := mul_le_mul_of_nonneg_right hE₂_ge (Real.exp_nonneg (4 * lam * ε * b))
    have hprod : E₂ * Real.exp (4 * lam * ε * b) = 1 := by
      dsimp only [E₂]; rw [← Real.exp_add]; simp
    linarith [show (C * I_top + I_rhs) * E₂ * Real.exp (4 * lam * ε * b) = C * I_top + I_rhs by
      rw [mul_assoc, hprod, mul_one]]
  have hlin_le : D * lam ≤ C * I_top + I_rhs := by
    have := mul_le_mul_of_nonneg_left
      (show 4 * ε * b * lam ≤ Real.exp (4 * lam * ε * b) by
        linarith [Real.add_one_le_exp (4 * lam * ε * b)]) (show 0 ≤ C * c_bulk by positivity)
    linarith [show D * lam = C * c_bulk * (4 * ε * b * lam) by dsimp only [D]; ring]
  have hlam_rhs : (C * I_top + I_rhs + 1) / D ≤ lam := le_max_right _ _
  linarith [(div_le_iff₀ hD).1 hlam_rhs]

end Papers.arxiv_2103_10431
