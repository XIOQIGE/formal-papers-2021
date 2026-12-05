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

public import Papers.arxiv_2103_10431.StrictConvexitySetup

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Strict Convexity Bregman Estimate (Theorem 4.2)

This module proves the global strict convexity Bregman estimate Theorem 4.2 (``)
of `arXiv:2103.10431v1` on `\overline{B(M, q₀, q₁)}` under standard Lean axioms, building on
`StrictConvexitySetup`. See `StrictConvexity` for Theorem 4.3 (``) and the
shifted functional `J̃_{λ, γ}`.

## Main declarations

* `Papers.arxiv_2103_10431.strictConvexity_bregman_bound`: explicit Bregman lower bound on
  `\overline{B(M, q₀, q₁)}` in terms of `tikhonovGrad`.
* `Papers.arxiv_2103_10431.strictConvexity_bregman_fderiv_bound`: Fréchet-derivative form of
  `strictConvexity_bregman_bound`.
* `Papers.arxiv_2103_10431.global_strict_convexity`: Theorem 4.2 (``),
  quantified existence of `λ₁ ≥ carlemanThreshold β` and `K > 0` for global strict convexity.

## Source correspondence

* `ex_article.tex` (`arXiv:2103.10431v1`), Section 4.2:
  Theorem 4.2 (``, lines 847–875).

## Formalization notes

None in the statement of Theorem 4.2 (`R_{β, μ, b}` is used consistently in `\eqref{convex}`;
line 853's passing prose reference to `R_{\alpha, \mu, b}` repeats the `α`/`β` symbol slip).
-/

public section
noncomputable section

namespace Papers.arxiv_2103_10431

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

local notation "Plane2" => WithLp 2 (ℝ × ℝ)
local notation "shVal(" Ω ", " k ")" => WkpHilbert.valueCLM Ω k
local notation "rectH(" b ", " T ", " k ")" => WkpHilbert (rectOpens b T) k
local notation "rectSet(" b ", " T ")" => (rectOpens b T : Set Plane2)
local notation "shCast(" k1 ", " k2 ")" => WkpHilbert.castOrderLECLM (by decide : k1 ≤ k2)
local notation "edgeLp(" c ")" => Lp ℝ 2 (volume.restrict (Ioo 0 c))

/-! ### Bregman lower bound and global strict convexity (Theorem 4.2) -/

private theorem bregman_interior_lower_bound {b Ttilde β M lam : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hM : 0 < M) (hlam : strictConvexityThreshold hb hT M β ≤ lam)
    {V₁ V₂ : rectH(b, Ttilde, 4)} (hV₁ : ‖V₁‖ ≤ M) (hV₂ : ‖V₂‖ ≤ M)
    (hh : V₂ - V₁ ∈ h04Submodule hb hT) :
    (carlemanConst β / 4) * (∫ x in rectSet(b, Ttilde),
        (lam * ((shVal(rectOpens b Ttilde, 1)
              (partialYCLM (rectOpens b Ttilde) 1 (shCast(2, 4) (V₂ - V₁))) x) ^ 2 +
            (shVal(rectOpens b Ttilde, 1)
              (partialTCLM (rectOpens b Ttilde) 1 (shCast(2, 4) (V₂ - V₁))) x) ^ 2) +
          lam ^ 3 * (shVal(rectOpens b Ttilde, 2) (shCast(2, 4) (V₂ - V₁)) x) ^ 2) *
          carlemanWeight β lam x) +
      (carlemanConst β / 4) * (∫ y in Ioo 0 b,
        (lam * (traceBottomCLM hb hT
            (partialYCLM (rectOpens b Ttilde) 1 (shCast(2, 4) (V₂ - V₁))) y) ^ 2 +
          lam ^ 3 * (traceBottomCLM hb hT (shCast(1, 2) (shCast(2, 4) (V₂ - V₁))) y) ^ 2) *
          Real.exp (-2 * lam * y)) -
      (carlemanConst β / 2) * Real.exp (-2 * lam * β * Ttilde) * (∫ y in Ioo 0 b,
        (lam * (traceTopCLM hb hT
            (partialYCLM (rectOpens b Ttilde) 1 (shCast(2, 4) (V₂ - V₁))) y) ^ 2 +
          lam ^ 3 * (traceTopCLM hb hT (shCast(1, 2) (shCast(2, 4) (V₂ - V₁))) y) ^ 2)) ≤
      ∫ x in (rectOpens b Ttilde : Set Plane2),
        ((linearizedDiffOp hb hT V₁ (V₂ - V₁) x + quadRemainderOp hb hT (V₂ - V₁) x) ^ 2 +
          2 * nonlinearDiffOp hb hT V₁ x * quadRemainderOp hb hT (V₂ - V₁) x) *
          carlemanWeight β lam x := by
  have hlam1 : 1 ≤ lam := (one_le_strictConvexityThreshold hb hT M β).trans hlam
  have hlam0 : 0 < lam := by linarith
  have hcar0 : 0 < carlemanConst β := carlemanConst_pos hβ0 hβ
  have hcar_h04 := carleman_estimate_h04 hb hT hβ0 hβ hh
    ((carlemanThreshold_le_strictConvexityThreshold hb hT M β).trans hlam)
  dsimp only at hcar_h04
  have hhalf_car := mul_le_mul_of_nonneg_left hcar_h04 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let h := V₂ - V₁
  let u := shCast(2, 4) h
  let C₂ := c2EmbedConst hb hT
  let C_S := (3 * C₂ + 4 * C₂ ^ 2 * M) * M
  let D := 64 * C₂ ^ 2 * M ^ 2 + 8 * C_S * C₂
  have hD_nn : 0 ≤ D := by have := (c2EmbedConst_pos hb hT).le; positivity
  have hi_breg := integrableOn_bregmanIntegrand hb hT β lam V₁ h
  have hi_P : IntegrableOn (fun x ↦ (h4PrincipalPart hb hT h x) ^ 2 * carlemanWeight β lam x)
      (rectOpens b Ttilde) volume := by
    refine (integrableOn_carleman_principalPart β lam u).congr ?_
    filter_upwards [principalPart_cast_h4_ae_eq hb hT h,
      ae_restrict_mem (rectOpens b Ttilde).isOpen.measurableSet] with x hx_eq hxR
    rw [h4PrincipalPart_of_mem_closure hb hT h (subset_closure hxR), ← hx_eq hxR]
  have hi_h0 := integrableOn_sq_mul_cw_of_cont b Ttilde β lam (continuousOn_h4EvalRect hb hT h)
  have hi_hy :=
    integrableOn_sq_mul_cw_of_cont b Ttilde β lam (continuousOn_h4EvalBottomYRect hb hT h)
  have hi_sub : IntegrableOn (fun x ↦
      (1 / 2 : ℝ) * ((h4PrincipalPart hb hT h x) ^ 2 * carlemanWeight β lam x) -
        (D * (h4EvalRect hb hT h x ^ 2 * carlemanWeight β lam x) +
          D * (h4EvalBottomYRect hb hT h x ^ 2 * carlemanWeight β lam x)))
      (rectOpens b Ttilde) volume :=
    (hi_P.const_mul (1 / 2)).sub ((hi_h0.const_mul D).add (hi_hy.const_mul D))
  have hpt_int : (1 / 2 : ℝ) * (∫ x in rectSet(b, Ttilde),
        (h4PrincipalPart hb hT h x) ^ 2 * carlemanWeight β lam x) -
      (D * (∫ x in rectSet(b, Ttilde), h4EvalRect hb hT h x ^ 2 * carlemanWeight β lam x) +
        D * (∫ x in rectSet(b, Ttilde), h4EvalBottomYRect hb hT h x ^ 2 * carlemanWeight β lam x)) ≤
      ∫ x in rectSet(b, Ttilde),
        ((linearizedDiffOp hb hT V₁ h x + quadRemainderOp hb hT h x) ^ 2 +
          2 * nonlinearDiffOp hb hT V₁ x * quadRemainderOp hb hT h x) *
          carlemanWeight β lam x := by
    rw [integral_sub_add_const_mul hi_P hi_h0 hi_hy]
    refine setIntegral_mono_on hi_sub hi_breg (rectOpens b Ttilde).isOpen.measurableSet
      fun x hx ↦ ?_
    have hz := subset_closure hx
    have hpt := bregman_interior_pointwise hb hT hM.le hV₁ hV₂ hx
    have hev0 := h4EvalRect_of_mem hb hT h hz
    have hevy := h4EvalBottomYRect_of_mem hb hT h hz
    rw [hev0, hevy]
    have hmul := mul_le_mul_of_nonneg_right hpt (carlemanWeight_pos β lam x).le
    refine hmul.trans_eq' ?_
    dsimp only [D, C_S, C₂]; ring
  have hbulk_int : ∫ x in rectSet(b, Ttilde), h4EvalRect hb hT h x ^ 2 * carlemanWeight β lam x =
      ∫ x in rectSet(b, Ttilde), (shVal(rectOpens b Ttilde, 2) u x) ^ 2 * carlemanWeight β lam x :=
    integral_congr_ae ((h4EvalRect_ae_eq hb hT h).mono fun x hx ↦ by dsimp only; rw [hx])
  have hbot_bound := integral_h4EvalBottomYRect_sq_cw_le hb hT hβ0 hlam0 h
  have hI_u_nn : 0 ≤ ∫ x in rectSet(b, Ttilde),
      (shVal(rectOpens b Ttilde, 2) u x) ^ 2 * carlemanWeight β lam x :=
    setIntegral_nonneg (rectOpens b Ttilde).isOpen.measurableSet
      fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hI_by_nn : 0 ≤ ∫ y in Ioo 0 b,
      (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 *
        Real.exp (-2 * lam * y) :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hlam_rt : Real.sqrt (4 * (128 * C₂ ^ 2 * M ^ 2 * (1 + 1 / (2 * β)) +
      16 * ((3 * C₂ + 4 * C₂ ^ 2 * M) * M) * C₂ * (1 + 1 / (2 * β)) +
      64 * C₂ ^ 2 * M ^ 2 + 8 * ((3 * C₂ + 4 * C₂ ^ 2 * M) * M) * C₂) / carlemanConst β) + 1 ≤
      lam := by
    have hlam' := hlam
    rw [strictConvexityThreshold_def] at hlam'
    dsimp only at hlam'
    rw [max_eq_left hM.le] at hlam'
    exact ((le_max_left _ _).trans (le_max_right (carlemanThreshold β) _)).trans hlam'
  have ⟨hD_le_lam, hD_bot_le_lam⟩ :
      D ≤ (carlemanConst β / 4) * lam ^ 3 ∧ D * (1 / (2 * lam * β)) ≤ (carlemanConst β / 4) * lam :=
    scalar_d_lam_bounds (c2EmbedConst_pos hb hT).le hM.le hβ0 hcar0 hlam1 hlam_rt
  have hbulk_abs : D * (∫ x in rectSet(b, Ttilde),
        (shVal(rectOpens b Ttilde, 2) u x) ^ 2 * carlemanWeight β lam x) ≤
      (carlemanConst β / 4) * (lam ^ 3 * ∫ x in rectSet(b, Ttilde),
        (shVal(rectOpens b Ttilde, 2) u x) ^ 2 * carlemanWeight β lam x) :=
    (mul_le_mul_of_nonneg_right hD_le_lam hI_u_nn).trans_eq (by ring)
  have hbot_abs : D * (∫ x in rectSet(b, Ttilde),
        h4EvalBottomYRect hb hT h x ^ 2 * carlemanWeight β lam x) ≤
      (carlemanConst β / 4) * (lam * ∫ y in Ioo 0 b,
        (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 *
          Real.exp (-2 * lam * y)) := by
    have hD_bot' : D * (1 / (2 * lam * β)) ≤ (carlemanConst β / 4) * lam := by
      dsimp only [D, C_S, C₂]; exact le_trans (le_of_eq (by ring)) hD_bot_le_lam
    have h1 := (mul_le_mul_of_nonneg_left hbot_bound hD_nn).trans_eq (mul_assoc D _ _).symm
    have h2 := (mul_le_mul_of_nonneg_right hD_bot' hI_by_nn).trans_eq
      (mul_assoc (carlemanConst β / 4) lam _)
    exact h1.trans h2
  have hI_ry_nn : 0 ≤ ∫ x in rectSet(b, Ttilde),
      (shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 *
        carlemanWeight β lam x :=
    setIntegral_nonneg (rectOpens b Ttilde).isOpen.measurableSet
      fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hI_rt_nn : 0 ≤ ∫ x in rectSet(b, Ttilde),
      (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2 *
        carlemanWeight β lam x :=
    setIntegral_nonneg (rectOpens b Ttilde).isOpen.measurableSet
      fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hI_bu_nn : 0 ≤ ∫ y in Ioo 0 b,
      (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2 * Real.exp (-2 * lam * y) :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  rw [hbulk_int] at hpt_int
  rw [carleman_bulk_split, carleman_bottom_split] at hhalf_car
  rw [carleman_bulk_split, carleman_bottom_split]
  exact (bregman_scalar_combine hcar0.le hlam0.le hI_ry_nn hI_rt_nn hI_bu_nn
    hhalf_car hbulk_abs hbot_abs).trans hpt_int

private theorem top_term_absorbed_by_gamma {b Ttilde β M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hlam : strictConvexityThreshold hb hT M β ≤ lam)
    (hγ : 2 * Real.exp (-lam * β * Ttilde) ≤ γ) (h : rectH(b, Ttilde, 4)) :
    let u := shCast(2, 4) h
    (carlemanConst β / 2) * Real.exp (-2 * lam * β * Ttilde) * (∫ y in Ioo 0 b,
      (lam * (traceTopCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
        lam ^ 3 * (traceTopCLM hb hT (shCast(1, 2) u) y) ^ 2)) ≤ (γ / 2) * ‖h‖ ^ 2 := by
  intro u
  have hlam_ge1 : 1 ≤ lam := (one_le_strictConvexityThreshold hb hT M β).trans hlam
  have hlam0 : 0 < lam := by linarith
  have hcar0 : 0 < carlemanConst β := carlemanConst_pos hβ0 hβ
  set topC := (carlemanConst β / 2) * (2 * (Ttilde⁻¹ + 1))
  have htopC0 : 0 < topC := by positivity
  have hlam_top : 24 * topC / (β * Ttilde) ^ 4 ≤ lam := by
    have hlam' := hlam
    rw [strictConvexityThreshold_def] at hlam'
    dsimp only at hlam'
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right (carlemanThreshold β) _))).trans hlam'
  have hlam_exp : topC * lam ^ 3 ≤ Real.exp (lam * β * Ttilde) := by
    have hx : 0 ≤ lam * β * Ttilde := by positivity
    have hpow := Real.pow_div_factorial_le_exp (lam * β * Ttilde) hx 4
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hfac] at hpow
    have hmul : topC * lam ^ 3 ≤ (lam * β * Ttilde) ^ 4 / 24 := by
      have hlam_mul : 24 * topC ≤ (β * Ttilde) ^ 4 * lam :=
        ((div_le_iff₀ (by positivity : 0 < (β * Ttilde) ^ 4)).1 hlam_top).trans_eq (by ring)
      have hlam3 := mul_le_mul_of_nonneg_right hlam_mul (pow_nonneg hlam0.le 3)
      have hl : 24 * (topC * lam ^ 3) ≤ ((β * Ttilde) ^ 4 * lam) * lam ^ 3 :=
        hlam3.trans_eq' (by ring)
      have hr : ((β * Ttilde) ^ 4 * lam) * lam ^ 3 = (lam * β * Ttilde) ^ 4 := by ring
      linarith
    exact hmul.trans hpow
  let ty := traceTopCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u)
  let tu := traceTopCLM hb hT (shCast(1, 2) u)
  have hty_le : ‖ty‖ ^ 2 ≤ (Ttilde⁻¹ + 1) * ‖h‖ ^ 2 := by
    have h1 := norm_traceTopCLM_le hb hT (partialYCLM (rectOpens b Ttilde) 1 u)
    have h2 : ‖partialYCLM (rectOpens b Ttilde) 1 u‖ ≤ ‖h‖ :=
      (norm_partialYCLM_le u).trans (WkpHilbert.norm_castOrderLECLM_le _ h)
    have h3 : ‖ty‖ ≤ Real.sqrt (Ttilde⁻¹ + 1) * ‖h‖ :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    have h4 := (sq_le_sq₀ (norm_nonneg ty) (by positivity)).2 h3
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h4
  have htu_le : ‖tu‖ ^ 2 ≤ (Ttilde⁻¹ + 1) * ‖h‖ ^ 2 := by
    have h1 := norm_traceTopCLM_le hb hT (shCast(1, 2) u)
    have h2 : ‖shCast(1, 2) u‖ ≤ ‖h‖ :=
      (WkpHilbert.norm_castOrderLECLM_le _ u).trans (WkpHilbert.norm_castOrderLECLM_le _ h)
    have h3 : ‖tu‖ ≤ Real.sqrt (Ttilde⁻¹ + 1) * ‖h‖ :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    have h4 := (sq_le_sq₀ (norm_nonneg tu) (by positivity)).2 h3
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h4
  have hint_top : ∫ y in Ioo 0 b, (lam * (ty y) ^ 2 + lam ^ 3 * (tu y) ^ 2) =
      lam * ‖ty‖ ^ 2 + lam ^ 3 * ‖tu‖ ^ 2 := by
    rw [integral_add (((Lp.memLp ty).integrable_sq : IntegrableOn _ _ _).const_mul lam)
      (((Lp.memLp tu).integrable_sq : IntegrableOn _ _ _).const_mul (lam ^ 3)),
      integral_const_mul, integral_const_mul, ← norm_sq_lp_two, ← norm_sq_lp_two]
  have hlam13 : lam ≤ lam ^ 3 := by nlinarith [sq_nonneg (lam - 1)]
  have hint_le : ∫ y in Ioo 0 b, (lam * (ty y) ^ 2 + lam ^ 3 * (tu y) ^ 2) ≤
      2 * (Ttilde⁻¹ + 1) * lam ^ 3 * ‖h‖ ^ 2 := by
    rw [hint_top]
    have hty3 : lam * ‖ty‖ ^ 2 ≤ lam ^ 3 * ((Ttilde⁻¹ + 1) * ‖h‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_right hlam13 (sq_nonneg ‖ty‖)
      exact this.trans (mul_le_mul_of_nonneg_left hty_le (pow_nonneg hlam0.le 3))
    have htu3 : lam ^ 3 * ‖tu‖ ^ 2 ≤ lam ^ 3 * ((Ttilde⁻¹ + 1) * ‖h‖ ^ 2) :=
      mul_le_mul_of_nonneg_left htu_le (pow_nonneg hlam0.le 3)
    linarith
  have hexp_split : Real.exp (-2 * lam * β * Ttilde) =
      Real.exp (-lam * β * Ttilde) * Real.exp (-lam * β * Ttilde) := by
    rw [← Real.exp_add]; ring_nf
  have hexp_prod : Real.exp (-lam * β * Ttilde) * (topC * lam ^ 3) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hlam_exp (Real.exp_pos (-lam * β * Ttilde)).le
    have h2 : Real.exp (-lam * β * Ttilde) * Real.exp (lam * β * Ttilde) = 1 := by
      rw [← Real.exp_add]; simp
    linarith [h2]
  have hcoef : (carlemanConst β / 2) * Real.exp (-2 * lam * β * Ttilde) *
      (2 * (Ttilde⁻¹ + 1) * lam ^ 3) ≤ γ / 2 := by
    have h1 : (carlemanConst β / 2) * Real.exp (-2 * lam * β * Ttilde) *
        (2 * (Ttilde⁻¹ + 1) * lam ^ 3) =
        Real.exp (-lam * β * Ttilde) * (Real.exp (-lam * β * Ttilde) * (topC * lam ^ 3)) := by
      rw [hexp_split]; dsimp only [topC]; ring
    rw [h1]
    have h2 : Real.exp (-lam * β * Ttilde) * (Real.exp (-lam * β * Ttilde) * (topC * lam ^ 3)) ≤
        Real.exp (-lam * β * Ttilde) * 1 :=
      mul_le_mul_of_nonneg_left hexp_prod (Real.exp_pos _).le
    linarith
  calc (carlemanConst β / 2) * Real.exp (-2 * lam * β * Ttilde) *
        (∫ y in Ioo 0 b, (lam * (ty y) ^ 2 + lam ^ 3 * (tu y) ^ 2))
      ≤ (carlemanConst β / 2) * Real.exp (-2 * lam * β * Ttilde) *
          (2 * (Ttilde⁻¹ + 1) * lam ^ 3 * ‖h‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ((carlemanConst β / 2) * Real.exp (-2 * lam * β * Ttilde) *
          (2 * (Ttilde⁻¹ + 1) * lam ^ 3)) * ‖h‖ ^ 2 := by ring
    _ ≤ (γ / 2) * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

private theorem restrict_triangle_norm_sq_le {b Ttilde β μ lam : ℝ}
    (_hb : 0 < b) (hT : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hlam : 1 ≤ lam) (h : rectH(b, Ttilde, 4)) :
    let u := shCast(2, 4) h
    Real.exp (-2 * lam * (2 * β * b - μ)) *
        ‖WkpHilbert.restrictCLM (triangleOpens_le_rectOpens hβ0 hβ hμ0 hT) 1
          (shCast(1, 4) h)‖ ^ 2 ≤
      ∫ x in rectSet(b, Ttilde),
        (lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
            (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) +
          lam ^ 3 * (shVal(rectOpens b Ttilde, 2) u x) ^ 2) * carlemanWeight β lam x := by
  intro u
  have hlam0 : 0 < lam := by linarith
  have hsub := triangleOpens_le_rectOpens hβ0 hβ hμ0 hT
  let tri := triangleOpens β μ b
  let h₁ := WkpHilbert.restrictCLM hsub 1 (shCast(1, 4) h)
  rw [norm_sq_WkpHilbert_one_planar tri h₁]
  have heq_cast : shCast(1, 4) h = shCast(1, 2) u :=
    (DFunLike.congr_fun (WkpHilbert.castOrderLECLM_trans (Ω := rectOpens b Ttilde)
      (by decide : 1 ≤ 2) (by decide : 2 ≤ 4)) h).symm
  have hval_ae : (shVal(tri, 1) h₁ : Plane2 → ℝ) =ᵐ[(volume : Measure Plane2).restrict tri]
      shVal(rectOpens b Ttilde, 2) u := by
    refine (WkpHilbert.valueCLM_restrictCLM_ae hsub 1 (shCast(1, 4) h)).trans ?_
    rw [heq_cast, WkpHilbert.valueCLM_castOrderLECLM]
  have hpy_ae : (shVal(tri, 0) (partialYCLM tri 0 h₁) : Plane2 → ℝ)
      =ᵐ[(volume : Measure Plane2).restrict tri]
      shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) := by
    have hcomm : partialYCLM tri 0 h₁ = WkpHilbert.restrictCLM hsub 0
        (partialYCLM (rectOpens b Ttilde) 0 (shCast(1, 4) h)) := by
      dsimp only [h₁]; rw [partialYCLM_def]
      exact lineDerivCLM_restrictCLM hsub 0 eY (shCast(1, 4) h)
    have hcast_y : partialYCLM (rectOpens b Ttilde) 0 (shCast(1, 4) h) =
        shCast(0, 1) (partialYCLM (rectOpens b Ttilde) 1 u) := by
      rw [heq_cast, partialYCLM_def, partialYCLM_def]
      exact (castOrderLECLM_lineDerivCLM (by decide : 0 ≤ 1) eY u).symm
    rw [hcomm, hcast_y]
    refine (WkpHilbert.valueCLM_restrictCLM_ae hsub 0 _).trans ?_
    rw [WkpHilbert.valueCLM_castOrderLECLM]
  have hpt_ae : (shVal(tri, 0) (partialTCLM tri 0 h₁) : Plane2 → ℝ)
      =ᵐ[(volume : Measure Plane2).restrict tri]
      shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) := by
    have hcomm : partialTCLM tri 0 h₁ = WkpHilbert.restrictCLM hsub 0
        (partialTCLM (rectOpens b Ttilde) 0 (shCast(1, 4) h)) := by
      dsimp only [h₁]; rw [partialTCLM_def]
      exact lineDerivCLM_restrictCLM hsub 0 eT (shCast(1, 4) h)
    have hcast_t : partialTCLM (rectOpens b Ttilde) 0 (shCast(1, 4) h) =
        shCast(0, 1) (partialTCLM (rectOpens b Ttilde) 1 u) := by
      rw [heq_cast, partialTCLM_def, partialTCLM_def]
      exact (castOrderLECLM_lineDerivCLM (by decide : 0 ≤ 1) eT u).symm
    rw [hcomm, hcast_t]
    refine (WkpHilbert.valueCLM_restrictCLM_ae hsub 0 _).trans ?_
    rw [WkpHilbert.valueCLM_castOrderLECLM]
  have hi_u0_rect : IntegrableOn (fun x ↦ (shVal(rectOpens b Ttilde, 2) u x) ^ 2)
      (rectOpens b Ttilde : Set Plane2) volume := (Lp.memLp _).integrable_sq
  have hi_u0 : IntegrableOn (fun x ↦ (shVal(rectOpens b Ttilde, 2) u x) ^ 2) tri volume :=
    hi_u0_rect.mono_set (SetLike.coe_subset_coe.2 hsub)
  have hi_y0_rect : IntegrableOn
      (fun x ↦ (shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2)
      (rectOpens b Ttilde : Set Plane2) volume := (Lp.memLp _).integrable_sq
  have hi_y0 : IntegrableOn
      (fun x ↦ (shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2)
      tri volume :=
    hi_y0_rect.mono_set (SetLike.coe_subset_coe.2 hsub)
  have hi_t0_rect : IntegrableOn
      (fun x ↦ (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2)
      (rectOpens b Ttilde : Set Plane2) volume := (Lp.memLp _).integrable_sq
  have hi_t0 : IntegrableOn
      (fun x ↦ (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2)
      tri volume :=
    hi_t0_rect.mono_set (SetLike.coe_subset_coe.2 hsub)
  have hnorm_eq : ‖shVal(tri, 1) h₁‖ ^ 2 + ‖shVal(tri, 0) (partialYCLM tri 0 h₁)‖ ^ 2 +
        ‖shVal(tri, 0) (partialTCLM tri 0 h₁)‖ ^ 2 =
      ∫ x in (tri : Set Plane2),
        ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
          (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
          (shVal(rectOpens b Ttilde, 2) u x) ^ 2) := by
    rw [norm_sq_lp_two, norm_sq_lp_two, norm_sq_lp_two,
      integral_congr_ae (hval_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx),
      integral_congr_ae (hpy_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx),
      integral_congr_ae (hpt_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
    have h12 : (∫ x in (tri : Set Plane2), (shVal(rectOpens b Ttilde, 2) u x) ^ 2) +
        (∫ x in (tri : Set Plane2),
          (shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2) =
        ∫ x in (tri : Set Plane2),
          ((shVal(rectOpens b Ttilde, 2) u x) ^ 2 +
            (shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2) :=
      (integral_add hi_u0 hi_y0).symm
    have h123 : (∫ x in (tri : Set Plane2),
          ((shVal(rectOpens b Ttilde, 2) u x) ^ 2 +
            (shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2)) +
        (∫ x in (tri : Set Plane2),
          (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) =
        ∫ x in (tri : Set Plane2),
          (((shVal(rectOpens b Ttilde, 2) u x) ^ 2 +
            (shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2) +
            (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) :=
      (integral_add (hi_u0.add hi_y0) hi_t0).symm
    rw [h12, h123]
    refine setIntegral_congr_fun tri.isOpen.measurableSet fun _ _ ↦ by ring
  rw [hnorm_eq, ← integral_const_mul]
  have hbulk_int := integrableOn_carleman_bulk (b := b) (Ttilde := Ttilde) β lam u
  have hlam3 : 1 ≤ lam ^ 3 := by nlinarith [sq_nonneg (lam - 1)]
  have hi_lhs : IntegrableOn (fun x ↦ Real.exp (-2 * lam * (2 * β * b - μ)) *
      ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
        (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
        (shVal(rectOpens b Ttilde, 2) u x) ^ 2)) tri volume :=
    ((hi_y0.add hi_t0).add hi_u0).const_mul _
  refine (setIntegral_mono_on hi_lhs
    (hbulk_int.mono_set (SetLike.coe_subset_coe.2 hsub)) tri.isOpen.measurableSet
    fun x hx ↦ ?_).trans ?_
  · have hw := exp_le_carlemanWeight_on_triangleOpens (μ := μ) (b := b) hlam0.le hx
    have hcore : (shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
          (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
          (shVal(rectOpens b Ttilde, 2) u x) ^ 2 ≤
        lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
            (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) +
          lam ^ 3 * (shVal(rectOpens b Ttilde, 2) u x) ^ 2 := by
      have hy_t_nn : 0 ≤
          (shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
          (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2 := by
        positivity
      have h1 : (shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
            (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2 ≤
          lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
            (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) :=
        le_mul_of_one_le_left hy_t_nn hlam
      have h2 : (shVal(rectOpens b Ttilde, 2) u x) ^ 2 ≤
          lam ^ 3 * (shVal(rectOpens b Ttilde, 2) u x) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hlam3
      linarith
    rw [mul_comm _ (carlemanWeight β lam x)]
    exact mul_le_mul hw hcore (by positivity) (carlemanWeight_pos β lam x).le
  · exact setIntegral_mono_set hbulk_int (Eventually.of_forall fun _ ↦
      mul_nonneg (by positivity) (carlemanWeight_pos β lam _).le)
      (Filter.EventuallySubset.of_subset (SetLike.coe_subset_coe.2 hsub))

private theorem restrict_bottom_norm_sq_le {b Ttilde β μ lam : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ : β < 1 / 2) (hμ0 : 0 < μ)
    (hlam : 1 ≤ lam) (h : rectH(b, Ttilde, 4)) :
    let u := shCast(2, 4) h
    Real.exp (-2 * lam * (2 * β * b - μ)) *
        ‖WkpHilbert.restrictCLM (intervalOpens_le_right (c := 2 * β * b - μ) (by nlinarith)) 1
          (traceBottomH1CLM hb hT u)‖ ^ 2 ≤
      ∫ y in Ioo 0 b,
        (lam * (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
          lam ^ 3 * (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2) * Real.exp (-2 * lam * y) := by
  intro u
  have hcb : 2 * β * b - μ ≤ b := by nlinarith
  have hlam3 : 1 ≤ lam ^ 3 := by nlinarith [sq_nonneg (lam - 1)]
  rw [norm_sq_restrict_traceBottomH1CLM hb hT hcb u, ← integral_const_mul]
  have hi_tot := integrableOn_carleman_bottom hb hT lam u
  have hi_u0 : IntegrableOn
      (fun y ↦ (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2) (Ioo 0 b) volume :=
    (Lp.memLp _).integrable_sq
  have hi_y0 : IntegrableOn
      (fun y ↦ (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2)
      (Ioo 0 b) volume :=
    (Lp.memLp _).integrable_sq
  have hi_sub := (hi_u0.add hi_y0).mono_set (Ioo_subset_Ioo_right hcb)
  refine (setIntegral_mono_on (hi_sub.const_mul _) (hi_tot.mono_set (Ioo_subset_Ioo_right hcb))
    measurableSet_Ioo fun y hy ↦ ?_).trans ?_
  · have hw : Real.exp (-2 * lam * (2 * β * b - μ)) ≤ Real.exp (-2 * lam * y) :=
      Real.exp_le_exp.2 (by nlinarith [hy.2])
    have hcore : (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2 +
          (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 ≤
        lam * (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
          lam ^ 3 * (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2 := by
      have h1 : (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 ≤
          lam * (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hlam
      have h2 : (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2 ≤
          lam ^ 3 * (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hlam3
      linarith
    rw [mul_comm _ (Real.exp (-2 * lam * y))]
    exact mul_le_mul hw hcore (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_nonneg _)
  · exact setIntegral_mono_set hi_tot (Eventually.of_forall fun _ ↦
      mul_nonneg (by positivity) (Real.exp_nonneg _))
      (Filter.EventuallySubset.of_subset (Ioo_subset_Ioo_right hcb))

private theorem add_sub_half_add (a b x : ℝ) : a + b - x / 2 + x = a + b + x / 2 := by ring

/-- Explicit strict convexity Bregman bound (Theorem 4.2, ``) on
`\overline{B(M, q₀, q₁)}` using `tikhonovGrad`. -/
theorem strictConvexity_bregman_bound {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (_hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT M β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    {V₁ V₂ : rectH(b, Ttilde, 4)}
    (hV₁ : V₁ ∈ admClosedBall hb hT M q₀ q₁)
    (hV₂ : V₂ ∈ admClosedBall hb hT M q₀ q₁) :
    strictConvexityConst b β μ * Real.exp (-2 * lam * (2 * β * b - μ)) *
        ‖WkpHilbert.restrictCLM (triangleOpens_le_rectOpens hβ0 hβ hμ0 hT_ge) 1
          (shCast(1, 4) (V₂ - V₁))‖ ^ 2 +
      strictConvexityConst b β μ * Real.exp (-2 * lam * (2 * β * b - μ)) *
        ‖WkpHilbert.restrictCLM (intervalOpens_le_right (c := 2 * β * b - μ) (by nlinarith)) 1
          (traceBottomH1CLM hb hT (shCast(2, 4) (V₂ - V₁)))‖ ^ 2 +
      (γ / 2) * ‖V₂ - V₁‖ ^ 2 ≤
      tikhonovCost hb hT β lam γ V₂ - tikhonovCost hb hT β lam γ V₁ -
        ⟪tikhonovGrad hb hT β lam γ V₁, V₂ - V₁⟫_ℝ := by
  have hh_mem : V₂ - V₁ ∈ h04Submodule hb hT :=
    sub_mem_h04Submodule_of_mem_admClosedBall hb hT hV₁ hV₂
  have hV₁_norm : ‖V₁‖ ≤ M := ((mem_admClosedBall_iff hb hT M q₀ q₁).1 hV₁).2.2.2
  have hV₂_norm : ‖V₂‖ ≤ M := ((mem_admClosedBall_iff hb hT M q₀ q₁).1 hV₂).2.2.2
  have hlam1 : 1 ≤ lam := (one_le_strictConvexityThreshold hb hT M β).trans hlam
  have hbreg_eq := tikhonovCost_bregman_inner_eq hb hT β lam γ hh_mem
  have hint := bregman_interior_lower_bound hb hT hβ0 hβ hM hlam hV₁_norm hV₂_norm hh_mem
  have htop := top_term_absorbed_by_gamma hb hT hβ0 hβ hlam hγ.1 (V₂ - V₁)
  have htri := restrict_triangle_norm_sq_le hb hT_ge hβ0 hβ hμ0 hlam1 (V₂ - V₁)
  dsimp only at htri
  have hbot := restrict_bottom_norm_sq_le hb hT hβ hμ0 hlam1 (V₂ - V₁)
  dsimp only at hbot
  have hK1 : strictConvexityConst b β μ ≤ carlemanConst β / 4 := by
    rw [strictConvexityConst_def]; exact min_le_left _ _
  have hcar_nn : 0 ≤ carlemanConst β / 4 := by
    have := (carlemanConst_pos hβ0 hβ).le; positivity
  have htri_mul := mul_le_mul_of_nonneg_left htri hcar_nn
  have hbot_mul := mul_le_mul_of_nonneg_left hbot hcar_nn
  have htri_K := mul_le_mul_of_nonneg_right hK1
    (mul_nonneg (Real.exp_pos (-2 * lam * (2 * β * b - μ))).le (sq_nonneg
      ‖WkpHilbert.restrictCLM (triangleOpens_le_rectOpens hβ0 hβ hμ0 hT_ge) 1
        (shCast(1, 4) (V₂ - V₁))‖))
  have hbot_K := mul_le_mul_of_nonneg_right hK1
    (mul_nonneg (Real.exp_pos (-2 * lam * (2 * β * b - μ))).le (sq_nonneg
      ‖WkpHilbert.restrictCLM (intervalOpens_le_right (c := 2 * β * b - μ) (by nlinarith)) 1
        (traceBottomH1CLM hb hT (shCast(2, 4) (V₂ - V₁)))‖))
  have hsum_top := (sub_le_sub (add_le_add (htri_K.trans htri_mul) (hbot_K.trans hbot_mul))
    htop).trans hint
  have hfinal := add_le_add hsum_top (le_refl (γ * ‖V₂ - V₁‖ ^ 2))
  rw [← hbreg_eq, ← mul_assoc, ← mul_assoc,
    show γ / 2 * ‖V₂ - V₁‖ ^ 2 = (γ * ‖V₂ - V₁‖ ^ 2) / 2 by ring, add_sub_half_add] at hfinal
  rwa [show γ / 2 * ‖V₂ - V₁‖ ^ 2 = (γ * ‖V₂ - V₁‖ ^ 2) / 2 by ring]

/-- Fréchet-derivative form of `strictConvexity_bregman_bound` (Theorem 4.2). -/
theorem strictConvexity_bregman_fderiv_bound {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT M β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    {V₁ V₂ : rectH(b, Ttilde, 4)}
    (hV₁ : V₁ ∈ admClosedBall hb hT M q₀ q₁)
    (hV₂ : V₂ ∈ admClosedBall hb hT M q₀ q₁) :
    strictConvexityConst b β μ * Real.exp (-2 * lam * (2 * β * b - μ)) *
        ‖WkpHilbert.restrictCLM (triangleOpens_le_rectOpens hβ0 hβ hμ0 hT_ge) 1
          (shCast(1, 4) (V₂ - V₁))‖ ^ 2 +
      strictConvexityConst b β μ * Real.exp (-2 * lam * (2 * β * b - μ)) *
        ‖WkpHilbert.restrictCLM (intervalOpens_le_right (c := 2 * β * b - μ) (by nlinarith)) 1
          (traceBottomH1CLM hb hT (shCast(2, 4) (V₂ - V₁)))‖ ^ 2 +
      (γ / 2) * ‖V₂ - V₁‖ ^ 2 ≤
      tikhonovCost hb hT β lam γ V₂ - tikhonovCost hb hT β lam γ V₁ -
        tikhonovFDeriv hb hT β lam γ V₁ (V₂ - V₁) := by
  have hh := sub_mem_h04Submodule_of_mem_admClosedBall hb hT hV₁ hV₂
  rw [← inner_tikhonovGrad_eq hb hT β lam γ V₁ hh]
  exact strictConvexity_bregman_bound hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hV₁ hV₂

/-- **Theorem 4.2 (``, Global strict convexity)**: quantified existence of the
threshold `λ₁(R, M, β) ≥ carlemanThreshold β` and positive constant `K(β, μ, b) > 0` for
global strict convexity of `tikhonovCost` on `\overline{B(M, q₀, q₁)}`. -/
theorem global_strict_convexity {b Ttilde β μ M : ℝ}
    (hb : 0 < b) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M) :
    let hT : 0 < Ttilde := by linarith
    ∃ lam1 ≥ carlemanThreshold β, ∃ K > (0 : ℝ),
      ∀ lam ≥ lam1, ∀ γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1,
        ∀ (q₀ q₁ : edgeLp(Ttilde)) {V₁ V₂ : rectH(b, Ttilde, 4)},
          V₁ ∈ admClosedBall hb hT M q₀ q₁ → V₂ ∈ admClosedBall hb hT M q₀ q₁ →
          K * Real.exp (-2 * lam * (2 * β * b - μ)) *
              ‖WkpHilbert.restrictCLM (triangleOpens_le_rectOpens hβ0 hβ hμ0 hT_ge) 1
                (shCast(1, 4) (V₂ - V₁))‖ ^ 2 +
            K * Real.exp (-2 * lam * (2 * β * b - μ)) *
              ‖WkpHilbert.restrictCLM (intervalOpens_le_right (c := 2 * β * b - μ)
                (by nlinarith)) 1 (traceBottomH1CLM hb hT (shCast(2, 4) (V₂ - V₁)))‖ ^ 2 +
            (γ / 2) * ‖V₂ - V₁‖ ^ 2 ≤
            tikhonovCost hb hT β lam γ V₂ - tikhonovCost hb hT β lam γ V₁ -
              tikhonovFDeriv hb hT β lam γ V₁ (V₂ - V₁) := by
  intro hT
  refine ⟨strictConvexityThreshold hb hT M β,
    carlemanThreshold_le_strictConvexityThreshold hb hT M β,
    strictConvexityConst b β μ, strictConvexityConst_pos hβ0 hβ hμ,
    fun lam hlam γ hγ q₀ q₁ V₁ V₂ hV₁ hV₂ ↦
      strictConvexity_bregman_fderiv_bound hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hV₁ hV₂⟩

end Papers.arxiv_2103_10431
