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
public import Papers.arxiv_2103_10431.TikhonovFunctional

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strict Convexity Setup: Thresholds, Constants, and Pointwise Bounds

This module sets up the explicit strict convexity threshold `strictConvexityThreshold`, the
positive strict-convexity constant `strictConvexityConst`, and the pointwise algebraic,
integrability, and Carleman-splitting lemmas used to prove Theorem 4.2 (``)
of `arXiv:2103.10431v1` under standard Lean axioms. See `StrictConvexityBregman` for the
proof of Theorem 4.2 and `StrictConvexity` for Theorem 4.3 (``).

## Main declarations

* `Papers.arxiv_2103_10431.strictConvexityThreshold`,
  `Papers.arxiv_2103_10431.strictConvexityConst`: explicit parameter threshold `λ₁(R, M, β)`
  and strict-convexity constant `K(b, β, μ)` for Theorem 4.2.
* `Papers.arxiv_2103_10431.h4EvalRect`, `Papers.arxiv_2103_10431.h4EvalBottomYRect`:
  zero-extended continuous evaluation representatives on `closure (rectOpens b Ttilde)`.
* `Papers.arxiv_2103_10431.bregman_interior_pointwise`,
  `Papers.arxiv_2103_10431.integral_h4EvalBottomYRect_sq_cw_le`: pointwise Bregman bound and
  bottom-trace Carleman integral bound.

## Source correspondence

* `ex_article.tex` (`arXiv:2103.10431v1`), Section 4.2:
  setup and auxiliary estimates for Theorem 4.2 (``, lines 847–875).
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

/-! ### Explicit strict convexity threshold and constant (Theorem 4.2) -/

/-- Monotone threshold `λ₁(R, M, β) ≥ carlemanThreshold β` for global strict convexity on
`\overline{B(M, q₀, q₁)}`. -/
def strictConvexityThreshold {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (M β : ℝ) : ℝ :=
  let C₂ := c2EmbedConst hb hT
  let M₀ := max M 0
  let C_S := (3 * C₂ + 4 * C₂ ^ 2 * M₀) * M₀
  let A₀ := 128 * C₂ ^ 2 * M₀ ^ 2 * (1 + 1 / (2 * β)) +
    16 * C_S * C₂ * (1 + 1 / (2 * β)) + 64 * C₂ ^ 2 * M₀ ^ 2 + 8 * C_S * C₂
  let topC := (carlemanConst β / 2) * (2 * (Ttilde⁻¹ + 1))
  let R_top := max (24 * topC / (β * Ttilde) ^ 4) (1 / (β * Ttilde))
  max (carlemanThreshold β) (max (Real.sqrt (4 * A₀ / carlemanConst β) + 1) R_top)

/-- Unfolded formula for `strictConvexityThreshold`. -/
theorem strictConvexityThreshold_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (M β : ℝ) :
    strictConvexityThreshold hb hT M β =
      let C₂ := c2EmbedConst hb hT
      let M₀ := max M 0
      let C_S := (3 * C₂ + 4 * C₂ ^ 2 * M₀) * M₀
      let A₀ := 128 * C₂ ^ 2 * M₀ ^ 2 * (1 + 1 / (2 * β)) +
        16 * C_S * C₂ * (1 + 1 / (2 * β)) + 64 * C₂ ^ 2 * M₀ ^ 2 + 8 * C_S * C₂
      let topC := (carlemanConst β / 2) * (2 * (Ttilde⁻¹ + 1))
      let R_top := max (24 * topC / (β * Ttilde) ^ 4) (1 / (β * Ttilde))
      max (carlemanThreshold β) (max (Real.sqrt (4 * A₀ / carlemanConst β) + 1) R_top) := by rfl

/-- `carlemanThreshold β ≤ strictConvexityThreshold hb hT M β`. -/
theorem carlemanThreshold_le_strictConvexityThreshold {b Ttilde : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (M β : ℝ) :
    carlemanThreshold β ≤ strictConvexityThreshold hb hT M β :=
  le_max_left _ _

/-- `1 ≤ strictConvexityThreshold hb hT M β`. -/
theorem one_le_strictConvexityThreshold {b Ttilde : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (M β : ℝ) :
    1 ≤ strictConvexityThreshold hb hT M β :=
  (one_le_carlemanThreshold β).trans (carlemanThreshold_le_strictConvexityThreshold hb hT M β)

/-- `2 * exp (-λ β Ttilde) < 1` for every `λ ≥ strictConvexityThreshold hb hT M β`. -/
theorem two_mul_exp_neg_lt_one_of_strictConvexityThreshold {b Ttilde M β lam : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ0 : 0 < β)
    (hlam : strictConvexityThreshold hb hT M β ≤ lam) :
    2 * Real.exp (-lam * β * Ttilde) < 1 := by
  have hinv : 1 / (β * Ttilde) ≤ lam :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlam
  have harg : 1 ≤ lam * β * Ttilde := by
    have h1 := (div_le_iff₀ (mul_pos hβ0 hT)).1 hinv
    linarith
  have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    exact hsum
  have hexp_ge : 2 < Real.exp (lam * β * Ttilde) :=
    lt_of_lt_of_le (by norm_num) (hexp1.trans (Real.exp_le_exp.2 harg))
  have heq : 2 * Real.exp (-lam * β * Ttilde) = 2 / Real.exp (lam * β * Ttilde) := by
    rw [show -lam * β * Ttilde = -(lam * β * Ttilde) by ring, Real.exp_neg, div_eq_mul_inv]
  rw [heq, div_lt_one (Real.exp_pos _)]
  exact hexp_ge

/-- Monotonicity of `strictConvexityThreshold` in the ball radius `M`. -/
theorem strictConvexityThreshold_mono_radius {b Ttilde M₁ M₂ β : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2) (hM : M₁ ≤ M₂) :
    strictConvexityThreshold hb hT M₁ β ≤ strictConvexityThreshold hb hT M₂ β := by
  have hC₂ : 0 ≤ c2EmbedConst hb hT := (c2EmbedConst_pos hb hT).le
  have hcar : 0 < carlemanConst β := carlemanConst_pos hβ0 hβ
  have hm0 : max M₁ 0 ≤ max M₂ 0 := max_le_max_right 0 hM
  have h1 : 0 ≤ max M₁ 0 := le_max_right _ _
  have hinv : 0 ≤ 1 + 1 / (2 * β) := by positivity
  rw [strictConvexityThreshold_def, strictConvexityThreshold_def]
  dsimp only
  refine max_le_max le_rfl (max_le_max ?_ le_rfl)
  gcongr

/-- Explicit positive strict-convexity constant `K(b, β, μ)` for Theorem 4.2. -/
def strictConvexityConst (b β μ : ℝ) : ℝ :=
  min (carlemanConst β / 4) (carlemanConst β / 4 * ((2 * β * b - μ)⁻¹ + 1)⁻¹)

/-- Unfolded formula for `strictConvexityConst`. -/
theorem strictConvexityConst_def (b β μ : ℝ) :
    strictConvexityConst b β μ =
      min (carlemanConst β / 4) (carlemanConst β / 4 * ((2 * β * b - μ)⁻¹ + 1)⁻¹) := by rfl

/-- Strict positivity of `strictConvexityConst` when `0 < β < 1 / 2` and `μ < 2 β b`. -/
theorem strictConvexityConst_pos {b β μ : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ : μ < 2 * β * b) : 0 < strictConvexityConst b β μ := by
  have hcar : 0 < carlemanConst β := carlemanConst_pos hβ0 hβ
  have hwidth : 0 < 2 * β * b - μ := by linarith
  rw [strictConvexityConst_def]
  exact lt_min (by positivity) (by positivity)

/-! ### Pointwise Bregman algebra and Carleman integrability helpers -/

private theorem scalar_bregman_algebra {C₂ M C_S P B h0 hy_b v1 v2y S Q : ℝ}
    (hM : 0 ≤ M) (hC₂ : 1 ≤ C₂) (hv1 : |v1| ≤ C₂ * M) (hv2y : |v2y| ≤ C₂ * M)
    (hS : |S| ≤ C_S) (hQ : |Q| ≤ 4 * (h0 ^ 2 + hy_b ^ 2))
    (hB_eq : B = 4 * v2y * h0 + 4 * hy_b * v1) :
    let D := 64 * C₂ ^ 2 * M ^ 2 + 8 * C_S * C₂
    (1 / 2 : ℝ) * P ^ 2 - (D * h0 ^ 2 + D * hy_b ^ 2) ≤ (P + B) ^ 2 + 2 * S * Q := by
  intro D
  have hC₂0 : 0 ≤ C₂ := by linarith
  have hC_S0 : 0 ≤ C_S := (abs_nonneg S).trans hS
  have hnn : 0 ≤ h0 ^ 2 + hy_b ^ 2 := by positivity
  have hB1 : |4 * v2y * h0| ≤ 4 * C₂ * M * |h0| := by
    rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have h1 := mul_le_mul_of_nonneg_right hv2y (abs_nonneg h0)
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)
    exact h2.trans_eq (by ring)
  have hB2 : |4 * hy_b * v1| ≤ 4 * C₂ * M * |hy_b| := by
    rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have h1 := mul_le_mul_of_nonneg_left hv1 (abs_nonneg hy_b)
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
  have hB_abs : |B| ≤ 4 * C₂ * M * (|h0| + |hy_b|) := by
    rw [hB_eq]; exact ((abs_add_le _ _).trans (add_le_add hB1 hB2)).trans_eq (by ring)
  have hB_sq1 := (sq_le_sq₀ (abs_nonneg B) (by positivity)).2 hB_abs
  rw [sq_abs] at hB_sq1
  have hadd_sq : (|h0| + |hy_b|) ^ 2 ≤ 2 * (h0 ^ 2 + hy_b ^ 2) := by
    nlinarith [sq_nonneg (|h0| - |hy_b|), sq_abs h0, sq_abs hy_b]
  have hB_sq : B ^ 2 ≤ 64 * C₂ ^ 2 * M ^ 2 * (h0 ^ 2 + hy_b ^ 2) :=
    calc B ^ 2 ≤ (4 * C₂ * M) ^ 2 * (|h0| + |hy_b|) ^ 2 := hB_sq1.trans_eq (by ring)
      _ ≤ (4 * C₂ * M) ^ 2 * (2 * (h0 ^ 2 + hy_b ^ 2)) :=
          mul_le_mul_of_nonneg_left hadd_sq (by positivity)
      _ ≤ 64 * C₂ ^ 2 * M ^ 2 * (h0 ^ 2 + hy_b ^ 2) := by
          have hcoef : 32 * C₂ ^ 2 * M ^ 2 ≤ 64 * C₂ ^ 2 * M ^ 2 := by
            have h32 : (32 : ℝ) ≤ 64 := by norm_num
            nlinarith [sq_nonneg (C₂ * M)]
          exact (mul_le_mul_of_nonneg_right hcoef hnn).trans_eq' (by ring)
  have h2SQ_abs : |2 * S * Q| ≤ 8 * C_S * (h0 ^ 2 + hy_b ^ 2) := by
    rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hS hQ (abs_nonneg _) hC_S0) (by norm_num)).trans_eq (by ring)
  have h2SQ_low : -(8 * C_S * (h0 ^ 2 + hy_b ^ 2)) ≤ 2 * S * Q := by
    linarith [(abs_le.1 h2SQ_abs).1]
  have h2SQ_c2 : -(8 * C_S * C₂ * (h0 ^ 2 + hy_b ^ 2)) ≤ 2 * S * Q := by
    nlinarith [mul_nonneg hC_S0 hnn]
  have hquad : (1 / 2 : ℝ) * P ^ 2 - B ^ 2 ≤ (P + B) ^ 2 := by
    nlinarith [sq_nonneg (P + 2 * B)]
  have hclear : (1 / 2 : ℝ) * P ^ 2 - (D * h0 ^ 2 + D * hy_b ^ 2) ≤
      (1 / 2 : ℝ) * P ^ 2 - B ^ 2 + (-(8 * C_S * C₂ * (h0 ^ 2 + hy_b ^ 2))) := by
    dsimp only [D]; linarith
  exact hclear.trans (add_le_add hquad h2SQ_c2)

private theorem integral_exp_neg_Ioo_le {c Ttilde : ℝ} (hc : 0 < c) (hT : 0 < Ttilde) :
    ∫ t in Ioo 0 Ttilde, Real.exp (-c * t) ≤ 1 / c := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-c * t)) := by fun_prop
  have hderiv : ∀ t ∈ uIcc 0 Ttilde, HasDerivAt (fun s : ℝ ↦ -Real.exp (-c * s) / c)
      (Real.exp (-c * t)) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_id t).const_mul (-c)).exp
    have h2 := (h1.neg).div_const c
    refine h2.congr_deriv ?_
    have hcne : c ≠ 0 := hc.ne'
    dsimp only [id_eq]; field_simp
  have hint :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 Ttilde)
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hT.le, hint]
  have heT : 0 ≤ Real.exp (-c * Ttilde) := (Real.exp_pos _).le
  have hsub : -Real.exp (-c * Ttilde) / c - -Real.exp (-c * 0) / c =
      (1 - Real.exp (-c * Ttilde)) / c := by
    simp [sub_eq_add_neg]; ring
  rw [hsub]
  exact div_le_div_of_nonneg_right (by linarith) hc.le

/-- Extension of `h4EvalCLM hb hT h` by `0` outside `closure (rectOpens b Ttilde)`. -/
def h4EvalRect {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) (x : Plane2) : ℝ :=
  if hx : x ∈ rectCl(b, Ttilde) then h4EvalCLM hb hT h ⟨x, hx⟩ else 0

/-- Evaluation of `h4EvalRect` at `x ∈ closure (rectOpens b Ttilde)`. -/
theorem h4EvalRect_of_mem {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) {x : Plane2} (hx : x ∈ rectCl(b, Ttilde)) :
    h4EvalRect hb hT h x = h4EvalCLM hb hT h ⟨x, hx⟩ := by
  simp only [h4EvalRect, hx, ↓reduceDIte]

/-- Extension of `h4EvalYCLM hb hT h ∘ bottomClosurePt` by `0` outside
`closure (rectOpens b Ttilde)`. -/
def h4EvalBottomYRect {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) (x : Plane2) : ℝ :=
  if hx : x ∈ rectCl(b, Ttilde) then
    h4EvalYCLM hb hT h (bottomClosurePt hb hT ⟨x, hx⟩)
  else 0

/-- Evaluation of `h4EvalBottomYRect` at `x ∈ closure (rectOpens b Ttilde)`. -/
theorem h4EvalBottomYRect_of_mem {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) {x : Plane2} (hx : x ∈ rectCl(b, Ttilde)) :
    h4EvalBottomYRect hb hT h x = h4EvalYCLM hb hT h (bottomClosurePt hb hT ⟨x, hx⟩) := by
  simp only [h4EvalBottomYRect, hx, ↓reduceDIte]

/-- Continuity of `h4EvalRect hb hT h` on `closure (rectOpens b Ttilde)`. -/
theorem continuousOn_h4EvalRect {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) : ContinuousOn (h4EvalRect hb hT h) rectCl(b, Ttilde) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert TauCeti.HolderSpace.continuous (h4EvalCLM hb hT h) using 1
  ext z; simp only [Set.domRestrict_apply, h4EvalRect, z.2, ↓reduceDIte]

/-- Continuity of `h4EvalBottomYRect hb hT h` on `closure (rectOpens b Ttilde)`. -/
theorem continuousOn_h4EvalBottomYRect {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) : ContinuousOn (h4EvalBottomYRect hb hT h) rectCl(b, Ttilde) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert (TauCeti.HolderSpace.continuous (h4EvalYCLM hb hT h)).comp
    (continuous_bottomClosurePt hb hT) using 1
  ext z; simp only [Set.domRestrict_apply, h4EvalBottomYRect, z.2, ↓reduceDIte]; rfl

/-- Integrability of `g ^ 2 * carlemanWeight β lam` on `rectOpens b Ttilde` for `g` continuous
on the closure. -/
theorem integrableOn_sq_mul_cw_of_cont (b Ttilde β lam : ℝ) {g : Plane2 → ℝ}
    (hg : ContinuousOn g rectCl(b, Ttilde)) :
    IntegrableOn (fun x ↦ g x ^ 2 * carlemanWeight β lam x) (rectOpens b Ttilde) volume :=
  (((hg.pow 2).mul (contDiff_carlemanWeight β lam).continuous.continuousOn).integrableOn_compact
    (isCompact_closure_rectOpens b Ttilde)).mono_set subset_closure

private theorem integrableOn_lp_cw {b Ttilde : ℝ} (β lam : ℝ)
    (f : Lp ℝ 2 ((volume : Measure Plane2).restrict (rectOpens b Ttilde))) :
    IntegrableOn (fun x ↦ (f x) ^ 2 * carlemanWeight β lam x) (rectOpens b Ttilde) volume := by
  obtain ⟨M, hM⟩ := (isCompact_closure_rectOpens b Ttilde).exists_bound_of_continuousOn
    (contDiff_carlemanWeight β lam).continuous.continuousOn
  have hw_b : ∀ᵐ x ∂(volume : Measure Plane2).restrict (rectOpens b Ttilde),
      ‖carlemanWeight β lam x‖ ≤ max M 0 :=
    (ae_restrict_iff' (rectOpens b Ttilde).isOpen.measurableSet).2
      (Eventually.of_forall fun x hx ↦ (hM x (subset_closure hx)).trans (le_max_left _ _))
  exact ((Lp.memLp f).integrable_sq.bdd_mul
    (contDiff_carlemanWeight β lam).continuous.aestronglyMeasurable hw_b).congr
    (Eventually.of_forall fun x ↦ mul_comm _ _)

private theorem integrableOn_lp_botExp {b : ℝ} (lam : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 b))) :
    IntegrableOn (fun y ↦ (f y) ^ 2 * Real.exp (-2 * lam * y)) (Ioo 0 b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 b)
    (by fun_prop : Continuous (fun y : ℝ ↦ Real.exp (-2 * lam * y))).continuousOn
  have hw_b : ∀ᵐ y ∂volume.restrict (Ioo 0 b), ‖Real.exp (-2 * lam * y)‖ ≤ max M 0 :=
    (ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun y hy ↦ (hM y (Ioo_subset_Icc_self hy)).trans (le_max_left _ _))
  exact ((Lp.memLp f).integrable_sq.bdd_mul
    (by fun_prop : Continuous (fun y : ℝ ↦ Real.exp (-2 * lam * y))).aestronglyMeasurable
    hw_b).congr (Eventually.of_forall fun x ↦ mul_comm _ _)

/-- Almost-everywhere agreement of `h4EvalRect hb hT h` with `WkpHilbert.valueCLM` on
`rectOpens b Ttilde`. -/
theorem h4EvalRect_ae_eq {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) :
    (h4EvalRect hb hT h : Plane2 → ℝ) =ᵐ[(volume : Measure Plane2).restrict (rectOpens b Ttilde)]
      shVal(rectOpens b Ttilde, 2) (shCast(2, 4) h) := by
  filter_upwards [rectHolderEmbedCLM_restrict_ae hb hT (shCast(2, 4) h),
    ae_restrict_mem (rectOpens b Ttilde).isOpen.measurableSet] with x hx_eq hxR
  have hz : x ∈ rectCl(b, Ttilde) := subset_closure hxR
  simp only [h4EvalRect, hz, ↓reduceDIte, ← hx_eq hxR, h4EvalCLM_def,
    ContinuousLinearMap.comp_apply]

private theorem h4EvalBottomYRect_planePt {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) {y t : ℝ} (hy : y ∈ Ioo 0 b) (ht : t ∈ Ioo 0 Ttilde) :
    h4EvalBottomYRect hb hT h (planePt y t) =
      h4EvalYCLM hb hT h ⟨planePt y 0,
        planePt_mem_closure_rectOpens hb hT (Ioo_subset_Icc_self hy) ⟨le_rfl, hT.le⟩⟩ := by
  have hx := subset_closure (planePt_mem_rectOpens.2 ⟨hy, ht⟩)
  simp only [h4EvalBottomYRect, hx, ↓reduceDIte]
  congr 1; apply Subtype.ext; simp only [coe_bottomClosurePt, ofLp_planePt_fst]

/-- Pointwise interior lower bound relating `h4PrincipalPart` and the Bregman differential
integrand on `rectOpens b Ttilde`. -/
theorem bregman_interior_pointwise {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {M : ℝ} (hM : 0 ≤ M) {V₁ V₂ : rectH(b, Ttilde, 4)}
    (hV₁ : ‖V₁‖ ≤ M) (hV₂ : ‖V₂‖ ≤ M) {x : Plane2} (hx : x ∈ rectSet(b, Ttilde)) :
    let h := V₂ - V₁
    let C₂ := c2EmbedConst hb hT
    let C_S := (3 * C₂ + 4 * C₂ ^ 2 * M) * M
    let z : rectCl(b, Ttilde) := ⟨x, subset_closure hx⟩
    let botz := bottomClosurePt hb hT z
    (1 / 2 : ℝ) * (h4PrincipalPart hb hT h x) ^ 2 -
        ((64 * C₂ ^ 2 * M ^ 2 + 8 * C_S * C₂) * h4EvalCLM hb hT h z ^ 2 +
          (64 * C₂ ^ 2 * M ^ 2 + 8 * C_S * C₂) * h4EvalYCLM hb hT h botz ^ 2) ≤
      (linearizedDiffOp hb hT V₁ h x + quadRemainderOp hb hT h x) ^ 2 +
        2 * nonlinearDiffOp hb hT V₁ x * quadRemainderOp hb hT h x := by
  intro h C₂ C_S z botz
  have hC₂_pos : 0 ≤ C₂ := (c2EmbedConst_pos hb hT).le
  have hC₂_ge1 : 1 ≤ C₂ := one_le_c2EmbedConst hb hT
  have hz_mem : x ∈ rectCl(b, Ttilde) := subset_closure hx
  set hy_b := h4EvalYCLM hb hT h botz
  set h0 := h4EvalCLM hb hT h z
  set v1 := h4EvalCLM hb hT V₁ z
  set v1y := h4EvalYCLM hb hT V₁ botz
  set v2y := h4EvalYCLM hb hT V₂ botz
  set B := 4 * v2y * h0 + 4 * hy_b * v1
  have hv1_le : |v1| ≤ C₂ * M :=
    (abs_h4Eval_le_c2EmbedConst hb hT V₁ z).1.trans (mul_le_mul_of_nonneg_left hV₁ hC₂_pos)
  have hv2y_le : |v2y| ≤ C₂ * M :=
    (abs_h4Eval_le_c2EmbedConst hb hT V₂ botz).2.1.trans (mul_le_mul_of_nonneg_left hV₂ hC₂_pos)
  have hsuby : hy_b = v2y - v1y := by
    change h4EvalYCLM hb hT (V₂ - V₁) botz = _
    rw [map_sub, TauCeti.HolderSpace.sub_apply]
  have hB_sum : 4 * v1y * h0 + 4 * hy_b * v1 + 4 * hy_b * h0 = B := by
    dsimp only [B]; rw [hsuby]; ring
  have hsum : linearizedDiffOp hb hT V₁ h x + quadRemainderOp hb hT h x =
      h4PrincipalPart hb hT h x + B := by
    rw [linearizedDiffOp_of_mem hb hT V₁ h hz_mem, linearizedDiffOpOnClosure_def,
      quadRemainderOp_of_mem hb hT h hz_mem, quadRemainderOpOnClosure_def,
      h4PrincipalPart_of_mem_closure hb hT h hz_mem]
    change (h4EvalYYCLM hb hT h z - 2 * h4EvalYTCLM hb hT h z + 4 * v1y * h0 + 4 * hy_b * v1) +
        4 * hy_b * h0 = (h4EvalYYCLM hb hT h z - 2 * h4EvalYTCLM hb hT h z) + B
    linarith [hB_sum]
  have hS_le : |nonlinearDiffOp hb hT V₁ x| ≤ C_S := abs_nonlinearDiffOp_le_of_norm_le hb hT hV₁ x
  have hQ_le : |quadRemainderOp hb hT h x| ≤ 4 * (h0 ^ 2 + hy_b ^ 2) := by
    rw [quadRemainderOp_of_mem hb hT h hz_mem, quadRemainderOpOnClosure_def]
    change |4 * hy_b * h0| ≤ 4 * (h0 ^ 2 + hy_b ^ 2)
    have h2 : |hy_b * h0| ≤ (hy_b ^ 2 + h0 ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|hy_b| - |h0|), sq_abs hy_b, sq_abs h0]
    have h4 : |4 * hy_b * h0| = 4 * |hy_b * h0| := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have hnn : 0 ≤ h0 ^ 2 + hy_b ^ 2 := by positivity
    linarith
  rw [hsum]
  exact scalar_bregman_algebra (v2y := v2y) hM hC₂_ge1 hv1_le hv2y_le hS_le hQ_le rfl

/-- Carleman-weighted interior `L²` bound on `h4EvalBottomYRect` in terms of the bottom trace
of `∂_y h`. -/
theorem integral_h4EvalBottomYRect_sq_cw_le {b Ttilde β lam : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ0 : 0 < β) (hlam : 0 < lam)
    (h : rectH(b, Ttilde, 4)) :
    ∫ x in rectSet(b, Ttilde), h4EvalBottomYRect hb hT h x ^ 2 * carlemanWeight β lam x ≤
      (1 / (2 * lam * β)) * ∫ y in Ioo 0 b,
        (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 (shCast(2, 4) h)) y) ^ 2 *
          Real.exp (-2 * lam * y) := by
  let u := shCast(2, 4) h
  let py_h := WkpHilbert.castOrderLECLM (by decide : 2 ≤ 3)
    (partialYCLM (rectOpens b Ttilde) 3 h)
  have hpy_eq : partialYCLM (rectOpens b Ttilde) 1 u =
      WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) py_h := by
    have h1 := (castOrderLECLM_lineDerivCLM (by decide : 1 ≤ 3) eY h).symm
    have h2 : WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3)
        (partialYCLM (rectOpens b Ttilde) 3 h) =
        WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) py_h :=
      (DFunLike.congr_fun (WkpHilbert.castOrderLECLM_trans (Ω := rectOpens b Ttilde)
        (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)) _).symm
    simpa [partialYCLM_def, u] using h1.trans h2
  have hpy_bot_ae : (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 b)] fun y ↦
        if hy : y ∈ Icc 0 b then
          h4EvalYCLM hb hT h
            ⟨planePt y 0, planePt_mem_closure_rectOpens hb hT hy ⟨le_rfl, hT.le⟩⟩
        else 0 := by
    rw [hpy_eq]
    filter_upwards [traceBottomCLM_eq_rectHolderEmbedCLM_ae hb hT py_h] with y hy
    rw [hy]; split_ifs with hyIcc
    · rw [h4EvalYCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    · rfl
  let g (y : ℝ) : ℝ := if hy : y ∈ Icc 0 b then
    h4EvalYCLM hb hT h
      ⟨planePt y 0, planePt_mem_closure_rectOpens hb hT hy ⟨le_rfl, hT.le⟩⟩ else 0
  have hbot_eq : ∫ y in Ioo 0 b,
      (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 *
        Real.exp (-2 * lam * y) =
      ∫ y in Ioo 0 b, g y ^ 2 * Real.exp (-2 * lam * y) :=
    integral_congr_ae (hpy_bot_ae.mono fun y hy ↦ by dsimp only [g]; rw [hy])
  have hi_tot : IntegrableOn
      (fun x ↦ h4EvalBottomYRect hb hT h x ^ 2 * carlemanWeight β lam x)
      (rectOpens b Ttilde) volume :=
    integrableOn_sq_mul_cw_of_cont b Ttilde β lam (continuousOn_h4EvalBottomYRect hb hT h)
  rw [integral_rectOpens_eq_iterated_yt hi_tot, hbot_eq]
  have hi_g_Icc : ContinuousOn g (Icc 0 b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Icc 0 b).domRestrict g = fun y : Icc 0 b ↦ h4EvalYCLM hb hT h
        ⟨planePt y.1 0, planePt_mem_closure_rectOpens hb hT y.2 ⟨le_rfl, hT.le⟩⟩ := by
      ext y; simp only [Set.domRestrict_apply, g, y.2, ↓reduceDIte]
    rw [heq]
    exact (TauCeti.HolderSpace.continuous (h4EvalYCLM hb hT h)).comp
      (((contDiff_planePt_left 0).continuous.comp continuous_subtype_val).subtype_mk _)
  have hi_g : IntegrableOn (fun y ↦ g y ^ 2 * Real.exp (-2 * lam * y)) (Ioo 0 b) volume :=
    (((hi_g_Icc.pow 2).mul (by fun_prop : ContinuousOn (fun y ↦ Real.exp (-2 * lam * y))
      (Icc 0 b))).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hi_yt : IntegrableOn
      (fun y ↦ ∫ t in Ioo 0 Ttilde,
        h4EvalBottomYRect hb hT h (planePt y t) ^ 2 * carlemanWeight β lam (planePt y t))
      (Ioo 0 b) volume := by
    have hp := integrableOn_rectOpens_iff.1 hi_tot
    rw [Measure.volume_eq_prod ℝ ℝ, IntegrableOn, ← Measure.prod_restrict] at hp
    exact hp.integral_prod_left
  have hc_pos : 0 < 2 * lam * β := by positivity
  have ht_int := integral_exp_neg_Ioo_le hc_pos hT
  have hslice (y : ℝ) (hy : y ∈ Ioo 0 b) :
      (∫ t in Ioo 0 Ttilde,
        h4EvalBottomYRect hb hT h (planePt y t) ^ 2 * carlemanWeight β lam (planePt y t)) ≤
      (1 / (2 * lam * β)) * (g y ^ 2 * Real.exp (-2 * lam * y)) := by
    have hfun : ∀ t ∈ Ioo 0 Ttilde,
        h4EvalBottomYRect hb hT h (planePt y t) ^ 2 * carlemanWeight β lam (planePt y t) =
        (g y ^ 2 * Real.exp (-2 * lam * y)) * Real.exp (-(2 * lam * β) * t) := fun t ht ↦ by
      rw [h4EvalBottomYRect_planePt hb hT h hy ht, carlemanWeight_planePt]
      have hyIcc := Ioo_subset_Icc_self hy
      simp only [g, hyIcc, ↓reduceDIte]
      rw [show -2 * lam * (y + β * t) = -2 * lam * y + -(2 * lam * β) * t by ring, Real.exp_add]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hfun, integral_const_mul,
      mul_comm (1 / (2 * lam * β))]
    exact mul_le_mul_of_nonneg_left ht_int (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  exact (setIntegral_mono_on hi_yt (hi_g.const_mul _) measurableSet_Ioo hslice).trans_eq
    (integral_const_mul _ _)

/-- Quantitative `λ`-threshold bounds absorbing the lower-order Bregman constant `D` into the
Carleman bulk and bottom terms. -/
theorem scalar_d_lam_bounds {C₂ M β C_car lam : ℝ}
    (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M) (hβ0 : 0 < β) (hcar0 : 0 < C_car) (hlam1 : 1 ≤ lam)
    (hlam_rt : Real.sqrt (4 * (128 * C₂ ^ 2 * M ^ 2 * (1 + 1 / (2 * β)) +
      16 * ((3 * C₂ + 4 * C₂ ^ 2 * M) * M) * C₂ * (1 + 1 / (2 * β)) +
      64 * C₂ ^ 2 * M ^ 2 + 8 * ((3 * C₂ + 4 * C₂ ^ 2 * M) * M) * C₂) / C_car) + 1 ≤ lam) :
    let C_S := (3 * C₂ + 4 * C₂ ^ 2 * M) * M
    let D := 64 * C₂ ^ 2 * M ^ 2 + 8 * C_S * C₂
    D ≤ (C_car / 4) * lam ^ 3 ∧ D * (1 / (2 * lam * β)) ≤ (C_car / 4) * lam := by
  intro C_S D
  set A₀ := 128 * C₂ ^ 2 * M ^ 2 * (1 + 1 / (2 * β)) +
    16 * C_S * C₂ * (1 + 1 / (2 * β)) + 64 * C₂ ^ 2 * M ^ 2 + 8 * C_S * C₂
  have hC_S0 : 0 ≤ C_S := by positivity
  have hA₀_nn : 0 ≤ A₀ := by positivity
  have hlam0 : 0 < lam := by linarith
  have hlam_sq : 4 * A₀ / C_car ≤ lam ^ 2 := by
    have hsq1 : Real.sqrt (4 * A₀ / C_car) ≤ lam := by linarith
    have hsq2 := (sq_le_sq₀ (Real.sqrt_nonneg _) hlam0.le).2 hsq1
    rwa [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hA₀_nn) hcar0.le)] at hsq2
  have hD_le_lam : D ≤ (C_car / 4) * lam ^ 3 := by
    have h1 : D ≤ (C_car / 4) * lam ^ 2 := by
      have hrem_nn : 0 ≤ 128 * C₂ ^ 2 * M ^ 2 * (1 + 1 / (2 * β)) +
          16 * C_S * C₂ * (1 + 1 / (2 * β)) := by positivity
      have hsub : D ≤ (C_car / 4) * (4 * A₀ / C_car) := by
        have hcne : C_car ≠ 0 := hcar0.ne'
        calc D ≤ (128 * C₂ ^ 2 * M ^ 2 * (1 + 1 / (2 * β)) +
              16 * C_S * C₂ * (1 + 1 / (2 * β))) + D := le_add_of_nonneg_left hrem_nn
          _ = (C_car / 4) * (4 * A₀ / C_car) := by
              dsimp only [A₀, D]; field_simp [hcne]; ring
      exact hsub.trans (mul_le_mul_of_nonneg_left hlam_sq (by positivity))
    have hlam23 : lam ^ 2 ≤ lam ^ 3 := by nlinarith [sq_nonneg lam]
    exact h1.trans (mul_le_mul_of_nonneg_left hlam23 (by positivity))
  have hD_bot : D * (1 / (2 * lam * β)) ≤ (C_car / 4) * lam := by
    have hdiv1 : 32 * C₂ ^ 2 * M ^ 2 / β ≤ 128 * C₂ ^ 2 * M ^ 2 * (1 / (2 * β)) := by
      have : 32 * C₂ ^ 2 * M ^ 2 / β = 64 * C₂ ^ 2 * M ^ 2 * (1 / (2 * β)) := by
        field_simp [hβ0.ne']; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (C₂ * M)]) (by positivity)
    have hdiv2 : 4 * C_S * C₂ / β ≤ 16 * C_S * C₂ * (1 / (2 * β)) := by
      have : 4 * C_S * C₂ / β = 8 * C_S * C₂ * (1 / (2 * β)) := by
        field_simp [hβ0.ne']; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hC_S0 hC₂]) (by positivity)
    have h2 : D / (2 * β) ≤ A₀ := by
      have hcalc : D / (2 * β) = 32 * C₂ ^ 2 * M ^ 2 / β + 4 * C_S * C₂ / β := by
        dsimp only [D]; field_simp [hβ0.ne']; ring
      have hrhs : A₀ = 128 * C₂ ^ 2 * M ^ 2 * (1 / (2 * β)) + 16 * C_S * C₂ * (1 / (2 * β)) +
          (128 * C₂ ^ 2 * M ^ 2 + 16 * C_S * C₂ + 64 * C₂ ^ 2 * M ^ 2 + 8 * C_S * C₂) := by
        dsimp only [A₀]; ring
      linarith [show 0 ≤ 128 * C₂ ^ 2 * M ^ 2 + 16 * C_S * C₂ +
        64 * C₂ ^ 2 * M ^ 2 + 8 * C_S * C₂ by positivity]
    have h3 : D / (2 * β) ≤ (C_car / 4) * lam ^ 2 :=
      h2.trans <| (by field_simp [hcar0.ne'] : A₀ = (C_car / 4) * (4 * A₀ / C_car)).symm ▸
        mul_le_mul_of_nonneg_left hlam_sq (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * β by positivity)
    have h4' : 2 * β * (D / (2 * β)) = D := by field_simp [hβ0.ne']
    have h1 : D ≤ (C_car * β / 2) * lam ^ 2 := by
      linarith [show 2 * β * ((C_car / 4) * lam ^ 2) = (C_car * β / 2) * lam ^ 2 by ring]
    calc D * (1 / (2 * lam * β)) ≤ ((C_car * β / 2) * lam ^ 2) * (1 / (2 * lam * β)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (C_car / 4) * lam := by field_simp [hlam0.ne', hβ0.ne']; norm_num
  exact ⟨hD_le_lam, hD_bot⟩

/-- Scalar combination step producing the quarter-Carleman Bregman lower bound. -/
theorem bregman_scalar_combine {c lam eTop I_ry I_rt I_u I_by I_bu I_top I_P D I_bot : ℝ}
    (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hry : 0 ≤ I_ry) (hrt : 0 ≤ I_rt) (hbu : 0 ≤ I_bu)
    (hcar : (1 / 2 : ℝ) * (c * (lam * I_ry + lam * I_rt + lam ^ 3 * I_u) +
        c * (lam * I_by + lam ^ 3 * I_bu) - c * eTop * I_top) ≤ (1 / 2 : ℝ) * I_P)
    (hbulk : D * I_u ≤ (c / 4) * (lam ^ 3 * I_u))
    (hbot : D * I_bot ≤ (c / 4) * (lam * I_by)) :
    (c / 4) * (lam * I_ry + lam * I_rt + lam ^ 3 * I_u) +
      (c / 4) * (lam * I_by + lam ^ 3 * I_bu) - (c / 2) * eTop * I_top ≤
      (1 / 2 : ℝ) * I_P - (D * I_u + D * I_bot) := by
  have h1 : 0 ≤ (c / 4) * (lam * I_ry) := by positivity
  have h2 : 0 ≤ (c / 4) * (lam * I_rt) := by positivity
  have h3 : 0 ≤ (c / 4) * (lam ^ 3 * I_bu) := by positivity
  linarith

/-- Linearity identity for weighted integral differences `a ∫ f - (b ∫ g + c ∫ k)`. -/
theorem integral_sub_add_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f g k : α → ℝ} {a b c : ℝ}
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ) (hk : IntegrableOn k s μ) :
    a * (∫ x in s, f x ∂μ) - (b * (∫ x in s, g x ∂μ) + c * (∫ x in s, k x ∂μ)) =
      ∫ x in s, (a * f x - (b * g x + c * k x)) ∂μ := by
  have h1 := integral_const_mul (μ := μ.restrict s) a f
  have h2 := integral_const_mul (μ := μ.restrict s) b g
  have h3 := integral_const_mul (μ := μ.restrict s) c k
  have h23 : IntegrableOn (fun x ↦ b * g x + c * k x) s μ :=
    (hg.const_mul b).add (hk.const_mul c)
  have hadd : (∫ x in s, (b * g x + c * k x) ∂μ) =
      b * (∫ x in s, g x ∂μ) + c * (∫ x in s, k x ∂μ) := by
    rw [integral_add (hg.const_mul b) (hk.const_mul c), h2, h3]
  have hsub := integral_sub (hf.const_mul a) h23
  change (∫ x in s, a * f x - (b * g x + c * k x) ∂μ) =
    (∫ x in s, a * f x ∂μ) - ∫ x in s, (b * g x + c * k x) ∂μ at hsub
  rw [h1, hadd] at hsub
  exact hsub.symm

/-- Expansion of the weighted Carleman bulk integral into `∂_y`, `∂_t`, and `0`-order terms. -/
theorem carleman_bulk_split {b Ttilde : ℝ} (β lam : ℝ) (u : rectH(b, Ttilde, 2)) :
    ∫ x in rectSet(b, Ttilde),
        (lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
            (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) +
          lam ^ 3 * (shVal(rectOpens b Ttilde, 2) u x) ^ 2) * carlemanWeight β lam x =
      lam * (∫ x in rectSet(b, Ttilde),
          (shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 *
            carlemanWeight β lam x) +
        lam * (∫ x in rectSet(b, Ttilde),
          (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2 *
            carlemanWeight β lam x) +
        lam ^ 3 * (∫ x in rectSet(b, Ttilde),
          (shVal(rectOpens b Ttilde, 2) u x) ^ 2 * carlemanWeight β lam x) := by
  have hi_ry := integrableOn_lp_cw β lam
    (shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u))
  have hi_rt := integrableOn_lp_cw β lam
    (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u))
  have hi_ru := integrableOn_lp_cw β lam (shVal(rectOpens b Ttilde, 2) u)
  have h12 : IntegrableOn (fun x ↦
      lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 *
        carlemanWeight β lam x) +
      lam * ((shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2 *
        carlemanWeight β lam x)) (rectOpens b Ttilde) volume :=
    (hi_ry.const_mul lam).add (hi_rt.const_mul lam)
  symm
  rw [← integral_const_mul lam, ← integral_const_mul lam, ← integral_const_mul (lam ^ 3),
    ← integral_add (hi_ry.const_mul lam) (hi_rt.const_mul lam),
    ← integral_add h12 (hi_ru.const_mul (lam ^ 3))]
  exact setIntegral_congr_fun (rectOpens b Ttilde).isOpen.measurableSet fun _ _ ↦ by ring

/-- Expansion of the exponentially weighted Carleman bottom trace integral into `∂_y` and
`0`-order terms. -/
theorem carleman_bottom_split {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (lam : ℝ)
    (u : rectH(b, Ttilde, 2)) :
    ∫ y in Ioo 0 b,
        (lam * (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
          lam ^ 3 * (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2) * Real.exp (-2 * lam * y) =
      lam * (∫ y in Ioo 0 b,
          (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 *
            Real.exp (-2 * lam * y)) +
        lam ^ 3 * (∫ y in Ioo 0 b,
          (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2 * Real.exp (-2 * lam * y)) := by
  have hi_by :=
    integrableOn_lp_botExp lam (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u))
  have hi_bu := integrableOn_lp_botExp lam (traceBottomCLM hb hT (shCast(1, 2) u))
  symm
  rw [← integral_const_mul lam, ← integral_const_mul (lam ^ 3),
    ← integral_add (hi_by.const_mul lam) (hi_bu.const_mul (lam ^ 3))]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

end Papers.arxiv_2103_10431
