module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henderson, "Slow and fast
   minimal speed traveling waves of the FKPP equation with chemotaxis", arXiv:2102.06065,
   https://arxiv.org/abs/2102.06065, DOI: https://doi.org/10.1016/j.matpur.2022.09.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06065.FKPPAsymptotics
public import Papers.arxiv_2102_06065.SlabBounds

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2102_06065.LinearODE

/-!
# Uniform Exponential Decay on the Finite Slab (`l:exponential_decay`)

This module proves Lemma `l:exponential_decay` of `arXiv:2102.06065`: in the small-advection
regime `|χ| (1 + σ⁻¹) ≤ δ_θ` and `a > 1 / δ_θ`, every `τ = 1` finite-slab solution `(c, u)` with
`θ ∈ (0, 1 / 4)` satisfies the uniform exponential right-tail bound `u(x) ≤ θ exp (-μ x)` on
`[0, a]`.

## Main declarations

- `slab_exponential_decay_at`: uniform right-tail exponential decay at the explicit rate
  `fkppDecayRate`.
- `slab_exponential_decay`: existential form `∃ μ > 0, ...` matching `l:exponential_decay`.

## Source correspondence

- `negative_chemo.tex`: `\label{l:exponential_decay}`
  (`slab_exponential_decay`, `slab_exponential_decay_at`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Filter MeasureTheory Metric Real Set Topology

private lemma small_param_slab_bounds {K : ℝ → ℝ} {χ σ a θ c δ : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hδ : δ ≤ 1 / 16)
    (hθ : θ ∈ Ioo (0 : ℝ) (1 / 4)) (hsm : |χ| * (1 + σ⁻¹) ≤ δ) (ha : Real.log (1 / θ) < a)
    (hsol : IsSlabSolution K χ σ a 1 θ c u) :
    χ < 1 / 2 ∧ χ / σ < 1 / 2 ∧ θ < monThreshold χ σ ∧
    (∀ x ∈ Icc (-a) a, |u x| ≤ 2) ∧ (∀ x, |slabAdvection K χ σ a u x| ≤ δ) ∧
    (∀ x, |slabAdvectionDeriv K χ σ a u x| ≤ 2 * δ) ∧ c ≤ 2 + 2 * δ := by
  have hχ_bd : |χ| ≤ δ :=
    (le_mul_of_one_le_right (abs_nonneg _) (by linarith [inv_pos.mpr hσ])).trans hsm
  have hχσ_bd : |χ| / σ ≤ δ := by
    rw [div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans hsm
  have hχ_lt : χ < 1 / 2 := (le_abs_self χ).trans_lt (by linarith)
  have hχσ_lt : χ / σ < 1 / 2 :=
    (div_le_div_of_nonneg_right (le_abs_self χ) hσ.le).trans_lt (by linarith)
  have hmon : (1 / 4 : ℝ) < monThreshold χ σ := by
    rw [monThreshold_def]; split_ifs with hχ
    · have h1 : -(χ / (2 * σ)) ≤ 1 / 32 := by
        rw [← neg_div, ← abs_of_nonpos hχ]; linarith [show |χ| / (2 * σ) = (|χ| / σ) / 2 by ring]
      have hpos : 0 < 1 - χ / (2 * σ) := by
        linarith [div_nonpos_of_nonpos_of_nonneg hχ (by positivity : (0 : ℝ) ≤ 2 * σ)]
      exact lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 2⁻¹)
        ((inv_le_inv₀ two_pos hpos).mpr (by linarith))
    · push Not at hχ
      have hχσ : χ / σ ≤ 1 / 16 := (by rwa [abs_of_pos hχ] at hχσ_bd : χ / σ ≤ δ).trans hδ
      have hden : (1 - χ / σ) ^ 2 ≤ 1 := by have := div_pos hχ hσ; nlinarith
      rw [lt_div_iff₀ (sq_pos_of_pos (by linarith))]
      linarith [show 2 * χ / σ = 2 * (χ / σ) by ring]
  have hθ_mon : θ < monThreshold χ σ := hθ.2.trans hmon
  have hMu : max 1 (1 - χ / σ)⁻¹ ≤ 2 :=
    max_le (by norm_num) ((inv_le_comm₀ (by linarith) two_pos).mpr (by linarith))
  have hv := slab_advection_bounds hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hsol
  have hspd := slab_speed_upper_bound hK hσ hχ_lt hχσ_lt ⟨zero_le_one, le_rfl⟩ hθ.1 hθ_mon ha hsol
  refine ⟨hχ_lt, hχσ_lt, hθ_mon, fun x hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · rw [abs_of_nonneg (hsol.nonneg hx)]
    exact (slab_upper_bound hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hsol x hx).trans hMu
  · have := hv.1 x; have := mul_le_mul_of_nonneg_left hMu (by positivity : 0 ≤ |χ| / 2); linarith
  · have := hv.2 x
    have := mul_le_mul_of_nonneg_left hMu (div_nonneg (abs_nonneg χ) hσ.le); linarith
  · have h1 := hspd.1.trans hspd.2; simp only [one_mul] at h1; linarith [abs_nonneg χ]

private lemma slab_uniform_c2_lip {K : ℝ → ℝ} {χ σ a θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (ha1 : 1 ≤ a) (hχσ : |χ| / σ ≤ 1 / 16)
    (hc3 : c ≤ 3) (hu2 : ∀ x ∈ Icc (-a) a, |u x| ≤ 2)
    (hv1 : ∀ x, |slabAdvection K χ σ a u x| ≤ 1)
    (hvx1 : ∀ x, |slabAdvectionDeriv K χ σ a u x| ≤ 1)
    (hsol : IsSlabSolution K χ σ a 1 θ c u) :
    (∀ x ∈ Icc (-a) a, |deriv u x| ≤ 280) ∧ (∀ x ∈ Ioo (-a) a, |deriv (deriv u) x| ≤ 1128) ∧
    (∀ x ∈ Ioo (-a) a, ∀ y ∈ Ioo (-a) a,
      |deriv (deriv u) x - deriv (deriv u) y| ≤ 7032 * |x - y|) := by
  have hgen := slab_c2_lip_bounds (C_c := 3) (M₀ := 2) (M_v := 1) (M_vx := 1)
    hK hσ ha1 ⟨zero_le_one, le_rfl⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hc3 hu2 hv1 hvx1 hsol
  dsimp only at hgen
  have hM1 : 8 * (2 : ℝ) * (4 * (3 + 1) + 1) + (1 + 2 + 1) * 2 = 280 := by norm_num
  have hM2 : (3 + 1 : ℝ) * 280 + (1 + 2 + 1) * 2 = 1128 := by norm_num
  have hL2 : (1 : ℝ) * 280 + (3 + 1) * 1128 + (2 * |χ| / σ * 280) * 2 +
      1 * 280 + (2 * 2 + 1) * 280 ≤ 7032 := by
    have : 2 * |χ| / σ * 280 * 2 = 1120 * (|χ| / σ) := by ring
    linarith
  rw [hM1, hM2] at hgen
  refine ⟨hgen.1, hgen.2.1, fun x hx y hy ↦ (hgen.2.2 x hx y hy).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hL2 (abs_nonneg _)

private lemma fkpp_speed_ge_two {U : ℝ → ℝ} {c : ℝ} (hcd : ContDiff ℝ 2 U) (hc : 0 ≤ c)
    (hpos : ∀ x, 0 < U x) (htop : Tendsto U atTop (𝓝 0))
    (hode : ∀ x, -(c * deriv U x) = deriv (deriv U) x + U x * (1 - U x)) : 2 ≤ c := by
  by_contra hlt; push Not at hlt
  let δ : ℝ := min (2 - c) 1; have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hc_le : c ≤ 2 - δ := by linarith [min_le_left (2 - c) 1]
  obtain ⟨X, hX⟩ :=
    (htop.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 8))).exists_forall_of_atTop
  let X₀ : ℝ := max X 0; let R : ℝ := 2 * Real.pi / Real.sqrt δ + 1
  have hcd1 : ContDiff ℝ 1 (deriv U) := by simpa [iteratedDeriv_one] using hcd.iterate_deriv' 1 1
  let u : ℝ → ℝ := fun x ↦ U (X₀ + x)
  have hu_d : ∀ x, HasDerivAt u (deriv U (X₀ + x)) x := fun x ↦ by
    simpa [u, Function.comp_def] using
      (hcd.differentiable (by decide) (X₀ + x)).hasDerivAt.comp x ((hasDerivAt_id x).const_add X₀)
  have hdu_eq : deriv u = fun s ↦ deriv U (X₀ + s) := funext fun x ↦ (hu_d x).deriv
  have hu'_d : ∀ x, HasDerivAt (deriv u) (deriv (deriv U) (X₀ + x)) x := fun x ↦ by
    rw [hdu_eq]; simpa [Function.comp_def] using
      (hcd1.differentiable one_ne_zero (X₀ + x)).hasDerivAt.comp x ((hasDerivAt_id x).const_add X₀)
  have hmain := cosine_subsolution_touch (u := u) (R := R) (b₀ := c) (q₀ := 1 - δ / 8)
    (by dsimp [R]; positivity)
    (hcd.continuous.comp (continuous_const.add continuous_id)).continuousOn
    (fun x _ ↦ ⟨by rw [hdu_eq]; exact hu_d x, by rw [(hu'_d x).deriv]; exact hu'_d x⟩)
    (fun x _ ↦ hpos _) fun x₀ hx₀ ↦ by
      rw [(hu'_d x₀).deriv, hdu_eq]
      have hU_le := (hX (X₀ + x₀) (by linarith [le_max_left X 0, hx₀.1])).le
      have hU_pos := hpos (X₀ + x₀); have := hode (X₀ + x₀); dsimp [u]; nlinarith
  have hpiR := pi_sq_div_R_sq_lt hδ_pos; have hc_sq : c ^ 2 ≤ (2 - δ) ^ 2 := by nlinarith
  nlinarith

private lemma fkpp_tendsto_one_atBot {U : ℝ → ℝ} {θ M₁ : ℝ} (hcd : ContDiff ℝ 2 U)
    (hθ : 0 < θ) (hM₁ : 1 ≤ M₁) (hU_le : ∀ x, U x ≤ 1) (hU_left : ∀ x ≤ 0, θ ≤ U x)
    (hU'_bd : ∀ x, |deriv U x| ≤ M₁)
    (hode : ∀ x, -(2 * deriv U x) = deriv (deriv U) x + U x * (1 - U x)) :
    Tendsto U atBot (𝓝 1) := by
  have hcd1 : ContDiff ℝ 1 (deriv U) := by simpa [iteratedDeriv_one] using hcd.iterate_deriv' 1 1
  let g : ℝ → ℝ := fun x ↦ 1 - U x
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ sub_nonneg.mpr (hU_le x)
  have hg_cont : Continuous g := continuous_const.sub hcd.continuous
  have hg_lip : ∀ x y, |g x - g y| ≤ M₁ * |x - y| := fun x y ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := U) (f' := deriv U)
      (C := M₁) (fun t _ ↦ (hcd.differentiable (by decide) t).hasDerivAt.hasDerivWithinAt)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using hU'_bd t) convex_univ (mem_univ y) (mem_univ x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    rw [show g x - g y = -(U x - U y) by dsimp [g]; ring, abs_neg]; exact hmv
  have hInt_bd : ∀ A ≤ (0 : ℝ), ∫ t in A..0, g t ≤ (4 + 2 * M₁) / θ := fun A hA ↦ by
    have hftc : ∫ t in A..0, U t * g t =
        (-(2 * U 0) - deriv U 0) - (-(2 * U A) - deriv U A) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -(2 * U t) - deriv U t)
        (fun t _ ↦ by
          convert (((hcd.differentiable (by decide) t).hasDerivAt.const_mul 2).neg).fun_sub
            (hcd1.differentiable one_ne_zero t).hasDerivAt using 1
          dsimp [g]; linarith [hode t])
        ((hcd.continuous.mul hg_cont).intervalIntegrable _ _)
    have hmono : θ * ∫ t in A..0, g t ≤ ∫ t in A..0, U t * g t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (μ := volume) hA
        ((hg_cont.const_mul θ).intervalIntegrable _ _)
        ((hcd.continuous.mul hg_cont).intervalIntegrable _ _)
        fun t ht ↦ mul_le_mul_of_nonneg_right (hU_left t ht.2) (hg_nn t)
    have hbd_rhs : (-(2 * U 0) - deriv U 0) - (-(2 * U A) - deriv U A) ≤ 4 + 2 * M₁ := by
      have := hU_left 0 le_rfl; have := hU_left A hA; have := hU_le 0; have := hU_le A
      have := abs_le.mp (hU'_bd 0); have := abs_le.mp (hU'_bd A); linarith
    exact (le_div_iff₀' hθ).mpr (by linarith)
  rw [Metric.tendsto_nhds]; by_contra hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot; rw [Filter.frequently_atBot] at hfreq
  let r : ℝ := min (ε / (2 * M₁)) 1
  have hr_pos : 0 < r := lt_min (div_pos hε (by positivity)) zero_lt_one
  let c₀ : ℝ := r * (ε / 2); have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hstep : ∀ k : ℕ, ∃ x ≤ (0 : ℝ), (k : ℝ) * c₀ ≤ ∫ t in x..0, g t := by
    intro k; induction k with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨x, hx0, hxk⟩ := ih; obtain ⟨y, hyx, hyε⟩ := hfreq x
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hU_le y)), neg_sub] at hyε
      have hchunk : c₀ ≤ ∫ t in (y - r)..y, g t := by
        rw [← show ∫ _ in (y - r)..y, (ε / 2) = c₀ by
          rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [c₀]; ring]
        refine intervalIntegral.integral_mono_on (by linarith)
          (continuous_const.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _) fun t ht ↦ ?_
        have hdiff_t : |g t - g y| ≤ ε / 2 := (hg_lip t y).trans <| by
          have hab : |t - y| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          exact (mul_le_mul_of_nonneg_left (hab.trans (min_le_left _ _)) (by linarith)).trans_eq
            (by field_simp [show M₁ ≠ 0 by linarith])
        linarith [(abs_le.mp hdiff_t).1]
      have hmid := intervalIntegral.integral_nonneg (μ := volume) hyx fun t _ ↦ hg_nn t
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (y - r) y) (hg_cont.intervalIntegrable y x)
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (y - r) x) (hg_cont.intervalIntegrable x 0)
      refine ⟨y - r, by linarith, ?_⟩; push_cast; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (((4 + 2 * M₁) / θ) / c₀)
  obtain ⟨x, hx0, hxN⟩ := hstep N; linarith [(div_lt_iff₀ hc₀_pos).mp hN, hInt_bd x hx0]

private lemma fkpp_tendsto_zero_atTop {U : ℝ → ℝ} {c θ : ℝ} (hcd : ContDiff ℝ 2 U)
    (hθ : θ < 1 / 4) (hU_nn : ∀ x, 0 ≤ U x) (hU0 : U 0 = θ) (hU_anti : AntitoneOn U (Ici 0))
    (hU'_bd : ∀ x, |deriv U x| ≤ 280) (hU''_bd : ∀ x, |deriv (deriv U) x| ≤ 1128)
    (hode : ∀ x, -(c * deriv U x) = deriv (deriv U) x + U x * (1 - U x)) :
    Tendsto U atTop (𝓝 0) := by
  let L : ℝ := sInf (U '' Ici 0)
  have hne : (U '' Ici 0).Nonempty := ⟨U 0, 0, le_rfl, rfl⟩
  have hbdd : BddBelow (U '' Ici 0) := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hU_nn y⟩
  have hL_nn : 0 ≤ L := le_csInf hne (by rintro _ ⟨y, _, rfl⟩; exact hU_nn y)
  have hL_leθ : L ≤ θ := (csInf_le hbdd ⟨0, le_rfl, rfl⟩).trans_eq hU0
  have hlimL : Tendsto U atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ := exists_lt_of_csInf_lt hne (show L < L + ε by linarith)
    refine ⟨x₀, fun x hx ↦ ?_⟩
    have h1 : L ≤ U x := csInf_le hbdd ⟨x, hx₀.trans hx, rfl⟩
    have h2 : U x ≤ U x₀ := hU_anti hx₀ (hx₀.trans hx) hx
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  have hdU_top := tendsto_deriv_zero_of_tendsto_atTop hcd ⟨1128, hU''_bd⟩ hlimL
  have hd2U_top : Tendsto (deriv (deriv U)) atTop (𝓝 (-(L * (1 - L)))) := by
    have h1 := (hdU_top.const_mul c).neg.sub
      (hlimL.mul (tendsto_const_nhds (x := (1 : ℝ)).sub hlimL))
    simp only [mul_zero, neg_zero, zero_sub] at h1
    exact h1.congr fun x ↦ by linarith [hode x]
  have hL0 : L = 0 := by
    by_contra hne0
    have hprod_pos : 0 < L * (1 - L) := mul_pos (lt_of_le_of_ne hL_nn (Ne.symm hne0)) (by linarith)
    obtain ⟨X, hX⟩ := (hd2U_top.eventually (Iio_mem_nhds
      (show -(L * (1 - L)) < -(L * (1 - L)) / 2 by linarith))).exists_forall_of_atTop
    have hcd1 : ContDiff ℝ 1 (deriv U) := by simpa [iteratedDeriv_one] using hcd.iterate_deriv' 1 1
    let T : ℝ := 1200 / (L * (1 - L) / 2); have hT_pos : 0 < T := by dsimp [T]; positivity
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (deriv U) (deriv (deriv U))
      (by linarith : X < X + T) hcd1.continuous.continuousOn
      (fun t _ ↦ (hcd1.differentiable one_ne_zero t).hasDerivAt)
    have hlt := hX ξ hξ.1.le; rw [hEq, show X + T - X = T by ring, div_lt_iff₀ hT_pos] at hlt
    have hmul : (L * (1 - L) / 2) * T = 1200 :=
      mul_div_cancel₀ _ (by positivity : L * (1 - L) / 2 ≠ 0)
    linarith [(abs_le.mp (hU'_bd (X + T))).1, (abs_le.mp (hU'_bd X)).2]
  rwa [hL0] at hlimL

private lemma slab_decay_step2 {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∃ δ_θ > 0, δ_θ ≤ 1 / 16 ∧ δ_θ ≤ 1 / (Real.log (1 / θ) + 2) ∧
      ∀ χ σ a c : ℝ, ∀ u : ℝ → ℝ,
        0 < σ → |χ| * (1 + σ⁻¹) ≤ δ_θ → 1 / δ_θ < a →
        IsSlabSolution K χ σ a 1 θ c u → 7 / 4 ≤ c ∧ deriv u 0 / u 0 ≤ -fkppDecayRate := by
  by_contra hnot; push Not at hnot
  have hlog_pos : 0 < Real.log (1 / θ) + 2 := by
    have := Real.log_pos ((one_lt_div hθ.1).mpr (show θ < 1 by linarith [hθ.2])); linarith
  let N₀ : ℕ := Nat.ceil (max 16 (Real.log (1 / θ) + 2)) + 1
  have hN₀_ge : max 16 (Real.log (1 / θ) + 2) < (N₀ : ℝ) := by
    have := Nat.le_ceil (max 16 (Real.log (1 / θ) + 2)); push_cast [N₀]; linarith
  have hden_ge : ∀ n : ℕ, max 16 (Real.log (1 / θ) + 2) < ((n + N₀ : ℕ) : ℝ) := fun n ↦ by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hinv_le16 : ∀ n : ℕ, 1 / ((n + N₀ : ℕ) : ℝ) ≤ 1 / 16 := fun n ↦
    one_div_le_one_div_of_le (by norm_num) ((le_max_left _ _).trans (hden_ge n).le)
  have hex : ∀ n : ℕ, ∃ χ σ a c : ℝ, ∃ u : ℝ → ℝ,
      0 < σ ∧ |χ| * (1 + σ⁻¹) ≤ 1 / ((n + N₀ : ℕ) : ℝ) ∧ ((n + N₀ : ℕ) : ℝ) < a ∧
      IsSlabSolution K χ σ a 1 θ c u ∧ (c < 7 / 4 ∨ -fkppDecayRate < deriv u 0 / u 0) := by
    intro n; let δ : ℝ := 1 / ((n + N₀ : ℕ) : ℝ)
    have hδ_pos : 0 < δ := div_pos one_pos (by linarith [(le_max_left _ _).trans_lt (hden_ge n)])
    obtain ⟨χ, σ, a, c, u, hσ, hsm, ha, hsol, hbad⟩ := hnot δ hδ_pos (hinv_le16 n)
      (one_div_le_one_div_of_le hlog_pos ((le_max_right _ _).trans (hden_ge n).le))
    rw [one_div_one_div] at ha; refine ⟨χ, σ, a, c, u, hσ, hsm, ha, hsol, ?_⟩
    by_cases hc : 7 / 4 ≤ c
    · exact Or.inr (hbad hc)
    · exact Or.inl (lt_of_not_ge hc)
  choose χs σs aSeq cSeq uSeq hσs hsm haSeq hsolSeq hbad using hex
  have ha_tend : Tendsto aSeq atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (haSeq n).le)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N₀))
  have hsb := fun n ↦ small_param_slab_bounds hK (hσs n) (hinv_le16 n) hθ (hsm n)
    (by linarith [(le_max_right _ _).trans_lt (hden_ge n), haSeq n]) (hsolSeq n)
  have hχσ_bd : ∀ n, |χs n| / σs n ≤ 1 / ((n + N₀ : ℕ) : ℝ) := fun n ↦ by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans (hsm n)
  have hc2_lip := fun n ↦ slab_uniform_c2_lip hK (hσs n)
    (by linarith [(le_max_left _ _).trans_lt (hden_ge n), haSeq n])
    ((hχσ_bd n).trans (hinv_le16 n)) (by linarith [(hsb n).2.2.2.2.2.2, hinv_le16 n])
    (hsb n).2.2.2.1 (fun x ↦ ((hsb n).2.2.2.2.1 x).trans (by linarith [hinv_le16 n]))
    (fun x ↦ ((hsb n).2.2.2.2.2.1 x).trans (by linarith [hinv_le16 n])) (hsolSeq n)
  obtain ⟨φ₁, U, hφ₁, hU_cd, hU_unif⟩ := exists_subseq_tendstoLocallyUniformly_c2 ha_tend
    (M₀ := 2) (M₁ := 280) (M₂ := 1128) (L₂ := 7032) (by norm_num) (by norm_num) (by norm_num)
    (fun n _ ↦ (hsolSeq n).continuousOn) (fun n _ ↦ (hsolSeq n).continuousOn_deriv)
    (fun n _ ↦ (hsolSeq n).continuousOn_deriv2) (fun n _ _ hx ↦ (hsolSeq n).hasDerivAt_pair hx)
    (fun n _ x hx ↦ ⟨(hsb n).2.2.2.1 x (Ioo_subset_Icc_self hx),
      (hc2_lip n).1 x (Ioo_subset_Icc_self hx), (hc2_lip n).2.1 x hx⟩) (fun n _ ↦ (hc2_lip n).2.2)
  obtain ⟨cStar, hcStar_mem, φ₂, hφ₂, hc_lim⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 3)).tendsto_subseq (x := fun k ↦ cSeq (φ₁ k))
      fun k ↦ ⟨(hsolSeq (φ₁ k)).c_nonneg, by linarith [(hsb (φ₁ k)).2.2.2.2.2.2, hinv_le16 (φ₁ k)]⟩
  let φ : ℕ → ℕ := φ₁ ∘ φ₂; have hφ : StrictMono φ := hφ₁.comp hφ₂
  have haφ : Tendsto (fun k ↦ aSeq (φ k)) atTop atTop := ha_tend.comp hφ.tendsto_atTop
  have hinv_zero : Tendsto (fun k : ℕ ↦ 1 / ((φ k + N₀ : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop))
  have hpt : ∀ x, Tendsto (fun k ↦ uSeq (φ k) x) atTop (𝓝 (U x)) ∧
      Tendsto (fun k ↦ deriv (uSeq (φ k)) x) atTop (𝓝 (deriv U x)) ∧
      Tendsto (fun k ↦ deriv (deriv (uSeq (φ k))) x) atTop (𝓝 (deriv (deriv U) x)) := fun x ↦ by
    have hR := hU_unif (|x| + 1) (by positivity)
    have hx : x ∈ Icc (-(|x| + 1)) (|x| + 1) :=
      ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    exact ⟨(hR.1.tendsto_at hx).comp hφ₂.tendsto_atTop,
      (hR.2.1.tendsto_at hx).comp hφ₂.tendsto_atTop, (hR.2.2.tendsto_at hx).comp hφ₂.tendsto_atTop⟩
  have hU_nn : ∀ x, 0 ≤ U x := fun x ↦ ge_of_tendsto (hpt x).1 <| by
    filter_upwards [haφ.eventually_gt_atTop |x|] with k hk
    exact (hsolSeq (φ k)).nonneg ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hU_le1 : ∀ x, U x ≤ 1 := fun x ↦ by
    have h1 : Tendsto (fun k : ℕ ↦ (1 - 1 / ((φ k + N₀ : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hinv_zero).inv₀ (by norm_num)
    refine le_of_tendsto_of_tendsto (hpt x).1
      (by simpa using tendsto_const_nhds (x := (1 : ℝ)).max h1) ?_
    filter_upwards [haφ.eventually_gt_atTop |x|] with k hk
    refine (slab_upper_bound hK (hσs (φ k)) (hsb (φ k)).2.1 ⟨zero_le_one, le_rfl⟩ (hsolSeq (φ k)) x
      ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩).trans (max_le_max_left 1 ?_)
    have hle : 1 - 1 / ((φ k + N₀ : ℕ) : ℝ) ≤ 1 - χs (φ k) / σs (φ k) := by
      have := hχσ_bd (φ k)
      have := div_le_div_of_nonneg_right (le_abs_self (χs (φ k))) (hσs (φ k)).le; linarith
    have hpos_inv : 0 < 1 - 1 / ((φ k + N₀ : ℕ) : ℝ) := by
      have h16 := (hinv_le16 (φ k)).trans (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2)
      linarith
    have hinv_le := (inv_le_inv₀ (by linarith [(hsb (φ k)).2.1]) hpos_inv).mpr hle
    simpa [one_div] using hinv_le
  have hU0 : U 0 = θ := tendsto_nhds_unique (hpt 0).1 <| tendsto_const_nhds.congr fun k ↦
    (slab_at_zero_eq_theta hK (hσs (φ k)) (hsb (φ k)).2.1 ⟨zero_le_one, le_rfl⟩
      (hsb (φ k)).2.2.1 (hsolSeq (φ k))).symm
  have hU_left : ∀ x ≤ 0, θ ≤ U x := fun x hx ↦ ge_of_tendsto (hpt x).1 <| by
    filter_upwards [haφ.eventually_gt_atTop (-x)] with k hk
    exact slab_ge_theta_left hK (hσs (φ k)) (hsb (φ k)).2.1 ⟨zero_le_one, le_rfl⟩
      (hsb (φ k)).2.2.1 (hsolSeq (φ k)) x ⟨by linarith, hx⟩
  have hU_anti : AntitoneOn U (Ici 0) := fun x hx y hy hxy ↦
    le_of_tendsto_of_tendsto (hpt y).1 (hpt x).1 <| by
      filter_upwards [haφ.eventually_gt_atTop y] with k hk
      exact slab_antitone_right hK (hσs (φ k)) (hsb (φ k)).2.1 ⟨zero_le_one, le_rfl⟩
        (hsb (φ k)).2.2.1 (hsolSeq (φ k)) ⟨hx, by linarith⟩ ⟨hy, hk.le⟩ hxy
  have hU'_bd : ∀ x, |deriv U x| ≤ 280 := fun x ↦ le_of_tendsto (hpt x).2.1.abs <| by
    filter_upwards [haφ.eventually_gt_atTop |x|] with k hk
    exact (hc2_lip (φ k)).1 x ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hU''_bd : ∀ x, |deriv (deriv U) x| ≤ 1128 := fun x ↦ le_of_tendsto (hpt x).2.2.abs <| by
    filter_upwards [haφ.eventually_gt_atTop (|x| + 1)] with k hk
    exact (hc2_lip (φ k)).2.1 x ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hU_ode : ∀ x, -(cStar * deriv U x) = deriv (deriv U) x + U x * (1 - U x) := fun x ↦ by
    have hv_lim : Tendsto
        (fun k ↦ slabAdvection K (χs (φ k)) (σs (φ k)) (aSeq (φ k)) (uSeq (φ k)) x)
        atTop (𝓝 0) := squeeze_zero_norm
          (fun k ↦ by simpa [Real.norm_eq_abs] using (hsb (φ k)).2.2.2.2.1 x) hinv_zero
    have hvx_lim : Tendsto
        (fun k ↦ slabAdvectionDeriv K (χs (φ k)) (σs (φ k)) (aSeq (φ k)) (uSeq (φ k)) x)
        atTop (𝓝 0) := squeeze_zero_norm
          (fun k ↦ by simpa [Real.norm_eq_abs] using (hsb (φ k)).2.2.2.2.2.1 x)
          (by simpa using hinv_zero.const_mul 2)
    have hlhs : Tendsto (fun k ↦ -(cSeq (φ k)) * deriv (uSeq (φ k)) x +
        1 * (slabAdvectionDeriv K (χs (φ k)) (σs (φ k)) (aSeq (φ k)) (uSeq (φ k)) x *
            uSeq (φ k) x +
          slabAdvection K (χs (φ k)) (σs (φ k)) (aSeq (φ k)) (uSeq (φ k)) x *
            deriv (uSeq (φ k)) x))
        atTop (𝓝 (-(cStar * deriv U x))) := by
      simpa [φ, Function.comp_def] using (hc_lim.neg.mul (hpt x).2.1).add
        ((tendsto_const_nhds (x := (1 : ℝ))).mul
          ((hvx_lim.mul (hpt x).1).add (hv_lim.mul (hpt x).2.1)))
    refine tendsto_nhds_unique (hlhs.congr' ?_)
      ((hpt x).2.2.add ((hpt x).1.mul (tendsto_const_nhds.sub (hpt x).1)))
    filter_upwards [haφ.eventually_gt_atTop (|x| + 1)] with k hk
    exact (hsolSeq (φ k)).ode ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hU_pos : ∀ x, 0 < U x := pos_of_nonneg_secondOrderODE_univ (b := fun _ ↦ cStar)
    (d := fun x ↦ 1 - U x) hU_cd hU_nn ⟨0, by linarith [hθ.1]⟩
    ⟨3, by norm_num, fun x ↦ ⟨by rw [abs_of_nonneg hcStar_mem.1]; exact hcStar_mem.2,
      abs_le.mpr ⟨by linarith [hU_le1 x], by linarith [hU_nn x]⟩, by linarith [hU_ode x]⟩⟩
  have hcStar_le2 : cStar ≤ 2 :=
    le_of_tendsto_of_tendsto hc_lim
      (by simpa using tendsto_const_nhds (x := (2 : ℝ)).add (hinv_zero.const_mul 2))
      (Eventually.of_forall fun k ↦ (hsb (φ k)).2.2.2.2.2.2)
  have hU_top := fkpp_tendsto_zero_atTop hU_cd hθ.2 hU_nn hU0 hU_anti hU'_bd hU''_bd hU_ode
  have hcStar_eq2 : cStar = 2 :=
    le_antisymm hcStar_le2 (fkpp_speed_ge_two hU_cd hcStar_mem.1 hU_pos hU_top hU_ode)
  rw [hcStar_eq2] at hU_ode
  have hU_bot := fkpp_tendsto_one_atBot hU_cd hθ.1 (by norm_num) hU_le1 hU_left hU'_bd hU_ode
  have hlogU := fkpp_solution_logDeriv_zero_le hU_cd hU_pos hU_le1 hU0 hθ hU_bot hU_top hU_ode
  have hev1 : ∀ᶠ k in atTop, 7 / 4 ≤ cSeq (φ k) :=
    (hc_lim.eventually (Ioi_mem_nhds (by rw [hcStar_eq2]; norm_num : (7 / 4 : ℝ) < cStar))).mono
      fun _ hk ↦ hk.le
  have hev2 : ∀ᶠ k in atTop, deriv (uSeq (φ k)) 0 / uSeq (φ k) 0 ≤ -fkppDecayRate :=
    (((hpt 0).2.1.div (hpt 0).1 (hU_pos 0).ne').eventually
      (Iio_mem_nhds (by linarith [fkppDecayRate_pos] : deriv U 0 / U 0 < -fkppDecayRate))).mono
      fun _ hk ↦ hk.le
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  rcases hbad (φ k) with h1 | h2 <;> linarith

/-- Uniform exponential decay on `[0, a]` at rate `fkppDecayRate` (`l:exponential_decay`),
additionally recording `δ_θ ≤ 1 / 16`. -/
theorem slab_exponential_decay_at {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∃ δ_θ > 0, δ_θ ≤ 1 / 16 ∧
      ∀ χ σ a c : ℝ, ∀ u : ℝ → ℝ,
        0 < σ → |χ| * (1 + σ⁻¹) ≤ δ_θ → 1 / δ_θ < a →
        IsSlabSolution K χ σ a 1 θ c u →
        ∀ x ∈ Icc 0 a, u x ≤ θ * Real.exp (-fkppDecayRate * x) := by
  obtain ⟨δ_θ, hδ_pos, hδ16, hδlog, hstep2⟩ := slab_decay_step2 hK hθ
  refine ⟨δ_θ, hδ_pos, hδ16, fun χ σ a c u hσ hsm ha hsol ↦ ?_⟩
  obtain ⟨hc_lo, hρ0⟩ := hstep2 χ σ a c u hσ hsm ha hsol
  have ha_log : Real.log (1 / θ) < a := by
    have hlog_pos : 0 < Real.log (1 / θ) + 2 := by
      have := Real.log_pos ((one_lt_div hθ.1).mpr (show θ < 1 by linarith [hθ.2])); linarith
    have h1 : Real.log (1 / θ) + 2 ≤ 1 / δ_θ :=
      (le_div_iff₀ hδ_pos).mpr <| (mul_le_mul_of_nonneg_left hδlog hlog_pos.le).trans_eq
        (by field_simp [hlog_pos.ne'])
    linarith
  obtain ⟨_, hχσ_lt, hθ_mon, _, hv_bd, hvx_bd, hc_bd⟩ :=
    small_param_slab_bounds hK hσ hδ16 hθ hsm ha_log hsol
  let μ := fkppDecayRate
  have hμ_pos : 0 < μ := fkppDecayRate_pos; have hμ_le : μ ≤ 1 / 4 := fkppDecayRate_le_quarter
  let ρ : ℝ → ℝ := fun x ↦ deriv u x / u x
  have hρ_le : ∀ x ∈ Ico 0 a, ρ x ≤ -μ := fun x₁ hx₁ ↦ by
    by_contra hgt; push Not at hgt
    let d : ℝ := -deriv u a
    have hd_pos : 0 < d :=
      neg_pos.mpr (slab_deriv_neg_right_endpoint hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hsol)
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hsol.continuousOn_deriv a (right_mem_Icc.mpr (by linarith [hsol.a_pos]))).eventually
        (Iio_mem_nhds (show deriv u a < -(d / 2) by dsimp [d]; linarith)))
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hsol.continuousOn a (right_mem_Icc.mpr (by linarith [hsol.a_pos]))).eventually
        (Iio_mem_nhds (show u a < d / (2 * μ) by rw [hsol.right_eq]; positivity)))
    let b : ℝ := max ((x₁ + a) / 2) (a - min δ₁ δ₂ / 2)
    have hb_gt : x₁ < b := lt_of_lt_of_le (by linarith [hx₁.2]) (le_max_left _ _)
    have hb_lt : b < a := max_lt (by linarith [hx₁.2]) (by linarith [lt_min hδ₁ hδ₂])
    have hb_mem : b ∈ Icc (-a) a := ⟨by linarith [hsol.a_pos, hx₁.1], hb_lt.le⟩
    have hdub : deriv u b < -(d / 2) := hball₁ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hb_lt.le), neg_sub]
      linarith [le_max_right ((x₁ + a) / 2) (a - min δ₁ δ₂ / 2), min_le_left δ₁ δ₂], hb_mem⟩
    have hub_lt : u b < d / (2 * μ) := hball₂ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hb_lt.le), neg_sub]
      linarith [le_max_right ((x₁ + a) / 2) (a - min δ₁ δ₂ / 2), min_le_right δ₁ δ₂], hb_mem⟩
    have hub_pos := slab_pos_Ico hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hsol b ⟨hb_mem.1, hb_lt⟩
    have hρb_lt : ρ b < -μ := by
      dsimp [ρ]; rw [div_lt_iff₀ hub_pos]
      have hmul := mul_lt_mul_of_pos_left hub_lt hμ_pos
      rw [show μ * (d / (2 * μ)) = d / 2 by field_simp [hμ_pos.ne']] at hmul; linarith
    have hsub : Icc 0 b ⊆ Icc (-a) a := fun t ht ↦
      ⟨by linarith [hsol.a_pos, ht.1], ht.2.trans hb_lt.le⟩
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x₁, hx₁.1, hb_gt.le⟩
      ((hsol.continuousOn_deriv.mono hsub).div (hsol.continuousOn.mono hsub) fun t ht ↦
        (slab_pos_Ico hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hsol t
          ⟨by linarith [hsol.a_pos, ht.1], ht.2.trans_lt hb_lt⟩).ne')
    have hρx₀_gt : -μ < ρ x₀ := hgt.trans_le (hmax ⟨hx₁.1, hb_gt.le⟩)
    have hx₀_oo : x₀ ∈ Ioo 0 b :=
      ⟨lt_of_le_of_ne hx₀.1 fun h ↦ by linarith [h ▸ hρ0],
       lt_of_le_of_ne hx₀.2 fun h ↦ by linarith [h ▸ hρb_lt]⟩
    have hx₀_a : x₀ ∈ Ioo (-a) a := ⟨by linarith [hsol.a_pos, hx₀_oo.1], hx₀_oo.2.trans hb_lt⟩
    have hux₀_pos := slab_pos_Ico hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hsol x₀ ⟨hx₀_a.1.le, hx₀_a.2⟩
    have hρ'_zero := IsLocalMax.hasDerivAt_eq_zero
      (hmax.isLocalMax (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2))
      (show HasDerivAt ρ ((deriv (deriv u) x₀ * u x₀ - (deriv u x₀) ^ 2) / (u x₀) ^ 2) x₀ by
        simpa [sq] using
          (hsol.hasDerivAt_pair hx₀_a).2.fun_div (hsol.hasDerivAt_pair hx₀_a).1 hux₀_pos.ne')
    have hnum_zero : deriv (deriv u) x₀ * u x₀ = (deriv u x₀) ^ 2 := by
      linarith [(div_eq_zero_iff.mp hρ'_zero).resolve_right (sq_pos_of_pos hux₀_pos).ne']
    have hM_nonpos : ρ x₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (slab_deriv_nonpos_right hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hθ_mon hsol x₀
        ⟨hx₀_oo.1.le, hx₀_a.2.le⟩) hux₀_pos.le
    have hode := hsol.ode hx₀_a; simp only [one_mul] at hode
    have hquad : (ρ x₀ + 1) ^ 2 + (c - 2 - slabAdvection K χ σ a u x₀) * ρ x₀ - u x₀ -
        slabAdvectionDeriv K χ σ a u x₀ = 0 := by
      have hdiv : deriv (deriv u) x₀ / u x₀ = (ρ x₀) ^ 2 := by
        dsimp [ρ]; rw [div_pow, ← hnum_zero]; field_simp [hux₀_pos.ne']
      have h1 : (deriv (deriv u) x₀ + (c - slabAdvection K χ σ a u x₀) * deriv u x₀ +
          (1 - u x₀ - slabAdvectionDeriv K χ σ a u x₀) * u x₀) / u x₀ = 0 := by
        rw [show deriv (deriv u) x₀ + (c - slabAdvection K χ σ a u x₀) * deriv u x₀ +
            (1 - u x₀ - slabAdvectionDeriv K χ σ a u x₀) * u x₀ = 0 by linarith, zero_div]
      have h2 : (deriv (deriv u) x₀ + (c - slabAdvection K χ σ a u x₀) * deriv u x₀ +
          (1 - u x₀ - slabAdvectionDeriv K χ σ a u x₀) * u x₀) / u x₀ =
          deriv (deriv u) x₀ / u x₀ + (c - slabAdvection K χ σ a u x₀) * ρ x₀ +
          (1 - u x₀ - slabAdvectionDeriv K χ σ a u x₀) := by
        dsimp [ρ]; field_simp [hux₀_pos.ne']
      rw [h2, hdiv] at h1; linarith
    have hux₀_le := hsol.le_theta_of_mem_Icc_zero ⟨hx₀_oo.1.le, hx₀_a.2.le⟩
    have hv0 := abs_le.mp ((hv_bd x₀).trans hδ16)
    have hvx0 := abs_le.mp ((hvx_bd x₀).trans (show 2 * δ_θ ≤ 1 / 8 by linarith))
    have hc_hi : c ≤ 9 / 4 := by linarith
    have hcm : -(3 / 32 : ℝ) ≤ (c - 2 - slabAdvection K χ σ a u x₀) * ρ x₀ := by nlinarith
    nlinarith [hθ.2]
  let w : ℝ → ℝ := fun x ↦ u x * Real.exp (μ * x)
  have hw_d : ∀ x ∈ Ioo 0 a, HasDerivAt w ((deriv u x + μ * u x) * Real.exp (μ * x)) x :=
    fun x hx ↦ by
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (μ * t)) (Real.exp (μ * x) * μ) x := by
        simpa using ((hasDerivAt_id x).const_mul μ).exp
      convert (hsol.hasDerivAt_pair ⟨by linarith [hsol.a_pos, hx.1], hx.2⟩).1.fun_mul he using 1
      ring
  have hw_anti : AntitoneOn w (Icc 0 a) := antitoneOn_of_deriv_nonpos (convex_Icc 0 a)
    ((hsol.continuousOn.mono (Icc_subset_Icc_left (by linarith [hsol.a_pos]))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    (fun x hx ↦ (hw_d x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      have hx' : x ∈ Ioo 0 a := by simpa [interior_Icc] using hx
      rw [(hw_d x hx').deriv]
      have hpos := slab_pos_Ico hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hsol x
        ⟨by linarith [hsol.a_pos, hx'.1], hx'.2⟩
      have hle := (div_le_iff₀ hpos).mp (hρ_le x ⟨hx'.1.le, hx'.2⟩)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
  have hu0 := slab_at_zero_eq_theta hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hθ_mon hsol
  intro x hx
  have h1 : u x * Real.exp (μ * x) ≤ θ := by
    simpa [w, hu0] using hw_anti ⟨le_rfl, hsol.a_pos.le⟩ hx hx.1
  simpa [mul_assoc, ← Real.exp_add, show μ * x + -μ * x = 0 by ring] using
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-μ * x)).le

/-- Uniform exponential decay of finite-slab solutions on `[0, a]` (`l:exponential_decay`):
there exists `μ > 0` such that for every `θ ∈ (0, 1 / 4)`, there exists `δ_θ > 0` such that
whenever `0 < σ`, `|χ| (1 + σ⁻¹) ≤ δ_θ`, and `1 / δ_θ < a`, every slab solution with `τ = 1`
satisfies `u(x) ≤ θ exp (-μ x)` for all `x ∈ [0, a]`. -/
theorem slab_exponential_decay {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) :
    ∃ μ > 0, ∀ θ ∈ Ioo (0 : ℝ) (1 / 4), ∃ δ_θ > 0,
      ∀ χ σ a c : ℝ, ∀ u : ℝ → ℝ,
        0 < σ → |χ| * (1 + σ⁻¹) ≤ δ_θ → 1 / δ_θ < a →
        IsSlabSolution K χ σ a 1 θ c u →
        ∀ x ∈ Icc 0 a, u x ≤ θ * Real.exp (-μ * x) :=
  ⟨fkppDecayRate, fkppDecayRate_pos, fun _ hθ ↦
    let ⟨δ_θ, hδ, _, h⟩ := slab_exponential_decay_at hK hθ
    ⟨δ_θ, hδ, h⟩⟩

end Papers.arxiv_2102_06065
