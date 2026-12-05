module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2112_00073.CylinderFlows
public import Papers.arxiv_2112_00073.DiracBoundStates
public import Papers.arxiv_2112_00073.ThetaNullclines

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2112_00073.CylinderMonotonicity
import Papers.arxiv_2112_00073.DiracEquations
import Papers.arxiv_2112_00073.NullclineCriteria

/-!
# Verification of Assumption `(e)` (Heteroclinicity) for the `Θ` System

This module completes the verification of Assumption `(e)` (`IsHeteroclinicCylinderFlow`) for the
`Θ`-cylinder dynamical system `thetaFlow` from Section 3.4 of Kiessling, Ling, and
Tahvildar-Zadeh (2022), `arXiv:2112.00073`:

1. **Generic parameter regime (`a * E ≠ κ` or `λ ≠ 0`)**: follows from the general nullcline
   criterion `thm_verification_of_e` combined with the nullcline finiteness result
   `thetaFlow_nullclineHoriz_union_vert_finite` (restricting the parameter interval to `(-∞, 0)`
   or `(0, +∞)` when `a * E = κ` and `μ = -λ ≠ 0`).
2. **Degenerate parameter point (`a * E = κ` and `λ = 0`)**: at `(a * E, λ) = (κ, 0)` the
   vertical nullcline picks up the equatorial line `θ = π / 2` (`cos θ = 0`), where
   `g_0(θ, Θ) = -2 cos θ (a sin θ cos Θ + κ cos θ sin Θ)` factors explicitly. Direct grid
   trapping on `π / 2 * ℤ` and transverse monotonicity of `ψ(τ) = a sin θ cos Θ + κ cos θ sin Θ`
   establish convergence of every trajectory to single equilibria at both ends `τ → ±∞`.

## Main declarations

* `thetaFlow_isHeteroclinic`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.4:
  verification of Assumption `(e)` following Lemma `\label{resultant lem for Th}` (Lemma 3.7) and
  Theorem `\label{verification of (e) thm}` (Theorem 3.5).
-/

public section

open Filter Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

private lemma cos_thetaOfTau_neg_of_pos {τ : ℝ} (hτ : 0 < τ) :
    Real.cos (thetaOfTau τ) < 0 := by
  rw [cos_thetaOfTau]
  have hexp : 1 < Real.exp τ := Real.one_lt_exp_iff.mpr hτ
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

private lemma tendsto_of_bdd_deriv_ne_zero {xPlus : ℝ} {g : ℝ → ℝ → ℝ}
    (hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2))
    {xFlow y : ℝ → ℝ} (hx_cont : Continuous xFlow) (hx_top : Tendsto xFlow atTop (𝓝 xPlus))
    (hy_deriv : ∀ τ : ℝ, HasDerivAt y (g (xFlow τ) (y τ)) τ)
    {T L_lo L_hi : ℝ} (hbd : ∀ τ ≥ T, L_lo ≤ y τ ∧ y τ ≤ L_hi)
    (hnz : ∀ τ ≥ T, g (xFlow τ) (y τ) ≠ 0) :
    ∃ Lp : ℝ, g xPlus Lp = 0 ∧ Tendsto y atTop (𝓝 Lp) := by
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hy_deriv τ).continuousAt
  have hgτ_cont : Continuous (fun τ ↦ g (xFlow τ) (y τ)) :=
    hg_cont.comp (hx_cont.prodMk hy_cont)
  have hlim : ∃ Lp : ℝ, Tendsto y atTop (𝓝 Lp) := by
    rcases (hnz T le_rfl).lt_or_gt with hneg | hpos
    · have hall_neg : ∀ τ ≥ T, g (xFlow τ) (y τ) ≤ 0 := by
        intro τ hτ
        by_contra hnot
        obtain ⟨s, hs, h0⟩ := intermediate_value_Icc hτ hgτ_cont.continuousOn
          ⟨hneg.le, (not_le.mp hnot).le⟩
        exact hnz s hs.1 h0
      have hy_anti : AntitoneOn y (Set.Ici T) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T) hy_cont.continuousOn
          (fun τ _ ↦ (hy_deriv τ).hasDerivWithinAt)
          (fun τ hτ ↦ hall_neg τ (interior_subset hτ))
      let yExt : ℝ → ℝ := fun t ↦ y (max t T)
      have hyExt_anti : Antitone yExt := fun t₁ t₂ hle ↦
        hy_anti (le_max_right t₁ T) (le_max_right t₂ T) (max_le_max hle le_rfl)
      have hyExt_bdd : BddBelow (Set.range yExt) := by
        refine ⟨L_lo, ?_⟩
        rintro _ ⟨t, rfl⟩
        exact (hbd (max t T) (le_max_right t T)).1
      refine ⟨⨅ t : ℝ, yExt t, (tendsto_atTop_ciInf hyExt_anti hyExt_bdd).congr' ?_⟩
      filter_upwards [eventually_ge_atTop T] with t ht
      dsimp only [yExt]
      rw [max_eq_left ht]
    · have hall_pos : ∀ τ ≥ T, 0 ≤ g (xFlow τ) (y τ) := by
        intro τ hτ
        by_contra hnot
        obtain ⟨s, hs, h0⟩ := intermediate_value_Icc' hτ hgτ_cont.continuousOn
          ⟨(not_le.mp hnot).le, hpos.le⟩
        exact hnz s hs.1 h0
      have hy_mono : MonotoneOn y (Set.Ici T) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T) hy_cont.continuousOn
          (fun τ _ ↦ (hy_deriv τ).hasDerivWithinAt)
          (fun τ hτ ↦ hall_pos τ (interior_subset hτ))
      let yExt : ℝ → ℝ := fun t ↦ y (max t T)
      have hyExt_mono : Monotone yExt := fun t₁ t₂ hle ↦
        hy_mono (le_max_right t₁ T) (le_max_right t₂ T) (max_le_max hle le_rfl)
      have hyExt_bdd : BddAbove (Set.range yExt) := by
        refine ⟨L_hi, ?_⟩
        rintro _ ⟨t, rfl⟩
        exact (hbd (max t T) (le_max_right t T)).2
      refine ⟨⨆ t : ℝ, yExt t, (tendsto_atTop_ciSup hyExt_mono hyExt_bdd).congr' ?_⟩
      filter_upwards [eventually_ge_atTop T] with t ht
      dsimp only [yExt]
      rw [max_eq_left ht]
  obtain ⟨Lp, hLp⟩ := hlim
  refine ⟨Lp, ?_, hLp⟩
  by_contra hne0
  have hgt_lim : Tendsto (fun τ ↦ g (xFlow τ) (y τ)) atTop (𝓝 (g xPlus Lp)) := by
    simpa [Function.comp_def] using
      (hg_cont.continuousAt (x := (xPlus, Lp))).tendsto.comp (hx_top.prodMk_nhds hLp)
  rcases lt_trichotomy (g xPlus Lp) 0 with hneg | h0 | hpos
  · set c : ℝ := g xPlus Lp
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      (hgt_lim.eventually (Iio_mem_nhds (by linarith : c < c / 2)))
    set T₀ : ℝ := max T T₁
    set τ : ℝ := T₀ + 2 * (y T₀ - L_lo + 1) / (-c) + 1
    have hbd_T₀ := hbd T₀ (le_max_left _ _)
    have hlt_τ : T₀ < τ := by
      dsimp only [τ]
      have h1 : 0 ≤ y T₀ - L_lo := sub_nonneg.mpr hbd_T₀.1
      have h2 : 0 < -c := neg_pos.mpr hneg
      have h3 : 0 ≤ 2 * (y T₀ - L_lo + 1) / (-c) := by positivity
      linarith
    obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope y (fun s ↦ g (xFlow s) (y s)) hlt_τ
      hy_cont.continuousOn (fun s _ ↦ hy_deriv s)
    have hslope_lt : g (xFlow ξ) (y ξ) < c / 2 := hT₁ ξ ((le_max_right _ _).trans hξ_mem.1.le)
    have hdiff_y : y τ - y T₀ = g (xFlow ξ) (y ξ) * (τ - T₀) := by
      rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt_τ.ne')]
    have hmul_lt : g (xFlow ξ) (y ξ) * (τ - T₀) < (c / 2) * (τ - T₀) :=
      mul_lt_mul_of_pos_right hslope_lt (sub_pos.mpr hlt_τ)
    have hc_prod : (c / 2) * (τ - T₀) < L_lo - y T₀ := by
      have hsub_τ : τ - T₀ = 2 * (y T₀ - L_lo + 1) / (-c) + 1 := by dsimp only [τ]; ring
      rw [hsub_τ]
      have hc_ne : c ≠ 0 := hneg.ne
      have hsimp : (c / 2) * (2 * (y T₀ - L_lo + 1) / (-c) + 1) = L_lo - y T₀ - 1 + c / 2 := by
        field_simp [hc_ne]; ring
      rw [hsimp]; linarith
    have hbd_τ := hbd τ ((le_max_left _ _).trans hlt_τ.le)
    linarith [hbd_τ.1]
  · exact absurd h0 hne0
  · set c : ℝ := g xPlus Lp
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      (hgt_lim.eventually (Ioi_mem_nhds (by linarith : c / 2 < c)))
    set T₀ : ℝ := max T T₁
    set τ : ℝ := T₀ + 2 * (L_hi - y T₀ + 1) / c + 1
    have hbd_T₀ := hbd T₀ (le_max_left _ _)
    have hlt_τ : T₀ < τ := by
      dsimp only [τ]
      have h1 : 0 ≤ L_hi - y T₀ := sub_nonneg.mpr hbd_T₀.2
      have h2 : 0 ≤ 2 * (L_hi - y T₀ + 1) / c := by positivity
      linarith
    obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope y (fun s ↦ g (xFlow s) (y s)) hlt_τ
      hy_cont.continuousOn (fun s _ ↦ hy_deriv s)
    have hslope_gt : c / 2 < g (xFlow ξ) (y ξ) := hT₁ ξ ((le_max_right _ _).trans hξ_mem.1.le)
    have hdiff_y : y τ - y T₀ = g (xFlow ξ) (y ξ) * (τ - T₀) := by
      rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt_τ.ne')]
    have hmul_gt : (c / 2) * (τ - T₀) < g (xFlow ξ) (y ξ) * (τ - T₀) :=
      mul_lt_mul_of_pos_right hslope_gt (sub_pos.mpr hlt_τ)
    have hc_prod : L_hi - y T₀ < (c / 2) * (τ - T₀) := by
      have hsub_τ : τ - T₀ = 2 * (L_hi - y T₀ + 1) / c + 1 := by dsimp only [τ]; ring
      rw [hsub_τ]
      have hc_ne : c ≠ 0 := hpos.ne'
      have hsimp : (c / 2) * (2 * (L_hi - y T₀ + 1) / c + 1) = L_hi - y T₀ + 1 + c / 2 := by
        field_simp [hc_ne]
      rw [hsimp]; linarith
    have hbd_τ := hbd τ ((le_max_left _ _).trans hlt_τ.le)
    linarith [hbd_τ.2]

private lemma sign_const_on_Ici_of_ne_zero {φ : ℝ → ℝ} {T : ℝ}
    (hcont : ContinuousOn φ (Set.Ici T)) (hnz : ∀ t ≥ T, φ t ≠ 0) :
    (∀ t ≥ T, 0 < φ t) ∨ (∀ t ≥ T, φ t < 0) := by
  rcases (hnz T le_rfl).lt_or_gt with hneg | hpos
  · right
    intro t ht
    by_contra hnot
    obtain ⟨s, hs, h0⟩ := intermediate_value_Icc (a := T) (b := t) ht
      (hcont.mono fun _ h ↦ h.1) ⟨hneg.le, not_lt.mp hnot⟩
    exact hnz s hs.1 h0
  · left
    intro t ht
    by_contra hnot
    obtain ⟨s, hs, h0⟩ := intermediate_value_Icc' (a := T) (b := t) ht
      (hcont.mono fun _ h ↦ h.1) ⟨not_lt.mp hnot, hpos.le⟩
    exact hnz s hs.1 h0

private lemma eventually_not_eq_const_of_deriv_sign {y y' : ℝ → ℝ} {T₀ c : ℝ}
    (hy_cont : ContinuousOn y (Set.Ici T₀))
    (hy_deriv : ∀ t ≥ T₀, HasDerivAt y (y' t) t)
    (hsign : (∀ t ≥ T₀, y t = c → 0 < y' t) ∨ (∀ t ≥ T₀, y t = c → y' t < 0)) :
    ∃ T ≥ T₀, ∀ t ≥ T, y t ≠ c := by
  rcases hsign with hpos | hneg
  · by_cases hex : ∃ t₁ ≥ T₀, y t₁ = c
    · obtain ⟨t₁, ht₁, heq₁⟩ := hex
      have hy'pos := hpos t₁ ht₁ heq₁
      have hslope := hasDerivAt_iff_tendsto_slope.mp (hy_deriv t₁ ht₁)
      have hev := (hslope.mono_left (nhdsWithin_mono t₁ fun _ h ↦
        (Set.mem_Ioi.mp h).ne')).eventually (Ioi_mem_nhds (by linarith : y' t₁ / 2 < y' t₁))
      obtain ⟨s, hsl, hs_gt⟩ := (hev.and (Ioo_mem_nhdsGT (by linarith : t₁ < t₁ + 1))).exists
      rw [slope_def_field, heq₁] at hsl
      have hys : c < y s := by
        have hsl_pos : 0 < (y s - c) / (s - t₁) := (half_pos hy'pos).trans hsl
        have hmul := mul_pos hsl_pos (sub_pos.mpr hs_gt.1)
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hs_gt.1.ne')] at hmul
        linarith
      refine ⟨s, ht₁.trans hs_gt.1.le, fun t ht heq_t ↦ ?_⟩
      have hlt := barrier_lt_const_of_pos ht
        (hy_cont.mono fun _ h ↦ (ht₁.trans hs_gt.1.le).trans h.1)
        (fun u hu ↦ hy_deriv u ((ht₁.trans hs_gt.1.le).trans hu.1.le))
        (fun u hu heq_u ↦ hpos u ((ht₁.trans hs_gt.1.le).trans hu.1.le) heq_u) hys
      linarith
    · exact ⟨T₀, le_rfl, fun t ht heq ↦ hex ⟨t, ht, heq⟩⟩
  · by_cases hex : ∃ t₁ ≥ T₀, y t₁ = c
    · obtain ⟨t₁, ht₁, heq₁⟩ := hex
      have hy'neg := hneg t₁ ht₁ heq₁
      have hslope := hasDerivAt_iff_tendsto_slope.mp (hy_deriv t₁ ht₁)
      have hev := (hslope.mono_left (nhdsWithin_mono t₁ fun _ h ↦
        (Set.mem_Ioi.mp h).ne')).eventually (Iio_mem_nhds (by linarith : y' t₁ < y' t₁ / 2))
      obtain ⟨s, hsl, hs_gt⟩ := (hev.and (Ioo_mem_nhdsGT (by linarith : t₁ < t₁ + 1))).exists
      rw [slope_def_field, heq₁] at hsl
      have hys : y s < c := by
        have hsl_neg : (y s - c) / (s - t₁) < 0 := hsl.trans (by linarith)
        have hmul := mul_neg_of_neg_of_pos hsl_neg (sub_pos.mpr hs_gt.1)
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hs_gt.1.ne')] at hmul
        linarith
      refine ⟨s, ht₁.trans hs_gt.1.le, fun t ht heq_t ↦ ?_⟩
      have hlt := barrier_gt_const_of_neg ht
        (hy_cont.mono fun _ h ↦ (ht₁.trans hs_gt.1.le).trans h.1)
        (fun u hu ↦ hy_deriv u ((ht₁.trans hs_gt.1.le).trans hu.1.le))
        (fun u hu heq_u ↦ hneg u ((ht₁.trans hs_gt.1.le).trans hu.1.le) heq_u) hys
      linarith
    · exact ⟨T₀, le_rfl, fun t ht heq ↦ hex ⟨t, ht, heq⟩⟩

private lemma degenerate_theta_omega_limit {a E κ : ℝ} (ha : 0 < a) (hκ : κ ≠ 0) (hae : a * E = κ)
    {Θ : ℝ → ℝ}
    (hΘ : ∀ τ : ℝ, HasDerivAt Θ (thetaFieldRHS a E κ 0 (thetaOfTau τ) (Θ τ)) τ) :
    ∃ Lp : ℝ, thetaFieldRHS a E κ 0 Real.pi Lp = 0 ∧ Tendsto Θ atTop (𝓝 Lp) := by
  have hΘ_cont : Continuous Θ := continuous_iff_continuousAt.mpr fun τ ↦ (hΘ τ).continuousAt
  have hθ_cont : Continuous thetaOfTau :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_thetaOfTau τ).continuousAt
  have hg_fact : ∀ θ y : ℝ, thetaFieldRHS a E κ 0 θ y =
      -2 * Real.cos θ * (a * Real.sin θ * Real.cos y + κ * Real.cos θ * Real.sin y) := by
    intro θ y
    have hcs := Real.sin_sq_add_cos_sq θ
    rw [thetaFieldRHS_def]
    linear_combination 2 * Real.sin y * κ * hcs + 2 * Real.sin θ ^ 2 * Real.sin y * hae
  have hgrid_nz : ∀ (τ : ℝ) (k : ℤ), 1 ≤ τ →
      thetaFieldRHS a E κ 0 (thetaOfTau τ) (Real.pi / 2 * k) ≠ 0 := by
    intro τ k hτ
    have hcos_neg := cos_thetaOfTau_neg_of_pos (by linarith : (0 : ℝ) < τ)
    have hsin_pos : 0 < Real.sin (thetaOfTau τ) :=
      Real.sin_pos_of_pos_of_lt_pi (thetaOfTau_pos τ) (thetaOfTau_lt_pi τ)
    rw [hg_fact]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have harg : Real.pi / 2 * (((m + m : ℤ)) : ℝ) = (m : ℝ) * Real.pi := by
        push_cast; ring
      have hsin0 : Real.sin ((m : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi m
      have hcos_ne : Real.cos ((m : ℝ) * Real.pi) ≠ 0 := by
        intro hc0
        have hcs := Real.sin_sq_add_cos_sq ((m : ℝ) * Real.pi)
        rw [hsin0, hc0] at hcs
        norm_num at hcs
      rw [harg, hsin0, mul_zero, add_zero]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hcos_neg.ne)
        (mul_ne_zero (mul_ne_zero ha.ne' hsin_pos.ne') hcos_ne)
    · have harg : Real.pi / 2 * ((2 * m + 1 : ℤ) : ℝ) =
          Real.pi / 2 + (m : ℝ) * Real.pi := by
        push_cast; ring
      have hcos0 : Real.cos (Real.pi / 2 + (m : ℝ) * Real.pi) = 0 := by
        rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_int_mul_pi]
        ring
      have hsin_ne : Real.sin (Real.pi / 2 + (m : ℝ) * Real.pi) ≠ 0 := by
        intro hs0
        have hcs := Real.sin_sq_add_cos_sq (Real.pi / 2 + (m : ℝ) * Real.pi)
        rw [hs0, hcos0] at hcs
        norm_num at hcs
      rw [harg, hcos0, mul_zero, zero_add]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hcos_neg.ne)
        (mul_ne_zero (mul_ne_zero hκ hcos_neg.ne) hsin_ne)
  have hgrid_ev : ∀ k : ℤ, ∃ T_k ≥ (1 : ℝ), ∀ τ ≥ T_k, Θ τ ≠ Real.pi / 2 * k := by
    intro k
    have hcont_k : ContinuousOn (fun t ↦ thetaFieldRHS a E κ 0 (thetaOfTau t) (Real.pi / 2 * k))
        (Set.Ici 1) := by
      have heq : (fun t ↦ thetaFieldRHS a E κ 0 (thetaOfTau t) (Real.pi / 2 * k)) = fun t ↦
          -2 * a * Real.sin (thetaOfTau t) * Real.cos (thetaOfTau t) *
              Real.cos (Real.pi / 2 * k) +
            2 * a * E * Real.sin (thetaOfTau t) ^ 2 * Real.sin (Real.pi / 2 * k) -
            2 * κ * Real.sin (Real.pi / 2 * k) + 2 * 0 * Real.sin (thetaOfTau t) :=
        funext fun t ↦ thetaFieldRHS_def a E κ 0 (thetaOfTau t) (Real.pi / 2 * k)
      rw [heq]
      exact (((((continuous_const.mul (Real.continuous_sin.comp hθ_cont)).mul
        (Real.continuous_cos.comp hθ_cont)).mul continuous_const).add
        ((continuous_const.mul ((Real.continuous_sin.comp hθ_cont).pow 2)).mul
          continuous_const)).sub continuous_const).add
        (continuous_const.mul (Real.continuous_sin.comp hθ_cont)) |>.continuousOn
    have hsign_k := sign_const_on_Ici_of_ne_zero hcont_k (fun t ht ↦ hgrid_nz t k ht)
    refine eventually_not_eq_const_of_deriv_sign hΘ_cont.continuousOn (fun t _ ↦ hΘ t) ?_
    rcases hsign_k with hpos | hneg
    · exact Or.inl fun t ht heq ↦ heq ▸ hpos t ht
    · exact Or.inr fun t ht heq ↦ heq ▸ hneg t ht
  choose T_grid hT_grid_ge hT_grid using hgrid_ev
  obtain ⟨n_lo, hn_lo⟩ := exists_int_lt (Θ 1 / (2 * Real.pi))
  obtain ⟨n_hi_raw, hn_hi⟩ := exists_int_gt ((Θ 1 - Real.pi) / (2 * Real.pi))
  set n_hi : ℤ := max n_lo n_hi_raw
  let m_lo : ℤ := 4 * n_lo
  let m_hi : ℤ := 4 * n_hi + 2
  have hm_ne : (Finset.Icc m_lo m_hi).Nonempty :=
    ⟨m_lo, Finset.mem_Icc.mpr ⟨le_rfl, by dsimp only [m_lo, m_hi]; omega⟩⟩
  set T₀ : ℝ := (Finset.Icc m_lo m_hi).sup' hm_ne T_grid
  have hT₀_ge : 1 ≤ T₀ :=
    (hT_grid_ge m_lo).trans (Finset.le_sup' T_grid
      (Finset.mem_Icc.mpr ⟨le_rfl, by dsimp only [m_lo, m_hi]; omega⟩))
  have hm_lo_lt : Real.pi / 2 * m_lo < Θ 1 := by
    have h1 := (lt_div_iff₀ two_pi_pos).mp hn_lo
    dsimp only [m_lo]; push_cast; linarith
  have hm_hi_gt : Θ 1 < Real.pi / 2 * m_hi := by
    have h1 := (div_lt_iff₀ two_pi_pos).mp hn_hi
    have h2 : (n_hi_raw : ℝ) ≤ (n_hi : ℝ) := by exact_mod_cast le_max_right n_lo n_hi_raw
    dsimp only [m_hi]; push_cast; nlinarith [Real.pi_pos]
  have htrap_wide : ∀ τ ≥ (1 : ℝ), Real.pi / 2 * m_lo < Θ τ ∧ Θ τ < Real.pi / 2 * m_hi := by
    intro τ hτ
    refine ⟨?_, ?_⟩
    · refine barrier_lt_const_of_pos hτ hΘ_cont.continuousOn (fun u _ ↦ hΘ u) ?_ hm_lo_lt
      intro u hu heq
      have hcos_neg := cos_thetaOfTau_neg_of_pos (by linarith [hu.1] : (0 : ℝ) < u)
      have hsin_pos : 0 < Real.sin (thetaOfTau u) :=
        Real.sin_pos_of_pos_of_lt_pi (thetaOfTau_pos u) (thetaOfTau_lt_pi u)
      have harg : Real.pi / 2 * (m_lo : ℝ) = 0 + (n_lo : ℝ) * (2 * Real.pi) := by
        dsimp only [m_lo]; push_cast; ring
      rw [heq, hg_fact, harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_zero, Real.sin_zero]
      nlinarith [mul_pos ha hsin_pos]
    · refine barrier_gt_const_of_neg hτ hΘ_cont.continuousOn (fun u _ ↦ hΘ u) ?_ hm_hi_gt
      intro u hu heq
      have hcos_neg := cos_thetaOfTau_neg_of_pos (by linarith [hu.1] : (0 : ℝ) < u)
      have hsin_pos : 0 < Real.sin (thetaOfTau u) :=
        Real.sin_pos_of_pos_of_lt_pi (thetaOfTau_pos u) (thetaOfTau_lt_pi u)
      have harg : Real.pi / 2 * (m_hi : ℝ) = Real.pi + (n_hi : ℝ) * (2 * Real.pi) := by
        dsimp only [m_hi]; push_cast; ring
      rw [heq, hg_fact, harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_pi, Real.sin_pi]
      nlinarith [mul_pos ha hsin_pos]
  let m : ℤ := ⌊Θ T₀ / (Real.pi / 2)⌋
  have hm_le : Real.pi / 2 * m ≤ Θ T₀ := by
    have h1 := (le_div_iff₀ (half_pos Real.pi_pos)).mp (Int.floor_le (Θ T₀ / (Real.pi / 2)))
    dsimp only [m]; linarith
  have hm_lt_hi : Θ T₀ < Real.pi / 2 * (m + 1) := by
    have h1 := (div_lt_iff₀ (half_pos Real.pi_pos)).mp
      (Int.lt_floor_add_one (Θ T₀ / (Real.pi / 2)))
    dsimp only [m]; linarith
  have hm_mem_Icc : m ∈ Finset.Icc m_lo m_hi ∧ m + 1 ∈ Finset.Icc m_lo m_hi := by
    obtain ⟨w1, w2⟩ := htrap_wide T₀ hT₀_ge
    have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
    have h1 : m_lo ≤ m := by
      have : (m_lo : ℝ) < (m : ℝ) + 1 := by nlinarith
      have : m_lo < m + 1 := by exact_mod_cast this
      omega
    have h2 : m + 1 ≤ m_hi := by
      have : (m : ℝ) < (m_hi : ℝ) := by nlinarith
      have : m < m_hi := by exact_mod_cast this
      omega
    exact ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, h2⟩⟩
  have hm_strict_lo : Real.pi / 2 * m < Θ T₀ :=
    lt_of_le_of_ne hm_le fun heq ↦ hT_grid m T₀ (Finset.le_sup' T_grid hm_mem_Icc.1) heq.symm
  have htrap : ∀ τ ≥ T₀, Real.pi / 2 * m < Θ τ ∧ Θ τ < Real.pi / 2 * (m + 1) := by
    intro τ hτ
    refine ⟨?_, ?_⟩
    · by_contra hnot
      obtain ⟨s, hs, h0⟩ := intermediate_value_Icc' (a := T₀) (b := τ) hτ hΘ_cont.continuousOn
        ⟨not_lt.mp hnot, hm_strict_lo.le⟩
      exact hT_grid m s ((Finset.le_sup' T_grid hm_mem_Icc.1).trans hs.1) h0
    · by_contra hnot
      obtain ⟨s, hs, h0⟩ := intermediate_value_Icc (a := T₀) (b := τ) hτ hΘ_cont.continuousOn
        ⟨hm_lt_hi.le, not_lt.mp hnot⟩
      have h0' : Θ s = Real.pi / 2 * ((m + 1 : ℤ) : ℝ) := by push_cast; exact h0
      exact hT_grid (m + 1) s ((Finset.le_sup' T_grid hm_mem_Icc.2).trans hs.1) h0'
  let ψ : ℝ → ℝ := fun τ ↦
    a * Real.sin (thetaOfTau τ) * Real.cos (Θ τ) + κ * Real.cos (thetaOfTau τ) * Real.sin (Θ τ)
  have hψ_deriv : ∀ τ : ℝ, HasDerivAt ψ
      (-κ * Real.sin (Θ τ) + Real.cos (thetaOfTau τ) * ψ τ +
        (-a * Real.sin (thetaOfTau τ) * Real.sin (Θ τ) +
          κ * Real.cos (thetaOfTau τ) * Real.cos (Θ τ)) *
          thetaFieldRHS a E κ 0 (thetaOfTau τ) (Θ τ)) τ := by
    intro τ
    have hd1 : HasDerivAt (fun t ↦ a * Real.sin (thetaOfTau t) * Real.cos (Θ t))
        (a * (Real.cos (thetaOfTau τ) * Real.sin (thetaOfTau τ)) * Real.cos (Θ τ) +
          a * Real.sin (thetaOfTau τ) * (-Real.sin (Θ τ) *
            thetaFieldRHS a E κ 0 (thetaOfTau τ) (Θ τ))) τ :=
      (((Real.hasDerivAt_sin _).comp τ (hasDerivAt_thetaOfTau τ)).const_mul a).mul
        ((Real.hasDerivAt_cos _).comp τ (hΘ τ))
    have hd2 : HasDerivAt (fun t ↦ κ * Real.cos (thetaOfTau t) * Real.sin (Θ t))
        (κ * (-Real.sin (thetaOfTau τ) * Real.sin (thetaOfTau τ)) * Real.sin (Θ τ) +
          κ * Real.cos (thetaOfTau τ) * (Real.cos (Θ τ) *
            thetaFieldRHS a E κ 0 (thetaOfTau τ) (Θ τ))) τ :=
      (((Real.hasDerivAt_cos _).comp τ (hasDerivAt_thetaOfTau τ)).const_mul κ).mul
        ((Real.hasDerivAt_sin _).comp τ (hΘ τ))
    refine (hd1.add hd2).congr_deriv ?_
    have hcs := Real.sin_sq_add_cos_sq (thetaOfTau τ)
    dsimp only [ψ]
    linear_combination -κ * Real.sin (Θ τ) * hcs
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun t ↦ (hψ_deriv t).continuousAt
  have hψ_at_zero : ∀ τ : ℝ, ψ τ = 0 → HasDerivAt ψ (-κ * Real.sin (Θ τ)) τ ∧
      -κ * Real.sin (Θ τ) ≠ 0 := by
    intro τ hψ0
    have hψ0' : a * Real.sin (thetaOfTau τ) * Real.cos (Θ τ) +
        κ * Real.cos (thetaOfTau τ) * Real.sin (Θ τ) = 0 := hψ0
    have hg0 : thetaFieldRHS a E κ 0 (thetaOfTau τ) (Θ τ) = 0 := by
      rw [hg_fact, hψ0']; ring
    refine ⟨(hψ_deriv τ).congr_deriv (by rw [hψ0, hg0]; ring), fun hsin0 ↦ ?_⟩
    have hs0 : Real.sin (Θ τ) = 0 := (mul_eq_zero.mp hsin0).resolve_left (neg_ne_zero.mpr hκ)
    have hc0 : Real.cos (Θ τ) = 0 := by
      rw [hs0, mul_zero, add_zero] at hψ0'
      have hsin_pos : 0 < Real.sin (thetaOfTau τ) :=
        Real.sin_pos_of_pos_of_lt_pi (thetaOfTau_pos τ) (thetaOfTau_lt_pi τ)
      exact (mul_eq_zero.mp hψ0').resolve_left (mul_ne_zero ha.ne' hsin_pos.ne')
    have hcs := Real.sin_sq_add_cos_sq (Θ τ)
    rw [hs0, hc0] at hcs
    norm_num at hcs
  have hcos_same_sign : ∀ {t₁ t₂ : ℝ}, T₀ ≤ t₁ → T₀ ≤ t₂ →
      0 < Real.cos (Θ t₁) * Real.cos (Θ t₂) := by
    intro t₁ t₂ ht₁ ht₂
    have hcos_nz : ∀ u ≥ T₀, Real.cos (Θ u) ≠ 0 := by
      intro u hu hc0
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc0
      obtain ⟨w1, w2⟩ := htrap u hu
      have hm1 : m < 2 * k + 1 := by
        exact_mod_cast (by nlinarith [Real.pi_pos] : (m : ℝ) < 2 * k + 1)
      have hm2 : 2 * k + 1 < m + 1 := by
        exact_mod_cast (by nlinarith [Real.pi_pos] : 2 * (k : ℝ) + 1 < m + 1)
      omega
    rcases sign_const_on_Ici_of_ne_zero (Real.continuous_cos.comp hΘ_cont).continuousOn hcos_nz with
      hpos | hneg
    · exact mul_pos (hpos t₁ ht₁) (hpos t₂ ht₂)
    · exact mul_pos_of_neg_of_neg (hneg t₁ ht₁) (hneg t₂ ht₂)
  have hsin_prod_of_ψ : ∀ {t₁ t₂ : ℝ}, T₀ ≤ t₁ → T₀ ≤ t₂ → ψ t₁ = 0 → ψ t₂ = 0 →
      0 < Real.sin (Θ t₁) * Real.sin (Θ t₂) := by
    intro t₁ t₂ ht₁ ht₂ h1 h2
    have heq1 : κ * Real.cos (thetaOfTau t₁) * Real.sin (Θ t₁) =
        -(a * Real.sin (thetaOfTau t₁) * Real.cos (Θ t₁)) := by
      change a * Real.sin (thetaOfTau t₁) * Real.cos (Θ t₁) +
        κ * Real.cos (thetaOfTau t₁) * Real.sin (Θ t₁) = 0 at h1; linarith
    have heq2 : κ * Real.cos (thetaOfTau t₂) * Real.sin (Θ t₂) =
        -(a * Real.sin (thetaOfTau t₂) * Real.cos (Θ t₂)) := by
      change a * Real.sin (thetaOfTau t₂) * Real.cos (Θ t₂) +
        κ * Real.cos (thetaOfTau t₂) * Real.sin (Θ t₂) = 0 at h2; linarith
    have hc1 := cos_thetaOfTau_neg_of_pos (by linarith : (0 : ℝ) < t₁)
    have hc2 := cos_thetaOfTau_neg_of_pos (by linarith : (0 : ℝ) < t₂)
    have hs1 : 0 < Real.sin (thetaOfTau t₁) :=
      Real.sin_pos_of_pos_of_lt_pi (thetaOfTau_pos t₁) (thetaOfTau_lt_pi t₁)
    have hs2 : 0 < Real.sin (thetaOfTau t₂) :=
      Real.sin_pos_of_pos_of_lt_pi (thetaOfTau_pos t₂) (thetaOfTau_lt_pi t₂)
    have hden : 0 < κ ^ 2 * (Real.cos (thetaOfTau t₁) * Real.cos (thetaOfTau t₂)) :=
      mul_pos (sq_pos_of_ne_zero hκ) (mul_pos_of_neg_of_neg hc1 hc2)
    have hnum : 0 < a ^ 2 * (Real.sin (thetaOfTau t₁) * Real.sin (thetaOfTau t₂)) *
        (Real.cos (Θ t₁) * Real.cos (Θ t₂)) :=
      mul_pos (mul_pos (sq_pos_of_ne_zero ha.ne') (mul_pos hs1 hs2)) (hcos_same_sign ht₁ ht₂)
    have heq_simp : (κ ^ 2 * (Real.cos (thetaOfTau t₁) * Real.cos (thetaOfTau t₂))) *
        (Real.sin (Θ t₁) * Real.sin (Θ t₂)) =
        a ^ 2 * (Real.sin (thetaOfTau t₁) * Real.sin (thetaOfTau t₂)) *
          (Real.cos (Θ t₁) * Real.cos (Θ t₂)) := by
      calc
        (κ ^ 2 * (Real.cos (thetaOfTau t₁) * Real.cos (thetaOfTau t₂))) *
            (Real.sin (Θ t₁) * Real.sin (Θ t₂))
            = (κ * Real.cos (thetaOfTau t₁) * Real.sin (Θ t₁)) *
                (κ * Real.cos (thetaOfTau t₂) * Real.sin (Θ t₂)) := by ring
        _ = (-(a * Real.sin (thetaOfTau t₁) * Real.cos (Θ t₁))) *
              (-(a * Real.sin (thetaOfTau t₂) * Real.cos (Θ t₂))) := by rw [heq1, heq2]
        _ = _ := by ring
    nlinarith
  have hnext_zero : ∀ {φ : ℝ → ℝ} (hφ_cont : Continuous φ) {t₁ t₂ d₁ : ℝ},
      t₁ < t₂ → φ t₁ = 0 → φ t₂ = 0 → HasDerivAt φ d₁ t₁ → 0 < d₁ →
      ∃ u₀ ∈ Set.Ioc t₁ t₂, φ u₀ = 0 ∧ ∀ d₀ : ℝ, HasDerivAt φ d₀ u₀ → d₀ ≤ 0 := by
    intro φ hφ_cont t₁ t₂ d₁ hlt h1 h2 hd1 hpos1
    have hslope1 := hasDerivAt_iff_tendsto_slope.mp hd1
    have hev1 := (hslope1.mono_left (nhdsWithin_mono t₁ fun _ h ↦
      (Set.mem_Ioi.mp h).ne')).eventually (Ioi_mem_nhds (by linarith : d₁ / 2 < d₁))
    obtain ⟨s, hsl1, hs_gt⟩ := (hev1.and (Ioo_mem_nhdsGT hlt)).exists
    rw [slope_def_field, h1, sub_zero] at hsl1
    have hφs : 0 < φ s := by
      have := mul_pos ((half_pos hpos1).trans hsl1) (sub_pos.mpr hs_gt.1)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hs_gt.1.ne')] at this
    let Z : Set ℝ := { u ∈ Set.Icc s t₂ | φ u = 0 }
    have hZ_ne : Z.Nonempty := ⟨t₂, ⟨hs_gt.2.le, le_rfl⟩, h2⟩
    have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_eq hφ_cont continuous_const)
    set u₀ := sInf Z
    have hu₀_mem : u₀ ∈ Z := hZ_closed.csInf_mem hZ_ne ⟨s, fun _ hu ↦ hu.1.1⟩
    have hsu₀ : s < u₀ := lt_of_le_of_ne hu₀_mem.1.1 fun heq ↦ by
      rw [← heq] at hu₀_mem; linarith [hu₀_mem.2]
    refine ⟨u₀, ⟨hs_gt.1.trans hsu₀, hu₀_mem.1.2⟩, hu₀_mem.2, fun d₀ hdu₀ ↦ ?_⟩
    by_contra hgt_d
    have hpos_u := not_le.mp hgt_d
    have hslope_u := hasDerivAt_iff_tendsto_slope.mp hdu₀
    have hev_l := (hslope_u.mono_left (nhdsWithin_mono u₀ fun _ h ↦
      (Set.mem_Iio.mp h).ne)).eventually (Ioi_mem_nhds (by linarith : d₀ / 2 < d₀))
    obtain ⟨v, hv_sl, hv_ioo⟩ := (hev_l.and (Ioo_mem_nhdsLT hsu₀)).exists
    rw [slope_def_field, hu₀_mem.2, sub_zero] at hv_sl
    have hv_neg : φ v < 0 := by
      have := mul_neg_of_pos_of_neg ((half_pos hpos_u).trans hv_sl) (sub_neg.mpr hv_ioo.2)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hv_ioo.2.ne)] at this
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (a := s) (b := v) hv_ioo.1.le
      hφ_cont.continuousOn ⟨hv_neg.le, hφs.le⟩
    have hz_mem : z ∈ Z := ⟨⟨hz.1, hz.2.trans (hv_ioo.2.le.trans hu₀_mem.1.2)⟩, hz0⟩
    exact absurd (csInf_le (s := Z) ⟨s, fun _ h ↦ h.1.1⟩ hz_mem)
      (not_le_of_gt (hz.2.trans_lt hv_ioo.2))
  have hψ_at_most_once : ∀ t₁ t₂ : ℝ, T₀ ≤ t₁ → t₁ < t₂ → ψ t₁ = 0 → ψ t₂ = 0 → False := by
    intro t₁ t₂ ht₁ hlt h1 h2
    obtain ⟨hd1, hne1⟩ := hψ_at_zero t₁ h1
    rcases hne1.lt_or_gt with hneg1 | hpos1
    · obtain ⟨u₀, hu₀_mem, hu₀_0, hdu₀_le⟩ := hnext_zero hψ_cont.neg hlt
        (by simp [h1]) (by simp [h2]) hd1.neg (neg_pos.mpr hneg1)
      have hψu₀ : ψ u₀ = 0 := neg_eq_zero.mp hu₀_0
      have hd_ge : 0 ≤ -κ * Real.sin (Θ u₀) :=
        neg_nonpos.mp (hdu₀_le _ (hψ_at_zero u₀ hψu₀).1.neg)
      have hsin_u₀ := hsin_prod_of_ψ ht₁ (ht₁.trans hu₀_mem.1.le) h1 hψu₀
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg1.le hd_ge, sq_pos_of_ne_zero hκ]
    · obtain ⟨u₀, hu₀_mem, hψu₀, hdu₀_le⟩ := hnext_zero hψ_cont hlt h1 h2 hd1 hpos1
      have hd_le : -κ * Real.sin (Θ u₀) ≤ 0 := hdu₀_le _ (hψ_at_zero u₀ hψu₀).1
      have hsin_u₀ := hsin_prod_of_ψ ht₁ (ht₁.trans hu₀_mem.1.le) h1 hψu₀
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos1.le hd_le, sq_pos_of_ne_zero hκ]
  have ⟨T₁, hT₁_ge, hnz⟩ : ∃ T₁ ≥ T₀, ∀ τ ≥ T₁,
      thetaFieldRHS a E κ 0 (thetaOfTau τ) (Θ τ) ≠ 0 := by
    by_cases hex : ∃ t₁ ≥ T₀, ψ t₁ = 0
    · obtain ⟨t₁, ht₁, h1⟩ := hex
      refine ⟨t₁ + 1, by linarith, fun τ hτ hg0 ↦ ?_⟩
      have hcos_neg := cos_thetaOfTau_neg_of_pos (by linarith : (0 : ℝ) < τ)
      rw [hg_fact] at hg0
      have hψ2 : ψ τ = 0 := by
        change a * Real.sin (thetaOfTau τ) * Real.cos (Θ τ) +
          κ * Real.cos (thetaOfTau τ) * Real.sin (Θ τ) = 0
        exact (mul_eq_zero.mp hg0).resolve_left (by linarith)
      exact hψ_at_most_once t₁ τ ht₁ (by linarith) h1 hψ2
    · refine ⟨T₀, le_rfl, fun τ hτ hg0 ↦ ?_⟩
      have hcos_neg := cos_thetaOfTau_neg_of_pos (by linarith : (0 : ℝ) < τ)
      rw [hg_fact] at hg0
      exact hex ⟨τ, hτ, (mul_eq_zero.mp hg0).resolve_left (by linarith)⟩
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ thetaFieldRHS a E κ 0 p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ thetaFieldRHS a E κ 0 p.1 p.2) = fun p : ℝ × ℝ ↦
        -2 * a * Real.sin p.1 * Real.cos p.1 * Real.cos p.2 +
          2 * a * E * Real.sin p.1 ^ 2 * Real.sin p.2 - 2 * κ * Real.sin p.2 +
          2 * 0 * Real.sin p.1 :=
      funext fun p ↦ thetaFieldRHS_def a E κ 0 p.1 p.2
    rw [heq]
    have h1 : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.1) := Real.continuous_sin.comp continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.1) := Real.continuous_cos.comp continuous_fst
    have h3 : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.2) := Real.continuous_sin.comp continuous_snd
    have h4 : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.2) := Real.continuous_cos.comp continuous_snd
    exact (((((continuous_const.mul h1).mul h2).mul h4).add
      ((continuous_const.mul (h1.pow 2)).mul h3)).sub (continuous_const.mul h3)).add
      (continuous_const.mul h1)
  exact tendsto_of_bdd_deriv_ne_zero hg_cont hθ_cont tendsto_thetaOfTau_atTop hΘ
    (fun τ hτ ↦ ⟨(htrap τ (hT₁_ge.trans hτ)).1.le, (htrap τ (hT₁_ge.trans hτ)).2.le⟩) hnz

private lemma thetaOfTau_neg (τ : ℝ) : thetaOfTau (-τ) = Real.pi - thetaOfTau τ := by
  have hexp : Real.exp (-τ) = (Real.exp τ)⁻¹ := Real.exp_neg τ
  rw [thetaOfTau_def, thetaOfTau_def, hexp, Real.arctan_inv_of_pos (Real.exp_pos τ)]
  ring

private lemma thetaFieldRHS_pi_sub (a E κ θ y : ℝ) :
    thetaFieldRHS a E κ 0 (Real.pi - θ) y = -thetaFieldRHS a (-E) (-κ) 0 θ y := by
  rw [thetaFieldRHS_def, thetaFieldRHS_def, Real.sin_pi_sub, Real.cos_pi_sub]
  ring

private lemma mem_thetaFlow_I_het (a E κ μ : ℝ) : μ ∈ (thetaFlow a E κ).I := by
  simp

/-- Every interior trajectory of `thetaFlow` along `thetaOfTau` converges to single boundary
equilibria as `τ → -∞` and `τ → +∞` whenever `0 < a` and `κ ≠ 0`. -/
theorem thetaFlow_isHeteroclinic {a E κ : ℝ} (ha : 0 < a) (hκ : κ ≠ 0) :
    IsHeteroclinicCylinderFlow (thetaFlow a E κ) thetaOfTau := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hflow := thetaFlow_hasRightwardFlow a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ
  intro μ _ Θ hΘ
  by_cases hdeg : a * E = κ ∧ (-μ) = 0
  · obtain ⟨hae, hlam0⟩ := hdeg
    have hΘ' : ∀ τ : ℝ, HasDerivAt Θ (thetaFieldRHS a E κ 0 (thetaOfTau τ) (Θ τ)) τ := by
      intro τ
      have h1 := hΘ τ
      rw [thetaFlow_g, hlam0] at h1
      exact h1
    refine ⟨?_, ?_⟩
    · have hΘ_rev : ∀ s : ℝ,
          HasDerivAt (fun t ↦ Θ (-t))
            (thetaFieldRHS a (-E) (-κ) 0 (thetaOfTau s) (Θ (-s))) s := by
        intro s
        refine ((hΘ' (-s)).comp s (hasDerivAt_neg s)).congr_deriv ?_
        rw [thetaOfTau_neg, thetaFieldRHS_pi_sub]
        ring
      obtain ⟨Lm, hLm0, hLm_tend⟩ := degenerate_theta_omega_limit ha
        (neg_ne_zero.mpr hκ) (by linarith) hΘ_rev
      refine ⟨Lm, ?_, ?_⟩
      · rw [thetaFlow_xMinus, thetaFlow_g, hlam0, thetaFieldRHS_at_zero]
        rw [thetaFieldRHS_at_pi] at hLm0
        linarith
      · simpa [Function.comp_def, neg_neg] using hLm_tend.comp tendsto_neg_atBot_atTop
    · obtain ⟨Lp, hLp0, hLp_tend⟩ := degenerate_theta_omega_limit ha hκ hae hΘ'
      refine ⟨Lp, ?_, hLp_tend⟩
      rw [thetaFlow_xPlus, thetaFlow_g, hlam0]
      exact hLp0
  · by_cases hae : a * E = κ
    · have hμ_ne : μ ≠ 0 := fun h0 ↦ hdeg ⟨hae, by simp [h0]⟩
      let J : Set ℝ := if μ < 0 then Set.Iio 0 else Set.Ioi 0
      have hμJ : μ ∈ J := by
        dsimp only [J]
        split_ifs with hlt
        · exact hlt
        · exact lt_of_le_of_ne (not_lt.mp hlt) hμ_ne.symm
      let V' : CylinderVectorField := { thetaFlow a E κ with I := J }
      have hreg' : IsCylinderReg V' :=
        { x_lt := hreg.x_lt, I_nonempty := ⟨μ, hμJ⟩,
          I_convex := by
            change Convex ℝ J
            dsimp only [J]
            split_ifs
            exacts [convex_Iio 0, convex_Ioi 0],
          I_int_nonempty := by
            change (interior J).Nonempty
            dsimp only [J]
            split_ifs
            · rw [isOpen_Iio.interior_eq]; exact ⟨-1, by norm_num⟩
            · rw [isOpen_Ioi.interior_eq]; exact ⟨1, by norm_num⟩,
          f_smooth := hreg.f_smooth,
          g_smooth := fun m _ ↦ hreg.g_smooth m (mem_thetaFlow_I_het a E κ m),
          g_periodic := fun m _ ↦ hreg.g_periodic m (mem_thetaFlow_I_het a E κ m),
          g_contOn := hreg.g_contOn.mono (fun p _ ↦ ⟨mem_thetaFlow_I_het a E κ p.1, mem_univ _⟩),
          g_deriv_y_contOn := hreg.g_deriv_y_contOn.mono
            (fun p _ ↦ ⟨mem_thetaFlow_I_het a E κ p.1, mem_univ _⟩) }
      have hflow' : HasRightwardFlow V' :=
        { f_xMinus := hflow.f_xMinus, f_xPlus := hflow.f_xPlus, f_pos := hflow.f_pos,
          deriv_xMinus_nonneg := hflow.deriv_xMinus_nonneg,
          deriv_xPlus_nonpos := hflow.deriv_xPlus_nonpos }
      have hx' : IsBaseFlow V' thetaOfTau :=
        { hasDeriv := hx.hasDeriv, mem_Ioo := hx.mem_Ioo,
          tendsto_bot := hx.tendsto_bot, tendsto_top := hx.tendsto_top }
      have heq' : HasCylinderEquilibria V' (thetaY0 κ) (thetaNMinus κ)
          (thetaSMinus κ) (thetaSPlus κ) (thetaNPlus κ) :=
        { fund_left := fun m _ ↦ heq.fund_left m (mem_thetaFlow_I_het a E κ m),
          fund_right := fun m _ ↦ heq.fund_right m (mem_thetaFlow_I_het a E κ m),
          eq_left_iff := fun m _ ↦ heq.eq_left_iff m (mem_thetaFlow_I_het a E κ m),
          eq_right_iff := fun m _ ↦ heq.eq_right_iff m (mem_thetaFlow_I_het a E κ m),
          deriv_nMinus_pos := fun m _ ↦ heq.deriv_nMinus_pos m (mem_thetaFlow_I_het a E κ m),
          deriv_sMinus_neg := fun m _ ↦ heq.deriv_sMinus_neg m (mem_thetaFlow_I_het a E κ m),
          deriv_nPlus_neg := fun m _ ↦ heq.deriv_nPlus_neg m (mem_thetaFlow_I_het a E κ m),
          deriv_sPlus_pos := fun m _ ↦ heq.deriv_sPlus_pos m (mem_thetaFlow_I_het a E κ m) }
      have hhet' := thm_verification_of_e hreg' hflow' hx' heq' fun m hm ↦ by
        have hm_ne : -m ≠ 0 := by
          change m ∈ J at hm
          dsimp only [J] at hm
          split_ifs at hm with hlt
          · linarith [show m < 0 from hm]
          · linarith [show 0 < m from hm]
        have hH_eq : nullclineHorizSet V' m = nullclineHorizSet (thetaFlow a E κ) (-(-m)) := by
          rw [neg_neg]; rfl
        have hV_eq : nullclineVertSet V' m = nullclineVertSet (thetaFlow a E κ) (-(-m)) := by
          rw [neg_neg]; rfl
        rw [hH_eq, hV_eq]
        exact thetaFlow_nullclineHoriz_union_vert_finite ha.ne' hκ (Or.inr hm_ne)
      exact hhet' μ hμJ Θ hΘ
    · have hhet := thm_verification_of_e hreg hflow hx heq fun m _ ↦ by
        rw [show m = -(-m) by ring]
        exact thetaFlow_nullclineHoriz_union_vert_finite ha.ne' hκ (Or.inl hae)
      exact hhet μ (mem_thetaFlow_I_het a E κ μ) Θ hΘ

end

end Papers.arxiv_2112_00073
