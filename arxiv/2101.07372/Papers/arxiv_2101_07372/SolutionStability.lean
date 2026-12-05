module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik A Dawi, Jose J Munoz, "Stability
   bounds of a delay visco-elastic rheological model with substrate friction", arXiv:2101.07372
   (v1), https://arxiv.org/abs/2101.07372. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07372.Stability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Exponential Asymptotic Stability of DDE Solutions

This module proves global exponential asymptotic stability of actual solutions `(l, L)` of the
coupled linear delay differential equation system (`MalikMunoz_DDE.tex`, Eq. (7),
``) with initial conditions Eq. (3)–(4) (``) under Proposition 1's
exact stability condition `k₁ + k₂ - γ η - k₁ γ τ > 0` (`MalikMunoz_DDE.tex`, Section 3.1),
via an explicit Lyapunov–Krasovskii functional under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_07372.linearDelaySol_exp_decay_of_stabilityMargin_pos`:
  global exponential decay of `|l t - l₀|` and `|L t - l₀|` when `stabilityMargin > 0`.
- `Papers.arxiv_2101_07372.linearDelaySol_tendsto_steady_state_of_stabilityMargin_pos`:
  convergence `(l(t), L(t)) → (l₀, l₀)` as `t → +∞`.
- `Papers.arxiv_2101_07372.proposition1_ivp_stability`:
  unique existence and asymptotic convergence of the constant-history IVP solution.
- `Papers.arxiv_2101_07372.forcedLinearDelaySol_tendsto_equilibrium_of_stabilityMargin_pos`:
  convergence `(l(t), L(t)) → (l₀ + f / k₁, l₀ + f / k₁)` for the forced linear DDE.
- `Papers.arxiv_2101_07372.proposition1_nonvacuous_witness`:
  concrete non-vacuity witness with nontrivial initial perturbation `l 0 ≠ L 0`.

## Source correspondence

- `MalikMunoz_DDE.tex` Section 2 (``), Section 3.1 (``,
  ``, ``), and Section 3.2.3 (``).

## Formalization Notes

- None.
-/

namespace Papers.arxiv_2101_07372

open MeasureTheory Filter Topology

section LyapunovHelpers

private lemma intervalIntegrable_of_continuousOn_Ici {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable g volume a b := by
  rcases le_total a b with hab | hba
  · exact (hg.mono (fun _ hx ↦ le_trans ha hx.1 :
      Set.Icc a b ⊆ Set.Ici 0)).intervalIntegrable_of_Icc hab
  · exact ((hg.mono (fun _ hx ↦ le_trans hb hx.1 :
      Set.Icc b a ⊆ Set.Ici 0)).intervalIntegrable_of_Icc hba).symm

private lemma moving_integral_eq_sub {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ t) :
    ∫ s in (t - τ)..t, g s =
      (∫ s in (0 : ℝ)..t, g s) - ∫ s in (0 : ℝ)..(t - τ), g s := by
  have h1 := intervalIntegrable_of_continuousOn_Ici hg le_rfl (by linarith : 0 ≤ t - τ)
  have h2 := intervalIntegrable_of_continuousOn_Ici hg (by linarith : 0 ≤ t - τ) (by linarith)
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma continuousOn_primitive_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) :
    ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (Set.Ici 0) := by
  intro x hx
  have hle : (0 : ℝ) ≤ x + 1 := by simp only [Set.mem_Ici] at hx; linarith
  have hint : IntegrableOn g (Set.uIcc 0 (x + 1)) volume := by
    rw [Set.uIcc_of_le hle]
    exact (hg.mono (fun _ hy ↦ hy.1 : Set.Icc 0 (x + 1) ⊆ Set.Ici 0)).integrableOn_Icc
  have hcont := intervalIntegral.continuousOn_primitive_interval hint
  rw [Set.uIcc_of_le hle] at hcont
  have hnhds : Set.Icc (0 : ℝ) (x + 1) ∈ nhdsWithin x (Set.Ici 0) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Iio (x + 1), Iio_mem_nhds (by linarith), fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩
  exact (hcont x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin hnhds

private lemma continuousOn_moving_integral {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun t ↦ ∫ s in (t - τ)..t, g s) (Set.Ici τ) := by
  have hprim := continuousOn_primitive_Ici hg
  have h1 : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (Set.Ici τ) :=
    hprim.mono fun _ ht ↦ le_trans hτ ht
  have h2 : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..(t - τ), g s) (Set.Ici τ) :=
    hprim.comp (continuous_id.sub continuous_const).continuousOn
      fun _ ht ↦ by simp only [Set.mem_Ici] at ht ⊢; linarith
  exact (h1.sub h2).congr fun _ ht ↦ moving_integral_eq_sub hg hτ ht

private lemma hasDerivAt_primitive_Ioi {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, g s) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_continuousOn_Ici hg le_rfl hx.le)
    ((hg.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hg.continuousAt (Ici_mem_nhds hx))

private lemma hasDerivAt_moving_integral {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ < t) :
    HasDerivAt (fun x ↦ ∫ s in (x - τ)..x, g s) (g t - g (t - τ)) t := by
  have h1 := hasDerivAt_primitive_Ioi hg (lt_of_le_of_lt hτ ht)
  have h2 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..(x - τ), g s) (g (t - τ)) t := by
    have hcomp := (hasDerivAt_primitive_Ioi hg (sub_pos.mpr ht)).comp t
      ((hasDerivAt_id t).sub_const τ)
    simpa [Function.comp_def, mul_one] using hcomp
  have hev : (fun x ↦ ∫ s in (x - τ)..x, g s) =ᶠ[nhds t]
      fun x ↦ (∫ s in (0 : ℝ)..x, g s) - ∫ s in (0 : ℝ)..(x - τ), g s := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact moving_integral_eq_sub hg hτ hx.le
  exact (h1.fun_sub h2).congr_of_eventuallyEq hev

private noncomputable def windowI1 (w : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  ∫ s in (t - τ)..t, (w s) ^ 2

private noncomputable def windowI2 (w : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  (∫ s in (t - τ)..t, s * (w s) ^ 2) + (τ - t) * windowI1 w τ t

private lemma windowI1_nonneg {w : ℝ → ℝ} {τ t : ℝ} (hτ : 0 ≤ τ) : 0 ≤ windowI1 w τ t :=
  intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ sq_nonneg (w s)

private lemma windowI2_eq_integral {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Ici 0))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ t) :
    windowI2 w τ t = ∫ s in (t - τ)..t, (s - t + τ) * (w s) ^ 2 := by
  unfold windowI2 windowI1
  have hsq : ContinuousOn (fun s ↦ (w s) ^ 2) (Set.Ici 0) := hw.pow 2
  have hmul : ContinuousOn (fun s ↦ s * (w s) ^ 2) (Set.Ici 0) := continuousOn_id.mul hsq
  have h1 := intervalIntegrable_of_continuousOn_Ici hmul
    (by linarith : 0 ≤ t - τ) (by linarith : 0 ≤ t)
  have h2 := (intervalIntegrable_of_continuousOn_Ici hsq
    (by linarith : 0 ≤ t - τ) (by linarith : 0 ≤ t)).const_mul (τ - t)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

private lemma windowI2_bounds {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Ici 0))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ t) :
    0 ≤ windowI2 w τ t ∧ windowI2 w τ t ≤ τ * windowI1 w τ t := by
  rw [windowI2_eq_integral hw hτ ht]
  refine ⟨intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
      mul_nonneg (by linarith [hs.1]) (sq_nonneg (w s)), ?_⟩
  unfold windowI1
  rw [← intervalIntegral.integral_const_mul]
  have hsq : ContinuousOn (fun s ↦ (w s) ^ 2) (Set.Ici 0) := hw.pow 2
  have hlin : ContinuousOn (fun s ↦ (s - t + τ) * (w s) ^ 2) (Set.Ici 0) :=
    ((continuousOn_id.sub continuousOn_const).add continuousOn_const).mul hsq
  have h1 := intervalIntegrable_of_continuousOn_Ici hlin
    (by linarith : 0 ≤ t - τ) (by linarith : 0 ≤ t)
  have h2 := (intervalIntegrable_of_continuousOn_Ici hsq
    (by linarith : 0 ≤ t - τ) (by linarith : 0 ≤ t)).const_mul τ
  exact intervalIntegral.integral_mono_on (by linarith) h1 h2 fun s hs ↦
    mul_le_mul_of_nonneg_right (by linarith [hs.2]) (sq_nonneg (w s))

private lemma continuousOn_windowI1 {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Ici 0))
    {τ : ℝ} (hτ : 0 ≤ τ) : ContinuousOn (windowI1 w τ) (Set.Ici τ) :=
  continuousOn_moving_integral (hw.pow 2) hτ

private lemma continuousOn_windowI2 {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Ici 0))
    {τ : ℝ} (hτ : 0 ≤ τ) : ContinuousOn (windowI2 w τ) (Set.Ici τ) :=
  (continuousOn_moving_integral (continuousOn_id.mul (hw.pow 2)) hτ).add
    ((continuousOn_const.sub continuousOn_id).mul (continuousOn_windowI1 hw hτ))

private lemma hasDerivAt_windowI1 {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Ici 0))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ < t) :
    HasDerivAt (windowI1 w τ) ((w t) ^ 2 - (w (t - τ)) ^ 2) t :=
  hasDerivAt_moving_integral (hw.pow 2) hτ ht

private lemma hasDerivAt_windowI2 {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Ici 0))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ < t) :
    HasDerivAt (windowI2 w τ) (τ * (w t) ^ 2 - windowI1 w τ t) t := by
  have hmul : ContinuousOn (fun s ↦ s * (w s) ^ 2) (Set.Ici 0) :=
    continuousOn_id.mul (hw.pow 2)
  have h1 := hasDerivAt_moving_integral hmul hτ ht
  have h2 : HasDerivAt (fun x ↦ τ - x) (-1) t := by
    simpa using (hasDerivAt_const t τ).fun_sub (hasDerivAt_id t)
  have h3 : HasDerivAt (windowI2 w τ)
      (t * (w t) ^ 2 - (t - τ) * (w (t - τ)) ^ 2 +
        (-1 * windowI1 w τ t + (τ - t) * ((w t) ^ 2 - (w (t - τ)) ^ 2))) t :=
    h1.fun_add (h2.fun_mul (hasDerivAt_windowI1 hw hτ ht))
  convert h3 using 1; ring

private lemma mul_integral_le_of_quad {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Ici 0))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ t) {a p q : ℝ}
    (hpq : ∀ s, a * w s ≤ p + q * (w s) ^ 2) :
    a * (∫ s in (t - τ)..t, w s) ≤ τ * p + q * windowI1 w τ t := by
  have hw_int := intervalIntegrable_of_continuousOn_Ici hw
    (by linarith : 0 ≤ t - τ) (by linarith : 0 ≤ t)
  have hsq_int : IntervalIntegrable (fun s ↦ (w s) ^ 2) volume (t - τ) t :=
    intervalIntegrable_of_continuousOn_Ici (hw.pow 2)
      (by linarith : 0 ≤ t - τ) (by linarith : 0 ≤ t)
  have h2 : IntervalIntegrable (fun s ↦ p + q * (w s) ^ 2) volume (t - τ) t :=
    intervalIntegrable_const.add (hsq_int.const_mul q)
  have hmono := intervalIntegral.integral_mono_on (by linarith) (hw_int.const_mul a) h2
    fun s _ ↦ hpq s
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hsq_int.const_mul q),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at hmono
  simp only [smul_eq_mul] at hmono
  unfold windowI1; linarith

private lemma mul_integral_le_half_sq {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Ici 0))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ t) (a : ℝ) :
    a * (∫ s in (t - τ)..t, w s) ≤ (τ / 2) * a ^ 2 + (1 / 2) * windowI1 w τ t := by
  have h := mul_integral_le_of_quad hw hτ ht (a := a) (p := (1 / 2) * a ^ 2) (q := 1 / 2)
    fun s ↦ by nlinarith [sq_nonneg (a - w s)]
  linarith

private lemma mul_integral_le_quarter_sq {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Ici 0))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ t) (a : ℝ) :
    a * (∫ s in (t - τ)..t, w s) ≤ (1 / 4) * a ^ 2 + τ * windowI1 w τ t := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp only [sub_zero, intervalIntegral.integral_same, mul_zero, zero_mul, add_zero]
    positivity
  · have h := mul_integral_le_of_quad hw hτ ht (a := a) (p := (1 / (4 * τ)) * a ^ 2) (q := τ)
      fun s ↦ by
        have h4τ : 0 < 4 * τ := by positivity
        have hmul : 4 * τ * (a * w s) ≤ 4 * τ * ((1 / (4 * τ)) * a ^ 2 + τ * (w s) ^ 2) := by
          have hc : 4 * τ * ((1 / (4 * τ)) * a ^ 2) = a ^ 2 := by field_simp [h4τ.ne']
          nlinarith [sq_nonneg (a - 2 * τ * w s)]
        exact le_of_mul_le_mul_left hmul h4τ
    have hconst : τ * ((1 / (4 * τ)) * a ^ 2) = (1 / 4) * a ^ 2 := by
      field_simp [hτ_pos.ne']
    linarith

private lemma shifted_system_derivs {k₁ k₂ η γ τ l₀ : ℝ} (hη : 0 < η) (hτ : 0 ≤ τ)
    {l L : ℝ → ℝ} (hcl : ContinuousOn l (Set.Ici (-τ))) (hcL : ContinuousOn L (Set.Ici (-τ)))
    (hsol : IsLinearDelaySol k₁ k₂ η γ τ l₀ l L) :
    let u : ℝ → ℝ := fun t ↦ l t - l₀
    let v : ℝ → ℝ := fun t ↦ L t - l₀
    let du : ℝ → ℝ := fun t ↦ (-(k₁ + k₂) * u t + k₂ * v t) / η
    ContinuousOn u (Set.Ici 0) ∧
    ContinuousOn du (Set.Ici 0) ∧
    (∀ t > 0, HasDerivAt u (du t) t) ∧
    (∀ t ≥ τ, ∫ s in (t - τ)..t, du s = u t - u (t - τ)) ∧
    (∀ t > τ, HasDerivAt du
      ((-(k₁ + k₂) * du t - γ * η * du (t - τ) - γ * k₁ * u t +
        γ * k₁ * ∫ s in (t - τ)..t, du s) / η) t) := by
  intro u v du
  have hsub_Ici : Set.Ici (0 : ℝ) ⊆ Set.Ici (-τ) := fun _ hx ↦ by
    simp only [Set.mem_Ici] at hx ⊢; linarith
  have hcu : ContinuousOn u (Set.Ici 0) := (hcl.sub continuousOn_const).mono hsub_Ici
  have hcv : ContinuousOn v (Set.Ici 0) := (hcL.sub continuousOn_const).mono hsub_Ici
  have hcdu : ContinuousOn du (Set.Ici 0) :=
    ((continuousOn_const.mul hcu).add (continuousOn_const.mul hcv)).div_const η
  rw [isLinearDelaySol_iff, isForcedLinearDelaySol_iff_hasDerivAt hη.ne'] at hsol
  have hdu_at : ∀ t > 0, HasDerivAt u (du t) t := fun t ht ↦ by
    convert (hsol t ht).1.sub_const l₀ using 1; dsimp only [du, u, v]; ring
  have hdv_at : ∀ t > 0, HasDerivAt v (γ * (u (t - τ) - v (t - τ))) t := fun t ht ↦ by
    convert (hsol t ht).2.sub_const l₀ using 1; dsimp only [u, v]; ring
  have hftc : ∀ t ≥ τ, ∫ s in (t - τ)..t, du s = u t - u (t - τ) := fun t ht ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
      (hcu.mono fun s hs ↦ by simp only [Set.mem_Ici]; linarith [hs.1])
      (fun s hs ↦ hdu_at s (by linarith [hs.1]))
      (intervalIntegrable_of_continuousOn_Ici hcdu (by linarith) (by linarith))
  have hddu : ∀ t > τ, HasDerivAt du
      ((-(k₁ + k₂) * du t - γ * η * du (t - τ) - γ * k₁ * u t +
        γ * k₁ * ∫ s in (t - τ)..t, du s) / η) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_le_of_lt hτ ht
    have hcomb := (((hdu_at t ht_pos).const_mul (-(k₁ + k₂))).fun_add
      ((hdv_at t ht_pos).const_mul k₂)).div_const η
    convert hcomb using 1
    have hrel : k₂ * (u (t - τ) - v (t - τ)) = -η * du (t - τ) - k₁ * u (t - τ) := by
      dsimp only [du]; field_simp [hη.ne']; ring
    have hJ : u (t - τ) = u t - ∫ s in (t - τ)..t, du s := by linarith [hftc t ht.le]
    have hnum : -(k₁ + k₂) * du t + k₂ * (γ * (u (t - τ) - v (t - τ))) =
        -(k₁ + k₂) * du t - γ * η * du (t - τ) - γ * k₁ * u t +
          γ * k₁ * ∫ s in (t - τ)..t, du s := by
      linear_combination γ * hrel - γ * k₁ * hJ
    rw [hnum]
  exact ⟨hcu, hcdu, hdu_at, hftc, hddu⟩

private lemma lyapunov_algebraic_bound {k₁ k₂ η γ τ ε β c₁ c₂ M A₁ : ℝ}
    (hk₁ : 0 < k₁) (hη : 0 < η) (hγ : 0 < γ) (hε_pos : 0 < ε)
    (hM_eq : M = k₁ + k₂ - γ * η - k₁ * γ * τ)
    (hA₁_eq : A₁ = η + γ * η ^ 2 / k₁ + γ * k₁ * τ ^ 2)
    (hεA₁ : ε * A₁ ≤ M / 4) (hβτ : β * τ ≤ M / 4)
    (hc₁_eq : c₁ = γ * η / 2 + ε * (γ * η ^ 2 / k₁))
    (hc₂_eq : c₂ = γ * k₁ / 2 + ε * (γ * k₁ * τ) + β)
    {u du du_del J I₁ : ℝ}
    (hJ1 : du * J ≤ (τ / 2) * du ^ 2 + (1 / 2) * I₁)
    (hJ2 : u * J ≤ (1 / 4) * u ^ 2 + τ * I₁) :
    (-(k₁ + k₂) * du ^ 2 - γ * η * du * du_del + γ * k₁ * (du * J)) +
      ε * (η * du ^ 2 - γ * k₁ * u ^ 2 - γ * η * u * du_del + γ * k₁ * (u * J)) +
      c₁ * (du ^ 2 - du_del ^ 2) + c₂ * (τ * du ^ 2 - I₁) ≤
      -(ε * γ * k₁ / 2) * u ^ 2 - (M / 2) * du ^ 2 - β * I₁ := by
  have hcross1 : -γ * η * du * du_del ≤ (γ * η / 2) * du ^ 2 + (γ * η / 2) * du_del ^ 2 := by
    have hsq : 0 ≤ (γ * η / 2) * (du + du_del) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    linarith
  have hcross2 : -γ * η * u * du_del ≤
      (γ * k₁ / 4) * u ^ 2 + (γ * η ^ 2 / k₁) * du_del ^ 2 := by
    have hsq : 0 ≤ γ * (k₁ * u + 2 * η * du_del) ^ 2 := mul_nonneg hγ.le (sq_nonneg _)
    have h4k₁ : 0 < 4 * k₁ := by positivity
    have hmul : 4 * k₁ * (-γ * η * u * du_del) ≤
        4 * k₁ * ((γ * k₁ / 4) * u ^ 2 + (γ * η ^ 2 / k₁) * du_del ^ 2) := by
      have hc : 4 * k₁ * ((γ * η ^ 2 / k₁) * du_del ^ 2) = 4 * γ * η ^ 2 * du_del ^ 2 := by
        field_simp [hk₁.ne']
      nlinarith
    exact le_of_mul_le_mul_left hmul h4k₁
  have hJ1' := mul_le_mul_of_nonneg_left hJ1 (mul_pos hγ hk₁).le
  have hJ2' := mul_le_mul_of_nonneg_left hJ2 (mul_pos hγ hk₁).le
  have hεV2 := mul_le_mul_of_nonneg_left
    (show η * du ^ 2 - γ * k₁ * u ^ 2 - γ * η * u * du_del + γ * k₁ * (u * J) ≤
        η * du ^ 2 - (γ * k₁ / 2) * u ^ 2 + (γ * η ^ 2 / k₁) * du_del ^ 2 + (γ * k₁ * τ) * I₁ by
      linarith)
    hε_pos.le
  have hcoeff_du :
      -(k₁ + k₂) + γ * η / 2 + γ * k₁ * τ / 2 + ε * η + c₁ + c₂ * τ ≤ -(M / 2) := by
    have hid : -(k₁ + k₂) + γ * η / 2 + γ * k₁ * τ / 2 + ε * η + c₁ + c₂ * τ =
        -M + ε * A₁ + β * τ := by
      rw [hc₁_eq, hc₂_eq, hM_eq, hA₁_eq]; ring
    linarith
  have hdu_sq_term := mul_le_mul_of_nonneg_right hcoeff_du (sq_nonneg du)
  have hsum_id :
      (-(k₁ + k₂) * du ^ 2 + ((γ * η / 2) * du ^ 2 + (γ * η / 2) * du_del ^ 2) +
        γ * k₁ * ((τ / 2) * du ^ 2 + (1 / 2) * I₁)) +
      ε * (η * du ^ 2 - (γ * k₁ / 2) * u ^ 2 + (γ * η ^ 2 / k₁) * du_del ^ 2 +
        (γ * k₁ * τ) * I₁) +
      c₁ * (du ^ 2 - du_del ^ 2) + c₂ * (τ * du ^ 2 - I₁) =
      -(ε * γ * k₁ / 2) * u ^ 2 +
      (-(k₁ + k₂) + γ * η / 2 + γ * k₁ * τ / 2 + ε * η + c₁ + c₂ * τ) * du ^ 2 -
      β * I₁ := by
    rw [hc₁_eq, hc₂_eq]; ring
  linarith

private lemma exp_decay_of_lyapunov_ode {V dV : ℝ → ℝ} {τ lam : ℝ}
    (hV_cont : ContinuousOn V (Set.Ici τ)) (hV_deriv : ∀ t > τ, HasDerivAt V (dV t) t)
    (hode : ∀ t > τ, dV t ≤ -lam * V t) :
    ∀ t ≥ τ, V t ≤ Real.exp (-lam * (t - τ)) * V τ := by
  let W : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * V t
  have hW_cont : ContinuousOn W (Set.Ici τ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hV_cont
  have hW_deriv : ∀ t ∈ interior (Set.Ici τ),
      HasDerivAt W (Real.exp (lam * t) * (lam * V t + dV t)) t := fun t ht ↦ by
    rw [interior_Ici] at ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).exp
    convert hexp.fun_mul (hV_deriv t ht) using 1; ring
  have hW_anti : AntitoneOn W (Set.Ici τ) :=
    antitoneOn_of_deriv_nonpos (convex_Ici τ) hW_cont
      (fun t ht ↦ (hW_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hW_deriv t ht).deriv]; rw [interior_Ici] at ht
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hode t ht]))
  intro t ht
  have hmul := mul_le_mul_of_nonneg_left (hW_anti le_rfl ht ht) (Real.exp_pos (-lam * t)).le
  have h1 : Real.exp (-lam * t) * (Real.exp (lam * t) * V t) = V t := by
    rw [← mul_assoc, ← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero, one_mul]
  have h2 : Real.exp (-lam * t) * (Real.exp (lam * τ) * V τ) =
      Real.exp (-lam * (t - τ)) * V τ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  dsimp only [W] at hmul; linarith

private lemma abs_le_sqrt_exp_of_sq_le {x A B lam s : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hsq : A * x ^ 2 ≤ Real.exp (-lam * s) * B) :
    |x| ≤ Real.sqrt (B / A) * Real.exp (-(lam / 2) * s) := by
  have hx_sq : x ^ 2 ≤ (Real.sqrt (B / A) * Real.exp (-(lam / 2) * s)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hB hA.le), ← Real.exp_nat_mul]
    rw [show (2 : ℕ) * (-(lam / 2) * s) = -lam * s by push_cast; ring, mul_comm (B / A)]
    simpa [mul_div_assoc] using (le_div_iff₀ hA).mpr (by linarith : x ^ 2 * A ≤
      Real.exp (-lam * s) * B)
  have hrhs : 0 ≤ Real.sqrt (B / A) * Real.exp (-(lam / 2) * s) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have h := Real.sqrt_le_sqrt hx_sq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hrhs] at h

private lemma lyapunov_quad_bounds {k₁ k₂ η γ τ ε c₁ c₂ u du I₁ I₂ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hε : 0 < ε) (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (hε_sq : ε ^ 2 * η ≤ (1 / 4) * γ * k₁) (hI1 : 0 ≤ I₁) (hI2_nn : 0 ≤ I₂)
    (hI2_le : I₂ ≤ τ * I₁) :
    let V : ℝ := (1 / 2) * η * du ^ 2 + (1 / 2) * γ * k₁ * u ^ 2 +
      ε * (η * u * du + ((k₁ + k₂) / 2) * u ^ 2) + c₁ * I₁ + c₂ * I₂
    (1 / 4) * η * du ^ 2 + (1 / 4) * γ * k₁ * u ^ 2 ≤ V ∧
    V ≤ ((3 / 4) * γ * k₁ + ε * ((k₁ + k₂) / 2)) * u ^ 2 +
      ((3 / 4) * η) * du ^ 2 + (c₁ + c₂ * τ) * I₁ := by
  intro V
  have h1 := mul_le_mul_of_nonneg_right hε_sq (sq_nonneg u)
  have hcp : 0 ≤ (1 / 4) * η * du ^ 2 + ε * η * u * du + ε ^ 2 * η * u ^ 2 := by
    linarith [mul_nonneg hη.le (sq_nonneg ((1 / 2) * du + ε * u)),
      show η * ((1 / 2) * du + ε * u) ^ 2 =
        (1 / 4) * η * du ^ 2 + ε * η * u * du + ε ^ 2 * η * u ^ 2 by ring]
  have hcm : 0 ≤ (1 / 4) * η * du ^ 2 - ε * η * u * du + ε ^ 2 * η * u ^ 2 := by
    linarith [mul_nonneg hη.le (sq_nonneg ((1 / 2) * du - ε * u)),
      show η * ((1 / 2) * du - ε * u) ^ 2 =
        (1 / 4) * η * du ^ 2 - ε * η * u * du + ε ^ 2 * η * u ^ 2 by ring]
  have hquad : 0 ≤ ε * ((k₁ + k₂) / 2) * u ^ 2 := by positivity
  dsimp only [V]
  exact ⟨by linarith [mul_nonneg hc₁ hI1, mul_nonneg hc₂.le hI2_nn],
    by linarith [mul_le_mul_of_nonneg_left hI2_le hc₂.le]⟩

private lemma lyapunov_deriv_pointwise {k₁ k₂ η γ τ ε c₁ c₂ t du_del J : ℝ}
    {u du I₁ I₂ : ℝ → ℝ} (hη : η ≠ 0) (hu' : HasDerivAt u (du t) t)
    (hdu' : HasDerivAt du
      ((-(k₁ + k₂) * du t - γ * η * du_del - γ * k₁ * u t + γ * k₁ * J) / η) t)
    (hI1' : HasDerivAt I₁ ((du t) ^ 2 - du_del ^ 2) t)
    (hI2' : HasDerivAt I₂ (τ * (du t) ^ 2 - I₁ t) t) :
    HasDerivAt
      (fun s ↦ (1 / 2) * η * (du s) ^ 2 + (1 / 2) * γ * k₁ * (u s) ^ 2 +
        ε * (η * u s * du s + ((k₁ + k₂) / 2) * (u s) ^ 2) + c₁ * I₁ s + c₂ * I₂ s)
      ((-(k₁ + k₂) * (du t) ^ 2 - γ * η * du t * du_del + γ * k₁ * (du t * J)) +
        ε * (η * (du t) ^ 2 - γ * k₁ * (u t) ^ 2 - γ * η * u t * du_del +
          γ * k₁ * (u t * J)) +
        c₁ * ((du t) ^ 2 - du_del ^ 2) + c₂ * (τ * (du t) ^ 2 - I₁ t)) t := by
  have h1 := ((hdu'.pow 2).const_mul ((1 / 2) * η)).fun_add
    ((hu'.pow 2).const_mul ((1 / 2) * γ * k₁))
  have h2 := (((hu'.const_mul η).fun_mul hdu').fun_add
    ((hu'.pow 2).const_mul ((k₁ + k₂) / 2))).const_mul ε
  convert ((h1.fun_add h2).fun_add (hI1'.const_mul c₁)).fun_add (hI2'.const_mul c₂) using 1
  field_simp [hη]; ring

private lemma lyapunov_upper_mul_le {lam V C_u C_du C_I u du I₁ a b c : ℝ}
    (hlam : 0 < lam) (hV : V ≤ C_u * u ^ 2 + C_du * du ^ 2 + C_I * I₁)
    (ha : lam * C_u ≤ a) (hb : lam * C_du ≤ b) (hc : lam * C_I ≤ c) (hI : 0 ≤ I₁) :
    lam * V ≤ a * u ^ 2 + b * du ^ 2 + c * I₁ := by
  linarith [mul_le_mul_of_nonneg_left hV hlam.le, mul_le_mul_of_nonneg_right ha (sq_nonneg u),
    mul_le_mul_of_nonneg_right hb (sq_nonneg du), mul_le_mul_of_nonneg_right hc hI]

end LyapunovHelpers

public section

/-- Global exponential asymptotic stability of every continuous solution `(l, L)` of the unloaded
linear delay differential system under Proposition 1's analytical stability condition
`k₁ + k₂ - γ η - k₁ γ τ > 0`. -/
theorem linearDelaySol_exp_decay_of_stabilityMargin_pos {k₁ k₂ η γ τ l₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hmargin : 0 < stabilityMargin k₁ k₂ η γ τ)
    {l L : ℝ → ℝ} (hcl : ContinuousOn l (Set.Ici (-τ))) (hcL : ContinuousOn L (Set.Ici (-τ)))
    (hsol : IsLinearDelaySol k₁ k₂ η γ τ l₀ l L) :
    ∃ C ≥ 0, ∃ lam > 0, ∀ t ≥ τ,
      |l t - l₀| ≤ C * Real.exp (-lam * (t - τ)) ∧
      |L t - l₀| ≤ C * Real.exp (-lam * (t - τ)) := by
  let u : ℝ → ℝ := fun t ↦ l t - l₀
  let v : ℝ → ℝ := fun t ↦ L t - l₀
  let du : ℝ → ℝ := fun t ↦ (-(k₁ + k₂) * u t + k₂ * v t) / η
  obtain ⟨hcu, hcdu, hdu_at, _, hddu⟩ := shifted_system_derivs hη hτ hcl hcL hsol
  set M : ℝ := stabilityMargin k₁ k₂ η γ τ
  set A₁ : ℝ := η + γ * η ^ 2 / k₁ + γ * k₁ * τ ^ 2
  have hM_pos : 0 < M := hmargin
  have hA₁_pos : 0 < A₁ := by positivity
  set ε : ℝ := min (M / (4 * A₁)) (min (1 / 2) (γ * k₁ / (4 * η)))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hεA₁ : ε * A₁ ≤ M / 4 := by
    have h1 : ε * (4 * A₁) ≤ M := (le_div_iff₀ (by positivity : 0 < 4 * A₁)).mp (min_le_left _ _)
    linarith
  have hε_sq_η : ε ^ 2 * η ≤ (1 / 4) * γ * k₁ := by
    have hle_half : ε ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h1 : ε * (4 * η) ≤ γ * k₁ :=
      (le_div_iff₀ (by positivity : 0 < 4 * η)).mp (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : ε * (ε * η) ≤ (1 / 2) * (γ * k₁ / 4) :=
      mul_le_mul hle_half (by linarith) (by positivity) (by norm_num)
    have hgk : 0 < γ * k₁ := mul_pos hγ hk₁
    linarith [show ε ^ 2 * η = ε * (ε * η) by ring]
  set β : ℝ := M / (4 * (τ + 1))
  have hβ_pos : 0 < β := by positivity
  have hβτ : β * τ ≤ M / 4 := by
    have hτ1 : 0 < τ + 1 := by linarith
    have h1 : τ / (τ + 1) ≤ 1 := (div_le_one hτ1).mpr (by linarith)
    have h2 : β * τ = (M / 4) * (τ / (τ + 1)) := by dsimp only [β]; field_simp [hτ1.ne']
    nlinarith
  set c₁ : ℝ := γ * η / 2 + ε * (γ * η ^ 2 / k₁)
  set c₂ : ℝ := γ * k₁ / 2 + ε * (γ * k₁ * τ) + β
  have hc₁_nn : 0 ≤ c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  let V : ℝ → ℝ := fun t ↦
    (1 / 2) * η * (du t) ^ 2 + (1 / 2) * γ * k₁ * (u t) ^ 2 +
      ε * (η * u t * du t + ((k₁ + k₂) / 2) * (u t) ^ 2) +
      c₁ * windowI1 du τ t + c₂ * windowI2 du τ t
  set C_u : ℝ := (3 / 4) * γ * k₁ + ε * ((k₁ + k₂) / 2)
  set C_du : ℝ := (3 / 4) * η
  set C_I : ℝ := c₁ + c₂ * τ
  have hCu_pos : 0 < C_u := by positivity
  have hCdu_pos : 0 < C_du := by positivity
  have hCI_pos : 0 < C_I := by positivity
  have hV_bounds : ∀ t ≥ τ,
      (1 / 4) * η * (du t) ^ 2 + (1 / 4) * γ * k₁ * (u t) ^ 2 ≤ V t ∧
      V t ≤ C_u * (u t) ^ 2 + C_du * (du t) ^ 2 + C_I * windowI1 du τ t := fun t ht ↦
    lyapunov_quad_bounds hk₁ hk₂ hη hε_pos hc₁_nn hc₂_pos hε_sq_η
      (windowI1_nonneg hτ) (windowI2_bounds hcdu hτ ht).1 (windowI2_bounds hcdu hτ ht).2
  set lam : ℝ := min (ε * γ * k₁ / (2 * C_u)) (min (M / (2 * C_du)) (β / C_I))
  have hlam_pos : 0 < lam := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hlam_u : lam * C_u ≤ ε * γ * k₁ / 2 := by
    have h1 : lam * (2 * C_u) ≤ ε * γ * k₁ :=
      (le_div_iff₀ (by positivity : 0 < 2 * C_u)).mp (min_le_left _ _)
    linarith
  have hlam_du : lam * C_du ≤ M / 2 := by
    have h1 : lam * (2 * C_du) ≤ M :=
      (le_div_iff₀ (by positivity : 0 < 2 * C_du)).mp
        (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  have hlam_I : lam * C_I ≤ β :=
    (le_div_iff₀ hCI_pos).mp (le_trans (min_le_right _ _) (min_le_right _ _))
  let dV : ℝ → ℝ := fun t ↦
    (-(k₁ + k₂) * (du t) ^ 2 - γ * η * du t * du (t - τ) +
        γ * k₁ * (du t * ∫ s in (t - τ)..t, du s)) +
      ε * (η * (du t) ^ 2 - γ * k₁ * (u t) ^ 2 - γ * η * u t * du (t - τ) +
        γ * k₁ * (u t * ∫ s in (t - τ)..t, du s)) +
      c₁ * ((du t) ^ 2 - (du (t - τ)) ^ 2) +
      c₂ * (τ * (du t) ^ 2 - windowI1 du τ t)
  have hV_cont : ContinuousOn V (Set.Ici τ) := by
    have hsub : Set.Ici τ ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦ le_trans hτ hx
    have hcu' : ContinuousOn u (Set.Ici τ) := hcu.mono hsub
    have hcdu' : ContinuousOn du (Set.Ici τ) := hcdu.mono hsub
    exact ((((continuousOn_const.mul (hcdu'.pow 2)).add
      (continuousOn_const.mul (hcu'.pow 2))).add
      (continuousOn_const.mul
        (((continuousOn_const.mul hcu').mul hcdu').add
          (continuousOn_const.mul (hcu'.pow 2))))).add
      (continuousOn_const.mul (continuousOn_windowI1 hcdu hτ))).add
      (continuousOn_const.mul (continuousOn_windowI2 hcdu hτ))
  have hV_deriv : ∀ t > τ, HasDerivAt V (dV t) t := fun t ht ↦
    lyapunov_deriv_pointwise hη.ne' (hdu_at t (lt_of_le_of_lt hτ ht)) (hddu t ht)
      (hasDerivAt_windowI1 hcdu hτ ht) (hasDerivAt_windowI2 hcdu hτ ht)
  have hV_ode : ∀ t > τ, dV t ≤ -lam * V t := fun t ht ↦ by
    have hbound : dV t ≤
        -(ε * γ * k₁ / 2) * (u t) ^ 2 - (M / 2) * (du t) ^ 2 - β * windowI1 du τ t :=
      lyapunov_algebraic_bound hk₁ hη hγ hε_pos (stabilityMargin_apply k₁ k₂ η γ τ) rfl hεA₁ hβτ
        rfl rfl (du_del := du (t - τ)) (mul_integral_le_half_sq hcdu hτ ht.le (du t))
        (mul_integral_le_quarter_sq hcdu hτ ht.le (u t))
    have hlamV := lyapunov_upper_mul_le hlam_pos (hV_bounds t ht.le).2 hlam_u hlam_du hlam_I
      (windowI1_nonneg (w := du) (t := t) hτ)
    linarith
  have hV_exp := exp_decay_of_lyapunov_ode hV_cont hV_deriv hV_ode
  have hVτ_nn : 0 ≤ V τ := le_trans (by positivity) (hV_bounds τ le_rfl).1
  let C₁ : ℝ := Real.sqrt (V τ / ((1 / 4) * γ * k₁))
  let C₂ : ℝ := Real.sqrt (V τ / ((1 / 4) * η))
  let C : ℝ := max C₁ ((η * C₂ + (k₁ + k₂) * C₁) / k₂)
  refine ⟨C, le_trans (Real.sqrt_nonneg _) (le_max_left _ _), lam / 2, by positivity, fun t ht ↦ ?_⟩
  have hlow := (hV_bounds t ht).1
  have hexp := hV_exp t ht
  have hu_le : |u t| ≤ C₁ * Real.exp (-(lam / 2) * (t - τ)) :=
    abs_le_sqrt_exp_of_sq_le (by positivity) hVτ_nn
      (by linarith [show 0 ≤ (1 / 4) * η * (du t) ^ 2 by positivity])
  have hdu_le : |du t| ≤ C₂ * Real.exp (-(lam / 2) * (t - τ)) :=
    abs_le_sqrt_exp_of_sq_le (by positivity) hVτ_nn
      (by linarith [show 0 ≤ (1 / 4) * γ * k₁ * (u t) ^ 2 by positivity])
  have hv_eq : v t = (η * du t + (k₁ + k₂) * u t) / k₂ := by
    dsimp only [du]; field_simp [hη.ne', hk₂.ne']; ring
  have hv_le : |v t| ≤ ((η * C₂ + (k₁ + k₂) * C₁) / k₂) * Real.exp (-(lam / 2) * (t - τ)) := by
    rw [hv_eq, abs_div, abs_of_pos hk₂, div_mul_eq_mul_div]
    refine (div_le_div_iff_of_pos_right hk₂).mpr ?_
    have htri := abs_add_le (η * du t) ((k₁ + k₂) * u t)
    rw [abs_mul, abs_mul, abs_of_pos hη, abs_of_pos (add_pos hk₁ hk₂)] at htri
    linarith [mul_le_mul_of_nonneg_left hdu_le hη.le,
      mul_le_mul_of_nonneg_left hu_le (add_pos hk₁ hk₂).le]
  exact ⟨le_trans hu_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
    le_trans hv_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩

/-- Every continuous solution `(l, L)` of the unloaded linear delay differential system converges
to the steady state `(l₀, l₀)` as `t → +∞` whenever `stabilityMargin k₁ k₂ η γ τ > 0`. -/
theorem linearDelaySol_tendsto_steady_state_of_stabilityMargin_pos {k₁ k₂ η γ τ l₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hmargin : 0 < stabilityMargin k₁ k₂ η γ τ)
    {l L : ℝ → ℝ} (hcl : ContinuousOn l (Set.Ici (-τ))) (hcL : ContinuousOn L (Set.Ici (-τ)))
    (hsol : IsLinearDelaySol k₁ k₂ η γ τ l₀ l L) :
    Tendsto l atTop (nhds l₀) ∧ Tendsto L atTop (nhds l₀) := by
  obtain ⟨C, _, lam, hlam, hbound⟩ :=
    linearDelaySol_exp_decay_of_stabilityMargin_pos hk₁ hk₂ hη hγ hτ hmargin hcl hcL hsol
  have hexp_zero : Tendsto (fun t ↦ C * Real.exp (-lam * (t - τ))) atTop (nhds 0) := by
    have hlin : Tendsto (fun t ↦ -lam * (t - τ)) atTop atBot :=
      (tendsto_atTop_add_const_right atTop (-τ) tendsto_id).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hlam)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul C
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hexp_zero),
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hexp_zero)⟩
  · filter_upwards [eventually_ge_atTop τ] with t ht
    simpa [Real.norm_eq_abs] using (hbound t ht).1
  · filter_upwards [eventually_ge_atTop τ] with t ht
    simpa [Real.norm_eq_abs] using (hbound t ht).2

/-- Full solution-level Proposition 1 stability for the initial-value problem: under
`k₁ + k₂ - γ η - k₁ γ τ > 0` with `τ > 0`, the unloaded linear DDE with constant history
`(l₀, L₀)` on `[-τ, 0]` admits a unique global solution `(l, L)`, and it converges to `(l₀, l₀)`
as `t → +∞`. -/
theorem proposition1_ivp_stability {k₁ k₂ η γ τ l₀ L₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 < τ)
    (hmargin : 0 < stabilityMargin k₁ k₂ η γ τ) :
    ∃! p : (ℝ → ℝ) × (ℝ → ℝ),
      ContinuousOn p.1 (Set.Ici (-τ)) ∧
      ContinuousOn p.2 (Set.Ici (-τ)) ∧
      HasConstantHistory τ l₀ L₀ p.1 p.2 ∧
      IsLinearDelaySol k₁ k₂ η γ τ l₀ p.1 p.2 ∧
      (∀ t < -τ, p.1 t = l₀ ∧ p.2 t = L₀) ∧
      Tendsto p.1 atTop (nhds l₀) ∧
      Tendsto p.2 atTop (nhds l₀) := by
  obtain ⟨p, ⟨hc1, hc2, hhist, hsol, hneg⟩, huniq⟩ :=
    existsUnique_linearDelaySol (k₁ := k₁) (k₂ := k₂) (η := η) (γ := γ) (τ := τ)
      (l₀ := l₀) (L₀ := L₀) hη.ne' hτ
  obtain ⟨hl_lim, hL_lim⟩ :=
    linearDelaySol_tendsto_steady_state_of_stabilityMargin_pos hk₁ hk₂ hη hγ hτ.le hmargin
      hc1 hc2 hsol
  refine ⟨p, ⟨hc1, hc2, hhist, hsol, hneg, hl_lim, hL_lim⟩, ?_⟩
  rintro q ⟨hc1', hc2', hhist', hsol', hneg', _, _⟩
  exact huniq q ⟨hc1', hc2', hhist', hsol', hneg'⟩

/-- Every continuous solution `(l, L)` of the constantly forced linear delay differential system
converges to the shifted equilibrium `(l₀ + f / k₁, l₀ + f / k₁)` as `t → +∞` whenever
`stabilityMargin k₁ k₂ η γ τ > 0`. -/
theorem forcedLinearDelaySol_tendsto_equilibrium_of_stabilityMargin_pos {k₁ k₂ η γ τ l₀ f : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hmargin : 0 < stabilityMargin k₁ k₂ η γ τ)
    {l L : ℝ → ℝ} (hcl : ContinuousOn l (Set.Ici (-τ))) (hcL : ContinuousOn L (Set.Ici (-τ)))
    (hsol : IsForcedLinearDelaySol k₁ k₂ η γ τ l₀ f l L) :
    Tendsto l atTop (nhds (l₀ + f / k₁)) ∧ Tendsto L atTop (nhds (l₀ + f / k₁)) := by
  have hshift := (isForcedLinearDelaySol_iff_shifted hk₁.ne' l L).mp hsol
  obtain ⟨hl_lim, hL_lim⟩ :=
    linearDelaySol_tendsto_steady_state_of_stabilityMargin_pos hk₁ hk₂ hη hγ hτ hmargin
      (hcl.sub continuousOn_const) (hcL.sub continuousOn_const) hshift
  exact ⟨by simpa [sub_add_cancel] using hl_lim.add_const (f / k₁),
    by simpa [sub_add_cancel] using hL_lim.add_const (f / k₁)⟩

/-- Concrete non-vacuity witness for Proposition 1 with nontrivial initial perturbation
`l(0) = 1 ≠ 2 = L(0)` at `(k₁, k₂, η, γ, τ, l₀, L₀) = (2, 5, 1, 1 / 2, 4, 1, 2)`. -/
theorem proposition1_nonvacuous_witness :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 5 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < (1 / 2 : ℝ) ∧ (0 : ℝ) < 4 ∧
    0 < stabilityMargin 2 5 1 (1 / 2) 4 ∧
    ∃ l L : ℝ → ℝ,
      ContinuousOn l (Set.Ici (-4 : ℝ)) ∧
      ContinuousOn L (Set.Ici (-4 : ℝ)) ∧
      HasConstantHistory 4 1 2 l L ∧
      IsLinearDelaySol 2 5 1 (1 / 2) 4 1 l L ∧
      l 0 ≠ L 0 ∧
      Tendsto l atTop (nhds 1) ∧
      Tendsto L atTop (nhds 1) := by
  have hmargin : 0 < stabilityMargin 2 5 1 (1 / 2) 4 := by
    simp only [stabilityMargin_apply]; norm_num
  obtain ⟨⟨l, L⟩, ⟨hcl, hcL, hhist, hsol, _, hl_lim, hL_lim⟩, _⟩ :=
    proposition1_ivp_stability (k₁ := 2) (k₂ := 5) (η := 1) (γ := 1 / 2) (τ := 4)
      (l₀ := 1) (L₀ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hmargin
  have h0 : l 0 ≠ L 0 := by
    obtain ⟨hl0, hL0⟩ := hhist 0 ⟨by norm_num, le_rfl⟩
    dsimp only at hl0 hL0; rw [hl0, hL0]; norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hmargin,
    l, L, hcl, hcL, hhist, hsol, h0, hl_lim, hL_lim⟩

end

end Papers.arxiv_2101_07372
