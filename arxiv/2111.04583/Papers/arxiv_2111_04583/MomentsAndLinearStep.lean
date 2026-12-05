module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.CornerCompatibility
public import Papers.arxiv_2111_04583.MaxwellVolterra
public import Papers.arxiv_2111_04583.RadialElectricEstimate
public import Papers.arxiv_2111_04583.DerivativeEstimates

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Moment Regularity, Stability, Uniform Glassey–Schaeffer Difference, and Vacuum Maxwell Bounds

This module proves the moment regularity and linear Maxwell building blocks for the local-in-time
nonlinear Picard iteration of Jang, Strain, and Wong (`arXiv:2111.04583`) under standard Lean
axioms:

1. `moments_contDiffOn_of_vlasov`: $C^1$ regularity, continuity equation, boundary vanishing, and
   $L^\infty$ bounds on $(\rho, j_r, j_\theta)$ for compactly supported $C^1$ Vlasov solutions.
2. `abs_moments_diff_le`: $L^\infty$ Lipschitz stability of $(\rho, j_r, j_\theta)$ in $f$.
3. `isAzimuthalMaxwellOn_of_linear_maxwell`, `isLinearMaxwellSolutionOn_restrict`,
   `isAzimuthalMaxwellOn_restrict`, `glassey_schaeffer_diff_bound_uniform`:
   short-time restriction and uniform sub-horizon Glassey–Schaeffer $C^0 \to C^1$ difference bound.
4. `vacuum_maxwell_uniform_bounds`: short-horizon vacuum Maxwell solution $(E_{r,\mathrm{vac}},
   E_{\theta,\mathrm{vac}}, B_{\mathrm{vac}})$ with $C^0$ and $C^1$ bounds $M_{\mathrm{vac}},
   L_{\mathrm{vac}}$ depending only on $(r_1, r_2, T, \lambda, E_\theta^0, B^0, E_\theta^b)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Ball integral bounds and $C^1$ moment regularity -/

private lemma abs_integral_ball_le {Rp M : ℝ} (hRp : 0 ≤ Rp)
    {w : Vec2 → ℝ} (hw : Continuous w) (hw_le : ∀ p : Vec2, |w p| ≤ 1)
    {g : Vec2 → ℝ} (hg : Continuous g)
    (hsupp : ∀ p : Vec2, Rp < ‖p‖ → g p = 0)
    (hbd : ∀ p ∈ closedBall (0 : Vec2) Rp, |g p| ≤ M) :
    |∫ p : Vec2, w p * g p| ≤ Real.pi * Rp ^ 2 * M := by
  have hint : Integrable (fun p : Vec2 ↦ w p * g p) volume :=
    integrable_vec2_of_norm_gt (hw.mul hg) hRp fun p hp ↦ by rw [hsupp p hp, mul_zero]
  have hzero_out : ∀ p ∉ closedBall (0 : Vec2) Rp, w p * g p = 0 := fun p hp ↦ by
    have hgt : Rp < ‖p‖ := not_le.mp fun hle ↦
      hp (by simpa only [mem_closedBall, dist_zero_right] using hle)
    rw [hsupp p hgt, mul_zero]
  rw [← Real.norm_eq_abs, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
  have hbd_int := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (s := closedBall (0 : Vec2) Rp)
    (measure_closedBall_lt_top (μ := volume) (x := (0 : Vec2)) (r := Rp))
    (fun p hp ↦ show ‖w p * g p‖ ≤ M by
      rw [Real.norm_eq_abs, abs_mul]
      calc |w p| * |g p| ≤ 1 * M := mul_le_mul (hw_le p) (hbd p hp) (abs_nonneg _) zero_le_one
        _ = M := one_mul M)
  have hvol : volume.real (closedBall (0 : Vec2) Rp) = Real.pi * Rp ^ 2 := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two (0 : Vec2) Rp,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hRp,
      ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  rw [hvol] at hbd_int
  nlinarith

private lemma abs_integral_diff_ball_le_moment {Rp u : ℝ} (hRp : 0 ≤ Rp)
    {w : Vec2 → ℝ} (hw : Continuous w) (hw_le : ∀ p : Vec2, |w p| ≤ 1)
    {g₁ g₂ : Vec2 → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hsupp₁ : ∀ p : Vec2, Rp < ‖p‖ → g₁ p = 0)
    (hsupp₂ : ∀ p : Vec2, Rp < ‖p‖ → g₂ p = 0)
    (hdiff : ∀ p ∈ closedBall (0 : Vec2) Rp, |g₁ p - g₂ p| ≤ u) :
    |(∫ p : Vec2, w p * g₁ p) - ∫ p : Vec2, w p * g₂ p| ≤ Real.pi * Rp ^ 2 * u := by
  have hint₁ : Integrable (fun p : Vec2 ↦ w p * g₁ p) volume :=
    integrable_vec2_of_norm_gt (hw.mul hg₁) hRp fun p hp ↦ by rw [hsupp₁ p hp, mul_zero]
  have hint₂ : Integrable (fun p : Vec2 ↦ w p * g₂ p) volume :=
    integrable_vec2_of_norm_gt (hw.mul hg₂) hRp fun p hp ↦ by rw [hsupp₂ p hp, mul_zero]
  rw [← MeasureTheory.integral_sub hint₁ hint₂]
  have heq : (fun p : Vec2 ↦ w p * g₁ p - w p * g₂ p) = fun p ↦ w p * (g₁ p - g₂ p) :=
    funext fun p ↦ by ring
  rw [heq]
  exact abs_integral_ball_le hRp hw hw_le (hg₁.sub hg₂)
    (fun p hp ↦ by rw [hsupp₁ p hp, hsupp₂ p hp, sub_self]) hdiff

private lemma moment_contDiffOn {r₁ r₂ T₀ Rp : ℝ} (hr : r₁ < r₂) (hT₀ : 0 < T₀) (hRp : 0 ≤ Rp)
    {w : Vec2 → ℝ} (hw : Continuous w) {f : ℝ → ℝ → Vec2 → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hsupp : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ∫ p : Vec2, w p * f q.1 q.2 p) (Icc 0 T₀ ×ˢ Icc r₁ r₂) := by
  let ut : ℝ → ℝ → ℝ := fun t r ↦ ∫ p : Vec2, w p * derivWithin (fun τ ↦ f τ r p) (Icc 0 T₀) t
  let ur : ℝ → ℝ → ℝ := fun t r ↦ ∫ p : Vec2, w p * derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r
  have hut : ContinuousOn (fun q : ℝ × ℝ ↦ ut q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂) := by
    have hdt_c := continuousOn_derivWithin_time_phase hr hT₀ hf_c1
    have hH_c : ContinuousOn (fun z : ℝ × ℝ × Vec2 ↦
        w z.2.2 * derivWithin (fun τ ↦ f τ z.2.1 z.2.2) (Icc 0 T₀) z.1)
        (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ) :=
      (hw.comp continuous_snd.snd).continuousOn.mul hdt_c
    exact continuousOn_integral_vec2_param
      (H := fun t r p ↦ w p * derivWithin (fun τ ↦ f τ r p) (Icc 0 T₀) t)
      hH_c hRp fun t ht r hr_m p hp ↦ by
        have hz := ((hasDerivWithinAt_const t (Icc 0 T₀) (0 : ℝ)).congr
          (fun τ hτ ↦ hsupp τ hτ r hr_m p hp) (hsupp t ht r hr_m p hp)).derivWithin
          (uniqueDiffOn_Icc hT₀ t ht)
        rw [hz, mul_zero]
  have hur : ContinuousOn (fun q : ℝ × ℝ ↦ ur q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂) := by
    have hdr_c := continuousOn_derivWithin_radius_phase hr hT₀ hf_c1
    have hH_c : ContinuousOn (fun z : ℝ × ℝ × Vec2 ↦
        w z.2.2 * derivWithin (fun s ↦ f z.1 s z.2.2) (Icc r₁ r₂) z.2.1)
        (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ) :=
      (hw.comp continuous_snd.snd).continuousOn.mul hdr_c
    exact continuousOn_integral_vec2_param
      (H := fun t r p ↦ w p * derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r)
      hH_c hRp fun t ht r hr_m p hp ↦ by
        have hz := ((hasDerivWithinAt_const r (Icc r₁ r₂) (0 : ℝ)).congr
          (fun s hs ↦ hsupp t ht s hs p hp) (hsupp t ht r hr_m p hp)).derivWithin
          (uniqueDiffOn_Icc hr r hr_m)
        rw [hz, mul_zero]
  exact contDiffOn_one_rect_of_partials hT₀ hr hut hur
    (fun t ht r hr_m ↦ hasDerivWithinAt_time_moment hT₀ hw hf_c1 hRp hsupp ht hr_m)
    (fun t ht r hr_m ↦ hasDerivWithinAt_radius_moment hr hw hf_c1 hRp hsupp ht hr_m)

/-- Moment regularity, continuity equation, boundary vanishing, and $L^\infty$ bounds for a
compactly supported $C^1$ Vlasov solution on $[0, T_0] \times [r_1, r_2]$. -/
theorem moments_contDiffOn_of_vlasov {r₁ r₂ T₀ Rp M_f : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT₀ : 0 < T₀) (hRp : 0 ≤ Rp) (_hMf : 0 ≤ M_f)
    {Bext : ℝ → ℝ → ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T₀ Bext f Er Eθ B)
    (hsupp : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbd_f : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f t r p| ≤ M_f)
    (hbdry : ∀ t ∈ Icc 0 T₀, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ chargeDensity f q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂) ∧
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ radialCurrent f q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂) ∧
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ angularCurrent f q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂) ∧
    (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ chargeDensity f τ r) (Icc 0 T₀) t +
        (1 / r) * derivWithin (fun s ↦ s * radialCurrent f t s) (Icc r₁ r₂) r = 0) ∧
    (∀ t ∈ Icc 0 T₀, radialCurrent f t r₁ = 0 ∧ radialCurrent f t r₂ = 0) ∧
    (∀ t ∈ Icc 0 T₀, angularCurrent f t r₁ = 0 ∧ angularCurrent f t r₂ = 0) ∧
    (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      |chargeDensity f t r| ≤ Real.pi * Rp ^ 2 * M_f ∧
      |radialCurrent f t r| ≤ Real.pi * Rp ^ 2 * M_f ∧
      |angularCurrent f t r| ≤ Real.pi * Rp ^ 2 * M_f) := by
  have hf_c1 := (isVlasovSolutionOn_def r₁ r₂ T₀ Bext f Er Eθ B ▸ hvlasov).1
  have hρ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ chargeDensity f q.1 q.2)
      (Icc 0 T₀ ×ˢ Icc r₁ r₂) :=
    (moment_contDiffOn hr hT₀ hRp (w := fun _ ↦ (1 : ℝ)) continuous_const hf_c1 hsupp).congr
      fun q _ ↦ by simp [chargeDensity_apply]
  have hJr_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ radialCurrent f q.1 q.2)
      (Icc 0 T₀ ×ˢ Icc r₁ r₂) :=
    (moment_contDiffOn hr hT₀ hRp contDiff_relVelR.continuous hf_c1 hsupp).congr
      fun q _ ↦ by simp [radialCurrent_apply]
  have hJθ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ angularCurrent f q.1 q.2)
      (Icc 0 T₀ ×ˢ Icc r₁ r₂) :=
    (moment_contDiffOn hr hT₀ hRp contDiff_relVelTheta.continuous hf_c1 hsupp).congr
      fun q _ ↦ by simp [angularCurrent_apply]
  refine ⟨hρ_c1, hJr_c1, hJθ_c1,
    chargeDensity_continuity_eq hr₁ hr hT₀ hvlasov ⟨Rp, hRp, hsupp⟩,
    fun t ht ↦ ⟨by simp [radialCurrent_apply, (hbdry t ht · |>.1)],
      by simp [radialCurrent_apply, (hbdry t ht · |>.2)]⟩,
    fun t ht ↦ ⟨by simp [angularCurrent_apply, (hbdry t ht · |>.1)],
      by simp [angularCurrent_apply, (hbdry t ht · |>.2)]⟩,
    fun t ht r hr_m ↦ ?_⟩
  have hslice_c : Continuous (fun p : Vec2 ↦ f t r p) :=
    continuousOn_univ.mp (hf_c1.continuousOn.comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun p _ ↦ ⟨ht, hr_m, mem_univ p⟩)
  refine ⟨?_, ?_, ?_⟩
  · simpa [chargeDensity_apply, one_mul] using
      abs_integral_ball_le (w := fun _ ↦ (1 : ℝ)) hRp continuous_const (fun _ ↦ by norm_num)
        hslice_c (hsupp t ht r hr_m) (fun p _ ↦ hbd_f t ht r hr_m p)
  · rw [radialCurrent_apply]
    exact abs_integral_ball_le hRp contDiff_relVelR.continuous abs_relVelR_le_one
      hslice_c (hsupp t ht r hr_m) (fun p _ ↦ hbd_f t ht r hr_m p)
  · rw [angularCurrent_apply]
    exact abs_integral_ball_le hRp contDiff_relVelTheta.continuous abs_relVelTheta_le_one
      hslice_c (hsupp t ht r hr_m) (fun p _ ↦ hbd_f t ht r hr_m p)

/-- Quantitative $L^\infty$ difference bound for macroscopic moments $(\rho, j_r, j_\theta)$
between two compactly supported continuous distribution functions $f_1, f_2$. -/
theorem abs_moments_diff_le {r₁ r₂ T₀ Rp df : ℝ} (hRp : 0 ≤ Rp)
    {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ}
    (hf₁_c : ContinuousOn (fun z : ℝ × ℝ × Vec2 ↦ f₁ z.1 z.2.1 z.2.2)
      (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hf₂_c : ContinuousOn (fun z : ℝ × ℝ × Vec2 ↦ f₂ z.1 z.2.1 z.2.2)
      (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hsupp₁ : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0)
    (hsupp₂ : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0)
    (hdiff : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p - f₂ t r p| ≤ df) :
    ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      |chargeDensity f₁ t r - chargeDensity f₂ t r| ≤ Real.pi * Rp ^ 2 * df ∧
      |radialCurrent f₁ t r - radialCurrent f₂ t r| ≤ Real.pi * Rp ^ 2 * df ∧
      |angularCurrent f₁ t r - angularCurrent f₂ t r| ≤ Real.pi * Rp ^ 2 * df := by
  intro t ht r hr_m
  have hs₁ : Continuous (fun p : Vec2 ↦ f₁ t r p) :=
    continuousOn_univ.mp (hf₁_c.comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun p _ ↦ ⟨ht, hr_m, mem_univ p⟩)
  have hs₂ : Continuous (fun p : Vec2 ↦ f₂ t r p) :=
    continuousOn_univ.mp (hf₂_c.comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun p _ ↦ ⟨ht, hr_m, mem_univ p⟩)
  refine ⟨?_, ?_, ?_⟩
  · simpa [chargeDensity_apply, one_mul] using
      abs_integral_diff_ball_le_moment (w := fun _ ↦ (1 : ℝ)) hRp continuous_const
        (fun _ ↦ by norm_num) hs₁ hs₂ (hsupp₁ t ht r hr_m) (hsupp₂ t ht r hr_m)
        (fun p _ ↦ hdiff t ht r hr_m p)
  · rw [radialCurrent_apply, radialCurrent_apply]
    exact abs_integral_diff_ball_le_moment hRp contDiff_relVelR.continuous abs_relVelR_le_one
      hs₁ hs₂ (hsupp₁ t ht r hr_m) (hsupp₂ t ht r hr_m) (fun p _ ↦ hdiff t ht r hr_m p)
  · rw [angularCurrent_apply, angularCurrent_apply]
    exact abs_integral_diff_ball_le_moment hRp contDiff_relVelTheta.continuous
      abs_relVelTheta_le_one hs₁ hs₂ (hsupp₁ t ht r hr_m) (hsupp₂ t ht r hr_m)
      (fun p _ ↦ hdiff t ht r hr_m p)

/-! ### 2. Restriction, uniform Glassey–Schaeffer difference, and vacuum Maxwell bounds -/

/-- Any linear Maxwell solution driven by `(chargeDensity f, radialCurrent f, angularCurrent f)`
satisfies `IsAzimuthalMaxwellOn`. -/
theorem isAzimuthalMaxwellOn_of_linear_maxwell {r₁ r₂ T : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {ρ Jr Er Eθ B : ℝ → ℝ → ℝ}
    (hlin : IsLinearMaxwellSolutionOn r₁ r₂ T ρ Jr (angularCurrent f) Er Eθ B) :
    IsAzimuthalMaxwellOn r₁ r₂ T f Eθ B := by
  rw [isLinearMaxwellSolutionOn_iff] at hlin
  rw [isAzimuthalMaxwellOn_iff]
  exact ⟨hlin.2.1, hlin.2.2.1, hlin.2.2.2.2.2.1, hlin.2.2.2.2.2.2⟩

/-- Restricting a linear Maxwell solution from `[0, T]` to `[0, s]` (`0 < s ≤ T`). -/
theorem isLinearMaxwellSolutionOn_restrict {r₁ r₂ T s : ℝ} (hr : r₁ < r₂)
    (hs_pos : 0 < s) (hs_le : s ≤ T) {ρ Jr Jθ Er Eθ B : ℝ → ℝ → ℝ}
    (hsol : IsLinearMaxwellSolutionOn r₁ r₂ T ρ Jr Jθ Er Eθ B) :
    IsLinearMaxwellSolutionOn r₁ r₂ s ρ Jr Jθ Er Eθ B := by
  have hT : 0 < T := hs_pos.trans_le hs_le
  obtain ⟨hEr, hEθ, hB, hG, hAr, hAθ, hFar⟩ := isLinearMaxwellSolutionOn_iff.mp hsol
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs_le
  have hprod : Icc 0 s ×ˢ Icc r₁ r₂ ⊆ Icc 0 T ×ˢ Icc r₁ r₂ := Set.prod_mono hsub Subset.rfl
  have hdt_eq : ∀ {τ r : ℝ}, τ ∈ Icc 0 s → r ∈ Icc r₁ r₂ →
      ∀ {g : ℝ → ℝ → ℝ}, ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
      derivWithin (fun u ↦ g u r) (Icc 0 s) τ = derivWithin (fun u ↦ g u r) (Icc 0 T) τ :=
    fun {τ r} hτ hr_m {g} hg ↦ by
      have hd := hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hg (hsub hτ) hr_m
      exact (hd.mono hsub).derivWithin (uniqueDiffOn_Icc hs_pos τ hτ)
  refine isLinearMaxwellSolutionOn_iff.mpr ⟨hEr.mono hprod, hEθ.mono hprod, hB.mono hprod,
    fun τ hτ r hr_m ↦ hG τ (hsub hτ) r hr_m,
    fun τ hτ r hr_m ↦ by rw [hdt_eq hτ hr_m hEr]; exact hAr τ (hsub hτ) r hr_m,
    fun τ hτ r hr_m ↦ by rw [hdt_eq hτ hr_m hEθ]; exact hAθ τ (hsub hτ) r hr_m,
    fun τ hτ r hr_m ↦ by rw [hdt_eq hτ hr_m hB]; exact hFar τ (hsub hτ) r hr_m⟩

/-- Restricting an azimuthal Maxwell solution from `[0, T]` to `[0, s]` (`0 < s ≤ T`). -/
theorem isAzimuthalMaxwellOn_restrict {r₁ r₂ T s : ℝ} (hr : r₁ < r₂)
    (hs_pos : 0 < s) (hs_le : s ≤ T) {f : ℝ → ℝ → Vec2 → ℝ} {Eθ B : ℝ → ℝ → ℝ}
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T f Eθ B) :
    IsAzimuthalMaxwellOn r₁ r₂ s f Eθ B := by
  have hT : 0 < T := hs_pos.trans_le hs_le
  rw [isAzimuthalMaxwellOn_iff] at hm ⊢
  obtain ⟨hEθ, hB, hAθ, hFar⟩ := hm
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs_le
  have hprod : Icc 0 s ×ˢ Icc r₁ r₂ ⊆ Icc 0 T ×ˢ Icc r₁ r₂ := Set.prod_mono hsub Subset.rfl
  have hdt_eq : ∀ {τ r : ℝ}, τ ∈ Icc 0 s → r ∈ Icc r₁ r₂ →
      ∀ {g : ℝ → ℝ → ℝ}, ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
      derivWithin (fun u ↦ g u r) (Icc 0 s) τ = derivWithin (fun u ↦ g u r) (Icc 0 T) τ :=
    fun {τ r} hτ hr_m {g} hg ↦ by
      have hd := hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hg (hsub hτ) hr_m
      exact (hd.mono hsub).derivWithin (uniqueDiffOn_Icc hs_pos τ hτ)
  refine ⟨hEθ.mono hprod, hB.mono hprod,
    fun τ hτ r hr_m ↦ by rw [hdt_eq hτ hr_m hEθ]; exact hAθ τ (hsub hτ) r hr_m,
    fun τ hτ r hr_m ↦ by rw [hdt_eq hτ hr_m hB]; exact hFar τ (hsub hτ) r hr_m⟩

/-- Uniform sub-horizon Glassey–Schaeffer difference bound for $T' \in (0, T]$ with constant
$C_{\mathrm{GS}} \ge 0$ depending only on $(r_1, r_2, T, R_p, M_f, M_{E,\mathrm{in}},
M_{B,\mathrm{in}})$. -/
theorem glassey_schaeffer_diff_bound_uniform {r₁ r₂ T Rp Mf ME_in MB_in : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hRp : 0 ≤ Rp)
    (hMf : 0 ≤ Mf) (hME : 0 ≤ ME_in) (hMB : 0 ≤ MB_in) :
    ∃ C_GS ≥ 0,
      ∀ {T' df dE_in dB_in M_EB : ℝ},
        0 < T' → T' ≤ T →
        0 ≤ df → 0 ≤ dE_in → 0 ≤ dB_in → 0 ≤ M_EB →
        ∀ {Bext f₁_Er f₁_Eθ f₁_B f₂_Er f₂_Eθ f₂_B Eθ₁ B₁ Eθ₂ B₂ : ℝ → ℝ → ℝ}
          {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ},
          IsVlasovSolutionOn r₁ r₂ T' Bext f₁ f₁_Er f₁_Eθ f₁_B →
          IsVlasovSolutionOn r₁ r₂ T' Bext f₂ f₂_Er f₂_Eθ f₂_B →
          IsAzimuthalMaxwellOn r₁ r₂ T' f₁ Eθ₁ B₁ →
          IsAzimuthalMaxwellOn r₁ r₂ T' f₂ Eθ₂ B₂ →
          (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0) →
          (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0) →
          (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p| ≤ Mf) →
          (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p - f₂ t r p| ≤ df) →
          (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |f₂_Er t r| ≤ ME_in ∧ |f₂_Eθ t r| ≤ ME_in) →
          (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |f₂_B t r + Bext t r| ≤ MB_in) →
          (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
            |f₁_Er t r - f₂_Er t r| ≤ dE_in ∧ |f₁_Eθ t r - f₂_Eθ t r| ≤ dE_in) →
          (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |f₁_B t r - f₂_B t r| ≤ dB_in) →
          (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
            |Eθ₁ t r - Eθ₂ t r| ≤ M_EB ∧ |B₁ t r - B₂ t r| ≤ M_EB) →
          (∀ s ∈ Icc r₁ r₂, Eθ₁ 0 s = Eθ₂ 0 s ∧ B₁ 0 s = B₂ 0 s) →
          (∀ s ∈ Icc 0 T', Eθ₁ s r₁ = Eθ₂ s r₁ ∧ Eθ₁ s r₂ = Eθ₂ s r₂) →
          ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
            let A : ℝ := M_EB + df + dE_in + dB_in
            |derivWithin (fun s ↦ Eθ₁ t s - Eθ₂ t s) (Icc r₁ r₂) r| ≤ C_GS * A ∧
            |derivWithin (fun s ↦ B₁ t s - B₂ t s) (Icc r₁ r₂) r| ≤ C_GS * A ∧
            |derivWithin (fun τ ↦ Eθ₁ τ r - Eθ₂ τ r) (Icc 0 T') t| ≤ C_GS * A ∧
            |derivWithin (fun τ ↦ B₁ τ r - B₂ τ r) (Icc 0 T') t| ≤ C_GS * A := by
  obtain ⟨C_GS, hC_nn, hbound⟩ :=
    glassey_schaeffer_deriv_char_bound_uniform hr₁ hr hT hRp hMf hME hMB
  refine ⟨C_GS, hC_nn, fun {T' df dE_in dB_in M_EB} hT' hT'_le hdf hdE hdB hM_EB Bext f₁_Er
      f₁_Eθ f₁_B f₂_Er f₂_Eθ f₂_B Eθ₁ B₁ Eθ₂ B₂ f₁ f₂ hv₁ hv₂ hm₁ hm₂ hsupp₁ hsupp₂ hbd_f₁
      hbd_df hbd_E₂ hbd_B₂ hbd_dE hbd_dB hEB_bd hinit_eq hbdy_eq t ht r hr_m ↦ ?_⟩
  have hv₁_r := hv₁; have hv₂_r := hv₂
  rw [isVlasovSolutionOn_def] at hv₁_r hv₂_r
  have hm_sub := isAzimuthalMaxwellOn_sub hr hT' hRp hv₁_r.1.continuousOn hv₂_r.1.continuousOn
    hsupp₁ hsupp₂ hm₁ hm₂
  have hinit_zero : ∀ s ∈ Icc r₁ r₂,
      |derivWithin (charPlus (fun τ y ↦ Eθ₁ τ y - Eθ₂ τ y) (fun τ y ↦ B₁ τ y - B₂ τ y) 0)
        (Icc r₁ r₂) s| ≤ 0 ∧
      |derivWithin (charMinus (fun τ y ↦ Eθ₁ τ y - Eθ₂ τ y) (fun τ y ↦ B₁ τ y - B₂ τ y) 0)
        (Icc r₁ r₂) s| ≤ 0 := fun s hs ↦ by
    have hzp : EqOn (charPlus (fun τ y ↦ Eθ₁ τ y - Eθ₂ τ y) (fun τ y ↦ B₁ τ y - B₂ τ y) 0)
        (fun _ ↦ 0) (Icc r₁ r₂) := fun y hy ↦ by
      rw [charPlus_apply, sub_eq_zero.mpr (hinit_eq y hy).1, sub_eq_zero.mpr (hinit_eq y hy).2]
      ring
    have hzm : EqOn (charMinus (fun τ y ↦ Eθ₁ τ y - Eθ₂ τ y) (fun τ y ↦ B₁ τ y - B₂ τ y) 0)
        (fun _ ↦ 0) (Icc r₁ r₂) := fun y hy ↦ by
      rw [charMinus_apply, sub_eq_zero.mpr (hinit_eq y hy).1, sub_eq_zero.mpr (hinit_eq y hy).2]
      ring
    have hconst_d : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc r₁ r₂) s = 0 :=
      (hasDerivWithinAt_const s (Icc r₁ r₂) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hr s hs)
    rw [derivWithin_congr hzp (hzp hs), derivWithin_congr hzm (hzm hs), hconst_d, abs_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hbdy_zero : ∀ s ∈ Icc 0 T',
      |derivWithin (fun τ ↦ Eθ₁ τ r₁ - Eθ₂ τ r₁) (Icc 0 T') s| ≤ 0 ∧
      |derivWithin (fun τ ↦ Eθ₁ τ r₂ - Eθ₂ τ r₂) (Icc 0 T') s| ≤ 0 := fun s hs ↦ by
    have hz1 : EqOn (fun τ ↦ Eθ₁ τ r₁ - Eθ₂ τ r₁) (fun _ ↦ 0) (Icc 0 T') :=
      fun τ hτ ↦ sub_eq_zero.mpr (hbdy_eq τ hτ).1
    have hz2 : EqOn (fun τ ↦ Eθ₁ τ r₂ - Eθ₂ τ r₂) (fun _ ↦ 0) (Icc 0 T') :=
      fun τ hτ ↦ sub_eq_zero.mpr (hbdy_eq τ hτ).2
    have hconst_d : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T') s = 0 :=
      (hasDerivWithinAt_const s (Icc 0 T') (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hT' s hs)
    rw [derivWithin_congr hz1 (hz1 hs), derivWithin_congr hz2 (hz2 hs), hconst_d, abs_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hres := hbound hT' hT'_le hdf hdE hdB hM_EB le_rfl le_rfl hv₁ hv₂ hm_sub
    hsupp₁ hsupp₂ hbd_f₁ hbd_df hbd_E₂ hbd_B₂ hbd_dE hbd_dB hEB_bd hinit_zero hbdy_zero t ht r hr_m
  dsimp only at hres
  have hA_eq : 0 + 0 + M_EB + df + dE_in + dB_in = M_EB + df + dE_in + dB_in := by ring
  rw [hA_eq] at hres
  exact ⟨hres.2.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩

/-- Fixed short-horizon vacuum Maxwell solution `(Er_vac, Eθ_vac, B_vac)` on
`[0, T_max] × [r₁, r₂]` (`T_max := min T (min ((r₂ - r₁) / 2) (r₁ / 4))`) with uniform $C^0$ and
$C^1$ bounds depending only on `(r₁, r₂, T, lam, Eθ₀, B₀, Eb)`. -/
theorem vacuum_maxwell_uniform_bounds {r₁ r₂ T lam : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    {Eθ₀ B₀ : ℝ → ℝ} {Eb : ℝ → ℝ → ℝ}
    (hEθ₀ : ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂)) (hB₀ : ContDiffOn ℝ 1 B₀ (Icc r₁ r₂))
    (hEb₁ : ContDiffOn ℝ 1 (fun t ↦ Eb t r₁) (Icc 0 T))
    (hEb₂ : ContDiffOn ℝ 1 (fun t ↦ Eb t r₂) (Icc 0 T))
    (hcompat : HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb) :
    let T_max : ℝ := min T (min ((r₂ - r₁) / 2) (r₁ / 4))
    0 < T_max ∧
    ∃ (Eθ_vac B_vac : ℝ → ℝ → ℝ) (M_vac L_vac : ℝ),
      0 ≤ M_vac ∧ 0 ≤ L_vac ∧
      IsLinearMaxwellSolutionOn r₁ r₂ T_max (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (linearRadialElectric r₁ lam (fun _ _ ↦ 0)) Eθ_vac B_vac ∧
      (∀ r ∈ Icc r₁ r₂, Eθ_vac 0 r = Eθ₀ r) ∧
      (∀ r ∈ Icc r₁ r₂, B_vac 0 r = B₀ r) ∧
      (∀ t ∈ Icc 0 T_max, Eθ_vac t r₁ = Eb t r₁ ∧ Eθ_vac t r₂ = Eb t r₂) ∧
      (∀ t ∈ Icc 0 T_max, ∀ r ∈ Icc r₁ r₂,
        |Eθ_vac t r| ≤ M_vac ∧ |B_vac t r| ≤ M_vac ∧
        |derivWithin (Eθ_vac t) (Icc r₁ r₂) r| ≤ L_vac ∧
        |derivWithin (B_vac t) (Icc r₁ r₂) r| ≤ L_vac ∧
        |derivWithin (fun τ ↦ Eθ_vac τ r) (Icc 0 T_max) t| ≤ L_vac ∧
        |derivWithin (fun τ ↦ B_vac τ r) (Icc 0 T_max) t| ≤ L_vac) := by
  intro T_max
  have hT_max_pos : 0 < T_max :=
    lt_min hT (lt_min (half_pos (sub_pos.mpr hr)) (by positivity))
  have hT_max_le_T : T_max ≤ T := min_le_left _ _
  have hT_max_le_step : T_max ≤ min ((r₂ - r₁) / 2) (r₁ / 4) := min_le_right _ _
  have h0_c1 : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (Icc 0 T_max ×ˢ Icc r₁ r₂) :=
    contDiffOn_const
  have hcont_zero : ∀ t ∈ Icc 0 T_max, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T_max) t +
        (1 / r) * derivWithin (fun s ↦ s * (0 : ℝ)) (Icc r₁ r₂) r = 0 := fun t ht r hr_m ↦ by
    have hd1 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T_max) t = 0 :=
      (hasDerivWithinAt_const t (Icc 0 T_max) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Icc hT_max_pos t ht)
    have hd2 : derivWithin (fun s ↦ s * (0 : ℝ)) (Icc r₁ r₂) r = 0 := by
      simp_rw [mul_zero]
      exact (hasDerivWithinAt_const r (Icc r₁ r₂) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hr r hr_m)
    rw [hd1, hd2, mul_zero, add_zero]
  obtain ⟨Eθ_vac, B_vac, hlin, _, hEθ₀_eq, hB₀_eq, hEb_eq⟩ :=
    exists_linear_maxwell_ibvp_solution (lam := lam) (ρ := fun _ _ ↦ (0 : ℝ))
      (Jr := fun _ _ ↦ (0 : ℝ)) (Jθ := fun _ _ ↦ (0 : ℝ))
      hr₁ hr hT_max_pos hT_max_le_step hEθ₀ hB₀
      (hEb₁.mono (Icc_subset_Icc_right hT_max_le_T))
      (hEb₂.mono (Icc_subset_Icc_right hT_max_le_T)) hcompat h0_c1 h0_c1 h0_c1 hcont_zero
      (fun _ _ ↦ rfl) ⟨rfl, rfl⟩
  obtain ⟨_, hEθ_c1, hB_c1, _, _, _, _⟩ := isLinearMaxwellSolutionOn_iff.mp hlin
  have hQ_cp : IsCompact (Icc 0 T_max ×ˢ Icc r₁ r₂) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨ME₀, hME₀⟩ := hQ_cp.exists_bound_of_continuousOn hEθ_c1.continuousOn
  obtain ⟨MB₀, hMB₀⟩ := hQ_cp.exists_bound_of_continuousOn hB_c1.continuousOn
  obtain ⟨hEθ_t_c, hEθ_r_c, _, _⟩ := partials_of_contDiffOn_rect hT_max_pos hr hEθ_c1
  obtain ⟨hB_t_c, hB_r_c, _, _⟩ := partials_of_contDiffOn_rect hT_max_pos hr hB_c1
  obtain ⟨LEt, hLEt⟩ := hQ_cp.exists_bound_of_continuousOn hEθ_t_c
  obtain ⟨LEr, hLEr⟩ := hQ_cp.exists_bound_of_continuousOn hEθ_r_c
  obtain ⟨LBt, hLBt⟩ := hQ_cp.exists_bound_of_continuousOn hB_t_c
  obtain ⟨LBr, hLBr⟩ := hQ_cp.exists_bound_of_continuousOn hB_r_c
  let M_vac : ℝ := max (max ME₀ MB₀) 0
  let L_vac : ℝ := max (max (max LEt LEr) (max LBt LBr)) 0
  refine ⟨hT_max_pos, Eθ_vac, B_vac, M_vac, L_vac, le_max_right _ _, le_max_right _ _,
    hlin, hEθ₀_eq, hB₀_eq, hEb_eq, fun t ht r hr_m ↦ ?_⟩
  refine ⟨
    (Real.norm_eq_abs _ ▸ hME₀ (t, r) ⟨ht, hr_m⟩).trans
      ((le_max_left _ _).trans (le_max_left _ _)),
    (Real.norm_eq_abs _ ▸ hMB₀ (t, r) ⟨ht, hr_m⟩).trans
      ((le_max_right _ _).trans (le_max_left _ _)),
    (Real.norm_eq_abs _ ▸ hLEr (t, r) ⟨ht, hr_m⟩).trans
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    (Real.norm_eq_abs _ ▸ hLBr (t, r) ⟨ht, hr_m⟩).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)),
    (Real.norm_eq_abs _ ▸ hLEt (t, r) ⟨ht, hr_m⟩).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    (Real.norm_eq_abs _ ▸ hLBt (t, r) ⟨ht, hr_m⟩).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))⟩

end Papers.arxiv_2111_04583
