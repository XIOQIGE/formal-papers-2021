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

public import Papers.arxiv_2102_06065.TravelingWave

import PaperLib.Analysis.ODE.DirichletBVP
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2102_06065.LinearODE

/-!
# Universal Traveling-Wave Speed Lower Bound (`prop:c_bigger_than_2`)

This module proves Proposition `prop:c_bigger_than_2` of `arXiv:2102.06065`: every traveling wave
solution `(c, u)` of the Fisher--KPP equation with nonlocal chemotaxis under `σ > 0` and
`χ / σ < 1 / 2` satisfies the universal speed lower bound `2 ≤ c`.

## Main declarations

- `travelingWave_speed_ge_two`: every traveling wave `(c, u)` satisfies `2 ≤ c`
  (`prop:c_bigger_than_2`).

## Source correspondence

- `negative_chemo.tex`: `\label{prop:c_bigger_than_2}`
  (`travelingWave_speed_ge_two`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Filter MeasureTheory Set Topology

private lemma integrable_symSum_kernel {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {σ M : ℝ}
    (hσ : 0 < σ) {w : ℝ → ℝ} (hw : Continuous w) (hM : ∀ y, |w y| ≤ M) (x : ℝ) :
    IntegrableOn (fun y ↦ w (x - y) + w (x + y)) (Set.Ioi 0) (kernelMeasure K σ) := by
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  refine (integrable_const (2 * M)).mono'
    ((hw.comp (continuous_const.sub continuous_id)).add
      (hw.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; linarith [abs_add_le (w (x - y)) (w (x + y)), hM (x - y), hM (x + y)])

private lemma advection_and_deriv_tail_bound {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2) {u : ℝ → ℝ}
    (h : IsTravelingWaveEquation K χ σ c u) :
    ∃ C_H > 0, ∀ {L : ℝ}, 0 < L → ∀ x : ℝ,
      |advection K χ σ u x| ≤ |χ| * u x * Real.exp (C_H * L) +
          2 * |χ| * max 1 (1 - χ / σ)⁻¹ * kernelAntideriv K (L / σ) ∧
      |advectionDeriv K χ σ u x| ≤ (|χ| / σ) * (1 + Real.exp (C_H * L)) * u x +
          2 * |χ| * max 1 (1 - χ / σ)⁻¹ * (-scaledKernel K σ L) := by
  let M : ℝ := max 1 (1 - χ / σ)⁻¹
  have hu_le : ∀ z, u z ≤ M := fun z ↦ travelingWave_upper_bound hK hσ hχσ h z
  have hu_abs : ∀ z, |u z| ≤ M := fun z ↦ by rw [abs_of_nonneg (h.nonneg z)]; exact hu_le z
  have hvb := fun z ↦ travelingWave_advection_bounds hK hσ hχσ h z
  let B : ℝ := max (c + |χ| / 2 * M) (1 + M + |χ| / σ * M)
  have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_right _ _)
  let C_H : ℝ := 2 * B + 2; have hCH_pos : 0 < C_H := by dsimp [C_H]; linarith
  have hharnack : ∀ x y, u x ≤ u y * Real.exp (C_H * |x - y|) := fun x y ↦
    harnack_exp_bound_univ hB_nn h.contDiff h.pos (fun z ↦ by
      refine ⟨?_, ?_, h.ode_linear_form hK hσ z⟩
      · have h1 := abs_sub c (advection K χ σ u z); rw [abs_of_nonneg h.speed_nonneg] at h1
        exact (h1.trans (by linarith [(hvb z).1])).trans (le_max_left _ _)
      · have h1 := abs_sub (1 - u z) (advectionDeriv K χ σ u z)
        have h2 := abs_sub (1 : ℝ) (u z); rw [abs_one] at h2
        exact (h1.trans (by linarith [h2, hu_abs z, (hvb z).2])).trans (le_max_right _ _)) x y
  refine ⟨C_H, hCH_pos, fun {L} hL x ↦ ⟨?_, ?_⟩⟩
  · have hKint := integrable_scaledKernel hK hσ
    have hint_f : Integrable (fun y ↦ scaledKernel K σ y * u (x - y)) volume :=
      (hKint.norm.const_mul M).mono'
        (hKint.aestronglyMeasurable.mul
          (h.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hu_abs _) (abs_nonneg _))
    have hsplit : (∫ y in Set.Icc (-L) L, |scaledKernel K σ y * u (x - y)|) +
        (∫ y in (Set.Icc (-L) L)ᶜ, |scaledKernel K σ y * u (x - y)|) =
        ∫ y, |scaledKernel K σ y * u (x - y)| :=
      integral_add_compl measurableSet_Icc hint_f.abs
    have hux_nn : 0 ≤ u x := h.nonneg x
    have hnear : ∫ y in Set.Icc (-L) L, |scaledKernel K σ y * u (x - y)| ≤
        u x * Real.exp (C_H * L) := by
      calc _ ≤ ∫ y in Set.Icc (-L) L, |scaledKernel K σ y| * (u x * Real.exp (C_H * L)) :=
            setIntegral_mono_on hint_f.abs.integrableOn (hKint.abs.integrableOn.mul_const _)
              measurableSet_Icc fun y hy ↦ by
                rw [abs_mul, abs_of_nonneg (h.nonneg _)]
                refine mul_le_mul_of_nonneg_left ((hharnack (x - y) x).trans
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                    (mul_le_mul_of_nonneg_left (by
                      rw [show x - y - x = -y by ring, abs_neg]; exact abs_le.mpr hy)
                      hCH_pos.le)) hux_nn)) (abs_nonneg _)
        _ ≤ ∫ y, |scaledKernel K σ y| * (u x * Real.exp (C_H * L)) :=
            setIntegral_le_integral (hKint.abs.mul_const _) (ae_of_all _ fun _ ↦ by positivity)
        _ = u x * Real.exp (C_H * L) := by
            rw [integral_mul_const, integral_abs_scaledKernel hK hσ, one_mul]
    have hfar_set : (Set.Icc (-L) L)ᶜ = Set.Iio (-L) ∪ Set.Ioi L := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
      exact ⟨fun hn ↦ by
          push Not at hn
          by_cases h1 : -L ≤ y
          · exact Or.inr (hn h1)
          · exact Or.inl (lt_of_not_ge h1),
        fun h1 h2 ↦ h1.elim (fun ha ↦ ha.not_ge h2.1) (fun hb ↦ hb.not_ge h2.2)⟩
    have hfar : ∫ y in (Set.Icc (-L) L)ᶜ, |scaledKernel K σ y * u (x - y)| ≤
        2 * M * kernelAntideriv K (L / σ) := by
      calc _ ≤ ∫ y in (Set.Icc (-L) L)ᶜ, |scaledKernel K σ y| * M :=
            setIntegral_mono_on hint_f.abs.integrableOn (hKint.abs.integrableOn.mul_const M)
              measurableSet_Icc.compl fun y _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu_abs _) (abs_nonneg _)
        _ = (∫ y in (Set.Icc (-L) L)ᶜ, |scaledKernel K σ y|) * M := integral_mul_const _ _
        _ = (2 * kernelAntideriv K (L / σ)) * M := by
            congr 1
            have hdisj : Disjoint (Set.Iio (-L)) (Set.Ioi L) := Set.disjoint_iff.mpr fun y hy ↦ by
              linarith [Set.mem_Iio.mp hy.1, Set.mem_Ioi.mp hy.2]
            rw [hfar_set, setIntegral_union hdisj measurableSet_Ioi hKint.abs.integrableOn
              hKint.abs.integrableOn]
            have hIoi : ∫ y in Set.Ioi L, |scaledKernel K σ y| = kernelAntideriv K (L / σ) := by
              have := integral_abs_scaledKernel_Ioi_mul hK hσ (x := L / σ) (div_pos hL hσ).le
              rwa [div_mul_cancel₀ L hσ.ne'] at this
            have hIio : ∫ y in Set.Iio (-L), |scaledKernel K σ y| = kernelAntideriv K (L / σ) := by
              rw [← integral_Iic_eq_integral_Iio,
                ← integral_comp_neg_Ioi L (fun y ↦ |scaledKernel K σ y|),
                setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
                  rw [scaledKernel_neg hK, abs_neg], hIoi]
            rw [hIio, hIoi]; ring
        _ = 2 * M * kernelAntideriv K (L / σ) := by ring
    rw [advection_apply, abs_mul]
    calc |χ| * |∫ y, scaledKernel K σ y * u (x - y)|
        ≤ |χ| * ∫ y, |scaledKernel K σ y * u (x - y)| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg χ)
      _ ≤ |χ| * (u x * Real.exp (C_H * L) + 2 * M * kernelAntideriv K (L / σ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg χ)
      _ = _ := by ring
  · have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
    have hint := integrable_symSum_kernel hK hσ h.continuous hu_abs x
    have hsplit : (∫ y in Set.Ioc 0 L, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ)) +
        (∫ y in Set.Ioi L, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ)) =
        ∫ y in Set.Ioi 0, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ) := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hL.le)),
        Set.Ioc_union_Ioi_eq_Ioi hL.le]
    have hux_nn : 0 ≤ u x := h.nonneg x
    have hnear : ∫ y in Set.Ioc 0 L, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ) ≤
        u x * Real.exp (C_H * L) / σ := by
      have hsub : ∫ y in Set.Ioc 0 L, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ) ≤
          ∫ _ in Set.Ioc 0 L, (2 * (u x * Real.exp (C_H * L))) ∂(kernelMeasure K σ) :=
        setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self) (integrableOn_const (by simp))
          measurableSet_Ioc fun y hy ↦ by
            have hy_abs : |y| ≤ L := by rw [abs_of_pos hy.1]; exact hy.2
            have h1 : u (x - y) ≤ u x * Real.exp (C_H * L) :=
              (hharnack (x - y) x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (by rw [show x - y - x = -y by ring, abs_neg]
                    exact mul_le_mul_of_nonneg_left hy_abs hCH_pos.le)) hux_nn)
            have h2 : u (x + y) ≤ u x * Real.exp (C_H * L) :=
              (hharnack (x + y) x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (by rw [show x + y - x = y by ring]
                    exact mul_le_mul_of_nonneg_left hy_abs hCH_pos.le)) hux_nn)
            linarith
      have hmass : (kernelMeasure K σ).real (Set.Ioc 0 L) ≤ 1 / (2 * σ) := by
        rw [← kernelMeasure_real_Ioi_zero hK hσ]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.Ioc_subset_Ioi_self)
      rw [setIntegral_const, smul_eq_mul] at hsub
      calc _ ≤ (kernelMeasure K σ).real (Set.Ioc 0 L) * (2 * (u x * Real.exp (C_H * L))) := hsub
        _ ≤ 1 / (2 * σ) * (2 * (u x * Real.exp (C_H * L))) :=
            mul_le_mul_of_nonneg_right hmass (by positivity)
        _ = u x * Real.exp (C_H * L) / σ := by field_simp [hσ.ne']
    have hfar : ∫ y in Set.Ioi L, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ) ≤
        2 * M * (-scaledKernel K σ L) := by
      have hsub := setIntegral_mono_on (hint.mono_set (Set.Ioi_subset_Ioi hL.le))
        (integrableOn_const (by simp)) measurableSet_Ioi fun y _ ↦
          show u (x - y) + u (x + y) ≤ 2 * M by linarith [hu_le (x - y), hu_le (x + y)]
      rw [setIntegral_const, smul_eq_mul] at hsub
      exact (hsub.trans (mul_le_mul_of_nonneg_right (kernelMeasure_real_Ioi_le hK hσ hL)
        (by positivity))).trans_eq (by ring)
    have hint_nn : 0 ≤ ∫ y in Set.Ioi 0, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ) :=
      setIntegral_nonneg measurableSet_Ioi fun y _ ↦ add_nonneg (h.nonneg _) (h.nonneg _)
    rw [advectionDeriv_apply]
    have htri := abs_add_le (-(χ / σ) * u x)
      (χ * ∫ y in Set.Ioi 0, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ))
    have ht1 : |-(χ / σ) * u x| = |χ| / σ * u x := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos hσ, abs_of_nonneg hux_nn]
    have ht2 : |χ * ∫ y in Set.Ioi 0, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ)| ≤
        |χ| * (u x * Real.exp (C_H * L) / σ + 2 * M * (-scaledKernel K σ L)) := by
      rw [abs_mul, abs_of_nonneg hint_nn]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg χ)
    have hring : |χ| / σ * u x + |χ| * (u x * Real.exp (C_H * L) / σ +
        2 * M * (-scaledKernel K σ L)) =
        |χ| / σ * (1 + Real.exp (C_H * L)) * u x + 2 * |χ| * M * (-scaledKernel K σ L) := by ring
    linarith

private lemma speed_bracket_neg {ε R : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (hpiR : Real.pi ^ 2 / R ^ 2 < ε / 8) :
    (1 - ε / 2 + ε ^ 4 / 2) ^ 2 - 1 + ε / 8 + ε ^ 4 + Real.pi ^ 2 / R ^ 2 < 0 := by
  have hquad : (1 - ε / 2 + ε ^ 4 / 2) ^ 2 - 1 =
      -ε + ε ^ 2 / 4 + ε ^ 4 - ε ^ 5 / 2 + ε ^ 8 / 4 := by ring
  have he2 : ε ^ 2 ≤ ε / 4 := by nlinarith
  have he2_le : ε ^ 2 ≤ 1 / 16 := by linarith
  have he4 : ε ^ 4 ≤ ε / 64 := by
    have : ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
    nlinarith
  have he8 : ε ^ 8 ≤ ε / 64 := by
    have : ε ^ 8 = ε ^ 4 * ε ^ 4 := by ring
    have : 0 ≤ ε ^ 4 := by positivity
    have : ε ^ 4 ≤ 1 := by linarith
    nlinarith
  have he5 : 0 ≤ ε ^ 5 := by positivity
  linarith

private lemma speed_lower_touch_contradiction {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c ε R L₀ : ℝ} (hσ : 0 < σ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hc_lt : c < 2 - ε)
    (hR_pos : 0 < R) (hpiR : Real.pi ^ 2 / R ^ 2 < ε / 8) {u : ℝ → ℝ}
    (hEq : IsTravelingWaveEquation K χ σ c u)
    (hu_small : ∀ x ∈ Icc L₀ (L₀ + R), u x < ε / 8)
    (hdu_np : ∀ x ∈ Icc L₀ (L₀ + R), deriv u x ≤ 0)
    (hv_small : ∀ x ∈ Icc L₀ (L₀ + R),
      |advection K χ σ u x| < ε ^ 4 ∧ |advectionDeriv K χ σ u x| < ε ^ 4) : False := by
  set lam : ℝ := 1 - ε / 2 + ε ^ 4 / 2
  let yArg : ℝ → ℝ := fun x ↦ Real.pi / R * (x - L₀) - Real.pi / 2
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (-lam * (x - L₀)) * Real.cos (yArg x)
  have hψ_cont : Continuous ψ := by dsimp [ψ, yArg]; fun_prop
  have hψ_pos : ∀ x ∈ Ioo L₀ (L₀ + R), 0 < ψ x := fun x hx ↦ by
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · have : 0 < Real.pi / R * (x - L₀) :=
        mul_pos (div_pos Real.pi_pos hR_pos) (by linarith [hx.1])
      dsimp [yArg]; linarith
    · have h1 : Real.pi / R * (x - L₀) < Real.pi / R * R :=
        mul_lt_mul_of_pos_left (by linarith [hx.2]) (div_pos Real.pi_pos hR_pos)
      rw [div_mul_cancel₀ _ hR_pos.ne'] at h1; dsimp [yArg]; linarith
  have hψ_left : ψ L₀ = 0 := by simp [ψ, yArg, Real.cos_neg, Real.cos_pi_div_two]
  have hψ_right : ψ (L₀ + R) = 0 := by
    have harg : yArg (L₀ + R) = Real.pi / 2 := by
      dsimp [yArg]; rw [add_sub_cancel_left, div_mul_cancel₀ _ hR_pos.ne']; ring
    simp [ψ, harg, Real.cos_pi_div_two]
  have hq_cont : ContinuousOn (fun x ↦ ψ x / u x) (Icc L₀ (L₀ + R)) :=
    hψ_cont.continuousOn.div hEq.continuous.continuousOn fun x _ ↦ (hEq.pos x).ne'
  obtain ⟨x₀, hx₀_mem, hmax_q⟩ := isCompact_Icc.exists_isMaxOn
    ⟨L₀ + R / 2, by linarith, by linarith⟩ hq_cont
  have hq0_pos : 0 < ψ x₀ / u x₀ :=
    (div_pos (hψ_pos (L₀ + R / 2) ⟨by linarith, by linarith⟩) (hEq.pos _)).trans_le
      (hmax_q ⟨by linarith, by linarith⟩)
  have hx₀_gt : L₀ < x₀ := lt_of_le_of_ne hx₀_mem.1 fun heq ↦ by
    rw [← heq, hψ_left, zero_div] at hq0_pos; exact lt_irrefl 0 hq0_pos
  have hx₀_lt : x₀ < L₀ + R := lt_of_le_of_ne hx₀_mem.2 fun heq ↦ by
    rw [heq, hψ_right, zero_div] at hq0_pos; exact lt_irrefl 0 hq0_pos
  set B : ℝ := (ψ x₀ / u x₀)⁻¹
  have hB_pos : 0 < B := inv_pos.mpr hq0_pos
  let uSub : ℝ → ℝ := fun x ↦ B * ψ x
  have hdiff_nn : ∀ x ∈ Icc L₀ (L₀ + R), 0 ≤ u x - uSub x := fun x hx ↦ by
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hEq.pos x)).mp (hmax_q hx)) hB_pos.le
    have hcancel : B * ((ψ x₀ / u x₀) * u x) = u x := by
      dsimp [B]; rw [← mul_assoc, inv_mul_cancel₀ hq0_pos.ne', one_mul]
    linarith
  have htouch : u x₀ - uSub x₀ = 0 := by
    have hne : ψ x₀ ≠ 0 := (hψ_pos x₀ ⟨hx₀_gt, hx₀_lt⟩).ne'
    dsimp [uSub, B]; field_simp [hne, (hEq.pos x₀).ne']; ring
  have hyArg_d : ∀ x, HasDerivAt yArg (Real.pi / R) x := fun x ↦ by
    simpa [yArg] using (((hasDerivAt_id x).sub_const L₀).const_mul (Real.pi / R)).sub_const
      (Real.pi / 2)
  have hψ_d1 : ∀ x, HasDerivAt ψ (-Real.exp (-lam * (x - L₀)) *
      (lam * Real.cos (yArg x) + Real.pi / R * Real.sin (yArg x))) x := fun x ↦ by
    have he : HasDerivAt (fun z : ℝ ↦ Real.exp (-lam * (z - L₀)))
        (Real.exp (-lam * (x - L₀)) * (-lam)) x :=
      (by simpa using ((hasDerivAt_id x).sub_const L₀).const_mul (-lam) :
        HasDerivAt (fun z : ℝ ↦ -lam * (z - L₀)) (-lam) x).exp
    have hc_d : HasDerivAt (fun z ↦ Real.cos (yArg z)) (-Real.sin (yArg x) * (Real.pi / R)) x :=
      (Real.hasDerivAt_cos (yArg x)).comp x (hyArg_d x)
    convert he.fun_mul hc_d using 1; ring
  have hψ_d2 : ∀ x, HasDerivAt
      (fun z ↦ -Real.exp (-lam * (z - L₀)) *
        (lam * Real.cos (yArg z) + Real.pi / R * Real.sin (yArg z)))
      (Real.exp (-lam * (x - L₀)) *
        ((lam ^ 2 - (Real.pi / R) ^ 2) * Real.cos (yArg x) +
          2 * lam * (Real.pi / R) * Real.sin (yArg x))) x := fun x ↦ by
    have he : HasDerivAt (fun z : ℝ ↦ -Real.exp (-lam * (z - L₀)))
        (-(Real.exp (-lam * (x - L₀)) * (-lam))) x :=
      ((by simpa using ((hasDerivAt_id x).sub_const L₀).const_mul (-lam) :
        HasDerivAt (fun z : ℝ ↦ -lam * (z - L₀)) (-lam) x).exp).neg
    have hcos_d : HasDerivAt (fun z ↦ Real.cos (yArg z)) (-Real.sin (yArg x) * (Real.pi / R)) x :=
      (Real.hasDerivAt_cos (yArg x)).comp x (hyArg_d x)
    have hsin_d : HasDerivAt (fun z ↦ Real.sin (yArg z)) (Real.cos (yArg x) * (Real.pi / R)) x :=
      (Real.hasDerivAt_sin (yArg x)).comp x (hyArg_d x)
    convert he.fun_mul ((hcos_d.const_mul lam).fun_add (hsin_d.const_mul (Real.pi / R))) using 1
    ring
  have hmin_diff : IsLocalMin (fun x ↦ u x - uSub x) x₀ :=
    Filter.eventually_of_mem (Icc_mem_nhds hx₀_gt hx₀_lt) fun x hx ↦ by
      change u x₀ - uSub x₀ ≤ u x - uSub x; linarith [htouch, hdiff_nn x hx]
  set uSub'₀ : ℝ := B * (-Real.exp (-lam * (x₀ - L₀)) *
      (lam * Real.cos (yArg x₀) + Real.pi / R * Real.sin (yArg x₀)))
  set uSub''₀ : ℝ := B * (Real.exp (-lam * (x₀ - L₀)) *
      ((lam ^ 2 - (Real.pi / R) ^ 2) * Real.cos (yArg x₀) +
        2 * lam * (Real.pi / R) * Real.sin (yArg x₀)))
  have htest := ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin hmin_diff
    (Filter.Eventually.of_forall fun t ↦ (hEq.hasDerivAt t).fun_sub ((hψ_d1 t).const_mul B))
    ((hEq.hasDerivAt_deriv x₀).fun_sub ((hψ_d2 x₀).const_mul B))
  have hdu0_eq : deriv u x₀ = uSub'₀ := sub_eq_zero.mp htest.1
  have hu0_eq : u x₀ = uSub x₀ := sub_eq_zero.mp htouch
  have hd2u0_ge : uSub''₀ ≤ deriv (deriv u) x₀ := sub_nonneg.mp htest.2
  have hv0 := hv_small x₀ hx₀_mem
  have hode0 := hEq.ode_linear_form hK hσ x₀
  have hkey : 0 ≤ -(2 - ε + ε ^ 4) * uSub'₀ - (1 - ε / 8 - ε ^ 4) * uSub x₀ - uSub''₀ := by
    have h3 := mul_le_mul_of_nonpos_right
      (show c - advection K χ σ u x₀ ≤ 2 - ε + ε ^ 4 by linarith [(abs_lt.mp hv0.1).1])
      (hdu0_eq ▸ hdu_np x₀ hx₀_mem)
    have h4 := mul_le_mul_of_nonneg_right
      (show 1 - ε / 8 - ε ^ 4 ≤ 1 - u x₀ - advectionDeriv K χ σ u x₀ by
        linarith [(abs_lt.mp hv0.2).2, hu_small x₀ hx₀_mem])
      (hu0_eq ▸ hEq.nonneg x₀)
    rw [hdu0_eq] at hode0
    have h5 : (1 - u x₀ - advectionDeriv K χ σ u x₀) * u x₀ =
        (1 - u x₀ - advectionDeriv K χ σ u x₀) * uSub x₀ := by rw [hu0_eq]
    linarith
  have hscale_pos : 0 < B * Real.exp (-lam * (x₀ - L₀)) := mul_pos hB_pos (Real.exp_pos _)
  have hcos_pos : 0 < Real.cos (yArg x₀) :=
    pos_of_mul_pos_right (hψ_pos x₀ ⟨hx₀_gt, hx₀_lt⟩) (Real.exp_pos _).le
  have halg : -(2 - ε + ε ^ 4) * uSub'₀ - (1 - ε / 8 - ε ^ 4) * uSub x₀ - uSub''₀ =
      B * Real.exp (-lam * (x₀ - L₀)) * Real.cos (yArg x₀) *
        (lam ^ 2 - 1 + ε / 8 + ε ^ 4 + Real.pi ^ 2 / R ^ 2) := by
    have h2l : 2 - ε + ε ^ 4 = 2 * lam := by dsimp [lam]; ring
    rw [h2l]; dsimp only [uSub'₀, uSub, uSub''₀, ψ]; ring
  rw [halg] at hkey; dsimp only [lam] at hkey
  linarith [mul_neg_of_pos_of_neg (mul_pos hscale_pos hcos_pos)
    (speed_bracket_neg hε_pos hε_le hpiR)]

/-- **Universal speed lower bound (`prop:c_bigger_than_2`)**: every traveling wave `(c, u)` with
`σ > 0` and `χ / σ < 1 / 2` satisfies `2 ≤ c`. -/
theorem travelingWave_speed_ge_two {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2) {u : ℝ → ℝ}
    (h : IsTravelingWave K χ σ c u) : 2 ≤ c := by
  by_contra hlt; push Not at hlt; have hEq := h.equation
  let ε : ℝ := min (1 / 4) ((2 - c) / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have hc_lt : c < 2 - ε := by linarith [min_le_right (1 / 4 : ℝ) ((2 - c) / 2)]
  let R : ℝ := Real.sqrt (16 * Real.pi ^ 2 / ε) + 1; have hR_pos : 0 < R := by dsimp [R]; positivity
  have hpiR : Real.pi ^ 2 / R ^ 2 < ε / 8 := by
    have hsq_ge : 16 * Real.pi ^ 2 / ε < R ^ 2 := by
      have hsr := Real.sqrt_nonneg (16 * Real.pi ^ 2 / ε)
      have hsq := Real.sq_sqrt (show 0 ≤ 16 * Real.pi ^ 2 / ε by positivity)
      dsimp [R]; nlinarith
    have hmul : Real.pi ^ 2 < ε / 8 * R ^ 2 := by
      have h1 := mul_lt_mul_of_pos_right hsq_ge (by positivity : 0 < ε / 8)
      have h2 : 16 * Real.pi ^ 2 / ε * (ε / 8) = 2 * Real.pi ^ 2 := by field_simp [hε_pos.ne']; ring
      linarith [sq_pos_of_pos Real.pi_pos]
    exact (div_lt_iff₀ (sq_pos_of_pos hR_pos)).mpr hmul
  obtain ⟨C_H, hCH_pos, htail⟩ := advection_and_deriv_tail_bound hK hσ hχσ hEq
  let M : ℝ := max 1 (1 - χ / σ)⁻¹
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ_tail : ℝ := ε ^ 4 / (4 * (|χ| + 1) * M)
  have hδ_tail : 0 < δ_tail := by dsimp [δ_tail]; positivity
  have hKbar_lim : Filter.Tendsto (fun L : ℝ ↦ kernelAntideriv K (L / σ)) Filter.atTop (nhds 0) :=
    hK.tendsto_kernelAntideriv_atTop.comp (Filter.Tendsto.atTop_div_const hσ tendsto_id)
  obtain ⟨L_a, hLa⟩ := Metric.tendsto_atTop.mp hKbar_lim δ_tail hδ_tail
  obtain ⟨L_b, hLb⟩ := Metric.tendsto_atTop.mp
    (show Filter.Tendsto (fun L : ℝ ↦ -scaledKernel K σ L) Filter.atTop (nhds 0) by
      simpa using (tendsto_scaledKernel_atTop hK hσ).neg) δ_tail hδ_tail
  let L₁ : ℝ := max 1 (max L_a L_b)
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h3_eq : 2 * (|χ| + 1) * M * δ_tail = ε ^ 4 / 2 := by
    dsimp [δ_tail]; field_simp [ne_of_gt (by positivity : (0 : ℝ) < |χ| + 1), hM_pos.ne']; ring
  have htail_Kbar : 2 * |χ| * M * kernelAntideriv K (L₁ / σ) < ε ^ 4 / 2 := by
    have h1 : |kernelAntideriv K (L₁ / σ)| < δ_tail := by
      simpa [Real.dist_eq, sub_zero] using hLa L₁ ((le_max_left _ _).trans (le_max_right _ _))
    rw [abs_of_nonneg (hK.kernelAntideriv_nonneg _)] at h1
    rcases eq_or_lt_of_le (abs_nonneg χ) with hχ0 | hχp
    · rw [← hχ0]; norm_num; positivity
    · have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * |χ| * M)
      have : 2 * |χ| * M * δ_tail ≤ 2 * (|χ| + 1) * M * δ_tail := by nlinarith
      linarith
  have htail_Ks : 2 * |χ| * M * (-scaledKernel K σ L₁) < ε ^ 4 / 2 := by
    have h1 := hLb L₁ ((le_max_right _ _).trans (le_max_right _ _))
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (neg_nonneg.mpr (scaledKernel_nonpos_of_pos hK hσ hL₁_pos))] at h1
    rcases eq_or_lt_of_le (abs_nonneg χ) with hχ0 | hχp
    · rw [← hχ0]; norm_num; positivity
    · have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * |χ| * M)
      have : 2 * |χ| * M * δ_tail ≤ 2 * (|χ| + 1) * M * δ_tail := by nlinarith
      linarith
  let θ_small : ℝ := min (min (monThreshold χ σ) (ε / 8))
    (ε ^ 4 / (2 * ((|χ| + 1) + (|χ| + 1) / σ) * (1 + Real.exp (C_H * L₁))))
  have hθ_small : 0 < θ_small :=
    lt_min (lt_min (monThreshold_pos hσ hχσ) (by positivity)) (by positivity)
  obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp h.tendsto_atTop θ_small hθ_small
  have hu_small : ∀ x ≥ L₀, u x < θ_small := fun x hx ↦ by
    have h1 := hL₀ x hx; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hEq.nonneg x)] at h1
  refine speed_lower_touch_contradiction hK hσ hε_pos hε_le hc_lt hR_pos hpiR hEq
    (fun x hx ↦ (hu_small x hx.1).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    (fun x hx ↦ travelingWave_deriv_nonpos_of_lt hK hσ hχσ h
      ((hu_small x hx.1).trans_le ((min_le_left _ _).trans (min_le_left _ _))))
    (fun x hx ↦ ?_)
  have hux_d : u x < ε ^ 4 / (2 * ((|χ| + 1) + (|χ| + 1) / σ) * (1 + Real.exp (C_H * L₁))) :=
    (hu_small x hx.1).trans_le (min_le_right _ _)
  have hden_pos : 0 < 2 * ((|χ| + 1) + (|χ| + 1) / σ) * (1 + Real.exp (C_H * L₁)) := by positivity
  have hprod : 2 * ((|χ| + 1) + (|χ| + 1) / σ) * (1 + Real.exp (C_H * L₁)) * u x < ε ^ 4 := by
    have h1 := mul_lt_mul_of_pos_left hux_d hden_pos; rwa [mul_div_cancel₀ _ hden_pos.ne'] at h1
  have htb := htail hL₁_pos x; have hpos_e := Real.exp_pos (C_H * L₁)
  have hnear1 : |χ| * u x * Real.exp (C_H * L₁) ≤ ε ^ 4 / 2 := by
    have h1 : |χ| * Real.exp (C_H * L₁) ≤
        ((|χ| + 1) + (|χ| + 1) / σ) * (1 + Real.exp (C_H * L₁)) := by
      have hdiv_nn : 0 ≤ (|χ| + 1) / σ := by positivity
      have hchi_nn : 0 ≤ |χ| := abs_nonneg χ
      nlinarith
    have := mul_le_mul_of_nonneg_right h1 (hEq.nonneg x); linarith
  have hnear2 : |χ| / σ * (1 + Real.exp (C_H * L₁)) * u x ≤ ε ^ 4 / 2 := by
    have h1 : |χ| / σ ≤ (|χ| + 1) + (|χ| + 1) / σ := by
      have : |χ| / σ ≤ (|χ| + 1) / σ := div_le_div_of_nonneg_right (by linarith) hσ.le
      linarith [abs_nonneg χ]
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + Real.exp (C_H * L₁))) (hEq.nonneg x)
    linarith
  exact ⟨by linarith [htb.1], by linarith [htb.2]⟩

end Papers.arxiv_2102_06065
