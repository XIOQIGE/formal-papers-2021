module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamilu Hassan, Salim Messaoudi, Toufic
   Arwadi, Mohammad Hindi, "Theoretical and numerical study of the decay in a viscoelastic
   Bresse System", arXiv:2102.12590, https://arxiv.org/abs/2102.12590. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_12590.Multipliers

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Erratum Item 6 Counterexample for Lemma 3.1 (`arXiv:2102.12590v1`, `main.tex:484`)

This module formalizes the standard-Lean-axioms Case 1 counterexample
`Papers.«arxiv-2102.12590».errata_multiplierI1_printed_counterexample`, showing that the
printed `\forall δ > 0` inequality `\eqref{e1s3}` of Lemma 3.1 (`\label{l1s3}`, `main.tex:484`,
with `c > 0` independent of `δ`) fails for sufficiently large `δ > 1`, even under both `(A1)` and
`(A2)` on a smooth single-mode solution where `ψ(t₁) = ψ_t(t₁) = φ_x(t₁) + ψ(t₁) + l w(t₁) = 0`
while `I₁'(t₁) = ‖∫₀^{t₁} g(t₁ - s)(ψ_x(t₁) - ψ_x(s)) ds‖² > 0`.
-/

public section

namespace Papers.arxiv_2102_12590

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

/-! ### 1. Concrete `(A1)`–`(A2)` Setup and Exponential Bounds -/

private noncomputable def P_err : BresseParams :=
  { L := Real.pi, l := 1 / 2, k₁ := 1, k₂ := 1, k₃ := 1, ρ₁ := 1, ρ₂ := 1,
    hL := Real.pi_pos, hl := by norm_num, hk₁ := zero_lt_one, hk₂ := zero_lt_one,
    hk₃ := zero_lt_one, hρ₁ := zero_lt_one, hρ₂ := zero_lt_one }

private lemma modeFreq_P_err : modeFreq P_err.L 0 = 1 := by
  rw [modeFreq_def]; simp [P_err, Real.pi_ne_zero]

private noncomputable def g_err (t : ℝ) : ℝ := (1 / 2 : ℝ) * Real.exp (-t)

private lemma hA1_err : RelaxationHypA1 P_err g_err := by
  have hd : ∀ t : ℝ, HasDerivAt g_err (-(1 / 2 : ℝ) * Real.exp (-t)) t := fun t ↦ by
    have h0 := (((hasDerivAt_id t).neg).exp).const_mul (1 / 2 : ℝ)
    refine h0.congr_deriv ?_
    simp
  have hF : ∀ t : ℝ, HasDerivAt (fun τ ↦ -(1 / 2 : ℝ) * Real.exp (-τ)) (g_err t) t := fun t ↦ by
    have h0 := (((hasDerivAt_id t).neg).exp).const_mul (-(1 / 2 : ℝ))
    refine h0.congr_deriv ?_
    dsimp only [g_err]; simp
  have hcont : Continuous g_err :=
    continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have hF_tend : Tendsto (fun τ : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-τ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun τ : ℝ ↦ Real.exp (-τ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using h0.const_mul (-(1 / 2 : ℝ))
  have hint : IntegrableOn g_err (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / 2 : ℝ) 0
      (b := fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
    have heq : ∫ s in (0 : ℝ)..n, ‖g_err s‖ = ∫ s in (0 : ℝ)..n, g_err s := by
      refine intervalIntegral.integral_congr fun s _ ↦ Real.norm_of_nonneg ?_
      dsimp only [g_err]; positivity
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      (hcont.intervalIntegrable 0 n)]
    simp only [neg_zero, Real.exp_zero, mul_one]
    have hnn : 0 ≤ (1 / 2 : ℝ) * Real.exp (-(n : ℝ)) := by positivity
    linarith
  have htot : ∫ s in Ioi (0 : ℝ), g_err s = 1 / 2 := by
    have h1 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ ↦ hF x) hint hF_tend
    simpa using h1
  refine
    { zero_pos := by norm_num [g_err]
      nonneg := fun t _ ↦ by dsimp only [g_err]; positivity
      differentiableOn := fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt
      antitone := fun s _ t _ hst ↦
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      integrable := hint
      total_lt := by rw [htot]; norm_num [P_err] }

private lemma hA2_err : RelaxationHypA2 g_err (fun _ ↦ (1 : ℝ)) 1 := by
  refine
    { p_ge_one := le_rfl
      p_lt_three_halves := by norm_num
      xi_pos := fun _ _ ↦ zero_lt_one
      xi_differentiableOn := differentiableOn_const _
      xi_antitone := antitoneOn_const
      deriv_le := fun t ht ↦ ?_ }
  have hd : HasDerivAt g_err (-(1 / 2 : ℝ) * Real.exp (-t)) t := by
    have h0 := (((hasDerivAt_id t).neg).exp).const_mul (1 / 2 : ℝ)
    refine h0.congr_deriv ?_; simp
  rw [kernelDeriv_def, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  dsimp only [g_err]; rw [Real.rpow_one]; ring_nf; exact le_rfl

private lemma integral_const_mul_pow (c : ℝ) (n : ℕ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, c * s ^ n = c * t ^ (n + 1) / (n + 1 : ℝ) := by
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero, mul_div_assoc]

private lemma integral_poly6 (q0 q1 q2 q3 q4 q5 q6 t : ℝ) :
    ∫ s in (0 : ℝ)..t, (q0 + q1 * s + q2 * s ^ 2 + q3 * s ^ 3 +
      q4 * s ^ 4 + q5 * s ^ 5 + q6 * s ^ 6) =
      q0 * t + q1 * t ^ 2 / 2 + q2 * t ^ 3 / 3 + q3 * t ^ 4 / 4 +
        q4 * t ^ 5 / 5 + q5 * t ^ 6 / 6 + q6 * t ^ 7 / 7 := by
  have hc : ∀ k : ℕ, IntervalIntegrable (fun s : ℝ ↦ s ^ k) volume 0 t :=
    fun k ↦ (continuous_pow k).intervalIntegrable 0 t
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ q0) volume 0 t :=
    continuous_const.intervalIntegrable 0 t
  have h01 := h0.add ((hc 1).const_mul q1)
  have h02 := h01.add ((hc 2).const_mul q2)
  have h03 := h02.add ((hc 3).const_mul q3)
  have h04 := h03.add ((hc 4).const_mul q4)
  have h05 := h04.add ((hc 5).const_mul q5)
  have hsum : (fun s : ℝ ↦ q0 + q1 * s + q2 * s ^ 2 + q3 * s ^ 3 +
      q4 * s ^ 4 + q5 * s ^ 5 + q6 * s ^ 6) =
      fun s ↦ q0 + q1 * s ^ 1 + q2 * s ^ 2 + q3 * s ^ 3 +
        q4 * s ^ 4 + q5 * s ^ 5 + q6 * s ^ 6 := by
    ext s; simp only [pow_one]
  rw [hsum,
    intervalIntegral.integral_add h05 ((hc 6).const_mul q6),
    intervalIntegral.integral_add h04 ((hc 5).const_mul q5),
    intervalIntegral.integral_add h03 ((hc 4).const_mul q4),
    intervalIntegral.integral_add h02 ((hc 3).const_mul q3),
    intervalIntegral.integral_add h01 ((hc 2).const_mul q2),
    intervalIntegral.integral_add h0 ((hc 1).const_mul q1),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    integral_const_mul_pow, integral_const_mul_pow, integral_const_mul_pow,
    integral_const_mul_pow, integral_const_mul_pow, integral_const_mul_pow]
  norm_num; ring

private lemma exp_neg_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    (1 - x ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ 1 - x + x ^ 2 / 2) ∧
    (1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) := by
  have hc_exp : Continuous (fun u : ℝ ↦ Real.exp (-u)) :=
    Real.continuous_exp.comp continuous_neg
  have hstep : ∀ {f g : ℝ → ℝ} (hfc : Continuous f) (hgc : Continuous g)
      (hfg : ∀ u ≥ 0, f u ≤ g u) {t : ℝ}, 0 ≤ t →
      ∫ u in (0 : ℝ)..t, f u ≤ ∫ u in (0 : ℝ)..t, g u := fun hfc hgc hfg t ht ↦
    intervalIntegral.integral_mono_on ht (hfc.intervalIntegrable 0 t)
      (hgc.intervalIntegrable 0 t) fun u hu ↦ hfg u hu.1
  have hI_exp : ∀ t : ℝ, ∫ u in (0 : ℝ)..t, Real.exp (-u) = 1 - Real.exp (-t) := fun t ↦ by
    have hd : ∀ u : ℝ, HasDerivAt (fun τ ↦ -Real.exp (-τ)) (Real.exp (-u)) u := fun u ↦
      ((hasDerivAt_neg (Real.exp (-u))).comp u (hasDerivAt_id u).neg.exp).congr_deriv
        (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
      (hc_exp.intervalIntegrable 0 t)]
    simp only [neg_zero, Real.exp_zero]; ring
  have h01 : ∀ u ≥ (0 : ℝ), Real.exp (-u) ≤ 1 := fun u hu ↦ Real.exp_le_one_iff.mpr (by linarith)
  have h1 : ∀ t ≥ (0 : ℝ), 1 - t ≤ Real.exp (-t) := fun t ht ↦ by
    have h := hstep hc_exp continuous_const (fun u hu ↦ h01 u hu) ht
    rw [hI_exp, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h; linarith
  have h2 : ∀ t ≥ (0 : ℝ), Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := fun t ht ↦ by
    have hf : Continuous (fun u : ℝ ↦ 1 - u) := by fun_prop
    have h := hstep hf hc_exp h1 ht
    have hP : ∫ u in (0 : ℝ)..t, (1 - u) = t - t ^ 2 / 2 := by
      have heq : (fun u : ℝ ↦ 1 - u) =
          fun u ↦ 1 + (-1) * u + 0 * u ^ 2 + 0 * u ^ 3 + 0 * u ^ 4 + 0 * u ^ 5 + 0 * u ^ 6 := by
        ext u; ring
      rw [heq, integral_poly6]; ring
    rw [hI_exp, hP] at h; linarith
  have h3 : ∀ t ≥ (0 : ℝ), 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := fun t ht ↦ by
    have hf : Continuous (fun u : ℝ ↦ 1 - u + u ^ 2 / 2) := by fun_prop
    have h := hstep hc_exp hf h2 ht
    have hP : ∫ u in (0 : ℝ)..t, (1 - u + u ^ 2 / 2) = t - t ^ 2 / 2 + t ^ 3 / 6 := by
      have heq : (fun u : ℝ ↦ 1 - u + u ^ 2 / 2) =
          fun u ↦ 1 + (-1) * u + (1 / 2) * u ^ 2 + 0 * u ^ 3 +
            0 * u ^ 4 + 0 * u ^ 5 + 0 * u ^ 6 := by
        ext u; ring
      rw [heq, integral_poly6]; ring
    rw [hI_exp, hP] at h; linarith
  have h4 : ∀ t ≥ (0 : ℝ), Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 :=
    fun t ht ↦ by
      have hf : Continuous (fun u : ℝ ↦ 1 - u + u ^ 2 / 2 - u ^ 3 / 6) := by fun_prop
      have h := hstep hf hc_exp h3 ht
      have hP : ∫ u in (0 : ℝ)..t, (1 - u + u ^ 2 / 2 - u ^ 3 / 6) =
          t - t ^ 2 / 2 + t ^ 3 / 6 - t ^ 4 / 24 := by
        have heq : (fun u : ℝ ↦ 1 - u + u ^ 2 / 2 - u ^ 3 / 6) =
            fun u ↦ 1 + (-1) * u + (1 / 2) * u ^ 2 + (-1 / 6) * u ^ 3 +
              0 * u ^ 4 + 0 * u ^ 5 + 0 * u ^ 6 := by
          ext u; ring
        rw [heq, integral_poly6]; ring
      rw [hI_exp, hP] at h; linarith
  exact ⟨⟨h1 x hx, h2 x hx⟩, ⟨h3 x hx, h4 x hx⟩⟩

private noncomputable def g_poly1 (r : ℝ) : ℝ := 1 / 2 - (1 / 2 : ℝ) * r
private noncomputable def g_poly3 (r : ℝ) : ℝ :=
  1 / 2 - (1 / 2 : ℝ) * r + r ^ 2 / 4 - r ^ 3 / 12

private lemma g_err_poly1_bound {r : ℝ} (hr : 0 ≤ r) :
    |g_err r - g_poly1 r| ≤ r ^ 2 / 4 := by
  have hb := (exp_neg_taylor_bounds hr).1
  dsimp only [g_err, g_poly1]
  rw [abs_le]; constructor <;> linarith

private lemma g_err_poly3_bound {r : ℝ} (hr : 0 ≤ r) :
    |g_err r - g_poly3 r| ≤ r ^ 4 / 48 := by
  have hb := (exp_neg_taylor_bounds hr).2
  dsimp only [g_err, g_poly3]
  rw [abs_le]; constructor <;> linarith

/-! ### 2. Linearity of `modeState` and Uniform Energy Bound -/

private lemma modeState_add (P : BresseParams) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (n : ℕ) (U V : ModeVec) {t : ℝ} (ht : 0 ≤ t) :
    modeState P g n (U + V) t = modeState P g n U t + modeState P g n V t := by
  have hU := isVolterra_modeState P hg n U ht
  have hV := isVolterra_modeState P hg n V ht
  have hK : ContinuousOn (modeVolterraKernel P g n).uncurry (Icc 0 t ×ˢ Icc 0 t) :=
    (continuous_modeVolterraKernel P hg n).continuousOn
  have hsum : MeasureTheory.IsVolterraSecondKindSolutionOn (modeVolterraKernel P g n) 0 t
      (fun _ ↦ U + V) (fun s ↦ modeState P g n U s + modeState P g n V s) := by
    refine ⟨hU.1.add hV.1, fun s hs ↦ ?_⟩
    have hintU : IntervalIntegrable
        (fun τ ↦ modeVolterraKernel P g n s τ (modeState P g n U τ)) volume 0 s :=
      ((hK.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ ⟨hs, Icc_subset_Icc_right hs.2 hτ⟩).clm_apply
        (hU.1.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1
    have hintV : IntervalIntegrable
        (fun τ ↦ modeVolterraKernel P g n s τ (modeState P g n V τ)) volume 0 s :=
      ((hK.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ ⟨hs, Icc_subset_Icc_right hs.2 hτ⟩).clm_apply
        (hV.1.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1
    have hvol : MeasureTheory.volterraOp (modeVolterraKernel P g n) 0
        (fun τ ↦ modeState P g n U τ + modeState P g n V τ) s =
        MeasureTheory.volterraOp (modeVolterraKernel P g n) 0 (modeState P g n U) s +
          MeasureTheory.volterraOp (modeVolterraKernel P g n) 0 (modeState P g n V) s := by
      simp only [MeasureTheory.volterraOp_apply, map_add]
      exact intervalIntegral.integral_add hintU hintV
    rw [hvol]
    have eU := hU.2 s hs
    have eV := hV.2 s hs
    dsimp only at eU eV ⊢
    have hdiff := congrArg₂ (· + ·) eU eV
    rw [← hdiff]
    abel
  have h1 := hsum.eq_volterraNeumannSolution ht hK continuousOn_const (⟨ht, le_rfl⟩ : t ∈ Icc 0 t)
  have h2 := (isVolterra_modeState P hg n (U + V) ht).eq_volterraNeumannSolution
    ht hK continuousOn_const (⟨ht, le_rfl⟩ : t ∈ Icc 0 t)
  rw [h2, ← h1]

private lemma modeState_err_uniform_bound {Y₀ : ModeVec} (hY₀ : ∀ i : Fin 6, |Y₀ i| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 6) :
    |modeState P_err g_err 0 Y₀ t i| ≤ 16 := by
  let Y := modeState P_err g_err 0 Y₀
  have hE_le := modeEnergy_le_modeEnergy_zero hA1_err 0 Y₀ ht
  have hE0 : modeEnergy P_err g_err 0 Y 0 ≤ 7 := by
    have hsq : ∀ j : Fin 6, Y 0 j ^ 2 ≤ 1 := fun j ↦ by
      have h0 : |Y 0 j| ≤ 1 := by simp only [Y, modeState_zero]; exact hY₀ j
      nlinarith [abs_le.mp h0]
    have ha' := abs_le.mp (show |Y 0 0| ≤ 1 by simp only [Y, modeState_zero]; exact hY₀ 0)
    have hb' := abs_le.mp (show |Y 0 2| ≤ 1 by simp only [Y, modeState_zero]; exact hY₀ 2)
    have hc' := abs_le.mp (show |Y 0 4| ≤ 1 by simp only [Y, modeState_zero]; exact hY₀ 4)
    have ht1 : (-modeFreq P_err.L 0 * Y 0 4 - P_err.l * Y 0 0) ^ 2 ≤ 9 / 4 := by
      rw [modeFreq_P_err]; dsimp only [P_err]
      have hlin : |-(1 : ℝ) * Y 0 4 - (1 / 2 : ℝ) * Y 0 0| ≤ 3 / 2 := by
        rw [abs_le]; constructor <;> linarith [ha', hc']
      nlinarith [abs_le.mp hlin]
    have ht2 : (modeFreq P_err.L 0 * Y 0 0 + Y 0 2 + P_err.l * Y 0 4) ^ 2 ≤ 25 / 4 := by
      rw [modeFreq_P_err]; dsimp only [P_err]
      have hlin : |(1 : ℝ) * Y 0 0 + Y 0 2 + (1 / 2 : ℝ) * Y 0 4| ≤ 5 / 2 := by
        rw [abs_le]; constructor <;> linarith [ha', hb', hc']
      nlinarith [abs_le.mp hlin]
    have h2 : (modeFreq P_err.L 0 * Y 0 2) ^ 2 ≤ 1 := by
      rw [modeFreq_P_err, one_mul]; exact hsq 2
    rw [modeFreq_P_err] at ht1 ht2 h2
    dsimp only [P_err] at ht1 ht2
    rw [modeEnergy_zero, modeFreq_P_err]
    dsimp only [P_err]
    linarith [hsq 1, hsq 3, hsq 5, h2, ht1, ht2]
  have hE_bd : modeEnergy P_err g_err 0 Y t ≤ 7 := hE_le.trans hE0
  have hkm : kernelMass g_err = 1 / 2 := by
    have hF : ∀ τ : ℝ, HasDerivAt (fun x ↦ -(1 / 2 : ℝ) * Real.exp (-x)) (g_err τ) τ := fun τ ↦ by
      simpa [g_err] using (((hasDerivAt_id τ).neg).exp.const_mul (-(1 / 2 : ℝ)))
    have hF_tend : Tendsto (fun τ : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-τ)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (-(1 / 2 : ℝ))
    rw [kernelMass_def]
    simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ ↦ hF x) hA1_err.integrable hF_tend
  have hk_coeff : 1 / 2 ≤ P_err.k₂ - ∫ s in (0 : ℝ)..t, g_err s := by
    have hle := integral_kernel_le_kernelMass hA1_err ht
    rw [hkm] at hle; dsimp only [P_err]; linarith
  have hmem_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g_err (t - s) * (Y t 2 - Y s 2) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (hA1_err.nonneg _ (sub_nonneg.mpr hs.2)) (sq_nonneg _)
  rw [modeEnergy_def, modeFreq_P_err] at hE_bd
  dsimp only [P_err] at hE_bd
  set a := Y t 0; set b := Y t 2; set d := Y t 4
  have hE_sum : Y t 1 ^ 2 + Y t 3 ^ 2 + Y t 5 ^ 2 + (1 / 2 : ℝ) * b ^ 2 +
      (-d - (1 / 2 : ℝ) * a) ^ 2 + (a + b + (1 / 2 : ℝ) * d) ^ 2 ≤ 14 := by
    have hb_le : (1 / 2 : ℝ) * b ^ 2 ≤ (1 - ∫ s in (0 : ℝ)..t, g_err s) * (1 * b) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hk_coeff (sq_nonneg b)
      simpa [P_err] using this
    linarith [hE_bd, hmem_nn, hb_le]
  have ha_d : a ^ 2 + d ^ 2 ≤
      4 * ((-d - (1 / 2 : ℝ) * a) ^ 2 + (a + (1 / 2 : ℝ) * d) ^ 2) := by
    nlinarith [sq_nonneg (a + d)]
  have hsplit_b : (a + (1 / 2 : ℝ) * d) ^ 2 ≤ 2 * (a + b + (1 / 2 : ℝ) * d) ^ 2 + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (a + 2 * b + (1 / 2 : ℝ) * d)]
  have h1sq : 0 ≤ Y t 1 ^ 2 := sq_nonneg _
  have h3sq : 0 ≤ Y t 3 ^ 2 := sq_nonneg _
  have h5sq : 0 ≤ Y t 5 ^ 2 := sq_nonneg _
  have hbsq : 0 ≤ b ^ 2 := sq_nonneg _
  have hss1 : 0 ≤ (-d - (1 / 2 : ℝ) * a) ^ 2 := sq_nonneg _
  have hss2 : 0 ≤ (a + b + (1 / 2 : ℝ) * d) ^ 2 := sq_nonneg _
  have hspatial : a ^ 2 + b ^ 2 + d ^ 2 ≤ 252 := by
    linarith [hE_sum, ha_d, hsplit_b, hbsq, h1sq, h3sq, h5sq]
  have hkin : Y t 1 ^ 2 + Y t 3 ^ 2 + Y t 5 ^ 2 ≤ 14 := by
    linarith [hE_sum, hbsq, hss1, hss2]
  have hasq : 0 ≤ a ^ 2 := sq_nonneg _
  have hdsq : 0 ≤ d ^ 2 := sq_nonneg _
  have h0b : Y t 0 ^ 2 ≤ 256 := by change a ^ 2 ≤ 256; linarith [hspatial, hbsq, hdsq]
  have h1b : Y t 1 ^ 2 ≤ 256 := by linarith [hkin, h3sq, h5sq]
  have h2b : Y t 2 ^ 2 ≤ 256 := by change b ^ 2 ≤ 256; linarith [hspatial, hasq, hdsq]
  have h3b : Y t 3 ^ 2 ≤ 256 := by linarith [hkin, h1sq, h5sq]
  have h4b : Y t 4 ^ 2 ≤ 256 := by change d ^ 2 ≤ 256; linarith [hspatial, hasq, hbsq]
  have h5b : Y t 5 ^ 2 ≤ 256 := by linarith [hkin, h1sq, h3sq]
  have hsq_all : Y t i ^ 2 ≤ 256 := by
    fin_cases i
    · exact h0b
    · exact h1b
    · exact h2b
    · exact h3b
    · exact h4b
    · exact h5b
  rw [← Real.sqrt_sq_eq_abs (Y t i), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
  exact Real.sqrt_le_sqrt (hsq_all.trans (by norm_num))

/-! ### 3. Cubic Polynomial Picard Approximation on `[0, 1]` -/

private noncomputable def P3 (Y₀ : ModeVec) (t : ℝ) (i : Fin 6) : ℝ :=
  let a0 := Y₀ 0; let a1 := Y₀ 1; let b0 := Y₀ 2
  let b1 := Y₀ 3; let c0 := Y₀ 4; let c1 := Y₀ 5
  match i with
  | 0 => a0 + a1 * t + (-5 * a0 / 8 - b0 / 2 - c0 / 2) * t ^ 2 +
      (-5 * a1 / 24 - b1 / 6 - c1 / 6) * t ^ 3
  | 1 => a1 + (-5 * a0 / 4 - b0 - c0) * t +
      (-5 * a1 / 8 - b1 / 2 - c1 / 2) * t ^ 2 +
      (19 * a0 / 32 + 5 * b0 / 8 + c0 / 2) * t ^ 3
  | 2 => b0 + b1 * t + (-a0 / 2 - b0 - c0 / 4) * t ^ 2 +
      (-a1 / 6 + b0 / 12 - b1 / 3 - c1 / 12) * t ^ 3
  | 3 => b1 + (-a0 - 2 * b0 - c0 / 2) * t +
      (-a1 / 2 + b0 / 4 - b1 - c1 / 4) * t ^ 2 +
      (5 * a0 / 8 + 19 * b0 / 24 + b1 / 12 + 7 * c0 / 16) * t ^ 3
  | 4 => c0 + c1 * t + (-a0 / 2 - b0 / 4 - 5 * c0 / 8) * t ^ 2 +
      (-a1 / 6 - b1 / 12 - 5 * c1 / 24) * t ^ 3
  | 5 => c1 + (-a0 - b0 / 2 - 5 * c0 / 4) * t +
      (-a1 / 2 - b1 / 4 - 5 * c1 / 8) * t ^ 2 +
      (a0 / 2 + 7 * b0 / 16 + 15 * c0 / 32) * t ^ 3

private noncomputable def P3_deriv (Y₀ : ModeVec) (t : ℝ) (i : Fin 6) : ℝ :=
  let a0 := Y₀ 0; let a1 := Y₀ 1; let b0 := Y₀ 2
  let b1 := Y₀ 3; let c0 := Y₀ 4; let c1 := Y₀ 5
  match i with
  | 0 => a1 + 2 * (-5 * a0 / 8 - b0 / 2 - c0 / 2) * t +
      3 * (-5 * a1 / 24 - b1 / 6 - c1 / 6) * t ^ 2
  | 1 => (-5 * a0 / 4 - b0 - c0) +
      2 * (-5 * a1 / 8 - b1 / 2 - c1 / 2) * t +
      3 * (19 * a0 / 32 + 5 * b0 / 8 + c0 / 2) * t ^ 2
  | 2 => b1 + 2 * (-a0 / 2 - b0 - c0 / 4) * t +
      3 * (-a1 / 6 + b0 / 12 - b1 / 3 - c1 / 12) * t ^ 2
  | 3 => (-a0 - 2 * b0 - c0 / 2) +
      2 * (-a1 / 2 + b0 / 4 - b1 - c1 / 4) * t +
      3 * (5 * a0 / 8 + 19 * b0 / 24 + b1 / 12 + 7 * c0 / 16) * t ^ 2
  | 4 => c1 + 2 * (-a0 / 2 - b0 / 4 - 5 * c0 / 8) * t +
      3 * (-a1 / 6 - b1 / 12 - 5 * c1 / 24) * t ^ 2
  | 5 => (-a0 - b0 / 2 - 5 * c0 / 4) +
      2 * (-a1 / 2 - b1 / 4 - 5 * c1 / 8) * t +
      3 * (a0 / 2 + 7 * b0 / 16 + 15 * c0 / 32) * t ^ 2

private lemma P3_zero (Y₀ : ModeVec) (i : Fin 6) : P3 Y₀ 0 i = Y₀ i := by
  fin_cases i <;> simp [P3]

private lemma continuous_P3 (Y₀ : ModeVec) (i : Fin 6) : Continuous (fun t ↦ P3 Y₀ t i) := by
  fin_cases i <;> dsimp only [P3] <;> fun_prop

private lemma hasDerivAt_P3 (Y₀ : ModeVec) (t : ℝ) (i : Fin 6) :
    HasDerivAt (fun τ ↦ P3 Y₀ τ i) (P3_deriv Y₀ t i) t := by
  have hd3 : ∀ c₀ c₁ c₂ c₃ : ℝ,
      HasDerivAt (fun τ : ℝ ↦ c₀ + c₁ * τ + c₂ * τ ^ 2 + c₃ * τ ^ 3)
        (c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2) t := fun c₀ c₁ c₂ c₃ ↦ by
    have h0 := (((hasDerivAt_const t c₀).fun_add ((hasDerivAt_id t).const_mul c₁)).fun_add
      ((hasDerivAt_pow 2 t).const_mul c₂)).fun_add ((hasDerivAt_pow 3 t).const_mul c₃)
    refine h0.congr_deriv ?_
    norm_num; ring
  fin_cases i <;> dsimp only [P3, P3_deriv] <;> exact hd3 _ _ _ _

private lemma P3_bound {Y₀ : ModeVec} (hY₀ : ∀ j : Fin 6, |Y₀ j| ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 6) :
    |P3 Y₀ t i| ≤ 9 := by
  have ht1 : t ≤ 1 := ht.2
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have ht3 : t ^ 3 ≤ 1 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have h0 := abs_le.mp (hY₀ 0); have h1 := abs_le.mp (hY₀ 1); have h2 := abs_le.mp (hY₀ 2)
  have h3 := abs_le.mp (hY₀ 3); have h4 := abs_le.mp (hY₀ 4); have h5 := abs_le.mp (hY₀ 5)
  fin_cases i <;> dsimp only [P3] <;> rw [abs_le] <;> constructor <;>
    nlinarith [ht.1, ht.2, ht2, ht3]

private noncomputable def P3_rhs_g1 (Y₀ : ModeVec) (s : ℝ) (i : Fin 6) : ℝ :=
  match i with
  | 0 => P3 Y₀ s 1
  | 1 => -(5 / 4 : ℝ) * P3 Y₀ s 0 - P3 Y₀ s 2 - P3 Y₀ s 4
  | 2 => P3 Y₀ s 3
  | 3 => -P3 Y₀ s 0 - 2 * P3 Y₀ s 2 - (1 / 2 : ℝ) * P3 Y₀ s 4 +
      ∫ τ in (0 : ℝ)..s, g_poly1 (s - τ) * P3 Y₀ τ 2
  | 4 => P3 Y₀ s 5
  | 5 => -P3 Y₀ s 0 - (1 / 2 : ℝ) * P3 Y₀ s 2 - (5 / 4 : ℝ) * P3 Y₀ s 4

private lemma conv_g1_P3_eq (Y₀ : ModeVec) (s : ℝ) :
    ∫ τ in (0 : ℝ)..s, g_poly1 (s - τ) * P3 Y₀ τ 2 =
      (Y₀ 2 / 2) * s + (-Y₀ 2 / 4 + Y₀ 3 / 4) * s ^ 2 +
        (-Y₀ 0 / 12 - Y₀ 2 / 6 - Y₀ 3 / 12 - Y₀ 4 / 24) * s ^ 3 +
        (Y₀ 0 / 48 - Y₀ 1 / 48 + 5 * Y₀ 2 / 96 - Y₀ 3 / 24 + Y₀ 4 / 96 - Y₀ 5 / 96) * s ^ 4 +
        (Y₀ 1 / 240 - Y₀ 2 / 480 + Y₀ 3 / 120 + Y₀ 5 / 480) * s ^ 5 := by
  let a0 := Y₀ 0; let a1 := Y₀ 1; let b0 := Y₀ 2; let b1 := Y₀ 3; let c0 := Y₀ 4; let c1 := Y₀ 5
  let p0 : ℝ := b0
  let p1 : ℝ := b1
  let p2 : ℝ := -a0 / 2 - b0 - c0 / 4
  let p3 : ℝ := -a1 / 6 + b0 / 12 - b1 / 3 - c1 / 12
  have hexp : ∀ τ : ℝ, g_poly1 (s - τ) * P3 Y₀ τ 2 =
      (1 / 2 - s / 2) * (p0 + p1 * τ + p2 * τ ^ 2 + p3 * τ ^ 3) +
        (1 / 2 : ℝ) * (p0 * τ + p1 * τ ^ 2 + p2 * τ ^ 3 + p3 * τ ^ 4) := fun τ ↦ by
    dsimp only [g_poly1, P3, p0, p1, p2, p3, a0, a1, b0, b1, c0, c1]; ring
  have hcongr : ∫ τ in (0 : ℝ)..s, g_poly1 (s - τ) * P3 Y₀ τ 2 =
      ∫ τ in (0 : ℝ)..s, ((1 / 2 - s / 2) * p0 + ((1 / 2 - s / 2) * p1 + (1 / 2) * p0) * τ +
        ((1 / 2 - s / 2) * p2 + (1 / 2) * p1) * τ ^ 2 +
        ((1 / 2 - s / 2) * p3 + (1 / 2) * p2) * τ ^ 3 + ((1 / 2) * p3) * τ ^ 4 +
        0 * τ ^ 5 + 0 * τ ^ 6) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [hexp τ]; ring
  rw [hcongr, integral_poly6]
  dsimp only [p0, p1, p2, p3, a0, a1, b0, b1, c0, c1]; ring

private lemma P3_integral_err {Y₀ : ModeVec} (hY₀ : ∀ j : Fin 6, |Y₀ j| ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 6) :
    |Y₀ i + (∫ s in (0 : ℝ)..t, P3_rhs_g1 Y₀ s i) - P3 Y₀ t i| ≤ t ^ 4 := by
  have hc_rhs : Continuous (fun s ↦ P3_rhs_g1 Y₀ s i) := by
    fin_cases i <;> dsimp only [P3_rhs_g1]
    · exact continuous_P3 Y₀ 1
    · exact ((continuous_const.mul (continuous_P3 Y₀ 0)).sub (continuous_P3 Y₀ 2)).sub
        (continuous_P3 Y₀ 4)
    · exact continuous_P3 Y₀ 3
    · simp_rw [conv_g1_P3_eq]
      exact (((((continuous_P3 Y₀ 0).neg.sub (continuous_const.mul (continuous_P3 Y₀ 2))).sub
        (continuous_const.mul (continuous_P3 Y₀ 4)))).add (by fun_prop))
    · exact continuous_P3 Y₀ 5
    · exact ((continuous_P3 Y₀ 0).neg.sub (continuous_const.mul (continuous_P3 Y₀ 2))).sub
        (continuous_const.mul (continuous_P3 Y₀ 4))
  have hc_der : Continuous (fun s ↦ P3_deriv Y₀ s i) := by
    fin_cases i <;> dsimp only [P3_deriv] <;> fun_prop
  have hftc : P3 Y₀ t i - Y₀ i = ∫ s in (0 : ℝ)..t, P3_deriv Y₀ s i := by
    rw [← P3_zero Y₀ i]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_P3 Y₀ s i) (hc_der.intervalIntegrable 0 t)).symm
  have hdiff : Y₀ i + (∫ s in (0 : ℝ)..t, P3_rhs_g1 Y₀ s i) - P3 Y₀ t i =
      ∫ s in (0 : ℝ)..t, (P3_rhs_g1 Y₀ s i - P3_deriv Y₀ s i) := by
    rw [show Y₀ i + (∫ s in (0 : ℝ)..t, P3_rhs_g1 Y₀ s i) - P3 Y₀ t i =
      (∫ s in (0 : ℝ)..t, P3_rhs_g1 Y₀ s i) - (P3 Y₀ t i - Y₀ i) by ring, hftc]
    exact (intervalIntegral.integral_sub (hc_rhs.intervalIntegrable 0 t)
      (hc_der.intervalIntegrable 0 t)).symm
  have hbd : ∀ s ∈ Icc (0 : ℝ) t, |P3_rhs_g1 Y₀ s i - P3_deriv Y₀ s i| ≤ 4 * s ^ 3 := by
    intro s hs
    have hs1 : s ≤ 1 := hs.2.trans ht.2
    have h0 := abs_le.mp (hY₀ 0); have h1 := abs_le.mp (hY₀ 1); have h2 := abs_le.mp (hY₀ 2)
    have h3 := abs_le.mp (hY₀ 3); have h4 := abs_le.mp (hY₀ 4); have h5 := abs_le.mp (hY₀ 5)
    fin_cases i
    · change |P3_rhs_g1 Y₀ s 0 - P3_deriv Y₀ s 0| ≤ 4 * s ^ 3
      have hid : P3_rhs_g1 Y₀ s 0 - P3_deriv Y₀ s 0 =
          (19 * Y₀ 0 / 32 + 5 * Y₀ 2 / 8 + Y₀ 4 / 2) * s ^ 3 := by
        dsimp only [P3_rhs_g1, P3, P3_deriv]; ring
      rw [hid, abs_mul, abs_of_nonneg (pow_nonneg hs.1 3)]
      have hcf : |19 * Y₀ 0 / 32 + 5 * Y₀ 2 / 8 + Y₀ 4 / 2| ≤ 4 := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right hcf (pow_nonneg hs.1 3)
    · change |P3_rhs_g1 Y₀ s 1 - P3_deriv Y₀ s 1| ≤ 4 * s ^ 3
      have hid : P3_rhs_g1 Y₀ s 1 - P3_deriv Y₀ s 1 =
          (19 * Y₀ 1 / 32 - Y₀ 2 / 12 + 5 * Y₀ 3 / 8 + Y₀ 5 / 2) * s ^ 3 := by
        dsimp only [P3_rhs_g1, P3, P3_deriv]; ring
      rw [hid, abs_mul, abs_of_nonneg (pow_nonneg hs.1 3)]
      have hcf : |19 * Y₀ 1 / 32 - Y₀ 2 / 12 + 5 * Y₀ 3 / 8 + Y₀ 5 / 2| ≤ 4 := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right hcf (pow_nonneg hs.1 3)
    · change |P3_rhs_g1 Y₀ s 2 - P3_deriv Y₀ s 2| ≤ 4 * s ^ 3
      have hid : P3_rhs_g1 Y₀ s 2 - P3_deriv Y₀ s 2 =
          (5 * Y₀ 0 / 8 + 19 * Y₀ 2 / 24 + Y₀ 3 / 12 + 7 * Y₀ 4 / 16) * s ^ 3 := by
        dsimp only [P3_rhs_g1, P3, P3_deriv]; ring
      rw [hid, abs_mul, abs_of_nonneg (pow_nonneg hs.1 3)]
      have hcf : |5 * Y₀ 0 / 8 + 19 * Y₀ 2 / 24 + Y₀ 3 / 12 + 7 * Y₀ 4 / 16| ≤ 4 := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right hcf (pow_nonneg hs.1 3)
    · change |P3_rhs_g1 Y₀ s 3 - P3_deriv Y₀ s 3| ≤ 4 * s ^ 3
      have hid : P3_rhs_g1 Y₀ s 3 - P3_deriv Y₀ s 3 =
          ((-Y₀ 0 / 12 + 5 * Y₀ 1 / 8 - Y₀ 2 / 3 + 19 * Y₀ 3 / 24 - Y₀ 4 / 24 +
            7 * Y₀ 5 / 16) +
            (Y₀ 0 / 48 - Y₀ 1 / 48 + 5 * Y₀ 2 / 96 - Y₀ 3 / 24 + Y₀ 4 / 96 - Y₀ 5 / 96) * s +
            (Y₀ 1 / 240 - Y₀ 2 / 480 + Y₀ 3 / 120 + Y₀ 5 / 480) * s ^ 2) * s ^ 3 := by
        dsimp only [P3_rhs_g1]; rw [conv_g1_P3_eq]; dsimp only [P3, P3_deriv]; ring
      rw [hid, abs_mul, abs_of_nonneg (pow_nonneg hs.1 3)]
      have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs1]
      have hcf : |(-Y₀ 0 / 12 + 5 * Y₀ 1 / 8 - Y₀ 2 / 3 + 19 * Y₀ 3 / 24 - Y₀ 4 / 24 +
            7 * Y₀ 5 / 16) +
            (Y₀ 0 / 48 - Y₀ 1 / 48 + 5 * Y₀ 2 / 96 - Y₀ 3 / 24 + Y₀ 4 / 96 - Y₀ 5 / 96) * s +
            (Y₀ 1 / 240 - Y₀ 2 / 480 + Y₀ 3 / 120 + Y₀ 5 / 480) * s ^ 2| ≤ 4 := by
        rw [abs_le]; constructor <;> nlinarith [hs.1, hs1, hsq]
      exact mul_le_mul_of_nonneg_right hcf (pow_nonneg hs.1 3)
    · change |P3_rhs_g1 Y₀ s 4 - P3_deriv Y₀ s 4| ≤ 4 * s ^ 3
      have hid : P3_rhs_g1 Y₀ s 4 - P3_deriv Y₀ s 4 =
          (Y₀ 0 / 2 + 7 * Y₀ 2 / 16 + 15 * Y₀ 4 / 32) * s ^ 3 := by
        dsimp only [P3_rhs_g1, P3, P3_deriv]; ring
      rw [hid, abs_mul, abs_of_nonneg (pow_nonneg hs.1 3)]
      have hcf : |Y₀ 0 / 2 + 7 * Y₀ 2 / 16 + 15 * Y₀ 4 / 32| ≤ 4 := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right hcf (pow_nonneg hs.1 3)
    · change |P3_rhs_g1 Y₀ s 5 - P3_deriv Y₀ s 5| ≤ 4 * s ^ 3
      have hid : P3_rhs_g1 Y₀ s 5 - P3_deriv Y₀ s 5 =
          (Y₀ 1 / 2 - Y₀ 2 / 24 + 7 * Y₀ 3 / 16 + 15 * Y₀ 5 / 32) * s ^ 3 := by
        dsimp only [P3_rhs_g1, P3, P3_deriv]; ring
      rw [hid, abs_mul, abs_of_nonneg (pow_nonneg hs.1 3)]
      have hcf : |Y₀ 1 / 2 - Y₀ 2 / 24 + 7 * Y₀ 3 / 16 + 15 * Y₀ 5 / 32| ≤ 4 := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right hcf (pow_nonneg hs.1 3)
  rw [hdiff, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
  have hmono : ∫ s in (0 : ℝ)..t, ‖P3_rhs_g1 Y₀ s i - P3_deriv Y₀ s i‖ ≤
      ∫ s in (0 : ℝ)..t, 4 * s ^ 3 := by
    refine intervalIntegral.integral_mono_on ht.1
      ((hc_rhs.sub hc_der).norm.intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun s : ℝ ↦ 4 * s ^ 3).intervalIntegrable 0 t) fun s hs ↦ ?_
    rw [Real.norm_eq_abs]; exact hbd s hs
  exact hmono.trans_eq (by rw [integral_const_mul_pow]; norm_num)

private lemma picard_step_err {Y₀ : ModeVec} (hY₀ : ∀ j : Fin 6, |Y₀ j| ≤ 1)
    {k : ℕ} (hk : k ≤ 3) {M : ℝ} (hM : 0 ≤ M)
    (hprev : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i : Fin 6, |modeState P_err g_err 0 Y₀ s i - P3 Y₀ s i| ≤
      M * s ^ k)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 6) :
    |modeState P_err g_err 0 Y₀ t i - P3 Y₀ t i| ≤ (4 * M / (k + 1 : ℝ) + 2) * t ^ (k + 1) := by
  let Y := modeState P_err g_err 0 Y₀
  have hY_cont : Continuous Y := continuous_modeState P_err hA1_err.continuousOn 0 Y₀
  have hR_cont : Continuous (modeRHS P_err g_err 0 Y) :=
    continuous_modeRHS P_err hA1_err.continuousOn 0 hY_cont
  have hY_ftc : Y t i = Y₀ i + ∫ s in (0 : ℝ)..t, modeRHS P_err g_err 0 Y s i := by
    have hvec := modeState_eq_integral_modeRHS P_err hA1_err.continuousOn 0 Y₀ ht.1
    have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) hvec
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) i) (hR_cont.intervalIntegrable 0 t)] at hproj
    exact hproj
  have hc_rhs_Y : Continuous (fun s ↦ modeRHS P_err g_err 0 Y s i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hR_cont
  have hc_rhs_P3 : Continuous (fun s ↦ P3_rhs_g1 Y₀ s i) := by
    fin_cases i <;> dsimp only [P3_rhs_g1]
    · exact continuous_P3 Y₀ 1
    · exact ((continuous_const.mul (continuous_P3 Y₀ 0)).sub (continuous_P3 Y₀ 2)).sub
        (continuous_P3 Y₀ 4)
    · exact continuous_P3 Y₀ 3
    · simp_rw [conv_g1_P3_eq]
      exact (((((continuous_P3 Y₀ 0).neg.sub (continuous_const.mul (continuous_P3 Y₀ 2))).sub
        (continuous_const.mul (continuous_P3 Y₀ 4)))).add (by fun_prop))
    · exact continuous_P3 Y₀ 5
    · exact ((continuous_P3 Y₀ 0).neg.sub (continuous_const.mul (continuous_P3 Y₀ 2))).sub
        (continuous_const.mul (continuous_P3 Y₀ 4))
  have hsplit : Y t i - P3 Y₀ t i =
      (∫ s in (0 : ℝ)..t, (modeRHS P_err g_err 0 Y s i - P3_rhs_g1 Y₀ s i)) +
        (Y₀ i + (∫ s in (0 : ℝ)..t, P3_rhs_g1 Y₀ s i) - P3 Y₀ t i) := by
    rw [hY_ftc, intervalIntegral.integral_sub (hc_rhs_Y.intervalIntegrable 0 t)
      (hc_rhs_P3.intervalIntegrable 0 t)]
    ring
  have hdiff_bd : ∀ s ∈ Icc (0 : ℝ) t,
      |modeRHS P_err g_err 0 Y s i - P3_rhs_g1 Y₀ s i| ≤
        (4 * M) * s ^ k + (9 / 4 : ℝ) * s ^ 3 := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    have hsk : 0 ≤ s ^ k := pow_nonneg hs.1 k
    have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs.1 3
    have h0 := hprev s hs01 0; have h1 := hprev s hs01 1; have h2 := hprev s hs01 2
    have h3 := hprev s hs01 3; have h4 := hprev s hs01 4; have h5 := hprev s hs01 5
    fin_cases i
    · change |modeRHS P_err g_err 0 Y s 0 - P3_rhs_g1 Y₀ s 0| ≤
        (4 * M) * s ^ k + (9 / 4 : ℝ) * s ^ 3
      rw [modeRHS_zero_eq P_err hA1_err.continuousOn 0 hY_cont s]
      dsimp only [P3_rhs_g1]
      linarith [h1, mul_nonneg hM hsk, hs3]
    · change |modeRHS P_err g_err 0 Y s 1 - P3_rhs_g1 Y₀ s 1| ≤
        (4 * M) * s ^ k + (9 / 4 : ℝ) * s ^ 3
      rw [modeRHS_one_eq P_err hA1_err.continuousOn 0 hY_cont s, modeFreq_P_err]
      dsimp only [P_err, P3_rhs_g1]
      have hid : (-(1 * 1 ^ 2 + (1 / 2) ^ 2 * 1) * Y s 0 - 1 * 1 * Y s 2 -
            1 / 2 * (1 + 1) * 1 * Y s 4) / 1 -
          (-(5 / 4 : ℝ) * P3 Y₀ s 0 - P3 Y₀ s 2 - P3 Y₀ s 4) =
          -(5 / 4 : ℝ) * (Y s 0 - P3 Y₀ s 0) - (Y s 2 - P3 Y₀ s 2) -
            (Y s 4 - P3 Y₀ s 4) := by ring
      rw [hid]
      calc |-(5 / 4 : ℝ) * (Y s 0 - P3 Y₀ s 0) - (Y s 2 - P3 Y₀ s 2) - (Y s 4 - P3 Y₀ s 4)|
          ≤ |-(5 / 4 : ℝ) * (Y s 0 - P3 Y₀ s 0) - (Y s 2 - P3 Y₀ s 2)| +
              |Y s 4 - P3 Y₀ s 4| := abs_sub _ _
        _ ≤ |-(5 / 4 : ℝ) * (Y s 0 - P3 Y₀ s 0)| + |Y s 2 - P3 Y₀ s 2| +
              |Y s 4 - P3 Y₀ s 4| := add_le_add (abs_sub _ _) le_rfl
        _ = (5 / 4 : ℝ) * |Y s 0 - P3 Y₀ s 0| + |Y s 2 - P3 Y₀ s 2| +
              |Y s 4 - P3 Y₀ s 4| := by simp only [abs_neg, abs_mul]; norm_num
        _ ≤ (4 * M) * s ^ k + (9 / 4 : ℝ) * s ^ 3 := by
            linarith [h0, h2, h4, mul_nonneg hM hsk, hs3]
    · change |modeRHS P_err g_err 0 Y s 2 - P3_rhs_g1 Y₀ s 2| ≤
        (4 * M) * s ^ k + (9 / 4 : ℝ) * s ^ 3
      rw [modeRHS_two_eq P_err hA1_err.continuousOn 0 hY_cont s]
      dsimp only [P3_rhs_g1]
      linarith [h3, mul_nonneg hM hsk, hs3]
    · change |modeRHS P_err g_err 0 Y s 3 - P3_rhs_g1 Y₀ s 3| ≤
        (4 * M) * s ^ k + (9 / 4 : ℝ) * s ^ 3
      rw [modeRHS_three_eq P_err hA1_err.continuousOn 0 hY_cont hs.1, modeFreq_P_err]
      dsimp only [P_err, P3_rhs_g1]
      have hlin_bd : |-(Y s 0 - P3 Y₀ s 0) - 2 * (Y s 2 - P3 Y₀ s 2) -
          (1 / 2 : ℝ) * (Y s 4 - P3 Y₀ s 4)| ≤ (7 / 2 : ℝ) * M * s ^ k := by
        calc |-(Y s 0 - P3 Y₀ s 0) - 2 * (Y s 2 - P3 Y₀ s 2) -
              (1 / 2 : ℝ) * (Y s 4 - P3 Y₀ s 4)|
            ≤ |-(Y s 0 - P3 Y₀ s 0) - 2 * (Y s 2 - P3 Y₀ s 2)| +
                |(1 / 2 : ℝ) * (Y s 4 - P3 Y₀ s 4)| := abs_sub _ _
          _ ≤ |-(Y s 0 - P3 Y₀ s 0)| + |2 * (Y s 2 - P3 Y₀ s 2)| +
                |(1 / 2 : ℝ) * (Y s 4 - P3 Y₀ s 4)| := add_le_add (abs_sub _ _) le_rfl
          _ = |Y s 0 - P3 Y₀ s 0| + 2 * |Y s 2 - P3 Y₀ s 2| +
                (1 / 2 : ℝ) * |Y s 4 - P3 Y₀ s 4| := by simp only [abs_neg, abs_mul]; norm_num
          _ ≤ (7 / 2 : ℝ) * M * s ^ k := by linarith [h0, h2, h4]
      have hc1 : Continuous (fun τ : ℝ ↦ g_err (s - τ) * Y τ 2) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.sub continuous_id).neg)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp hY_cont)
      have hc2 : Continuous (fun τ : ℝ ↦ g_poly1 (s - τ) * P3 Y₀ τ 2) :=
        (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).mul
          (continuous_P3 Y₀ 2)
      have hmem_bd : |(∫ τ in (0 : ℝ)..s, g_err (s - τ) * Y τ 2) -
          ∫ τ in (0 : ℝ)..s, g_poly1 (s - τ) * P3 Y₀ τ 2| ≤
          (1 / 2 : ℝ) * M * s ^ k + (9 / 4 : ℝ) * s ^ 3 := by
        rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 s)
          (hc2.intervalIntegrable 0 s), ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
        have hint_bd : ∫ τ in (0 : ℝ)..s, ‖g_err (s - τ) * Y τ 2 -
            g_poly1 (s - τ) * P3 Y₀ τ 2‖ ≤
            ∫ τ in (0 : ℝ)..s, ((1 / 2 : ℝ) * M * τ ^ k + (9 / 4 : ℝ) * s ^ 2) := by
          refine intervalIntegral.integral_mono_on hs.1
            ((hc1.sub hc2).norm.intervalIntegrable 0 s)
            ((by fun_prop : Continuous fun τ : ℝ ↦
              (1 / 2 : ℝ) * M * τ ^ k + (9 / 4 : ℝ) * s ^ 2).intervalIntegrable 0 s)
            fun τ hτ ↦ ?_
          have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hs01.2⟩
          have hst_nn : 0 ≤ s - τ := sub_nonneg.mpr hτ.2
          have hid : g_err (s - τ) * Y τ 2 - g_poly1 (s - τ) * P3 Y₀ τ 2 =
              g_err (s - τ) * (Y τ 2 - P3 Y₀ τ 2) +
                (g_err (s - τ) - g_poly1 (s - τ)) * P3 Y₀ τ 2 := by ring
          rw [Real.norm_eq_abs, hid]
          have hg_le : |g_err (s - τ)| ≤ 1 / 2 := by
            dsimp only [g_err]; rw [abs_of_nonneg (by positivity)]
            have hexp : Real.exp (-(s - τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            linarith
          have hdiff_g : |g_err (s - τ) - g_poly1 (s - τ)| ≤ s ^ 2 / 4 := by
            have hb := g_err_poly1_bound hst_nn
            have hsq_le : (s - τ) ^ 2 ≤ s ^ 2 := by nlinarith [hτ.1, hτ.2]
            linarith
          have h1_term : |g_err (s - τ) * (Y τ 2 - P3 Y₀ τ 2)| ≤ (1 / 2 : ℝ) * M * τ ^ k := by
            rw [abs_mul]
            calc |g_err (s - τ)| * |Y τ 2 - P3 Y₀ τ 2|
                ≤ (1 / 2 : ℝ) * (M * τ ^ k) :=
                  mul_le_mul hg_le (hprev τ hτ01 2) (abs_nonneg _) (by positivity)
              _ = (1 / 2 : ℝ) * M * τ ^ k := by ring
          have h2_term : |(g_err (s - τ) - g_poly1 (s - τ)) * P3 Y₀ τ 2| ≤ (9 / 4 : ℝ) * s ^ 2 := by
            rw [abs_mul]
            calc |g_err (s - τ) - g_poly1 (s - τ)| * |P3 Y₀ τ 2|
                ≤ (s ^ 2 / 4) * 9 :=
                  mul_le_mul hdiff_g (P3_bound hY₀ hτ01 2) (abs_nonneg _) (by positivity)
              _ = (9 / 4 : ℝ) * s ^ 2 := by ring
          exact (abs_add_le _ _).trans (add_le_add h1_term h2_term)
        have hpow_int : ∫ τ in (0 : ℝ)..s, ((1 / 2 : ℝ) * M * τ ^ k + (9 / 4 : ℝ) * s ^ 2) =
            ((1 / 2 : ℝ) * M / (k + 1 : ℝ)) * s ^ (k + 1) + (9 / 4 : ℝ) * s ^ 3 := by
          rw [show (fun τ : ℝ ↦ (1 / 2 : ℝ) * M * τ ^ k + (9 / 4 : ℝ) * s ^ 2) =
              fun τ ↦ ((1 / 2 : ℝ) * M) * τ ^ k + (9 / 4 : ℝ) * s ^ 2 by ext τ; ring,
            intervalIntegral.integral_add
              (((continuous_pow k).const_mul ((1 / 2 : ℝ) * M)).intervalIntegrable 0 s)
              (continuous_const.intervalIntegrable 0 s),
            integral_const_mul_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          ring
        have hsk1 : s ^ (k + 1) ≤ s ^ k := by
          rw [pow_succ]; nlinarith [hs.1, hs01.2, hsk]
        have hdiv_le : (1 / 2 : ℝ) * M / (k + 1 : ℝ) ≤ (1 / 2 : ℝ) * M :=
          div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hm_le : ((1 / 2 : ℝ) * M / (k + 1 : ℝ)) * s ^ (k + 1) ≤ (1 / 2 : ℝ) * M * s ^ k :=
          calc ((1 / 2 : ℝ) * M / (k + 1 : ℝ)) * s ^ (k + 1)
              ≤ ((1 / 2 : ℝ) * M) * s ^ (k + 1) :=
                mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hs.1 (k + 1))
            _ ≤ ((1 / 2 : ℝ) * M) * s ^ k := mul_le_mul_of_nonneg_left hsk1 (by positivity)
        linarith [hint_bd, hpow_int, hm_le]
      have htot : (-1 * 1 * Y s 0 - (1 * 1 ^ 2 + 1) * Y s 2 - 1 / 2 * 1 * Y s 4) / 1 +
            1 ^ 2 / 1 * (∫ τ in (0 : ℝ)..s, g_err (s - τ) * Y τ 2) -
            (-P3 Y₀ s 0 - 2 * P3 Y₀ s 2 - 1 / 2 * P3 Y₀ s 4 +
              ∫ τ in (0 : ℝ)..s, g_poly1 (s - τ) * P3 Y₀ τ 2) =
          (-(Y s 0 - P3 Y₀ s 0) - 2 * (Y s 2 - P3 Y₀ s 2) - (1 / 2 : ℝ) * (Y s 4 - P3 Y₀ s 4)) +
            ((∫ τ in (0 : ℝ)..s, g_err (s - τ) * Y τ 2) -
              ∫ τ in (0 : ℝ)..s, g_poly1 (s - τ) * P3 Y₀ τ 2) := by ring
      rw [htot]
      exact (abs_add_le _ _).trans (by linarith [hlin_bd, hmem_bd])
    · change |modeRHS P_err g_err 0 Y s 4 - P3_rhs_g1 Y₀ s 4| ≤
        (4 * M) * s ^ k + (9 / 4 : ℝ) * s ^ 3
      rw [modeRHS_four_eq P_err hA1_err.continuousOn 0 hY_cont s]
      dsimp only [P3_rhs_g1]
      linarith [h5, mul_nonneg hM hsk, hs3]
    · change |modeRHS P_err g_err 0 Y s 5 - P3_rhs_g1 Y₀ s 5| ≤
        (4 * M) * s ^ k + (9 / 4 : ℝ) * s ^ 3
      rw [modeRHS_five_eq P_err hA1_err.continuousOn 0 hY_cont s, modeFreq_P_err]
      dsimp only [P_err, P3_rhs_g1]
      have hid : (-(1 / 2 : ℝ) * (1 + 1) * 1 * Y s 0 - 1 / 2 * 1 * Y s 2 -
            (1 * 1 ^ 2 + (1 / 2) ^ 2 * 1) * Y s 4) / 1 -
          (-P3 Y₀ s 0 - 1 / 2 * P3 Y₀ s 2 - 5 / 4 * P3 Y₀ s 4) =
          -(Y s 0 - P3 Y₀ s 0) - (1 / 2 : ℝ) * (Y s 2 - P3 Y₀ s 2) -
            (5 / 4 : ℝ) * (Y s 4 - P3 Y₀ s 4) := by ring
      rw [hid]
      calc |-(Y s 0 - P3 Y₀ s 0) - (1 / 2 : ℝ) * (Y s 2 - P3 Y₀ s 2) -
            (5 / 4 : ℝ) * (Y s 4 - P3 Y₀ s 4)|
          ≤ |-(Y s 0 - P3 Y₀ s 0) - (1 / 2 : ℝ) * (Y s 2 - P3 Y₀ s 2)| +
              |(5 / 4 : ℝ) * (Y s 4 - P3 Y₀ s 4)| := abs_sub _ _
        _ ≤ |-(Y s 0 - P3 Y₀ s 0)| + |(1 / 2 : ℝ) * (Y s 2 - P3 Y₀ s 2)| +
              |(5 / 4 : ℝ) * (Y s 4 - P3 Y₀ s 4)| := add_le_add (abs_sub _ _) le_rfl
        _ = |Y s 0 - P3 Y₀ s 0| + (1 / 2 : ℝ) * |Y s 2 - P3 Y₀ s 2| +
              (5 / 4 : ℝ) * |Y s 4 - P3 Y₀ s 4| := by simp only [abs_neg, abs_mul]; norm_num
        _ ≤ (4 * M) * s ^ k + (9 / 4 : ℝ) * s ^ 3 := by
            linarith [h0, h2, h4, mul_nonneg hM hsk, hs3]
  have hint_err : |∫ s in (0 : ℝ)..t, (modeRHS P_err g_err 0 Y s i - P3_rhs_g1 Y₀ s i)| ≤
      (4 * M / (k + 1 : ℝ) + 1) * t ^ (k + 1) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    have hmono : ∫ s in (0 : ℝ)..t, ‖modeRHS P_err g_err 0 Y s i - P3_rhs_g1 Y₀ s i‖ ≤
        ∫ s in (0 : ℝ)..t, ((4 * M) * s ^ k + (9 / 4 : ℝ) * s ^ 3) := by
      refine intervalIntegral.integral_mono_on ht.1
        ((hc_rhs_Y.sub hc_rhs_P3).norm.intervalIntegrable 0 t)
        ((by fun_prop : Continuous fun s : ℝ ↦ (4 * M) * s ^ k + (9 / 4 : ℝ) * s ^ 3
          ).intervalIntegrable 0 t) fun s hs ↦ by rw [Real.norm_eq_abs]; exact hdiff_bd s hs
    have hint_val : ∫ s in (0 : ℝ)..t, ((4 * M) * s ^ k + (9 / 4 : ℝ) * s ^ 3) =
        (4 * M / (k + 1 : ℝ)) * t ^ (k + 1) + (9 / 16 : ℝ) * t ^ 4 := by
      rw [intervalIntegral.integral_add
          (((continuous_pow k).const_mul (4 * M)).intervalIntegrable 0 t)
          (((continuous_pow 3).const_mul (9 / 4 : ℝ)).intervalIntegrable 0 t),
        integral_const_mul_pow, integral_const_mul_pow]
      norm_num; ring
    have ht4_le : t ^ 4 ≤ t ^ (k + 1) :=
      pow_le_pow_of_le_one ht.1 ht.2 (by omega)
    nlinarith [hint_val, ht4_le, pow_nonneg ht.1 (k + 1)]
  have ht4_le : t ^ 4 ≤ t ^ (k + 1) := pow_le_pow_of_le_one ht.1 ht.2 (by omega)
  have hp3 := P3_integral_err hY₀ ht i
  rw [hsplit]
  exact (abs_add_le _ _).trans (by nlinarith [hint_err, hp3, ht4_le])

private lemma modeState_err_taylor4 {Y₀ : ModeVec} (hY₀ : ∀ j : Fin 6, |Y₀ j| ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 6) :
    |modeState P_err g_err 0 Y₀ t i - P3 Y₀ t i| ≤ 279 * t ^ 4 := by
  have h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j : Fin 6,
      |modeState P_err g_err 0 Y₀ s j - P3 Y₀ s j| ≤ 25 * s ^ 0 := fun s hs j ↦ by
    rw [pow_zero, mul_one]
    have ha := modeState_err_uniform_bound hY₀ hs.1 j
    have hb := P3_bound hY₀ hs j
    exact (abs_sub _ _).trans (by linarith)
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j : Fin 6,
      |modeState P_err g_err 0 Y₀ s j - P3 Y₀ s j| ≤ 102 * s ^ 1 := fun s hs j ↦ by
    have h := picard_step_err hY₀ (k := 0) (by omega) (by norm_num) h0 hs j
    norm_num at h; simpa [pow_one] using h
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j : Fin 6,
      |modeState P_err g_err 0 Y₀ s j - P3 Y₀ s j| ≤ 206 * s ^ 2 := fun s hs j ↦ by
    have h := picard_step_err hY₀ (k := 1) (by omega) (by norm_num) h1 hs j
    norm_num at h; exact h
  have h3 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j : Fin 6,
      |modeState P_err g_err 0 Y₀ s j - P3 Y₀ s j| ≤ 277 * s ^ 3 := fun s hs j ↦ by
    have h := picard_step_err hY₀ (k := 2) (by omega) (by norm_num) h2 hs j
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hs.1 3))
  have h4 := picard_step_err hY₀ (k := 3) (by omega) (by norm_num) h3 ht i
  norm_num at h4; exact h4

/-! ### 4. Memory Functional `Z4` Approximation to Order `t⁵` -/

private noncomputable def Z4 (Y₀ : ModeVec) (t : ℝ) : ℝ :=
  (Y₀ 2 / 2) * t + (-Y₀ 2 / 4 + Y₀ 3 / 4) * t ^ 2 +
    (-Y₀ 0 / 12 - Y₀ 2 / 12 - Y₀ 3 / 12 - Y₀ 4 / 24) * t ^ 3 +
    (Y₀ 0 / 48 - Y₀ 1 / 48 + Y₀ 2 / 32 - Y₀ 3 / 48 + Y₀ 4 / 96 - Y₀ 5 / 96) * t ^ 4

private lemma conv_g3_P3_eq (Y₀ : ModeVec) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, g_poly3 (t - s) * P3 Y₀ s 2 =
      Z4 Y₀ t +
        (-Y₀ 0 / 240 + Y₀ 1 / 240 - Y₀ 2 / 96 + Y₀ 3 / 240 - Y₀ 4 / 480 + Y₀ 5 / 480) * t ^ 5 +
        (Y₀ 0 / 1440 - Y₀ 1 / 1440 + Y₀ 2 / 576 - Y₀ 3 / 720 +
          Y₀ 4 / 2880 - Y₀ 5 / 2880) * t ^ 6 +
        (Y₀ 1 / 10080 - Y₀ 2 / 20160 + Y₀ 3 / 5040 + Y₀ 5 / 20160) * t ^ 7 := by
  let a0 := Y₀ 0; let a1 := Y₀ 1; let b0 := Y₀ 2; let b1 := Y₀ 3; let c0 := Y₀ 4; let c1 := Y₀ 5
  let p0 : ℝ := b0
  let p1 : ℝ := b1
  let p2 : ℝ := -a0 / 2 - b0 - c0 / 4
  let p3 : ℝ := -a1 / 6 + b0 / 12 - b1 / 3 - c1 / 12
  let k0 := 1 / 2 - t / 2 + t ^ 2 / 4 - t ^ 3 / 12
  let k1 := 1 / 2 - t / 2 + t ^ 2 / 4
  let k2 := 1 / 4 - t / 4
  let k3 := (1 / 12 : ℝ)
  have hexp : ∀ s : ℝ, g_poly3 (t - s) * P3 Y₀ s 2 =
      (k0 + k1 * s + k2 * s ^ 2 + k3 * s ^ 3) * (p0 + p1 * s + p2 * s ^ 2 + p3 * s ^ 3) := by
    intro s; dsimp only [g_poly3, P3, k0, k1, k2, k3, p0, p1, p2, p3, a0, a1, b0, b1, c0, c1]; ring
  let q0 := k0 * p0
  let q1 := k0 * p1 + k1 * p0
  let q2 := k0 * p2 + k1 * p1 + k2 * p0
  let q3 := k0 * p3 + k1 * p2 + k2 * p1 + k3 * p0
  let q4 := k1 * p3 + k2 * p2 + k3 * p1
  let q5 := k2 * p3 + k3 * p2
  let q6 := k3 * p3
  have hcongr : ∫ s in (0 : ℝ)..t, g_poly3 (t - s) * P3 Y₀ s 2 =
      ∫ s in (0 : ℝ)..t,
        (q0 + q1 * s + q2 * s ^ 2 + q3 * s ^ 3 + q4 * s ^ 4 + q5 * s ^ 5 + q6 * s ^ 6) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hexp s]; dsimp only [q0, q1, q2, q3, q4, q5, q6]; ring
  rw [hcongr, integral_poly6]
  dsimp only [q0, q1, q2, q3, q4, q5, q6, k0, k1, k2, k3, p0, p1, p2, p3,
    a0, a1, b0, b1, c0, c1, Z4]
  ring

private lemma conv_g_err_taylor5 {Y₀ : ModeVec} (hY₀ : ∀ j : Fin 6, |Y₀ j| ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(∫ s in (0 : ℝ)..t, g_err (t - s) * modeState P_err g_err 0 Y₀ s 2) - Z4 Y₀ t| ≤
      30 * t ^ 5 := by
  let Y := modeState P_err g_err 0 Y₀
  have hY_cont : Continuous Y := continuous_modeState P_err hA1_err.continuousOn 0 Y₀
  have hc1 : Continuous (fun s : ℝ ↦ g_err (t - s) * Y s 2) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp hY_cont)
  have hc2 : Continuous (fun s : ℝ ↦ g_err (t - s) * P3 Y₀ s 2) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg)).mul
      (continuous_P3 Y₀ 2)
  have hc3 : Continuous (fun s : ℝ ↦ g_poly3 (t - s) * P3 Y₀ s 2) := by
    have hg3 : Continuous (fun s : ℝ ↦ g_poly3 (t - s)) := by dsimp only [g_poly3]; fun_prop
    exact hg3.mul (continuous_P3 Y₀ 2)
  have hI1 : |∫ s in (0 : ℝ)..t, (g_err (t - s) * Y s 2 - g_err (t - s) * P3 Y₀ s 2)| ≤
      28 * t ^ 5 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    have hmono : ∫ s in (0 : ℝ)..t, ‖g_err (t - s) * Y s 2 - g_err (t - s) * P3 Y₀ s 2‖ ≤
        ∫ s in (0 : ℝ)..t, 140 * s ^ 4 := by
      refine intervalIntegral.integral_mono_on ht.1
        ((hc1.sub hc2).norm.intervalIntegrable 0 t)
        ((by fun_prop : Continuous fun s : ℝ ↦ 140 * s ^ 4).intervalIntegrable 0 t) fun s hs ↦ ?_
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      have hg_le : |g_err (t - s)| ≤ 1 / 2 := by
        dsimp only [g_err]; rw [abs_of_nonneg (by positivity)]
        have := Real.exp_le_one_iff.mpr (by linarith [hs.2] : -(t - s) ≤ 0)
        linarith
      calc |g_err (t - s)| * |Y s 2 - P3 Y₀ s 2|
          ≤ (1 / 2 : ℝ) * (279 * s ^ 4) :=
            mul_le_mul hg_le (modeState_err_taylor4 hY₀ hs01 2) (abs_nonneg _) (by positivity)
        _ ≤ 140 * s ^ 4 := by nlinarith [pow_nonneg hs.1 4]
    have hint : ∫ s in (0 : ℝ)..t, (140 : ℝ) * s ^ 4 = 28 * t ^ 5 := by
      rw [integral_const_mul_pow]; norm_num; ring
    nlinarith [hmono, hint, pow_nonneg ht.1 5]
  have hI2 : |∫ s in (0 : ℝ)..t, (g_err (t - s) * P3 Y₀ s 2 - g_poly3 (t - s) * P3 Y₀ s 2)| ≤
      t ^ 5 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    have hmono : ∫ s in (0 : ℝ)..t, ‖g_err (t - s) * P3 Y₀ s 2 - g_poly3 (t - s) * P3 Y₀ s 2‖ ≤
        ∫ _ in (0 : ℝ)..t, (9 / 48 : ℝ) * t ^ 4 := by
      refine intervalIntegral.integral_mono_on ht.1
        ((hc2.sub hc3).norm.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) fun s hs ↦ ?_
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      have hg_bd : |g_err (t - s) - g_poly3 (t - s)| ≤ t ^ 4 / 48 := by
        have hb := g_err_poly3_bound (sub_nonneg.mpr hs.2)
        have hts : t - s ≤ t := sub_le_self t hs.1
        have hp4 : (t - s) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (sub_nonneg.mpr hs.2) hts 4
        linarith
      calc |g_err (t - s) - g_poly3 (t - s)| * |P3 Y₀ s 2|
          ≤ (t ^ 4 / 48) * 9 :=
            mul_le_mul hg_bd (P3_bound hY₀ hs01 2) (abs_nonneg _) (by positivity)
        _ = (9 / 48 : ℝ) * t ^ 4 := by ring
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    nlinarith [hmono, pow_nonneg ht.1 5]
  have hI3 : |(∫ s in (0 : ℝ)..t, g_poly3 (t - s) * P3 Y₀ s 2) - Z4 Y₀ t| ≤ t ^ 5 := by
    rw [conv_g3_P3_eq]
    have hid : Z4 Y₀ t +
          (-Y₀ 0 / 240 + Y₀ 1 / 240 - Y₀ 2 / 96 + Y₀ 3 / 240 - Y₀ 4 / 480 + Y₀ 5 / 480) * t ^ 5 +
          (Y₀ 0 / 1440 - Y₀ 1 / 1440 + Y₀ 2 / 576 - Y₀ 3 / 720 +
            Y₀ 4 / 2880 - Y₀ 5 / 2880) * t ^ 6 +
          (Y₀ 1 / 10080 - Y₀ 2 / 20160 + Y₀ 3 / 5040 + Y₀ 5 / 20160) * t ^ 7 - Z4 Y₀ t =
        ((-Y₀ 0 / 240 + Y₀ 1 / 240 - Y₀ 2 / 96 + Y₀ 3 / 240 - Y₀ 4 / 480 + Y₀ 5 / 480) +
          (Y₀ 0 / 1440 - Y₀ 1 / 1440 + Y₀ 2 / 576 - Y₀ 3 / 720 +
            Y₀ 4 / 2880 - Y₀ 5 / 2880) * t +
          (Y₀ 1 / 10080 - Y₀ 2 / 20160 + Y₀ 3 / 5040 + Y₀ 5 / 20160) * t ^ 2) * t ^ 5 := by ring
    rw [hid, abs_mul, abs_of_nonneg (pow_nonneg ht.1 5)]
    have h0 := abs_le.mp (hY₀ 0); have h1 := abs_le.mp (hY₀ 1); have h2 := abs_le.mp (hY₀ 2)
    have h3 := abs_le.mp (hY₀ 3); have h4 := abs_le.mp (hY₀ 4); have h5 := abs_le.mp (hY₀ 5)
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hcf : |(-Y₀ 0 / 240 + Y₀ 1 / 240 - Y₀ 2 / 96 + Y₀ 3 / 240 - Y₀ 4 / 480 + Y₀ 5 / 480) +
          (Y₀ 0 / 1440 - Y₀ 1 / 1440 + Y₀ 2 / 576 - Y₀ 3 / 720 +
            Y₀ 4 / 2880 - Y₀ 5 / 2880) * t +
          (Y₀ 1 / 10080 - Y₀ 2 / 20160 + Y₀ 3 / 5040 + Y₀ 5 / 20160) * t ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, ht2]
    nlinarith [hcf, pow_nonneg ht.1 5]
  have hsplit : (∫ s in (0 : ℝ)..t, g_err (t - s) * Y s 2) - Z4 Y₀ t =
      (∫ s in (0 : ℝ)..t, (g_err (t - s) * Y s 2 - g_err (t - s) * P3 Y₀ s 2)) +
      (∫ s in (0 : ℝ)..t, (g_err (t - s) * P3 Y₀ s 2 - g_poly3 (t - s) * P3 Y₀ s 2)) +
      ((∫ s in (0 : ℝ)..t, g_poly3 (t - s) * P3 Y₀ s 2) - Z4 Y₀ t) := by
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t),
      intervalIntegral.integral_sub (hc2.intervalIntegrable 0 t) (hc3.intervalIntegrable 0 t)]
    ring
  rw [hsplit]
  have h12 := abs_add_le
    (∫ s in (0 : ℝ)..t, (g_err (t - s) * Y s 2 - g_err (t - s) * P3 Y₀ s 2))
    (∫ s in (0 : ℝ)..t, (g_err (t - s) * P3 Y₀ s 2 - g_poly3 (t - s) * P3 Y₀ s 2))
  exact (abs_add_le _ _).trans (by linarith [h12, hI1, hI2, hI3])

/-! ### 5. `4 × 4` Linear System Solvability at `t₁ = 1 / 10^11` -/

private noncomputable def det3 (x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℝ) : ℝ :=
  x0 * (y1 * z2 - y2 * z1) - x1 * (y0 * z2 - y2 * z0) + x2 * (y0 * z1 - y1 * z0)

private noncomputable def cof3 (m0 m1 m2 : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  match j with
  | 0 => -det3 (m0 1) (m0 2) (m0 3) (m1 1) (m1 2) (m1 3) (m2 1) (m2 2) (m2 3)
  | 1 =>  det3 (m0 0) (m0 2) (m0 3) (m1 0) (m1 2) (m1 3) (m2 0) (m2 2) (m2 3)
  | 2 => -det3 (m0 0) (m0 1) (m0 3) (m1 0) (m1 1) (m1 3) (m2 0) (m2 1) (m2 3)
  | 3 =>  det3 (m0 0) (m0 1) (m0 2) (m1 0) (m1 1) (m1 2) (m2 0) (m2 1) (m2 2)

private noncomputable def det4 (m0 m1 m2 m3 : Fin 4 → ℝ) : ℝ :=
  m3 0 * cof3 m0 m1 m2 0 + m3 1 * cof3 m0 m1 m2 1 +
    m3 2 * cof3 m0 m1 m2 2 + m3 3 * cof3 m0 m1 m2 3

private lemma det4_zero_0 (m0 m1 m2 : Fin 4 → ℝ) : det4 m0 m1 m2 m0 = 0 := by
  dsimp only [det4, cof3, det3]; ring

private lemma det4_zero_1 (m0 m1 m2 : Fin 4 → ℝ) : det4 m0 m1 m2 m1 = 0 := by
  dsimp only [det4, cof3, det3]; ring

private lemma det4_zero_2 (m0 m1 m2 : Fin 4 → ℝ) : det4 m0 m1 m2 m2 = 0 := by
  dsimp only [det4, cof3, det3]; ring

private lemma det4_diff (m0 m1 m2 m3 p0 p1 p2 p3 : Fin 4 → ℝ) :
    det4 m0 m1 m2 m3 - det4 p0 p1 p2 p3 =
      det4 (m0 - p0) m1 m2 m3 + det4 p0 (m1 - p1) m2 m3 +
        det4 p0 p1 (m2 - p2) m3 + det4 p0 p1 p2 (m3 - p3) := by
  dsimp only [det4, cof3, det3, Pi.sub_apply]; ring

private lemma abs_det3_le {x0 x1 x2 y0 y1 y2 z0 z1 z2 Bx By Bz : ℝ}
    (hx0 : |x0| ≤ Bx) (hx1 : |x1| ≤ Bx) (hx2 : |x2| ≤ Bx)
    (hy0 : |y0| ≤ By) (hy1 : |y1| ≤ By) (hy2 : |y2| ≤ By)
    (hz0 : |z0| ≤ Bz) (hz1 : |z1| ≤ Bz) (hz2 : |z2| ≤ Bz) :
    |det3 x0 x1 x2 y0 y1 y2 z0 z1 z2| ≤ 6 * Bx * By * Bz := by
  have hBx : 0 ≤ Bx := (abs_nonneg x0).trans hx0
  have hBy : 0 ≤ By := (abs_nonneg y0).trans hy0
  have hBz : 0 ≤ Bz := (abs_nonneg z0).trans hz0
  have hmul : ∀ {u v w : ℝ}, |u| ≤ Bx → |v| ≤ By → |w| ≤ Bz → |u * (v * w)| ≤ Bx * By * Bz :=
    fun {u v w} hu hv hw ↦ by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul hu (mul_le_mul hv hw (abs_nonneg w) hBy)
        (mul_nonneg (abs_nonneg v) (abs_nonneg w)) hBx).trans_eq (by ring)
  have hsub : ∀ a b : ℝ, |a| ≤ Bx * By * Bz → |b| ≤ Bx * By * Bz → |a - b| ≤ 2 * Bx * By * Bz :=
    fun a b ha hb ↦ (abs_sub a b).trans (by linarith)
  have heq : det3 x0 x1 x2 y0 y1 y2 z0 z1 z2 =
      (x0 * (y1 * z2) - x0 * (y2 * z1)) - (x1 * (y0 * z2) - x1 * (y2 * z0)) +
        (x2 * (y0 * z1) - x2 * (y1 * z0)) := by
    dsimp only [det3]; ring
  rw [heq]
  have t1 := hsub _ _ (hmul hx0 hy1 hz2) (hmul hx0 hy2 hz1)
  have t2 := hsub _ _ (hmul hx1 hy0 hz2) (hmul hx1 hy2 hz0)
  have t3 := hsub _ _ (hmul hx2 hy0 hz1) (hmul hx2 hy1 hz0)
  have h12 := abs_sub (x0 * (y1 * z2) - x0 * (y2 * z1)) (x1 * (y0 * z2) - x1 * (y2 * z0))
  exact (abs_add_le _ _).trans (by linarith [h12, t1, t2, t3])

private lemma abs_det4_le {a0 a1 a2 a3 : Fin 4 → ℝ} {B0 B1 B2 B3 : ℝ}
    (h0 : ∀ j, |a0 j| ≤ B0) (h1 : ∀ j, |a1 j| ≤ B1)
    (h2 : ∀ j, |a2 j| ≤ B2) (h3 : ∀ j, |a3 j| ≤ B3) :
    |det4 a0 a1 a2 a3| ≤ 24 * B0 * B1 * B2 * B3 := by
  have hB0 : 0 ≤ B0 := (abs_nonneg (a0 0)).trans (h0 0)
  have hB1 : 0 ≤ B1 := (abs_nonneg (a1 0)).trans (h1 0)
  have hB2 : 0 ≤ B2 := (abs_nonneg (a2 0)).trans (h2 0)
  have hc0 : |cof3 a0 a1 a2 0| ≤ 6 * B0 * B1 * B2 := by
    rw [cof3, abs_neg]
    exact abs_det3_le (h0 1) (h0 2) (h0 3) (h1 1) (h1 2) (h1 3) (h2 1) (h2 2) (h2 3)
  have hc1 : |cof3 a0 a1 a2 1| ≤ 6 * B0 * B1 * B2 :=
    abs_det3_le (h0 0) (h0 2) (h0 3) (h1 0) (h1 2) (h1 3) (h2 0) (h2 2) (h2 3)
  have hc2 : |cof3 a0 a1 a2 2| ≤ 6 * B0 * B1 * B2 := by
    rw [cof3, abs_neg]
    exact abs_det3_le (h0 0) (h0 1) (h0 3) (h1 0) (h1 1) (h1 3) (h2 0) (h2 1) (h2 3)
  have hc3 : |cof3 a0 a1 a2 3| ≤ 6 * B0 * B1 * B2 :=
    abs_det3_le (h0 0) (h0 1) (h0 2) (h1 0) (h1 1) (h1 2) (h2 0) (h2 1) (h2 2)
  have hp : ∀ j : Fin 4, |cof3 a0 a1 a2 j| ≤ 6 * B0 * B1 * B2 →
      |a3 j * cof3 a0 a1 a2 j| ≤ 6 * B0 * B1 * B2 * B3 := fun j hcj ↦ by
    rw [abs_mul]
    exact (mul_le_mul (h3 j) hcj (abs_nonneg _) ((abs_nonneg (a3 j)).trans (h3 j))).trans_eq
      (by ring)
  dsimp only [det4]
  have s01 := (abs_add_le _ _).trans (add_le_add (hp 0 hc0) (hp 1 hc1))
  have s012 := (abs_add_le _ _).trans (add_le_add s01 (hp 2 hc2))
  exact ((abs_add_le _ _).trans (add_le_add s012 (hp 3 hc3))).trans_eq (by ring)

private noncomputable def basisModeVec (j : Fin 4) : ModeVec :=
  match j with
  | 0 => mkModeVec 0 0 1 0 0 0
  | 1 => mkModeVec 0 0 0 1 0 0
  | 2 => mkModeVec 1 0 0 0 0 0
  | 3 => mkModeVec 0 1 0 0 0 0

private lemma basisModeVec_unit (i : Fin 6) (k : Fin 4) : |basisModeVec k i| ≤ 1 := by
  fin_cases k <;> fin_cases i <;> simp [basisModeVec]

private lemma basisModeVec_bound (k : Fin 4) (i : Fin 6) : |basisModeVec k i| ≤ 1 :=
  basisModeVec_unit i k

/-! ### 6. Main Case 1 Counterexample for Lemma 3.1 (`\label{l1s3}`, `main.tex:484`) -/

/-- **Erratum Item 6 Counterexample** (`\label{l1s3}`, `\eqref{e1s3}`, `main.tex:484`):
with explicit parameters `(L, l, k₁, k₂, k₃, ρ₁, ρ₂) = (π, 1 / 2, 1, 1, 1, 1, 1)` and relaxation
kernel `g(t) = (1 / 2) exp(-t)` satisfying both `(A1)` and `(A2)` (`ξ ≡ 1, p = 1`), there exists
a smooth global weak solution `(φ, ψ, w)` (from a single `n = 0` Fourier mode) for which the
printed `\eqref{e1s3}` bound (`\forall \delta > 0`) fails for large `δ > 1`, because at `t₁ = 10⁻¹¹`
one has `ψ(t₁) = ψ_t(t₁) = φ_x(t₁) + ψ(t₁) + l w(t₁) = 0` while `I₁'(t₁) = ‖Mg‖² > 0`. -/
theorem errata_multiplierI1_printed_counterexample :
    ∃ (P : BresseParams) (g ξ : ℝ → ℝ) (p : ℝ)
      (φ₀ : SpaceH1 P.L) (φ₁ : SpaceL2 P.L)
      (ψ₀ : SpaceH1 P.L) (ψ₁ : SpaceL2 P.L)
      (w₀ : SpaceH1 P.L) (w₁ : SpaceL2 P.L)
      (φ ψ w : ℝ → SpaceH1 P.L),
      RelaxationHypA1 P g ∧ RelaxationHypA2 g ξ p ∧
      IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w ∧
      ¬ ∃ c > 0, ∀ t ≥ 0, ∀ δ > 0, ∃ d₁ : ℝ,
        HasDerivWithinAt (multiplierI1 P g ψ) d₁ (Ici 0) t ∧
        d₁ ≤ -P.ρ₂ * ((∫ s in (0 : ℝ)..t, g s) - δ) * ‖dtL2 ψ t‖ ^ 2 +
          δ * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 +
          c * δ * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
          (c / δ) * (memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t -
            memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ s)) t) := by
  let t₁ : ℝ := 1 / 100000000000
  have ht₁_pos : 0 < t₁ := by norm_num [t₁]
  have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁_pos.le, by norm_num [t₁]⟩
  let Yb : Fin 4 → ℝ → ModeVec := fun k t ↦ modeState P_err g_err 0 (basisModeVec k) t
  let m0 : Fin 4 → ℝ := fun k ↦ Yb k t₁ 2
  let m1 : Fin 4 → ℝ := fun k ↦ Yb k t₁ 3
  let m2 : Fin 4 → ℝ := fun k ↦ Yb k t₁ 0 + Yb k t₁ 2 + (1 / 2 : ℝ) * Yb k t₁ 4
  let m3 : Fin 4 → ℝ := fun k ↦ ∫ s in (0 : ℝ)..t₁, g_err (t₁ - s) * Yb k s 2
  let p0 : Fin 4 → ℝ := fun k ↦ P3 (basisModeVec k) t₁ 2
  let p1 : Fin 4 → ℝ := fun k ↦ P3 (basisModeVec k) t₁ 3
  let p2 : Fin 4 → ℝ := fun k ↦ P3 (basisModeVec k) t₁ 0 + P3 (basisModeVec k) t₁ 2 +
    (1 / 2 : ℝ) * P3 (basisModeVec k) t₁ 4
  let p3 : Fin 4 → ℝ := fun k ↦ Z4 (basisModeVec k) t₁
  have hm0_bd : ∀ k, |m0 k| ≤ 40 := fun k ↦
    (modeState_err_uniform_bound (basisModeVec_bound k) ht₁_pos.le 2).trans (by norm_num)
  have hm1_bd : ∀ k, |m1 k| ≤ 40 := fun k ↦
    (modeState_err_uniform_bound (basisModeVec_bound k) ht₁_pos.le 3).trans (by norm_num)
  have hm2_bd : ∀ k, |m2 k| ≤ 40 := fun k ↦ by
    have h0 := modeState_err_uniform_bound (basisModeVec_bound k) ht₁_pos.le 0
    have h2 := modeState_err_uniform_bound (basisModeVec_bound k) ht₁_pos.le 2
    have h4 := modeState_err_uniform_bound (basisModeVec_bound k) ht₁_pos.le 4
    dsimp only [m2]
    have h1 := (abs_add_le _ _).trans (add_le_add h0 h2)
    have h2' : |(1 / 2 : ℝ) * Yb k t₁ 4| ≤ 8 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; linarith
    exact (abs_add_le _ _).trans (by linarith)
  have hm3_bd : ∀ k, |m3 k| ≤ 8 * t₁ := fun k ↦ by
    dsimp only [m3]; rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm ht₁_pos.le).trans ?_
    have hc : Continuous (fun s : ℝ ↦ g_err (t₁ - s) * Yb k s 2) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.sub continuous_id).neg)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp
          (continuous_modeState P_err hA1_err.continuousOn 0 (basisModeVec k)))
    have hmono : ∫ s in (0 : ℝ)..t₁, ‖g_err (t₁ - s) * Yb k s 2‖ ≤
        ∫ _ in (0 : ℝ)..t₁, (8 : ℝ) := by
      refine intervalIntegral.integral_mono_on ht₁_pos.le (hc.norm.intervalIntegrable 0 t₁)
        (continuous_const.intervalIntegrable 0 t₁) fun s hs ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hg_le : |g_err (t₁ - s)| ≤ 1 / 2 := by
        dsimp only [g_err]; rw [abs_of_nonneg (by positivity)]
        have := Real.exp_le_one_iff.mpr (by linarith [hs.2] : -(t₁ - s) ≤ 0)
        linarith
      exact (mul_le_mul hg_le (modeState_err_uniform_bound (basisModeVec_bound k) hs.1 2)
        (abs_nonneg _) (by positivity)).trans_eq (by norm_num)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  have hp0_bd : ∀ k, |p0 k| ≤ 2 := fun k ↦ by
    fin_cases k <;> dsimp only [p0, P3, basisModeVec] <;>
      simp only [mkModeVec_zero, mkModeVec_one, mkModeVec_two,
        mkModeVec_three, mkModeVec_four, mkModeVec_five] <;>
      rw [abs_le] <;> constructor <;> norm_num [t₁]
  have hp1_bd : ∀ k, |p1 k| ≤ 2 := fun k ↦ by
    fin_cases k <;> dsimp only [p1, P3, basisModeVec] <;>
      simp only [mkModeVec_zero, mkModeVec_one, mkModeVec_two,
        mkModeVec_three, mkModeVec_four, mkModeVec_five] <;>
      rw [abs_le] <;> constructor <;> norm_num [t₁]
  have hp2_bd : ∀ k, |p2 k| ≤ 2 := fun k ↦ by
    fin_cases k <;> dsimp only [p2, P3, basisModeVec] <;>
      simp only [mkModeVec_zero, mkModeVec_one, mkModeVec_two,
        mkModeVec_three, mkModeVec_four, mkModeVec_five] <;>
      rw [abs_le] <;> constructor <;> norm_num [t₁]
  have he0_bd : ∀ k, |(m0 - p0) k| ≤ 700 * t₁ ^ 4 := fun k ↦
    (modeState_err_taylor4 (basisModeVec_bound k) ht₁_Icc 2).trans
      (by nlinarith [pow_nonneg ht₁_pos.le 4])
  have he1_bd : ∀ k, |(m1 - p1) k| ≤ 700 * t₁ ^ 4 := fun k ↦
    (modeState_err_taylor4 (basisModeVec_bound k) ht₁_Icc 3).trans
      (by nlinarith [pow_nonneg ht₁_pos.le 4])
  have he2_bd : ∀ k, |(m2 - p2) k| ≤ 700 * t₁ ^ 4 := fun k ↦ by
    dsimp only [Pi.sub_apply, m2, p2, Yb]
    have h0 := modeState_err_taylor4 (basisModeVec_bound k) ht₁_Icc 0
    have h2 := modeState_err_taylor4 (basisModeVec_bound k) ht₁_Icc 2
    have h4 := modeState_err_taylor4 (basisModeVec_bound k) ht₁_Icc 4
    have hid : (modeState P_err g_err 0 (basisModeVec k) t₁ 0 +
          modeState P_err g_err 0 (basisModeVec k) t₁ 2 +
          (1 / 2 : ℝ) * modeState P_err g_err 0 (basisModeVec k) t₁ 4) -
        (P3 (basisModeVec k) t₁ 0 + P3 (basisModeVec k) t₁ 2 +
          (1 / 2 : ℝ) * P3 (basisModeVec k) t₁ 4) =
        (modeState P_err g_err 0 (basisModeVec k) t₁ 0 - P3 (basisModeVec k) t₁ 0) +
          (modeState P_err g_err 0 (basisModeVec k) t₁ 2 - P3 (basisModeVec k) t₁ 2) +
          (1 / 2 : ℝ) *
            (modeState P_err g_err 0 (basisModeVec k) t₁ 4 - P3 (basisModeVec k) t₁ 4) := by
      ring
    rw [hid]
    have ha := abs_add_le
      ((modeState P_err g_err 0 (basisModeVec k) t₁ 0 - P3 (basisModeVec k) t₁ 0) +
        (modeState P_err g_err 0 (basisModeVec k) t₁ 2 - P3 (basisModeVec k) t₁ 2))
      ((1 / 2 : ℝ) *
        (modeState P_err g_err 0 (basisModeVec k) t₁ 4 - P3 (basisModeVec k) t₁ 4))
    have hb := abs_add_le
      (modeState P_err g_err 0 (basisModeVec k) t₁ 0 - P3 (basisModeVec k) t₁ 0)
      (modeState P_err g_err 0 (basisModeVec k) t₁ 2 - P3 (basisModeVec k) t₁ 2)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ha
    exact ha.trans
      ((add_le_add (hb.trans (add_le_add h0 h2))
        (mul_le_mul_of_nonneg_left h4 (by norm_num))).trans
        (by nlinarith [pow_nonneg ht₁_pos.le 4]))
  have he3_bd : ∀ k, |(m3 - p3) k| ≤ 30 * t₁ ^ 5 := fun k ↦
    conv_g_err_taylor5 (basisModeVec_bound k) ht₁_Icc
  have hdet_p : det4 p0 p1 p2 p3 =
      t₁ ^ 4 / 48 - t₁ ^ 5 / 48 - 101 * t₁ ^ 6 / 1152 + 7 * t₁ ^ 7 / 128 +
        161 * t₁ ^ 8 / 2304 - 83 * t₁ ^ 9 / 1728 + 167 * t₁ ^ 10 / 13824 -
        133 * t₁ ^ 11 / 55296 + 113 * t₁ ^ 12 / 165888 - 19 * t₁ ^ 13 / 331776 := by
    dsimp only [det4, cof3, det3, p0, p1, p2, p3, P3, Z4, basisModeVec]
    simp only [mkModeVec_zero, mkModeVec_one, mkModeVec_two,
      mkModeVec_three, mkModeVec_four, mkModeVec_five]
    ring
  have hdet_p_ge : t₁ ^ 4 / 50 ≤ det4 p0 p1 p2 p3 := by
    rw [hdet_p]
    norm_num [t₁]
  have hdet_err : |det4 m0 m1 m2 m3 - det4 p0 p1 p2 p3| ≤ 230000000 * t₁ ^ 5 := by
    rw [det4_diff]
    have d0 := abs_det4_le he0_bd hm1_bd hm2_bd hm3_bd
    have d1 := abs_det4_le hp0_bd he1_bd hm2_bd hm3_bd
    have d2 := abs_det4_le hp0_bd hp1_bd he2_bd hm3_bd
    have d3 := abs_det4_le hp0_bd hp1_bd hp2_bd he3_bd
    have s01 := (abs_add_le _ _).trans (add_le_add d0 d1)
    have s012 := (abs_add_le _ _).trans (add_le_add s01 d2)
    have s0123 := (abs_add_le _ _).trans (add_le_add s012 d3)
    refine s0123.trans ?_
    nlinarith [pow_nonneg ht₁_pos.le 5]
  have hdet_pos : 0 < det4 m0 m1 m2 m3 := by
    have hlow : det4 p0 p1 p2 p3 - 230000000 * t₁ ^ 5 ≤ det4 m0 m1 m2 m3 := by
      linarith [(abs_le.mp hdet_err).1]
    calc (0 : ℝ) < t₁ ^ 4 / 50 - 230000000 * t₁ ^ 5 := by norm_num [t₁]
      _ ≤ det4 p0 p1 p2 p3 - 230000000 * t₁ ^ 5 := sub_le_sub_right hdet_p_ge _
      _ ≤ det4 m0 m1 m2 m3 := hlow
  let c₀ : ℝ := cof3 m0 m1 m2 0
  let c₁ : ℝ := cof3 m0 m1 m2 1
  let c₂ : ℝ := cof3 m0 m1 m2 2
  let c₃ : ℝ := cof3 m0 m1 m2 3
  let Y₀ : ModeVec := mkModeVec c₂ c₃ c₀ c₁ 0 0
  have hY₀_eq : Y₀ = c₀ • basisModeVec 0 + c₁ • basisModeVec 1 +
      c₂ • basisModeVec 2 + c₃ • basisModeVec 3 := by
    ext i; fin_cases i <;> simp [Y₀, basisModeVec]
  let Y : ℝ → ModeVec := modeState P_err g_err 0 Y₀
  have hY_lin : ∀ t ≥ 0, ∀ i : Fin 6,
      Y t i = c₀ * Yb 0 t i + c₁ * Yb 1 t i + c₂ * Yb 2 t i + c₃ * Yb 3 t i := by
    intro t ht i
    have hadd := modeState_add P_err hA1_err.continuousOn 0
    have hsm := fun k (c : ℝ) ↦ modeState_smul P_err hA1_err.continuousOn 0 c (basisModeVec k) ht
    have hvec : Y t = c₀ • Yb 0 t + c₁ • Yb 1 t + c₂ • Yb 2 t + c₃ • Yb 3 t := by
      dsimp only [Y, Yb]
      rw [hY₀_eq, hadd _ _ ht, hadd _ _ ht, hadd _ _ ht, hsm 0 c₀, hsm 1 c₁, hsm 2 c₂, hsm 3 c₃]
    simp [hvec]
  have hT0 : Y t₁ 2 = 0 := by
    rw [hY_lin t₁ ht₁_pos.le 2]
    exact (by simpa [det4, mul_comm] using det4_zero_0 m0 m1 m2)
  have hT1 : Y t₁ 3 = 0 := by
    rw [hY_lin t₁ ht₁_pos.le 3]
    exact (by simpa [det4, mul_comm] using det4_zero_1 m0 m1 m2)
  have hT2 : Y t₁ 0 + Y t₁ 2 + (1 / 2 : ℝ) * Y t₁ 4 = 0 := by
    rw [hY_lin t₁ ht₁_pos.le 0, hY_lin t₁ ht₁_pos.le 2, hY_lin t₁ ht₁_pos.le 4]
    have h02 := det4_zero_2 m0 m1 m2
    dsimp only [det4, m2] at h02
    linarith
  let Zval : ℝ := ∫ s in (0 : ℝ)..t₁, g_err (t₁ - s) * Y s 2
  have hZval_pos : 0 < Zval := by
    have hcongr : ∫ s in (0 : ℝ)..t₁, g_err (t₁ - s) * Y s 2 =
        ∫ s in (0 : ℝ)..t₁, (c₀ * (g_err (t₁ - s) * Yb 0 s 2) +
          c₁ * (g_err (t₁ - s) * Yb 1 s 2) +
          c₂ * (g_err (t₁ - s) * Yb 2 s 2) +
          c₃ * (g_err (t₁ - s) * Yb 3 s 2)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht₁_pos.le] at hs
      rw [hY_lin s hs.1 2]; ring
    have hc_int : ∀ k : Fin 4,
        IntervalIntegrable (fun s ↦ g_err (t₁ - s) * Yb k s 2) volume 0 t₁ := fun k ↦
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.sub continuous_id).neg)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp
          (continuous_modeState P_err hA1_err.continuousOn 0 (basisModeVec k)))
        ).intervalIntegrable 0 t₁
    dsimp only [Zval]
    rw [hcongr,
      intervalIntegral.integral_add (((hc_int 0).const_mul _).add ((hc_int 1).const_mul _) |>.add
        ((hc_int 2).const_mul _)) ((hc_int 3).const_mul _),
      intervalIntegral.integral_add (((hc_int 0).const_mul _).add ((hc_int 1).const_mul _))
        ((hc_int 2).const_mul _),
      intervalIntegral.integral_add ((hc_int 0).const_mul _) ((hc_int 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have heq : c₀ * m3 0 + c₁ * m3 1 + c₂ * m3 2 + c₃ * m3 3 = det4 m0 m1 m2 m3 := by
      dsimp only [det4]; ring
    rw [← heq] at hdet_pos
    exact hdet_pos
  let φ : ℝ → SpaceH2 P_err.L :=
    fun t ↦ modePhi P_err g_err 0 c₂ c₃ c₀ c₁ 0 0 t • sinModeH2 P_err.hL 0
  let ψ : ℝ → SpaceH2 P_err.L :=
    fun t ↦ modePsi P_err g_err 0 c₂ c₃ c₀ c₁ 0 0 t • cosModeH2 P_err.hL 0
  let w : ℝ → SpaceH2 P_err.L :=
    fun t ↦ modeW P_err g_err 0 c₂ c₃ c₀ c₁ 0 0 t • cosModeH2 P_err.hL 0
  have hS := isStrongSolution_singleMode P_err hA1_err.continuousOn 0 c₂ c₃ c₀ c₁ 0 0
  have hW := hS.toIsWeakSolution hA1_err.continuousOn
  let φ_w : ℝ → SpaceH1 P_err.L := fun t ↦ h2ToH1L P_err.L (φ t)
  let ψ_w : ℝ → SpaceH1 P_err.L := fun t ↦ h2ToH1L P_err.L (ψ t)
  let w_w : ℝ → SpaceH1 P_err.L := fun t ↦ h2ToH1L P_err.L (w t)
  refine ⟨P_err, g_err, (fun _ ↦ 1), 1,
    h2ToH1L P_err.L (c₂ • sinModeH2 P_err.hL 0), h1ValL P_err.L (c₃ • sinModeH1 P_err.hL 0),
    h2ToH1L P_err.L (c₀ • cosModeH2 P_err.hL 0), h1ValL P_err.L (c₁ • cosModeH1 P_err.hL 0),
    h2ToH1L P_err.L ((0 : ℝ) • cosModeH2 P_err.hL 0),
    h1ValL P_err.L ((0 : ℝ) • cosModeH1 P_err.hL 0),
    φ_w, ψ_w, w_w, hA1_err, hA2_err, hW, ?_⟩
  have hY_cont := continuous_modeState P_err hA1_err.continuousOn 0 Y₀
  have hdt_ψ : ∀ t ≥ 0, dtL2 ψ_w t = Y t 3 • cosModeL2 P_err.hL 0 := fun t ht ↦ by
    dsimp only [ψ_w]
    rw [dtL2_comp_h2ToH1L hS.diff_ψ ht]
    have hd2 : ∀ τ ≥ 0, HasDerivWithinAt (fun r ↦ Y r 2) (Y τ 3) (Ici 0) τ := fun τ hτ ↦
      (hasDerivWithinAt_modeState_coord P_err hA1_err.continuousOn 0 Y₀ 2 hτ).congr_deriv
        (modeRHS_two_eq P_err hA1_err.continuousOn 0 hY_cont τ)
    have hdtH : dtH1 ψ t = Y t 3 • cosModeH1 P_err.hL 0 := by
      rw [dtH1_def]
      have hdc : HasDerivWithinAt (fun τ ↦ h2ToH1L P_err.L (ψ τ))
          (Y t 3 • h2ToH1L P_err.L (cosModeH2 P_err.hL 0)) (Ici 0) t := by
        simpa [ψ, modePsi_def, Y, Y₀, map_smul] using
          (hd2 t ht).smul_const (h2ToH1L P_err.L (cosModeH2 P_err.hL 0))
      rw [h2ToH1L_cosModeH2] at hdc
      exact hdc.derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [hdtH, map_smul, h1ValL_cosModeH1]
  have hI1_eq : ∀ τ ≥ 0, multiplierI1 P_err g_err ψ_w τ =
      -(Y τ 3 * ∫ s in (0 : ℝ)..τ, g_err (τ - s) * (Y τ 2 - Y s 2)) := by
    intro τ hτ
    rw [multiplierI1_def, hdt_ψ τ hτ]
    have hmem_eq : (∫ s in (0 : ℝ)..τ, g_err (τ - s) • (h1ValL P_err.L (ψ_w τ) -
        h1ValL P_err.L (ψ_w s))) =
        (∫ s in (0 : ℝ)..τ, g_err (τ - s) * (Y τ 2 - Y s 2)) • cosModeL2 P_err.hL 0 := by
      have hfun : (fun s ↦ g_err (τ - s) • (h1ValL P_err.L (ψ_w τ) - h1ValL P_err.L (ψ_w s))) =
          fun s ↦ (g_err (τ - s) * (Y τ 2 - Y s 2)) • cosModeL2 P_err.hL 0 := by
        ext1 s
        dsimp only [ψ_w, ψ, Y, Y₀]
        simp_rw [modePsi_def]
        rw [map_smul, h2ToH1L_cosModeH2, map_smul, h1ValL_cosModeH1,
          map_smul, h2ToH1L_cosModeH2, map_smul, h1ValL_cosModeH1, ← sub_smul, smul_smul]
      rw [hfun, intervalIntegral.integral_smul_const]
    rw [hmem_eq, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, (orthonormal_cosModeL2 P_err.hL).1 0, one_pow, mul_one]
    dsimp only [P_err]
    ring
  let Zfn : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, g_err (τ - s) * (Y τ 2 - Y s 2)
  have hZ_cont : Continuous Zfn := by
    have hcF : Continuous (fun p : ℝ × ℝ ↦ g_err (p.1 - p.2) * (Y p.1 2 - Y p.2 2)) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_fst.sub continuous_snd).neg)).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp (hY_cont.comp continuous_fst)).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp (hY_cont.comp continuous_snd)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hcF continuous_id
  have hI1_deriv : HasDerivWithinAt (multiplierI1 P_err g_err ψ_w) (Zval ^ 2) (Ici 0) t₁ := by
    have hd_y3 : HasDerivWithinAt (fun τ ↦ Y τ 3) Zval (Ici 0) t₁ := by
      have hd := hasDerivWithinAt_modeState_coord P_err hA1_err.continuousOn 0 Y₀ 3 ht₁_pos.le
      rw [modeRHS_three_eq P_err hA1_err.continuousOn 0 hY_cont ht₁_pos.le, modeFreq_P_err] at hd
      dsimp only [P_err] at hd
      have hrhs : (-1 * 1 * Y t₁ 0 - (1 * 1 ^ 2 + 1) * Y t₁ 2 - 1 / 2 * 1 * Y t₁ 4) / 1 +
          1 ^ 2 / 1 * ∫ τ in (0 : ℝ)..t₁, g_err (t₁ - τ) * Y τ 2 = Zval := by
        dsimp only [Zval]; linarith [hT0, hT2]
      exact hrhs ▸ hd
    have hZt₁ : Zfn t₁ = -Zval := by
      dsimp only [Zfn, Zval]
      have hcongr : ∫ s in (0 : ℝ)..t₁, g_err (t₁ - s) * (Y t₁ 2 - Y s 2) =
          ∫ s in (0 : ℝ)..t₁, -(g_err (t₁ - s) * Y s 2) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [hT0]; ring
      rw [hcongr, intervalIntegral.integral_neg]
    have hd_prod : HasDerivWithinAt (fun τ ↦ -(Y τ 3 * Zfn τ)) (-(Zval * (-Zval))) (Ici 0) t₁ := by
      refine HasDerivWithinAt.neg ?_
      rw [hasDerivWithinAt_iff_tendsto_slope] at hd_y3 ⊢
      have hZ_at : Tendsto Zfn (𝓝[Ici 0 \ {t₁}] t₁) (𝓝 (Zfn t₁)) :=
        hZ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hmul := hd_y3.mul hZ_at
      rw [hZt₁] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ∈ Ici 0 \ {t₁})
      simp only [slope_def_field, hT1, zero_mul, sub_zero]
      ring
    exact (hd_prod.congr
      (fun τ hτ ↦ by dsimp only [Zfn]; exact hI1_eq τ hτ)
      (by dsimp only [Zfn]; exact hI1_eq t₁ ht₁_pos.le)).congr_deriv (by ring)
  rintro ⟨c, hc, hbd⟩
  have hdt_zero : dtL2 ψ_w t₁ = 0 := by rw [hdt_ψ t₁ ht₁_pos.le, hT1, zero_smul]
  have hψx_zero : h1DerivL P_err.L (ψ_w t₁) = 0 := by
    dsimp only [ψ_w, ψ]
    rw [modePsi_def]
    change h1DerivL P_err.L (h2ToH1L P_err.L (Y t₁ 2 • cosModeH2 P_err.hL 0)) = 0
    rw [hT0, zero_smul, map_zero, map_zero]
  have hstrain_zero :
      h1DerivL P_err.L (φ_w t₁) + h1ValL P_err.L (ψ_w t₁) + P_err.l • h1ValL P_err.L (w_w t₁) =
        0 := by
    dsimp only [φ_w, ψ_w, w_w, φ, ψ, w]
    rw [modePhi_def, modePsi_def, modeW_def]
    change h1DerivL P_err.L (h2ToH1L P_err.L (Y t₁ 0 • sinModeH2 P_err.hL 0)) +
        h1ValL P_err.L (h2ToH1L P_err.L (Y t₁ 2 • cosModeH2 P_err.hL 0)) +
        P_err.l • h1ValL P_err.L (h2ToH1L P_err.L (Y t₁ 4 • cosModeH2 P_err.hL 0)) = 0
    rw [map_smul, h2ToH1L_sinModeH2, map_smul, h1DerivL_sinModeH1, modeFreq_P_err,
      map_smul, h2ToH1L_cosModeH2, map_smul, h1ValL_cosModeH1,
      map_smul, h2ToH1L_cosModeH2, map_smul, h1ValL_cosModeH1]
    simp only [smul_smul, ← add_smul]
    have hzero : Y t₁ 0 * 1 + Y t₁ 2 + P_err.l * Y t₁ 4 = 0 := by
      dsimp only [P_err]; linarith [hT2]
    rw [hzero, zero_smul]
  let Mrhs : ℝ := memoryConv g_err (fun s ↦ h1DerivL P_err.L (ψ_w s)) t₁ -
    memoryConv (kernelDeriv g_err) (fun s ↦ h1DerivL P_err.L (ψ_w s)) t₁
  have hMrhs_nn : 0 ≤ Mrhs := by
    have h1 := memoryConv_nonneg hA1_err.nonneg (fun s ↦ h1DerivL P_err.L (ψ_w s)) ht₁_pos.le
    have h2 : 0 ≤ -memoryConv (kernelDeriv g_err) (fun s ↦ h1DerivL P_err.L (ψ_w s)) t₁ := by
      have hneg : memoryConv (fun r ↦ -kernelDeriv g_err r)
          (fun s ↦ h1DerivL P_err.L (ψ_w s)) t₁ =
          -memoryConv (kernelDeriv g_err) (fun s ↦ h1DerivL P_err.L (ψ_w s)) t₁ := by
        rw [memoryConv_def, memoryConv_def, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun _ _ ↦ by ring
      exact hneg ▸ memoryConv_nonneg (fun s hs ↦ neg_nonneg.mpr (hA1_err.kernelDeriv_nonpos hs))
        _ ht₁_pos.le
    dsimp only [Mrhs]; linarith
  have hZ2_pos : 0 < Zval ^ 2 := sq_pos_of_pos hZval_pos
  let δ : ℝ := (c * Mrhs + 1) / Zval ^ 2 + 1
  have hδ : 0 < δ := by positivity
  obtain ⟨d₁, hd₁, hle⟩ := hbd t₁ ht₁_pos.le δ hδ
  have hd_eq : d₁ = Zval ^ 2 :=
    (hd₁.derivWithin (uniqueDiffOn_Ici 0 t₁ ht₁_pos.le)).symm.trans
      (hI1_deriv.derivWithin (uniqueDiffOn_Ici 0 t₁ ht₁_pos.le))
  rw [hd_eq, hdt_zero, hψx_zero, hstrain_zero] at hle
  simp only [norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hle
  rw [div_mul_eq_mul_div] at hle
  have hmul := (le_div_iff₀ hδ).mp hle
  have hcontr : c * Mrhs < Zval ^ 2 * δ := by
    dsimp only [δ]
    rw [mul_add, mul_div_cancel₀ _ hZ2_pos.ne', mul_one]
    linarith [hZ2_pos]
  linarith

end Papers.arxiv_2102_12590
end
