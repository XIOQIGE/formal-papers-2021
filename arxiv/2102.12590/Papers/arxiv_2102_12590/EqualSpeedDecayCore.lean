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

public import Papers.arxiv_2102_12590.MemoryInequalities

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Equal-Speed Differential Inequality Integrators and Jensen Memory Bound (`Section 4`)

This module provides the core analytical tools for **Theorem 4.1** (`\label{t1s4}`) in
`arXiv:2102.12590v1`:
1. `Papers.«arxiv-2102.12590».linear_lyapunov_decay`: linear Gronwall/exponential integrator for
   the `p = 1` regime (`\eqref{e1s4}`).
2. `Papers.«arxiv-2102.12590».nonlinear_lyapunov_decay`: algebraic/polynomial Lyapunov integrator
   for the `p > 1` regime (`\eqref{e2s4}` and `\eqref{e4s4}`).
3. `Papers.«arxiv-2102.12590».xi_mul_memoryConv_jensen_le`: weighted Jensen memory bound
   (`\eqref{e8s4}`, `main.tex:759-779`) under bounded `∫₀^t E(s) ds`.
4. `Papers.«arxiv-2102.12590».integral_energy_le_of_rpow_decay`: global `L¹(0, ∞)` energy bound
   (`\eqref{e3s4}`).
-/

public section

namespace Papers.arxiv_2102_12590

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

/-! ### 1. Differential Inequality Integrators for Equal Wave Speeds -/

private lemma young_rpow_alpha_eq {α γ A B : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) :
    A ^ α * B ^ (1 / (α + 1)) ≤ γ * A ^ (α + 1) +
      (1 / (γ ^ α * (α + 1))) * B := by
  have hα1 : 0 < α + 1 := by linarith
  have hconj : ((α + 1) / α).HolderConjugate (α + 1) := by
    refine ⟨?_, by positivity, hα1⟩
    field_simp [hα.ne', hα1.ne']
  let X : ℝ := (γ * ((α + 1) / α)) ^ (α / (α + 1)) * A ^ α
  let Y : ℝ := (γ * ((α + 1) / α)) ^ (-(α / (α + 1))) * B ^ (1 / (α + 1))
  have hX : 0 ≤ X := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hA _)
  have hY : 0 ≤ Y := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hB _)
  have hy := Real.young_inequality_of_nonneg hX hY hconj
  have hXY : X * Y = A ^ α * B ^ (1 / (α + 1)) := by
    dsimp only [X, Y]
    rw [show ((γ * ((α + 1) / α)) ^ (α / (α + 1)) * A ^ α) *
          ((γ * ((α + 1) / α)) ^ (-(α / (α + 1))) * B ^ (1 / (α + 1))) =
        ((γ * ((α + 1) / α)) ^ (α / (α + 1)) * (γ * ((α + 1) / α)) ^ (-(α / (α + 1)))) *
          (A ^ α * B ^ (1 / (α + 1))) by ring,
      ← Real.rpow_add (by positivity : 0 < γ * ((α + 1) / α)),
      add_neg_cancel, Real.rpow_zero, one_mul]
  have hXp : X ^ ((α + 1) / α) / ((α + 1) / α) = γ * A ^ (α + 1) := by
    dsimp only [X]
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hA _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hA,
      show (α / (α + 1)) * ((α + 1) / α) = 1 by field_simp [hα.ne', hα1.ne'],
      show α * ((α + 1) / α) = α + 1 by field_simp [hα.ne'], Real.rpow_one]
    field_simp [hα.ne', hα1.ne']
  have hYq : Y ^ (α + 1) / (α + 1) =
      ((α / (α + 1)) ^ α / (γ ^ α * (α + 1))) * B := by
    dsimp only [Y]
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hB _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hB,
      show -(α / (α + 1)) * (α + 1) = -α by field_simp [hα1.ne'],
      show (1 / (α + 1)) * (α + 1) = 1 by field_simp [hα1.ne'],
      Real.rpow_one, Real.rpow_neg (by positivity),
      Real.mul_rpow hγ.le (div_nonneg hα1.le hα.le),
      Real.div_rpow hα1.le hα.le, Real.div_rpow hα.le hα1.le]
    field_simp [Real.rpow_pos_of_pos hγ α, Real.rpow_pos_of_pos hα1 α,
      Real.rpow_pos_of_pos hα α, hα1.ne']
  have hYq_le : Y ^ (α + 1) / (α + 1) ≤ (1 / (γ ^ α * (α + 1))) * B := by
    rw [hYq]
    refine mul_le_mul_of_nonneg_right ?_ hB
    have hpow : (α / (α + 1)) ^ α ≤ 1 :=
      Real.rpow_le_one (by positivity) (div_le_one_of_le₀ (by linarith) hα1.le) hα.le
    exact div_le_div_of_nonneg_right hpow (by positivity)
  rw [hXY, hXp] at hy
  linarith

private lemma hasDerivWithinAt_intervalIntegral_eq {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) {a b s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Ioo a b) :
    HasDerivWithinAt (fun u ↦ ∫ r in a..u, f r) (f s) (Ioo a b) s := by
  let fE : ℝ → ℝ := fun r ↦ f (max r 0)
  have hfE : Continuous fE :=
    hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ 0
  have hd : HasDerivAt (fun u ↦ ∫ r in a..u, fE r) (fE s) s :=
    intervalIntegral.integral_hasDerivAt_right (hfE.intervalIntegrable a s)
      (hfE.stronglyMeasurableAtFilter volume (𝓝 s)) hfE.continuousAt
  have hcongr : ∀ u ∈ Ioo a b, (∫ r in a..u, f r) = ∫ r in a..u, fE r := fun u hu ↦
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hu.1.le] at hr
      simp [fE, max_eq_left (ha.trans hr.1)]
  have hval : (∫ r in a..s, f r) = ∫ r in a..s, fE r :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hs.1.le] at hr
      simp [fE, max_eq_left (ha.trans hr.1)]
  have hfs : fE s = f s := by simp [fE, max_eq_left (ha.trans hs.1.le)]
  exact (hd.hasDerivWithinAt.congr hcongr hval).congr_deriv hfs

/-- Linear exponential Lyapunov integrator (`\eqref{e1s4}`) for the `p = 1` equal-speed regime:
if `ξ(s) L'(s) ≤ -k ξ(s) E(s) - c_m E'(s)` on `[t₀, ∞)`, then
`E(t) ≤ C₀ E(0) exp(-lam ∫_{t₀}^t ξ(r) dr)` for all `t ≥ t₀`. -/
theorem linear_lyapunov_decay {ξ E E' L L' : ℝ → ℝ} {k c_m c₁ c₂ t₀ : ℝ}
    (hk : 0 < k) (hc_m : 0 < c_m) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ht₀ : 0 < t₀)
    (hξ_pos : ∀ s ≥ 0, 0 < ξ s) (hξ_anti : AntitoneOn ξ (Ici 0))
    (hξ_cont : ContinuousOn ξ (Ici 0))
    (hξ_deriv : ∀ s ≥ 0, HasDerivWithinAt ξ (kernelDeriv ξ s) (Ici 0) s)
    (hξ_kd : ∀ s ≥ 0, kernelDeriv ξ s ≤ 0)
    (hE_nn : ∀ s ≥ 0, 0 ≤ E s) (hE_anti : AntitoneOn E (Ici 0))
    (hE_deriv : ∀ s ≥ 0, HasDerivWithinAt E (E' s) (Ici 0) s)
    (hL_lo : ∀ s ≥ 0, c₁ * E s ≤ L s) (hL_hi : ∀ s ≥ 0, L s ≤ c₂ * E s)
    (hL_deriv : ∀ s ≥ 0, HasDerivWithinAt L (L' s) (Ici 0) s)
    (hineq : ∀ s ≥ t₀, ξ s * L' s ≤ -k * (ξ s * E s) - c_m * E' s) :
    let lam : ℝ := k / (ξ 0 * c₂ + c_m)
    let C₀ : ℝ := (ξ 0 * c₂ + c_m) / c_m
    0 < lam ∧ 0 < C₀ ∧ ∀ t ≥ t₀, E t ≤ C₀ * E 0 * Real.exp (-lam * ∫ r in t₀..t, ξ r) := by
  dsimp only
  have hξ0 : 0 < ξ 0 := hξ_pos 0 le_rfl
  have hden : 0 < ξ 0 * c₂ + c_m := by positivity
  let lam : ℝ := k / (ξ 0 * c₂ + c_m)
  let C₀ : ℝ := (ξ 0 * c₂ + c_m) / c_m
  have hlam : 0 < lam := div_pos hk hden
  have hC₀ : 0 < C₀ := div_pos hden hc_m
  refine ⟨hlam, hC₀, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := ht₀.le.trans ht
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · rw [intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one]
    have hE0 : E t₀ ≤ E 0 := hE_anti le_rfl ht₀.le ht₀.le
    have hC₀_ge : 1 ≤ C₀ := by
      dsimp only [C₀]; rw [le_div_iff₀ hc_m]; nlinarith
    calc E t₀ = 1 * E t₀ := (one_mul _).symm
      _ ≤ C₀ * E 0 := mul_le_mul hC₀_ge hE0 (hE_nn t₀ ht₀.le) hC₀.le
  · let F : ℝ → ℝ := fun s ↦ ξ s * L s + c_m * E s
    have hF_lo : ∀ s ≥ 0, c_m * E s ≤ F s := fun s hs ↦ by
      have hLs_nn : 0 ≤ L s := (mul_nonneg hc₁.le (hE_nn s hs)).trans (hL_lo s hs)
      have h1 : 0 ≤ ξ s * L s := mul_nonneg (hξ_pos s hs).le hLs_nn
      dsimp only [F]; linarith
    have hF_hi : ∀ s ≥ 0, F s ≤ (ξ 0 * c₂ + c_m) * E s := fun s hs ↦ by
      have hLs_nn : 0 ≤ L s := (mul_nonneg hc₁.le (hE_nn s hs)).trans (hL_lo s hs)
      have h1 : ξ s * L s ≤ ξ 0 * (c₂ * E s) :=
        mul_le_mul (hξ_anti le_rfl hs hs) (hL_hi s hs) hLs_nn hξ0.le
      dsimp only [F]; nlinarith
    let G : ℝ → ℝ := fun s ↦ F s * Real.exp (lam * ∫ r in t₀..s, ξ r)
    have hE_cont : ContinuousOn E (Ici 0) := fun s hs ↦ (hE_deriv s hs).continuousWithinAt
    have hL_cont : ContinuousOn L (Ici 0) := fun s hs ↦ (hL_deriv s hs).continuousWithinAt
    have hF_cont : ContinuousOn F (Ici 0) :=
      (hξ_cont.mul hL_cont).add (hE_cont.const_mul c_m)
    have hG_cont : ContinuousOn G (Icc t₀ t) := by
      have hsub : Icc t₀ t ⊆ Ici (0 : ℝ) := fun _ hs ↦ ht₀.le.trans hs.1
      refine (hF_cont.mono hsub).mul ?_
      have hint_ξ : IntervalIntegrable ξ volume t₀ t :=
        (hξ_cont.mono hsub).intervalIntegrable_of_Icc ht_gt.le
      have hprim := intervalIntegral.continuousOn_primitive_interval' hint_ξ left_mem_uIcc
      rw [uIcc_of_le ht_gt.le] at hprim
      exact Real.continuous_exp.comp_continuousOn (hprim.const_mul lam)
    have hG_anti : AntitoneOn G (Icc t₀ t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t) hG_cont
        (f' := fun s ↦ ((kernelDeriv ξ s * L s + ξ s * L' s) + c_m * E' s) *
            Real.exp (lam * ∫ r in t₀..s, ξ r) +
          F s * (Real.exp (lam * ∫ r in t₀..s, ξ r) * (lam * ξ s)))
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs ⊢
        have hs0 : 0 ≤ s := ht₀.le.trans hs.1.le
        have hsub_oo : Ioo t₀ t ⊆ Ici (0 : ℝ) := fun _ hx ↦ ht₀.le.trans hx.1.le
        have hd_F : HasDerivWithinAt F
            ((kernelDeriv ξ s * L s + ξ s * L' s) + c_m * E' s) (Ioo t₀ t) s :=
          (((hξ_deriv s hs0).mono hsub_oo).mul ((hL_deriv s hs0).mono hsub_oo)).add
            (((hE_deriv s hs0).mono hsub_oo).const_mul c_m)
        have hd_int : HasDerivWithinAt (fun u ↦ lam * ∫ r in t₀..u, ξ r)
            (lam * ξ s) (Ioo t₀ t) s :=
          (hasDerivWithinAt_intervalIntegral_eq hξ_cont ht₀.le hs).const_mul lam
        have hd_exp : HasDerivWithinAt (fun u ↦ Real.exp (lam * ∫ r in t₀..u, ξ r))
            (Real.exp (lam * ∫ r in t₀..s, ξ r) * (lam * ξ s)) (Ioo t₀ t) s :=
          (Real.hasDerivAt_exp _).comp_hasDerivWithinAt s hd_int
        exact hd_F.mul hd_exp
      · rw [interior_Icc] at hs
        have hs0 : 0 ≤ s := ht₀.le.trans hs.1.le
        have hLs_nn : 0 ≤ L s := (mul_nonneg hc₁.le (hE_nn s hs0)).trans (hL_lo s hs0)
        have hkd_L : kernelDeriv ξ s * L s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (hξ_kd s hs0) hLs_nn
        have hF'_le : (kernelDeriv ξ s * L s + ξ s * L' s) + c_m * E' s ≤ -k * (ξ s * E s) := by
          linarith [hineq s hs.1.le]
        have hlam_F : lam * ξ s * F s ≤ k * (ξ s * E s) := by
          have h1 : lam * ξ s * F s ≤ lam * ξ s * ((ξ 0 * c₂ + c_m) * E s) :=
            mul_le_mul_of_nonneg_left (hF_hi s hs0) (mul_nonneg hlam.le (hξ_pos s hs0).le)
          have h2 : lam * ξ s * ((ξ 0 * c₂ + c_m) * E s) = k * (ξ s * E s) := by
            dsimp only [lam]; field_simp [hden.ne']
          linarith
        have hfac : ((kernelDeriv ξ s * L s + ξ s * L' s) + c_m * E' s) *
              Real.exp (lam * ∫ r in t₀..s, ξ r) +
            F s * (Real.exp (lam * ∫ r in t₀..s, ξ r) * (lam * ξ s)) =
            (((kernelDeriv ξ s * L s + ξ s * L' s) + c_m * E' s) + lam * ξ s * F s) *
              Real.exp (lam * ∫ r in t₀..s, ξ r) := by ring
        rw [hfac]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
    have hGt : G t ≤ G t₀ := hG_anti ⟨le_rfl, ht_gt.le⟩ ⟨ht_gt.le, le_rfl⟩ ht_gt.le
    dsimp only [G] at hGt
    rw [intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one] at hGt
    have hFt0 : F t₀ ≤ (ξ 0 * c₂ + c_m) * E 0 :=
      (hF_hi t₀ ht₀.le).trans (mul_le_mul_of_nonneg_left (hE_anti le_rfl ht₀.le ht₀.le) hden.le)
    have hFt_lo : c_m * E t ≤ F t := hF_lo t ht_nn
    have hexp_pos : 0 < Real.exp (lam * ∫ r in t₀..t, ξ r) := Real.exp_pos _
    have hmul1 : c_m * E t * Real.exp (lam * ∫ r in t₀..t, ξ r) ≤ (ξ 0 * c₂ + c_m) * E 0 :=
      (mul_le_mul_of_nonneg_right hFt_lo hexp_pos.le).trans (hGt.trans hFt0)
    have hdiv : E t ≤ C₀ * E 0 / Real.exp (lam * ∫ r in t₀..t, ξ r) := by
      rw [le_div_iff₀ hexp_pos]; dsimp only [C₀]
      calc E t * Real.exp (lam * ∫ r in t₀..t, ξ r)
          = (c_m * E t * Real.exp (lam * ∫ r in t₀..t, ξ r)) / c_m := by
              field_simp [hc_m.ne']
        _ ≤ ((ξ 0 * c₂ + c_m) * E 0) / c_m := div_le_div_of_nonneg_right hmul1 hc_m.le
        _ = (ξ 0 * c₂ + c_m) / c_m * E 0 := by ring
    rw [div_eq_mul_inv, ← Real.exp_neg] at hdiv
    simpa only [C₀, lam, neg_mul] using hdiv

/-- Explicit constant `C > 0` produced by the nonlinear polynomial Lyapunov integrator
`nonlinear_lyapunov_decay_bound` (`\eqref{e2s4}`, `\eqref{e4s4}`). -/
noncomputable def nonlinearDecayConst (α k c_m c₂ E₀_bd ξ₀ : ℝ) : ℝ :=
  let gam : ℝ := k / (2 * c_m)
  let c_Y : ℝ := c_m * (1 / (gam ^ α * (α + 1)))
  let C_F : ℝ := ξ₀ ^ (α + 1) * E₀_bd ^ α * c₂ + c_Y
  let lam : ℝ := (k / 2) / C_F ^ (α + 1)
  let c_min : ℝ := min ((C_F * E₀_bd + 1) ^ (-α)) (α * lam)
  c_min ^ (-1 / α) / c_Y

lemma nonlinearDecayConst_def (α k c_m c₂ E₀_bd ξ₀ : ℝ) :
    nonlinearDecayConst α k c_m c₂ E₀_bd ξ₀ =
      let gam : ℝ := k / (2 * c_m)
      let c_Y : ℝ := c_m * (1 / (gam ^ α * (α + 1)))
      let C_F : ℝ := ξ₀ ^ (α + 1) * E₀_bd ^ α * c₂ + c_Y
      let lam : ℝ := (k / 2) / C_F ^ (α + 1)
      let c_min : ℝ := min ((C_F * E₀_bd + 1) ^ (-α)) (α * lam)
      c_min ^ (-1 / α) / c_Y := by
  rfl

/-- Positivity of `nonlinearDecayConst` under positive parameters, `E₀_bd ≥ 0`, and `ξ₀ > 0`. -/
theorem nonlinearDecayConst_pos {α k c_m c₂ E₀_bd ξ₀ : ℝ}
    (hα : 0 < α) (hk : 0 < k) (hc_m : 0 < c_m) (hc₂ : 0 < c₂)
    (hE₀_bd : 0 ≤ E₀_bd) (hξ₀ : 0 < ξ₀) :
    0 < nonlinearDecayConst α k c_m c₂ E₀_bd ξ₀ := by
  have hα1 : 0 < α + 1 := by linarith
  let gam : ℝ := k / (2 * c_m)
  have hgam : 0 < gam := by positivity
  let c_Y : ℝ := c_m * (1 / (gam ^ α * (α + 1)))
  have hc_Y : 0 < c_Y := by positivity
  let C_F : ℝ := ξ₀ ^ (α + 1) * E₀_bd ^ α * c₂ + c_Y
  have hC_F : 0 < C_F := by
    have : 0 ≤ ξ₀ ^ (α + 1) * E₀_bd ^ α * c₂ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hξ₀.le _) (Real.rpow_nonneg hE₀_bd _)) hc₂.le
    linarith
  let lam : ℝ := (k / 2) / C_F ^ (α + 1)
  have hlam : 0 < lam := div_pos (half_pos hk) (Real.rpow_pos_of_pos hC_F _)
  let c_min : ℝ := min ((C_F * E₀_bd + 1) ^ (-α)) (α * lam)
  have hc_min : 0 < c_min :=
    lt_min (Real.rpow_pos_of_pos (by positivity) _) (mul_pos hα hlam)
  rw [nonlinearDecayConst_def]
  exact div_pos (Real.rpow_pos_of_pos hc_min _) hc_Y

/-- Nonlinear polynomial Lyapunov integrator (`\eqref{e2s4}`, `\eqref{e4s4}`) for `α > 0` with
explicit constant `nonlinearDecayConst α k c_m c₂ E₀_bd (ξ 0)`. -/
theorem nonlinear_lyapunov_decay_bound {ξ E E' L L' : ℝ → ℝ} {α k c_m c₁ c₂ t₀ E₀_bd : ℝ}
    (hα : 0 < α) (hk : 0 < k) (hc_m : 0 < c_m) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ht₀ : 0 < t₀)
    (hE₀_bd : 0 ≤ E₀_bd) (hE0_le : E 0 ≤ E₀_bd)
    (hξ_pos : ∀ s ≥ 0, 0 < ξ s) (hξ_anti : AntitoneOn ξ (Ici 0))
    (hξ_cont : ContinuousOn ξ (Ici 0))
    (hξ_deriv : ∀ s ≥ 0, HasDerivWithinAt ξ (kernelDeriv ξ s) (Ici 0) s)
    (hξ_kd : ∀ s ≥ 0, kernelDeriv ξ s ≤ 0)
    (hE_nn : ∀ s ≥ 0, 0 ≤ E s) (hE_anti : AntitoneOn E (Ici 0))
    (hE_deriv : ∀ s ≥ 0, HasDerivWithinAt E (E' s) (Ici 0) s)
    (hE'_np : ∀ s ≥ 0, E' s ≤ 0)
    (hL_lo : ∀ s ≥ 0, c₁ * E s ≤ L s) (hL_hi : ∀ s ≥ 0, L s ≤ c₂ * E s)
    (hL_deriv : ∀ s ≥ 0, HasDerivWithinAt L (L' s) (Ici 0) s)
    (hineq : ∀ s ≥ t₀, ξ s * L' s ≤ -k * (ξ s * E s) + c_m * (-E' s) ^ (1 / (α + 1))) :
    ∀ t ≥ t₀,
      E t ≤ nonlinearDecayConst α k c_m c₂ E₀_bd (ξ 0) *
        (1 / (1 + ∫ r in t₀..t, (ξ r) ^ (α + 1))) ^ (1 / α) := by
  have hα1 : 0 < α + 1 := by linarith
  have hξ0 : 0 < ξ 0 := hξ_pos 0 le_rfl
  let gam : ℝ := k / (2 * c_m)
  have hgam : 0 < gam := by positivity
  let c_Y : ℝ := c_m * (1 / (gam ^ α * (α + 1)))
  have hc_Y : 0 < c_Y := by positivity
  let C_F : ℝ := (ξ 0) ^ (α + 1) * E₀_bd ^ α * c₂ + c_Y
  have hC_F : 0 < C_F := by
    have : 0 ≤ (ξ 0) ^ (α + 1) * E₀_bd ^ α * c₂ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hξ0.le _) (Real.rpow_nonneg hE₀_bd _)) hc₂.le
    linarith
  let lam : ℝ := (k / 2) / C_F ^ (α + 1)
  have hlam : 0 < lam := div_pos (half_pos hk) (Real.rpow_pos_of_pos hC_F _)
  let c_min : ℝ := min ((C_F * E₀_bd + 1) ^ (-α)) (α * lam)
  have hc_min : 0 < c_min :=
    lt_min (Real.rpow_pos_of_pos (by positivity) _) (mul_pos hα hlam)
  let C : ℝ := c_min ^ (-1 / α) / c_Y
  have hC : 0 < C := div_pos (Real.rpow_pos_of_pos hc_min _) hc_Y
  have hC_eq : nonlinearDecayConst α k c_m c₂ E₀_bd (ξ 0) = C :=
    nonlinearDecayConst_def α k c_m c₂ E₀_bd (ξ 0)
  rw [hC_eq]
  intro t ht
  have ht_nn : 0 ≤ t := ht₀.le.trans ht
  have hI_nn : 0 ≤ ∫ r in t₀..t, (ξ r) ^ (α + 1) :=
    intervalIntegral.integral_nonneg ht fun r hr ↦
      Real.rpow_nonneg (hξ_pos r (ht₀.le.trans hr.1)).le _
  rcases eq_or_lt_of_le (hE_nn t ht_nn) with hEt0 | hEt_pos
  · rw [← hEt0]
    exact mul_nonneg hC.le (Real.rpow_nonneg (div_nonneg zero_le_one (by linarith)) _)
  · have hE_pos_on : ∀ s ∈ Icc t₀ t, 0 < E s := fun s hs ↦
      lt_of_lt_of_le hEt_pos (hE_anti (ht₀.le.trans hs.1) ht_nn hs.2)
    let F : ℝ → ℝ := fun s ↦ (ξ s) ^ (α + 1) * (E s) ^ α * L s + c_Y * E s
    have hF_lo : ∀ s ≥ 0, c_Y * E s ≤ F s := fun s hs ↦ by
      have hLs_nn : 0 ≤ L s := (mul_nonneg hc₁.le (hE_nn s hs)).trans (hL_lo s hs)
      have h1 : 0 ≤ (ξ s) ^ (α + 1) * (E s) ^ α * L s :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (hξ_pos s hs).le _)
          (Real.rpow_nonneg (hE_nn s hs) _)) hLs_nn
      dsimp only [F]; linarith
    have hF_hi : ∀ s ≥ 0, F s ≤ C_F * E s := fun s hs ↦ by
      have hLs_nn : 0 ≤ L s := (mul_nonneg hc₁.le (hE_nn s hs)).trans (hL_lo s hs)
      have hξs_le : (ξ s) ^ (α + 1) ≤ (ξ 0) ^ (α + 1) :=
        Real.rpow_le_rpow (hξ_pos s hs).le (hξ_anti le_rfl hs hs) hα1.le
      have hEs_le : (E s) ^ α ≤ E₀_bd ^ α :=
        Real.rpow_le_rpow (hE_nn s hs) ((hE_anti le_rfl hs hs).trans hE0_le) hα.le
      have hprod : (ξ s) ^ (α + 1) * (E s) ^ α * L s ≤
          ((ξ 0) ^ (α + 1) * E₀_bd ^ α * c₂) * E s := by
        calc (ξ s) ^ (α + 1) * (E s) ^ α * L s
            ≤ ((ξ 0) ^ (α + 1) * E₀_bd ^ α) * (c₂ * E s) :=
              mul_le_mul (mul_le_mul hξs_le hEs_le (Real.rpow_nonneg (hE_nn s hs) _)
                (Real.rpow_nonneg hξ0.le _)) (hL_hi s hs) hLs_nn
                (mul_nonneg (Real.rpow_nonneg hξ0.le _) (Real.rpow_nonneg hE₀_bd _))
          _ = ((ξ 0) ^ (α + 1) * E₀_bd ^ α * c₂) * E s := by ring
      dsimp only [F, C_F]; linarith
    have hF_pos_on : ∀ s ∈ Icc t₀ t, 0 < F s := fun s hs ↦
      lt_of_lt_of_le (mul_pos hc_Y (hE_pos_on s hs)) (hF_lo s (ht₀.le.trans hs.1))
    have hE_cont : ContinuousOn E (Ici 0) := fun s hs ↦ (hE_deriv s hs).continuousWithinAt
    have hL_cont : ContinuousOn L (Ici 0) := fun s hs ↦ (hL_deriv s hs).continuousWithinAt
    have hF_cont : ContinuousOn F (Ici 0) :=
      (((hξ_cont.rpow_const fun _ _ ↦ Or.inr hα1.le).mul
        (hE_cont.rpow_const fun _ _ ↦ Or.inr hα.le)).mul hL_cont).add (hE_cont.const_mul c_Y)
    have hξ_rpow_cont : ContinuousOn (fun r ↦ (ξ r) ^ (α + 1)) (Ici 0) :=
      hξ_cont.rpow_const fun _ _ ↦ Or.inr hα1.le
    rcases eq_or_lt_of_le ht with rfl | ht_gt
    · have hFt0_pos : 0 < F t₀ := hF_pos_on t₀ ⟨le_rfl, le_rfl⟩
      have hFt0_le : F t₀ ≤ C_F * E₀_bd + 1 := by
        have h1 := (hF_hi t₀ ht₀.le).trans
          (mul_le_mul_of_nonneg_left ((hE_anti le_rfl ht₀.le ht₀.le).trans hE0_le) hC_F.le)
        linarith
      have hpow_le : c_min ≤ (F t₀) ^ (-α) :=
        (min_le_left _ _).trans (Real.rpow_le_rpow_of_nonpos hFt0_pos hFt0_le (by linarith))
      rw [intervalIntegral.integral_same, add_zero, div_one, Real.one_rpow, mul_one]
      have hFt0_eq : F t₀ = ((F t₀) ^ (-α)) ^ (-1 / α) := by
        rw [← Real.rpow_mul hFt0_pos.le,
          show -α * (-1 / α) = 1 by field_simp [hα.ne'], Real.rpow_one]
      have hFt0_bd : F t₀ ≤ c_min ^ (-1 / α) := by
        rw [hFt0_eq]
        exact Real.rpow_le_rpow_of_nonpos hc_min hpow_le
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le)
      have hEt0 := hF_lo t₀ ht₀.le
      dsimp only [C]
      calc E t₀ ≤ F t₀ / c_Y := (le_div_iff₀ hc_Y).mpr (by linarith)
        _ ≤ c_min ^ (-1 / α) / c_Y := div_le_div_of_nonneg_right hFt0_bd hc_Y.le
    · let H : ℝ → ℝ := fun s ↦ (F s) ^ (-α) - α * lam * ∫ r in t₀..s, (ξ r) ^ (α + 1)
      have hH_cont : ContinuousOn H (Icc t₀ t) := by
        have hsub : Icc t₀ t ⊆ Ici (0 : ℝ) := fun _ hs ↦ ht₀.le.trans hs.1
        refine ((hF_cont.mono hsub).rpow_const fun s hs ↦ Or.inl (hF_pos_on s hs).ne').sub ?_
        have hint_ξr : IntervalIntegrable (fun r ↦ (ξ r) ^ (α + 1)) volume t₀ t :=
          (hξ_rpow_cont.mono hsub).intervalIntegrable_of_Icc ht_gt.le
        have hprim := intervalIntegral.continuousOn_primitive_interval' hint_ξr left_mem_uIcc
        rw [uIcc_of_le ht_gt.le] at hprim
        exact hprim.const_mul (α * lam)
      have hH_mono : MonotoneOn H (Icc t₀ t) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t) hH_cont
          (f' := fun s ↦ ((((kernelDeriv ξ s * (α + 1) * (ξ s) ^ (α + 1 - 1) * (E s) ^ α +
            (ξ s) ^ (α + 1) * (E' s * α * (E s) ^ (α - 1))) * L s +
            (ξ s) ^ (α + 1) * (E s) ^ α * L' s) + c_Y * E' s) * (-α) * (F s) ^ (-α - 1)) -
            α * lam * (ξ s) ^ (α + 1))
          (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · rw [interior_Icc] at hs ⊢
          have hs0 : 0 ≤ s := ht₀.le.trans hs.1.le
          have hs_mem : s ∈ Icc t₀ t := ⟨hs.1.le, hs.2.le⟩
          have hsub_oo : Ioo t₀ t ⊆ Ici (0 : ℝ) := fun _ hx ↦ ht₀.le.trans hx.1.le
          have hd_ξ : HasDerivWithinAt (fun r ↦ (ξ r) ^ (α + 1))
              (kernelDeriv ξ s * (α + 1) * (ξ s) ^ (α + 1 - 1)) (Ioo t₀ t) s :=
            ((hξ_deriv s hs0).mono hsub_oo).rpow_const (Or.inl (hξ_pos s hs0).ne')
          have hd_E : HasDerivWithinAt (fun r ↦ (E r) ^ α)
              (E' s * α * (E s) ^ (α - 1)) (Ioo t₀ t) s :=
            ((hE_deriv s hs0).mono hsub_oo).rpow_const (Or.inl (hE_pos_on s hs_mem).ne')
          have hd_L : HasDerivWithinAt L (L' s) (Ioo t₀ t) s :=
            (hL_deriv s hs0).mono hsub_oo
          have hd_F : HasDerivWithinAt F
              (((kernelDeriv ξ s * (α + 1) * (ξ s) ^ (α + 1 - 1) * (E s) ^ α +
                (ξ s) ^ (α + 1) * (E' s * α * (E s) ^ (α - 1))) * L s +
                (ξ s) ^ (α + 1) * (E s) ^ α * L' s) + c_Y * E' s) (Ioo t₀ t) s :=
            ((hd_ξ.mul hd_E).mul hd_L).add (((hE_deriv s hs0).mono hsub_oo).const_mul c_Y)
          have hd_pow : HasDerivWithinAt (fun r ↦ (F r) ^ (-α))
              ((((kernelDeriv ξ s * (α + 1) * (ξ s) ^ (α + 1 - 1) * (E s) ^ α +
                (ξ s) ^ (α + 1) * (E' s * α * (E s) ^ (α - 1))) * L s +
                (ξ s) ^ (α + 1) * (E s) ^ α * L' s) + c_Y * E' s) * (-α) * (F s) ^ (-α - 1))
              (Ioo t₀ t) s :=
            hd_F.rpow_const (Or.inl (hF_pos_on s hs_mem).ne')
          have hd_int : HasDerivWithinAt (fun u ↦ α * lam * ∫ r in t₀..u, (ξ r) ^ (α + 1))
              (α * lam * (ξ s) ^ (α + 1)) (Ioo t₀ t) s :=
            (hasDerivWithinAt_intervalIntegral_eq hξ_rpow_cont ht₀.le hs).const_mul (α * lam)
          exact hd_pow.sub hd_int
        · rw [interior_Icc] at hs
          have hs0 : 0 ≤ s := ht₀.le.trans hs.1.le
          have hs_mem : s ∈ Icc t₀ t := ⟨hs.1.le, hs.2.le⟩
          have hξs := hξ_pos s hs0
          have hEs := hE_pos_on s hs_mem
          have hFs := hF_pos_on s hs_mem
          have hLs_nn : 0 ≤ L s := (mul_nonneg hc₁.le hEs.le).trans (hL_lo s hs0)
          have hprod_np :
              (kernelDeriv ξ s * (α + 1) * (ξ s) ^ (α + 1 - 1) * (E s) ^ α +
                (ξ s) ^ (α + 1) * (E' s * α * (E s) ^ (α - 1))) * L s ≤ 0 := by
            refine mul_nonpos_of_nonpos_of_nonneg ?_ hLs_nn
            have ht1 : kernelDeriv ξ s * (α + 1) * (ξ s) ^ (α + 1 - 1) * (E s) ^ α ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg (hξ_kd s hs0) hα1.le)
                  (Real.rpow_nonneg hξs.le _))
                (Real.rpow_nonneg hEs.le _)
            have ht2 : (ξ s) ^ (α + 1) * (E' s * α * (E s) ^ (α - 1)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hξs.le _)
                (mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg (hE'_np s hs0) hα.le)
                  (Real.rpow_nonneg hEs.le _))
            linarith
          have hξE_a_nn : 0 ≤ (ξ s) ^ α * (E s) ^ α :=
            mul_nonneg (Real.rpow_nonneg hξs.le _) (Real.rpow_nonneg hEs.le _)
          have hmul_step := mul_le_mul_of_nonneg_left (hineq s hs.1.le) hξE_a_nn
          have hξ_pow : ((ξ s) ^ α * (E s) ^ α) * (ξ s * L' s) =
              (ξ s) ^ (α + 1) * (E s) ^ α * L' s := by
            rw [Real.rpow_add hξs, Real.rpow_one]; ring
          have hξE_pow : ((ξ s) ^ α * (E s) ^ α) * (ξ s * E s) = (ξ s * E s) ^ (α + 1) := by
            rw [← Real.mul_rpow hξs.le hEs.le, Real.rpow_add (mul_pos hξs hEs), Real.rpow_one]
          have hξE_prod : (ξ s) ^ α * (E s) ^ α = (ξ s * E s) ^ α :=
            (Real.mul_rpow hξs.le hEs.le).symm
          have hY := young_rpow_alpha_eq (A := ξ s * E s) (B := -E' s) hα hgam
            (mul_nonneg hξs.le hEs.le) (neg_nonneg.mpr (hE'_np s hs0))
          have hCc_y : c_m * ((ξ s * E s) ^ α * (-E' s) ^ (1 / (α + 1))) ≤
              (c_m * gam) * (ξ s * E s) ^ (α + 1) + c_Y * (-E' s) := by
            calc c_m * ((ξ s * E s) ^ α * (-E' s) ^ (1 / (α + 1)))
                ≤ c_m * (gam * (ξ s * E s) ^ (α + 1) + (1 / (gam ^ α * (α + 1))) * (-E' s)) :=
                  mul_le_mul_of_nonneg_left hY hc_m.le
              _ = (c_m * gam) * (ξ s * E s) ^ (α + 1) + c_Y * (-E' s) := by
                  dsimp only [c_Y]; ring
          have hcm_gam : c_m * gam = k / 2 := by
            dsimp only [gam]; field_simp [hc_m.ne']
          have hmul_step' : (ξ s) ^ (α + 1) * (E s) ^ α * L' s ≤
              -k * (ξ s * E s) ^ (α + 1) +
                c_m * ((ξ s * E s) ^ α * (-E' s) ^ (1 / (α + 1))) := by
            calc (ξ s) ^ (α + 1) * (E s) ^ α * L' s
                = ((ξ s) ^ α * (E s) ^ α) * (ξ s * L' s) := hξ_pow.symm
              _ ≤ ((ξ s) ^ α * (E s) ^ α) * (-k * (ξ s * E s) +
                    c_m * (-E' s) ^ (1 / (α + 1))) := hmul_step
              _ = -k * (((ξ s) ^ α * (E s) ^ α) * (ξ s * E s)) +
                    c_m * (((ξ s) ^ α * (E s) ^ α) * (-E' s) ^ (1 / (α + 1))) := by ring
              _ = -k * (ξ s * E s) ^ (α + 1) +
                    c_m * ((ξ s * E s) ^ α * (-E' s) ^ (1 / (α + 1))) := by
                    rw [hξE_pow, hξE_prod]
          have hF'_le :
              (((kernelDeriv ξ s * (α + 1) * (ξ s) ^ (α + 1 - 1) * (E s) ^ α +
                (ξ s) ^ (α + 1) * (E' s * α * (E s) ^ (α - 1))) * L s +
                (ξ s) ^ (α + 1) * (E s) ^ α * L' s) + c_Y * E' s) ≤
              -(k / 2) * (ξ s * E s) ^ (α + 1) := by
            rw [hcm_gam] at hCc_y
            linarith
          have hF_bd : lam * (ξ s) ^ (α + 1) * (F s) ^ (α + 1) ≤
              (k / 2) * (ξ s * E s) ^ (α + 1) := by
            have h1 : (F s) ^ (α + 1) ≤ C_F ^ (α + 1) * (E s) ^ (α + 1) := by
              rw [← Real.mul_rpow hC_F.le hEs.le]
              exact Real.rpow_le_rpow hFs.le (hF_hi s hs0) hα1.le
            have h2 : lam * (ξ s) ^ (α + 1) * (F s) ^ (α + 1) ≤
                lam * C_F ^ (α + 1) * ((ξ s) ^ (α + 1) * (E s) ^ (α + 1)) := by
              have hm := mul_le_mul_of_nonneg_left h1
                (mul_nonneg hlam.le (Real.rpow_nonneg hξs.le (α + 1)))
              linarith
            have h3 : lam * C_F ^ (α + 1) = k / 2 := by
              dsimp only [lam]; field_simp [(Real.rpow_pos_of_pos hC_F _).ne']
            rw [h3, ← Real.mul_rpow hξs.le hEs.le] at h2
            exact h2
          have hpow_id : (F s) ^ (-α - 1) * (F s) ^ (α + 1) = 1 := by
            rw [← Real.rpow_add hFs, show -α - 1 + (α + 1) = 0 by ring, Real.rpow_zero]
          have hpow_pos : 0 < (F s) ^ (-α - 1) := Real.rpow_pos_of_pos hFs _
          have hstep1 :
              (α * lam * (ξ s) ^ (α + 1) * (F s) ^ (α + 1)) * (F s) ^ (-α - 1) ≤
              (-(((kernelDeriv ξ s * (α + 1) * (ξ s) ^ (α + 1 - 1) * (E s) ^ α +
                (ξ s) ^ (α + 1) * (E' s * α * (E s) ^ (α - 1))) * L s +
                (ξ s) ^ (α + 1) * (E s) ^ α * L' s) + c_Y * E' s) * α) * (F s) ^ (-α - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ hpow_pos.le
            nlinarith
          have hlhs_eq :
              (α * lam * (ξ s) ^ (α + 1) * (F s) ^ (α + 1)) * (F s) ^ (-α - 1) =
              α * lam * (ξ s) ^ (α + 1) := by
            calc (α * lam * (ξ s) ^ (α + 1) * (F s) ^ (α + 1)) * (F s) ^ (-α - 1)
                = (α * lam * (ξ s) ^ (α + 1)) * ((F s) ^ (-α - 1) * (F s) ^ (α + 1)) := by ring
              _ = α * lam * (ξ s) ^ (α + 1) := by rw [hpow_id, mul_one]
          rw [hlhs_eq] at hstep1
          linarith
      have hHt : H t₀ ≤ H t := hH_mono ⟨le_rfl, ht_gt.le⟩ ⟨ht_gt.le, le_rfl⟩ ht_gt.le
      dsimp only [H] at hHt
      rw [intervalIntegral.integral_same, mul_zero, sub_zero] at hHt
      have hFt0_pos : 0 < F t₀ := hF_pos_on t₀ ⟨le_rfl, ht_gt.le⟩
      have hFt0_le : F t₀ ≤ C_F * E₀_bd + 1 := by
        have h1 := (hF_hi t₀ ht₀.le).trans
          (mul_le_mul_of_nonneg_left ((hE_anti le_rfl ht₀.le ht₀.le).trans hE0_le) hC_F.le)
        linarith
      have hpow0_le : c_min ≤ (F t₀) ^ (-α) :=
        (min_le_left _ _).trans (Real.rpow_le_rpow_of_nonpos hFt0_pos hFt0_le (by linarith))
      have hpow_ge : c_min * (1 + ∫ r in t₀..t, (ξ r) ^ (α + 1)) ≤ (F t) ^ (-α) := by
        have h2 : c_min ≤ α * lam := min_le_right _ _
        nlinarith
      have hFt_pos : 0 < F t := hF_pos_on t ⟨ht_gt.le, le_rfl⟩
      have hFt_eq : F t = ((F t) ^ (-α)) ^ (-1 / α) := by
        rw [← Real.rpow_mul hFt_pos.le,
          show -α * (-1 / α) = 1 by field_simp [hα.ne'], Real.rpow_one]
      have hden_pos : 0 < 1 + ∫ r in t₀..t, (ξ r) ^ (α + 1) := by linarith
      have hFt_bd : F t ≤
          c_min ^ (-1 / α) * (1 / (1 + ∫ r in t₀..t, (ξ r) ^ (α + 1))) ^ (1 / α) := by
        rw [hFt_eq]
        have h1 := Real.rpow_le_rpow_of_nonpos (z := -1 / α) (mul_pos hc_min hden_pos) hpow_ge
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le)
        rw [Real.mul_rpow hc_min.le hden_pos.le, show -1 / α = -(1 / α) by ring,
          Real.rpow_neg hden_pos.le, ← Real.inv_rpow hden_pos.le, ← one_div] at h1
        rw [show -1 / α = -(1 / α) by ring]
        exact h1
      have hEt := hF_lo t ht_nn
      calc E t ≤ F t / c_Y := (le_div_iff₀ hc_Y).mpr (by linarith)
        _ ≤ (c_min ^ (-1 / α) * (1 / (1 + ∫ r in t₀..t, (ξ r) ^ (α + 1))) ^ (1 / α)) / c_Y :=
            div_le_div_of_nonneg_right hFt_bd hc_Y.le
        _ = C * (1 / (1 + ∫ r in t₀..t, (ξ r) ^ (α + 1))) ^ (1 / α) := by
            dsimp only [C]; ring

/-- Nonlinear polynomial Lyapunov integrator (`\eqref{e2s4}`, `\eqref{e4s4}`) for `α > 0`:
if `ξ(s) L'(s) ≤ -k ξ(s) E(s) + c_m (-E'(s))^{1 / (α + 1)}` on `[t₀, ∞)` and `E(0) ≤ E₀_bd`, then
`E(t) ≤ C (1 / (1 + ∫_{t₀}^t ξ^{α + 1}(r) dr))^{1 / α}` for all `t ≥ t₀`. -/
theorem nonlinear_lyapunov_decay {ξ E E' L L' : ℝ → ℝ} {α k c_m c₁ c₂ t₀ E₀_bd : ℝ}
    (hα : 0 < α) (hk : 0 < k) (hc_m : 0 < c_m) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ht₀ : 0 < t₀)
    (hE₀_bd : 0 ≤ E₀_bd) (hE0_le : E 0 ≤ E₀_bd)
    (hξ_pos : ∀ s ≥ 0, 0 < ξ s) (hξ_anti : AntitoneOn ξ (Ici 0))
    (hξ_cont : ContinuousOn ξ (Ici 0))
    (hξ_deriv : ∀ s ≥ 0, HasDerivWithinAt ξ (kernelDeriv ξ s) (Ici 0) s)
    (hξ_kd : ∀ s ≥ 0, kernelDeriv ξ s ≤ 0)
    (hE_nn : ∀ s ≥ 0, 0 ≤ E s) (hE_anti : AntitoneOn E (Ici 0))
    (hE_deriv : ∀ s ≥ 0, HasDerivWithinAt E (E' s) (Ici 0) s)
    (hE'_np : ∀ s ≥ 0, E' s ≤ 0)
    (hL_lo : ∀ s ≥ 0, c₁ * E s ≤ L s) (hL_hi : ∀ s ≥ 0, L s ≤ c₂ * E s)
    (hL_deriv : ∀ s ≥ 0, HasDerivWithinAt L (L' s) (Ici 0) s)
    (hineq : ∀ s ≥ t₀, ξ s * L' s ≤ -k * (ξ s * E s) + c_m * (-E' s) ^ (1 / (α + 1))) :
    ∃ C > 0, ∀ t ≥ t₀,
      E t ≤ C * (1 / (1 + ∫ r in t₀..t, (ξ r) ^ (α + 1))) ^ (1 / α) :=
  ⟨nonlinearDecayConst α k c_m c₂ E₀_bd (ξ 0),
    nonlinearDecayConst_pos hα hk hc_m hc₂ hE₀_bd (hξ_pos 0 le_rfl),
    nonlinear_lyapunov_decay_bound hα hk hc_m hc₁ hc₂ ht₀ hE₀_bd hE0_le hξ_pos hξ_anti
      hξ_cont hξ_deriv hξ_kd hE_nn hE_anti hE_deriv hE'_np hL_lo hL_hi hL_deriv hineq⟩

/-! ### 2. Jensen Memory Bound (`\eqref{e8s4}`, `main.tex:759-779`) -/

/-- Weighted Jensen memory estimate (`\eqref{e8s4}`, `main.tex:759-779`): under `(A1)` and `(A2)`
with `p > 1` and uniform energy-integral bound `∫₀^t E(r) dr ≤ M_int`,
`ξ(t) (g ∘ ψ_x)(t) ≤ c_jen (-E'(t))^{1 / p}` for all `t ≥ 0`. -/
theorem xi_mul_memoryConv_jensen_le {P : BresseParams} {g ξ : ℝ → ℝ} {p M_int : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p) (hp_gt1 : 1 < p)
    (hM_int : 0 ≤ M_int) {φ ψ w : ℝ → SpaceH1 P.L}
    (hψ_cont : ContinuousOn ψ (Ici 0))
    (hE_cont : ContinuousOn (energy P g φ ψ w) (Ici 0))
    (hE_anti : AntitoneOn (energy P g φ ψ w) (Ici 0))
    (hE_int : ∀ t ≥ 0, (∫ r in (0 : ℝ)..t, energy P g φ ψ w r) ≤ M_int) :
    let η_max : ℝ := 8 / (P.k₂ - kernelMass g) * M_int + 1
    let c_jen : ℝ := η_max ^ ((p - 1) / p) * ((ξ 0) ^ (p - 1) * 2) ^ (1 / p)
    0 < c_jen ∧ ∀ t ≥ 0,
      ξ t * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t ≤
        c_jen * (-energyDeriv P g ψ t) ^ (1 / p) := by
  dsimp only
  have hk₂ : 0 < P.k₂ - kernelMass g := sub_pos.mpr hA1.kernelMass_lt
  have hp_pos : 0 < p := by linarith
  have hξ0 : 0 < ξ 0 := hA2.xi_pos 0 le_rfl
  let η_max : ℝ := 8 / (P.k₂ - kernelMass g) * M_int + 1
  have hη_max : 0 < η_max := by positivity
  let c_jen : ℝ := η_max ^ ((p - 1) / p) * ((ξ 0) ^ (p - 1) * 2) ^ (1 / p)
  have hc_jen : 0 < c_jen := by positivity
  refine ⟨hc_jen, fun t ht ↦ ?_⟩
  have hξt := hA2.xi_pos t ht
  let u : ℝ → SpaceL2 P.L := fun s ↦ h1DerivL P.L (ψ s)
  let h : ℝ → ℝ := fun s ↦ ‖u t - u s‖ ^ 2
  have hu_cont : ContinuousOn u (Ici 0) := (h1DerivL P.L).continuous.comp_continuousOn hψ_cont
  have hh_cont : ContinuousOn h (Icc 0 t) :=
    (continuousOn_const.sub (hu_cont.mono Icc_subset_Ici_self)).norm.pow 2
  have hh_nn : ∀ s ∈ Ioc 0 t, 0 ≤ h s := fun _ _ ↦ sq_nonneg _
  have hh_int : IntegrableOn h (Ioc 0 t) volume :=
    (hh_cont.intervalIntegrable_of_Icc ht).1
  let η : ℝ := ∫ s in Ioc 0 t, h s
  have hη_nn : 0 ≤ η := integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc hh_nn)
  have hEd_np : energyDeriv P g ψ t ≤ 0 := energyDeriv_nonpos hA1 ψ ht
  have hrhs_nn : 0 ≤ c_jen * (-energyDeriv P g ψ t) ^ (1 / p) :=
    mul_nonneg hc_jen.le (Real.rpow_nonneg (neg_nonneg.mpr hEd_np) _)
  rcases eq_or_lt_of_le hη_nn with hη0 | hη_pos
  · have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc hh_nn) hh_int).mp hη0.symm
    have hmc0 : memoryConv g u t = 0 := by
      rw [memoryConv_def, intervalIntegral.integral_of_le ht]
      have hae_prod : (fun s ↦ g (t - s) * h s) =ᵐ[volume.restrict (Ioc 0 t)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae0] with s hs
        simp only [Pi.zero_apply] at hs
        rw [hs, mul_zero]
      rw [integral_congr_ae hae_prod, integral_zero]
    rw [hmc0, mul_zero]
    exact hrhs_nn
  · have hη_le : η ≤ η_max := by
      have hsub_bd : ∀ s ∈ Icc 0 t, h s ≤ (8 / (P.k₂ - kernelMass g)) * energy P g φ ψ w s :=
        fun s hs ↦ by
          have htri : ‖u t - u s‖ ≤ ‖u t‖ + ‖u s‖ := by
            simpa only [sub_eq_add_neg, norm_neg] using norm_add_le (u t) (-u s)
          have htri_sq : ‖u t - u s‖ ^ 2 ≤ (‖u t‖ + ‖u s‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          have hsq : ‖u t - u s‖ ^ 2 ≤ 2 * (‖u t‖ ^ 2 + ‖u s‖ ^ 2) := by
            linarith [sq_nonneg (‖u t‖ - ‖u s‖)]
          have hE_u : ∀ r ≥ 0, ‖u r‖ ^ 2 ≤ (2 / (P.k₂ - kernelMass g)) * energy P g φ ψ w r :=
            fun r hr ↦ by
              rw [div_mul_eq_mul_div, le_div_iff₀ hk₂]
              have hEr := energy_def P g φ ψ w r
              have ha7 := memoryConv_nonneg hA1.nonneg u hr
              have ha4 : (P.k₂ - kernelMass g) * ‖u r‖ ^ 2 ≤
                  (P.k₂ - ∫ q in (0 : ℝ)..r, g q) * ‖u r‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (by linarith [integral_kernel_le_kernelMass hA1 hr])
                  (sq_nonneg _)
              linarith [mul_nonneg P.hρ₁.le (sq_nonneg ‖dtL2 φ r‖),
                mul_nonneg P.hρ₂.le (sq_nonneg ‖dtL2 ψ r‖),
                mul_nonneg P.hρ₁.le (sq_nonneg ‖dtL2 w r‖),
                mul_nonneg P.hk₃.le (sq_nonneg ‖h1DerivL P.L (w r) - P.l • h1ValL P.L (φ r)‖),
                mul_nonneg P.hk₁.le (sq_nonneg ‖h1DerivL P.L (φ r) + h1ValL P.L (ψ r) +
                  P.l • h1ValL P.L (w r)‖)]
          have hEt_le_Es : energy P g φ ψ w t ≤ energy P g φ ψ w s := hE_anti hs.1 ht hs.2
          have hu_t : ‖u t‖ ^ 2 ≤ (2 / (P.k₂ - kernelMass g)) * energy P g φ ψ w s :=
            (hE_u t ht).trans
              (mul_le_mul_of_nonneg_left hEt_le_Es (div_nonneg (by norm_num) hk₂.le))
          have hu_s := hE_u s hs.1
          calc h s = ‖u t - u s‖ ^ 2 := rfl
            _ ≤ 2 * (‖u t‖ ^ 2 + ‖u s‖ ^ 2) := hsq
            _ ≤ 2 * ((2 / (P.k₂ - kernelMass g)) * energy P g φ ψ w s +
                  (2 / (P.k₂ - kernelMass g)) * energy P g φ ψ w s) := by linarith
            _ = (8 / (P.k₂ - kernelMass g)) * energy P g φ ψ w s := by ring
      have hE_c : ContinuousOn (fun s ↦ (8 / (P.k₂ - kernelMass g)) * energy P g φ ψ w s)
          (Icc 0 t) :=
        (hE_cont.mono Icc_subset_Ici_self).const_mul (8 / (P.k₂ - kernelMass g))
      have hmono := intervalIntegral.integral_mono_on ht
        (hh_cont.intervalIntegrable_of_Icc (μ := volume) ht)
        (hE_c.intervalIntegrable_of_Icc (μ := volume) ht) hsub_bd
      rw [intervalIntegral.integral_const_mul] at hmono
      have h1 : η ≤ (8 / (P.k₂ - kernelMass g)) * M_int := by
        dsimp only [η]; rw [← intervalIntegral.integral_of_le ht]
        exact hmono.trans (mul_le_mul_of_nonneg_left (hE_int t ht) (by positivity))
      dsimp only [η_max]; linarith
    let f : ℝ → ℝ := fun s ↦ (ξ (t - s) * g (t - s)) ^ p
    have hf_cont : ContinuousOn f (Icc 0 t) := by
      have hsub_cont : ContinuousOn (fun s : ℝ ↦ t - s) (Icc 0 t) :=
        continuousOn_const.sub continuousOn_id
      have h1 : ContinuousOn (fun s ↦ ξ (t - s) * g (t - s)) (Icc 0 t) :=
        (hA2.xi_continuousOn.comp hsub_cont fun _ hs ↦ sub_nonneg.mpr hs.2).mul
          (hA1.continuousOn.comp hsub_cont fun _ hs ↦ sub_nonneg.mpr hs.2)
      exact h1.rpow_const fun _ _ ↦ Or.inr hp_pos.le
    have hf_nn : ∀ s ∈ Ioc 0 t, 0 ≤ f s := fun s hs ↦
      Real.rpow_nonneg (mul_nonneg (hA2.xi_pos _ (sub_nonneg.mpr hs.2)).le
        (hA1.nonneg _ (sub_nonneg.mpr hs.2))) _
    have hfh_int : IntegrableOn (fun s ↦ f s * h s) (Ioc 0 t) volume :=
      ((hf_cont.mul hh_cont).intervalIntegrable_of_Icc ht).1
    have hjen := weighted_jensen_rpow measurableSet_Ioc hp_gt1 hf_nn hh_nn hh_int hfh_int hη_pos
    have hfrpow_eq : ∀ s ∈ Ioc 0 t, (f s) ^ (1 / p) * h s = ξ (t - s) * (g (t - s) * h s) :=
      fun s hs ↦ by
        have hnn : 0 ≤ ξ (t - s) * g (t - s) :=
          mul_nonneg (hA2.xi_pos _ (sub_nonneg.mpr hs.2)).le (hA1.nonneg _ (sub_nonneg.mpr hs.2))
        dsimp only [f]
        rw [← Real.rpow_mul hnn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]; ring
    have hlhs_le : ξ t * memoryConv g u t ≤ ∫ s in Ioc 0 t, (f s) ^ (1 / p) * h s := by
      have hsub_cont : ContinuousOn (fun s : ℝ ↦ t - s) (Icc 0 t) :=
        continuousOn_const.sub continuousOn_id
      have hlhs_cont : ContinuousOn (fun s ↦ ξ t * (g (t - s) * h s)) (Icc 0 t) :=
        continuousOn_const.mul
          ((hA1.continuousOn.comp hsub_cont fun _ hs ↦ sub_nonneg.mpr hs.2).mul hh_cont)
      have hrhs_cont : ContinuousOn (fun s ↦ (f s) ^ (1 / p) * h s) (Icc 0 t) :=
        (hf_cont.rpow_const fun _ _ ↦ Or.inr (by positivity)).mul hh_cont
      rw [memoryConv_def, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht]
      refine setIntegral_mono_on (hlhs_cont.intervalIntegrable_of_Icc ht).1
        (hrhs_cont.intervalIntegrable_of_Icc ht).1 measurableSet_Ioc fun s hs ↦ ?_
      rw [hfrpow_eq s hs]
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      exact mul_le_mul_of_nonneg_right (hA2.xi_antitone hts ht (sub_le_self t hs.1.le))
        (mul_nonneg (hA1.nonneg _ hts) (hh_nn s hs))
    have hmul_jen : ∫ s in Ioc 0 t, (f s) ^ (1 / p) * h s ≤
        η ^ ((p - 1) / p) * (∫ s in Ioc 0 t, f s * h s) ^ (1 / p) := by
      have h1 := mul_le_mul_of_nonneg_left hjen hη_pos.le
      have hcancel : η * ((1 / η) * ∫ s in Ioc 0 t, (f s) ^ (1 / p) * h s) =
          ∫ s in Ioc 0 t, (f s) ^ (1 / p) * h s := by
        field_simp [hη_pos.ne']
      have hpow_split : η * ((1 / η) * ∫ s in Ioc 0 t, f s * h s) ^ (1 / p) =
          η ^ ((p - 1) / p) * (∫ s in Ioc 0 t, f s * h s) ^ (1 / p) := by
        have hint_nn : 0 ≤ ∫ s in Ioc 0 t, f s * h s :=
          integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
            mul_nonneg (hf_nn s hs) (hh_nn s hs))
        rw [Real.mul_rpow (by positivity) hint_nn, one_div, Real.inv_rpow hη_pos.le,
          ← Real.rpow_neg hη_pos.le, ← mul_assoc]
        nth_rw 1 [← Real.rpow_one η]
        rw [← Real.rpow_add hη_pos,
          show (1 : ℝ) + -(1 / p) = (p - 1) / p by field_simp [hp_pos.ne']; ring]
      linarith
    have hfh_bd : ∫ s in Ioc 0 t, f s * h s ≤ (ξ 0) ^ (p - 1) * (2 * (-energyDeriv P g ψ t)) := by
      rw [← intervalIntegral.integral_of_le ht]
      have hkd_int : IntervalIntegrable (fun s ↦ (ξ 0) ^ (p - 1) * (-kernelDeriv g (t - s) * h s))
          volume 0 t := by
        have hkd : IntervalIntegrable (fun s ↦ -kernelDeriv g (t - s)) volume 0 t := by
          have h1 : IntervalIntegrable (fun s ↦ -kernelDeriv g s) volume 0 t :=
            (hA1.intervalIntegrable_kernelDeriv le_rfl ht).neg
          simpa only [sub_self, sub_zero] using (h1.comp_sub_left t).symm
        exact ((hkd.smul_continuousOn (uIcc_of_le ht ▸ hh_cont)).congr
          fun _ _ ↦ smul_eq_mul _ _).const_mul _
      have hmono := intervalIntegral.integral_mono_on ht
        ((hf_cont.mul hh_cont).intervalIntegrable_of_Icc ht) hkd_int fun s hs ↦ ?_
      · have hneg_mc : (∫ s in (0 : ℝ)..t, (ξ 0) ^ (p - 1) * (-kernelDeriv g (t - s) * h s)) =
            (ξ 0) ^ (p - 1) * (-memoryConv (kernelDeriv g) u t) := by
          rw [intervalIntegral.integral_const_mul, memoryConv_def, ← intervalIntegral.integral_neg]
          congr 1; refine intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [hneg_mc] at hmono
        have hEd : -memoryConv (kernelDeriv g) u t ≤ 2 * (-energyDeriv P g ψ t) := by
          rw [energyDeriv_def]
          linarith [mul_nonneg (hA1.nonneg t ht) (sq_nonneg ‖u t‖)]
        exact hmono.trans (mul_le_mul_of_nonneg_left hEd (Real.rpow_nonneg hξ0.le _))
      · have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
        have hξts := hA2.xi_pos (t - s) hts
        have hgts := hA1.nonneg (t - s) hts
        dsimp only [Pi.mul_apply, f]
        rw [Real.mul_rpow hξts.le hgts,
          show (ξ (t - s)) ^ p = (ξ (t - s)) ^ (p - 1) * ξ (t - s) by
            nth_rw 1 [show p = (p - 1) + 1 by ring]
            rw [Real.rpow_add hξts, Real.rpow_one]]
        have hξ_pow : (ξ (t - s)) ^ (p - 1) ≤ (ξ 0) ^ (p - 1) :=
          Real.rpow_le_rpow hξts.le (hA2.xi_antitone le_rfl hts hts) (by linarith)
        have ha2 : ξ (t - s) * (g (t - s)) ^ p ≤ -kernelDeriv g (t - s) := by
          linarith [hA2.deriv_le (t - s) hts]
        calc (ξ (t - s)) ^ (p - 1) * ξ (t - s) * (g (t - s)) ^ p * h s
            = (ξ (t - s)) ^ (p - 1) * ((ξ (t - s) * (g (t - s)) ^ p) * h s) := by ring
          _ ≤ (ξ 0) ^ (p - 1) * (-kernelDeriv g (t - s) * h s) :=
              mul_le_mul hξ_pow (mul_le_mul_of_nonneg_right ha2 (sq_nonneg _))
                (mul_nonneg (mul_nonneg hξts.le (Real.rpow_nonneg hgts _)) (sq_nonneg _))
                (Real.rpow_nonneg hξ0.le _)
    have hη_pow : η ^ ((p - 1) / p) ≤ η_max ^ ((p - 1) / p) :=
      Real.rpow_le_rpow hη_nn hη_le (div_nonneg (by linarith) hp_pos.le)
    have hint_pow : (∫ s in Ioc 0 t, f s * h s) ^ (1 / p) ≤
        ((ξ 0) ^ (p - 1) * 2) ^ (1 / p) * (-energyDeriv P g ψ t) ^ (1 / p) := by
      have hint_nn : 0 ≤ ∫ s in Ioc 0 t, f s * h s :=
        integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          mul_nonneg (hf_nn s hs) (hh_nn s hs))
      calc (∫ s in Ioc 0 t, f s * h s) ^ (1 / p)
          ≤ ((ξ 0) ^ (p - 1) * (2 * (-energyDeriv P g ψ t))) ^ (1 / p) :=
            Real.rpow_le_rpow hint_nn hfh_bd (by positivity)
        _ = (((ξ 0) ^ (p - 1) * 2) * (-energyDeriv P g ψ t)) ^ (1 / p) := by ring
        _ = ((ξ 0) ^ (p - 1) * 2) ^ (1 / p) * (-energyDeriv P g ψ t) ^ (1 / p) :=
            Real.mul_rpow (by positivity) (neg_nonneg.mpr hEd_np)
    calc ξ t * memoryConv g u t
        ≤ ∫ s in Ioc 0 t, (f s) ^ (1 / p) * h s := hlhs_le
      _ ≤ η ^ ((p - 1) / p) * (∫ s in Ioc 0 t, f s * h s) ^ (1 / p) := hmul_jen
      _ ≤ η_max ^ ((p - 1) / p) * (((ξ 0) ^ (p - 1) * 2) ^ (1 / p) *
            (-energyDeriv P g ψ t) ^ (1 / p)) :=
          mul_le_mul hη_pow hint_pow (Real.rpow_nonneg (integral_nonneg_of_ae
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
              mul_nonneg (hf_nn s hs) (hh_nn s hs))) _) (Real.rpow_nonneg hη_max.le _)
      _ = c_jen * (-energyDeriv P g ψ t) ^ (1 / p) := by dsimp only [c_jen]; ring

/-- Uniform bound on `∫₀^t E(r) dr` from an integrable tail decay rate (`\eqref{e3s4}`). -/
theorem integral_energy_le_of_rpow_decay {E : ℝ → ℝ} {C α t₀ M_tail : ℝ}
    (hC : 0 < C) (hα : 0 < α) (ht₀ : 0 < t₀)
    (hE_cont : ContinuousOn E (Ici 0)) (hE_nn : ∀ s ≥ 0, 0 ≤ E s) (hE_anti : AntitoneOn E (Ici 0))
    {ξ : ℝ → ℝ} (hξ_pos : ∀ s ≥ 0, 0 < ξ s) (hξ_cont : ContinuousOn ξ (Ici 0))
    (hdecay : ∀ t ≥ t₀, E t ≤ C * (1 / (1 + ∫ r in t₀..t, (ξ r) ^ (α + 1))) ^ (1 / α))
    (hint_tail : IntegrableOn (fun t ↦ (1 / (1 + ∫ r in t₀..t, (ξ r) ^ (α + 1))) ^ (1 / α))
      (Ioi t₀))
    (hM_tail : (∫ t in Ioi t₀, (1 / (1 + ∫ r in t₀..t, (ξ r) ^ (α + 1))) ^ (1 / α)) ≤ M_tail) :
    ∀ t ≥ 0, (∫ r in (0 : ℝ)..t, E r) ≤ t₀ * E 0 + C * M_tail := by
  intro t ht
  have h1 : (∫ r in (0 : ℝ)..t₀, E r) ≤ t₀ * E 0 := by
    have hm := intervalIntegral.integral_mono_on ht₀.le
      ((hE_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₀.le)
      (intervalIntegrable_const (μ := volume)) (fun r hr ↦ hE_anti le_rfl hr.1 hr.1)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    exact hm
  rcases le_or_gt t t₀ with hle | hgt
  · have hE_t_t0 : ContinuousOn E (Icc t t₀) := hE_cont.mono fun r hr ↦ ht.trans hr.1
    have hsub := intervalIntegral.integral_add_adjacent_intervals
      ((hE_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) ht)
      (hE_t_t0.intervalIntegrable_of_Icc (μ := volume) hle)
    have hnn : 0 ≤ ∫ r in t..t₀, E r :=
      intervalIntegral.integral_nonneg hle fun r hr ↦ hE_nn r (ht.trans hr.1)
    have hM_nn : 0 ≤ M_tail := le_trans (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      Real.rpow_nonneg (div_nonneg zero_le_one (by
        have := intervalIntegral.integral_nonneg (μ := volume) hr.le fun s hs ↦
          Real.rpow_nonneg (hξ_pos s (ht₀.le.trans hs.1)).le (α + 1)
        linarith)) _) hM_tail
    nlinarith
  · have hE_t0_t : ContinuousOn E (Icc t₀ t) := hE_cont.mono fun r hr ↦ ht₀.le.trans hr.1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hE_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) ht₀.le)
      (hE_t0_t.intervalIntegrable_of_Icc (μ := volume) hgt.le)
    let Φ : ℝ → ℝ := fun r ↦ (1 / (1 + ∫ s in t₀..r, (ξ s) ^ (α + 1))) ^ (1 / α)
    have hΦ_cont : ContinuousOn Φ (Icc t₀ t) := by
      have hsub : Icc t₀ t ⊆ Ici (0 : ℝ) := fun _ hs ↦ ht₀.le.trans hs.1
      have hξr : ContinuousOn (fun s ↦ (ξ s) ^ (α + 1)) (Icc t₀ t) :=
        (hξ_cont.mono hsub).rpow_const fun _ _ ↦ Or.inr (by linarith)
      have hprim := intervalIntegral.continuousOn_primitive_interval'
        (hξr.intervalIntegrable_of_Icc (μ := volume) hgt.le) left_mem_uIcc
      rw [uIcc_of_le hgt.le] at hprim
      have hden_pos : ∀ r ∈ Icc t₀ t, 0 < 1 + ∫ s in t₀..r, (ξ s) ^ (α + 1) := fun r hr ↦ by
        have := intervalIntegral.integral_nonneg (μ := volume) hr.1 fun s hs ↦
          Real.rpow_nonneg (hξ_pos s (ht₀.le.trans hs.1)).le (α + 1)
        linarith
      exact (continuousOn_const.div (continuousOn_const.add hprim)
        fun r hr ↦ (hden_pos r hr).ne').rpow_const fun _ _ ↦ Or.inr (by positivity)
    have hmono := intervalIntegral.integral_mono_on hgt.le
      (hE_t0_t.intervalIntegrable_of_Icc (μ := volume) hgt.le)
      ((hΦ_cont.const_mul C).intervalIntegrable_of_Icc (μ := volume) hgt.le)
      (fun r hr ↦ hdecay r hr.1)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hgt.le,
      intervalIntegral.integral_of_le hgt.le] at hmono
    rw [intervalIntegral.integral_of_le hgt.le] at hsplit
    have htail_le : (∫ r in Ioc t₀ t, Φ r) ≤ ∫ r in Ioi t₀, Φ r :=
      setIntegral_mono_set hint_tail (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        Real.rpow_nonneg (div_nonneg zero_le_one (by
          have := intervalIntegral.integral_nonneg (μ := volume) hr.le fun s hs ↦
            Real.rpow_nonneg (hξ_pos s (ht₀.le.trans hs.1)).le (α + 1)
          linarith)) _) Ioc_subset_Ioi_self.eventuallySubset
    have hC_tail : C * ∫ r in Ioc t₀ t, Φ r ≤ C * M_tail :=
      mul_le_mul_of_nonneg_left (htail_le.trans hM_tail) hC.le
    linarith

end Papers.arxiv_2102_12590
end
