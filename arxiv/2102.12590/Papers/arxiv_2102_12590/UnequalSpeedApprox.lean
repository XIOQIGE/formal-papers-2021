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

public import Papers.arxiv_2102_12590.UnequalSpeedGalerkin

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Decay and Galerkin Passage to the Limit for Theorem 5.1 (`arXiv:2102.12590v1`)

This module establishes the uniform-in-`N` decay estimate for strong solutions of `(P_*)`
(`unequalSpeed_decay_strong_uniform`) and removes the auxiliary `IsDiffSystemSolution`
hypothesis from **Theorem 5.1** (`\label{t1s5}`, `\eqref{e5s5}`, `main.tex:930-964`) by passing
to the limit `N → ∞` along Galerkin truncations (`unequalSpeed_decay_of_strongSolution`).
-/

public section

namespace Papers.arxiv_2102_12590

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

/-! ### 3. Uniform-Constant Theorem 5.1 Along `(P_*)` and Galerkin Limit -/

private lemma xi_mul_integral_rpow_half_le_u {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p) {t : ℝ} (ht : 0 ≤ t) :
    ξ t * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ) ≤
      (g 0) ^ (3 / 2 - p) / (3 / 2 - p) := by
  have hmono : ξ t * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ) ≤
      ∫ s in (0 : ℝ)..t, ξ s * (g s) ^ (1 - (1 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht
      (((hA1.continuousOn.mono Icc_subset_Ici_self).rpow_const
        fun _ _ ↦ Or.inr (by norm_num)).const_mul _ |>.intervalIntegrable_of_Icc ht)
      (intervalIntegrable_xi_mul_rpow hA1 hA2 (by norm_num) le_rfl ht) fun s hs ↦ ?_
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_right (hA2.xi_antitone hs.1 ht hs.2)
      (Real.rpow_nonneg (hA1.nonneg s hs.1) _)
  have hlem := intervalIntegral_xi_mul_rpow_le hA1 hA2 (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith [hA2.p_lt_three_halves]) ht
  rw [show (2 : ℝ) - 1 / 2 - p = 3 / 2 - p by ring] at hlem
  exact hmono.trans hlem

private lemma xi_mul_memoryConv_psi_le_uniform {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    {E₀_bd : ℝ} (hE₀_bd : 0 ≤ E₀_bd) :
    ∃ c > 0, ∀ {φ ψ w : ℝ → SpaceH2 P.L},
      DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (ψ τ)) (Ici 0) →
      AntitoneOn (energy P g (fun τ ↦ h2ToH1L P.L (φ τ))
        (fun τ ↦ h2ToH1L P.L (ψ τ)) (fun τ ↦ h2ToH1L P.L (w τ))) (Ici 0) →
      energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
        (fun τ ↦ h2ToH1L P.L (w τ)) 0 ≤ E₀_bd →
      ∀ t ≥ 0,
        ξ t * memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t ≤
          c * (-energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t) ^ (1 / (2 * p - 1)) := by
  have hk₂ : 0 < P.k₂ - kernelMass g := sub_pos.mpr hA1.kernelMass_lt
  have hp1 : 0 < 2 * p - 1 := by linarith [hA2.p_ge_one]
  set θ₁ := (2 * p - 2) / (2 * p - 1)
  set θ₂ := 1 / (2 * p - 1)
  have hθ₁_nn : 0 ≤ θ₁ := div_nonneg (by linarith [hA2.p_ge_one]) hp1.le
  have hθ₂_pos : 0 < θ₂ := div_pos zero_lt_one hp1
  have hθ : θ₁ + θ₂ = 1 := by
    dsimp only [θ₁, θ₂]; rw [← add_div]; exact (div_eq_one_iff_eq hp1.ne').mpr (by ring)
  set M := (2 * E₀_bd) / (P.k₂ - kernelMass g)
  have hM : 0 ≤ M := div_nonneg (mul_nonneg (by positivity) hE₀_bd) hk₂.le
  set B₀ := (g 0) ^ (3 / 2 - p) / (3 / 2 - p)
  have hB₀ : 0 ≤ B₀ := div_nonneg (Real.rpow_nonneg hA1.zero_pos.le _)
    (by linarith [hA2.p_lt_three_halves])
  set c := (4 * M + 1) ^ θ₁ * (B₀ + 1) ^ θ₁ * (2 : ℝ) ^ θ₂
  have hc_pos : 0 < c := by
    have h4M : 0 < 4 * M + 1 := by linarith
    have hB : 0 < B₀ + 1 := by linarith
    positivity
  refine ⟨c, hc_pos, fun {φ ψ w} hψ_diff hE_anti hE₀_le t ht ↦ ?_⟩
  let ψ₁ : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
  let φ₁ : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
  let w₁ : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
  have hξt := hA2.xi_pos t ht
  have hψ₁_cont : ContinuousOn ψ₁ (Ici 0) := hψ_diff.continuousOn
  have hnorm_bd : ∀ s ∈ Icc 0 t, ‖h1DerivL P.L (ψ₁ s)‖ ^ 2 ≤ M := fun s hs ↦ by
    rw [le_div_iff₀ hk₂]
    have hEs : energy P g φ₁ ψ₁ w₁ s ≤ E₀_bd := (hE_anti le_rfl hs.1 hs.1).trans hE₀_le
    rw [energy_def] at hEs
    have ha7 := memoryConv_nonneg hA1.nonneg (fun r ↦ h1DerivL P.L (ψ₁ r)) hs.1
    have ha4 : (P.k₂ - kernelMass g) * ‖h1DerivL P.L (ψ₁ s)‖ ^ 2 ≤
        (P.k₂ - ∫ r in (0 : ℝ)..s, g r) * ‖h1DerivL P.L (ψ₁ s)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [integral_kernel_le_kernelMass hA1 hs.1])
        (sq_nonneg _)
    linarith [mul_nonneg P.hρ₁.le (sq_nonneg ‖dtL2 φ₁ s‖),
      mul_nonneg P.hρ₂.le (sq_nonneg ‖dtL2 ψ₁ s‖),
      mul_nonneg P.hρ₁.le (sq_nonneg ‖dtL2 w₁ s‖),
      mul_nonneg P.hk₃.le (sq_nonneg ‖h1DerivL P.L (w₁ s) - P.l • h1ValL P.L (φ₁ s)‖),
      mul_nonneg P.hk₁.le (sq_nonneg ‖h1DerivL P.L (φ₁ s) + h1ValL P.L (ψ₁ s) +
        P.l • h1ValL P.L (w₁ s)‖)]
  let u : ℝ → SpaceL2 P.L := fun s ↦ h1DerivL P.L (ψ₁ s)
  have hu_cont : ContinuousOn u (Ici 0) := (h1DerivL P.L).continuous.comp_continuousOn hψ₁_cont
  have hhalf := memoryConv_le_rpow_mul_rpow_half_of_norm_sq_le hA1 hA2.p_ge_one ht hM
    (hu_cont.mono Icc_subset_Ici_self) hnorm_bd
  have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ) :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ Real.rpow_nonneg (hA1.nonneg s hs.1) _
  have hGp_nn : 0 ≤ memoryConv (fun s ↦ (g s) ^ p) u t :=
    memoryConv_nonneg (fun s hs ↦ Real.rpow_nonneg (hA1.nonneg s hs) _) u ht
  have hterm1 : ξ t * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ) ≤ B₀ + 1 :=
    (xi_mul_integral_rpow_half_le_u hA1 hA2 ht).trans (by dsimp only [B₀]; linarith)
  have hterm2 : ξ t * memoryConv (fun s ↦ (g s) ^ p) u t ≤ 2 * (-energyDeriv P g ψ₁ t) := by
    rw [memoryConv_def, ← intervalIntegral.integral_const_mul]
    have hw_cont : ContinuousOn (fun s ↦ ‖u t - u s‖ ^ 2) (Icc 0 t) :=
      (continuousOn_const.sub (hu_cont.mono Icc_subset_Ici_self)).norm.pow 2
    have hgp_int : IntervalIntegrable (fun s ↦ ξ t * ((g (t - s)) ^ p * ‖u t - u s‖ ^ 2))
        volume 0 t := by
      have hg_sub : ContinuousOn (fun s ↦ g (t - s)) (Icc 0 t) :=
        hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
          fun _ hs ↦ sub_nonneg.mpr hs.2
      exact (((hg_sub.rpow_const fun _ _ ↦ Or.inr (by linarith [hA2.p_ge_one])).mul
        hw_cont).const_mul _).intervalIntegrable_of_Icc ht
    have hkd_int : IntervalIntegrable (fun s ↦ -kernelDeriv g (t - s) * ‖u t - u s‖ ^ 2)
        volume 0 t := by
      have hkd : IntervalIntegrable (fun s ↦ -kernelDeriv g (t - s)) volume 0 t := by
        simpa only [sub_self, sub_zero, Pi.neg_apply] using
          ((hA1.intervalIntegrable_kernelDeriv le_rfl ht).neg.comp_sub_left t).symm
      exact (hkd.smul_continuousOn (uIcc_of_le ht ▸ hw_cont)).congr fun _ _ ↦ smul_eq_mul _ _
    have hmono : ∫ s in (0 : ℝ)..t, ξ t * ((g (t - s)) ^ p * ‖u t - u s‖ ^ 2) ≤
        ∫ s in (0 : ℝ)..t, -kernelDeriv g (t - s) * ‖u t - u s‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on ht hgp_int hkd_int fun s hs ↦ ?_
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have h1 : ξ t * (g (t - s)) ^ p ≤ -kernelDeriv g (t - s) := by
        have h2 := mul_le_mul_of_nonneg_right (hA2.xi_antitone hts ht (sub_le_self t hs.1))
          (Real.rpow_nonneg (hA1.nonneg (t - s) hts) p)
        linarith [hA2.deriv_le (t - s) hts]
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u t - u s‖)).trans_eq' (by ring)
    have hneg_mc : (∫ s in (0 : ℝ)..t, -kernelDeriv g (t - s) * ‖u t - u s‖ ^ 2) =
        -memoryConv (kernelDeriv g) u t := by
      rw [memoryConv_def, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hneg_mc] at hmono; rw [energyDeriv_def]
    linarith [mul_nonneg (hA1.nonneg t ht) (sq_nonneg ‖h1DerivL P.L (ψ₁ t)‖)]
  have h1 : (4 * M * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ θ₁ * (ξ t) ^ θ₁ ≤
      (4 * M + 1) ^ θ₁ * (B₀ + 1) ^ θ₁ := by
    rw [← Real.mul_rpow (by positivity) hξt.le,
      show 4 * M * (∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) * ξ t =
        (4 * M) * (ξ t * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) by ring,
      ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul (by linarith) hterm1 (mul_nonneg hξt.le hI_nn) (by positivity)) hθ₁_nn
  have h2 : (memoryConv (fun s ↦ (g s) ^ p) u t) ^ θ₂ * (ξ t) ^ θ₂ ≤
      (2 : ℝ) ^ θ₂ * (-energyDeriv P g ψ₁ t) ^ θ₂ := by
    rw [← Real.mul_rpow hGp_nn hξt.le, mul_comm _ (ξ t), ← Real.mul_rpow zero_le_two
      (neg_nonneg.mpr (energyDeriv_nonpos hA1 ψ₁ ht))]
    exact Real.rpow_le_rpow (mul_nonneg hξt.le hGp_nn) hterm2 hθ₂_pos.le
  calc ξ t * memoryConv g u t
      ≤ ((ξ t) ^ θ₁ * (ξ t) ^ θ₂) *
          ((4 * M * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ θ₁ *
            (memoryConv (fun s ↦ (g s) ^ p) u t) ^ θ₂) := by
        rw [← Real.rpow_add hξt, hθ, Real.rpow_one]; exact mul_le_mul_of_nonneg_left hhalf hξt.le
    _ = ((4 * M * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ θ₁ * (ξ t) ^ θ₁) *
          ((memoryConv (fun s ↦ (g s) ^ p) u t) ^ θ₂ * (ξ t) ^ θ₂) := by ring
    _ ≤ ((4 * M + 1) ^ θ₁ * (B₀ + 1) ^ θ₁) * ((2 : ℝ) ^ θ₂ * (-energyDeriv P g ψ₁ t) ^ θ₂) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = c * (-energyDeriv P g ψ₁ t) ^ θ₂ := by dsimp only [c]; ring

private lemma young_rpow_alpha_u {α γ A B : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) :
    A ^ α * B ^ (1 / (α + 1)) ≤ γ * A ^ (α + 1) + (1 / (γ ^ α * (α + 1))) * B := by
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
  have hYq : Y ^ (α + 1) / (α + 1) = ((α / (α + 1)) ^ α / (γ ^ α * (α + 1))) * B := by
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
  rw [hXY, hXp] at hy; linarith

private lemma hasDerivWithinAt_intervalIntegral_u {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) {t₀ t s : ℝ} (ht₀ : 0 ≤ t₀) (hs : s ∈ Ioo t₀ t) :
    HasDerivWithinAt (fun r ↦ ∫ u in t₀..r, f u) (f s) (Ioo t₀ t) s := by
  let fE : ℝ → ℝ := fun r ↦ f (max r 0)
  have hfE : Continuous fE :=
    hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ 0
  have hd : HasDerivAt (fun r ↦ ∫ u in t₀..r, fE u) (fE s) s :=
    intervalIntegral.integral_hasDerivAt_right (hfE.intervalIntegrable t₀ s)
      (hfE.stronglyMeasurableAtFilter volume (𝓝 s)) hfE.continuousAt
  have hcongr : ∀ r ∈ Ioo t₀ t, (∫ u in t₀..r, fE u) = ∫ u in t₀..r, f u := fun r hr ↦
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hr.1.le] at hu; simp [fE, max_eq_left (ht₀.trans hu.1)]
  have hval : (∫ u in t₀..s, fE u) = ∫ u in t₀..s, f u := hcongr s hs
  have hfs : fE s = f s := by simp [fE, max_eq_left (ht₀.trans hs.1.le)]
  exact (hd.hasDerivWithinAt.congr (fun r hr ↦ (hcongr r hr).symm) hval.symm).congr_deriv hfs

private lemma integral_xi_rpow_pos_u {g ξ : ℝ → ℝ} {p t₀ t : ℝ}
    (hA2 : RelaxationHypA2 g ξ p) (ht₀ : 0 ≤ t₀) (ht : t₀ < t) :
    0 < ∫ s in t₀..t, (ξ s) ^ (2 * p - 1) := by
  have hp1 : 0 < 2 * p - 1 := by linarith [hA2.p_ge_one]
  have hξt := hA2.xi_pos t (ht₀.trans ht.le)
  have hsub : Icc t₀ t ⊆ Ici (0 : ℝ) := fun _ hs ↦ ht₀.trans hs.1
  have hcont : ContinuousOn (fun s ↦ (ξ s) ^ (2 * p - 1)) (Icc t₀ t) :=
    (hA2.xi_continuousOn.mono hsub).rpow_const fun _ _ ↦ Or.inr hp1.le
  have hlow : ∫ _ in t₀..t, (ξ t) ^ (2 * p - 1) ≤ ∫ s in t₀..t, (ξ s) ^ (2 * p - 1) := by
    refine intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
      (hcont.intervalIntegrable_of_Icc ht.le) fun s hs ↦ ?_
    exact Real.rpow_le_rpow hξt.le (hA2.xi_antitone (ht₀.trans hs.1) (ht₀.trans ht.le) hs.2)
      hp1.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr ht) (Real.rpow_pos_of_pos hξt _)) hlow

private lemma integral_g_Icc_le_kernelMass_u {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    (∫ r in t₀..t, g r) ≤ kernelMass g := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hA1.intervalIntegrable_Icc le_rfl ht₀) (hA1.intervalIntegrable_Icc ht₀ ht)
  have h0 : 0 ≤ ∫ r in (0 : ℝ)..t₀, g r :=
    intervalIntegral.integral_nonneg ht₀ fun r hr ↦ hA1.nonneg r hr.1
  linarith [integral_kernel_le_kernelMass hA1 (ht₀.trans ht)]

private lemma lyapunov_step_combine {L' E E' M₁ M₂ gs inn k k₀ ε N c_L c_m c_coup C_m κ₁ κ₂ : ℝ}
    (hcomm : κ₁ = κ₂)
    (hL0 : L' ≤ -k * E + (N - c_L) * E' + c_m * M₁ + κ₁ * inn)
    (hc : κ₂ * inn ≤ ε * E + (c_coup / ε) * (M₂ - E' + gs))
    (hN_term : (N - c_L - c_coup / ε) * E' ≤ 0)
    (hM1_nn : 0 ≤ M₁) (hM2_nn : 0 ≤ M₂) (hgs_nn : 0 ≤ gs)
    (h1 : c_m ≤ C_m) (h2 : c_coup / ε ≤ C_m) (hk_eq : -k + ε = -k₀) :
    L' ≤ -k₀ * E + C_m * (M₁ + M₂) + C_m * gs := by
  rw [hcomm] at hL0
  have hm1 := mul_le_mul_of_nonneg_right h1 hM1_nn
  have hm2 := mul_le_mul_of_nonneg_right h2 hM2_nn
  have hm3 := mul_le_mul_of_nonneg_right h2 hgs_nn
  have hE_eq : (-k + ε) * E = -k₀ * E := by rw [hk_eq]
  have hid : (-k * E + (N - c_L) * E' + c_m * M₁ + κ₂ * inn) +
      (ε * E + (c_coup / ε) * (M₂ - E' + gs) - κ₂ * inn) -
      (N - c_L - c_coup / ε) * E' + (C_m * M₁ - c_m * M₁) +
      (C_m * M₂ - (c_coup / ε) * M₂) + (C_m * gs - (c_coup / ε) * gs) =
      (-k + ε) * E + C_m * (M₁ + M₂) + C_m * gs := by ring
  linarith only [hL0, hc, hN_term, hm1, hm2, hm3, hE_eq, hid]

/-- **Theorem 5.1 (Uniform-Constant Form Along `(P_*)`)**: the decay constant `C > 0` depends only
on `(P, g, ξ, p, t₀, E₀_bd, EStar₀_bd)` for any solution with `E(0) ≤ E₀_bd` and
`E_*(0) + ‖ψ₀''‖² ≤ EStar₀_bd`. -/
theorem unequalSpeed_decay_strong_uniform {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hUnequal : P.UnequalWaveSpeeds)
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    (hl : P.l ≤ lyapunovSmallLThreshold P g)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    {E₀_bd : ℝ} (hE₀_bd : 0 ≤ E₀_bd)
    {EStar₀_bd : ℝ} (hEStar₀_bd : 0 ≤ EStar₀_bd) :
    ∃ C > 0,
      ∀ {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
        {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
        {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
        {φ ψ w : ℝ → SpaceH2 P.L}
        {φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L} {φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L},
        IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w →
        IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt →
        energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
          (fun τ ↦ h2ToH1L P.L (w τ)) 0 ≤ E₀_bd →
        energyStar P g φ ψ w 0 + ‖h2Deriv2L P.L ψ₀‖ ^ 2 ≤ EStar₀_bd →
        ∀ t > t₀,
          energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
              (fun τ ↦ h2ToH1L P.L (w τ)) t ≤
            C * (1 / ∫ s in t₀..t, (ξ s) ^ (2 * p - 1)) ^ (1 / (2 * p - 1)) := by
  obtain ⟨N₁, _, N₂, _, N₄, _, N₅, _, k, hk, c_L, hc_L, c_m, hc_m, C_sum, hC_sum, hgen⟩ :=
    lyapunovL_deriv_general hA1 ((BresseParams.unequalWaveSpeeds_iff P).mp hUnequal).2 hl ht₀
  obtain ⟨c_coup, hc_coup, h_coup⟩ := coupling_inner_dt_phi_deriv_dt_psi_le_uniform hA1 ht₀ hE₀_bd
  obtain ⟨c_cor1, hc_cor1, h_cor1⟩ := xi_mul_memoryConv_psi_le_uniform hA1 hA2 hE₀_bd
  obtain ⟨c_cor2, hc_cor2, c_c1, hc_c1, h_cor2⟩ :=
    xi_mul_memoryConv_dtH1_le_uniform hA1 hA2 hEStar₀_bd
  obtain ⟨cStar, hcStar, hEStar_bd⟩ := energyStar_le_uniform hA1
  let ε : ℝ := k / 2
  have hε : 0 < ε := half_pos hk
  let N : ℝ := max (c_L + c_coup / ε + 1) (C_sum + 1)
  have hN_cL : 0 ≤ N - c_L - c_coup / ε := by
    have : c_L + c_coup / ε + 1 ≤ N := le_max_left _ _; linarith
  have hN_Csum : 0 < N - C_sum := by
    have : C_sum + 1 ≤ N := le_max_right _ _; linarith
  let c₂ : ℝ := N + C_sum
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
  let k₀ : ℝ := k / 2
  have hk₀ : 0 < k₀ := half_pos hk
  let C_m : ℝ := max (c_m + c_coup / ε) (c_coup / ε)
  have hC_m : 0 < C_m := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let C_c : ℝ := C_m * max c_cor1 c_cor2
  have hC_c : 0 < C_c := mul_pos hC_m (lt_of_lt_of_le hc_cor1 (le_max_left _ _))
  have hp1 : 0 < 2 * p - 1 := by linarith [hA2.p_ge_one]
  have hξ_deriv : ∀ s ≥ 0, HasDerivWithinAt ξ (kernelDeriv ξ s) (Ici 0) s := fun s hs ↦ by
    rw [kernelDeriv_def]; exact (hA2.xi_differentiableOn s hs).hasDerivWithinAt
  rcases eq_or_lt_of_le hA2.p_ge_one with hp1_eq | hp_gt1
  · let K₀ : ℝ := C_m * ξ 0 + C_c * c_c1
    have hK₀_nn : 0 ≤ K₀ := by
      have := hA2.xi_pos 0 le_rfl; have := hC_m; have := hC_c; have := hc_c1; positivity
    let B₁ : ℝ :=
      ξ t₀ * (c₂ * E₀_bd) + C_c * E₀_bd + C_c * (cStar * EStar₀_bd) + K₀ * kernelMass g + 1
    have hB₁_pos : 0 < B₁ := by
      have := hA2.xi_pos t₀ ht₀.le; have := hA1.kernelMass_nonneg; positivity
    let C : ℝ := (B₁ / k₀) ^ (1 / (2 * p - 1))
    refine ⟨C, Real.rpow_pos_of_pos (div_pos hB₁_pos hk₀) _, fun {φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w
        φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt} hS hDiff hE₀_le hEStar₀_le t ht ↦ ?_⟩
    subst hp1_eq
    have hE_deriv : ∀ s ≥ 0,
        HasDerivWithinAt (energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
          (fun τ ↦ h2ToH1L P.L (w τ)))
          (energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) s) (Ici 0) s :=
      fun _ hs ↦ hasDerivWithinAt_energy_strong hA1 hS hs
    obtain ⟨hrem, L', hL_deriv, hL_ineq⟩ := hgen hS N
    let φ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
    let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
    let w₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
    let E : ℝ → ℝ := energy P g φ₁t ψ₁t w₁t
    let E' : ℝ → ℝ := energyDeriv P g ψ₁t
    let EStar : ℝ → ℝ := energyStar P g φ ψ w
    let EStar' : ℝ → ℝ := energyStarDeriv P g ψ ψ₀
    let L : ℝ → ℝ := lyapunovL P g N N₁ N₂ N₄ N₅ φ₁t ψ₁t w₁t
    have hE_cont : ContinuousOn E (Ici 0) := fun s hs ↦ (hE_deriv s hs).continuousWithinAt
    have hE_anti : AntitoneOn E (Ici 0) := antitoneOn_energy_strong hA1 hS
    have hE_nn : ∀ s ≥ 0, 0 ≤ E s := fun s hs ↦ energy_nonneg hA1 φ₁t ψ₁t w₁t hs
    have hE_mono : ∀ s ≥ 0, E s ≤ E 0 := fun s hs ↦ hE_anti le_rfl hs hs
    have hL_lo : ∀ s ≥ 0, (N - C_sum) * E s ≤ L s := fun s hs ↦ by
      have h := abs_le.mp (hrem s hs); linarith [h.1]
    have hL_hi : ∀ s ≥ 0, L s ≤ c₂ * E s := fun s hs ↦ by
      have h := abs_le.mp (hrem s hs); dsimp only [c₂]; linarith [h.2]
    have hL_cont : ContinuousOn L (Ici 0) := fun s hs ↦ (hL_deriv s hs).continuousWithinAt
    have hL_nn : ∀ s ≥ 0, 0 ≤ L s := fun s hs ↦
      (mul_nonneg hN_Csum.le (hE_nn s hs)).trans (hL_lo s hs)
    have hEStar_cont : ContinuousOn EStar (Ici 0) := fun s hs ↦
      (hasDerivWithinAt_energyStar hA1 hDiff hs).continuousWithinAt
    have hEStar_nn : ∀ s ≥ 0, 0 ≤ EStar s := fun s hs ↦ energyStar_nonneg hA1 φ ψ w hs
    have hL_step : ∀ s ≥ t₀,
        L' s ≤ -k₀ * E s + C_m * (memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s +
          memoryConv g (fun r ↦ h1DerivL P.L (dtH1 ψ r)) s) + C_m * g s := fun s hs ↦ by
      have hs0 : 0 ≤ s := ht₀.le.trans hs
      have hc := h_coup hDiff.diff_φ hDiff.diff_ψ hDiff.cont_dt_ψ hE_mono hE₀_le hε s hs
      have hEd_np : E' s ≤ 0 := energyDeriv_nonpos hA1 ψ₁t hs0
      have hN_term : (N - c_L - c_coup / ε) * E' s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hN_cL hEd_np
      have hM1_nn := memoryConv_nonneg hA1.nonneg (fun r ↦ h1DerivL P.L (ψ₁t r)) hs0
      have hM2_nn := memoryConv_nonneg hA1.nonneg (fun r ↦ h1DerivL P.L (dtH1 ψ r)) hs0
      have hgs_nn := hA1.nonneg s hs0
      have h1 : c_m ≤ C_m :=
        le_trans (by linarith only [div_nonneg hc_coup.le hε.le]) (le_max_left _ _)
      have h2 : c_coup / ε ≤ C_m := le_max_right _ _
      exact lyapunov_step_combine (by ring : P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂ = P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂)
        (hL_ineq s hs) hc hN_term hM1_nn hM2_nn hgs_nn h1 h2
        (by dsimp only [ε, k₀]; ring)
    have hxiL_step : ∀ s ≥ t₀,
        ξ s * L' s ≤ -k₀ * (ξ s * E s) +
          C_c * ((-E' s) + (-EStar' s + c_c1 * g s)) + C_m * ξ s * g s := fun s hs ↦ by
      have hs0 : 0 ≤ s := ht₀.le.trans hs
      have hξs := hA2.xi_pos s hs0
      have h1 := mul_le_mul_of_nonneg_left (hL_step s hs) hξs.le
      obtain ⟨_, h2b⟩ := h_cor2 hDiff hEStar₀_le s hs0
      have h2a := h_cor1 hDiff.diff_ψ hE_anti hE₀_le s hs0
      have hexp1 : (1 : ℝ) / (2 * (1 : ℝ) - 1) = 1 := by norm_num
      rw [hexp1, Real.rpow_one] at h2a h2b
      have hb1_nn : 0 ≤ -E' s := neg_nonneg.mpr (energyDeriv_nonpos hA1 ψ₁t hs0)
      have hb2_nn : 0 ≤ -EStar' s + c_c1 * g s := (h_cor2 hDiff hEStar₀_le s hs0).1
      have hmax1 : C_m * c_cor1 ≤ C_c := mul_le_mul_of_nonneg_left (le_max_left _ _) hC_m.le
      have hmax2 : C_m * c_cor2 ≤ C_c := mul_le_mul_of_nonneg_left (le_max_right _ _) hC_m.le
      calc ξ s * L' s
          ≤ ξ s * (-k₀ * E s + C_m * (memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s +
              memoryConv g (fun r ↦ h1DerivL P.L (dtH1 ψ r)) s) + C_m * g s) := h1
        _ = -k₀ * (ξ s * E s) +
              C_m * (ξ s * memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s) +
              C_m * (ξ s * memoryConv g (fun r ↦ h1DerivL P.L (dtH1 ψ r)) s) +
              C_m * ξ s * g s := by ring
        _ ≤ -k₀ * (ξ s * E s) +
              C_m * (c_cor1 * (-E' s)) + C_m * (c_cor2 * (-EStar' s + c_c1 * g s)) +
              C_m * ξ s * g s := by
            linarith [mul_le_mul_of_nonneg_left h2a hC_m.le, mul_le_mul_of_nonneg_left h2b hC_m.le]
        _ ≤ -k₀ * (ξ s * E s) +
              C_c * (-E' s) + C_c * (-EStar' s + c_c1 * g s) + C_m * ξ s * g s := by
            linarith [mul_le_mul_of_nonneg_right hmax1 hb1_nn,
              mul_le_mul_of_nonneg_right hmax2 hb2_nn]
        _ = _ := by ring
    have ht_nn : 0 ≤ t := ht₀.le.trans ht.le
    let G : ℝ → ℝ := fun s ↦
      ξ s * L s + C_c * E s + C_c * EStar s +
        k₀ * (∫ r in t₀..s, ξ r * E r) - K₀ * (∫ r in t₀..s, g r)
    have hξE_cont : ContinuousOn (fun r ↦ ξ r * E r) (Ici 0) :=
      hA2.xi_continuousOn.mul hE_cont
    have hG_cont : ContinuousOn G (Icc t₀ t) := by
      have hsub : Icc t₀ t ⊆ Ici (0 : ℝ) := fun _ hs ↦ ht₀.le.trans hs.1
      refine (((((hA2.xi_continuousOn.mul hL_cont).mono hsub).add
        ((hE_cont.mono hsub).const_mul C_c)).add
        ((hEStar_cont.mono hsub).const_mul C_c)).add ?_).sub ?_
      · exact ((intervalIntegral.continuousOn_primitive_interval'
          ((hξE_cont.mono hsub).intervalIntegrable_of_Icc ht.le) left_mem_uIcc).mono
          (by rw [uIcc_of_le ht.le])).const_mul k₀
      · exact ((intervalIntegral.continuousOn_primitive_interval'
          ((hA1.continuousOn.mono hsub).intervalIntegrable_of_Icc ht.le) left_mem_uIcc).mono
          (by rw [uIcc_of_le ht.le])).const_mul K₀
    have hG_anti : AntitoneOn G (Icc t₀ t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t) hG_cont
        (f' := fun s ↦
          (kernelDeriv ξ s * L s + ξ s * L' s) + C_c * E' s + C_c * EStar' s +
            k₀ * (ξ s * E s) - K₀ * g s)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        rw [interior_Icc]
        have hs0 : 0 ≤ s := ht₀.le.trans hs.1.le
        have hsub_oo : Ioo t₀ t ⊆ Ici (0 : ℝ) := fun _ hx ↦ ht₀.le.trans hx.1.le
        have h1 : HasDerivWithinAt (fun r ↦ ξ r * L r)
            (kernelDeriv ξ s * L s + ξ s * L' s) (Ioo t₀ t) s :=
          ((hξ_deriv s hs0).mono hsub_oo).mul
            ((hL_deriv s hs0).mono hsub_oo)
        have h2 : HasDerivWithinAt (fun r ↦ C_c * E r) (C_c * E' s) (Ioo t₀ t) s :=
          ((hE_deriv s hs0).mono hsub_oo).const_mul C_c
        have h3 : HasDerivWithinAt (fun r ↦ C_c * EStar r) (C_c * EStar' s) (Ioo t₀ t) s :=
          ((hasDerivWithinAt_energyStar hA1 hDiff hs0).mono hsub_oo).const_mul C_c
        have h4 : HasDerivWithinAt (fun r ↦ k₀ * ∫ u in t₀..r, ξ u * E u)
            (k₀ * (ξ s * E s)) (Ioo t₀ t) s :=
          (hasDerivWithinAt_intervalIntegral_u hξE_cont ht₀.le hs).const_mul k₀
        have h5 : HasDerivWithinAt (fun r ↦ K₀ * ∫ u in t₀..r, g u) (K₀ * g s) (Ioo t₀ t) s :=
          (hasDerivWithinAt_intervalIntegral_u hA1.continuousOn ht₀.le hs).const_mul K₀
        exact (((h1.add h2).add h3).add h4).sub h5
      · rw [interior_Icc] at hs
        have hs0 : 0 ≤ s := ht₀.le.trans hs.1.le
        have hξ'_np : kernelDeriv ξ s * L s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (hA2.kernelDeriv_xi_nonpos hs0) (hL_nn s hs0)
        have hstep := hxiL_step s hs.1.le
        have hξs_le : C_m * ξ s * g s ≤ C_m * ξ 0 * g s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hA2.xi_antitone le_rfl hs0 hs0) hC_m.le) (hA1.nonneg s hs0)
        dsimp only [K₀]
        linarith
    have hGt_le : G t ≤ G t₀ := hG_anti (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
    have hGt₀ : G t₀ + K₀ * kernelMass g ≤ B₁ := by
      dsimp only [G, B₁]
      rw [intervalIntegral.integral_same, intervalIntegral.integral_same]
      have hEt₀ : E t₀ ≤ E₀_bd := (hE_mono t₀ ht₀.le).trans hE₀_le
      have hLt₀ : L t₀ ≤ c₂ * E₀_bd :=
        (hL_hi t₀ ht₀.le).trans (mul_le_mul_of_nonneg_left hEt₀ hc₂.le)
      have hξLt₀ : ξ t₀ * L t₀ ≤ ξ t₀ * (c₂ * E₀_bd) :=
        mul_le_mul_of_nonneg_left hLt₀ (hA2.xi_pos t₀ ht₀.le).le
      have hESt₀ : EStar t₀ ≤ cStar * EStar₀_bd :=
        (hEStar_bd hDiff t₀ ht₀.le).trans (mul_le_mul_of_nonneg_left hEStar₀_le hcStar.le)
      linarith only [hξLt₀, mul_le_mul_of_nonneg_left hEt₀ hC_c.le,
        mul_le_mul_of_nonneg_left hESt₀ hC_c.le]
    have hint_g_le : K₀ * ∫ r in t₀..t, g r ≤ K₀ * kernelMass g :=
      mul_le_mul_of_nonneg_left (integral_g_Icc_le_kernelMass_u hA1 ht₀.le ht.le) hK₀_nn
    have hlow_int : k₀ * (E t * ∫ s in t₀..t, (ξ s) ^ (2 * (1 : ℝ) - 1)) ≤
        k₀ * ∫ r in t₀..t, ξ r * E r := by
      refine mul_le_mul_of_nonneg_left ?_ hk₀.le
      rw [← intervalIntegral.integral_const_mul]
      have hsub : Icc t₀ t ⊆ Ici (0 : ℝ) := fun _ hs ↦ ht₀.le.trans hs.1
      refine intervalIntegral.integral_mono_on ht.le
        (((hA2.xi_continuousOn.mono hsub).rpow_const
          fun _ _ ↦ Or.inr (by norm_num)).const_mul _ |>.intervalIntegrable_of_Icc ht.le)
        ((hξE_cont.mono hsub).intervalIntegrable_of_Icc ht.le)
        fun s hs ↦ ?_
      rw [show 2 * (1 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right (hE_anti (ht₀.le.trans hs.1) ht_nn hs.2)
        (hA2.xi_pos s (ht₀.le.trans hs.1)).le).trans_eq (mul_comm _ _)
    have hEt_bnd : E t * ∫ s in t₀..t, (ξ s) ^ (2 * (1 : ℝ) - 1) ≤ B₁ / k₀ := by
      rw [le_div_iff₀ hk₀, mul_comm]
      have h1 := mul_nonneg (hA2.xi_pos t ht_nn).le (hL_nn t ht_nn)
      have h2 := mul_nonneg hC_c.le (hE_nn t ht_nn)
      have h3 := mul_nonneg hC_c.le (hEStar_nn t ht_nn)
      have hGt_B₁ : G t + K₀ * kernelMass g ≤ B₁ := (add_le_add hGt_le le_rfl).trans hGt₀
      dsimp only [G] at hGt_B₁
      linarith only [hGt_B₁, hint_g_le, hlow_int, h1, h2, h3]
    have hI_pos := integral_xi_rpow_pos_u hA2 ht₀.le ht
    have hEt_div : E t ≤ (B₁ / k₀) * (1 / ∫ s in t₀..t, (ξ s) ^ (2 * (1 : ℝ) - 1)) := by
      rw [mul_one_div, le_div_iff₀ hI_pos]; exact hEt_bnd
    have hexp1 : (1 : ℝ) / (2 * (1 : ℝ) - 1) = 1 := by norm_num
    dsimp only [C]
    rw [hexp1, Real.rpow_one, Real.rpow_one]
    exact hEt_div
  · let α : ℝ := 2 * p - 2
    have hα : 0 < α := by dsimp only [α]; linarith
    have hα1 : α + 1 = 2 * p - 1 := by dsimp only [α]; ring
    let γ : ℝ := k₀ / (4 * C_c)
    have hγ : 0 < γ := by positivity
    let c_Y : ℝ := C_c * (1 / (γ ^ α * (α + 1)))
    have hc_Y : 0 < c_Y := by positivity
    let lam₂ : ℝ := k₀ / 2
    have hlam₂ : 0 < lam₂ := half_pos hk₀
    let K₀ : ℝ := c_Y * c_c1 + C_m * (ξ 0) ^ (α + 1) * E₀_bd ^ α
    have hK₀_nn : 0 ≤ K₀ := by
      have := hA2.xi_pos 0 le_rfl; positivity
    let B₁ : ℝ :=
      (ξ t₀) ^ (α + 1) * E₀_bd ^ α * (c₂ * E₀_bd) +
        c_Y * E₀_bd + c_Y * (cStar * EStar₀_bd) + K₀ * kernelMass g + 1
    have hB₁_pos : 0 < B₁ := by
      have := hA2.xi_pos t₀ ht₀.le; have := hA1.kernelMass_nonneg; positivity
    let C : ℝ := (B₁ / lam₂) ^ (1 / (2 * p - 1))
    refine ⟨C, Real.rpow_pos_of_pos (div_pos hB₁_pos hlam₂) _, fun {φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w
        φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt} hS hDiff hE₀_le hEStar₀_le t ht ↦ ?_⟩
    have hE_deriv : ∀ s ≥ 0,
        HasDerivWithinAt (energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
          (fun τ ↦ h2ToH1L P.L (w τ)))
          (energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) s) (Ici 0) s :=
      fun _ hs ↦ hasDerivWithinAt_energy_strong hA1 hS hs
    obtain ⟨hrem, L', hL_deriv, hL_ineq⟩ := hgen hS N
    let φ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
    let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
    let w₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
    let E : ℝ → ℝ := energy P g φ₁t ψ₁t w₁t
    let E' : ℝ → ℝ := energyDeriv P g ψ₁t
    let EStar : ℝ → ℝ := energyStar P g φ ψ w
    let EStar' : ℝ → ℝ := energyStarDeriv P g ψ ψ₀
    let L : ℝ → ℝ := lyapunovL P g N N₁ N₂ N₄ N₅ φ₁t ψ₁t w₁t
    have hE_cont : ContinuousOn E (Ici 0) := fun s hs ↦ (hE_deriv s hs).continuousWithinAt
    have hE_anti : AntitoneOn E (Ici 0) := antitoneOn_energy_strong hA1 hS
    have hE_nn : ∀ s ≥ 0, 0 ≤ E s := fun s hs ↦ energy_nonneg hA1 φ₁t ψ₁t w₁t hs
    have hE_mono : ∀ s ≥ 0, E s ≤ E 0 := fun s hs ↦ hE_anti le_rfl hs hs
    have hL_lo : ∀ s ≥ 0, (N - C_sum) * E s ≤ L s := fun s hs ↦ by
      have h := abs_le.mp (hrem s hs); linarith [h.1]
    have hL_hi : ∀ s ≥ 0, L s ≤ c₂ * E s := fun s hs ↦ by
      have h := abs_le.mp (hrem s hs); dsimp only [c₂]; linarith [h.2]
    have hL_cont : ContinuousOn L (Ici 0) := fun s hs ↦ (hL_deriv s hs).continuousWithinAt
    have hL_nn : ∀ s ≥ 0, 0 ≤ L s := fun s hs ↦
      (mul_nonneg hN_Csum.le (hE_nn s hs)).trans (hL_lo s hs)
    have hEStar_cont : ContinuousOn EStar (Ici 0) := fun s hs ↦
      (hasDerivWithinAt_energyStar hA1 hDiff hs).continuousWithinAt
    have hEStar_nn : ∀ s ≥ 0, 0 ≤ EStar s := fun s hs ↦ energyStar_nonneg hA1 φ ψ w hs
    have hL_step : ∀ s ≥ t₀,
        L' s ≤ -k₀ * E s + C_m * (memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s +
          memoryConv g (fun r ↦ h1DerivL P.L (dtH1 ψ r)) s) + C_m * g s := fun s hs ↦ by
      have hs0 : 0 ≤ s := ht₀.le.trans hs
      have hc := h_coup hDiff.diff_φ hDiff.diff_ψ hDiff.cont_dt_ψ hE_mono hE₀_le hε s hs
      have hEd_np : E' s ≤ 0 := energyDeriv_nonpos hA1 ψ₁t hs0
      have hN_term : (N - c_L - c_coup / ε) * E' s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hN_cL hEd_np
      have hM1_nn := memoryConv_nonneg hA1.nonneg (fun r ↦ h1DerivL P.L (ψ₁t r)) hs0
      have hM2_nn := memoryConv_nonneg hA1.nonneg (fun r ↦ h1DerivL P.L (dtH1 ψ r)) hs0
      have hgs_nn := hA1.nonneg s hs0
      have h1 : c_m ≤ C_m :=
        le_trans (by linarith only [div_nonneg hc_coup.le hε.le]) (le_max_left _ _)
      have h2 : c_coup / ε ≤ C_m := le_max_right _ _
      exact lyapunov_step_combine (by ring : P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂ = P.ρ₁ * P.k₂ / P.k₁ - P.ρ₂)
        (hL_ineq s hs) hc hN_term hM1_nn hM2_nn hgs_nn h1 h2
        (by dsimp only [ε, k₀]; ring)
    have hxiL_step : ∀ s ≥ t₀,
        ξ s * L' s ≤ -k₀ * (ξ s * E s) +
          C_c * ((-E' s) ^ (1 / (2 * p - 1)) + (-EStar' s + c_c1 * g s) ^ (1 / (2 * p - 1))) +
          C_m * ξ s * g s := fun s hs ↦ by
      have hs0 : 0 ≤ s := ht₀.le.trans hs
      have hξs := hA2.xi_pos s hs0
      have h1 := mul_le_mul_of_nonneg_left (hL_step s hs) hξs.le
      obtain ⟨_, h2b⟩ := h_cor2 hDiff hEStar₀_le s hs0
      have h2a := h_cor1 hDiff.diff_ψ hE_anti hE₀_le s hs0
      have hb1_nn : 0 ≤ (-E' s) ^ (1 / (2 * p - 1)) :=
        Real.rpow_nonneg (neg_nonneg.mpr (energyDeriv_nonpos hA1 ψ₁t hs0)) _
      have hb2_nn : 0 ≤ (-EStar' s + c_c1 * g s) ^ (1 / (2 * p - 1)) :=
        Real.rpow_nonneg (h_cor2 hDiff hEStar₀_le s hs0).1 _
      have hmax1 : C_m * c_cor1 ≤ C_c := mul_le_mul_of_nonneg_left (le_max_left _ _) hC_m.le
      have hmax2 : C_m * c_cor2 ≤ C_c := mul_le_mul_of_nonneg_left (le_max_right _ _) hC_m.le
      calc ξ s * L' s
          ≤ ξ s * (-k₀ * E s + C_m * (memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s +
              memoryConv g (fun r ↦ h1DerivL P.L (dtH1 ψ r)) s) + C_m * g s) := h1
        _ = -k₀ * (ξ s * E s) +
              C_m * (ξ s * memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s) +
              C_m * (ξ s * memoryConv g (fun r ↦ h1DerivL P.L (dtH1 ψ r)) s) +
              C_m * ξ s * g s := by ring
        _ ≤ -k₀ * (ξ s * E s) +
              C_m * (c_cor1 * (-E' s) ^ (1 / (2 * p - 1))) +
              C_m * (c_cor2 * (-EStar' s + c_c1 * g s) ^ (1 / (2 * p - 1))) +
              C_m * ξ s * g s := by
            linarith [mul_le_mul_of_nonneg_left h2a hC_m.le, mul_le_mul_of_nonneg_left h2b hC_m.le]
        _ ≤ -k₀ * (ξ s * E s) +
              C_c * (-E' s) ^ (1 / (2 * p - 1)) +
              C_c * (-EStar' s + c_c1 * g s) ^ (1 / (2 * p - 1)) +
              C_m * ξ s * g s := by
            linarith [mul_le_mul_of_nonneg_right hmax1 hb1_nn,
              mul_le_mul_of_nonneg_right hmax2 hb2_nn]
        _ = _ := by ring
    have ht_nn : 0 ≤ t := ht₀.le.trans ht.le
    have hI_pos := integral_xi_rpow_pos_u hA2 ht₀.le ht
    rcases eq_or_lt_of_le (hE_nn t ht_nn) with hEt0 | hEt_pos
    · change E t ≤ _
      rw [← hEt0]
      exact mul_nonneg (Real.rpow_pos_of_pos (div_pos hB₁_pos hlam₂) _).le
        (Real.rpow_nonneg (div_nonneg zero_le_one hI_pos.le) _)
    · have hE_pos_on : ∀ s ∈ Icc t₀ t, 0 < E s := fun s hs ↦
        lt_of_lt_of_le hEt_pos (hE_anti (ht₀.le.trans hs.1) ht_nn hs.2)
      let G : ℝ → ℝ := fun s ↦
        (ξ s) ^ (α + 1) * (E s) ^ α * L s + c_Y * E s + c_Y * EStar s +
          lam₂ * (∫ r in t₀..s, (ξ r * E r) ^ (α + 1)) - K₀ * (∫ r in t₀..s, g r)
      have hξE_rpow_cont : ContinuousOn (fun r ↦ (ξ r * E r) ^ (α + 1)) (Ici 0) :=
        ((hA2.xi_continuousOn.mul hE_cont).rpow_const fun _ _ ↦ Or.inr (by linarith))
      have hG_cont : ContinuousOn G (Icc t₀ t) := by
        have hsub : Icc t₀ t ⊆ Ici (0 : ℝ) := fun _ hs ↦ ht₀.le.trans hs.1
        have h1 : ContinuousOn (fun s ↦ (ξ s) ^ (α + 1) * (E s) ^ α * L s) (Icc t₀ t) :=
          (((hA2.xi_continuousOn.mono hsub).rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
            ((hE_cont.mono hsub).rpow_const fun _ _ ↦ Or.inr hα.le)).mul (hL_cont.mono hsub)
        refine ((((h1.add ((hE_cont.mono hsub).const_mul c_Y)).add
          ((hEStar_cont.mono hsub).const_mul c_Y)).add ?_).sub ?_)
        · exact ((intervalIntegral.continuousOn_primitive_interval'
            ((hξE_rpow_cont.mono hsub).intervalIntegrable_of_Icc ht.le) left_mem_uIcc).mono
            (by rw [uIcc_of_le ht.le])).const_mul lam₂
        · exact ((intervalIntegral.continuousOn_primitive_interval'
            ((hA1.continuousOn.mono hsub).intervalIntegrable_of_Icc ht.le) left_mem_uIcc).mono
            (by rw [uIcc_of_le ht.le])).const_mul K₀
      have hG_anti : AntitoneOn G (Icc t₀ t) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t) hG_cont
          (f' := fun s ↦
            (kernelDeriv ξ s * (α + 1) * (ξ s) ^ (α + 1 - 1) * (E s) ^ α +
              (ξ s) ^ (α + 1) * (E' s * α * (E s) ^ (α - 1))) * L s +
              (ξ s) ^ (α + 1) * (E s) ^ α * L' s + c_Y * E' s + c_Y * EStar' s +
              lam₂ * (ξ s * E s) ^ (α + 1) - K₀ * g s)
          (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · rw [interior_Icc] at hs
          rw [interior_Icc]
          have hs0 : 0 ≤ s := ht₀.le.trans hs.1.le
          have hs_mem : s ∈ Icc t₀ t := ⟨hs.1.le, hs.2.le⟩
          have hsub_oo : Ioo t₀ t ⊆ Ici (0 : ℝ) := fun _ hx ↦ ht₀.le.trans hx.1.le
          have hd_ξ : HasDerivWithinAt (fun r ↦ (ξ r) ^ (α + 1))
              (kernelDeriv ξ s * (α + 1) * (ξ s) ^ (α + 1 - 1)) (Ioo t₀ t) s :=
            ((hξ_deriv s hs0).mono hsub_oo).rpow_const
              (Or.inl (hA2.xi_pos s hs0).ne')
          have hd_E : HasDerivWithinAt (fun r ↦ (E r) ^ α)
              (E' s * α * (E s) ^ (α - 1)) (Ioo t₀ t) s :=
            ((hE_deriv s hs0).mono hsub_oo).rpow_const
              (Or.inl (hE_pos_on s hs_mem).ne')
          have hd_L : HasDerivWithinAt L (L' s) (Ioo t₀ t) s :=
            (hL_deriv s hs0).mono hsub_oo
          have hd_prod : HasDerivWithinAt (fun r ↦ (ξ r) ^ (α + 1) * (E r) ^ α * L r)
              ((kernelDeriv ξ s * (α + 1) * (ξ s) ^ (α + 1 - 1) * (E s) ^ α +
                (ξ s) ^ (α + 1) * (E' s * α * (E s) ^ (α - 1))) * L s +
                (ξ s) ^ (α + 1) * (E s) ^ α * L' s) (Ioo t₀ t) s :=
            ((hd_ξ.mul hd_E).mul hd_L)
          have hd_2 : HasDerivWithinAt (fun r ↦ c_Y * E r) (c_Y * E' s) (Ioo t₀ t) s :=
            ((hE_deriv s hs0).mono hsub_oo).const_mul c_Y
          have hd_3 : HasDerivWithinAt (fun r ↦ c_Y * EStar r) (c_Y * EStar' s) (Ioo t₀ t) s :=
            ((hasDerivWithinAt_energyStar hA1 hDiff hs0).mono hsub_oo).const_mul c_Y
          have hd_4 : HasDerivWithinAt (fun r ↦ lam₂ * ∫ u in t₀..r, (ξ u * E u) ^ (α + 1))
              (lam₂ * (ξ s * E s) ^ (α + 1)) (Ioo t₀ t) s :=
            (hasDerivWithinAt_intervalIntegral_u hξE_rpow_cont ht₀.le hs).const_mul lam₂
          have hd_5 : HasDerivWithinAt (fun r ↦ K₀ * ∫ u in t₀..r, g u) (K₀ * g s) (Ioo t₀ t) s :=
            (hasDerivWithinAt_intervalIntegral_u hA1.continuousOn ht₀.le hs).const_mul K₀
          exact (((hd_prod.add hd_2).add hd_3).add hd_4).sub hd_5
        · rw [interior_Icc] at hs
          have hs0 : 0 ≤ s := ht₀.le.trans hs.1.le
          have hs_mem : s ∈ Icc t₀ t := ⟨hs.1.le, hs.2.le⟩
          have hξs := hA2.xi_pos s hs0
          have hEs := hE_pos_on s hs_mem
          have hprod_np :
              (kernelDeriv ξ s * (α + 1) * (ξ s) ^ (α + 1 - 1) * (E s) ^ α +
                (ξ s) ^ (α + 1) * (E' s * α * (E s) ^ (α - 1))) * L s ≤ 0 := by
            refine mul_nonpos_of_nonpos_of_nonneg ?_ (hL_nn s hs0)
            have ht1 : kernelDeriv ξ s * (α + 1) * (ξ s) ^ (α + 1 - 1) * (E s) ^ α ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg (hA2.kernelDeriv_xi_nonpos hs0) (by linarith))
                  (Real.rpow_nonneg hξs.le _))
                (Real.rpow_nonneg hEs.le _)
            have ht2 : (ξ s) ^ (α + 1) * (E' s * α * (E s) ^ (α - 1)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hξs.le _)
                (mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg (energyDeriv_nonpos hA1 ψ₁t hs0) hα.le)
                  (Real.rpow_nonneg hEs.le _))
            linarith
          have hξE_a_nn : 0 ≤ (ξ s) ^ α * (E s) ^ α :=
            mul_nonneg (Real.rpow_nonneg hξs.le _) (Real.rpow_nonneg hEs.le _)
          have hmul_step := mul_le_mul_of_nonneg_left (hxiL_step s hs.1.le) hξE_a_nn
          have hξ_pow : ((ξ s) ^ α * (E s) ^ α) * (ξ s * L' s) =
              (ξ s) ^ (α + 1) * (E s) ^ α * L' s := by
            rw [Real.rpow_add hξs, Real.rpow_one]; ring
          have hξE_pow : ((ξ s) ^ α * (E s) ^ α) * (ξ s * E s) = (ξ s * E s) ^ (α + 1) := by
            rw [Real.rpow_add (mul_pos hξs hEs), Real.rpow_one, Real.mul_rpow hξs.le hEs.le]
          have hξE_prod : (ξ s) ^ α * (E s) ^ α = (ξ s * E s) ^ α :=
            (Real.mul_rpow hξs.le hEs.le).symm
          have hY1 := young_rpow_alpha_u (A := ξ s * E s) (B := -E' s) hα hγ
            (mul_nonneg hξs.le hEs.le) (neg_nonneg.mpr (energyDeriv_nonpos hA1 ψ₁t hs0))
          have hY2 := young_rpow_alpha_u (A := ξ s * E s) (B := -EStar' s + c_c1 * g s) hα hγ
            (mul_nonneg hξs.le hEs.le) (h_cor2 hDiff hEStar₀_le s hs0).1
          rw [← hα1] at hmul_step
          have hCc_y1 : C_c * ((ξ s * E s) ^ α * (-E' s) ^ (1 / (α + 1))) ≤
              (C_c * γ) * (ξ s * E s) ^ (α + 1) + c_Y * (-E' s) := by
            calc C_c * ((ξ s * E s) ^ α * (-E' s) ^ (1 / (α + 1)))
                ≤ C_c * (γ * (ξ s * E s) ^ (α + 1) +
                    (1 / (γ ^ α * (α + 1))) * (-E' s)) :=
                  mul_le_mul_of_nonneg_left hY1 hC_c.le
              _ = _ := by dsimp only [c_Y]; ring
          have hCc_y2 : C_c * ((ξ s * E s) ^ α * (-EStar' s + c_c1 * g s) ^ (1 / (α + 1))) ≤
              (C_c * γ) * (ξ s * E s) ^ (α + 1) + c_Y * (-EStar' s + c_c1 * g s) := by
            calc C_c * ((ξ s * E s) ^ α * (-EStar' s + c_c1 * g s) ^ (1 / (α + 1)))
                ≤ C_c * (γ * (ξ s * E s) ^ (α + 1) +
                    (1 / (γ ^ α * (α + 1))) * (-EStar' s + c_c1 * g s)) :=
                  mul_le_mul_of_nonneg_left hY2 hC_c.le
              _ = _ := by dsimp only [c_Y]; ring
          have h2Ccγ : 2 * (C_c * γ) = lam₂ := by
            dsimp only [γ, lam₂]; field_simp [hC_c.ne']; ring
          have hg_bd : ((ξ s) ^ α * (E s) ^ α) * (C_m * ξ s * g s) ≤
              C_m * (ξ 0) ^ (α + 1) * E₀_bd ^ α * g s := by
            have hξ_s1 : (ξ s) ^ α * ξ s = (ξ s) ^ (α + 1) := by
              rw [Real.rpow_add hξs, Real.rpow_one]
            have h1 : ((ξ s) ^ α * (E s) ^ α) * (C_m * ξ s * g s) =
                C_m * ((ξ s) ^ (α + 1) * (E s) ^ α) * g s := by
              calc ((ξ s) ^ α * (E s) ^ α) * (C_m * ξ s * g s)
                  = C_m * (((ξ s) ^ α * ξ s) * (E s) ^ α) * g s := by ring
                _ = _ := by rw [hξ_s1]
            rw [h1]
            have hξ_mon : (ξ s) ^ (α + 1) ≤ (ξ 0) ^ (α + 1) :=
              Real.rpow_le_rpow hξs.le (hA2.xi_antitone le_rfl hs0 hs0) (by linarith)
            have hE_mon : (E s) ^ α ≤ E₀_bd ^ α :=
              Real.rpow_le_rpow hEs.le ((hE_mono s hs0).trans hE₀_le) hα.le
            exact mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left
                (mul_le_mul hξ_mon hE_mon (Real.rpow_nonneg hEs.le _)
                  (Real.rpow_nonneg (hA2.xi_pos 0 le_rfl).le _)) hC_m.le).trans_eq (by ring))
              (hA1.nonneg s hs0)
          have hexp_lhs : ((ξ s) ^ α * (E s) ^ α) * (ξ s * L' s) =
              (ξ s) ^ (α + 1) * (E s) ^ α * L' s := hξ_pow
          have hexp_rhs : ((ξ s) ^ α * (E s) ^ α) *
              (-k₀ * (ξ s * E s) + C_c * ((-E' s) ^ (1 / (α + 1)) +
                (-EStar' s + c_c1 * g s) ^ (1 / (α + 1))) + C_m * ξ s * g s) =
              -k₀ * (ξ s * E s) ^ (α + 1) +
                C_c * ((ξ s * E s) ^ α * (-E' s) ^ (1 / (α + 1))) +
                C_c * ((ξ s * E s) ^ α * (-EStar' s + c_c1 * g s) ^ (1 / (α + 1))) +
                ((ξ s) ^ α * (E s) ^ α) * (C_m * ξ s * g s) := by
            calc _ = -k₀ * (((ξ s) ^ α * (E s) ^ α) * (ξ s * E s)) +
                  C_c * (((ξ s) ^ α * (E s) ^ α) * (-E' s) ^ (1 / (α + 1))) +
                  C_c * (((ξ s) ^ α * (E s) ^ α) *
                    (-EStar' s + c_c1 * g s) ^ (1 / (α + 1))) +
                  ((ξ s) ^ α * (E s) ^ α) * (C_m * ξ s * g s) := by ring
              _ = _ := by rw [hξE_pow, hξE_prod]
          rw [hexp_lhs, hexp_rhs] at hmul_step
          have hlam_eq : -k₀ + 2 * (C_c * γ) + lam₂ = 0 := by
            rw [h2Ccγ]; dsimp only [lam₂]; ring
          have hK₀_eq : K₀ * g s =
              c_Y * (c_c1 * g s) + C_m * (ξ 0) ^ (α + 1) * E₀_bd ^ α * g s := by
            dsimp only [K₀]; ring
          have hk_id : (-k₀ + 2 * (C_c * γ) + lam₂) * (ξ s * E s) ^ (α + 1) = 0 := by
            rw [hlam_eq, zero_mul]
          have hcomb_eq : (-k₀ * (ξ s * E s) ^ (α + 1) +
                ((C_c * γ) * (ξ s * E s) ^ (α + 1) + c_Y * (-E' s)) +
                ((C_c * γ) * (ξ s * E s) ^ (α + 1) + c_Y * (-EStar' s + c_c1 * g s)) +
                C_m * (ξ 0) ^ (α + 1) * E₀_bd ^ α * g s) +
              c_Y * E' s + c_Y * EStar' s + lam₂ * (ξ s * E s) ^ (α + 1) -
              (c_Y * (c_c1 * g s) + C_m * (ξ 0) ^ (α + 1) * E₀_bd ^ α * g s) =
              (-k₀ + 2 * (C_c * γ) + lam₂) * (ξ s * E s) ^ (α + 1) := by ring
          linarith only [hprod_np, hmul_step, hCc_y1, hCc_y2, hg_bd, hK₀_eq, hk_id, hcomb_eq]
      have hGt_le : G t ≤ G t₀ := hG_anti (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
      have hGt₀ : G t₀ + K₀ * kernelMass g ≤ B₁ := by
        dsimp only [G, B₁]
        rw [intervalIntegral.integral_same, intervalIntegral.integral_same]
        have hEt₀_nn : 0 ≤ E t₀ := hE_nn t₀ ht₀.le
        have hEt₀ : E t₀ ≤ E₀_bd := (hE_mono t₀ ht₀.le).trans hE₀_le
        have hEa_le : (E t₀) ^ α ≤ E₀_bd ^ α := Real.rpow_le_rpow hEt₀_nn hEt₀ hα.le
        have hLt₀ : L t₀ ≤ c₂ * E₀_bd :=
          (hL_hi t₀ ht₀.le).trans (mul_le_mul_of_nonneg_left hEt₀ hc₂.le)
        have hEaL_le : (ξ t₀) ^ (α + 1) * (E t₀) ^ α * L t₀ ≤
            (ξ t₀) ^ (α + 1) * E₀_bd ^ α * (c₂ * E₀_bd) := by
          have h1 := mul_le_mul hEa_le hLt₀ (hL_nn t₀ ht₀.le) (Real.rpow_nonneg hE₀_bd _)
          calc (ξ t₀) ^ (α + 1) * (E t₀) ^ α * L t₀
              = (ξ t₀) ^ (α + 1) * ((E t₀) ^ α * L t₀) := by ring
            _ ≤ (ξ t₀) ^ (α + 1) * (E₀_bd ^ α * (c₂ * E₀_bd)) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (hA2.xi_pos t₀ ht₀.le).le _)
            _ = (ξ t₀) ^ (α + 1) * E₀_bd ^ α * (c₂ * E₀_bd) := by ring
        have hESt₀ : EStar t₀ ≤ cStar * EStar₀_bd :=
          (hEStar_bd hDiff t₀ ht₀.le).trans (mul_le_mul_of_nonneg_left hEStar₀_le hcStar.le)
        linarith only [hEaL_le, mul_le_mul_of_nonneg_left hEt₀ hc_Y.le,
          mul_le_mul_of_nonneg_left hESt₀ hc_Y.le]
      have hint_g_le : K₀ * ∫ r in t₀..t, g r ≤ K₀ * kernelMass g :=
        mul_le_mul_of_nonneg_left (integral_g_Icc_le_kernelMass_u hA1 ht₀.le ht.le) hK₀_nn
      have hlow_int : lam₂ * ((E t) ^ (α + 1) * ∫ s in t₀..t, (ξ s) ^ (α + 1)) ≤
          lam₂ * ∫ r in t₀..t, (ξ r * E r) ^ (α + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hlam₂.le
        rw [← intervalIntegral.integral_const_mul]
        have hsub : Icc t₀ t ⊆ Ici (0 : ℝ) := fun _ hs ↦ ht₀.le.trans hs.1
        refine intervalIntegral.integral_mono_on ht.le
          (((hA2.xi_continuousOn.mono hsub).rpow_const
            fun _ _ ↦ Or.inr (by linarith)).const_mul _ |>.intervalIntegrable_of_Icc ht.le)
          ((hξE_rpow_cont.mono hsub).intervalIntegrable_of_Icc ht.le)
          fun s hs ↦ ?_
        have hs0 : 0 ≤ s := ht₀.le.trans hs.1
        rw [Real.mul_rpow (hA2.xi_pos s hs0).le (hE_nn s hs0)]
        exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hEt_pos.le (hE_anti hs0 ht_nn hs.2) (by linarith))
          (Real.rpow_nonneg (hA2.xi_pos s hs0).le _)).trans_eq (mul_comm _ _)
      have hEt_bnd : (E t) ^ (2 * p - 1) * ∫ s in t₀..t, (ξ s) ^ (2 * p - 1) ≤ B₁ / lam₂ := by
        rw [← hα1, le_div_iff₀ hlam₂, mul_comm]
        have h1 : 0 ≤ (ξ t) ^ (α + 1) * (E t) ^ α * L t :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (hA2.xi_pos t ht_nn).le _)
            (Real.rpow_nonneg hEt_pos.le _)) (hL_nn t ht_nn)
        have h2 := mul_nonneg hc_Y.le (hE_nn t ht_nn)
        have h3 := mul_nonneg hc_Y.le (hEStar_nn t ht_nn)
        have hGt_B₁ : G t + K₀ * kernelMass g ≤ B₁ := (add_le_add hGt_le le_rfl).trans hGt₀
        dsimp only [G] at hGt_B₁
        linarith only [hGt_B₁, hint_g_le, hlow_int, h1, h2, h3]
      have hEt_div : (E t) ^ (2 * p - 1) ≤
          (B₁ / lam₂) * (1 / ∫ s in t₀..t, (ξ s) ^ (2 * p - 1)) := by
        rw [mul_one_div, le_div_iff₀ hI_pos]; exact hEt_bnd
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hEt_pos.le _)
        hEt_div (div_nonneg zero_le_one hp1.le)
      rw [← Real.rpow_mul hEt_pos.le, mul_one_div_cancel hp1.ne', Real.rpow_one,
        Real.mul_rpow (div_nonneg hB₁_pos.le hlam₂.le) (div_nonneg zero_le_one hI_pos.le)] at hrpow
      exact hrpow

/-- **Theorem 5.1 (Galerkin Passage to the Limit)** (`\label{t1s5}`, `\eqref{e5s5}`,
`main.tex:930-964`): removes the auxiliary `(P_*)` solution hypothesis from **Theorem 5.1** by
applying `unequalSpeed_decay_strong_uniform` to every finite-mode Galerkin truncation and passing
to the limit `N → ∞` via `exists_galerkin_strongSolution_approx`. -/
theorem unequalSpeed_decay_of_strongSolution {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hUnequal : P.UnequalWaveSpeeds)
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    (hl : P.l ≤ lyapunovSmallLThreshold P g)
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C > 0, ∀ t > t₀,
      energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
          (fun τ ↦ h2ToH1L P.L (w τ)) t ≤
        C * (1 / ∫ s in t₀..t, (ξ s) ^ (2 * p - 1)) ^ (1 / (2 * p - 1)) := by
  have hW := hS.toIsWeakSolution hA1.continuousOn
  obtain ⟨hgal, hconv⟩ := exists_galerkin_strongSolution_approx hA1 hW
  let Y₀ := initialModalState P (h2ToH1L P.L φ₀) (h1ValL P.L φ₁)
    (h2ToH1L P.L ψ₀) (h1ValL P.L ψ₁) (h2ToH1L P.L w₀) (h1ValL P.L w₁)
  let EN : ℕ → ℝ → ℝ := fun N t ↦
    energy P g (fun τ ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N τ))
      (fun τ ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N τ))
      (fun τ ↦ h2ToH1L P.L (galerkinW P g Y₀ N τ)) t
  let E : ℝ → ℝ := energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
    (fun τ ↦ h2ToH1L P.L (w τ))
  have hEN_lim : ∀ t ≥ 0, Tendsto (fun N ↦ EN N t) atTop (nhds (E t)) := fun t ht ↦
    ((hconv t ht).2.2.2).tendsto_at ⟨ht, le_rfl⟩
  have hE0_nn : 0 ≤ E 0 := energy_nonneg hA1 _ _ _ le_rfl
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hEN_lim 0 le_rfl) 1 zero_lt_one
  let E₀_bd : ℝ := E 0 + 1
  have hE₀_bd : 0 ≤ E₀_bd := by linarith
  have hEN0_le : ∀ N ≥ N₀, EN N 0 ≤ E₀_bd := fun N hN ↦ by
    have hd := Real.dist_eq (EN N 0) (E 0) ▸ hN₀ N hN
    linarith [(abs_lt.mp hd).2]
  obtain ⟨EStar₀_bd, hEStar₀_bd, hEStar_unif⟩ := galerkin_initial_energyStar_le hA1.continuousOn hS
  obtain ⟨C, hC, hdec⟩ :=
    unequalSpeed_decay_strong_uniform hUnequal hA1 hA2 hl ht₀ hE₀_bd hEStar₀_bd
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht₀.le.trans ht.le
  refine le_of_tendsto_of_tendsto (hEN_lim t ht0) tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN
  obtain ⟨φ_tt, ψ_tt, w_tt, φ_ttt, ψ_ttt, w_ttt, hDiffN⟩ :=
    exists_isDiffSystemSolution_galerkin hA1.continuousOn Y₀ N
  exact hdec (hgal N) hDiffN (hEN0_le N hN) (hEStar_unif N) t ht

end Papers.arxiv_2102_12590
end
