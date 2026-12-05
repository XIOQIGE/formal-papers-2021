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

public import Papers.arxiv_2102_12590.EnergyBalance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Memory Corollaries and Lower Lyapunov Multipliers (`I₁`–`I₆`, Lemmas 3.1–3.2)

This module formalizes:
1. **Lemma 2.4** (`\label{l4s2}`, `\eqref{e3s2}`, `main.tex:450-455`) and **Corollary 2.1**
   (`\label{c1s2}`, `main.tex:456-465`): fractional memory Hölder bounds along weak solutions and
   the dissipation estimate `ξ(t)(g ∘ ψ_x)(t) ≤ c (-E'(t))^{1/(2p - 1)}`.
2. **Section 3 Multiplier Definitions** (`multiplierI1`–`multiplierI6`, with `k₂` repaired in
   place of the undefined `b` in `I₆` at `main.tex:603`) and **Lemmas 3.1–3.2**
   (`\label{l1s3}`–`\label{l2s3}`, `main.tex:478-537`): `multiplierI1_deriv_le` and
   `multiplierI2_deriv_le`.
-/

public section

namespace Papers.arxiv_2102_12590

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

/-! ### 1. Lemma 2.4 (`\label{l4s2}`) and Corollary 2.1 (`\label{c1s2}`) -/

private lemma norm_h1DerivL_psi_sq_le_of_antitone {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {φ ψ w : ℝ → SpaceH1 P.L}
    (hE_anti : AntitoneOn (energy P g φ ψ w) (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    ‖h1DerivL P.L (ψ s)‖ ^ 2 ≤ (2 * energy P g φ ψ w 0) / (P.k₂ - kernelMass g) := by
  have hk₂ : 0 < P.k₂ - kernelMass g := sub_pos.mpr hA1.kernelMass_lt
  rw [le_div_iff₀ hk₂]
  have hEs : energy P g φ ψ w s ≤ energy P g φ ψ w 0 := hE_anti le_rfl hs hs
  rw [energy_def] at hEs
  have ha1 : 0 ≤ P.ρ₁ * ‖dtL2 φ s‖ ^ 2 := mul_nonneg P.hρ₁.le (sq_nonneg _)
  have ha2 : 0 ≤ P.ρ₂ * ‖dtL2 ψ s‖ ^ 2 := mul_nonneg P.hρ₂.le (sq_nonneg _)
  have ha3 : 0 ≤ P.ρ₁ * ‖dtL2 w s‖ ^ 2 := mul_nonneg P.hρ₁.le (sq_nonneg _)
  have ha5 : 0 ≤ P.k₃ * ‖h1DerivL P.L (w s) - P.l • h1ValL P.L (φ s)‖ ^ 2 :=
    mul_nonneg P.hk₃.le (sq_nonneg _)
  have ha6 : 0 ≤ P.k₁ * ‖h1DerivL P.L (φ s) + h1ValL P.L (ψ s) + P.l • h1ValL P.L (w s)‖ ^ 2 :=
    mul_nonneg P.hk₁.le (sq_nonneg _)
  have ha7 : 0 ≤ memoryConv g (fun r ↦ h1DerivL P.L (ψ r)) s :=
    memoryConv_nonneg hA1.nonneg _ hs
  have ha4 : (P.k₂ - kernelMass g) * ‖h1DerivL P.L (ψ s)‖ ^ 2 ≤
      (P.k₂ - ∫ r in (0 : ℝ)..s, g r) * ‖h1DerivL P.L (ψ s)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [integral_kernel_le_kernelMass hA1 hs]) (sq_nonneg _)
  linarith

/-- **Lemma 2.4 (Explicit Form)** (`\label{l4s2}`, `main.tex:450-455`): fractional memory Hölder
bound along a weak solution for `0 < σ < 1`. -/
theorem memoryConv_le_rpow_mul_rpow_of_weakSolution {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {p σ : ℝ} (hp : 1 ≤ p) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    {t : ℝ} (ht : 0 ≤ t) :
    memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t ≤
      (4 * ((2 * energy P g φ ψ w 0) / (P.k₂ - kernelMass g)) *
          ∫ s in (0 : ℝ)..t, (g s) ^ (1 - σ)) ^ ((p - 1) / (p + σ - 1)) *
        (memoryConv (fun s ↦ (g s) ^ p) (fun s ↦ h1DerivL P.L (ψ s)) t) ^ (σ / (p + σ - 1)) := by
  have hE_anti := antitoneOn_energy_weak hA1 hW
  have hM : 0 ≤ (2 * energy P g φ ψ w 0) / (P.k₂ - kernelMass g) :=
    div_nonneg (mul_nonneg (by positivity) (energy_nonneg hA1 φ ψ w le_rfl))
      (sub_pos.mpr hA1.kernelMass_lt).le
  exact memoryConv_le_rpow_mul_rpow_of_norm_sq_le hA1 hp hσ0 hσ1 ht hM
    ((h1DerivL P.L).continuous.comp_continuousOn (hW.cont_ψ.mono Icc_subset_Ici_self))
    fun s hs ↦ norm_h1DerivL_psi_sq_le_of_antitone hA1 hE_anti hs.1

/-- **Lemma 2.4 (`σ = 1 / 2` Specialization)** (`\eqref{e3s2}`, `main.tex:452-455`). -/
theorem memoryConv_le_rpow_mul_rpow_half_of_weakSolution {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {p : ℝ} (hp : 1 ≤ p)
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    {t : ℝ} (ht : 0 ≤ t) :
    memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t ≤
      (4 * ((2 * energy P g φ ψ w 0) / (P.k₂ - kernelMass g)) *
          ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ ((2 * p - 2) / (2 * p - 1)) *
        (memoryConv (fun s ↦ (g s) ^ p) (fun s ↦ h1DerivL P.L (ψ s)) t) ^ (1 / (2 * p - 1)) := by
  have hE_anti := antitoneOn_energy_weak hA1 hW
  have hM : 0 ≤ (2 * energy P g φ ψ w 0) / (P.k₂ - kernelMass g) :=
    div_nonneg (mul_nonneg (by positivity) (energy_nonneg hA1 φ ψ w le_rfl))
      (sub_pos.mpr hA1.kernelMass_lt).le
  exact memoryConv_le_rpow_mul_rpow_half_of_norm_sq_le hA1 hp ht hM
    ((h1DerivL P.L).continuous.comp_continuousOn (hW.cont_ψ.mono Icc_subset_Ici_self))
    fun s hs ↦ norm_h1DerivL_psi_sq_le_of_antitone hA1 hE_anti hs.1

/-- **Corollary 2.1** (`\label{c1s2}`, `main.tex:456-465`): under `(A1)` and `(A2)`,
`ξ(t) (g ∘ ψ_x)(t) ≤ c (-E'(t))^{1 / (2p - 1)}` for all `t ≥ 0`. -/
theorem xi_mul_memoryConv_le_rpow_neg_energyDeriv {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∃ c > 0, ∀ t ≥ 0,
      ξ t * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t ≤
        c * (-energyDeriv P g ψ t) ^ (1 / (2 * p - 1)) := by
  have hp1 := hA2.p_ge_one
  have hp32 := hA2.p_lt_three_halves
  have h2p1_pos : 0 < 2 * p - 1 := by linarith
  set θ₁ := (2 * p - 2) / (2 * p - 1)
  set θ₂ := 1 / (2 * p - 1)
  have hθ₁_nn : 0 ≤ θ₁ := div_nonneg (by linarith) h2p1_pos.le
  have hθ₂_pos : 0 < θ₂ := div_pos zero_lt_one h2p1_pos
  have hθ : θ₁ + θ₂ = 1 := by
    dsimp only [θ₁, θ₂]; rw [← add_div]
    exact (div_eq_one_iff_eq (ne_of_gt h2p1_pos)).mpr (by ring)
  set M := (2 * energy P g φ ψ w 0) / (P.k₂ - kernelMass g)
  have hM : 0 ≤ M := div_nonneg (mul_nonneg (by positivity) (energy_nonneg hA1 φ ψ w le_rfl))
    (sub_pos.mpr hA1.kernelMass_lt).le
  set B₀ := (g 0) ^ (3 / 2 - p) / (3 / 2 - p)
  have hB₀ : 0 ≤ B₀ := div_nonneg (Real.rpow_nonneg hA1.zero_pos.le _) (by linarith)
  set c := (4 * M + 1) ^ θ₁ * (B₀ + 1) ^ θ₁ * (2 : ℝ) ^ θ₂
  have hc_pos : 0 < c := by
    have h4M : 0 < 4 * M + 1 := by linarith
    have hB : 0 < B₀ + 1 := by linarith
    positivity
  refine ⟨c, hc_pos, fun t ht ↦ ?_⟩
  have hξt := hA2.xi_pos t ht
  have hhalf := memoryConv_le_rpow_mul_rpow_half_of_weakSolution hA1 hp1 hW ht
  let u : ℝ → SpaceL2 P.L := fun s ↦ h1DerivL P.L (ψ s)
  have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ) :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ Real.rpow_nonneg (hA1.nonneg s hs.1) _
  have hGp_nn : 0 ≤ memoryConv (fun s ↦ (g s) ^ p) u t :=
    memoryConv_nonneg (fun s hs ↦ Real.rpow_nonneg (hA1.nonneg s hs) _) u ht
  have hterm1 : ξ t * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ) ≤ B₀ + 1 := by
    rw [← intervalIntegral.integral_const_mul]
    have hmono : ∫ s in (0 : ℝ)..t, ξ t * (g s) ^ (1 / 2 : ℝ) ≤
        ∫ s in (0 : ℝ)..t, ξ s * (g s) ^ (1 - (1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on ht
        (((hA1.continuousOn.mono Icc_subset_Ici_self).rpow_const
          fun _ _ ↦ Or.inr (by norm_num)).const_mul _ |>.intervalIntegrable_of_Icc ht)
        (intervalIntegrable_xi_mul_rpow hA1 hA2 (by norm_num) le_rfl ht) fun s hs ↦ ?_
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_right (hA2.xi_antitone hs.1 ht hs.2)
        (Real.rpow_nonneg (hA1.nonneg s hs.1) _)
    have hlem := intervalIntegral_xi_mul_rpow_le hA1 hA2 (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : (1 / 2 : ℝ) < 2 - p) ht
    have hexp : 2 - (1 / 2 : ℝ) - p = 3 / 2 - p := by ring
    rw [hexp] at hlem; linarith
  have hterm2 : ξ t * memoryConv (fun s ↦ (g s) ^ p) u t ≤ 2 * (-energyDeriv P g ψ t) := by
    rw [memoryConv_def, ← intervalIntegral.integral_const_mul]
    have hu_cont : ContinuousOn (fun s ↦ ‖u t - u s‖ ^ 2) (Icc 0 t) :=
      (continuousOn_const.sub ((h1DerivL P.L).continuous.comp_continuousOn
        (hW.cont_ψ.mono Icc_subset_Ici_self))).norm.pow 2
    have hgp_int : IntervalIntegrable (fun s ↦ ξ t * ((g (t - s)) ^ p * ‖u t - u s‖ ^ 2))
        volume 0 t := by
      have hg_sub : ContinuousOn (fun s ↦ g (t - s)) (Icc 0 t) :=
        hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
          fun _ hs ↦ sub_nonneg.mpr hs.2
      exact (((hg_sub.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul hu_cont).const_mul _
        ).intervalIntegrable_of_Icc ht
    have hkd_int : IntervalIntegrable (fun s ↦ -kernelDeriv g (t - s) * ‖u t - u s‖ ^ 2)
        volume 0 t := by
      have hkd : IntervalIntegrable (fun s ↦ -kernelDeriv g (t - s)) volume 0 t := by
        have h1 : IntervalIntegrable (fun s ↦ -kernelDeriv g s) volume 0 t :=
          (hA1.intervalIntegrable_kernelDeriv le_rfl ht).neg
        simpa only [sub_self, sub_zero] using (h1.comp_sub_left t).symm
      exact (hkd.smul_continuousOn (uIcc_of_le ht ▸ hu_cont)).congr fun _ _ ↦ smul_eq_mul _ _
    have hmono : ∫ s in (0 : ℝ)..t, ξ t * ((g (t - s)) ^ p * ‖u t - u s‖ ^ 2) ≤
        ∫ s in (0 : ℝ)..t, -kernelDeriv g (t - s) * ‖u t - u s‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on ht hgp_int hkd_int fun s hs ↦ ?_
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have ha2 : ξ (t - s) * (g (t - s)) ^ p ≤ -kernelDeriv g (t - s) := by
        linarith [hA2.deriv_le (t - s) hts]
      have h1 : ξ t * (g (t - s)) ^ p ≤ -kernelDeriv g (t - s) :=
        (mul_le_mul_of_nonneg_right (hA2.xi_antitone hts ht (sub_le_self t hs.1))
          (Real.rpow_nonneg (hA1.nonneg _ hts) _)).trans ha2
      calc ξ t * ((g (t - s)) ^ p * ‖u t - u s‖ ^ 2)
          = (ξ t * (g (t - s)) ^ p) * ‖u t - u s‖ ^ 2 := by ring
        _ ≤ (-kernelDeriv g (t - s)) * ‖u t - u s‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hneg_mc : (∫ s in (0 : ℝ)..t, -kernelDeriv g (t - s) * ‖u t - u s‖ ^ 2) =
        -memoryConv (kernelDeriv g) u t := by
      rw [memoryConv_def, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hneg_mc] at hmono; rw [energyDeriv_def]
    linarith [mul_nonneg (hA1.nonneg t ht) (sq_nonneg ‖h1DerivL P.L (ψ t)‖)]
  have h1 : (4 * M * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ θ₁ * (ξ t) ^ θ₁ ≤
      (4 * M + 1) ^ θ₁ * (B₀ + 1) ^ θ₁ := by
    rw [← Real.mul_rpow (by positivity) hξt.le,
      show 4 * M * (∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) * ξ t =
        (4 * M) * (ξ t * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) by ring,
      ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul (by linarith) hterm1 (mul_nonneg hξt.le hI_nn) (by positivity)) hθ₁_nn
  have h2 : (memoryConv (fun s ↦ (g s) ^ p) u t) ^ θ₂ * (ξ t) ^ θ₂ ≤
      (2 : ℝ) ^ θ₂ * (-energyDeriv P g ψ t) ^ θ₂ := by
    rw [← Real.mul_rpow hGp_nn hξt.le, mul_comm _ (ξ t), ← Real.mul_rpow zero_le_two
      (neg_nonneg.mpr (energyDeriv_nonpos hA1 ψ ht))]
    exact Real.rpow_le_rpow (mul_nonneg hξt.le hGp_nn) hterm2 hθ₂_pos.le
  calc ξ t * memoryConv g u t
      ≤ ((ξ t) ^ θ₁ * (ξ t) ^ θ₂) *
          ((4 * M * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ θ₁ *
            (memoryConv (fun s ↦ (g s) ^ p) u t) ^ θ₂) := by
        rw [← Real.rpow_add hξt, hθ, Real.rpow_one]; exact mul_le_mul_of_nonneg_left hhalf hξt.le
    _ = ((4 * M * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ θ₁ * (ξ t) ^ θ₁) *
          ((memoryConv (fun s ↦ (g s) ^ p) u t) ^ θ₂ * (ξ t) ^ θ₂) := by ring
    _ ≤ ((4 * M + 1) ^ θ₁ * (B₀ + 1) ^ θ₁) * ((2 : ℝ) ^ θ₂ * (-energyDeriv P g ψ t) ^ θ₂) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = c * (-energyDeriv P g ψ t) ^ θ₂ := by dsimp only [c]; ring

/-! ### 2. Section 3 Multipliers (`I₁`–`I₆`) and Lemmas 3.1–3.6 (`\label{l1s3}`–`\label{l6s3}`) -/

/-- First multiplier `I₁(t) = -ρ₂ ⟪ψ_t(t), ∫_0^t g(t - s)(ψ(t) - ψ(s)) ds⟫` (`\label{l1s3}`). -/
noncomputable def multiplierI1 (P : BresseParams) (g : ℝ → ℝ)
    (ψ : ℝ → SpaceH1 P.L) (t : ℝ) : ℝ :=
  -P.ρ₂ * ⟪dtL2 ψ t,
    ∫ s in (0 : ℝ)..t, g (t - s) • (h1ValL P.L (ψ t) - h1ValL P.L (ψ s))⟫_ℝ

/-- Second multiplier `I₂(t)` (`\label{l2s3}`, `main.tex:518`). -/
noncomputable def multiplierI2 (P : BresseParams)
    (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) : ℝ :=
  -P.ρ₁ * P.k₃ *
      ⟪h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t), h1ValL P.L (primH1 P.hL (dtL2 w t))⟫_ℝ -
    P.ρ₁ * P.k₁ *
      ⟪dtL2 φ t,
        h1ValL P.L (primH1 P.hL
          (h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)))⟫_ℝ

/-- Third multiplier `I₃(t)` (`\label{l3s3}`, `main.tex:541`). -/
noncomputable def multiplierI3 (P : BresseParams)
    (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) : ℝ :=
  -P.ρ₁ *
      ⟪h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t), dtL2 w t⟫_ℝ -
    (P.k₃ * P.ρ₁ / P.k₁) *
      ⟪h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t), dtL2 φ t⟫_ℝ

/-- Fourth multiplier `I₄(t)` (`\label{l4s3}`, `main.tex:561`). -/
noncomputable def multiplierI4 (P : BresseParams)
    (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) : ℝ :=
  -(P.ρ₁ * ⟪h1ValL P.L (φ t), dtL2 φ t⟫_ℝ +
    P.ρ₂ * ⟪h1ValL P.L (ψ t), dtL2 ψ t⟫_ℝ +
    P.ρ₁ * ⟪h1ValL P.L (w t), dtL2 w t⟫_ℝ)

/-- Fifth multiplier `I₅(t) = -ρ₂ ⟪ψ_x(t), ∫_0^x ψ_t(y, t) dy⟫` (`\label{l5s3}`, `main.tex:581`). -/
noncomputable def multiplierI5 (P : BresseParams)
    (ψ : ℝ → SpaceH1 P.L) (t : ℝ) : ℝ :=
  -P.ρ₂ * ⟪h1DerivL P.L (ψ t), h1ValL P.L (primH1 P.hL (dtL2 ψ t))⟫_ℝ

/-- Sixth multiplier `I₆(t)` (`\label{l6s3}`, `main.tex:603`, with repaired `P.k₂`). -/
noncomputable def multiplierI6 (P : BresseParams) (g : ℝ → ℝ)
    (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) : ℝ :=
  P.ρ₂ * ⟪dtL2 ψ t, h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)⟫_ℝ +
    (P.k₂ * P.ρ₁ / P.k₁) * ⟪dtL2 φ t, h1DerivL P.L (ψ t)⟫_ℝ -
    (P.ρ₁ / P.k₁) * ⟪dtL2 φ t, ∫ s in (0 : ℝ)..t, g (t - s) • h1DerivL P.L (ψ s)⟫_ℝ

/-- Printed `I₆(t)` at `main.tex:603` containing the undefined parameter `b` in place of `k₂`. -/
noncomputable def printedMultiplierI6 (P : BresseParams) (b : ℝ) (g : ℝ → ℝ)
    (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) : ℝ :=
  P.ρ₂ * ⟪dtL2 ψ t, h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)⟫_ℝ +
    (b * P.ρ₁ / P.k₁) * ⟪dtL2 φ t, h1DerivL P.L (ψ t)⟫_ℝ -
    (P.ρ₁ / P.k₁) * ⟪dtL2 φ t, ∫ s in (0 : ℝ)..t, g (t - s) • h1DerivL P.L (ψ s)⟫_ℝ

lemma multiplierI1_def (P : BresseParams) (g : ℝ → ℝ) (ψ : ℝ → SpaceH1 P.L) (t : ℝ) :
    multiplierI1 P g ψ t =
      -P.ρ₂ * ⟪dtL2 ψ t,
        ∫ s in (0 : ℝ)..t, g (t - s) • (h1ValL P.L (ψ t) - h1ValL P.L (ψ s))⟫_ℝ := by rfl

lemma multiplierI2_def (P : BresseParams) (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) :
    multiplierI2 P φ ψ w t =
      -P.ρ₁ * P.k₃ *
          ⟪h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t), h1ValL P.L (primH1 P.hL (dtL2 w t))⟫_ℝ -
        P.ρ₁ * P.k₁ *
          ⟪dtL2 φ t,
            h1ValL P.L (primH1 P.hL
              (h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)))⟫_ℝ := by rfl

lemma multiplierI3_def (P : BresseParams) (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) :
    multiplierI3 P φ ψ w t =
      -P.ρ₁ *
          ⟪h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t), dtL2 w t⟫_ℝ -
        (P.k₃ * P.ρ₁ / P.k₁) *
          ⟪h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t), dtL2 φ t⟫_ℝ := by rfl

lemma multiplierI4_def (P : BresseParams) (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) :
    multiplierI4 P φ ψ w t =
      -(P.ρ₁ * ⟪h1ValL P.L (φ t), dtL2 φ t⟫_ℝ +
        P.ρ₂ * ⟪h1ValL P.L (ψ t), dtL2 ψ t⟫_ℝ +
        P.ρ₁ * ⟪h1ValL P.L (w t), dtL2 w t⟫_ℝ) := by rfl

lemma multiplierI5_def (P : BresseParams) (ψ : ℝ → SpaceH1 P.L) (t : ℝ) :
    multiplierI5 P ψ t =
      -P.ρ₂ * ⟪h1DerivL P.L (ψ t), h1ValL P.L (primH1 P.hL (dtL2 ψ t))⟫_ℝ := by rfl

lemma multiplierI6_def (P : BresseParams) (g : ℝ → ℝ) (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) :
    multiplierI6 P g φ ψ w t =
      P.ρ₂ * ⟪dtL2 ψ t, h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)⟫_ℝ +
        (P.k₂ * P.ρ₁ / P.k₁) * ⟪dtL2 φ t, h1DerivL P.L (ψ t)⟫_ℝ -
        (P.ρ₁ / P.k₁) * ⟪dtL2 φ t, ∫ s in (0 : ℝ)..t, g (t - s) • h1DerivL P.L (ψ s)⟫_ℝ := by rfl

lemma printedMultiplierI6_def (P : BresseParams) (b : ℝ) (g : ℝ → ℝ)
    (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) :
    printedMultiplierI6 P b g φ ψ w t =
      P.ρ₂ * ⟪dtL2 ψ t, h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)⟫_ℝ +
        (b * P.ρ₁ / P.k₁) * ⟪dtL2 φ t, h1DerivL P.L (ψ t)⟫_ℝ -
        (P.ρ₁ / P.k₁) * ⟪dtL2 φ t, ∫ s in (0 : ℝ)..t, g (t - s) • h1DerivL P.L (ψ s)⟫_ℝ := by rfl

/-! #### Internal Calculus, Integration-by-Parts, and Young Helpers -/

lemma young_inner_le {L : ℝ} (c : ℝ) (u v : SpaceL2 L) {a : ℝ} (ha : 0 < a) :
    c * ⟪u, v⟫_ℝ ≤ a * ‖u‖ ^ 2 + (c ^ 2 / (4 * a)) * ‖v‖ ^ 2 := by
  have habs := abs_real_inner_le_norm u v
  have h1 : c * ⟪u, v⟫_ℝ ≤ |c| * ‖u‖ * ‖v‖ := by
    calc c * ⟪u, v⟫_ℝ ≤ |c * ⟪u, v⟫_ℝ| := le_abs_self _
      _ = |c| * |⟪u, v⟫_ℝ| := abs_mul c _
      _ ≤ |c| * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left habs (abs_nonneg c)
      _ = |c| * ‖u‖ * ‖v‖ := by ring
  have hsq : 0 ≤ (2 * a * ‖u‖ - |c| * ‖v‖) ^ 2 := sq_nonneg _
  have h4a : 0 < 4 * a := by linarith
  have h2 : |c| * ‖u‖ * ‖v‖ ≤ a * ‖u‖ ^ 2 + (c ^ 2 / (4 * a)) * ‖v‖ ^ 2 := by
    rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ h4a]
    nlinarith [sq_abs c]
  linarith

lemma hasDerivWithinAt_inner_of_partial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f v v' : ℝ → E} {c d₁ t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Ici 0)) (hv : ∀ τ ≥ 0, HasDerivWithinAt v (v' τ) (Ici 0) τ)
    (hd₁ : HasDerivWithinAt (fun τ ↦ c * ⟪f τ, v t⟫_ℝ) d₁ (Ici 0) t) :
    HasDerivWithinAt (fun τ ↦ c * ⟪f τ, v τ⟫_ℝ) (d₁ + c * ⟪f t, v' t⟫_ℝ) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd₁ ⊢
  have hv_slope := hasDerivWithinAt_iff_tendsto_slope.mp (hv t ht)
  have hf_at : Tendsto f (𝓝[Ici 0 \ {t}] t) (𝓝 (f t)) := (hf t ht).mono sdiff_subset
  have hinner : Tendsto (fun τ : ℝ ↦ c * ⟪f τ, (τ - t)⁻¹ • (v τ - v t)⟫_ℝ)
      (𝓝[Ici 0 \ {t}] t) (𝓝 (c * ⟪f t, v' t⟫_ℝ)) :=
    ((continuous_inner.tendsto (f t, v' t)).comp (hf_at.prodMk_nhds hv_slope)).const_mul c
  refine (hd₁.add hinner).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ∈ Ici 0 \ {t})
  have hne : τ - t ≠ 0 := sub_ne_zero.mpr hτ.2
  simp only [slope_def_field, inner_smul_right, inner_sub_right]
  field_simp [hne]; ring

lemma hasDerivWithinAt_inner_symm_of_partial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f v v' : ℝ → E} {c d₁ t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Ici 0)) (hv : ∀ τ ≥ 0, HasDerivWithinAt v (v' τ) (Ici 0) τ)
    (hd₁ : HasDerivWithinAt (fun τ ↦ c * ⟪v t, f τ⟫_ℝ) d₁ (Ici 0) t) :
    HasDerivWithinAt (fun τ ↦ c * ⟪v τ, f τ⟫_ℝ) (d₁ + c * ⟪v' t, f t⟫_ℝ) (Ici 0) t := by
  have hd₁' : HasDerivWithinAt (fun τ ↦ c * ⟪f τ, v t⟫_ℝ) d₁ (Ici 0) t :=
    hd₁.congr (fun _ _ ↦ by rw [real_inner_comm]) (by rw [real_inner_comm])
  have h := hasDerivWithinAt_inner_of_partial ht hf hv hd₁'
  exact (h.congr (fun _ _ ↦ by rw [real_inner_comm]) (by rw [real_inner_comm])).congr_deriv
    (by rw [real_inner_comm])

private lemma continuous_piecewise_Iic_Ici {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Iic 0)) (hf₂ : ContinuousOn f₂ (Ici 0)) (h0 : f₁ 0 = f₂ 0) :
    Continuous (fun s ↦ if 0 ≤ s then f₂ s else f₁ s) := by
  have hIic : ContinuousOn (fun s ↦ if 0 ≤ s then f₂ s else f₁ s) (Iic 0) :=
    hf₁.congr fun s (hs : s ≤ 0) ↦ by
      rcases eq_or_lt_of_le hs with rfl | hlt
      · simp only [le_rfl, ↓reduceIte, h0]
      · have hn : ¬(0 : ℝ) ≤ s := not_le.mpr hlt; simp only [hn, ↓reduceIte]
  have hIci : ContinuousOn (fun s ↦ if 0 ≤ s then f₂ s else f₁ s) (Ici 0) :=
    hf₂.congr fun s (hs : 0 ≤ s) ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hs hn
  exact continuous_iff_continuousAt.mpr fun s ↦ by
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · exact (hIic s hlt.le).continuousAt (Iic_mem_nhds hlt)
    · exact continuousAt_iff_continuous_left_right.mpr ⟨hIic 0 le_rfl, hIci 0 le_rfl⟩
    · exact (hIci s hgt.le).continuousAt (Ici_mem_nhds hgt)

private lemma hasDerivAt_scalar_conv {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    {φ φ' : ℝ → ℝ} (hφ : ContinuousOn φ (Ici 0)) (hφ' : ContinuousOn φ' (Ici 0))
    (hdφ : ∀ τ ≥ 0, HasDerivWithinAt φ (φ' τ) (Ici 0) τ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g (τ - s) * φ s)
      (g t * φ 0 + ∫ s in (0 : ℝ)..t, g (t - s) * φ' s) (Ici 0) t := by
  let gE : ℝ → ℝ := fun r ↦ if 0 ≤ r then g r else g 0
  let φE : ℝ → ℝ := fun s ↦ if 0 ≤ s then φ s else φ 0 + s * φ' 0
  let φE' : ℝ → ℝ := fun s ↦ if 0 ≤ s then φ' s else φ' 0
  have hgE : Continuous gE := continuous_piecewise_Iic_Ici continuousOn_const hg rfl
  have hφE' : Continuous φE' := continuous_piecewise_Iic_Ici continuousOn_const hφ' rfl
  have hφE : Continuous φE := continuous_piecewise_Iic_Ici
    (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) hφ (by simp)
  have hdφE : ∀ s, HasDerivAt φE (φE' s) s := fun s ↦ by
    have hlin : ∀ x, HasDerivAt (fun y : ℝ ↦ φ 0 + y * φ' 0) (φ' 0) x := fun x ↦ by
      simpa using ((hasDerivAt_id x).mul_const (φ' 0)).const_add (φ 0)
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · have h0' : ¬(0 : ℝ) ≤ s := not_le.mpr hlt
      simpa [φE', h0'] using (hlin s).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x (hx : x < 0) ↦ by
          simp [φE, not_le.mpr hx])
    · have hleft : HasDerivWithinAt φE (φ' 0) (Iic 0) 0 := by
        simpa [φE'] using (hlin 0).hasDerivWithinAt.congr (fun x (hx : x ≤ 0) ↦ by
          rcases eq_or_lt_of_le hx with rfl | hlt
          · simp [φE]
          · simp [φE, not_le.mpr hlt]) (by simp [φE])
      have hright : HasDerivWithinAt φE (φ' 0) (Ici 0) 0 := by
        simpa [φE'] using (hdφ 0 le_rfl).congr
          (fun x (hx : 0 ≤ x) ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hx hn)
          (ite_eq_left_iff.mpr fun hn ↦ absurd le_rfl hn)
      have hun : ({(0 : ℝ)}ᶜ : Set ℝ) = (Iic (0 : ℝ) \ {0}) ∪ (Ici (0 : ℝ) \ {0}) := by
        ext x; simp
      have hnhds : 𝓝[({(0 : ℝ)}ᶜ : Set ℝ)] (0 : ℝ) =
          𝓝[Iic (0 : ℝ) \ {0}] (0 : ℝ) ⊔ 𝓝[Ici (0 : ℝ) \ {0}] (0 : ℝ) := by
        rw [hun, nhdsWithin_union]
      simpa [φE'] using hasDerivAt_iff_tendsto_slope.mpr
        (hnhds ▸ tendsto_sup.mpr ⟨hasDerivWithinAt_iff_tendsto_slope.mp hleft,
          hasDerivWithinAt_iff_tendsto_slope.mp hright⟩)
    · simpa [φE', hgt.le] using ((hdφ s hgt.le).hasDerivAt (Ici_mem_nhds hgt)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x (hx : 0 < x) ↦ by simp [φE, hx.le])
  have hd_param : HasDerivAt (fun b ↦ ∫ r in (0 : ℝ)..t, gE r * φE (b - r))
      (∫ r in (0 : ℝ)..t, gE r * φE' (t - r)) t := by
    let Mg : ℝ := sSup ((fun r ↦ |gE r|) '' Icc 0 t) + 1
    let Mφ : ℝ := sSup ((fun p : ℝ × ℝ ↦ |φE' (p.1 - p.2)|) ''
      (Icc (t - 1) (t + 1) ×ˢ Icc 0 t)) + 1
    have hMg : 0 ≤ Mg := by
      have h1 : 0 ≤ sSup ((fun r ↦ |gE r|) '' Icc 0 t) :=
        Real.sSup_nonneg (by rintro _ ⟨r, _, rfl⟩; exact abs_nonneg _)
      dsimp only [Mg]; positivity
    have hMφ : 0 ≤ Mφ := by
      have h2 : 0 ≤ sSup ((fun p : ℝ × ℝ ↦ |φE' (p.1 - p.2)|) ''
          (Icc (t - 1) (t + 1) ×ˢ Icc 0 t)) :=
        Real.sSup_nonneg (by rintro _ ⟨p, _, rfl⟩; exact abs_nonneg _)
      dsimp only [Mφ]; positivity
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ Mg * Mφ)
      (F := fun b r ↦ gE r * φE (b - r)) (F' := fun b r ↦ gE r * φE' (b - r))
      (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun b ↦
        (hgE.mul (hφE.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      ((hgE.mul (hφE.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 t)
      (hgE.mul (hφE'.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun r hr b hb ↦ ?_) intervalIntegrable_const
      (ae_of_all _ fun r _ b _ ↦ ?_)).2
    · rw [uIoc_of_le ht] at hr; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
      have hg_le : |gE r| ≤ Mg := by
        linarith [le_csSup ((isCompact_Icc.image hgE.abs).bddAbove)
          ⟨r, Ioc_subset_Icc_self hr, rfl⟩]
      have hbdd : BddAbove ((fun p : ℝ × ℝ ↦ |φE' (p.1 - p.2)|) ''
          (Icc (t - 1) (t + 1) ×ˢ Icc 0 t)) :=
        ((isCompact_Icc.prod isCompact_Icc).image
          (hφE'.comp (continuous_fst.sub continuous_snd)).abs).bddAbove
      have hφ_le : |φE' (b - r)| ≤ Mφ := by
        linarith [le_csSup hbdd ⟨(b, r), ⟨⟨by linarith, by linarith⟩, Ioc_subset_Icc_self hr⟩, rfl⟩]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul hg_le hφ_le (abs_nonneg _) hMg
    · have hd1 : HasDerivAt (fun x ↦ φE (x - r)) (φE' (b - r)) b := by
        simpa [Function.comp_def] using
          HasDerivAt.comp (h₂ := φE) (h := fun x ↦ x - r) b (hdφE (b - r))
            ((hasDerivAt_id b).sub_const r)
      simpa using hd1.const_mul (gE r)
  have hdI : HasDerivAt (fun τ ↦ ∫ r in (0 : ℝ)..τ, gE r * φE (τ - r))
      (gE t * φE 0 + ∫ r in (0 : ℝ)..t, gE r * φE' (t - r)) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 := hasDerivAt_iff_tendsto_slope.mp hd_param
    have hcont0 : Continuous (fun p : ℝ × ℝ ↦ gE p.2 * φE (p.1 - p.2)) :=
      (hgE.comp continuous_snd).mul (hφE.comp (continuous_fst.sub continuous_snd))
    have h2 : Tendsto (fun τ : ℝ ↦ (τ - t)⁻¹ * ∫ r in t..τ, gE r * φE (τ - r))
        (𝓝[≠] t) (𝓝 (gE t * φE 0)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
        (hcont0.continuousAt (x := (t, t))) (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun {τ} hτ hdist ↦ ?_⟩
      have hne : τ - t ≠ 0 := sub_ne_zero.mpr hτ
      have hconst : (τ - t)⁻¹ * ∫ _ in t..τ, gE t * φE 0 = gE t * φE 0 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hne]
      have hsub_int : (∫ r in t..τ, gE r * φE (τ - r)) - ∫ _ in t..τ, gE t * φE 0 =
          ∫ r in t..τ, (gE r * φE (τ - r) - gE t * φE 0) :=
        (intervalIntegral.integral_sub
          ((hgE.mul (hφE.comp (continuous_const.sub continuous_id))).intervalIntegrable t τ)
          intervalIntegrable_const).symm
      rw [Real.dist_eq, ← hconst, ← mul_sub, hsub_int, abs_mul, abs_inv]
      have hnorm_le : ‖∫ r in t..τ, (gE r * φE (τ - r) - gE t * φE 0)‖ ≤ (ε / 2) * |τ - t| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun r hr ↦ ?_
        have hs_mem := uIoc_subset_uIcc hr
        have hrt : |r - t| ≤ |τ - t| := by
          rcases le_total t τ with hle | hge
          · rw [uIcc_of_le hle] at hs_mem
            rw [abs_of_nonneg (sub_nonneg.mpr hs_mem.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hs_mem.2]
          · rw [uIcc_of_ge hge] at hs_mem
            rw [abs_of_nonpos (sub_nonpos.mpr hs_mem.2), abs_of_nonpos (sub_nonpos.mpr hge)]
            linarith [hs_mem.1]
        have hb := (hball (x := (τ, r)) (by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
          rw [Real.dist_eq] at hdist
          exact ⟨hdist, lt_of_le_of_lt hrt hdist⟩)).le
        simpa only [Real.norm_eq_abs, Real.dist_eq, sub_self] using hb
      calc |τ - t|⁻¹ * |∫ r in t..τ, (gE r * φE (τ - r) - gE t * φE 0)|
          ≤ |τ - t|⁻¹ * ((ε / 2) * |τ - t|) := mul_le_mul_of_nonneg_left hnorm_le (by positivity)
        _ = ε / 2 := by field_simp [abs_ne_zero.mpr hne]
        _ < ε := half_lt_self hε
    refine (h2.add h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ t)
    have hne : τ - t ≠ 0 := sub_ne_zero.mpr hτ
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (f := fun r ↦ gE r * φE (τ - r))
      ((hgE.mul (hφE.comp ((continuous_const (y := τ)).sub continuous_id))).intervalIntegrable
        (μ := volume) 0 t)
      ((hgE.mul (hφE.comp ((continuous_const (y := τ)).sub continuous_id))).intervalIntegrable
        (μ := volume) t τ)
    simp only [slope_def_field]; rw [← hadj]; field_simp [hne]; ring
  have hcongr : ∀ τ ≥ 0, (∫ s in (0 : ℝ)..τ, g (τ - s) * φ s) =
      ∫ r in (0 : ℝ)..τ, gE r * φE (τ - r) := fun τ hτ ↦ by
    have hsub := intervalIntegral.integral_comp_sub_left (fun r ↦ gE r * φE (τ - r)) τ
      (a := 0) (b := τ)
    rw [sub_self, sub_zero] at hsub; rw [← hsub]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hτ] at hs; simp [gE, φE, sub_nonneg.mpr hs.2, hs.1]
  refine (hdI.hasDerivWithinAt.congr hcongr (hcongr t ht)).congr_deriv ?_
  simp only [gE, φE, ht, le_rfl, ↓reduceIte]; congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun r ↦ φE' (t - r) * gE r) t (a := 0) (b := t)
  simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
  have heq1 : (∫ r in (0 : ℝ)..t, gE r * φE' (t - r)) = ∫ r in (0 : ℝ)..t, φE' (t - r) * gE r :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [heq1, ← hsub]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs; simp [gE, φE', sub_nonneg.mpr hs.2, hs.1, mul_comm]

lemma inner_eq_neg_inner_primL2_of_mem_meanZeroL2 {L : ℝ} (hL : 0 < L)
    (u : SpaceL2 L) {v : SpaceL2 L} (hv : v ∈ MeanZeroL2 L) :
    ⟪u, primL2 hL v⟫_ℝ = -⟪primL2 hL u, v⟫_ℝ := by
  have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 hL
    (primH1 hL u) (primH1_mem_dirichletH1 hL hv)
  simpa only [h1DerivL_primH1, h1ValL_primH1] using h

lemma primL2_h1DerivL_eq_of_mem_dirichletH1 {L : ℝ} (hL : 0 < L)
    {u : SpaceH1 L} (hu : u ∈ DirichletH1 L) :
    primL2 hL (h1DerivL L u) = h1ValL L u := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  have hae := TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule
    (mem_dirichletH1_iff.mp hu)
  apply Lp.ext
  filter_upwards [primL2_coeFn_ae hL (h1DerivL L u), hae] with x hx1 hx2
  rw [hx1, h1ValL_apply, hx2, h1DerivL_apply]

lemma inner_primL2_h1DerivL_eq_of_mem_meanZeroL2 {L : ℝ} (hL : 0 < L)
    (u : SpaceH1 L) {v : SpaceL2 L} (hv : v ∈ MeanZeroL2 L) :
    ⟪primL2 hL (h1DerivL L u), v⟫_ℝ = ⟪h1ValL L u, v⟫_ℝ := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  let c0 : ℝ := TauCeti.W1p.intervalRepresentativeL hL u ⟨0, left_mem_Icc.mpr hL.le⟩
  have hmem1 : MemLp (fun _ : ℝ ↦ c0) 2 (volume.restrict (Ioo (0 : ℝ) L)) := memLp_const c0
  let cL2 : SpaceL2 L := hmem1.toLp (fun _ ↦ c0)
  have hdiff : primL2 hL (h1DerivL L u) = h1ValL L u - cL2 := by
    apply Lp.ext
    filter_upwards [primL2_coeFn_ae hL (h1DerivL L u),
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u,
      Lp.coeFn_sub (h1ValL L u) cL2, hmem1.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxsub hxc hxI
    rw [hx1, hxsub, Pi.sub_apply, h1ValL_apply, hx2, hxc, h1DerivL_apply,
      projIcc_of_mem hL.le (Ioo_subset_Icc_self hxI)]
    exact TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hL u
      ⟨0, left_mem_Icc.mpr hL.le⟩ ⟨x, Ioo_subset_Icc_self hxI⟩
  have horth : ⟪cL2, v⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae : (fun x ↦ inner ℝ ((cL2 : ℝ → ℝ) x) ((v : ℝ → ℝ) x)) =ᵐ[volume.restrict (Ioo 0 L)]
        fun x ↦ c0 * (v : ℝ → ℝ) x := by
      filter_upwards [hmem1.coeFn_toLp] with x hxc
      rw [hxc, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    rw [integral_congr_ae hae, integral_const_mul, mem_meanZeroL2_iff.mp hv, mul_zero]
  rw [hdiff, inner_sub_left, horth, sub_zero]

private lemma h1DerivL_mem_meanZeroL2_of_dirichlet {L : ℝ} (hL : 0 < L)
    {u : SpaceH1 L} (hu : u ∈ DirichletH1 L) :
    h1DerivL L u ∈ MeanZeroL2 L := by
  rw [mem_meanZeroL2_iff, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hL.le, ← spatialMeanLinear_eq_intervalIntegral hL.le,
    ← intervalTraceL_primH1_snd hL (h1DerivL L u)]
  have htr := (mem_dirichletH1_iff_trace hL u).mp hu
  have heq : primH1 hL (h1DerivL L u) = u :=
    TauCeti.W1p.ext_value (by rw [← h1ValL_apply, ← h1ValL_apply, h1ValL_primH1,
      primL2_h1DerivL_eq_of_mem_dirichletH1 hL hu])
  rw [heq, htr]; rfl

lemma exists_meanZeroH1_shift_primH1 {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) :
    ∃ z : SpaceH1 L, z ∈ MeanZeroH1 L ∧
      (∀ v ∈ MeanZeroL2 L, ⟪h1ValL L z, v⟫_ℝ = ⟪primL2 hL f, v⟫_ℝ) ∧
      h1DerivL L z = f := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  have hmem1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    memLp_const (1 : ℝ)
  let oneL2 : SpaceL2 L := hmem1.toLp (fun _ ↦ (1 : ℝ))
  have hw0 : TauCeti.HasWeakFDerivOn volume (intervalOpens L) oneL2
      (fun x ↦ innerSL ℝ ((0 : SpaceL2 L) x)) := by
    have h0 := (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
      (Ω := intervalOpens L) (contDiffOn_const (c := (1 : ℝ)))).congr_ae hmem1.coeFn_toLp.symm
    have hzero : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Ioo 0 L)]
        ((0 : SpaceL2 L) : ℝ → ℝ) :=
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L))).symm
    exact h0.congr_ae_deriv (hzero.mono fun x hx ↦ by
      simp only; rw [← hx]; simp)
  let oneH1 : SpaceH1 L := TauCeti.W1p.mk oneL2 0 hw0
  have hone_val : h1ValL L oneH1 = oneL2 := by
    rw [h1ValL_apply, TauCeti.W1p.value_mk]
  have hone_mean : spatialMeanLinear L oneL2 = L := by
    rw [spatialMeanLinear_apply, integral_congr_ae hmem1.coeFn_toLp, setIntegral_const,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le, smul_eq_mul, mul_one]
  let α : ℝ := spatialMeanLinear L (primL2 hL f) / L
  refine ⟨primH1 hL f - α • oneH1, ?_, ?_, ?_⟩
  · rw [mem_meanZeroH1_iff, mem_meanZeroL2_iff, ← spatialMeanLinear_apply,
      map_sub (h1ValL L), map_smul (h1ValL L), LinearMap.map_sub, LinearMap.map_smul,
      h1ValL_primH1, hone_val, hone_mean, smul_eq_mul]
    dsimp only [α]; field_simp [ne_of_gt hL]; ring
  · intro v hv
    have horth : ⟪oneL2, v⟫_ℝ = 0 := by
      rw [L2.inner_def]
      have hae : (fun x ↦ inner ℝ ((oneL2 : ℝ → ℝ) x) ((v : ℝ → ℝ) x)) =ᵐ[volume.restrict (Ioo 0 L)]
          fun x ↦ (v : ℝ → ℝ) x := by
        filter_upwards [hmem1.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_one]
      rw [integral_congr_ae hae, mem_meanZeroL2_iff.mp hv]
    rw [map_sub, map_smul, inner_sub_left, inner_smul_left, RCLike.conj_to_real, h1ValL_primH1,
      hone_val, horth, mul_zero, sub_zero]
  · rw [map_sub, map_smul, h1DerivL_primH1, h1DerivL_apply, TauCeti.W1p.gradient_mk, smul_zero,
      sub_zero]

lemma hasDerivWithinAt_inner_conv {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (f : SpaceL2 P.L) {u u' : ℝ → SpaceL2 P.L}
    (hu : ContinuousOn u (Ici 0)) (hu' : ContinuousOn u' (Ici 0))
    (hdu : ∀ τ ≥ 0, HasDerivWithinAt u (u' τ) (Ici 0) τ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ⟪f, ∫ s in (0 : ℝ)..τ, g (τ - s) • u s⟫_ℝ)
      (g t * ⟪f, u t⟫_ℝ -
        ⟪f, ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) • (u t - u s)⟫_ℝ) (Ici 0) t := by
  have hd0 := hasDerivAt_scalar_conv hA1.continuousOn
    ((innerSL ℝ f).continuous.comp_continuousOn hu)
    ((innerSL ℝ f).continuous.comp_continuousOn hu')
    (fun τ hτ ↦ (innerSL ℝ f).hasFDerivAt.comp_hasDerivWithinAt τ (hdu τ hτ)) ht
  have hcongr : ∀ τ ≥ 0, ⟪f, ∫ s in (0 : ℝ)..τ, g (τ - s) • u s⟫_ℝ =
      ∫ s in (0 : ℝ)..τ, g (τ - s) * ⟪f, u s⟫_ℝ := fun τ hτ ↦ by
    have hcont : ContinuousOn (fun s ↦ g (τ - s) • u s) (Icc 0 τ) :=
      (hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 τ) ↦ sub_nonneg.mpr hs.2).smul (hu.mono Icc_subset_Ici_self)
    have hclm := (innerSL ℝ f).intervalIntegral_comp_comm
      (hcont.intervalIntegrable_of_Icc (μ := volume) hτ)
    rw [← innerSL_apply_apply ℝ f, ← hclm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [innerSL_apply_apply]
  refine (hd0.congr (fun τ hτ ↦ hcongr τ hτ) (hcongr t ht)).congr_deriv ?_
  rcases eq_or_lt_of_le ht with rfl | _
  · simp
  · let V : ℝ → ℝ := fun s ↦ ⟪f, u t - u s⟫_ℝ
    let V' : ℝ → ℝ := fun s ↦ -⟪f, u' s⟫_ℝ
    have hg_cont : ContinuousOn (fun s ↦ g (t - s)) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2
    have hV_cont : ContinuousOn V (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact (innerSL ℝ f).continuous.comp_continuousOn
        (continuousOn_const.sub (hu.mono Icc_subset_Ici_self))
    have hdg : ∀ s ∈ Ioo (min 0 t) (max 0 t),
        HasDerivAt (fun r ↦ g (t - r)) (-kernelDeriv g (t - s)) s := by
      rw [min_eq_left ht, max_eq_right ht]; intro s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [kernelDeriv_eq_deriv_of_pos g hts]
      have hd_g : HasDerivAt (fun r ↦ g (t - r)) (deriv g (t - s) * (-1)) s :=
        (hA1.differentiableAt_of_pos hts).hasDerivAt.comp s ((hasDerivAt_id s).const_sub t)
      simpa only [mul_neg_one] using hd_g
    have hdV : ∀ s ∈ Ioo (min 0 t) (max 0 t), HasDerivAt V (V' s) s := by
      rw [min_eq_left ht, max_eq_right ht]; intro s hs
      have h1 : HasDerivAt (fun r ↦ ⟪f, u r⟫_ℝ) ⟪f, u' s⟫_ℝ s :=
        ((innerSL ℝ f).hasFDerivAt.comp_hasDerivWithinAt s (hdu s hs.1.le)).hasDerivAt
          (Ici_mem_nhds hs.1)
      simpa [V, V', inner_sub_right] using h1.const_sub ⟪f, u t⟫_ℝ
    have hg'_int : IntervalIntegrable (fun s ↦ -kernelDeriv g (t - s)) volume 0 t := by
      have h1 : IntervalIntegrable (fun s ↦ -kernelDeriv g s) volume 0 t :=
        (hA1.intervalIntegrable_kernelDeriv le_rfl ht).neg
      simpa only [sub_self, sub_zero] using (h1.comp_sub_left t).symm
    have hV'_int : IntervalIntegrable V' volume 0 t :=
      (((innerSL ℝ f).continuous.comp_continuousOn (hu'.mono Icc_subset_Ici_self)).neg
        ).intervalIntegrable_of_Icc ht
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hg_cont hV_cont hdg hdV hg'_int hV'_int
    have hVt : V t = 0 := by simp [V]
    have hV0 : V 0 = ⟪f, u t⟫_ℝ - ⟪f, u 0⟫_ℝ := by simp [V, inner_sub_right]
    rw [hVt, hV0, mul_zero, zero_sub] at hibp
    have hl : (∫ s in (0 : ℝ)..t, g (t - s) * V' s) =
        -(∫ s in (0 : ℝ)..t, g (t - s) * ⟪f, u' s⟫_ℝ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun _ _ ↦ by dsimp [V']; ring
    have hr : (∫ s in (0 : ℝ)..t, (-kernelDeriv g (t - s)) * V s) =
        -⟪f, ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) • (u t - u s)⟫_ℝ := by
      have hkd : IntervalIntegrable (fun s ↦ kernelDeriv g (t - s)) volume 0 t := by
        simpa only [sub_self, sub_zero] using
          ((hA1.intervalIntegrable_kernelDeriv le_rfl ht).comp_sub_left t).symm
      have hdiff_cont : ContinuousOn (fun s ↦ u t - u s) (uIcc 0 t) := by
        rw [uIcc_of_le ht]
        exact (continuousOn_const (c := u t)).sub (hu.mono Icc_subset_Ici_self)
      have hclm := (innerSL ℝ f).intervalIntegral_comp_comm (hkd.smul_continuousOn hdiff_cont)
      rw [← innerSL_apply_apply ℝ f, ← hclm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun _ _ ↦ by simp [V, innerSL_apply_apply]
    rw [hl, hr] at hibp
    simp only [Function.comp_apply, innerSL_apply_apply, sub_zero] at *; linarith

private lemma hasDerivWithinAt_inner_memory_diff {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (f : SpaceL2 P.L) {u u' : ℝ → SpaceL2 P.L}
    (hu : ContinuousOn u (Ici 0)) (hu' : ContinuousOn u' (Ici 0))
    (hdu : ∀ τ ≥ 0, HasDerivWithinAt u (u' τ) (Ici 0) τ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ⟪f, ∫ s in (0 : ℝ)..τ, g (τ - s) • (u τ - u s)⟫_ℝ)
      ((∫ s in (0 : ℝ)..t, g s) * ⟪f, u' t⟫_ℝ +
        ⟪f, ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) • (u t - u s)⟫_ℝ) (Ici 0) t := by
  have hd_one := hasDerivAt_scalar_conv hA1.continuousOn (continuousOn_const (c := (1 : ℝ)))
    (continuousOn_const (c := (0 : ℝ))) (fun r _ ↦ hasDerivWithinAt_const r (Ici 0) (1 : ℝ)) ht
  have hd_intG : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (g t) (Ici 0) t := by
    refine (hd_one.congr (fun x _ ↦ by simp) (by simp)).congr_deriv (by simp)
  have hd_u : HasDerivWithinAt (fun τ ↦ ⟪f, u τ⟫_ℝ) ⟪f, u' t⟫_ℝ (Ici 0) t :=
    (innerSL ℝ f).hasFDerivAt.comp_hasDerivWithinAt t (hdu t ht)
  have hd_conv := hasDerivWithinAt_inner_conv hA1 f hu hu' hdu ht
  have hd_sub := (hd_intG.mul hd_u).sub hd_conv
  have hcongr : ∀ τ ≥ 0, ⟪f, ∫ s in (0 : ℝ)..τ, g (τ - s) • (u τ - u s)⟫_ℝ =
      (∫ s in (0 : ℝ)..τ, g s) * ⟪f, u τ⟫_ℝ -
        ⟪f, ∫ s in (0 : ℝ)..τ, g (τ - s) • u s⟫_ℝ := fun τ hτ ↦ by
    have hGt_u : IntervalIntegrable (fun s ↦ g (τ - s) • u τ) volume 0 τ :=
      ((hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 τ) ↦ sub_nonneg.mpr hs.2).smul
        continuousOn_const).intervalIntegrable_of_Icc hτ
    have hcont : ContinuousOn (fun s ↦ g (τ - s) • u s) (Icc 0 τ) :=
      (hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 τ) ↦ sub_nonneg.mpr hs.2).smul (hu.mono Icc_subset_Ici_self)
    have hsub_fn : (fun s ↦ g (τ - s) • (u τ - u s)) =
        fun s ↦ g (τ - s) • u τ - g (τ - s) • u s := funext fun _ ↦ smul_sub _ _ _
    have hsub_g := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := τ) g τ
    simp only [sub_self, sub_zero] at hsub_g
    rw [hsub_fn, intervalIntegral.integral_sub hGt_u
        (hcont.intervalIntegrable_of_Icc (μ := volume) hτ),
      intervalIntegral.integral_smul_const, hsub_g, inner_sub_right, inner_smul_right]
  exact (hd_sub.congr (fun τ hτ ↦ hcongr τ hτ) (hcongr t ht)).congr_deriv (by ring)

lemma memory_h1DerivL_norm_sq_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {ψ : ℝ → SpaceH1 P.L}
    (hψ_cont : ContinuousOn ψ (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in (0 : ℝ)..t, g (t - s) • (h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s))‖ ^ 2 ≤
      kernelMass g * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t :=
  (norm_intervalIntegral_memory_sq_le ht (fun s hs ↦ hA1.nonneg s hs.1)
    (hA1.intervalIntegrable_Icc le_rfl ht)
    ((h1DerivL P.L).continuous.comp_continuousOn (hψ_cont.mono Icc_subset_Ici_self))).trans
    (mul_le_mul_of_nonneg_right (integral_kernel_le_kernelMass hA1 ht)
      (memoryConv_nonneg hA1.nonneg _ ht))

lemma memory_kernelDeriv_h1DerivL_norm_sq_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {ψ : ℝ → SpaceH1 P.L}
    (hψ_cont : ContinuousOn ψ (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) • (h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s))‖ ^ 2 ≤
      g 0 * (-memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ s)) t) := by
  let Kneg : ℝ → ℝ := fun r ↦ -kernelDeriv g r
  have hneg :
      (∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) • (h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s))) =
      -(∫ s in (0 : ℝ)..t, Kneg (t - s) • (h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun _ _ ↦ by simp [Kneg, neg_smul]
  rw [hneg, norm_neg]
  have h0 := norm_intervalIntegral_memory_sq_le ht
    (fun s hs ↦ neg_nonneg.mpr (hA1.kernelDeriv_nonpos hs.1))
    (hA1.intervalIntegrable_kernelDeriv le_rfl ht).neg
    ((h1DerivL P.L).continuous.comp_continuousOn (hψ_cont.mono Icc_subset_Ici_self))
  dsimp only [Function.comp_apply] at h0
  have hftc : ∫ s in (0 : ℝ)..t, Kneg s ≤ g 0 := by
    have h1 : ∫ s in (0 : ℝ)..t, Kneg s = -(∫ s in (0 : ℝ)..t, kernelDeriv g s) :=
      intervalIntegral.integral_neg
    rw [h1, hA1.integral_kernelDeriv_eq_sub le_rfl ht]; linarith [hA1.nonneg t ht]
  have hmc_eq : memoryConv Kneg (⇑(h1DerivL P.L) ∘ ψ) t =
      -memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ s)) t := by
    rw [memoryConv_def, memoryConv_def, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun _ _ ↦ by simp [Kneg]
  rw [hmc_eq] at h0
  dsimp only [Kneg] at hftc
  have hmc_nn : 0 ≤ -memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ s)) t :=
    hmc_eq ▸ memoryConv_nonneg (fun s hs ↦ neg_nonneg.mpr (hA1.kernelDeriv_nonpos hs))
      (⇑(h1DerivL P.L) ∘ ψ) ht
  exact h0.trans (mul_le_mul_of_nonneg_right hftc hmc_nn)

lemma hasDerivWithinAt_const_inner {L : ℝ} (c : ℝ) {u u' v v' : ℝ → SpaceL2 L}
    (hu : ContinuousOn u (Ici 0))
    (hdu : ∀ τ ≥ 0, HasDerivWithinAt u (u' τ) (Ici 0) τ)
    (hdv : ∀ τ ≥ 0, HasDerivWithinAt v (v' τ) (Ici 0) τ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ c * ⟪u τ, v τ⟫_ℝ)
      (c * (⟪u' t, v t⟫_ℝ + ⟪u t, v' t⟫_ℝ)) (Ici 0) t := by
  have hd0 : HasDerivWithinAt (fun τ ↦ ⟪u τ, v t⟫_ℝ) ⟪u' t, v t⟫_ℝ (Ici 0) t := by
    have h := (innerSL ℝ (v t)).hasFDerivAt.comp_hasDerivWithinAt t (hdu t ht)
    refine (h.congr (fun _ _ ↦ by rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm])
      (by rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm])).congr_deriv ?_
    rw [innerSL_apply_apply, real_inner_comm]
  exact (hasDerivWithinAt_inner_of_partial ht hu hdv (hd0.const_mul c)).congr_deriv (by ring)

lemma hasDerivWithinAt_inner_of_weak_partial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f v : ℝ → E} {c d₁ d₂ t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Ici 0))
    (hd₁ : HasDerivWithinAt (fun τ ↦ c * ⟪f τ, v t⟫_ℝ) d₁ (Ici 0) t)
    (hd₂ : HasDerivWithinAt (fun τ ↦ ⟪f t, v τ⟫_ℝ) d₂ (Ici 0) t)
    (hbound : ∃ C, ∀ᶠ τ in 𝓝[Ici 0 \ {t}] t, ‖(τ - t)⁻¹ • (v τ - v t)‖ ≤ C) :
    HasDerivWithinAt (fun τ ↦ c * ⟪f τ, v τ⟫_ℝ) (d₁ + c * d₂) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd₁ hd₂ ⊢
  obtain ⟨C, hC⟩ := hbound
  have hd₂' : Tendsto (fun τ : ℝ ↦ c * ⟪f t, (τ - t)⁻¹ • (v τ - v t)⟫_ℝ)
      (𝓝[Ici 0 \ {t}] t) (𝓝 (c * d₂)) :=
    (hd₂.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun τ _ ↦ by
      simp only [slope_def_field, inner_smul_right, inner_sub_right]; ring)).const_mul c
  have hrem : Tendsto (fun τ : ℝ ↦ c * ⟪f τ - f t, (τ - t)⁻¹ • (v τ - v t)⟫_ℝ)
      (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm0 : Tendsto (fun τ : ℝ ↦ |c| * ‖f τ - f t‖ * max C 0) (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
      have hf0 : Tendsto (fun τ ↦ ‖f τ - f t‖) (𝓝[Ici 0 \ {t}] t) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp
          (sub_self (f t) ▸ ((hf t ht).mono sdiff_subset).sub_const _)
      simpa using (hf0.const_mul |c|).mul_const (max C 0)
    refine squeeze_zero_norm' ?_ hnorm0
    filter_upwards [hC] with τ hτ
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg c) (norm_nonneg _)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    exact (abs_real_inner_le_norm (f τ - f t) ((τ - t)⁻¹ • (v τ - v t))).trans
      (mul_le_mul_of_nonneg_left (hτ.trans (le_max_left C 0)) (norm_nonneg _))
  rw [show d₁ + c * d₂ = d₁ + (c * d₂ + 0) by ring]
  refine (hd₁.add (hd₂'.add hrem)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ∈ Ici 0 \ {t})
  have hne : τ - t ≠ 0 := sub_ne_zero.mpr hτ.2
  simp only [slope_def_field, inner_smul_right, inner_sub_left, inner_sub_right]
  field_simp [hne]; ring

lemma intervalIntegral_kernel_sub_eq {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {u : ℝ → SpaceL2 P.L}
    (hu : ContinuousOn u (Ici 0)) {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r, g (r - s) • (u r - u s)) =
      (∫ s in (0 : ℝ)..r, g s) • u r - ∫ s in (0 : ℝ)..r, g s • u (r - s) := by
  have h1 : IntervalIntegrable (fun s ↦ g (r - s) • u r) volume 0 r :=
    ((hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
      fun _ (hs : _ ∈ Icc 0 r) ↦ sub_nonneg.mpr hs.2).smul
      continuousOn_const).intervalIntegrable_of_Icc hr
  have h2 : ContinuousOn (fun s ↦ g (r - s) • u s) (Icc 0 r) :=
    (hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
      fun _ (hs : _ ∈ Icc 0 r) ↦ sub_nonneg.mpr hs.2).smul (hu.mono Icc_subset_Ici_self)
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := r) g r
  have hsub_u := intervalIntegral.integral_comp_sub_left (fun s ↦ g s • u (r - s)) r
    (a := (0 : ℝ)) (b := r)
  simp only [sub_self, sub_zero, sub_sub_cancel] at hsub hsub_u
  rw [show (fun s ↦ g (r - s) • (u r - u s)) = fun s ↦ g (r - s) • u r - g (r - s) • u s from
      funext fun _ ↦ smul_sub _ _ _,
    intervalIntegral.integral_sub h1 (h2.intervalIntegrable_of_Icc (μ := volume) hr),
    intervalIntegral.integral_smul_const, hsub, ← hsub_u]

private lemma exists_lip_bound_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u u' : ℝ → E} (hu : ContinuousOn u (Ici 0)) (hu' : ContinuousOn u' (Ici 0))
    (hdu : ∀ τ ≥ 0, HasDerivWithinAt u (u' τ) (Ici 0) τ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Mu Mu' : ℝ, 0 ≤ Mu ∧ 0 ≤ Mu' ∧
      (∀ s ∈ Icc 0 (t + 1), ‖u s‖ ≤ Mu) ∧
      (∀ a ∈ Icc 0 (t + 1), ∀ b ∈ Icc 0 (t + 1), ‖u a - u b‖ ≤ Mu' * |a - b|) := by
  let Mu : ℝ := sSup ((fun s ↦ ‖u s‖) '' Icc 0 (t + 1)) + 1
  let Mu' : ℝ := sSup ((fun s ↦ ‖u' s‖) '' Icc 0 (t + 1)) + 1
  have hMu : ∀ s ∈ Icc 0 (t + 1), ‖u s‖ ≤ Mu := fun s hs ↦ by
    linarith [le_csSup (isCompact_Icc.image_of_continuousOn
      (hu.mono Icc_subset_Ici_self).norm).bddAbove ⟨s, hs, rfl⟩]
  have hMu' : ∀ s ∈ Icc 0 (t + 1), ‖u' s‖ ≤ Mu' := fun s hs ↦ by
    linarith [le_csSup (isCompact_Icc.image_of_continuousOn
      (hu'.mono Icc_subset_Ici_self).norm).bddAbove ⟨s, hs, rfl⟩]
  refine ⟨Mu, Mu', le_trans (norm_nonneg (u 0)) (hMu 0 ⟨le_rfl, by linarith⟩),
    le_trans (norm_nonneg (u' 0)) (hMu' 0 ⟨le_rfl, by linarith⟩), hMu, fun a ha b hb ↦ ?_⟩
  have h1 := (convex_Icc (0 : ℝ) (t + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (hx : x ∈ Icc 0 (t + 1)) ↦ (hdu x hx.1).mono Icc_subset_Ici_self) hMu' hb ha
  simpa only [Real.norm_eq_abs, mul_comm] using h1

lemma norm_slope_conv_eventually_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {u u' : ℝ → SpaceL2 P.L}
    (hu : ContinuousOn u (Ici 0)) (hu' : ContinuousOn u' (Ici 0))
    (hdu : ∀ τ ≥ 0, HasDerivWithinAt u (u' τ) (Ici 0) τ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C, ∀ᶠ τ in 𝓝[Ici 0 \ {t}] t,
      ‖(τ - t)⁻¹ • ((∫ s in (0 : ℝ)..τ, g (τ - s) • u s) -
        (∫ s in (0 : ℝ)..t, g (t - s) • u s))‖ ≤ C := by
  obtain ⟨Mu, Mu', hMu_nn, hMu'_nn, hMu, hlip⟩ := exists_lip_bound_Icc hu hu' hdu ht
  refine ⟨g 0 * Mu + kernelMass g * Mu', ?_⟩
  have hnhds : Iio (t + 1) ∈ 𝓝[Ici 0 \ {t}] t :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hnhds] with τ (hτ : τ ∈ Ici 0 \ {t}) (hτ1 : τ < t + 1)
  have hτ0 : 0 ≤ τ := hτ.1
  have hne : τ - t ≠ 0 := sub_ne_zero.mpr hτ.2
  have hsub_eq : ∀ r ≥ 0, (∫ s in (0 : ℝ)..r, g (r - s) • u s) =
      ∫ s in (0 : ℝ)..r, g s • u (r - s) := fun r hr ↦ by
    have h := intervalIntegral.integral_comp_sub_left (fun s ↦ g s • u (r - s)) r
      (a := (0 : ℝ)) (b := r)
    simpa only [sub_self, sub_zero, sub_sub_cancel] using h
  rw [hsub_eq τ hτ0, hsub_eq t ht, norm_smul, Real.norm_eq_abs, abs_inv]
  have hint : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ g s • u (r - s)) volume 0 r := fun r hr ↦
    ((hA1.continuousOn.mono Icc_subset_Ici_self).smul
      (hu.comp ((continuous_const (y := r)).sub continuous_id).continuousOn
        fun _ (hs : _ ∈ Icc 0 r) ↦ sub_nonneg.mpr hs.2)).intervalIntegrable_of_Icc (μ := volume) hr
  have hdiff_norm : ‖(∫ s in (0 : ℝ)..τ, g s • u (τ - s)) -
      (∫ s in (0 : ℝ)..t, g s • u (t - s))‖ ≤ (g 0 * Mu + kernelMass g * Mu') * |τ - t| := by
    rcases le_total t τ with hle | hge
    · have hint_t0 : IntervalIntegrable (fun s ↦ g s • u (τ - s)) volume 0 t :=
        ((hA1.continuousOn.mono Icc_subset_Ici_self).smul
          (hu.comp ((continuous_const (y := τ)).sub continuous_id).continuousOn
            fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr (hs.2.trans hle))).intervalIntegrable_of_Icc
          (μ := volume) ht
      have hint_tτ : IntervalIntegrable (fun s ↦ g s • u (τ - s)) volume t τ :=
        ((hA1.continuousOn.mono fun _ (hx : _ ∈ Icc t τ) ↦ ht.trans hx.1).smul
          (hu.comp ((continuous_const (y := τ)).sub continuous_id).continuousOn
            fun _ (hs : _ ∈ Icc t τ) ↦ sub_nonneg.mpr hs.2)).intervalIntegrable_of_Icc
          (μ := volume) hle
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_t0 hint_tτ,
        add_sub_right_comm, ← intervalIntegral.integral_sub hint_t0 (hint t ht)]
      have ha : ‖∫ s in t..τ, g s • u (τ - s)‖ ≤ g 0 * Mu * |τ - t| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (C := g 0 * Mu) fun s hs ↦ ?_
        rw [uIoc_of_le hle] at hs
        have hs0 : 0 ≤ s := ht.trans hs.1.le
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hA1.nonneg s hs0)]
        exact mul_le_mul (hA1.antitone le_rfl hs0 hs0)
          (hMu (τ - s) ⟨sub_nonneg.mpr hs.2, by linarith⟩) (norm_nonneg _) (hA1.nonneg 0 le_rfl)
      have hb : ‖∫ s in (0 : ℝ)..t, (g s • u (τ - s) - g s • u (t - s))‖ ≤
          kernelMass g * Mu' * |τ - t| := by
        refine (intervalIntegral.norm_integral_le_of_norm_le ht
          (Filter.Eventually.of_forall fun s (hs : s ∈ Ioc 0 t) ↦ ?_)
          ((hA1.intervalIntegrable_Icc le_rfl ht).const_mul (Mu' * |τ - t|))).trans ?_
        · rw [← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (hA1.nonneg s hs.1.le), mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (hA1.nonneg s hs.1.le)
          simpa only [sub_sub_sub_cancel_right] using
            hlip (τ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
              (t - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
        · rw [intervalIntegral.integral_const_mul]
          calc Mu' * |τ - t| * ∫ s in (0 : ℝ)..t, g s
              ≤ Mu' * |τ - t| * kernelMass g :=
                mul_le_mul_of_nonneg_left (integral_kernel_le_kernelMass hA1 ht) (by positivity)
            _ = kernelMass g * Mu' * |τ - t| := by ring
      calc ‖(∫ s in (0 : ℝ)..t, (g s • u (τ - s) - g s • u (t - s))) +
              ∫ s in t..τ, g s • u (τ - s)‖
          ≤ ‖∫ s in (0 : ℝ)..t, (g s • u (τ - s) - g s • u (t - s))‖ +
              ‖∫ s in t..τ, g s • u (τ - s)‖ := norm_add_le _ _
        _ ≤ kernelMass g * Mu' * |τ - t| + g 0 * Mu * |τ - t| := add_le_add hb ha
        _ = (g 0 * Mu + kernelMass g * Mu') * |τ - t| := by ring
    · have hint_τ0 : IntervalIntegrable (fun s ↦ g s • u (t - s)) volume 0 τ :=
        ((hA1.continuousOn.mono Icc_subset_Ici_self).smul
          (hu.comp ((continuous_const (y := t)).sub continuous_id).continuousOn
            fun _ (hs : _ ∈ Icc 0 τ) ↦ sub_nonneg.mpr (hs.2.trans hge))).intervalIntegrable_of_Icc
          (μ := volume) hτ0
      have hint_τt : IntervalIntegrable (fun s ↦ g s • u (t - s)) volume τ t :=
        ((hA1.continuousOn.mono fun _ (hx : _ ∈ Icc τ t) ↦ hτ0.trans hx.1).smul
          (hu.comp ((continuous_const (y := t)).sub continuous_id).continuousOn
            fun _ (hs : _ ∈ Icc τ t) ↦ sub_nonneg.mpr hs.2)).intervalIntegrable_of_Icc
          (μ := volume) hge
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_τ0 hint_τt,
        sub_add_eq_sub_sub, ← intervalIntegral.integral_sub (hint τ hτ0) hint_τ0]
      have ha : ‖∫ s in τ..t, g s • u (t - s)‖ ≤ g 0 * Mu * |τ - t| := by
        rw [abs_sub_comm]
        refine intervalIntegral.norm_integral_le_of_norm_le_const (C := g 0 * Mu) fun s hs ↦ ?_
        rw [uIoc_of_le hge] at hs
        have hs0 : 0 ≤ s := hτ0.trans hs.1.le
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hA1.nonneg s hs0)]
        exact mul_le_mul (hA1.antitone le_rfl hs0 hs0)
          (hMu (t - s) ⟨sub_nonneg.mpr hs.2, by linarith⟩) (norm_nonneg _) (hA1.nonneg 0 le_rfl)
      have hb : ‖∫ s in (0 : ℝ)..τ, (g s • u (τ - s) - g s • u (t - s))‖ ≤
          kernelMass g * Mu' * |τ - t| := by
        refine (intervalIntegral.norm_integral_le_of_norm_le hτ0
          (Filter.Eventually.of_forall fun s (hs : s ∈ Ioc 0 τ) ↦ ?_)
          ((hA1.intervalIntegrable_Icc le_rfl hτ0).const_mul (Mu' * |τ - t|))).trans ?_
        · rw [← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (hA1.nonneg s hs.1.le), mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (hA1.nonneg s hs.1.le)
          simpa only [sub_sub_sub_cancel_right] using
            hlip (τ - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
              (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        · rw [intervalIntegral.integral_const_mul]
          calc Mu' * |τ - t| * ∫ s in (0 : ℝ)..τ, g s
              ≤ Mu' * |τ - t| * kernelMass g :=
                mul_le_mul_of_nonneg_left (integral_kernel_le_kernelMass hA1 hτ0) (by positivity)
            _ = kernelMass g * Mu' * |τ - t| := by ring
      calc ‖(∫ s in (0 : ℝ)..τ, (g s • u (τ - s) - g s • u (t - s))) - ∫ s in τ..t, g s • u (t - s)‖
          ≤ ‖∫ s in (0 : ℝ)..τ, (g s • u (τ - s) - g s • u (t - s))‖ +
              ‖∫ s in τ..t, g s • u (t - s)‖ := norm_sub_le _ _
        _ ≤ kernelMass g * Mu' * |τ - t| + g 0 * Mu * |τ - t| := add_le_add hb ha
        _ = (g 0 * Mu + kernelMass g * Mu') * |τ - t| := by ring
  calc |τ - t|⁻¹ * ‖(∫ s in (0 : ℝ)..τ, g s • u (τ - s)) -
        (∫ s in (0 : ℝ)..t, g s • u (t - s))‖
      ≤ |τ - t|⁻¹ * ((g 0 * Mu + kernelMass g * Mu') * |τ - t|) :=
        mul_le_mul_of_nonneg_left hdiff_norm (by positivity)
    _ = g 0 * Mu + kernelMass g * Mu' := by field_simp [abs_ne_zero.mpr hne]

private lemma norm_slope_memory_diff_eventually_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {u u' : ℝ → SpaceL2 P.L}
    (hu : ContinuousOn u (Ici 0)) (hu' : ContinuousOn u' (Ici 0))
    (hdu : ∀ τ ≥ 0, HasDerivWithinAt u (u' τ) (Ici 0) τ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C, ∀ᶠ τ in 𝓝[Ici 0 \ {t}] t,
      ‖(τ - t)⁻¹ • ((∫ s in (0 : ℝ)..τ, g (τ - s) • (u τ - u s)) -
        (∫ s in (0 : ℝ)..t, g (t - s) • (u t - u s)))‖ ≤ C := by
  obtain ⟨C1, hC1⟩ := norm_slope_conv_eventually_le hA1 hu hu' hdu ht
  obtain ⟨Mu, Mu', hMu_nn, hMu'_nn, hMu, hlip⟩ := exists_lip_bound_Icc hu hu' hdu ht
  refine ⟨g 0 * Mu + kernelMass g * Mu' + C1, ?_⟩
  have hnhds : Iio (t + 1) ∈ 𝓝[Ici 0 \ {t}] t :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hnhds, hC1] with τ (hτ : τ ∈ Ici 0 \ {t}) (hτ1 : τ < t + 1)
    hC1τ
  have hτ0 : 0 ≤ τ := hτ.1
  have hne : τ - t ≠ 0 := sub_ne_zero.mpr hτ.2
  rw [intervalIntegral_kernel_sub_eq hA1 hu hτ0, intervalIntegral_kernel_sub_eq hA1 hu ht]
  have hsplit : ((∫ s in (0 : ℝ)..τ, g s) • u τ - ∫ s in (0 : ℝ)..τ, g s • u (τ - s)) -
      ((∫ s in (0 : ℝ)..t, g s) • u t - ∫ s in (0 : ℝ)..t, g s • u (t - s)) =
      ((∫ s in t..τ, g s) • u τ + (∫ s in (0 : ℝ)..t, g s) • (u τ - u t)) -
        ((∫ s in (0 : ℝ)..τ, g (τ - s) • u s) - (∫ s in (0 : ℝ)..t, g (t - s) • u s)) := by
    have hsub_g : ∀ r ≥ 0, (∫ s in (0 : ℝ)..r, g (r - s) • u s) =
        ∫ s in (0 : ℝ)..r, g s • u (r - s) := fun r hr ↦ by
      have h := intervalIntegral.integral_comp_sub_left (fun s ↦ g s • u (r - s)) r
        (a := (0 : ℝ)) (b := r)
      simpa only [sub_self, sub_zero, sub_sub_cancel] using h
    have hint_tτ : IntervalIntegrable g volume t τ := by
      refine (hA1.continuousOn.mono fun s hs ↦ ?_).intervalIntegrable
      rcases le_total t τ with hle | hge
      · rw [uIcc_of_le hle] at hs; exact ht.trans hs.1
      · rw [uIcc_of_ge hge] at hs; exact hτ0.trans hs.1
    rw [hsub_g τ hτ0, hsub_g t ht, ← intervalIntegral.integral_add_adjacent_intervals
      (hA1.intervalIntegrable_Icc le_rfl ht) hint_tτ]
    module
  have htail : ‖∫ s in t..τ, g s‖ ≤ g 0 * |τ - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := g 0) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := by
      rcases le_total t τ with hle | hge
      · rw [uIoc_of_le hle] at hs; linarith [hs.1]
      · rw [uIoc_of_ge hge] at hs; linarith [hs.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (hA1.nonneg s hs0)]
    exact hA1.antitone le_rfl hs0 hs0
  have hfirst : ‖(τ - t)⁻¹ • ((∫ s in t..τ, g s) • u τ +
      (∫ s in (0 : ℝ)..t, g s) • (u τ - u t))‖ ≤ g 0 * Mu + kernelMass g * Mu' := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    have htail_nn : 0 ≤ g 0 * |τ - t| := mul_nonneg (hA1.nonneg 0 le_rfl) (abs_nonneg _)
    have ha := mul_le_mul htail (hMu τ ⟨hτ0, hτ1.le⟩) (norm_nonneg _) htail_nn
    have hb := mul_le_mul (integral_kernel_le_kernelMass hA1 ht)
      (hlip τ ⟨hτ0, hτ1.le⟩ t ⟨ht, by linarith⟩) (norm_nonneg _) hA1.kernelMass_nonneg
    have htri := norm_add_le ((∫ s in t..τ, g s) • u τ) ((∫ s in (0 : ℝ)..t, g s) • (u τ - u t))
    rw [norm_smul, norm_smul, Real.norm_eq_abs (∫ s in (0 : ℝ)..t, g s),
      abs_of_nonneg (intervalIntegral.integral_nonneg (μ := volume) ht
        fun s hs ↦ hA1.nonneg s hs.1)] at htri
    have hsum : ‖(∫ s in t..τ, g s) • u τ + (∫ s in (0 : ℝ)..t, g s) • (u τ - u t)‖ ≤
        (g 0 * Mu + kernelMass g * Mu') * |τ - t| := by linarith only [ha, hb, htri]
    calc |τ - t|⁻¹ * ‖(∫ s in t..τ, g s) • u τ + (∫ s in (0 : ℝ)..t, g s) • (u τ - u t)‖
        ≤ |τ - t|⁻¹ * ((g 0 * Mu + kernelMass g * Mu') * |τ - t|) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = g 0 * Mu + kernelMass g * Mu' := by field_simp [abs_ne_zero.mpr hne]
  rw [hsplit, smul_sub]
  exact (norm_sub_le _ _).trans (add_le_add hfirst hC1τ)

lemma strainD_mem_meanZeroL2 {P : BresseParams}
    {φ ψ w : SpaceH1 P.L}
    (hφ : φ ∈ DirichletH1 P.L) (hψ : ψ ∈ MeanZeroH1 P.L) (hw : w ∈ MeanZeroH1 P.L) :
    h1DerivL P.L φ + h1ValL P.L ψ + P.l • h1ValL P.L w ∈ MeanZeroL2 P.L := by
  rw [mem_meanZeroL2_iff, ← spatialMeanLinear_apply, LinearMap.map_add, LinearMap.map_add,
    LinearMap.map_smul, smul_eq_mul, spatialMeanLinear_apply,
    mem_meanZeroL2_iff.mp (h1DerivL_mem_meanZeroL2_of_dirichlet P.hL hφ),
    spatialMeanLinear_apply, mem_meanZeroL2_iff.mp (mem_meanZeroH1_iff.mp hψ),
    spatialMeanLinear_apply, mem_meanZeroL2_iff.mp (mem_meanZeroH1_iff.mp hw),
    add_zero, mul_zero, add_zero]

private lemma strainB_mem_meanZeroL2 {P : BresseParams}
    {φ w : SpaceH1 P.L} (hφ : φ ∈ MeanZeroH1 P.L) (hw : w ∈ DirichletH1 P.L) :
    h1DerivL P.L w - P.l • h1ValL P.L φ ∈ MeanZeroL2 P.L := by
  rw [mem_meanZeroL2_iff, ← spatialMeanLinear_apply, LinearMap.map_sub, LinearMap.map_smul,
    smul_eq_mul, spatialMeanLinear_apply,
    mem_meanZeroL2_iff.mp (h1DerivL_mem_meanZeroL2_of_dirichlet P.hL hw),
    spatialMeanLinear_apply, mem_meanZeroL2_iff.mp (mem_meanZeroH1_iff.mp hφ),
    mul_zero, sub_self]

lemma integral_kernel_inner_h1DerivL_eq {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {ψ : ℝ → SpaceH1 P.L}
    (hψ_cont : ContinuousOn ψ (Ici 0)) (f : SpaceL2 P.L) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (ψ s), f⟫_ℝ) =
      (∫ s in (0 : ℝ)..t, g s) * ⟪h1DerivL P.L (ψ t), f⟫_ℝ -
        ⟪f, ∫ s in (0 : ℝ)..t, g (t - s) • (h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s))⟫_ℝ := by
  let ux : ℝ → SpaceL2 P.L := fun s ↦ h1DerivL P.L (ψ s)
  have hux : ContinuousOn ux (Ici 0) := (h1DerivL P.L).continuous.comp_continuousOn hψ_cont
  have hcont_u : ContinuousOn (fun s ↦ g (t - s) • ux s) (Icc 0 t) :=
    (hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
      fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).smul (hux.mono Icc_subset_Ici_self)
  have hMg_eq := intervalIntegral_kernel_sub_eq hA1 hux ht
  have hsub_u := intervalIntegral.integral_comp_sub_left (fun s ↦ g s • ux (t - s)) t
    (a := (0 : ℝ)) (b := t)
  simp only [sub_self, sub_zero, sub_sub_cancel] at hsub_u
  rw [← hsub_u] at hMg_eq
  have hclm := (innerSL ℝ f).intervalIntegral_comp_comm
    (hcont_u.intervalIntegrable_of_Icc (μ := volume) ht)
  have hint_inner : (∫ s in (0 : ℝ)..t, g (t - s) * ⟪ux s, f⟫_ℝ) =
      ⟪f, ∫ s in (0 : ℝ)..t, g (t - s) • ux s⟫_ℝ := by
    rw [← innerSL_apply_apply ℝ f, ← hclm]
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm]
  rw [hint_inner, hMg_eq, inner_sub_right, inner_smul_right, real_inner_comm f]; ring

private lemma meanZeroH1_integral_kernel_diff {P : BresseParams} {K : ℝ → ℝ}
    {ψ : ℝ → SpaceH1 P.L} (hψ_mem : ∀ s ≥ 0, ψ s ∈ MeanZeroH1 P.L)
    (hψ_cont : ContinuousOn ψ (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (hK : IntervalIntegrable (fun s ↦ K (t - s)) volume 0 t) :
    (∫ s in (0 : ℝ)..t, K (t - s) • (ψ t - ψ s)) ∈ MeanZeroH1 P.L ∧
      h1ValL P.L (∫ s in (0 : ℝ)..t, K (t - s) • (ψ t - ψ s)) =
        (∫ s in (0 : ℝ)..t, K (t - s) • (h1ValL P.L (ψ t) - h1ValL P.L (ψ s))) ∧
      h1DerivL P.L (∫ s in (0 : ℝ)..t, K (t - s) • (ψ t - ψ s)) =
        (∫ s in (0 : ℝ)..t, K (t - s) • (h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s))) := by
  have hint_H1 : IntervalIntegrable (fun s ↦ K (t - s) • (ψ t - ψ s)) volume 0 t :=
    hK.smul_continuousOn (uIcc_of_le ht ▸
      ((continuousOn_const (c := ψ t)).sub (hψ_cont.mono Icc_subset_Ici_self)))
  have hval : h1ValL P.L (∫ s in (0 : ℝ)..t, K (t - s) • (ψ t - ψ s)) =
      ∫ s in (0 : ℝ)..t, K (t - s) • (h1ValL P.L (ψ t) - h1ValL P.L (ψ s)) := by
    rw [← (h1ValL P.L).intervalIntegral_comp_comm hint_H1]
    refine intervalIntegral.integral_congr fun _ _ ↦ by simp
  have hderiv : h1DerivL P.L (∫ s in (0 : ℝ)..t, K (t - s) • (ψ t - ψ s)) =
      ∫ s in (0 : ℝ)..t, K (t - s) • (h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s)) := by
    rw [← (h1DerivL P.L).intervalIntegral_comp_comm hint_H1]
    refine intervalIntegral.integral_congr fun _ _ ↦ by simp
  refine ⟨?_, hval, hderiv⟩
  let smCLM : SpaceL2 P.L →L[ℝ] ℝ :=
    { toLinearMap := spatialMeanLinear P.L, cont := continuous_spatialMeanLinear P.L }
  rw [mem_meanZeroH1_iff, mem_meanZeroL2_iff, ← spatialMeanLinear_apply,
    show spatialMeanLinear P.L (h1ValL P.L _) = smCLM (h1ValL P.L _) from rfl, hval]
  have hint_L2 : IntervalIntegrable
      (fun s ↦ K (t - s) • (h1ValL P.L (ψ t) - h1ValL P.L (ψ s))) volume 0 t :=
    hK.smul_continuousOn (uIcc_of_le ht ▸
      ((continuousOn_const (c := h1ValL P.L (ψ t))).sub
        ((h1ValL P.L).continuous.comp_continuousOn (hψ_cont.mono Icc_subset_Ici_self))))
  rw [← smCLM.intervalIntegral_comp_comm hint_L2]
  have h0 : ∀ s ∈ uIcc 0 t,
      smCLM (K (t - s) • (h1ValL P.L (ψ t) - h1ValL P.L (ψ s))) = 0 := by
    intro s hs; rw [uIcc_of_le ht] at hs
    change spatialMeanLinear P.L _ = 0
    rw [map_smul, map_sub, smul_eq_mul,
      spatialMeanLinear_apply, mem_meanZeroL2_iff.mp (mem_meanZeroH1_iff.mp (hψ_mem t ht)),
      spatialMeanLinear_apply, mem_meanZeroL2_iff.mp (mem_meanZeroH1_iff.mp (hψ_mem s hs.1)),
      sub_self, mul_zero]
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

lemma young_abs_mul_inner_le {L : ℝ} (a b : ℝ) (ha : 0 ≤ a) {δ : ℝ} (hδ : 0 < δ)
    (u v : SpaceL2 L) :
    a * b * ⟪u, v⟫_ℝ ≤ (a * |b| * δ / 2) * ‖u‖ ^ 2 + (a * |b| / (2 * δ)) * ‖v‖ ^ 2 := by
  have habs := abs_real_inner_le_norm u v
  have h1 : a * b * ⟪u, v⟫_ℝ ≤ a * |b| * (‖u‖ * ‖v‖) := by
    calc a * b * ⟪u, v⟫_ℝ ≤ |a * b * ⟪u, v⟫_ℝ| := le_abs_self _
      _ = a * |b| * |⟪u, v⟫_ℝ| := by rw [abs_mul, abs_mul, abs_of_nonneg ha]
      _ ≤ a * |b| * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left habs (by positivity)
  have h2 : ‖u‖ * ‖v‖ ≤ (δ / 2) * ‖u‖ ^ 2 + (1 / (2 * δ)) * ‖v‖ ^ 2 := by
    have hsq : 0 ≤ (δ * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
    rw [← sub_le_iff_le_add', one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; nlinarith
  linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ a * |b|),
    show a * |b| * ((δ / 2) * ‖u‖ ^ 2 + (1 / (2 * δ)) * ‖v‖ ^ 2) =
      (a * |b| * δ / 2) * ‖u‖ ^ 2 + (a * |b| / (2 * δ)) * ‖v‖ ^ 2 by ring]

/-! #### Section 3 Technical Lemmas (Lemmas 3.1–3.6, `\label{l1s3}`–`\label{l6s3}`) -/

/-- Explicit parameter-only constant for Lemma 3.1 (`\label{l1s3}`). -/
noncomputable def cI1 (P : BresseParams) (g : ℝ → ℝ) : ℝ :=
  max 2 ((P.ρ₂ / 4) * poincareConst P.L * g 0 +
    ((P.k₂ ^ 2 / 4) * kernelMass g + (P.k₁ ^ 2 / 4) * poincareConst P.L * kernelMass g +
      (kernelMass g ^ 2 / 4) * kernelMass g + kernelMass g))

lemma cI1_ge_one (P : BresseParams) (g : ℝ → ℝ) : 1 ≤ cI1 P g :=
  le_trans one_le_two (le_max_left _ _)

/-- **Lemma 3.1** (`\label{l1s3}`, `\eqref{e1s3}`, `main.tex:478-513`) with explicit constant
`cI1 P g`. -/
theorem multiplierI1_deriv_le_explicit {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∀ t ≥ 0, ∀ δ > 0, δ ≤ 1 → ∃ d₁ : ℝ,
      HasDerivWithinAt (multiplierI1 P g ψ) d₁ (Ici 0) t ∧
      d₁ ≤ -P.ρ₂ * ((∫ s in (0 : ℝ)..t, g s) - δ) * ‖dtL2 ψ t‖ ^ 2 +
        δ * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 +
        cI1 P g * δ * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
        (cI1 P g / δ) * (memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t -
          memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ s)) t) := by
  let g₀ := kernelMass g
  let c₀ := poincareConst P.L
  have hc₀ := poincareConst_pos P.hL
  let A₁ := (P.ρ₂ / 4) * c₀ * g 0
  let A₂ := (P.k₂ ^ 2 / 4) * g₀ + (P.k₁ ^ 2 / 4) * c₀ * g₀ + (g₀ ^ 2 / 4) * g₀ + g₀
  let c : ℝ := cI1 P g
  have hA1_nn : 0 ≤ A₁ := by
    have hg := hA1.zero_pos.le; have hp := P.hρ₂.le; dsimp only [A₁]; positivity
  have hA2_nn : 0 ≤ A₂ := by have hg0 := hA1.kernelMass_nonneg; dsimp only [A₂]; positivity
  intro t ht δ hδ hδ1
  have hg_int : IntervalIntegrable (fun s ↦ g (t - s)) volume 0 t := by
    simpa only [sub_self, sub_zero] using
      ((hA1.intervalIntegrable_Icc le_rfl ht).comp_sub_left t).symm
  have hkd_int : IntervalIntegrable (fun s ↦ kernelDeriv g (t - s)) volume 0 t := by
    simpa only [sub_self, sub_zero] using
      ((hA1.intervalIntegrable_kernelDeriv le_rfl ht).comp_sub_left t).symm
  let z_t : SpaceH1 P.L := ∫ s in (0 : ℝ)..t, g (t - s) • (ψ t - ψ s)
  obtain ⟨hz_mem, hz_val, hz_deriv⟩ := meanZeroH1_integral_kernel_diff hW.mem_ψ hW.cont_ψ ht hg_int
  let wt : SpaceH1 P.L := ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) • (ψ t - ψ s)
  obtain ⟨hwt_mem, hwt_val, hwt_deriv⟩ :=
    meanZeroH1_integral_kernel_diff hW.mem_ψ hW.cont_ψ ht hkd_int
  have hd1 : HasDerivWithinAt (fun τ ↦ -P.ρ₂ * ⟪dtL2 ψ τ, h1ValL P.L z_t⟫_ℝ)
      (-(-P.k₂ * ⟪h1DerivL P.L (ψ t), h1DerivL P.L z_t⟫_ℝ -
        P.k₁ * ⟪h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t),
          h1ValL P.L z_t⟫_ℝ +
        ∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (ψ s), h1DerivL P.L z_t⟫_ℝ)) (Ici 0) t := by
    refine ((hW.weak_pde2 z_t hz_mem t ht).neg.congr (fun _ _ ↦ by dsimp; ring)
      (by dsimp; ring)).congr_deriv (by ring)
  have hd_ψ_val : ∀ τ ≥ 0, HasDerivWithinAt (⇑(h1ValL P.L) ∘ ψ) (dtL2 ψ τ) (Ici 0) τ :=
    fun τ hτ ↦ by
      change HasDerivWithinAt (fun x ↦ h1ValL P.L (ψ x)) (dtL2 ψ τ) (Ici 0) τ
      rw [dtL2_def]; exact (hW.diff_ψ τ hτ).hasDerivWithinAt
  have hd2 := hasDerivWithinAt_inner_memory_diff hA1 (dtL2 ψ t)
    ((h1ValL P.L).continuous.comp_continuousOn hW.cont_ψ) hW.cont_dt_ψ hd_ψ_val ht
  have hbnd := norm_slope_memory_diff_eventually_le hA1
    ((h1ValL P.L).continuous.comp_continuousOn hW.cont_ψ) hW.cont_dt_ψ hd_ψ_val ht
  refine ⟨_, ((hasDerivWithinAt_inner_of_weak_partial ht hW.cont_dt_ψ
    (hd1.congr (fun _ _ ↦ by rw [hz_val]) (by rw [hz_val])) hd2 hbnd)), ?_⟩
  let Mg : SpaceL2 P.L := ∫ s in (0 : ℝ)..t, g (t - s) • (h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s))
  let Mg' : SpaceL2 P.L :=
    ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) • (h1ValL P.L (ψ t) - h1ValL P.L (ψ s))
  have hMg_sq := memory_h1DerivL_norm_sq_le hA1 hW.cont_ψ ht
  have hDg'_sq := memory_kernelDeriv_h1DerivL_norm_sq_le hA1 hW.cont_ψ ht
  have hMg'_poinc : ‖Mg'‖ ^ 2 ≤ c₀ * ‖∫ s in (0 : ℝ)..t,
      kernelDeriv g (t - s) • (h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s))‖ ^ 2 := by
    dsimp only [Mg']; rw [← hwt_val, ← hwt_deriv]
    exact norm_h1ValL_sq_le_poincare_meanZero P.hL hwt_mem
  have hzt_poinc : ‖h1ValL P.L z_t‖ ^ 2 ≤ c₀ * ‖Mg‖ ^ 2 := by
    dsimp only [Mg]; rw [← hz_deriv]; exact norm_h1ValL_sq_le_poincare_meanZero P.hL hz_mem
  have hterm5 := integral_kernel_inner_h1DerivL_eq hA1 hW.cont_ψ (h1DerivL P.L z_t) ht
  rw [hz_deriv] at hterm5 ⊢; rw [hterm5, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hy1 := young_inner_le (-P.ρ₂) (dtL2 ψ t) Mg' (mul_pos P.hρ₂ hδ)
  have hy2 := young_inner_le P.k₂ (h1DerivL P.L (ψ t)) Mg hδ
  have hy3 := young_inner_le P.k₁
    (h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)) (h1ValL P.L z_t) hδ
  have hy4 := young_inner_le (-(∫ s in (0 : ℝ)..t, g s)) (h1DerivL P.L (ψ t)) Mg hδ
  have hG_sq : (-(∫ s in (0 : ℝ)..t, g s)) ^ 2 ≤ g₀ ^ 2 := by
    have h0 := intervalIntegral.integral_nonneg (μ := volume) ht fun s hs ↦ hA1.nonneg s hs.1
    nlinarith [integral_kernel_le_kernelMass hA1 ht]
  have hmc_g_nn := memoryConv_nonneg hA1.nonneg (fun s ↦ h1DerivL P.L (ψ s)) ht
  have hmc_gd_nn : 0 ≤ -memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ s)) t := by
    have hneg_eq : memoryConv (fun r ↦ -kernelDeriv g r) (fun s ↦ h1DerivL P.L (ψ s)) t =
        -memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ s)) t := by
      rw [memoryConv_def, memoryConv_def, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun _ _ ↦ by simp
    exact hneg_eq ▸ memoryConv_nonneg (fun s hs ↦ neg_nonneg.mpr (hA1.kernelDeriv_nonpos hs))
      (fun s ↦ h1DerivL P.L (ψ s)) ht
  have hc_ge1 : A₁ ≤ c := by
    change A₁ ≤ max 2 (A₁ + A₂)
    exact le_trans (by linarith only [hA2_nn]) (le_max_right _ _)
  have hc_ge2 : A₂ ≤ c := by
    change A₂ ≤ max 2 (A₁ + A₂)
    exact le_trans (by linarith only [hA1_nn]) (le_max_right _ _)
  have hb1 : (-P.ρ₂) ^ 2 / (4 * (P.ρ₂ * δ)) * ‖Mg'‖ ^ 2 ≤
      (c / δ) * (-memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ s)) t) := by
    have hid : (-P.ρ₂) ^ 2 / (4 * (P.ρ₂ * δ)) = ((P.ρ₂ / 4) / δ) := by
      field_simp [ne_of_gt P.hρ₂, ne_of_gt hδ]
    rw [hid]
    have hcoeff_nn : 0 ≤ (P.ρ₂ / 4) / δ := div_nonneg (div_nonneg P.hρ₂.le (by positivity)) hδ.le
    exact (mul_le_mul_of_nonneg_left (hMg'_poinc.trans
      (mul_le_mul_of_nonneg_left hDg'_sq (poincareConst_pos P.hL).le)) hcoeff_nn).trans
      ((by ring : ((P.ρ₂ / 4) / δ) * (c₀ * (g 0 * (-memoryConv (kernelDeriv g) _ t))) =
        (A₁ / δ) * (-memoryConv (kernelDeriv g) _ t)).le.trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc_ge1 hδ.le) hmc_gd_nn))
  have hb2 : P.k₂ ^ 2 / (4 * δ) * ‖Mg‖ ^ 2 + P.k₁ ^ 2 / (4 * δ) * ‖h1ValL P.L z_t‖ ^ 2 +
      (-(∫ s in (0 : ℝ)..t, g s)) ^ 2 / (4 * δ) * ‖Mg‖ ^ 2 + ‖Mg‖ ^ 2 ≤
      (c / δ) * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t := by
    have ha := mul_le_mul_of_nonneg_left hMg_sq (by positivity : 0 ≤ P.k₂ ^ 2 / (4 * δ))
    have hb := mul_le_mul_of_nonneg_left
      (hzt_poinc.trans (mul_le_mul_of_nonneg_left hMg_sq (poincareConst_pos P.hL).le))
      (by positivity : 0 ≤ P.k₁ ^ 2 / (4 * δ))
    have hc := mul_le_mul (div_le_div_of_nonneg_right hG_sq (by positivity : 0 ≤ 4 * δ)) hMg_sq
      (sq_nonneg _) (by positivity)
    have hd : ‖Mg‖ ^ 2 ≤ (g₀ / δ) * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t :=
      hMg_sq.trans (mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hδ).mpr (by nlinarith [hA1.kernelMass_nonneg])) hmc_g_nn)
    have hsum2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc_ge2 hδ.le) hmc_g_nn
    linarith only [ha, hb, hc, hd, hsum2,
      show P.k₂ ^ 2 / (4 * δ) * (g₀ * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t) +
        P.k₁ ^ 2 / (4 * δ) * (c₀ * (g₀ * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t)) +
        g₀ ^ 2 / (4 * δ) * (g₀ * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t) +
        (g₀ / δ) * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t =
        (A₂ / δ) * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t by dsimp [A₂]; ring]
  have h2δ : 2 * δ ≤ c * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le
  dsimp only [Function.comp_apply] at hd2
  rw [real_inner_self_eq_norm_sq (dtL2 ψ t)] at hd2
  change -(-P.k₂ * ⟪h1DerivL P.L (ψ t), Mg⟫_ℝ -
        P.k₁ * ⟪h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t),
          h1ValL P.L z_t⟫_ℝ +
        ((∫ s in (0 : ℝ)..t, g s) * ⟪h1DerivL P.L (ψ t), Mg⟫_ℝ - ‖Mg‖ ^ 2)) +
      -P.ρ₂ * ((∫ s in (0 : ℝ)..t, g s) * ‖dtL2 ψ t‖ ^ 2 + ⟪dtL2 ψ t, Mg'⟫_ℝ) ≤ _
  calc -(-P.k₂ * ⟪h1DerivL P.L (ψ t), Mg⟫_ℝ -
          P.k₁ * ⟪h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t),
            h1ValL P.L z_t⟫_ℝ +
          ((∫ s in (0 : ℝ)..t, g s) * ⟪h1DerivL P.L (ψ t), Mg⟫_ℝ - ‖Mg‖ ^ 2)) +
        -P.ρ₂ * ((∫ s in (0 : ℝ)..t, g s) * ‖dtL2 ψ t‖ ^ 2 + ⟪dtL2 ψ t, Mg'⟫_ℝ)
      = -P.ρ₂ * (∫ s in (0 : ℝ)..t, g s) * ‖dtL2 ψ t‖ ^ 2 +
          (-P.ρ₂ * ⟪dtL2 ψ t, Mg'⟫_ℝ) + P.k₂ * ⟪h1DerivL P.L (ψ t), Mg⟫_ℝ +
          P.k₁ * ⟪h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t),
            h1ValL P.L z_t⟫_ℝ +
          (-(∫ s in (0 : ℝ)..t, g s)) * ⟪h1DerivL P.L (ψ t), Mg⟫_ℝ + ‖Mg‖ ^ 2 := by ring
    _ ≤ -P.ρ₂ * (∫ s in (0 : ℝ)..t, g s) * ‖dtL2 ψ t‖ ^ 2 +
          (P.ρ₂ * δ * ‖dtL2 ψ t‖ ^ 2 + (-P.ρ₂) ^ 2 / (4 * (P.ρ₂ * δ)) * ‖Mg'‖ ^ 2) +
          (δ * ‖h1DerivL P.L (ψ t)‖ ^ 2 + P.k₂ ^ 2 / (4 * δ) * ‖Mg‖ ^ 2) +
          (δ * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 +
            P.k₁ ^ 2 / (4 * δ) * ‖h1ValL P.L z_t‖ ^ 2) +
          (δ * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
            (-(∫ s in (0 : ℝ)..t, g s)) ^ 2 / (4 * δ) * ‖Mg‖ ^ 2) + ‖Mg‖ ^ 2 := by
        exact add_le_add
          (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hy1) hy2) hy3) hy4) le_rfl
    _ = -P.ρ₂ * ((∫ s in (0 : ℝ)..t, g s) - δ) * ‖dtL2 ψ t‖ ^ 2 +
          δ * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 +
          (2 * δ) * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
          ((-P.ρ₂) ^ 2 / (4 * (P.ρ₂ * δ)) * ‖Mg'‖ ^ 2) +
          (P.k₂ ^ 2 / (4 * δ) * ‖Mg‖ ^ 2 + P.k₁ ^ 2 / (4 * δ) * ‖h1ValL P.L z_t‖ ^ 2 +
            (-(∫ s in (0 : ℝ)..t, g s)) ^ 2 / (4 * δ) * ‖Mg‖ ^ 2 + ‖Mg‖ ^ 2) := by ring
    _ ≤ -P.ρ₂ * ((∫ s in (0 : ℝ)..t, g s) - δ) * ‖dtL2 ψ t‖ ^ 2 +
          δ * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 +
          (c * δ) * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
          ((c / δ) * (-memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ s)) t)) +
          ((c / δ) * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t) := by
        exact add_le_add (add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right h2δ (sq_nonneg _))) hb1) hb2
    _ = -P.ρ₂ * ((∫ s in (0 : ℝ)..t, g s) - δ) * ‖dtL2 ψ t‖ ^ 2 +
          δ * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 +
          c * δ * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
          (c / δ) * (memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t -
            memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ s)) t) := by ring

/-- **Lemma 3.1** (`\label{l1s3}`, `\eqref{e1s3}`, `main.tex:478-513`): differential estimate for
`I₁(t)` along a weak solution for `0 < δ ≤ 1`. -/
theorem multiplierI1_deriv_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∃ c > 0, ∀ t ≥ 0, ∀ δ > 0, δ ≤ 1 → ∃ d₁ : ℝ,
      HasDerivWithinAt (multiplierI1 P g ψ) d₁ (Ici 0) t ∧
      d₁ ≤ -P.ρ₂ * ((∫ s in (0 : ℝ)..t, g s) - δ) * ‖dtL2 ψ t‖ ^ 2 +
        δ * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 +
        c * δ * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
        (c / δ) * (memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t -
          memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ s)) t) :=
  ⟨cI1 P g, lt_of_lt_of_le zero_lt_one (cI1_ge_one P g), multiplierI1_deriv_le_explicit hA1 hW⟩

end Papers.arxiv_2102_12590
end
