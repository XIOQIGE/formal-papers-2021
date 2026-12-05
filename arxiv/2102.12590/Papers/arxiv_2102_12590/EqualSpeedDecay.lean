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

public import Papers.arxiv_2102_12590.EqualSpeedDecayCore
public import Papers.arxiv_2102_12590.Lyapunov
public import Papers.arxiv_2102_12590.WeakWellPosedness

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# General Decay Rates for Equal Wave Propagation Speeds (`arXiv:2102.12590v1`, Section 4)

This module formalizes **Theorem 4.1** (`\label{t1s4}`, `\eqref{e1's4}`, `\eqref{e1s4}`,
`\eqref{e2s4}`, `\eqref{e3s4}`, `\eqref{e4s4}`, `main.tex:646-783`), **Remark 4.1**
(`\label{r1s4}`, `main.tex:668-671`), **Remark 4.2** (`main.tex:672-674`), **Example 4.1**
(`\label{ex1s4}`, `main.tex:784-793`), and a joint non-vacuity witness on a non-zero strong
solution in the equal wave-speed regime (`k₁ / ρ₁ = k₂ / ρ₂` and `k₁ = k₃`).

## Main declarations

- `Papers.«arxiv-2102.12590».equalSpeed_decay_strong`: **Theorem 4.1** for strong solutions, with
  `λ > 0` independent of initial data and explicit dependence of `C` on `E(0)`.
- `Papers.«arxiv-2102.12590».equalSpeed_decay`: **Theorem 4.1** (`\label{t1s4}`) for arbitrary
  weak solutions with `(φ₀, φ₁) ∈ H¹₀(0, L) × L²(0, L)` and
  `(ψ₀, ψ₁), (w₀, w₁) ∈ H¹_*(0, L) × L²_*(0, L)`, proved via Galerkin strong approximation.
- `Papers.«arxiv-2102.12590».equalSpeed_energy_integrableOn`: **Remark 4.1** (`\label{r1s4}`),
  `∫_0^{+∞} E(t) dt < +∞` under `\eqref{e2s4}` and `\eqref{e3s4}`.
- `Papers.«arxiv-2102.12590».example41_kernel`, `example41_relaxationHypA1`,
  `example41_relaxationHypA2`, `example41_integrability_cond`, `example41_optimal_decay`:
  **Example 4.1** (`g(t) = a / (1 + t)^q`, `q > 2`, optimal algebraic decay `C / (1 + t)^q`).
- `Papers.«arxiv-2102.12590».equalSpeed_decay_nonvacuous_witness`: joint witness instantiating all
  hypotheses of Theorem 4.1 simultaneously on a concrete non-zero strong solution.
-/

public section

namespace Papers.arxiv_2102_12590

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

/-! ### 1. Theorem 4.1 (`\label{t1s4}`): Strong and Weak Equal-Speed Decay -/

/-- **Theorem 4.1 (Strong Solutions)** (`\label{t1s4}`, `\eqref{e1's4}`, `\eqref{e1s4}`,
`\eqref{e2s4}`, `\eqref{e3s4}`, `\eqref{e4s4}`, `main.tex:646-783`):
In the equal wave-speed regime (`k₁ / ρ₁ = k₂ / ρ₂` and `k₁ = k₃`), under `(A1)` and `(A2)` and
`l ≤ lyapunovSmallLThreshold P g`, for any `t₀ > 0` and any uniform energy upper bound `E₀_bd ≥ 0`:
1. If `p = 1`, there exist constants `lam > 0` and `C₀ > 0` independent of initial data such that
   `E(t) ≤ C₀ E(0) exp(-lam ∫_{t₀}^t ξ(s) ds)` for all `t ≥ t₀`.
2. If `1 < p < 3 / 2`, there exists `C > 0` depending only on `(P, g, ξ, p, t₀, E₀_bd)` such that
   `E(t) ≤ C (1 / (1 + ∫_{t₀}^t ξ^{2p - 1}(s) ds))^{1 / (2p - 2)}` for all `t ≥ t₀` whenever
   `E(0) ≤ E₀_bd`.
3. Moreover, if `1 < p < 3 / 2` and `\eqref{e3s4}` holds, there exists `C' > 0` depending only on
   `(P, g, ξ, p, t₀, E₀_bd)` such that
   `E(t) ≤ C' (1 / (1 + ∫_{t₀}^t ξ^p(s) ds))^{1 / (p - 1)}` for all `t ≥ t₀` whenever
   `E(0) ≤ E₀_bd`. -/
theorem equalSpeed_decay_strong {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    (hEqual : P.EqualWaveSpeeds) (hl : P.l ≤ lyapunovSmallLThreshold P g)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (p = 1 →
      ∃ lam > 0, ∃ C₀ > 0,
        ∀ {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
          {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
          {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
          {φ ψ w : ℝ → SpaceH2 P.L},
          IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w →
          ∀ t ≥ t₀,
            energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
                (fun τ ↦ h2ToH1L P.L (w τ)) t ≤
              C₀ * energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
                (fun τ ↦ h2ToH1L P.L (w τ)) 0 *
                Real.exp (-lam * ∫ s in t₀..t, ξ s)) ∧
    (1 < p → ∀ E₀_bd : ℝ, 0 ≤ E₀_bd →
      ∃ C > 0,
        ∀ {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
          {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
          {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
          {φ ψ w : ℝ → SpaceH2 P.L},
          IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w →
          energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
            (fun τ ↦ h2ToH1L P.L (w τ)) 0 ≤ E₀_bd →
          ∀ t ≥ t₀,
            energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
                (fun τ ↦ h2ToH1L P.L (w τ)) t ≤
              C * (1 / (1 + ∫ s in t₀..t, (ξ s) ^ (2 * p - 1))) ^ (1 / (2 * p - 2))) ∧
    (1 < p →
      IntegrableOn
        (fun t ↦ (1 / (1 + ∫ s in t₀..t, (ξ s) ^ (2 * p - 1))) ^ (1 / (2 * p - 2))) (Ioi t₀) →
      ∀ E₀_bd : ℝ, 0 ≤ E₀_bd →
      ∃ C > 0,
        ∀ {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
          {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
          {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
          {φ ψ w : ℝ → SpaceH2 P.L},
          IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w →
          energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
            (fun τ ↦ h2ToH1L P.L (w τ)) 0 ≤ E₀_bd →
          ∀ t ≥ t₀,
            energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
                (fun τ ↦ h2ToH1L P.L (w τ)) t ≤
              C * (1 / (1 + ∫ s in t₀..t, (ξ s) ^ p)) ^ (1 / (p - 1))) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, k, hk, c_m, hc_m, hLyap⟩ :=
    lyapunovL_deriv_equalWaveSpeeds hA1 hEqual hl ht₀
  have hξ_deriv : ∀ s ≥ 0, HasDerivWithinAt ξ (kernelDeriv ξ s) (Ici 0) s := fun s hs ↦ by
    rw [kernelDeriv_def]; exact (hA2.xi_differentiableOn s hs).hasDerivWithinAt
  have hcor_bd : ∀ E₀_bd : ℝ, 0 ≤ E₀_bd →
      ∃ c_cor > 0,
        ∀ {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
          {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
          {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
          {φ ψ w : ℝ → SpaceH2 P.L},
          IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w →
          energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
            (fun τ ↦ h2ToH1L P.L (w τ)) 0 ≤ E₀_bd →
          ∀ s ≥ 0,
            ξ s * memoryConv g (fun r ↦ h1DerivL P.L (h2ToH1L P.L (ψ r))) s ≤
              c_cor * (-energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) s) ^ (1 / (2 * p - 1)) := by
    intro E₀_bd hE₀_bd
    have hk₂ : 0 < P.k₂ - kernelMass g := sub_pos.mpr hA1.kernelMass_lt
    have hp1 : 0 < 2 * p - 1 := by linarith [hA2.p_ge_one]
    let θ₁ : ℝ := (2 * p - 2) / (2 * p - 1)
    let θ₂ : ℝ := 1 / (2 * p - 1)
    have hθ₁_nn : 0 ≤ θ₁ := div_nonneg (by linarith [hA2.p_ge_one]) hp1.le
    let M_bd : ℝ := (2 * E₀_bd) / (P.k₂ - kernelMass g)
    have hM_bd : 0 ≤ M_bd := div_nonneg (mul_nonneg zero_le_two hE₀_bd) hk₂.le
    let B₀ : ℝ := (g 0) ^ (3 / 2 - p) / (3 / 2 - p)
    have hB₀ : 0 ≤ B₀ := div_nonneg (Real.rpow_nonneg hA1.zero_pos.le _)
      (by linarith [hA2.p_lt_three_halves])
    let c_cor : ℝ := (4 * M_bd + 1) ^ θ₁ * (B₀ + 1) ^ θ₁ * (2 : ℝ) ^ θ₂
    have hc_cor : 0 < c_cor := by
      have h4 : 0 < 4 * M_bd + 1 := by linarith
      have hB : 0 < B₀ + 1 := by linarith
      positivity
    refine ⟨c_cor, hc_cor, fun {φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w} hS hE0 s hs ↦ ?_⟩
    let φ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
    let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
    let w₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
    have hW := hS.toIsWeakSolution hA1.continuousOn
    have hhalf := memoryConv_le_rpow_mul_rpow_half_of_weakSolution hA1 hA2.p_ge_one hW hs
    have hM_le : (2 * energy P g φ₁t ψ₁t w₁t 0) / (P.k₂ - kernelMass g) ≤ M_bd :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE0 zero_le_two) hk₂.le
    have hI_nn : 0 ≤ ∫ r in (0 : ℝ)..s, (g r) ^ (1 / 2 : ℝ) :=
      intervalIntegral.integral_nonneg hs fun r hr ↦ Real.rpow_nonneg (hA1.nonneg r hr.1) _
    have hGp_nn : 0 ≤ memoryConv (fun r ↦ (g r) ^ p) (fun r ↦ h1DerivL P.L (ψ₁t r)) s :=
      memoryConv_nonneg (fun r hr ↦ Real.rpow_nonneg (hA1.nonneg r hr) _) _ hs
    have hterm1 : ξ s * ∫ r in (0 : ℝ)..s, (g r) ^ (1 / 2 : ℝ) ≤ B₀ + 1 := by
      rw [← intervalIntegral.integral_const_mul]
      have hmono : ∫ r in (0 : ℝ)..s, ξ s * (g r) ^ (1 / 2 : ℝ) ≤
          ∫ r in (0 : ℝ)..s, ξ r * (g r) ^ (1 - (1 / 2 : ℝ)) := by
        refine intervalIntegral.integral_mono_on hs
          (((hA1.continuousOn.mono Icc_subset_Ici_self).rpow_const
            fun _ _ ↦ Or.inr (by norm_num)).const_mul _ |>.intervalIntegrable_of_Icc hs)
          (intervalIntegrable_xi_mul_rpow hA1 hA2 (by norm_num) le_rfl hs) fun r hr ↦ ?_
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        exact mul_le_mul_of_nonneg_right (hA2.xi_antitone hr.1 hs hr.2)
          (Real.rpow_nonneg (hA1.nonneg r hr.1) _)
      have hlem := intervalIntegral_xi_mul_rpow_le hA1 hA2 (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith [hA2.p_lt_three_halves]) hs
      have hexp : 2 - (1 / 2 : ℝ) - p = 3 / 2 - p := by ring
      rw [hexp] at hlem; linarith
    have hterm2 : ξ s * memoryConv (fun r ↦ (g r) ^ p) (fun r ↦ h1DerivL P.L (ψ₁t r)) s ≤
        2 * (-energyDeriv P g ψ₁t s) := by
      rw [memoryConv_def, ← intervalIntegral.integral_const_mul]
      have hu_cont : ContinuousOn (fun r ↦ ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2)
          (Icc 0 s) :=
        (continuousOn_const.sub ((h1DerivL P.L).continuous.comp_continuousOn
          (hW.cont_ψ.mono Icc_subset_Ici_self))).norm.pow 2
      have hgp_int : IntervalIntegrable
          (fun r ↦ ξ s * ((g (s - r)) ^ p * ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2))
          volume 0 s := by
        have hg_sub : ContinuousOn (fun r ↦ g (s - r)) (Icc 0 s) :=
          hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
            fun _ hr ↦ sub_nonneg.mpr hr.2
        exact (((hg_sub.rpow_const fun _ _ ↦ Or.inr (by linarith [hA2.p_ge_one])).mul
          hu_cont).const_mul _).intervalIntegrable_of_Icc hs
      have hkd_int : IntervalIntegrable
          (fun r ↦ -kernelDeriv g (s - r) * ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2)
          volume 0 s := by
        have hkd : IntervalIntegrable (fun r ↦ -kernelDeriv g (s - r)) volume 0 s := by
          have h1 : IntervalIntegrable (fun r ↦ -kernelDeriv g r) volume 0 s :=
            (hA1.intervalIntegrable_kernelDeriv le_rfl hs).neg
          simpa only [sub_self, sub_zero] using (h1.comp_sub_left s).symm
        exact (hkd.smul_continuousOn (uIcc_of_le hs ▸ hu_cont)).congr fun _ _ ↦ smul_eq_mul _ _
      have hmono := intervalIntegral.integral_mono_on hs hgp_int hkd_int fun r hr ↦ ?_
      · have hneg_mc : (∫ r in (0 : ℝ)..s,
            -kernelDeriv g (s - r) * ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2) =
            -memoryConv (kernelDeriv g) (fun r ↦ h1DerivL P.L (ψ₁t r)) s := by
          rw [memoryConv_def, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [hneg_mc] at hmono; rw [energyDeriv_def]
        linarith [mul_nonneg (hA1.nonneg s hs) (sq_nonneg ‖h1DerivL P.L (ψ₁t s)‖)]
      · have hsr : 0 ≤ s - r := sub_nonneg.mpr hr.2
        have ha2 : ξ (s - r) * (g (s - r)) ^ p ≤ -kernelDeriv g (s - r) := by
          linarith [hA2.deriv_le (s - r) hsr]
        have h1 : ξ s * (g (s - r)) ^ p ≤ -kernelDeriv g (s - r) :=
          (mul_le_mul_of_nonneg_right (hA2.xi_antitone hsr hs (sub_le_self s hr.1))
            (Real.rpow_nonneg (hA1.nonneg _ hsr) _)).trans ha2
        calc ξ s * ((g (s - r)) ^ p * ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2)
            = (ξ s * (g (s - r)) ^ p) * ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2 := by ring
          _ ≤ (-kernelDeriv g (s - r)) * ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hξs := hA2.xi_pos s hs
    have hθ : θ₁ + θ₂ = 1 := by
      dsimp only [θ₁, θ₂]; rw [← add_div]; exact (div_eq_one_iff_eq hp1.ne').mpr (by ring)
    have hE0_nn := energy_nonneg hA1 φ₁t ψ₁t w₁t le_rfl
    have h1 : (4 * ((2 * energy P g φ₁t ψ₁t w₁t 0) / (P.k₂ - kernelMass g)) *
          ∫ r in (0 : ℝ)..s, (g r) ^ (1 / 2 : ℝ)) ^ θ₁ * (ξ s) ^ θ₁ ≤
        (4 * M_bd + 1) ^ θ₁ * (B₀ + 1) ^ θ₁ := by
      rw [← Real.mul_rpow (by positivity) hξs.le,
        show 4 * ((2 * energy P g φ₁t ψ₁t w₁t 0) / (P.k₂ - kernelMass g)) *
          (∫ r in (0 : ℝ)..s, (g r) ^ (1 / 2 : ℝ)) * ξ s =
          (4 * ((2 * energy P g φ₁t ψ₁t w₁t 0) / (P.k₂ - kernelMass g))) *
            (ξ s * ∫ r in (0 : ℝ)..s, (g r) ^ (1 / 2 : ℝ)) by ring,
        ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul (by linarith) hterm1 (mul_nonneg hξs.le hI_nn) (by positivity)) hθ₁_nn
    have h2 : (memoryConv (fun r ↦ (g r) ^ p) (fun r ↦ h1DerivL P.L (ψ₁t r)) s) ^ θ₂ *
          (ξ s) ^ θ₂ ≤
        (2 : ℝ) ^ θ₂ * (-energyDeriv P g ψ₁t s) ^ θ₂ := by
      rw [← Real.mul_rpow hGp_nn hξs.le, mul_comm _ (ξ s), ← Real.mul_rpow zero_le_two
        (neg_nonneg.mpr (energyDeriv_nonpos hA1 ψ₁t hs))]
      exact Real.rpow_le_rpow (mul_nonneg hξs.le hGp_nn) hterm2 (by positivity)
    calc ξ s * memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s
        ≤ ((ξ s) ^ θ₁ * (ξ s) ^ θ₂) *
            ((4 * ((2 * energy P g φ₁t ψ₁t w₁t 0) / (P.k₂ - kernelMass g)) *
                ∫ r in (0 : ℝ)..s, (g r) ^ (1 / 2 : ℝ)) ^ θ₁ *
              (memoryConv (fun r ↦ (g r) ^ p) (fun r ↦ h1DerivL P.L (ψ₁t r)) s) ^ θ₂) := by
          rw [← Real.rpow_add hξs, hθ, Real.rpow_one]; exact mul_le_mul_of_nonneg_left hhalf hξs.le
      _ = ((4 * ((2 * energy P g φ₁t ψ₁t w₁t 0) / (P.k₂ - kernelMass g)) *
              ∫ r in (0 : ℝ)..s, (g r) ^ (1 / 2 : ℝ)) ^ θ₁ * (ξ s) ^ θ₁) *
            ((memoryConv (fun r ↦ (g r) ^ p) (fun r ↦ h1DerivL P.L (ψ₁t r)) s) ^ θ₂ *
              (ξ s) ^ θ₂) := by ring
      _ ≤ ((4 * M_bd + 1) ^ θ₁ * (B₀ + 1) ^ θ₁) *
            ((2 : ℝ) ^ θ₂ * (-energyDeriv P g ψ₁t s) ^ θ₂) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = c_cor * (-energyDeriv P g ψ₁t s) ^ (1 / (2 * p - 1)) := by dsimp only [c_cor, θ₂]; ring
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `p = 1` (`\eqref{e1s4}`)
    rintro rfl
    let c_cor : ℝ := 2
    let c_eff : ℝ := c_m * c_cor
    have hc_eff : 0 < c_eff := mul_pos hc_m zero_lt_two
    let lam : ℝ := k / (ξ 0 * c₂ + c_eff)
    let C₀ : ℝ := (ξ 0 * c₂ + c_eff) / c_eff
    have hξ0 := hA2.xi_pos 0 le_rfl
    have hden : 0 < ξ 0 * c₂ + c_eff := by positivity
    refine ⟨lam, div_pos hk hden, C₀, div_pos hden hc_eff, ?_⟩
    intro φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w hS
    obtain ⟨L, L', hL_eq, hL_has, hL_ineq⟩ := hLyap hS
    let φ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
    let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
    let w₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
    have hW := hS.toIsWeakSolution hA1.continuousOn
    have hterm2_p1 : ∀ s ≥ 0,
        ξ s * memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s ≤
          2 * (-energyDeriv P g ψ₁t s) := fun s hs ↦ by
      rw [memoryConv_def, ← intervalIntegral.integral_const_mul]
      have hu_cont : ContinuousOn (fun r ↦ ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2)
          (Icc 0 s) :=
        (continuousOn_const.sub ((h1DerivL P.L).continuous.comp_continuousOn
          (hW.cont_ψ.mono Icc_subset_Ici_self))).norm.pow 2
      have hg_int : IntervalIntegrable
          (fun r ↦ ξ s * (g (s - r) * ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2))
          volume 0 s := by
        have hg_sub : ContinuousOn (fun r ↦ g (s - r)) (Icc 0 s) :=
          hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
            fun _ hr ↦ sub_nonneg.mpr hr.2
        exact ((hg_sub.mul hu_cont).const_mul _).intervalIntegrable_of_Icc hs
      have hkd_int : IntervalIntegrable
          (fun r ↦ -kernelDeriv g (s - r) * ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2)
          volume 0 s := by
        have hkd : IntervalIntegrable (fun r ↦ -kernelDeriv g (s - r)) volume 0 s := by
          have h1 : IntervalIntegrable (fun r ↦ -kernelDeriv g r) volume 0 s :=
            (hA1.intervalIntegrable_kernelDeriv le_rfl hs).neg
          simpa only [sub_self, sub_zero] using (h1.comp_sub_left s).symm
        exact (hkd.smul_continuousOn (uIcc_of_le hs ▸ hu_cont)).congr fun _ _ ↦ smul_eq_mul _ _
      have hmono := intervalIntegral.integral_mono_on hs hg_int hkd_int fun r hr ↦ ?_
      · have hneg_mc : (∫ r in (0 : ℝ)..s,
            -kernelDeriv g (s - r) * ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2) =
            -memoryConv (kernelDeriv g) (fun r ↦ h1DerivL P.L (ψ₁t r)) s := by
          rw [memoryConv_def, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [hneg_mc] at hmono; rw [energyDeriv_def]
        linarith [mul_nonneg (hA1.nonneg s hs) (sq_nonneg ‖h1DerivL P.L (ψ₁t s)‖)]
      · have hsr : 0 ≤ s - r := sub_nonneg.mpr hr.2
        have ha2 : ξ (s - r) * g (s - r) ≤ -kernelDeriv g (s - r) := by
          have h := hA2.deriv_le (s - r) hsr
          rw [Real.rpow_one] at h
          linarith
        have h1 : ξ s * g (s - r) ≤ -kernelDeriv g (s - r) :=
          (mul_le_mul_of_nonneg_right (hA2.xi_antitone hsr hs (sub_le_self s hr.1))
            (hA1.nonneg _ hsr)).trans ha2
        calc ξ s * (g (s - r) * ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2)
            = (ξ s * g (s - r)) * ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2 := by ring
          _ ≤ (-kernelDeriv g (s - r)) *
                ‖h1DerivL P.L (ψ₁t s) - h1DerivL P.L (ψ₁t r)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hlin := linear_lyapunov_decay hk hc_eff hc₁ hc₂ ht₀ hA2.xi_pos hA2.xi_antitone
      hA2.xi_continuousOn hξ_deriv (fun _ hs ↦ hA2.kernelDeriv_xi_nonpos hs)
      (fun s hs ↦ energy_nonneg hA1 φ₁t ψ₁t w₁t hs)
      (antitoneOn_energy_strong hA1 hS)
      (fun _ hs ↦ hasDerivWithinAt_energy_strong hA1 hS hs)
      (fun s hs ↦ (hL_eq s hs).1) (fun s hs ↦ (hL_eq s hs).2) hL_has
      (fun s hs ↦ by
        have hs0 : 0 ≤ s := ht₀.le.trans hs
        have hξs := hA2.xi_pos s hs0
        have h1 := mul_le_mul_of_nonneg_left (hL_ineq s hs) hξs.le
        have h2 := hterm2_p1 s hs0
        calc ξ s * L' s
            ≤ ξ s * (-k * energy P g φ₁t ψ₁t w₁t s +
                c_m * memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s) := h1
          _ = -k * (ξ s * energy P g φ₁t ψ₁t w₁t s) +
                c_m * (ξ s * memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s) := by ring
          _ ≤ -k * (ξ s * energy P g φ₁t ψ₁t w₁t s) +
                c_m * (c_cor * (-energyDeriv P g ψ₁t s)) := by
              linarith [mul_le_mul_of_nonneg_left h2 hc_m.le]
          _ = -k * (ξ s * energy P g φ₁t ψ₁t w₁t s) - c_eff * energyDeriv P g ψ₁t s := by
              dsimp only [c_eff]; ring)
    exact hlin.2.2
  · -- Part 2: `1 < p < 3 / 2` (`\eqref{e2s4}`)
    intro hp_gt1 E₀_bd hE₀_bd
    obtain ⟨c_cor, hc_cor, hcor⟩ := hcor_bd E₀_bd hE₀_bd
    let α : ℝ := 2 * p - 2
    have hα : 0 < α := by dsimp only [α]; linarith
    have hα1 : α + 1 = 2 * p - 1 := by dsimp only [α]; ring
    let c_eff : ℝ := c_m * c_cor
    have hc_eff : 0 < c_eff := mul_pos hc_m hc_cor
    let C : ℝ := nonlinearDecayConst α k c_eff c₂ E₀_bd (ξ 0)
    have hξ0 := hA2.xi_pos 0 le_rfl
    refine ⟨C, nonlinearDecayConst_pos hα hk hc_eff hc₂ hE₀_bd hξ0, ?_⟩
    intro φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w hS hE0
    obtain ⟨L, L', hL_eq, hL_has, hL_ineq⟩ := hLyap hS
    let φ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
    let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
    let w₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
    have hdecay := nonlinear_lyapunov_decay_bound hα hk hc_eff hc₁ hc₂ ht₀ hE₀_bd hE0
      hA2.xi_pos hA2.xi_antitone hA2.xi_continuousOn hξ_deriv
      (fun _ hs ↦ hA2.kernelDeriv_xi_nonpos hs)
      (fun s hs ↦ energy_nonneg hA1 φ₁t ψ₁t w₁t hs)
      (antitoneOn_energy_strong hA1 hS)
      (fun _ hs ↦ hasDerivWithinAt_energy_strong hA1 hS hs)
      (fun s hs ↦ energyDeriv_nonpos hA1 ψ₁t hs)
      (fun s hs ↦ (hL_eq s hs).1) (fun s hs ↦ (hL_eq s hs).2) hL_has
      (fun s hs ↦ by
        have hs0 : 0 ≤ s := ht₀.le.trans hs
        have hξs := hA2.xi_pos s hs0
        have h1 := mul_le_mul_of_nonneg_left (hL_ineq s hs) hξs.le
        have h2 := hcor hS hE0 s hs0
        rw [← hα1] at h2
        calc ξ s * L' s
            ≤ ξ s * (-k * energy P g φ₁t ψ₁t w₁t s +
                c_m * memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s) := h1
          _ = -k * (ξ s * energy P g φ₁t ψ₁t w₁t s) +
                c_m * (ξ s * memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s) := by ring
          _ ≤ -k * (ξ s * energy P g φ₁t ψ₁t w₁t s) +
                c_m * (c_cor * (-energyDeriv P g ψ₁t s) ^ (1 / (α + 1))) := by
              linarith [mul_le_mul_of_nonneg_left h2 hc_m.le]
          _ = -k * (ξ s * energy P g φ₁t ψ₁t w₁t s) +
                c_eff * (-energyDeriv P g ψ₁t s) ^ (1 / (α + 1)) := by
              dsimp only [c_eff]; ring)
    intro t ht
    have hbd := hdecay t ht
    rw [hα1] at hbd
    exact hbd
  · -- Part 3: Improved optimal decay `\eqref{e4s4}` under `\eqref{e3s4}`
    intro hp_gt1 hint_tail E₀_bd hE₀_bd
    obtain ⟨c_cor, hc_cor, hcor⟩ := hcor_bd E₀_bd hE₀_bd
    let α₁ : ℝ := 2 * p - 2
    have hα₁ : 0 < α₁ := by dsimp only [α₁]; linarith
    have hα₁1 : α₁ + 1 = 2 * p - 1 := by dsimp only [α₁]; ring
    let c_eff₁ : ℝ := c_m * c_cor
    have hc_eff₁ : 0 < c_eff₁ := mul_pos hc_m hc_cor
    let C₁ : ℝ := nonlinearDecayConst α₁ k c_eff₁ c₂ E₀_bd (ξ 0)
    have hξ0 := hA2.xi_pos 0 le_rfl
    have hC₁ : 0 < C₁ :=
      nonlinearDecayConst_pos hα₁ hk hc_eff₁ hc₂ hE₀_bd hξ0
    let M_tail : ℝ :=
      ∫ r in Ioi t₀, (1 / (1 + ∫ s in t₀..r, (ξ s) ^ (2 * p - 1))) ^ (1 / (2 * p - 2))
    let M_int : ℝ := t₀ * E₀_bd + C₁ * M_tail
    have hM_tail_nn : 0 ≤ M_tail := setIntegral_nonneg measurableSet_Ioi fun r (hr : t₀ < r) ↦ by
      have hi : 0 ≤ ∫ s in t₀..r, (ξ s) ^ (2 * p - 1) :=
        intervalIntegral.integral_nonneg hr.le fun s hs ↦
          Real.rpow_nonneg (hA2.xi_pos s (ht₀.le.trans hs.1)).le (2 * p - 1)
      exact Real.rpow_nonneg (div_nonneg zero_le_one (by linarith only [hi])) _
    have hM_int : 0 ≤ M_int := by positivity
    let η_max : ℝ := 8 / (P.k₂ - kernelMass g) * M_int + 1
    let c_jen : ℝ := η_max ^ ((p - 1) / p) * ((ξ 0) ^ (p - 1) * 2) ^ (1 / p)
    have hk₂ : 0 < P.k₂ - kernelMass g := sub_pos.mpr hA1.kernelMass_lt
    have hp_pos : 0 < p := by linarith
    have hη_max : 0 < η_max := by positivity
    have hc_jen : 0 < c_jen := by positivity
    let α₂ : ℝ := p - 1
    have hα₂ : 0 < α₂ := by dsimp only [α₂]; linarith
    have hα₂1 : α₂ + 1 = p := by dsimp only [α₂]; ring
    let c_eff₂ : ℝ := c_m * c_jen
    have hc_eff₂ : 0 < c_eff₂ := mul_pos hc_m hc_jen
    let C₂ : ℝ := nonlinearDecayConst α₂ k c_eff₂ c₂ E₀_bd (ξ 0)
    refine ⟨C₂, nonlinearDecayConst_pos hα₂ hk hc_eff₂ hc₂ hE₀_bd hξ0, ?_⟩
    intro φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w hS hE0
    obtain ⟨L, L', hL_eq, hL_has, hL_ineq⟩ := hLyap hS
    let φ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
    let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
    let w₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
    have hE_cont : ContinuousOn (energy P g φ₁t ψ₁t w₁t) (Ici 0) := fun _ hs ↦
      (hasDerivWithinAt_energy_strong hA1 hS hs).continuousWithinAt
    have hE_anti := antitoneOn_energy_strong hA1 hS
    have hE_nn : ∀ s ≥ 0, 0 ≤ energy P g φ₁t ψ₁t w₁t s := fun s hs ↦
      energy_nonneg hA1 φ₁t ψ₁t w₁t hs
    have hdecay1 := nonlinear_lyapunov_decay_bound hα₁ hk hc_eff₁ hc₁ hc₂ ht₀ hE₀_bd hE0
      hA2.xi_pos hA2.xi_antitone hA2.xi_continuousOn hξ_deriv
      (fun _ hs ↦ hA2.kernelDeriv_xi_nonpos hs)
      hE_nn hE_anti (fun _ hs ↦ hasDerivWithinAt_energy_strong hA1 hS hs)
      (fun s hs ↦ energyDeriv_nonpos hA1 ψ₁t hs)
      (fun s hs ↦ (hL_eq s hs).1) (fun s hs ↦ (hL_eq s hs).2) hL_has
      (fun s hs ↦ by
        have hs0 : 0 ≤ s := ht₀.le.trans hs
        have hξs := hA2.xi_pos s hs0
        have h1 := mul_le_mul_of_nonneg_left (hL_ineq s hs) hξs.le
        have h2 := hcor hS hE0 s hs0
        rw [← hα₁1] at h2
        calc ξ s * L' s
            ≤ ξ s * (-k * energy P g φ₁t ψ₁t w₁t s +
                c_m * memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s) := h1
          _ = -k * (ξ s * energy P g φ₁t ψ₁t w₁t s) +
                c_m * (ξ s * memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s) := by ring
          _ ≤ -k * (ξ s * energy P g φ₁t ψ₁t w₁t s) +
                c_m * (c_cor * (-energyDeriv P g ψ₁t s) ^ (1 / (α₁ + 1))) := by
              linarith [mul_le_mul_of_nonneg_left h2 hc_m.le]
          _ = -k * (ξ s * energy P g φ₁t ψ₁t w₁t s) +
                c_eff₁ * (-energyDeriv P g ψ₁t s) ^ (1 / (α₁ + 1)) := by
              dsimp only [c_eff₁]; ring)
    have hE_int_bd : ∀ t ≥ 0, (∫ r in (0 : ℝ)..t, energy P g φ₁t ψ₁t w₁t r) ≤ M_int := by
      have hM_le :
          (∫ t in Ioi t₀, (1 / (1 + ∫ r in t₀..t, (ξ r) ^ (α₁ + 1))) ^ (1 / α₁)) ≤ M_tail := by
        dsimp only [M_tail]
        rw [hα₁1]
      have h1 := integral_energy_le_of_rpow_decay hC₁ hα₁ ht₀ hE_cont hE_nn hE_anti
        hA2.xi_pos hA2.xi_continuousOn hdecay1
        (by simpa only [hα₁1] using hint_tail) hM_le
      intro t ht
      calc (∫ r in (0 : ℝ)..t, energy P g φ₁t ψ₁t w₁t r)
          ≤ t₀ * energy P g φ₁t ψ₁t w₁t 0 + C₁ * M_tail := h1 t ht
        _ ≤ t₀ * E₀_bd + C₁ * M_tail :=
            by linarith [mul_le_mul_of_nonneg_left hE0 ht₀.le]
        _ = M_int := rfl
    obtain ⟨_, hjen⟩ := xi_mul_memoryConv_jensen_le hA1 hA2 hp_gt1 hM_int
      (hS.toIsWeakSolution hA1.continuousOn).cont_ψ hE_cont hE_anti hE_int_bd
    have hdecay2 := nonlinear_lyapunov_decay_bound hα₂ hk hc_eff₂ hc₁ hc₂ ht₀ hE₀_bd hE0
      hA2.xi_pos hA2.xi_antitone hA2.xi_continuousOn hξ_deriv
      (fun _ hs ↦ hA2.kernelDeriv_xi_nonpos hs)
      hE_nn hE_anti (fun _ hs ↦ hasDerivWithinAt_energy_strong hA1 hS hs)
      (fun s hs ↦ energyDeriv_nonpos hA1 ψ₁t hs)
      (fun s hs ↦ (hL_eq s hs).1) (fun s hs ↦ (hL_eq s hs).2) hL_has
      (fun s hs ↦ by
        have hs0 : 0 ≤ s := ht₀.le.trans hs
        have hξs := hA2.xi_pos s hs0
        have h1 := mul_le_mul_of_nonneg_left (hL_ineq s hs) hξs.le
        have h2 : ξ s * memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s ≤
            c_jen * (-energyDeriv P g ψ₁t s) ^ (1 / (α₂ + 1)) := by
          rw [hα₂1]
          exact hjen s hs0
        calc ξ s * L' s
            ≤ ξ s * (-k * energy P g φ₁t ψ₁t w₁t s +
                c_m * memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s) := h1
          _ = -k * (ξ s * energy P g φ₁t ψ₁t w₁t s) +
                c_m * (ξ s * memoryConv g (fun r ↦ h1DerivL P.L (ψ₁t r)) s) := by ring
          _ ≤ -k * (ξ s * energy P g φ₁t ψ₁t w₁t s) +
                c_m * (c_jen * (-energyDeriv P g ψ₁t s) ^ (1 / (α₂ + 1))) := by
              linarith [mul_le_mul_of_nonneg_left h2 hc_m.le]
          _ = -k * (ξ s * energy P g φ₁t ψ₁t w₁t s) +
                c_eff₂ * (-energyDeriv P g ψ₁t s) ^ (1 / (α₂ + 1)) := by
              dsimp only [c_eff₂]; ring)
    intro t ht
    have hbd := hdecay2 t ht
    rw [hα₂1] at hbd
    exact hbd

/-- **Theorem 4.1 (Weak Solutions)** (`\label{t1s4}`, `\eqref{e1's4}`, `\eqref{e1s4}`,
`\eqref{e2s4}`, `\eqref{e3s4}`, `\eqref{e4s4}`, `main.tex:646-783`):
For any weak solution `(φ, ψ, w)` with `(φ₀, φ₁) ∈ H¹₀(0, L) × L²(0, L)` and
`(ψ₀, ψ₁), (w₀, w₁) ∈ H¹_*(0, L) × L²_*(0, L)` in the equal wave-speed regime (`k₁ / ρ₁ = k₂ / ρ₂`
and `k₁ = k₃`) with `l ≤ lyapunovSmallLThreshold P g` and `t₀ > 0`, the three general decay
estimates `\eqref{e1s4}`, `\eqref{e2s4}`, and `\eqref{e4s4}` hold for all `t > t₀`. -/
theorem equalSpeed_decay {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    (hEqual : P.EqualWaveSpeeds) (hl : P.l ≤ lyapunovSmallLThreshold P g)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (p = 1 →
      ∃ lam > 0,
        ∀ {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
          {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
          {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
          {φ ψ w : ℝ → SpaceH1 P.L},
          IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w →
          ∃ C > 0, ∀ t > t₀,
            energy P g φ ψ w t ≤ C * Real.exp (-lam * ∫ s in t₀..t, ξ s)) ∧
    (1 < p →
      ∀ {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
        {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
        {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
        {φ ψ w : ℝ → SpaceH1 P.L},
        IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w →
        ∃ C > 0, ∀ t > t₀,
          energy P g φ ψ w t ≤
            C * (1 / (1 + ∫ s in t₀..t, (ξ s) ^ (2 * p - 1))) ^ (1 / (2 * p - 2))) ∧
    (1 < p →
      IntegrableOn
        (fun t ↦ (1 / (1 + ∫ s in t₀..t, (ξ s) ^ (2 * p - 1))) ^ (1 / (2 * p - 2))) (Ioi t₀) →
      ∀ {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
        {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
        {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
        {φ ψ w : ℝ → SpaceH1 P.L},
        IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w →
        ∃ C > 0, ∀ t > t₀,
          energy P g φ ψ w t ≤
            C * (1 / (1 + ∫ s in t₀..t, (ξ s) ^ p)) ^ (1 / (p - 1))) := by
  obtain ⟨hS1, hS2, hS3⟩ := equalSpeed_decay_strong hA1 hA2 hEqual hl ht₀
  refine ⟨?_, ?_, ?_⟩
  · intro hp1
    obtain ⟨lam, hlam, C₀, hC₀, hdec⟩ := hS1 hp1
    refine ⟨lam, hlam, fun {φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w} hW ↦ ?_⟩
    obtain ⟨hgal, hconv⟩ := exists_galerkin_strongSolution_approx hA1 hW
    let Y₀ := initialModalState P φ₀ φ₁ ψ₀ ψ₁ w₀ w₁
    let EN : ℕ → ℝ → ℝ := fun N t ↦
      energy P g (fun τ ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N τ))
        (fun τ ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N τ))
        (fun τ ↦ h2ToH1L P.L (galerkinW P g Y₀ N τ)) t
    have hEN_lim : ∀ t ≥ 0, Tendsto (fun N ↦ EN N t) atTop (nhds (energy P g φ ψ w t)) :=
      fun t ht ↦ ((hconv t ht).2.2.2).tendsto_at ⟨ht, le_rfl⟩
    have hE0_nn : 0 ≤ energy P g φ ψ w 0 := energy_nonneg hA1 φ ψ w le_rfl
    refine ⟨C₀ * (energy P g φ ψ w 0 + 1), by positivity, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := ht₀.le.trans ht.le
    have hlim_rhs : Tendsto (fun N ↦ C₀ * EN N 0 * Real.exp (-lam * ∫ s in t₀..t, ξ s)) atTop
        (nhds (C₀ * energy P g φ ψ w 0 * Real.exp (-lam * ∫ s in t₀..t, ξ s))) :=
      ((hEN_lim 0 le_rfl).const_mul C₀).mul_const _
    have hle1 : energy P g φ ψ w t ≤
        C₀ * energy P g φ ψ w 0 * Real.exp (-lam * ∫ s in t₀..t, ξ s) :=
      le_of_tendsto_of_tendsto (hEN_lim t ht0) hlim_rhs
        (Eventually.of_forall fun N ↦ hdec (hgal N) t ht.le)
    have hle2 : C₀ * energy P g φ ψ w 0 * Real.exp (-lam * ∫ s in t₀..t, ξ s) ≤
        C₀ * (energy P g φ ψ w 0 + 1) * Real.exp (-lam * ∫ s in t₀..t, ξ s) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hC₀.le) (Real.exp_nonneg _)
    exact hle1.trans hle2
  · intro hp_gt1 φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w hW
    obtain ⟨hgal, hconv⟩ := exists_galerkin_strongSolution_approx hA1 hW
    let Y₀ := initialModalState P φ₀ φ₁ ψ₀ ψ₁ w₀ w₁
    let EN : ℕ → ℝ → ℝ := fun N t ↦
      energy P g (fun τ ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N τ))
        (fun τ ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N τ))
        (fun τ ↦ h2ToH1L P.L (galerkinW P g Y₀ N τ)) t
    have hEN_lim : ∀ t ≥ 0, Tendsto (fun N ↦ EN N t) atTop (nhds (energy P g φ ψ w t)) :=
      fun t ht ↦ ((hconv t ht).2.2.2).tendsto_at ⟨ht, le_rfl⟩
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hEN_lim 0 le_rfl) 1 zero_lt_one
    let E₀_bd : ℝ := energy P g φ ψ w 0 + 1
    have hE₀_bd : 0 ≤ E₀_bd := by linarith [energy_nonneg hA1 φ ψ w le_rfl]
    have hEN0_le : ∀ N ≥ N₀, EN N 0 ≤ E₀_bd := fun N hN ↦ by
      have hd := Real.dist_eq (EN N 0) (energy P g φ ψ w 0) ▸ hN₀ N hN
      linarith [(abs_lt.mp hd).2]
    obtain ⟨C, hC, hdec⟩ := hS2 hp_gt1 E₀_bd hE₀_bd
    refine ⟨C, hC, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := ht₀.le.trans ht.le
    refine le_of_tendsto_of_tendsto (hEN_lim t ht0) tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    exact hdec (hgal N) (hEN0_le N hN) t ht.le
  · intro hp_gt1 hint_tail φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w hW
    obtain ⟨hgal, hconv⟩ := exists_galerkin_strongSolution_approx hA1 hW
    let Y₀ := initialModalState P φ₀ φ₁ ψ₀ ψ₁ w₀ w₁
    let EN : ℕ → ℝ → ℝ := fun N t ↦
      energy P g (fun τ ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N τ))
        (fun τ ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N τ))
        (fun τ ↦ h2ToH1L P.L (galerkinW P g Y₀ N τ)) t
    have hEN_lim : ∀ t ≥ 0, Tendsto (fun N ↦ EN N t) atTop (nhds (energy P g φ ψ w t)) :=
      fun t ht ↦ ((hconv t ht).2.2.2).tendsto_at ⟨ht, le_rfl⟩
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hEN_lim 0 le_rfl) 1 zero_lt_one
    let E₀_bd : ℝ := energy P g φ ψ w 0 + 1
    have hE₀_bd : 0 ≤ E₀_bd := by linarith [energy_nonneg hA1 φ ψ w le_rfl]
    have hEN0_le : ∀ N ≥ N₀, EN N 0 ≤ E₀_bd := fun N hN ↦ by
      have hd := Real.dist_eq (EN N 0) (energy P g φ ψ w 0) ▸ hN₀ N hN
      linarith [(abs_lt.mp hd).2]
    obtain ⟨C, hC, hdec⟩ := hS3 hp_gt1 hint_tail E₀_bd hE₀_bd
    refine ⟨C, hC, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := ht₀.le.trans ht.le
    refine le_of_tendsto_of_tendsto (hEN_lim t ht0) tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    exact hdec (hgal N) (hEN0_le N hN) t ht.le

/-! ### 4. Remarks 4.1 & 4.2 (`\label{r1s4}`, `main.tex:668-674`) -/

/-- **Remark 4.1** (`\label{r1s4}`, `main.tex:668-671`): under `\eqref{e2s4}` and `\eqref{e3s4}`,
the energy `E(t)` is integrable on `(0, ∞)` (`∫_0^{+∞} E(t) dt < +∞`). -/
theorem equalSpeed_energy_integrableOn {P : BresseParams} {g ξ : ℝ → ℝ} {p C t₀ : ℝ}
    (hA1 : RelaxationHypA1 P g) (ht₀ : 0 < t₀)
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hE_cont : ContinuousOn (energy P g φ ψ w) (Ici 0))
    (hdecay : ∀ t > t₀,
      energy P g φ ψ w t ≤
        C * (1 / (1 + ∫ s in t₀..t, (ξ s) ^ (2 * p - 1))) ^ (1 / (2 * p - 2)))
    (hint_tail : IntegrableOn
      (fun t ↦ (1 / (1 + ∫ s in t₀..t, (ξ s) ^ (2 * p - 1))) ^ (1 / (2 * p - 2))) (Ioi t₀)) :
    IntegrableOn (energy P g φ ψ w) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 t₀ ∪ Ioi t₀ := (Ioc_union_Ioi_eq_Ioi ht₀.le).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · exact (hE_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₀.le |>.1
  · refine (hint_tail.const_mul C).mono'
      ((hE_cont.mono (Ioi_subset_Ici ht₀.le)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : t₀ < t)
    rw [Real.norm_of_nonneg (energy_nonneg hA1 φ ψ w (ht₀.le.trans ht.le))]
    exact hdecay t ht

/-- **Remark 4.1 (Weak Solution Form)** (`\label{r1s4}`, `main.tex:668-671`): along any
equal-speed weak solution under `(A1)`, `(A2)` (`1 < p < 3 / 2`), small `l`, and `\eqref{e3s4}`,
the energy `E(t)` is integrable on `(0, ∞)`. -/
theorem equalSpeed_weak_energy_integrableOn {P : BresseParams} {g ξ : ℝ → ℝ} {p t₀ : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    (hEqual : P.EqualWaveSpeeds) (hl : P.l ≤ lyapunovSmallLThreshold P g)
    (hp_gt1 : 1 < p) (ht₀ : 0 < t₀)
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    (hint_tail : IntegrableOn
      (fun t ↦ (1 / (1 + ∫ s in t₀..t, (ξ s) ^ (2 * p - 1))) ^ (1 / (2 * p - 2))) (Ioi t₀)) :
    IntegrableOn (energy P g φ ψ w) (Ioi 0) := by
  obtain ⟨_, h2, _⟩ := equalSpeed_decay hA1 hA2 hEqual hl ht₀
  obtain ⟨C, _, hdec⟩ := h2 hp_gt1 hW
  obtain ⟨hS_N, hconv⟩ := exists_galerkin_strongSolution_approx hA1 hW
  have hE_cont : ContinuousOn (energy P g φ ψ w) (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
    have hc := (hconv (t + 1) (by linarith)).2.2.2.continuousOn
      (Frequently.of_forall fun N s hs ↦
        (hasDerivWithinAt_energy_strong hA1 (hS_N N) hs.1).continuousWithinAt.mono
          Icc_subset_Ici_self)
    have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, show t < t + 1 by linarith,
        fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
    exact (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem
  exact equalSpeed_energy_integrableOn hA1 ht₀ hE_cont hdec hint_tail

/-- **Remark 4.2** (`main.tex:672-674`): the smallness threshold `lyapunovSmallLThreshold P g` is
strictly positive, and for fixed `(L, k₁, k₂, k₃, ρ₁, ρ₂)` the curvature parameter `l > 0` can be
taken arbitrarily small (`P.withCurvature l hl`), reducing the Bresse couplings `l (w_x - l φ)` and
`l (φ_x + ψ + l w)` to the Timoshenko limit `l → 0⁺`. -/
theorem equalSpeed_timoshenko_limit {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) :
    0 < lyapunovSmallLThreshold P g ∧
      ∀ l : ℝ, ∀ hl : 0 < l, l ≤ lyapunovSmallLThreshold P g →
        (P.withCurvature l hl).l ≤ lyapunovSmallLThreshold (P.withCurvature l hl) g := by
  refine ⟨lyapunovSmallLThreshold_pos hA1, fun l hl hle ↦ ?_⟩
  rw [lyapunovSmallLThreshold_withCurvature, BresseParams.withCurvature_l]
  exact hle

/-! ### 5. Example 4.1 (`\label{ex1s4}`, `main.tex:784-793`) -/

/-- Relaxation kernel `g(t) = a / (1 + t)^q` (`q > 2`, `a > 0`) from **Example 4.1**
(`\label{ex1s4}`, `main.tex:785`). -/
noncomputable def example41_kernel (a q t : ℝ) : ℝ := a / (1 + t) ^ q

lemma example41_kernel_def (a q t : ℝ) : example41_kernel a q t = a / (1 + t) ^ q := by rfl

/-- Verification of `(A1)` for `g(t) = a / (1 + t)^q` (`q > 2`, `0 < a < (q - 1) k₂`). -/
theorem example41_relaxationHypA1 {P : BresseParams} {a q : ℝ} (hq : 2 < q) (ha : 0 < a)
    (ha_small : a < (q - 1) * P.k₂) :
    RelaxationHypA1 P (example41_kernel a q) := by
  have hq1 : 0 < q - 1 := by linarith
  have hq_pos : 0 < q := by linarith
  have hak₂ : a / (q - 1) < P.k₂ := (div_lt_iff₀ hq1).mpr (by linarith)
  have hd_on : ∀ t ≥ (0 : ℝ), HasDerivAt (example41_kernel a q)
      (-q * a * (1 + t) ^ (-q - 1)) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith
    have h0 := (((hasDerivAt_id t).const_add 1).rpow_const (p := -q) (Or.inl h1t.ne')).const_mul a
    refine (h0.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with τ (hτ : -1 < τ)
      dsimp only [example41_kernel]
      simp only [id_eq]
      rw [Real.rpow_neg (by linarith : 0 ≤ 1 + τ), div_eq_mul_inv]
    · simp only [id_eq, one_mul]; ring
  have hcont_Ici : ContinuousOn (example41_kernel a q) (Ici 0) := fun t ht ↦
    (hd_on t ht).continuousAt.continuousWithinAt
  have hF_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ -(a / (q - 1)) * (1 + τ) ^ (1 - q))
      (example41_kernel a q t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith
    have h0 := (((hasDerivAt_id t).const_add 1).rpow_const (p := 1 - q) (Or.inl h1t.ne')).const_mul
      (-(a / (q - 1)))
    refine h0.congr_deriv ?_
    simp only [id_eq, one_mul, example41_kernel_def]
    have hexp : 1 - q - 1 = -q := by ring
    rw [hexp, Real.rpow_neg h1t.le, div_eq_mul_inv]
    field_simp [hq1.ne']; ring
  have hF_tend : Tendsto (fun τ : ℝ ↦ -(a / (q - 1)) * (1 + τ) ^ (1 - q)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun τ : ℝ ↦ (1 + τ) ^ (1 - q)) atTop (𝓝 0) := by
      have harg : Tendsto (fun τ : ℝ ↦ 1 + τ) atTop atTop :=
        tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun _ hx ↦ by linarith⟩
      have h1 : Tendsto (fun τ : ℝ ↦ (1 + τ) ^ (-(q - 1))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hq1).comp harg
      simpa only [show -(q - 1) = 1 - q by ring] using h1
    simpa using hpow.const_mul (-(a / (q - 1)))
  have hint : IntegrableOn (example41_kernel a q) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (a / (q - 1)) 0
      (b := fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp
        ((hcont_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (Nat.cast_nonneg n)))
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have heq : ∫ s in (0 : ℝ)..n, ‖example41_kernel a q s‖ =
        ∫ s in (0 : ℝ)..n, example41_kernel a q s := by
      refine intervalIntegral.integral_congr fun s hs ↦ Real.norm_of_nonneg ?_
      rw [uIcc_of_le hn] at hs
      dsimp only [example41_kernel]
      exact div_nonneg ha.le (Real.rpow_nonneg (by linarith [hs.1]) _)
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ by rw [uIcc_of_le hn] at hx; exact hF_deriv x hx.1)
      ((hcont_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hn)]
    simp only [add_zero, Real.one_rpow, mul_one]
    have hnn : 0 ≤ (a / (q - 1)) * (1 + (n : ℝ)) ^ (1 - q) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    linarith
  have htot : ∫ s in Ioi (0 : ℝ), example41_kernel a q s = a / (q - 1) := by
    have h1 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x hx ↦ hF_deriv x hx) hint hF_tend
    simpa using h1
  refine
    { zero_pos := by rw [example41_kernel_def]; simp [ha]
      nonneg := fun t (ht : 0 ≤ t) ↦ by
        rw [example41_kernel_def]
        exact div_nonneg ha.le (Real.rpow_nonneg (by linarith) _)
      differentiableOn := fun t (ht : 0 ≤ t) ↦
        (hd_on t ht).differentiableAt.differentiableWithinAt
      antitone := fun s (hs : 0 ≤ s) t _ hst ↦ by
        rw [example41_kernel_def, example41_kernel_def]
        exact div_le_div_of_nonneg_left ha.le (Real.rpow_pos_of_pos (by linarith) q)
          (Real.rpow_le_rpow (by linarith) (by linarith) hq_pos.le)
      integrable := hint
      total_lt := htot ▸ hak₂ }

/-- Verification of `(A2)` for `g(t) = a / (1 + t)^q` (`q > 2`, `a > 0`) with constant rate
`ξ(t) = q / a^{1 / q}` and exponent `p = (q + 1) / q ∈ (1, 3 / 2)` (`main.tex:787-789`). -/
theorem example41_relaxationHypA2 {a q : ℝ} (hq : 2 < q) (ha : 0 < a) :
    RelaxationHypA2 (example41_kernel a q) (fun _ ↦ q / a ^ (1 / q)) ((q + 1) / q) := by
  have hq_pos : 0 < q := by linarith
  have ha_pow : 0 < a ^ (1 / q) := Real.rpow_pos_of_pos ha _
  refine
    { p_ge_one := by rw [le_div_iff₀ hq_pos]; linarith
      p_lt_three_halves := by rw [div_lt_iff₀ hq_pos]; linarith
      xi_pos := fun _ _ ↦ div_pos hq_pos ha_pow
      xi_differentiableOn := differentiableOn_const _
      xi_antitone := antitoneOn_const
      deriv_le := fun t (ht : 0 ≤ t) ↦ ?_ }
  have h1t : 0 < 1 + t := by linarith
  have hderiv : kernelDeriv (example41_kernel a q) t = -a * q * (1 + t) ^ (-q - 1) := by
    rw [kernelDeriv_def]
    have heq : example41_kernel a q = fun r ↦ a / (1 + r) ^ q :=
      funext (example41_kernel_def a q)
    rw [heq]
    have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 t := (hasDerivAt_id t).const_add 1
    have hd2 : HasDerivAt (fun r : ℝ ↦ (1 + r) ^ q) (1 * q * (1 + t) ^ (q - 1)) t :=
      hd1.rpow_const (Or.inl h1t.ne')
    have hd3 := (hasDerivAt_const t a).div hd2 (Real.rpow_pos_of_pos h1t q).ne'
    change derivWithin ((fun _ ↦ a) / fun r ↦ (1 + r) ^ q) (Ici 0) t =
      -a * q * (1 + t) ^ (-q - 1)
    rw [hd3.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht), zero_mul, zero_sub]
    have hpow_sub : (1 + t) ^ (q - 1) / ((1 + t) ^ q) ^ 2 = (1 + t) ^ (-q - 1) := by
      rw [← Real.rpow_natCast ((1 + t) ^ q) 2, ← Real.rpow_mul h1t.le,
        ← Real.rpow_sub h1t]; ring_nf
    calc -(a * (1 * q * (1 + t) ^ (q - 1))) / ((1 + t) ^ q) ^ 2
        = -a * q * ((1 + t) ^ (q - 1) / ((1 + t) ^ q) ^ 2) := by ring
      _ = -a * q * (1 + t) ^ (-q - 1) := by rw [hpow_sub]
  rw [hderiv, example41_kernel_def]
  have ha_cancel : a ^ (1 / q) ≠ 0 := ha_pow.ne'
  have h1t_pow : (1 + t) ^ (-q - 1) = ((1 + t) ^ (q + 1))⁻¹ := by
    rw [show -q - 1 = -(q + 1) by ring, Real.rpow_neg h1t.le]
  have hq_exp : q * ((q + 1) / q) = q + 1 := by field_simp [hq_pos.ne']
  have hbase_id : (q / a ^ (1 / q)) * (a / (1 + t) ^ q) ^ ((q + 1) / q) =
      a * q * ((1 + t) ^ (q + 1))⁻¹ := by
    rw [Real.div_rpow ha.le (Real.rpow_nonneg h1t.le q), ← Real.rpow_mul h1t.le, hq_exp,
      show (q + 1) / q = 1 + 1 / q by field_simp [hq_pos.ne'],
      Real.rpow_add ha, Real.rpow_one, div_eq_mul_inv]
    field_simp [ha_cancel]
  simp only [h1t_pow, neg_mul, hbase_id, le_rfl]

/-- Verification of the integrability condition `\eqref{e3s4}` for **Example 4.1** (`main.tex:790`):
for `q > 2` and `p = (q + 1) / q`, `1 / (2p - 2) = q / 2 > 1`, so
`∫_{t₀}^{+∞} (1 / (1 + ∫_{t₀}^t ξ^{2p - 1}(s) ds))^{1 / (2p - 2)} dt < +∞`. -/
theorem example41_integrability_cond {a q t₀ : ℝ} (hq : 2 < q) (ha : 0 < a) (_ht₀ : 0 < t₀) :
    let ξ : ℝ → ℝ := fun _ ↦ q / a ^ (1 / q)
    let p : ℝ := (q + 1) / q
    IntegrableOn
      (fun t ↦ (1 / (1 + ∫ s in t₀..t, (ξ s) ^ (2 * p - 1))) ^ (1 / (2 * p - 2))) (Ioi t₀) := by
  dsimp only
  have hq_pos : 0 < q := by linarith
  have hq2 : 0 < q / 2 - 1 := by linarith
  have ha_pow : 0 < a ^ (1 / q) := Real.rpow_pos_of_pos ha _
  let ξ₀ : ℝ := q / a ^ (1 / q)
  have hξ₀ : 0 < ξ₀ := div_pos hq_pos ha_pow
  let p : ℝ := (q + 1) / q
  let c : ℝ := ξ₀ ^ (2 * p - 1)
  have hc : 0 < c := Real.rpow_pos_of_pos hξ₀ _
  have hexp : (1 : ℝ) / (2 * p - 2) = q / 2 := by
    dsimp only [p]; field_simp [hq_pos.ne']; ring
  let g₀ : ℝ → ℝ := fun t ↦ (1 + c * (t - t₀)) ^ (-(q / 2))
  have hg₀_cont : ContinuousOn g₀ (Ici t₀) := by
    refine (continuousOn_const.fun_add (continuousOn_const.fun_mul
      (continuousOn_id.fun_sub continuousOn_const))).rpow_const fun t (ht : t₀ ≤ t) ↦ Or.inl ?_
    dsimp only [id_eq]
    have hnn : 0 ≤ c * (t - t₀) := mul_nonneg hc.le (sub_nonneg.mpr ht)
    linarith
  have hF_deriv : ∀ t ≥ t₀,
      HasDerivAt (fun τ ↦ -(1 / (c * (q / 2 - 1))) * (1 + c * (τ - t₀)) ^ (1 - q / 2))
        (g₀ t) t := fun t ht ↦ by
    have hpos : 0 < 1 + c * (t - t₀) := by
      have hnn : 0 ≤ c * (t - t₀) := mul_nonneg hc.le (sub_nonneg.mpr ht)
      linarith
    have hbase : HasDerivAt (fun τ ↦ 1 + c * (τ - t₀)) (c * 1) t := by
      simpa using (((hasDerivAt_id t).sub_const t₀).const_mul c).const_add 1
    have h0 := (hbase.rpow_const (p := 1 - q / 2) (Or.inl hpos.ne')).const_mul
      (-(1 / (c * (q / 2 - 1))))
    refine h0.congr_deriv ?_
    dsimp only [g₀]
    have hexp1 : 1 - q / 2 - 1 = -(q / 2) := by ring
    rw [hexp1]
    have hcoeff : -(1 / (c * (q / 2 - 1))) * (c * 1) * (1 - q / 2) = 1 := by
      field_simp [hc.ne', hq2.ne']; ring
    rw [← mul_assoc, ← mul_assoc, hcoeff, one_mul]
  have hint_g₀ : IntegrableOn g₀ (Ioi t₀) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / (c * (q / 2 - 1))) t₀
      (b := fun n : ℕ ↦ t₀ + n)
      (fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by linarith [Nat.cast_nonneg (α := ℝ) n])).mp
        ((hg₀_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
          (by linarith [Nat.cast_nonneg (α := ℝ) n])))
      (tendsto_atTop.mpr fun b ↦
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop (b - t₀)).mono fun _ hn ↦ by linarith)
      (Eventually.of_forall fun n ↦ ?_)
    have hn : t₀ ≤ t₀ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have heq : ∫ s in t₀..(t₀ + n), ‖g₀ s‖ = ∫ s in t₀..(t₀ + n), g₀ s := by
      refine intervalIntegral.integral_congr fun s hs ↦ Real.norm_of_nonneg ?_
      rw [uIcc_of_le hn] at hs
      dsimp only [g₀]
      exact Real.rpow_nonneg (by linarith [mul_nonneg hc.le (sub_nonneg.mpr hs.1)]) _
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ by rw [uIcc_of_le hn] at hx; exact hF_deriv x hx.1)
      ((hg₀_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hn)]
    have h0 : 1 + c * (t₀ - t₀) = 1 := by ring
    have hsub : 1 + c * (t₀ + (n : ℝ) - t₀) = 1 + c * (n : ℝ) := by ring
    rw [h0, Real.one_rpow, mul_one, hsub]
    have hnn : 0 ≤ (1 / (c * (q / 2 - 1))) * (1 + c * (n : ℝ)) ^ (1 - q / 2) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
    linarith
  refine hint_g₀.congr_fun (fun t (ht : t₀ < t) ↦ ?_) measurableSet_Ioi
  dsimp only [g₀]
  have h1c : 0 < 1 + c * (t - t₀) := by
    have : 0 ≤ c * (t - t₀) := mul_nonneg hc.le (sub_nonneg.mpr ht.le)
    linarith
  symm
  rw [intervalIntegral.integral_const, smul_eq_mul, hexp,
    show (t - t₀) * ξ₀ ^ (2 * p - 1) = c * (t - t₀) by dsimp only [c]; ring,
    Real.div_rpow zero_le_one h1c.le, Real.one_rpow, one_div, ← Real.rpow_neg h1c.le]


/-- **Example 4.1 Optimal Algebraic Decay** (`\label{ex1s4}`, `main.tex:790-792`):
For `g(t) = a / (1 + t)^q` with `q > 2` and `0 < a < (q - 1) k₂`, in the equal wave-speed regime
with `l ≤ lyapunovSmallLThreshold P g`, every weak solution satisfies the optimal decay rate
`E(t) ≤ C / (1 + t)^q` for all `t ≥ 0`. -/
theorem example41_optimal_decay {P : BresseParams} {a q : ℝ} (hq : 2 < q) (ha : 0 < a)
    (ha_small : a < (q - 1) * P.k₂)
    (hEqual : P.EqualWaveSpeeds)
    (hl : P.l ≤ lyapunovSmallLThreshold P (example41_kernel a q))
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P (example41_kernel a q) φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∃ C > 0, ∀ t ≥ 0,
      energy P (example41_kernel a q) φ ψ w t ≤ C / (1 + t) ^ q := by
  have hA1 := example41_relaxationHypA1 (P := P) hq ha ha_small
  have hA2 := example41_relaxationHypA2 hq ha
  have hq_pos : 0 < q := by linarith
  have ha_pow : 0 < a ^ (1 / q) := Real.rpow_pos_of_pos ha _
  let ξ : ℝ → ℝ := fun _ ↦ q / a ^ (1 / q)
  let p : ℝ := (q + 1) / q
  have hp_gt1 : 1 < p := by dsimp only [p]; rw [one_lt_div hq_pos]; linarith
  have hint_tail := example41_integrability_cond hq ha zero_lt_one
  obtain ⟨_, _, hdec3⟩ := equalSpeed_decay hA1 hA2 hEqual hl zero_lt_one
  obtain ⟨C₀, hC₀, hbd⟩ := hdec3 hp_gt1 hint_tail hW
  let ξ₀ : ℝ := q / a ^ (1 / q)
  have hξ₀ : 0 < ξ₀ := div_pos hq_pos ha_pow
  let C_near : ℝ := (energy P (example41_kernel a q) φ ψ w 0 + 1) * 4 ^ q
  let C_far : ℝ := C₀ * (2 / ξ₀ ^ ((q + 1) / q)) ^ q
  have hC_near : 0 < C_near := by
    have := energy_nonneg hA1 φ ψ w le_rfl; positivity
  have hC_far : 0 < C_far := by positivity
  refine ⟨max C_near C_far, lt_of_lt_of_le hC_near (le_max_left _ _), fun t ht ↦ ?_⟩
  have h1t : 0 < 1 + t := by linarith
  rcases le_or_gt t 3 with ht3 | ht3
  · have hE_le : energy P (example41_kernel a q) φ ψ w t ≤
        energy P (example41_kernel a q) φ ψ w 0 :=
      antitoneOn_energy_weak hA1 hW le_rfl ht ht
    have hpow_le : (1 + t) ^ q ≤ 4 ^ q :=
      Real.rpow_le_rpow h1t.le (by linarith) hq_pos.le
    calc energy P (example41_kernel a q) φ ψ w t
        ≤ energy P (example41_kernel a q) φ ψ w 0 := hE_le
      _ ≤ (energy P (example41_kernel a q) φ ψ w 0 + 1) * (4 ^ q / (1 + t) ^ q) := by
          have h1 : 1 ≤ 4 ^ q / (1 + t) ^ q :=
            (le_div_iff₀ (Real.rpow_pos_of_pos h1t q)).mpr (by linarith)
          nlinarith [energy_nonneg hA1 φ ψ w le_rfl]
      _ = C_near / (1 + t) ^ q := by dsimp only [C_near]; ring
      _ ≤ max C_near C_far / (1 + t) ^ q :=
          div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1t.le q)
  · have h1 := hbd t (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hexp : (1 : ℝ) / (p - 1) = q := by
      dsimp only [p]; field_simp [hq_pos.ne']; ring
    rw [hexp] at h1
    have hden_pos : 0 < 1 + (t - 1) * ξ₀ ^ ((q + 1) / q) := by
      have : 0 < (t - 1) * ξ₀ ^ ((q + 1) / q) :=
        mul_pos (by linarith) (Real.rpow_pos_of_pos hξ₀ _)
      linarith
    have hsub_ge : (1 + t) / 2 ≤ t - 1 := by linarith
    have hfrac_le : 1 / (1 + (t - 1) * ξ₀ ^ ((q + 1) / q)) ≤
        (2 / ξ₀ ^ ((q + 1) / q)) / (1 + t) := by
      rw [div_le_div_iff₀ hden_pos h1t, one_mul]
      have hmul : (2 / ξ₀ ^ ((q + 1) / q)) * (1 + (t - 1) * ξ₀ ^ ((q + 1) / q)) =
          2 / ξ₀ ^ ((q + 1) / q) + 2 * (t - 1) := by
        field_simp [(Real.rpow_pos_of_pos hξ₀ ((q + 1) / q)).ne']
      rw [hmul]
      have hpos1 : 0 < 2 / ξ₀ ^ ((q + 1) / q) := by positivity
      linarith
    have hrpow_le : (1 / (1 + (t - 1) * ξ₀ ^ ((q + 1) / q))) ^ q ≤
        (2 / ξ₀ ^ ((q + 1) / q)) ^ q / (1 + t) ^ q := by
      rw [← Real.div_rpow (div_nonneg zero_le_two (Real.rpow_nonneg hξ₀.le _)) h1t.le]
      exact Real.rpow_le_rpow (div_nonneg zero_le_one hden_pos.le) hfrac_le hq_pos.le
    calc energy P (example41_kernel a q) φ ψ w t
        ≤ C₀ * (1 / (1 + (t - 1) * ξ₀ ^ ((q + 1) / q))) ^ q := h1
      _ ≤ C₀ * ((2 / ξ₀ ^ ((q + 1) / q)) ^ q / (1 + t) ^ q) :=
          mul_le_mul_of_nonneg_left hrpow_le hC₀.le
      _ = C_far / (1 + t) ^ q := by dsimp only [C_far]; ring
      _ ≤ max C_near C_far / (1 + t) ^ q :=
          div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1t.le q)

/-! ### 6. Joint Non-Vacuity Witness on a Non-Zero Strong Solution -/

/-- **Joint Non-Vacuity Witness** for **Theorem 4.1**
(`equalSpeed_decay` / `equalSpeed_decay_strong`) and **Example 4.1** (`example41_optimal_decay`):
constructs concrete equal-wave-speed Bresse parameters (`L = 1, k₁ = k₂ = k₃ = 1, ρ₁ = ρ₂ = 1`,
`0 < l ≤ lyapunovSmallLThreshold P g`), algebraic kernel `g(t) = a / (1 + t)^3` (`(A1)` and `(A2)`
with `p = 4 / 3 ∈ (1, 3 / 2)` and `\eqref{e3s4}`), and a **non-zero** single-mode strong solution
with strictly positive initial energy `0 < E(0)` satisfying all hypotheses simultaneously. -/
theorem equalSpeed_decay_nonvacuous_witness :
    ∃ (P : BresseParams) (g ξ : ℝ → ℝ) (p : ℝ)
      (φ₀ : SpaceH2 P.L) (φ₁ : SpaceH1 P.L)
      (ψ₀ : SpaceH2 P.L) (ψ₁ : SpaceH1 P.L)
      (w₀ : SpaceH2 P.L) (w₁ : SpaceH1 P.L)
      (φ ψ w : ℝ → SpaceH2 P.L),
      P.EqualWaveSpeeds ∧
      P.l ≤ lyapunovSmallLThreshold P g ∧
      RelaxationHypA1 P g ∧
      RelaxationHypA2 g ξ p ∧
      IntegrableOn
        (fun t ↦ (1 / (1 + ∫ s in (1 : ℝ)..t, (ξ s) ^ (2 * p - 1))) ^ (1 / (2 * p - 2)))
        (Ioi 1) ∧
      IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w ∧
      0 < energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
        (fun τ ↦ h2ToH1L P.L (w τ)) 0 := by
  let P₀ : BresseParams :=
    { L := 1, l := 1 / 2, k₁ := 1, k₂ := 1, k₃ := 1, ρ₁ := 1, ρ₂ := 1,
      hL := zero_lt_one, hl := by norm_num, hk₁ := zero_lt_one, hk₂ := zero_lt_one,
      hk₃ := zero_lt_one, hρ₁ := zero_lt_one, hρ₂ := zero_lt_one }
  let g : ℝ → ℝ := example41_kernel 1 3
  let ξ : ℝ → ℝ := fun _ ↦ 3 / (1 : ℝ) ^ (1 / 3 : ℝ)
  have hA1_0 : RelaxationHypA1 P₀ g :=
    example41_relaxationHypA1 (P := P₀) (by norm_num) zero_lt_one (by norm_num [P₀])
  let l_val : ℝ := lyapunovSmallLThreshold P₀ g
  have hl_pos : 0 < l_val := lyapunovSmallLThreshold_pos hA1_0
  let P : BresseParams := P₀.withCurvature l_val hl_pos
  have hA1 : RelaxationHypA1 P g := hA1_0.withCurvature l_val hl_pos
  have hl_le : P.l ≤ lyapunovSmallLThreshold P g :=
    (equalSpeed_timoshenko_limit hA1_0).2 l_val hl_pos le_rfl
  let φ₀ : SpaceH2 P.L := sinModeH2 P.hL 0
  let φ : ℝ → SpaceH2 P.L := fun t ↦ modePhi P g 0 1 0 0 0 0 0 t • sinModeH2 P.hL 0
  let ψ : ℝ → SpaceH2 P.L := fun t ↦ modePsi P g 0 1 0 0 0 0 0 t • cosModeH2 P.hL 0
  let w : ℝ → SpaceH2 P.L := fun t ↦ modeW P g 0 1 0 0 0 0 0 t • cosModeH2 P.hL 0
  refine ⟨P, g, ξ, (3 + 1) / 3, φ₀, 0, 0, 0, 0, 0, φ, ψ, w,
    ?_, hl_le, hA1, example41_relaxationHypA2 (by norm_num) zero_lt_one,
    example41_integrability_cond (by norm_num) zero_lt_one zero_lt_one, ?_, ?_⟩
  · rw [BresseParams.equalWaveSpeeds_iff]; norm_num [P, P₀]
  · dsimp only [φ₀, φ, ψ, w]
    simpa only [one_smul, zero_smul] using
      isStrongSolution_singleMode P hA1.continuousOn 0 1 0 0 0 0 0
  · let φ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
    let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
    let w₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
    have hφ0 : φ 0 = sinModeH2 P.hL 0 := by
      dsimp only [φ]; rw [modePhi_def, modeState_zero, mkModeVec_zero, one_smul]
    have hψ0 : ψ 0 = 0 := by
      dsimp only [ψ]; rw [modePsi_def, modeState_zero, mkModeVec_two, zero_smul]
    have hw0 : w 0 = 0 := by
      dsimp only [w]; rw [modeW_def, modeState_zero, mkModeVec_four, zero_smul]
    have hder0 : h1DerivL P.L (φ₁t 0) = modeFreq P.L 0 • cosModeL2 P.hL 0 := by
      dsimp only [φ₁t]; rw [hφ0, h2ToH1L_sinModeH2, h1DerivL_sinModeH1]
    have hnorm0 : ‖h1DerivL P.L (φ₁t 0)‖ = modeFreq P.L 0 := by
      rw [hder0, norm_smul, (orthonormal_cosModeL2 P.hL).1 0, mul_one,
        Real.norm_of_nonneg (modeFreq_pos P.hL 0).le]
    rw [energy_def]
    have ha1 : 0 ≤ P.ρ₁ * ‖dtL2 φ₁t 0‖ ^ 2 := mul_nonneg P.hρ₁.le (sq_nonneg _)
    have ha2 : 0 ≤ P.ρ₂ * ‖dtL2 ψ₁t 0‖ ^ 2 := mul_nonneg P.hρ₂.le (sq_nonneg _)
    have ha3 : 0 ≤ P.ρ₁ * ‖dtL2 w₁t 0‖ ^ 2 := mul_nonneg P.hρ₁.le (sq_nonneg _)
    have ha4 : 0 ≤ (P.k₂ - ∫ s in (0 : ℝ)..0, g s) * ‖h1DerivL P.L (ψ₁t 0)‖ ^ 2 := by
      rw [intervalIntegral.integral_same, sub_zero]
      exact mul_nonneg P.hk₂.le (sq_nonneg _)
    have ha5 : 0 ≤ P.k₃ * ‖h1DerivL P.L (w₁t 0) - P.l • h1ValL P.L (φ₁t 0)‖ ^ 2 :=
      mul_nonneg P.hk₃.le (sq_nonneg _)
    have ha7 : 0 ≤ memoryConv g (fun s ↦ h1DerivL P.L (ψ₁t s)) 0 :=
      memoryConv_nonneg hA1.nonneg _ le_rfl
    have hstrain : h1DerivL P.L (φ₁t 0) + h1ValL P.L (ψ₁t 0) + P.l • h1ValL P.L (w₁t 0) =
        h1DerivL P.L (φ₁t 0) := by
      dsimp only [ψ₁t, w₁t]
      rw [hψ0, hw0, map_zero, map_zero, smul_zero, add_zero, add_zero]
    rw [hstrain, hnorm0]
    have hfreq_pos : 0 < modeFreq P.L 0 := modeFreq_pos P.hL 0
    have hmain : 0 < P.k₁ * (modeFreq P.L 0) ^ 2 := mul_pos P.hk₁ (sq_pos_of_pos hfreq_pos)
    linarith

end Papers.arxiv_2102_12590
end
