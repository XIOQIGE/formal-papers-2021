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

public import Papers.arxiv_2102_12590.MultipliersUpper
public import Papers.arxiv_2102_12590.EnergyBalance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Lyapunov Functional Equivalence and Differential Inequalities (`arXiv:2102.12590v1`, Section 4)

This module constructs the combined Lyapunov functional (`main.tex:676-730`)
`ℒ(t) = N E(t) + N₁ I₁(t) + N₂ I₂(t) + I₃(t) + N₄ I₄(t) + N₅ I₅(t) + I₆(t)`
(`N₃ = N₆ = 1`) and proves:
1. `Papers.«arxiv-2102.12590».lyapunovL_remainder_abs_le` & `lyapunovL_equiv_energy`:
   equivalence `c₁ E(t) ≤ ℒ(t) ≤ c₂ E(t)` for `t ≥ 0` when `P.l * P.L < 1` and `N` is sufficiently
   large.
2. `Papers.«arxiv-2102.12590».lyapunovSmallLThreshold`: explicit positive smallness threshold on
   `P.l` ensuring coercivity of the combined multiplier derivative.
3. `Papers.«arxiv-2102.12590».lyapunovL_deriv_general`: the general differential estimate
   `\eqref{e5s4}` (`main.tex:723-726`) when `k₁ = k₃` and `l ≤ lyapunovSmallLThreshold P g`,
   with constants `(k, c_L, c_m, C_sum)` independent of `N`.
4. `Papers.«arxiv-2102.12590».lyapunovL_deriv_equalWaveSpeeds`: the equal-speed Lyapunov
   inequality `\eqref{e6s4}` (`main.tex:727-730`).
-/

public section

namespace Papers.arxiv_2102_12590

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

/-! ### 1. Combined Lyapunov Functional `ℒ(t)` and Equivalence `ℒ ~ E` -/

/-- Combined Lyapunov functional `ℒ(t) = N E(t) + ∑_{j=1}^6 N_j I_j(t)` with `N₃ = N₆ = 1`
(`main.tex:677`). -/
noncomputable def lyapunovL (P : BresseParams) (g : ℝ → ℝ) (N N₁ N₂ N₄ N₅ : ℝ)
    (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) : ℝ :=
  N * energy P g φ ψ w t +
    N₁ * multiplierI1 P g ψ t +
    N₂ * multiplierI2 P φ ψ w t +
    multiplierI3 P φ ψ w t +
    N₄ * multiplierI4 P φ ψ w t +
    N₅ * multiplierI5 P ψ t +
    multiplierI6 P g φ ψ w t

lemma lyapunovL_def (P : BresseParams) (g : ℝ → ℝ) (N N₁ N₂ N₄ N₅ : ℝ)
    (φ ψ w : ℝ → SpaceH1 P.L) (t : ℝ) :
    lyapunovL P g N N₁ N₂ N₄ N₅ φ ψ w t =
      N * energy P g φ ψ w t +
        N₁ * multiplierI1 P g ψ t +
        N₂ * multiplierI2 P φ ψ w t +
        multiplierI3 P φ ψ w t +
        N₄ * multiplierI4 P φ ψ w t +
        N₅ * multiplierI5 P ψ t +
        multiplierI6 P g φ ψ w t := by rfl

private lemma abs_inner_le_half_sum_sq {L : ℝ} (u v : SpaceL2 L) :
    |⟪u, v⟫_ℝ| ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have h1 := abs_real_inner_le_norm u v
  have h2 : 2 * ‖u‖ * ‖v‖ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := two_mul_le_add_sq ‖u‖ ‖v‖
  linarith only [h1, h2]

private lemma strain_norms_le_energy {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (φ ψ w : ℝ → SpaceH1 P.L) {t : ℝ} (ht : 0 ≤ t) :
    ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖ ^ 2 ≤ (2 / P.k₃) * energy P g φ ψ w t ∧
    ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 ≤
      (2 / P.k₁) * energy P g φ ψ w t := by
  have hkc := le_of_lt (kernel_coeff_pos hA1 ht)
  have ha1 : 0 ≤ P.ρ₁ * ‖dtL2 φ t‖ ^ 2 := mul_nonneg (le_of_lt P.hρ₁) (sq_nonneg _)
  have ha2 : 0 ≤ P.ρ₂ * ‖dtL2 ψ t‖ ^ 2 := mul_nonneg (le_of_lt P.hρ₂) (sq_nonneg _)
  have ha3 : 0 ≤ P.ρ₁ * ‖dtL2 w t‖ ^ 2 := mul_nonneg (le_of_lt P.hρ₁) (sq_nonneg _)
  have ha4 : 0 ≤ (P.k₂ - ∫ s in (0 : ℝ)..t, g s) * ‖h1DerivL P.L (ψ t)‖ ^ 2 :=
    mul_nonneg hkc (sq_nonneg _)
  have ha5 : 0 ≤ P.k₃ * ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖ ^ 2 :=
    mul_nonneg (le_of_lt P.hk₃) (sq_nonneg _)
  have ha6 : 0 ≤ P.k₁ * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 :=
    mul_nonneg (le_of_lt P.hk₁) (sq_nonneg _)
  have ha7 := memoryConv_nonneg hA1.nonneg (fun s ↦ h1DerivL P.L (ψ s)) ht
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ P.hk₃, mul_comm, energy_def]
    linarith only [ha1, ha2, ha3, ha4, ha6, ha7]
  · rw [div_mul_eq_mul_div, le_div_iff₀ P.hk₁, mul_comm, energy_def]
    linarith only [ha1, ha2, ha3, ha4, ha5, ha7]

private lemma rem_bound_I1 {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {ψ : ℝ → SpaceH1 P.L}
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ_mz : ∀ τ ≥ 0, ψ τ ∈ MeanZeroH1 P.L)
    {t C_E E_t : ℝ} (ht : 0 ≤ t)
    (hψt : ‖dtL2 ψ t‖ ^ 2 ≤ C_E * E_t)
    (hmc : memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t ≤ C_E * E_t) :
    |multiplierI1 P g ψ t| ≤
      (P.ρ₂ / 2) * (1 + poincareConst P.L * kernelMass g) * C_E * E_t := by
  let c₀ := poincareConst P.L
  let g₀ := kernelMass g
  have hc₀ : 0 < c₀ := poincareConst_pos P.hL
  have hg₀ : 0 ≤ g₀ := hA1.kernelMass_nonneg
  rw [multiplierI1_def, abs_mul, abs_neg, abs_of_pos P.hρ₂]
  have hpoinc_mem :
      ‖∫ s in (0 : ℝ)..t, g (t - s) • (h1ValL P.L (ψ t) - h1ValL P.L (ψ s))‖ ^ 2 ≤
        c₀ * g₀ * (C_E * E_t) := by
    have h0 := norm_intervalIntegral_memory_sq_le ht (fun s hs ↦ hA1.nonneg s hs.1)
      (hA1.intervalIntegrable_Icc le_rfl ht)
      ((h1ValL P.L).continuous.comp_continuousOn (hψ_cont.mono Icc_subset_Ici_self))
    have hint_poinc : memoryConv g (fun s ↦ h1ValL P.L (ψ s)) t ≤
        c₀ * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t := by
      rw [memoryConv_def, memoryConv_def, ← intervalIntegral.integral_const_mul]
      have hval_c : ContinuousOn (fun s ↦ h1ValL P.L (ψ t) - h1ValL P.L (ψ s)) (Icc 0 t) :=
        continuousOn_const.sub
          ((h1ValL P.L).continuous.comp_continuousOn (hψ_cont.mono Icc_subset_Ici_self))
      have hder_c : ContinuousOn (fun s ↦ h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s)) (Icc 0 t) :=
        continuousOn_const.sub
          ((h1DerivL P.L).continuous.comp_continuousOn (hψ_cont.mono Icc_subset_Ici_self))
      have hg_c : ContinuousOn (fun s ↦ g (t - s)) (Icc 0 t) :=
        hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
          fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2
      refine intervalIntegral.integral_mono_on ht
        ((hg_c.mul (hval_c.norm.pow 2)).intervalIntegrable_of_Icc ht)
        (((hg_c.mul (hder_c.norm.pow 2)).const_mul c₀).intervalIntegrable_of_Icc ht)
        fun s hs ↦ ?_
      have hp := norm_h1ValL_sq_le_poincare_meanZero P.hL
        (Submodule.sub_mem _ (hψ_mz t ht) (hψ_mz s hs.1))
      rw [map_sub, map_sub] at hp
      have hmul := mul_le_mul_of_nonneg_left hp (hA1.nonneg _ (sub_nonneg.mpr hs.2))
      exact hmul.trans_eq (by dsimp only [c₀]; ring)
    have h1 := h0.trans (mul_le_mul (integral_kernel_le_kernelMass hA1 ht)
      (hint_poinc.trans (mul_le_mul_of_nonneg_left hmc hc₀.le))
      (memoryConv_nonneg hA1.nonneg _ ht) hg₀)
    exact h1.trans_eq (by ring)
  have h_in := abs_inner_le_half_sum_sq (dtL2 ψ t)
    (∫ s in (0 : ℝ)..t, g (t - s) • (h1ValL P.L (ψ t) - h1ValL P.L (ψ s)))
  have hmul := mul_le_mul_of_nonneg_left h_in P.hρ₂.le
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hψt hpoinc_mem)
    (mul_nonneg P.hρ₂.le (by norm_num : (0 : ℝ) ≤ 1 / 2))
  exact hmul.trans (hsum.trans_eq' (by ring) |>.trans_eq (by dsimp only [c₀, g₀]; ring))

private lemma rem_bound_I6 {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {φ ψ w : ℝ → SpaceH1 P.L}
    (hψ_cont : ContinuousOn ψ (Ici 0)) {t C_E E_t : ℝ} (ht : 0 ≤ t)
    (hφt : ‖dtL2 φ t‖ ^ 2 ≤ C_E * E_t) (hψt : ‖dtL2 ψ t‖ ^ 2 ≤ C_E * E_t)
    (hψx : ‖h1DerivL P.L (ψ t)‖ ^ 2 ≤ C_E * E_t)
    (hmc : memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t ≤ C_E * E_t)
    (hD_le : ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 ≤
      (2 / P.k₁) * E_t) :
    |multiplierI6 P g φ ψ w t| ≤
      ((P.ρ₂ / 2) * (C_E + 2 / P.k₁) + (P.k₂ * P.ρ₁ / (2 * P.k₁)) * (2 * C_E) +
        (P.ρ₁ / (2 * P.k₁)) * (1 + 2 * (kernelMass g ^ 2 + kernelMass g)) * C_E) * E_t := by
  let g₀ := kernelMass g
  have hg₀ : 0 ≤ g₀ := hA1.kernelMass_nonneg
  let Mg : SpaceL2 P.L := ∫ s in (0 : ℝ)..t, g (t - s) • (h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s))
  have hMg_sq : ‖Mg‖ ^ 2 ≤ g₀ * (C_E * E_t) :=
    (memory_h1DerivL_norm_sq_le hA1 hψ_cont ht).trans (mul_le_mul_of_nonneg_left hmc hg₀)
  rw [multiplierI6_def]
  let D : SpaceL2 P.L := h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)
  let Cψ : SpaceL2 P.L := ∫ s in (0 : ℝ)..t, g (t - s) • h1DerivL P.L (ψ s)
  have htri : |P.ρ₂ * ⟪dtL2 ψ t, D⟫_ℝ + (P.k₂ * P.ρ₁ / P.k₁) * ⟪dtL2 φ t, h1DerivL P.L (ψ t)⟫_ℝ -
      (P.ρ₁ / P.k₁) * ⟪dtL2 φ t, Cψ⟫_ℝ| ≤
      |P.ρ₂ * ⟪dtL2 ψ t, D⟫_ℝ| + |(P.k₂ * P.ρ₁ / P.k₁) * ⟪dtL2 φ t, h1DerivL P.L (ψ t)⟫_ℝ| +
        |(P.ρ₁ / P.k₁) * ⟪dtL2 φ t, Cψ⟫_ℝ| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul, abs_of_pos P.hρ₂, abs_mul,
    abs_of_pos (div_pos (mul_pos P.hk₂ P.hρ₁) P.hk₁), abs_mul,
    abs_of_pos (div_pos P.hρ₁ P.hk₁)] at htri
  have hi1 := abs_inner_le_half_sum_sq (dtL2 ψ t) D
  have hi2 := abs_inner_le_half_sum_sq (dtL2 φ t) (h1DerivL P.L (ψ t))
  have hi3 := abs_inner_le_half_sum_sq (dtL2 φ t) Cψ
  have hC_eq : Cψ = (∫ s in (0 : ℝ)..t, g s) • h1DerivL P.L (ψ t) - Mg := by
    have hGt : IntervalIntegrable (fun s ↦ g (t - s) • h1DerivL P.L (ψ t)) volume 0 t :=
      ((hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).smul
        continuousOn_const).intervalIntegrable_of_Icc ht
    have hGs : IntervalIntegrable (fun s ↦ g (t - s) • h1DerivL P.L (ψ s)) volume 0 t :=
      ((hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).smul
        ((h1DerivL P.L).continuous.comp_continuousOn
          (hψ_cont.mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc ht
    have hsub := intervalIntegral.integral_comp_sub_left g t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hsub
    have hsm : (∫ s in (0 : ℝ)..t, g (t - s) • h1DerivL P.L (ψ t)) =
        (∫ s in (0 : ℝ)..t, g s) • h1DerivL P.L (ψ t) := by
      rw [intervalIntegral.integral_smul_const, hsub]
    have hGdiff : IntervalIntegrable
        (fun s ↦ g (t - s) • (h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s))) volume 0 t :=
      (hGt.sub hGs).congr fun s _ ↦ (smul_sub _ _ _).symm
    rw [eq_sub_iff_add_eq]
    dsimp only [Cψ, Mg]
    rw [← hsm, ← intervalIntegral.integral_add hGs hGdiff]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← smul_add, add_sub_cancel]
  have hC_sq : ‖Cψ‖ ^ 2 ≤ 2 * (g₀ ^ 2 + g₀) * (C_E * E_t) := by
    have hnorm1 : ‖(∫ s in (0 : ℝ)..t, g s) • h1DerivL P.L (ψ t)‖ ≤
        g₀ * ‖h1DerivL P.L (ψ t)‖ := by
      rw [norm_smul, Real.norm_of_nonneg
        (intervalIntegral.integral_nonneg ht fun s hs ↦ hA1.nonneg s hs.1)]
      exact mul_le_mul_of_nonneg_right (integral_kernel_le_kernelMass hA1 ht) (norm_nonneg _)
    have hnorm : ‖Cψ‖ ≤ g₀ * ‖h1DerivL P.L (ψ t)‖ + ‖Mg‖ := by
      rw [hC_eq]
      exact (norm_sub_le _ _).trans (add_le_add hnorm1 le_rfl)
    have hsq1 : ‖Cψ‖ ^ 2 ≤ (g₀ * ‖h1DerivL P.L (ψ t)‖ + ‖Mg‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hsq2 : (g₀ * ‖h1DerivL P.L (ψ t)‖ + ‖Mg‖) ^ 2 ≤
        2 * ((g₀ * ‖h1DerivL P.L (ψ t)‖) ^ 2 + ‖Mg‖ ^ 2) := by
      linarith only [sq_nonneg (g₀ * ‖h1DerivL P.L (ψ t)‖ - ‖Mg‖)]
    have hsq3 : (g₀ * ‖h1DerivL P.L (ψ t)‖) ^ 2 ≤ g₀ ^ 2 * (C_E * E_t) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hψx (sq_nonneg g₀)
    have hsq4 := mul_le_mul_of_nonneg_left (add_le_add hsq3 hMg_sq) zero_le_two
    exact hsq1.trans (hsq2.trans (hsq4.trans_eq (by ring)))
  have hc1 := P.hρ₂
  have hc2 : 0 < P.k₂ * P.ρ₁ / P.k₁ := div_pos (mul_pos P.hk₂ P.hρ₁) P.hk₁
  have hc3 : 0 < P.ρ₁ / P.k₁ := div_pos P.hρ₁ P.hk₁
  have ht1 := mul_le_mul_of_nonneg_left (hi1.trans (mul_le_mul_of_nonneg_left
    (add_le_add hψt hD_le) (by norm_num : (0 : ℝ) ≤ 1 / 2))) hc1.le
  have ht2 := mul_le_mul_of_nonneg_left (hi2.trans (mul_le_mul_of_nonneg_left
    (add_le_add hφt hψx) (by norm_num : (0 : ℝ) ≤ 1 / 2))) hc2.le
  have ht3 := mul_le_mul_of_nonneg_left (hi3.trans (mul_le_mul_of_nonneg_left
    (add_le_add hφt hC_sq) (by norm_num : (0 : ℝ) ≤ 1 / 2))) hc3.le
  have hsum := htri.trans (add_le_add (add_le_add ht1 ht2) ht3)
  exact hsum.trans_eq (by dsimp only [g₀]; ring)

/-- Uniform energy bound on the multiplier remainder `|ℒ(t) - N E(t)| ≤ C_sum E(t)` under `(A1)`
and `P.l * P.L < 1` (`main.tex:727`). -/
theorem lyapunovL_remainder_abs_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (hl : P.l * P.L < 1)
    (N₁ N₂ N₄ N₅ : ℝ) :
    ∃ C_sum > 0, ∀ {φ ψ w : ℝ → SpaceH1 P.L},
      ContinuousOn ψ (Ici 0) →
      (∀ τ ≥ 0, ψ τ ∈ MeanZeroH1 P.L) →
      ∀ {t : ℝ}, 0 ≤ t →
        φ t ∈ DirichletH1 P.L → w t ∈ MeanZeroH1 P.L →
        ∀ N : ℝ,
          |lyapunovL P g N N₁ N₂ N₄ N₅ φ ψ w t - N * energy P g φ ψ w t| ≤
            C_sum * energy P g φ ψ w t := by
  let C_E := energyCoercivityConst P g
  let c₀ := poincareConst P.L
  let g₀ := kernelMass g
  have hCE : 0 < C_E := energyCoercivityConst_pos hA1 hl
  have hc₀ : 0 < c₀ := poincareConst_pos P.hL
  have hg₀ : 0 ≤ g₀ := hA1.kernelMass_nonneg
  let K₁ := (P.ρ₂ / 2) * (1 + c₀ * g₀) * C_E
  let K₂ := (P.ρ₁ * P.k₃ / 2) * (2 / P.k₃ + c₀ * C_E) +
    (P.ρ₁ * P.k₁ / 2) * (C_E + c₀ * (2 / P.k₁))
  let K₃ := (P.ρ₁ / 2) * (2 / P.k₁ + C_E) +
    (P.k₃ * P.ρ₁ / (2 * P.k₁)) * (2 / P.k₃ + C_E)
  let K₄ := (P.ρ₁ / 2) * (2 * C_E) + (P.ρ₂ / 2) * (2 * C_E) + (P.ρ₁ / 2) * (2 * C_E)
  let K₅ := (P.ρ₂ / 2) * (1 + c₀) * C_E
  let K₆ := (P.ρ₂ / 2) * (C_E + 2 / P.k₁) +
    (P.k₂ * P.ρ₁ / (2 * P.k₁)) * (2 * C_E) +
    (P.ρ₁ / (2 * P.k₁)) * (1 + 2 * (g₀ ^ 2 + g₀)) * C_E
  let C_sum := max 1 (|N₁| * K₁ + |N₂| * K₂ + K₃ + |N₄| * K₄ + |N₅| * K₅ + K₆)
  refine ⟨C_sum, by positivity, fun {φ ψ w} hψ_cont hψ_mz {t} ht hφ hw N ↦ ?_⟩
  let E_t := energy P g φ ψ w t
  have hE_nn : 0 ≤ E_t := energy_nonneg hA1 φ ψ w ht
  have hcoerc := norm_sq_sum_le_energyCoercivityConst_mul_energy hA1 hl ht hφ (hψ_mz t ht) hw
  have hmc_nn := memoryConv_nonneg hA1.nonneg (fun s ↦ h1DerivL P.L (ψ s)) ht
  have sφt := sq_nonneg ‖dtL2 φ t‖
  have sψt := sq_nonneg ‖dtL2 ψ t‖
  have swt := sq_nonneg ‖dtL2 w t‖
  have sφx := sq_nonneg ‖h1DerivL P.L (φ t)‖
  have sψx := sq_nonneg ‖h1DerivL P.L (ψ t)‖
  have swx := sq_nonneg ‖h1DerivL P.L (w t)‖
  have sφv := sq_nonneg ‖h1ValL P.L (φ t)‖
  have sψv := sq_nonneg ‖h1ValL P.L (ψ t)‖
  have swv := sq_nonneg ‖h1ValL P.L (w t)‖
  have hφt : ‖dtL2 φ t‖ ^ 2 ≤ C_E * E_t := by
    linarith only [hcoerc, sψt, swt, sφx, sψx, swx, sφv, sψv, swv, hmc_nn]
  have hψt : ‖dtL2 ψ t‖ ^ 2 ≤ C_E * E_t := by
    linarith only [hcoerc, sφt, swt, sφx, sψx, swx, sφv, sψv, swv, hmc_nn]
  have hwt : ‖dtL2 w t‖ ^ 2 ≤ C_E * E_t := by
    linarith only [hcoerc, sφt, sψt, sφx, sψx, swx, sφv, sψv, swv, hmc_nn]
  have hψx : ‖h1DerivL P.L (ψ t)‖ ^ 2 ≤ C_E * E_t := by
    linarith only [hcoerc, sφt, sψt, swt, sφx, swx, sφv, sψv, swv, hmc_nn]
  have hφv : ‖h1ValL P.L (φ t)‖ ^ 2 ≤ C_E * E_t := by
    linarith only [hcoerc, sφt, sψt, swt, sφx, sψx, swx, sψv, swv, hmc_nn]
  have hψv : ‖h1ValL P.L (ψ t)‖ ^ 2 ≤ C_E * E_t := by
    linarith only [hcoerc, sφt, sψt, swt, sφx, sψx, swx, sφv, swv, hmc_nn]
  have hwv : ‖h1ValL P.L (w t)‖ ^ 2 ≤ C_E * E_t := by
    linarith only [hcoerc, sφt, sψt, swt, sφx, sψx, swx, sφv, sψv, hmc_nn]
  have hmc : memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t ≤ C_E * E_t := by
    linarith only [hcoerc, sφt, sψt, swt, sφx, sψx, swx, sφv, sψv, swv]
  obtain ⟨hB_le, hD_le⟩ := strain_norms_le_energy hA1 φ ψ w ht
  have hbI1 : |multiplierI1 P g ψ t| ≤ K₁ * E_t :=
    rem_bound_I1 hA1 hψ_cont hψ_mz ht hψt hmc
  have hbI2 : |multiplierI2 P φ ψ w t| ≤ K₂ * E_t := by
    rw [multiplierI2_def]
    let B : SpaceL2 P.L := h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)
    let D : SpaceL2 P.L := h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)
    have htri := abs_sub (-P.ρ₁ * P.k₃ * ⟪B, h1ValL P.L (primH1 P.hL (dtL2 w t))⟫_ℝ)
      (P.ρ₁ * P.k₁ * ⟪dtL2 φ t, h1ValL P.L (primH1 P.hL D)⟫_ℝ)
    simp only [abs_mul, abs_neg, abs_of_pos P.hρ₁, abs_of_pos P.hk₃, abs_of_pos P.hk₁] at htri
    have hi1 := abs_inner_le_half_sum_sq B (h1ValL P.L (primH1 P.hL (dtL2 w t)))
    have hi2 := abs_inner_le_half_sum_sq (dtL2 φ t) (h1ValL P.L (primH1 P.hL D))
    have hp1 := (norm_h1ValL_primH1_sq_le P.hL (dtL2 w t)).trans
      (mul_le_mul_of_nonneg_left hwt hc₀.le)
    have hp2 := (norm_h1ValL_primH1_sq_le P.hL D).trans
      (mul_le_mul_of_nonneg_left hD_le hc₀.le)
    have ht1 := mul_le_mul_of_nonneg_left (hi1.trans (mul_le_mul_of_nonneg_left
      (add_le_add hB_le hp1) (by norm_num : (0 : ℝ) ≤ 1 / 2))) (mul_pos P.hρ₁ P.hk₃).le
    have ht2 := mul_le_mul_of_nonneg_left (hi2.trans (mul_le_mul_of_nonneg_left
      (add_le_add hφt hp2) (by norm_num : (0 : ℝ) ≤ 1 / 2))) (mul_pos P.hρ₁ P.hk₁).le
    exact (htri.trans (add_le_add ht1 ht2)).trans_eq (by dsimp only [K₂, c₀]; ring)
  have hbI3 : |multiplierI3 P φ ψ w t| ≤ K₃ * E_t := by
    rw [multiplierI3_def]
    let B : SpaceL2 P.L := h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)
    let D : SpaceL2 P.L := h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)
    have htri := abs_sub (-P.ρ₁ * ⟪D, dtL2 w t⟫_ℝ)
      ((P.k₃ * P.ρ₁ / P.k₁) * ⟪B, dtL2 φ t⟫_ℝ)
    rw [abs_mul, abs_neg, abs_of_pos P.hρ₁, abs_mul,
      abs_of_pos (div_pos (mul_pos P.hk₃ P.hρ₁) P.hk₁)] at htri
    have hi1 := abs_inner_le_half_sum_sq D (dtL2 w t)
    have hi2 := abs_inner_le_half_sum_sq B (dtL2 φ t)
    have hc2 : 0 ≤ P.k₃ * P.ρ₁ / P.k₁ := (div_pos (mul_pos P.hk₃ P.hρ₁) P.hk₁).le
    have ht1 := mul_le_mul_of_nonneg_left (hi1.trans (mul_le_mul_of_nonneg_left
      (add_le_add hD_le hwt) (by norm_num : (0 : ℝ) ≤ 1 / 2))) P.hρ₁.le
    have ht2 := mul_le_mul_of_nonneg_left (hi2.trans (mul_le_mul_of_nonneg_left
      (add_le_add hB_le hφt) (by norm_num : (0 : ℝ) ≤ 1 / 2))) hc2
    exact (htri.trans (add_le_add ht1 ht2)).trans_eq (by dsimp only [K₃]; ring)
  have hbI4 : |multiplierI4 P φ ψ w t| ≤ K₄ * E_t := by
    rw [multiplierI4_def, abs_neg]
    have htri : |P.ρ₁ * ⟪h1ValL P.L (φ t), dtL2 φ t⟫_ℝ +
        P.ρ₂ * ⟪h1ValL P.L (ψ t), dtL2 ψ t⟫_ℝ +
        P.ρ₁ * ⟪h1ValL P.L (w t), dtL2 w t⟫_ℝ| ≤
        |P.ρ₁ * ⟪h1ValL P.L (φ t), dtL2 φ t⟫_ℝ| +
        |P.ρ₂ * ⟪h1ValL P.L (ψ t), dtL2 ψ t⟫_ℝ| +
        |P.ρ₁ * ⟪h1ValL P.L (w t), dtL2 w t⟫_ℝ| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_mul, abs_of_pos P.hρ₁, abs_mul, abs_of_pos P.hρ₂, abs_mul, abs_of_pos P.hρ₁] at htri
    have hi1 := abs_inner_le_half_sum_sq (h1ValL P.L (φ t)) (dtL2 φ t)
    have hi2 := abs_inner_le_half_sum_sq (h1ValL P.L (ψ t)) (dtL2 ψ t)
    have hi3 := abs_inner_le_half_sum_sq (h1ValL P.L (w t)) (dtL2 w t)
    have ht1 := mul_le_mul_of_nonneg_left (hi1.trans (mul_le_mul_of_nonneg_left
      (add_le_add hφv hφt) (by norm_num : (0 : ℝ) ≤ 1 / 2))) P.hρ₁.le
    have ht2 := mul_le_mul_of_nonneg_left (hi2.trans (mul_le_mul_of_nonneg_left
      (add_le_add hψv hψt) (by norm_num : (0 : ℝ) ≤ 1 / 2))) P.hρ₂.le
    have ht3 := mul_le_mul_of_nonneg_left (hi3.trans (mul_le_mul_of_nonneg_left
      (add_le_add hwv hwt) (by norm_num : (0 : ℝ) ≤ 1 / 2))) P.hρ₁.le
    exact (htri.trans (add_le_add (add_le_add ht1 ht2) ht3)).trans_eq (by dsimp only [K₄]; ring)
  have hbI5 : |multiplierI5 P ψ t| ≤ K₅ * E_t := by
    rw [multiplierI5_def, abs_mul, abs_neg, abs_of_pos P.hρ₂]
    have hi1 := abs_inner_le_half_sum_sq (h1DerivL P.L (ψ t))
      (h1ValL P.L (primH1 P.hL (dtL2 ψ t)))
    have hp1 := (norm_h1ValL_primH1_sq_le P.hL (dtL2 ψ t)).trans
      (mul_le_mul_of_nonneg_left hψt hc₀.le)
    have ht1 := mul_le_mul_of_nonneg_left (hi1.trans (mul_le_mul_of_nonneg_left
      (add_le_add hψx hp1) (by norm_num : (0 : ℝ) ≤ 1 / 2))) P.hρ₂.le
    exact ht1.trans_eq (by dsimp only [K₅, c₀]; ring)
  have hbI6 : |multiplierI6 P g φ ψ w t| ≤ K₆ * E_t :=
    rem_bound_I6 hA1 hψ_cont ht hφt hψt hψx hmc hD_le
  have hdiff : lyapunovL P g N N₁ N₂ N₄ N₅ φ ψ w t - N * energy P g φ ψ w t =
      N₁ * multiplierI1 P g ψ t + N₂ * multiplierI2 P φ ψ w t + multiplierI3 P φ ψ w t +
      N₄ * multiplierI4 P φ ψ w t + N₅ * multiplierI5 P ψ t + multiplierI6 P g φ ψ w t := by
    rw [lyapunovL_def]; ring
  rw [hdiff]
  have habs_tot : |N₁ * multiplierI1 P g ψ t + N₂ * multiplierI2 P φ ψ w t +
      multiplierI3 P φ ψ w t + N₄ * multiplierI4 P φ ψ w t +
      N₅ * multiplierI5 P ψ t + multiplierI6 P g φ ψ w t| ≤
      |N₁| * |multiplierI1 P g ψ t| + |N₂| * |multiplierI2 P φ ψ w t| +
      |multiplierI3 P φ ψ w t| + |N₄| * |multiplierI4 P φ ψ w t| +
      |N₅| * |multiplierI5 P ψ t| + |multiplierI6 P g φ ψ w t| := by
    have h1 := abs_add_le
      (N₁ * multiplierI1 P g ψ t + N₂ * multiplierI2 P φ ψ w t +
        multiplierI3 P φ ψ w t + N₄ * multiplierI4 P φ ψ w t + N₅ * multiplierI5 P ψ t)
      (multiplierI6 P g φ ψ w t)
    have h2 := abs_add_le
      (N₁ * multiplierI1 P g ψ t + N₂ * multiplierI2 P φ ψ w t +
        multiplierI3 P φ ψ w t + N₄ * multiplierI4 P φ ψ w t)
      (N₅ * multiplierI5 P ψ t)
    have h3 := abs_add_le
      (N₁ * multiplierI1 P g ψ t + N₂ * multiplierI2 P φ ψ w t + multiplierI3 P φ ψ w t)
      (N₄ * multiplierI4 P φ ψ w t)
    have h4 := abs_add_le
      (N₁ * multiplierI1 P g ψ t + N₂ * multiplierI2 P φ ψ w t)
      (multiplierI3 P φ ψ w t)
    have h5 := abs_add_le (N₁ * multiplierI1 P g ψ t) (N₂ * multiplierI2 P φ ψ w t)
    simp only [abs_mul] at h1 h2 h3 h4 h5
    linarith only [h1, h2, h3, h4, h5]
  have hsum_le : (|N₁| * K₁ + |N₂| * K₂ + K₃ + |N₄| * K₄ + |N₅| * K₅ + K₆) * E_t ≤
      C_sum * E_t :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hE_nn
  have ht1 := mul_le_mul_of_nonneg_left hbI1 (abs_nonneg N₁)
  have ht2 := mul_le_mul_of_nonneg_left hbI2 (abs_nonneg N₂)
  have ht4 := mul_le_mul_of_nonneg_left hbI4 (abs_nonneg N₄)
  have ht5 := mul_le_mul_of_nonneg_left hbI5 (abs_nonneg N₅)
  have hbound : |N₁| * |multiplierI1 P g ψ t| + |N₂| * |multiplierI2 P φ ψ w t| +
      |multiplierI3 P φ ψ w t| + |N₄| * |multiplierI4 P φ ψ w t| +
      |N₅| * |multiplierI5 P ψ t| + |multiplierI6 P g φ ψ w t| ≤
      (|N₁| * K₁ + |N₂| * K₂ + K₃ + |N₄| * K₄ + |N₅| * K₅ + K₆) * E_t := by
    linarith only [ht1, ht2, hbI3, ht4, ht5, hbI6]
  exact habs_tot.trans (hbound.trans hsum_le)

/-- Equivalence `c₁ E(t) ≤ ℒ(t) ≤ c₂ E(t)` for `t ≥ 0` whenever `N ≥ C_sum + 1` (`main.tex:727`). -/
theorem lyapunovL_equiv_energy {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (hl : P.l * P.L < 1)
    (N₁ N₂ N₄ N₅ : ℝ) :
    ∃ C_sum > 0, ∀ {φ ψ w : ℝ → SpaceH1 P.L},
      ContinuousOn ψ (Ici 0) →
      (∀ τ ≥ 0, ψ τ ∈ MeanZeroH1 P.L) →
      (∀ τ ≥ 0, φ τ ∈ DirichletH1 P.L) →
      (∀ τ ≥ 0, w τ ∈ MeanZeroH1 P.L) →
      ∀ N : ℝ, C_sum + 1 ≤ N →
        ∀ t ≥ 0,
          (N - C_sum) * energy P g φ ψ w t ≤ lyapunovL P g N N₁ N₂ N₄ N₅ φ ψ w t ∧
          lyapunovL P g N N₁ N₂ N₄ N₅ φ ψ w t ≤ (N + C_sum) * energy P g φ ψ w t := by
  obtain ⟨C_sum, hC_pos, habs⟩ := lyapunovL_remainder_abs_le hA1 hl N₁ N₂ N₄ N₅
  refine ⟨C_sum, hC_pos, fun hψ_cont hψ_mz hφ_dir hw_mz N _ t ht ↦ ?_⟩
  have h := abs_le.mp (habs hψ_cont hψ_mz ht (hφ_dir t ht) (hw_mz t ht) N)
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩


/-! ### 2. Small-`l` Threshold and Differential Estimates `\eqref{e5s4}`, `\eqref{e6s4}` -/

/-- Explicit positive smallness threshold on `P.l` ensuring coercivity of the combined Lyapunov
derivative in Sections 4 and 5 (`main.tex:711-716`). -/
noncomputable def lyapunovSmallLThreshold (P : BresseParams) (g : ℝ → ℝ) : ℝ :=
  let g₀ := kernelMass g
  let c₀ := poincareConst P.L
  let N₂ := 1 / (2 * (P.k₁ + P.k₃ + 2 * c₀ * P.k₁ * P.k₃ / (P.k₂ - g₀)))
  min (1 / (2 * P.L))
    (min (1 / 4)
      (min ((P.k₁ + P.k₃) * N₂ / 4)
        (((P.k₂ - g₀) * P.k₃ * N₂ / 2) / (P.k₂ ^ 2 / (2 * P.k₃) + g₀ ^ 2 / P.k₃ + 1))))

lemma lyapunovSmallLThreshold_withCurvature (P : BresseParams) (l' : ℝ) (hl' : 0 < l')
    (g : ℝ → ℝ) :
    lyapunovSmallLThreshold (P.withCurvature l' hl') g = lyapunovSmallLThreshold P g := by
  unfold lyapunovSmallLThreshold
  simp only [BresseParams.withCurvature_L, BresseParams.withCurvature_k₁,
    BresseParams.withCurvature_k₂, BresseParams.withCurvature_k₃]

lemma lyapunovSmallLThreshold_pos {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) : 0 < lyapunovSmallLThreshold P g := by
  unfold lyapunovSmallLThreshold; dsimp only
  have hk₂g : 0 < P.k₂ - kernelMass g := sub_pos.mpr hA1.kernelMass_lt
  have hc₀ := poincareConst_pos P.hL
  have hden1 : 0 < 2 * (P.k₁ + P.k₃ + 2 * poincareConst P.L * P.k₁ * P.k₃ /
      (P.k₂ - kernelMass g)) := by
    have := P.hk₁; have := P.hk₃; positivity
  have hN₂ : 0 < 1 / (2 * (P.k₁ + P.k₃ + 2 * poincareConst P.L * P.k₁ * P.k₃ /
      (P.k₂ - kernelMass g))) := div_pos zero_lt_one hden1
  have h1 : 0 < 1 / (2 * P.L) := div_pos zero_lt_one (mul_pos two_pos P.hL)
  have h2 : 0 < (1 / 4 : ℝ) := by norm_num
  have h3 : 0 < (P.k₁ + P.k₃) * (1 / (2 * (P.k₁ + P.k₃ +
      2 * poincareConst P.L * P.k₁ * P.k₃ / (P.k₂ - kernelMass g)))) / 4 := by
    have := P.hk₁; have := P.hk₃; positivity
  have h4 : 0 < (((P.k₂ - kernelMass g) * P.k₃ *
      (1 / (2 * (P.k₁ + P.k₃ + 2 * poincareConst P.L * P.k₁ * P.k₃ /
        (P.k₂ - kernelMass g)))) / 2) /
      (P.k₂ ^ 2 / (2 * P.k₃) + (kernelMass g) ^ 2 / P.k₃ + 1)) := by
    have := P.hk₂; have := P.hk₃; have := hA1.kernelMass_nonneg; positivity
  exact lt_min h1 (lt_min h2 (lt_min h3 h4))

lemma mul_L_lt_one_of_le_lyapunovSmallLThreshold {P : BresseParams} {g : ℝ → ℝ}
    (hl : P.l ≤ lyapunovSmallLThreshold P g) : P.l * P.L < 1 := by
  have h1 : P.l ≤ 1 / (2 * P.L) := hl.trans (min_le_left _ _)
  have h2 : P.l * (2 * P.L) ≤ 1 := (le_div_iff₀ (mul_pos two_pos P.hL)).mp h1
  linarith only [h2, mul_pos P.hl P.hL]

private lemma lyapunov_combo_alg {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (hl : P.l ≤ lyapunovSmallLThreshold P g)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {c_max : ℝ} (hc_max : 1 ≤ c_max) :
    let g₀ := kernelMass g
    let c₀ := poincareConst P.L
    let N₂ := 1 / (2 * (P.k₁ + P.k₃ + 2 * c₀ * P.k₁ * P.k₃ / (P.k₂ - g₀)))
    let ε₀ := min 1 (P.l * P.ρ₁ / (4 * (1 + N₂)))
    let G₀ := ∫ s in (0 : ℝ)..t₀, g s
    let N₁ := (3 * P.k₃ * N₂ + (2 + N₂) * c_max / (P.ρ₂ * ε₀) + 1) / G₀
    let a_min := min P.ρ₂ (min (P.ρ₁ * (P.k₁ + P.k₃) * N₂ / 4)
      (min (P.l * P.ρ₁ / 2)
        (min (P.l * P.k₃ / 4) (min ((P.k₂ - g₀) * P.k₃ * N₂ / 2) (P.k₁ / 4)))))
    let A_max := max P.ρ₁ (max P.ρ₂ (max P.k₂ (max P.k₃ P.k₁)))
    let m_min := min P.ρ₁ (min P.ρ₂ (min (P.k₂ - g₀) (min P.k₃ P.k₁)))
    let C_δ := 2 / m_min * (1 + P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) + 1
    let β := a_min / A_max
    let δ := min 1 (min (P.ρ₁ * (P.k₁ + P.k₃) * N₂ / 4) (β / C_δ))
    0 < δ ∧ δ ≤ 1 ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∃ k > 0, ∃ c_L > 0, ∃ c_m > 0,
      ∀ {t : ℝ}, t₀ ≤ t →
        ∀ {X_φt X_ψt X_wt X_ψx X_B X_D M_g M_gd E_t E'_t d₁ d₂ d₃ d₄ d₅ d₆ : ℝ},
          0 ≤ X_φt → 0 ≤ X_ψt → 0 ≤ X_wt → 0 ≤ X_ψx → 0 ≤ X_B → 0 ≤ X_D →
          0 ≤ M_g → M_gd ≤ 0 → 0 ≤ E_t →
          E_t = (1 / 2 : ℝ) * (P.ρ₁ * X_φt + P.ρ₂ * X_ψt + P.ρ₁ * X_wt +
            (P.k₂ - ∫ s in (0 : ℝ)..t, g s) * X_ψx + P.k₃ * X_B + P.k₁ * X_D) +
            (1 / 2 : ℝ) * M_g →
          E'_t = -(1 / 2 : ℝ) * g t * X_ψx + (1 / 2 : ℝ) * M_gd →
          d₁ ≤ -P.ρ₂ * ((∫ s in (0 : ℝ)..t, g s) - δ) * X_ψt + δ * X_D +
            c_max * δ * X_ψx + (c_max / δ) * (M_g - M_gd) →
          d₂ ≤ P.k₁ ^ 2 * X_D - P.k₃ ^ 2 * X_B + (c_max / ε₀) * X_ψt +
            (ε₀ - P.ρ₁ * P.k₁) * X_φt + P.ρ₁ * P.k₃ * X_wt →
          d₃ ≤ P.l * P.k₁ * X_D - P.l * P.k₃ * X_B + (c_max / ε₀) * X_ψt +
            P.l * P.ρ₁ * X_φt + (ε₀ - P.l * P.ρ₁) * X_wt →
          d₄ ≤ -(P.ρ₁ * X_φt + P.ρ₂ * X_ψt + P.ρ₁ * X_wt) + P.k₁ * X_D + P.k₃ * X_B +
            (P.k₂ + δ - ∫ s in (0 : ℝ)..t, g s) * X_ψx + (c_max / δ) * M_g →
          d₅ ≤ P.ρ₂ * X_ψt +
            (P.k₁ / (2 * (P.k₁ / (P.k₂ - g₀))) + (∫ s in (0 : ℝ)..t, g s) + δ - P.k₂) * X_ψx +
            (c₀ * P.k₁ * (P.k₁ / (P.k₂ - g₀)) / 2) * X_D + (c_max / δ) * M_g →
          d₆ ≤ -P.k₁ * X_D +
            (P.l * P.k₂ * (P.k₃ / P.k₂) / 2 +
              (P.l * (P.k₃ / (2 * g₀)) / 2) * (∫ s in (0 : ℝ)..t, g s) + δ) * X_B +
            δ * X_φt +
            (P.l * P.k₂ / (2 * (P.k₃ / P.k₂)) +
              (P.l / (2 * (P.k₃ / (2 * g₀)))) * (∫ s in (0 : ℝ)..t, g s) +
              (c_max / δ) * g t) * X_ψx +
            ε₀ * X_wt + (c_max / ε₀) * X_ψt + (c_max / δ) * (M_g - M_gd) →
          N₁ * d₁ + N₂ * d₂ + d₃ + (P.k₃ * N₂) * d₄ + (4 * P.k₃ * N₂) * d₅ + d₆ ≤
            -k * E_t + (-c_L) * E'_t + c_m * M_g := by
  intro g₀ c₀ N₂ ε₀ G₀ N₁ a_min A_max m_min C_δ β δ
  have hk₂g : 0 < P.k₂ - g₀ := sub_pos.mpr hA1.kernelMass_lt
  have hg₀ : 0 < g₀ := hA1.kernelMass_pos
  have hc₀ : 0 < c₀ := poincareConst_pos P.hL
  have hG₀ : 0 < G₀ := hA1.integral_pos_of_pos ht₀
  have hN₂ : 0 < N₂ := by
    dsimp only [N₂]; have := P.hk₁; have := P.hk₃; positivity
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (by
    have := P.hl; have := P.hρ₁; positivity)
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀_le : ε₀ ≤ P.l * P.ρ₁ / (4 * (1 + N₂)) := min_le_right _ _
  have hN₁ : 0 < N₁ := by
    dsimp only [N₁]; have := P.hk₃; have := P.hρ₂; positivity
  have ha_min : 0 < a_min := lt_min P.hρ₂ (lt_min
    (by have := P.hρ₁; have := P.hk₁; have := P.hk₃; positivity)
    (lt_min (by have := P.hl; have := P.hρ₁; positivity)
      (lt_min (by have := P.hl; have := P.hk₃; positivity)
        (lt_min (by have := P.hk₃; positivity) (by have := P.hk₁; positivity)))))
  have hA_max : 0 < A_max := lt_of_lt_of_le P.hρ₁ (le_max_left _ _)
  have hm_min : 0 < m_min := lt_min P.hρ₁ (lt_min P.hρ₂ (lt_min hk₂g (lt_min P.hk₃ P.hk₁)))
  have hC_δ : 0 < C_δ := by
    have := P.hρ₂; have := P.hk₃; dsimp only [C_δ]; positivity
  have hβ : 0 < β := div_pos ha_min hA_max
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min
    (by have := P.hρ₁; have := P.hk₁; have := P.hk₃; positivity) (div_pos hβ hC_δ))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ ≤ P.ρ₁ * (P.k₁ + P.k₃) * N₂ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le3 : δ ≤ β / C_δ := (min_le_right _ _).trans (min_le_right _ _)
  let c_L := 2 * (N₁ + 1) * (c_max / δ)
  let c_m := β + (N₁ + 1 + 5 * P.k₃ * N₂) * (c_max / δ)
  have hc_L_pos : 0 < c_L := by dsimp only [c_L]; positivity
  have hc_m_pos : 0 < c_m := by have := P.hk₃; dsimp only [c_m]; positivity
  refine ⟨hδ, hδ_le1, hε₀, hε₀_le1, β, hβ, c_L, hc_L_pos, c_m, hc_m_pos, fun {t} ht
    {X_φt X_ψt X_wt X_ψx X_B X_D M_g M_gd E_t E'_t d₁ d₂ d₃ d₄ d₅ d₆}
    hX_φt hX_ψt hX_wt hX_ψx hX_B hX_D hM_g hM_gd hE_t hE_eq hE'_eq
    hd₁ hd₂ hd₃ hd₄ hd₅ hd₆ ↦ ?_⟩
  have ht0 : 0 ≤ t := ht₀.le.trans ht
  have hGt_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g s :=
    intervalIntegral.integral_nonneg ht0 fun s hs ↦ hA1.nonneg s hs.1
  have hGt_le : (∫ s in (0 : ℝ)..t, g s) ≤ g₀ := integral_kernel_le_kernelMass hA1 ht0
  have hGt_ge : G₀ ≤ ∫ s in (0 : ℝ)..t, g s := by
    dsimp only [G₀]
    rw [intervalIntegral.integral_of_le ht₀.le, intervalIntegral.integral_of_le ht0]
    exact setIntegral_mono_set (hA1.integrable.mono_set Ioc_subset_Ioi_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hA1.nonneg s hs.1.le)
      (Filter.Eventually.of_forall (Ioc_subset_Ioc_right ht))
  have hl_quarter : P.l ≤ 1 / 4 := (hl.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hl_N₂ : P.l ≤ (P.k₁ + P.k₃) * N₂ / 4 :=
    ((hl.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hl_ψx : P.l * (P.k₂ ^ 2 / (2 * P.k₃) + g₀ ^ 2 / P.k₃) ≤ (P.k₂ - g₀) * P.k₃ * N₂ / 2 := by
    have h1 : P.l ≤ ((P.k₂ - g₀) * P.k₃ * N₂ / 2) / (P.k₂ ^ 2 / (2 * P.k₃) + g₀ ^ 2 / P.k₃ + 1) :=
      ((hl.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hden : 0 < P.k₂ ^ 2 / (2 * P.k₃) + g₀ ^ 2 / P.k₃ + 1 := by
      have := P.hk₂; have := P.hk₃; positivity
    have h2 := (le_div_iff₀ hden).mp h1
    have hid : P.l * (P.k₂ ^ 2 / (2 * P.k₃) + g₀ ^ 2 / P.k₃) + P.l =
        P.l * (P.k₂ ^ 2 / (2 * P.k₃) + g₀ ^ 2 / P.k₃ + 1) := by ring
    linarith only [h2, hid, P.hl]
  have hN₂_id : (P.k₁ + P.k₃ + 2 * c₀ * P.k₁ * P.k₃ / (P.k₂ - g₀)) * N₂ = 1 / 2 := by
    set D := P.k₁ + P.k₃ + 2 * c₀ * P.k₁ * P.k₃ / (P.k₂ - g₀)
    have hD : D ≠ 0 := by have := P.hk₁; have := P.hk₃; positivity
    dsimp only [N₂]
    change D * (1 / (2 * D)) = 1 / 2
    rw [mul_one_div, mul_comm 2 D, ← div_div, div_self hD]
  have hN₁_id : N₁ * G₀ = 3 * P.k₃ * N₂ + (2 + N₂) * c_max / (P.ρ₂ * ε₀) + 1 := by
    dsimp only [N₁]; exact div_mul_cancel₀ _ hG₀.ne'
  have h_eps_bd : (1 + N₂) * ε₀ ≤ P.l * P.ρ₁ / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hε₀_le (by linarith only [hN₂] : 0 ≤ 1 + N₂)
    have h2 : (1 + N₂) * (P.l * P.ρ₁ / (4 * (1 + N₂))) = P.l * P.ρ₁ / 4 := by
      field_simp [(by linarith only [hN₂] : 1 + N₂ ≠ 0)]
    linarith only [h1, h2]
  have h_N₂_eps : N₂ * ε₀ ≤ (1 + N₂) * ε₀ :=
    mul_le_mul_of_nonneg_right (by linarith only) hε₀.le
  have h_one_eps : ε₀ ≤ (1 + N₂) * ε₀ :=
    le_mul_of_one_le_left hε₀.le (by linarith only [hN₂])
  have hc_φt : N₂ * (ε₀ - P.ρ₁ * P.k₁) + P.l * P.ρ₁ + (P.k₃ * N₂) * (-P.ρ₁) ≤ -a_min := by
    have ha1 : a_min ≤ P.ρ₁ * (P.k₁ + P.k₃) * N₂ / 4 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h1 : P.l * P.ρ₁ ≤ P.ρ₁ * (P.k₁ + P.k₃) * N₂ / 4 :=
      (mul_le_mul_of_nonneg_right hl_N₂ P.hρ₁.le).trans_eq (by ring)
    have h2 : N₂ * ε₀ ≤ P.l * P.ρ₁ / 4 := h_N₂_eps.trans h_eps_bd
    have hid : N₂ * (ε₀ - P.ρ₁ * P.k₁) + P.l * P.ρ₁ + (P.k₃ * N₂) * (-P.ρ₁) =
        N₂ * ε₀ + P.l * P.ρ₁ - P.ρ₁ * (P.k₁ + P.k₃) * N₂ := by ring
    linarith only [ha1, h1, h2, hid, mul_nonneg P.hl.le P.hρ₁.le]
  have hc_wt : N₂ * (P.ρ₁ * P.k₃) + (ε₀ - P.l * P.ρ₁) + (P.k₃ * N₂) * (-P.ρ₁) + ε₀ ≤ -a_min := by
    have ha1 : a_min ≤ P.l * P.ρ₁ / 2 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h1 : 2 * ε₀ ≤ P.l * P.ρ₁ / 2 := by linarith only [h_one_eps, h_eps_bd]
    have hid : N₂ * (P.ρ₁ * P.k₃) + (ε₀ - P.l * P.ρ₁) + (P.k₃ * N₂) * (-P.ρ₁) + ε₀ =
        2 * ε₀ - P.l * P.ρ₁ := by ring
    linarith only [ha1, h1, hid]
  have hc_ψt : -P.ρ₂ * N₁ * (∫ s in (0 : ℝ)..t, g s) + N₂ * (c_max / ε₀) + (c_max / ε₀) +
      (P.k₃ * N₂) * (-P.ρ₂) + (4 * P.k₃ * N₂) * P.ρ₂ + (c_max / ε₀) ≤ -a_min := by
    have ha1 : a_min ≤ P.ρ₂ := min_le_left _ _
    have h1 : P.ρ₂ * (N₁ * G₀) ≤ P.ρ₂ * (N₁ * ∫ s in (0 : ℝ)..t, g s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGt_ge hN₁.le) P.hρ₂.le
    have hid1 : P.ρ₂ * (N₁ * G₀) = P.ρ₂ * (3 * P.k₃ * N₂) +
        P.ρ₂ * ((2 + N₂) * c_max / (P.ρ₂ * ε₀)) + P.ρ₂ := by rw [hN₁_id]; ring
    have h2 : P.ρ₂ * ((2 + N₂) * c_max / (P.ρ₂ * ε₀)) =
        N₂ * (c_max / ε₀) + (c_max / ε₀) + (c_max / ε₀) := by
      field_simp [P.hρ₂.ne', hε₀.ne']; ring
    have hid2 : -P.ρ₂ * N₁ * (∫ s in (0 : ℝ)..t, g s) =
        -(P.ρ₂ * (N₁ * ∫ s in (0 : ℝ)..t, g s)) := by ring
    have hid3 : P.ρ₂ * (3 * P.k₃ * N₂) =
        (P.k₃ * N₂) * (-P.ρ₂) + (4 * P.k₃ * N₂) * P.ρ₂ := by ring
    linarith only [ha1, h1, hid1, h2, hid2, hid3]
  have hc_B : N₂ * (-P.k₃ ^ 2) + (-P.l * P.k₃) + (P.k₃ * N₂) * P.k₃ +
      (P.l * P.k₂ * (P.k₃ / P.k₂) / 2 +
        (P.l * (P.k₃ / (2 * g₀)) / 2) * (∫ s in (0 : ℝ)..t, g s)) ≤ -a_min := by
    have ha1 : a_min ≤ P.l * P.k₃ / 4 :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_left _ _)
    have h1 : P.l * P.k₂ * (P.k₃ / P.k₂) / 2 = P.l * P.k₃ / 2 := by
      field_simp [P.hk₂.ne']
    have h2 : (P.l * (P.k₃ / (2 * g₀)) / 2) * (∫ s in (0 : ℝ)..t, g s) ≤ P.l * P.k₃ / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hGt_le (by have := P.hl; have := P.hk₃; positivity :
        0 ≤ P.l * (P.k₃ / (2 * g₀)) / 2)
      have hid : (P.l * (P.k₃ / (2 * g₀)) / 2) * g₀ = P.l * P.k₃ / 4 := by
        field_simp [hg₀.ne']; ring
      linarith only [hmul, hid]
    have hidB : N₂ * (-P.k₃ ^ 2) + (-P.l * P.k₃) + (P.k₃ * N₂) * P.k₃ = -P.l * P.k₃ := by ring
    linarith only [ha1, h1, h2, hidB]
  have hc_ψx : (P.k₃ * N₂) * (P.k₂ - ∫ s in (0 : ℝ)..t, g s) +
      (4 * P.k₃ * N₂) * (P.k₁ / (2 * (P.k₁ / (P.k₂ - g₀))) + (∫ s in (0 : ℝ)..t, g s) - P.k₂) +
      (P.l * P.k₂ / (2 * (P.k₃ / P.k₂)) +
        (P.l / (2 * (P.k₃ / (2 * g₀)))) * (∫ s in (0 : ℝ)..t, g s)) ≤ -a_min := by
    have ha1 : a_min ≤ (P.k₂ - g₀) * P.k₃ * N₂ / 2 :=
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans (min_le_left _ _)
    have h1 : P.k₁ / (2 * (P.k₁ / (P.k₂ - g₀))) = (P.k₂ - g₀) / 2 := by
      field_simp [P.hk₁.ne', hk₂g.ne']
    have h2 : P.l * P.k₂ / (2 * (P.k₃ / P.k₂)) = P.l * (P.k₂ ^ 2 / (2 * P.k₃)) := by
      field_simp [P.hk₂.ne', P.hk₃.ne']
    have h3 : (P.l / (2 * (P.k₃ / (2 * g₀)))) * (∫ s in (0 : ℝ)..t, g s) ≤
        P.l * (g₀ ^ 2 / P.k₃) := by
      have hmul := mul_le_mul_of_nonneg_left hGt_le (by have := P.hl; have := P.hk₃; positivity :
        0 ≤ P.l / (2 * (P.k₃ / (2 * g₀))))
      have hid : (P.l / (2 * (P.k₃ / (2 * g₀)))) * g₀ = P.l * (g₀ ^ 2 / P.k₃) := by
        field_simp [P.hk₃.ne', hg₀.ne']
      linarith only [hmul, hid]
    have h4 : (P.k₃ * N₂) * (P.k₂ - ∫ s in (0 : ℝ)..t, g s) +
        (4 * P.k₃ * N₂) * ((P.k₂ - g₀) / 2 + (∫ s in (0 : ℝ)..t, g s) - P.k₂) ≤
        -(P.k₂ - g₀) * P.k₃ * N₂ := by
      have hid : (P.k₃ * N₂) * (P.k₂ - ∫ s in (0 : ℝ)..t, g s) +
          (4 * P.k₃ * N₂) * ((P.k₂ - g₀) / 2 + (∫ s in (0 : ℝ)..t, g s) - P.k₂) +
          (P.k₂ - g₀) * P.k₃ * N₂ = 3 * (P.k₃ * N₂) * ((∫ s in (0 : ℝ)..t, g s) - g₀) := by ring
      have hprod : 3 * (P.k₃ * N₂) * ((∫ s in (0 : ℝ)..t, g s) - g₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by have := P.hk₃; positivity) (sub_nonpos.mpr hGt_le)
      linarith only [hid, hprod]
    have hsplit : P.l * (P.k₂ ^ 2 / (2 * P.k₃) + g₀ ^ 2 / P.k₃) =
        P.l * (P.k₂ ^ 2 / (2 * P.k₃)) + P.l * (g₀ ^ 2 / P.k₃) := by ring
    rw [h1, h2]
    linarith only [ha1, h3, h4, hl_ψx, hsplit]
  have hc_D : N₂ * P.k₁ ^ 2 + P.l * P.k₁ + (P.k₃ * N₂) * P.k₁ +
      (4 * P.k₃ * N₂) * (c₀ * P.k₁ * (P.k₁ / (P.k₂ - g₀)) / 2) - P.k₁ ≤ -a_min := by
    have ha1 : a_min ≤ P.k₁ / 4 :=
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans (min_le_right _ _)
    have h1 : N₂ * P.k₁ ^ 2 + P.l * P.k₁ + (P.k₃ * N₂) * P.k₁ +
        (4 * P.k₃ * N₂) * (c₀ * P.k₁ * (P.k₁ / (P.k₂ - g₀)) / 2) - P.k₁ =
        -P.k₁ * (1 - (P.k₁ + P.k₃ + 2 * c₀ * P.k₁ * P.k₃ / (P.k₂ - g₀)) * N₂ - P.l) := by
      field_simp [hk₂g.ne']; ring
    rw [h1, hN₂_id]
    have h2 : P.k₁ * (1 / 4 : ℝ) ≤ P.k₁ * (1 - 1 / 2 - P.l) :=
      mul_le_mul_of_nonneg_left (by linarith only [hl_quarter]) P.hk₁.le
    linarith only [ha1, h2, show -P.k₁ * (1 - 1 / 2 - P.l) = -(P.k₁ * (1 - 1 / 2 - P.l)) by ring,
      show P.k₁ * (1 / 4 : ℝ) = P.k₁ / 4 by ring]
  have h_quad : -a_min * (X_φt + X_ψt + X_wt + X_ψx + X_B + X_D) ≤
      -2 * β * E_t + β * M_g := by
    have h1 : 2 * E_t - M_g ≤ A_max * (X_φt + X_ψt + X_wt + X_ψx + X_B + X_D) := by
      have hρ1 : P.ρ₁ ≤ A_max := le_max_left _ _
      have hρ2 : P.ρ₂ ≤ A_max := (le_max_left _ _).trans (le_max_right _ _)
      have hk2 : P.k₂ - ∫ s in (0 : ℝ)..t, g s ≤ A_max := by
        have h0 : P.k₂ ≤ A_max :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        linarith only [h0, hGt_nn]
      have hk3 : P.k₃ ≤ A_max :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)
      have hk1 : P.k₁ ≤ A_max :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)
      have t1 := mul_le_mul_of_nonneg_right hρ1 hX_φt
      have t2 := mul_le_mul_of_nonneg_right hρ2 hX_ψt
      have t3 := mul_le_mul_of_nonneg_right hρ1 hX_wt
      have t4 := mul_le_mul_of_nonneg_right hk2 hX_ψx
      have t5 := mul_le_mul_of_nonneg_right hk3 hX_B
      have t6 := mul_le_mul_of_nonneg_right hk1 hX_D
      linarith only [hE_eq, t1, t2, t3, t4, t5, t6,
        show A_max * (X_φt + X_ψt + X_wt + X_ψx + X_B + X_D) =
          A_max * X_φt + A_max * X_ψt + A_max * X_wt +
            A_max * X_ψx + A_max * X_B + A_max * X_D by ring]
    have h2 : β * (2 * E_t - M_g) ≤ β * (A_max * (X_φt + X_ψt + X_wt + X_ψx + X_B + X_D)) :=
      mul_le_mul_of_nonneg_left h1 hβ.le
    have h3 : β * (A_max * (X_φt + X_ψt + X_wt + X_ψx + X_B + X_D)) =
        a_min * (X_φt + X_ψt + X_wt + X_ψx + X_B + X_D) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hA_max.ne']
    linarith only [h2, h3, show β * (2 * E_t - M_g) = 2 * β * E_t - β * M_g by ring]
  have h_delta_rem : δ * (X_φt + P.ρ₂ * N₁ * X_ψt + (c_max * N₁ + 5 * P.k₃ * N₂) * X_ψx +
      X_B + N₁ * X_D) ≤ β * E_t := by
    have h_m : m_min * (X_φt + X_ψt + X_wt + X_ψx + X_B + X_D) ≤ 2 * E_t := by
      have hm1 : m_min ≤ P.ρ₁ := min_le_left _ _
      have hm2 : m_min ≤ P.ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
      have hm3 : m_min ≤ P.k₂ - ∫ s in (0 : ℝ)..t, g s := by
        have h0 : m_min ≤ P.k₂ - g₀ :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
        linarith only [h0, hGt_le]
      have hm4 : m_min ≤ P.k₃ :=
        (((min_le_right _ _).trans (min_le_right _ _)).trans
          (min_le_right _ _)).trans (min_le_left _ _)
      have hm5 : m_min ≤ P.k₁ :=
        (((min_le_right _ _).trans (min_le_right _ _)).trans
          (min_le_right _ _)).trans (min_le_right _ _)
      have t1 := mul_le_mul_of_nonneg_right hm1 hX_φt
      have t2 := mul_le_mul_of_nonneg_right hm2 hX_ψt
      have t3 := mul_le_mul_of_nonneg_right hm1 hX_wt
      have t4 := mul_le_mul_of_nonneg_right hm3 hX_ψx
      have t5 := mul_le_mul_of_nonneg_right hm4 hX_B
      have t6 := mul_le_mul_of_nonneg_right hm5 hX_D
      linarith only [hE_eq, hM_g, t1, t2, t3, t4, t5, t6,
        show m_min * (X_φt + X_ψt + X_wt + X_ψx + X_B + X_D) =
          m_min * X_φt + m_min * X_ψt + m_min * X_wt +
            m_min * X_ψx + m_min * X_B + m_min * X_D by ring]
    have hsum_le : X_φt + P.ρ₂ * N₁ * X_ψt + (c_max * N₁ + 5 * P.k₃ * N₂) * X_ψx +
        X_B + N₁ * X_D ≤
        (1 + P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) *
          (X_φt + X_ψt + X_wt + X_ψx + X_B + X_D) := by
      let S := X_φt + X_ψt + X_wt + X_ψx + X_B + X_D
      have hS_nn : 0 ≤ S := by linarith only [hX_φt, hX_ψt, hX_wt, hX_ψx, hX_B, hX_D]
      have s1 : X_φt ≤ S := by linarith only [hX_ψt, hX_wt, hX_ψx, hX_B, hX_D]
      have s2 : P.ρ₂ * N₁ * X_ψt ≤ (P.ρ₂ * N₁) * S :=
        mul_le_mul_of_nonneg_left (by linarith only [hX_φt, hX_wt, hX_ψx, hX_B, hX_D])
          (mul_nonneg P.hρ₂.le hN₁.le)
      have s3 : (c_max * N₁ + 5 * P.k₃ * N₂) * X_ψx ≤ (c_max * N₁ + 5 * P.k₃ * N₂) * S :=
        mul_le_mul_of_nonneg_left (by linarith only [hX_φt, hX_ψt, hX_wt, hX_B, hX_D])
          (by have := P.hk₃; positivity)
      have s4 : X_B ≤ S := by linarith only [hX_φt, hX_ψt, hX_wt, hX_ψx, hX_D]
      have s5 : N₁ * X_D ≤ N₁ * S :=
        mul_le_mul_of_nonneg_left (by linarith only [hX_φt, hX_ψt, hX_wt, hX_ψx, hX_B]) hN₁.le
      have hsub1 : (P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) * X_φt ≥ 0 :=
        mul_nonneg (by have := P.hk₃; have := P.hρ₂; positivity) hX_φt
      have hsub2 : (1 + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) * X_ψt ≥ 0 :=
        mul_nonneg (by have := P.hk₃; positivity) hX_ψt
      have hsub3 : (1 + P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) * X_wt ≥ 0 :=
        mul_nonneg (by have := P.hk₃; have := P.hρ₂; positivity) hX_wt
      have hsub4 : (1 + P.ρ₂ * N₁ + N₁) * X_ψx ≥ 0 :=
        mul_nonneg (by have := P.hρ₂; positivity) hX_ψx
      have hsub5 : (P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) * X_B ≥ 0 :=
        mul_nonneg (by have := P.hk₃; have := P.hρ₂; positivity) hX_B
      have hsub6 : (1 + P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂) * X_D ≥ 0 :=
        mul_nonneg (by have := P.hk₃; have := P.hρ₂; positivity) hX_D
      linarith only [hsub1, hsub2, hsub3, hsub4, hsub5, hsub6,
        show (1 + P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) *
            (X_φt + X_ψt + X_wt + X_ψx + X_B + X_D) -
          (X_φt + P.ρ₂ * N₁ * X_ψt + (c_max * N₁ + 5 * P.k₃ * N₂) * X_ψx + X_B + N₁ * X_D) =
          (P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) * X_φt +
          (1 + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) * X_ψt +
          (1 + P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) * X_wt +
          (1 + P.ρ₂ * N₁ + N₁) * X_ψx +
          (P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) * X_B +
          (1 + P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂) * X_D by ring]
    have hmul1 : (1 + P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) *
        (X_φt + X_ψt + X_wt + X_ψx + X_B + X_D) ≤ C_δ * E_t := by
      have hdiv : X_φt + X_ψt + X_wt + X_ψx + X_B + X_D ≤ (2 / m_min) * E_t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm_min, mul_comm]; exact h_m
      have h1 := mul_le_mul_of_nonneg_left hdiv (by have := P.hk₃; have := P.hρ₂; positivity :
        0 ≤ 1 + P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂ + N₁)
      have hidC : C_δ * E_t = (1 + P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) *
          ((2 / m_min) * E_t) + E_t := by dsimp only [C_δ]; ring
      linarith only [h1, hidC, hE_t]
    have hmul2 := mul_le_mul_of_nonneg_left (hsum_le.trans hmul1) hδ.le
    have hmul3 := mul_le_mul_of_nonneg_right hδ_le3 (mul_nonneg hC_δ.le hE_t)
    have h3 : (β / C_δ) * (C_δ * E_t) = β * E_t := by field_simp [hC_δ.ne']
    linarith only [hmul2, hmul3, h3]
  have h_mem_rem : (N₁ + 1) * (c_max / δ) * (M_g - M_gd) +
      (5 * P.k₃ * N₂) * (c_max / δ) * M_g + (c_max / δ) * g t * X_ψx ≤
      (-c_L) * E'_t + (N₁ + 1 + 5 * P.k₃ * N₂) * (c_max / δ) * M_g := by
    have h_cmax : 0 ≤ c_max / δ := by positivity
    have h_gx_nn : 0 ≤ g t * X_ψx := mul_nonneg (hA1.nonneg t ht0) hX_ψx
    have h_n1 : (c_max / δ) * (g t * X_ψx) ≤ (N₁ + 1) * ((c_max / δ) * (g t * X_ψx)) :=
      le_mul_of_one_le_left (mul_nonneg h_cmax h_gx_nn) (by linarith only [hN₁])
    have hidR : (-c_L) * E'_t + (N₁ + 1 + 5 * P.k₃ * N₂) * (c_max / δ) * M_g =
        (N₁ + 1) * (c_max / δ) * (M_g - M_gd) + (5 * P.k₃ * N₂) * (c_max / δ) * M_g +
          (N₁ + 1) * ((c_max / δ) * (g t * X_ψx)) := by
      dsimp only [c_L]; rw [hE'_eq]; ring
    linarith only [h_n1, hidR,
      show (c_max / δ) * (g t * X_ψx) = (c_max / δ) * g t * X_ψx by ring]
  have hcomb : N₁ * d₁ + N₂ * d₂ + d₃ + (P.k₃ * N₂) * d₄ + (4 * P.k₃ * N₂) * d₅ + d₆ ≤
      (N₂ * (ε₀ - P.ρ₁ * P.k₁) + P.l * P.ρ₁ + (P.k₃ * N₂) * (-P.ρ₁)) * X_φt +
      (-P.ρ₂ * N₁ * (∫ s in (0 : ℝ)..t, g s) + N₂ * (c_max / ε₀) + (c_max / ε₀) +
        (P.k₃ * N₂) * (-P.ρ₂) + (4 * P.k₃ * N₂) * P.ρ₂ + (c_max / ε₀)) * X_ψt +
      (N₂ * (P.ρ₁ * P.k₃) + (ε₀ - P.l * P.ρ₁) + (P.k₃ * N₂) * (-P.ρ₁) + ε₀) * X_wt +
      ((P.k₃ * N₂) * (P.k₂ - ∫ s in (0 : ℝ)..t, g s) +
        (4 * P.k₃ * N₂) * (P.k₁ / (2 * (P.k₁ / (P.k₂ - g₀))) + (∫ s in (0 : ℝ)..t, g s) - P.k₂) +
        (P.l * P.k₂ / (2 * (P.k₃ / P.k₂)) +
          (P.l / (2 * (P.k₃ / (2 * g₀)))) * (∫ s in (0 : ℝ)..t, g s))) * X_ψx +
      (N₂ * (-P.k₃ ^ 2) + (-P.l * P.k₃) + (P.k₃ * N₂) * P.k₃ +
        (P.l * P.k₂ * (P.k₃ / P.k₂) / 2 +
          (P.l * (P.k₃ / (2 * g₀)) / 2) * (∫ s in (0 : ℝ)..t, g s))) * X_B +
      (N₂ * P.k₁ ^ 2 + P.l * P.k₁ + (P.k₃ * N₂) * P.k₁ +
        (4 * P.k₃ * N₂) * (c₀ * P.k₁ * (P.k₁ / (P.k₂ - g₀)) / 2) - P.k₁) * X_D +
      δ * (X_φt + P.ρ₂ * N₁ * X_ψt + (c_max * N₁ + 5 * P.k₃ * N₂) * X_ψx +
        X_B + N₁ * X_D) +
      ((N₁ + 1) * (c_max / δ) * (M_g - M_gd) +
        (5 * P.k₃ * N₂) * (c_max / δ) * M_g + (c_max / δ) * g t * X_ψx) := by
    have hmul := add_le_add
      (add_le_add
        (add_le_add
          (add_le_add
            (add_le_add
              (mul_le_mul_of_nonneg_left hd₁ hN₁.le)
              (mul_le_mul_of_nonneg_left hd₂ hN₂.le))
            hd₃)
          (mul_le_mul_of_nonneg_left hd₄ (mul_nonneg P.hk₃.le hN₂.le)))
        (mul_le_mul_of_nonneg_left hd₅ (by have := P.hk₃; positivity : 0 ≤ 4 * P.k₃ * N₂)))
      hd₆
    exact hmul.trans_eq (by ring)
  have h1 := mul_le_mul_of_nonneg_right hc_φt hX_φt
  have h2 := mul_le_mul_of_nonneg_right hc_ψt hX_ψt
  have h3 := mul_le_mul_of_nonneg_right hc_wt hX_wt
  have h4 := mul_le_mul_of_nonneg_right hc_ψx hX_ψx
  have h5 := mul_le_mul_of_nonneg_right hc_B hX_B
  have h6 := mul_le_mul_of_nonneg_right hc_D hX_D
  dsimp only [c_m]
  linarith only [hcomb, h1, h2, h3, h4, h5, h6, h_quad, h_delta_rem, h_mem_rem,
    show (-a_min) * X_φt + (-a_min) * X_ψt + (-a_min) * X_wt +
        (-a_min) * X_ψx + (-a_min) * X_B + (-a_min) * X_D =
      -a_min * (X_φt + X_ψt + X_wt + X_ψx + X_B + X_D) by ring,
    show (-2 * β * E_t + β * M_g) + β * E_t +
        ((-c_L) * E'_t + (N₁ + 1 + 5 * P.k₃ * N₂) * (c_max / δ) * M_g) =
      -β * E_t + (-c_L) * E'_t + (β + (N₁ + 1 + 5 * P.k₃ * N₂) * (c_max / δ)) * M_g by ring]

/-- **General Lyapunov Differential Inequality** (`\eqref{e5s4}`, `main.tex:723-726`):
when `k₁ = k₃` and `l ≤ lyapunovSmallLThreshold P g`, for any `t₀ > 0` there exist fixed positive
weights `(N₁, N₂, N₄, N₅)` and constants `(k, c_L, c_m, C_sum)` independent of `N` such that for any
`N : ℝ` and any strong solution `(φ, ψ, w)`, `ℒ(t)` is right-differentiable on `[0, ∞)` and
satisfies `\eqref{e5s4}` for all `t ≥ t₀`. -/
theorem lyapunovL_deriv_general {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (hk₁₃ : P.k₁ = P.k₃)
    (hl : P.l ≤ lyapunovSmallLThreshold P g) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ N₁ > 0, ∃ N₂ > 0, ∃ N₄ > 0, ∃ N₅ > 0,
      ∃ k > 0, ∃ c_L > 0, ∃ c_m > 0, ∃ C_sum > 0,
        ∀ {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
          {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
          {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
          {φ ψ w : ℝ → SpaceH2 P.L},
          IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w →
          ∀ N : ℝ,
            (∀ t ≥ 0,
              |lyapunovL P g N N₁ N₂ N₄ N₅
                  (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
                  (fun τ ↦ h2ToH1L P.L (w τ)) t -
                N * energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
                  (fun τ ↦ h2ToH1L P.L (w τ)) t| ≤
              C_sum * energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
                (fun τ ↦ h2ToH1L P.L (w τ)) t) ∧
            ∃ L' : ℝ → ℝ,
              (∀ t ≥ 0, HasDerivWithinAt
                (lyapunovL P g N N₁ N₂ N₄ N₅
                  (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
                  (fun τ ↦ h2ToH1L P.L (w τ)))
                (L' t) (Ici 0) t) ∧
              (∀ t ≥ t₀,
                L' t ≤ -k * energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
                    (fun τ ↦ h2ToH1L P.L (w τ)) t +
                  (N - c_L) * energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t +
                  c_m * memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t +
                  (P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂) *
                    ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ) := by
  let g₀ := kernelMass g
  let c₀ := poincareConst P.L
  let c_max := max (cI1 P g) (max (cI2 P) (max (cI3 P) (max (cI4 g) (max (cI5 g) (cI6 P g)))))
  have hc_max : 1 ≤ c_max := (cI1_ge_one P g).trans (le_max_left _ _)
  let N₂ := 1 / (2 * (P.k₁ + P.k₃ + 2 * c₀ * P.k₁ * P.k₃ / (P.k₂ - g₀)))
  let ε₀ := min 1 (P.l * P.ρ₁ / (4 * (1 + N₂)))
  let G₀ := ∫ s in (0 : ℝ)..t₀, g s
  let N₁ := (3 * P.k₃ * N₂ + (2 + N₂) * c_max / (P.ρ₂ * ε₀) + 1) / G₀
  let N₄ := P.k₃ * N₂
  let N₅ := 4 * P.k₃ * N₂
  have hk₂g : 0 < P.k₂ - g₀ := sub_pos.mpr hA1.kernelMass_lt
  have hc₀ : 0 < c₀ := poincareConst_pos P.hL
  have hG₀ : 0 < G₀ := hA1.integral_pos_of_pos ht₀
  have hN₂ : 0 < N₂ := by dsimp only [N₂]; have := P.hk₁; have := P.hk₃; positivity
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (by have := P.hl; have := P.hρ₁; positivity)
  have hN₁ : 0 < N₁ := by dsimp only [N₁]; have := P.hk₃; have := P.hρ₂; positivity
  obtain ⟨hδ, hδ_le1, _, hε₀_le1, k, hk, c_L, hc_L, c_m, hc_m, halg⟩ :=
    lyapunov_combo_alg hA1 hl ht₀ hc_max
  obtain ⟨C_sum, hC_sum, hrem⟩ :=
    lyapunovL_remainder_abs_le hA1 (mul_L_lt_one_of_le_lyapunovSmallLThreshold hl) N₁ N₂ N₄ N₅
  refine ⟨N₁, hN₁, N₂, hN₂, N₄, mul_pos P.hk₃ hN₂, N₅,
    mul_pos (mul_pos (by norm_num) P.hk₃) hN₂, k, hk, c_L, hc_L, c_m, hc_m, C_sum, hC_sum, ?_⟩
  intro φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w hS N
  let φ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
  let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
  let w₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
  have hW := hS.toIsWeakSolution hA1.continuousOn
  refine ⟨fun t ht ↦ hrem hW.cont_ψ hW.mem_ψ ht (hW.mem_φ t ht) (hW.mem_w t ht) N, ?_⟩
  let a_min := min P.ρ₂ (min (P.ρ₁ * (P.k₁ + P.k₃) * N₂ / 4)
    (min (P.l * P.ρ₁ / 2)
      (min (P.l * P.k₃ / 4) (min ((P.k₂ - g₀) * P.k₃ * N₂ / 2) (P.k₁ / 4)))))
  let A_max := max P.ρ₁ (max P.ρ₂ (max P.k₂ (max P.k₃ P.k₁)))
  let m_min := min P.ρ₁ (min P.ρ₂ (min (P.k₂ - g₀) (min P.k₃ P.k₁)))
  let C_δ := 2 / m_min * (1 + P.ρ₂ * N₁ + c_max * N₁ + 5 * P.k₃ * N₂ + N₁) + 1
  let β := a_min / A_max
  let δ := min 1 (min (P.ρ₁ * (P.k₁ + P.k₃) * N₂ / 4) (β / C_δ))
  let δ₂ := P.k₁ / (P.k₂ - g₀)
  let ε₁ := P.k₃ / P.k₂
  let ε₂ := P.k₃ / (2 * g₀)
  have hδ₂ : 0 < δ₂ := div_pos P.hk₁ hk₂g
  have hε₁ : 0 < ε₁ := div_pos P.hk₃ P.hk₂
  have hε₂ : 0 < ε₂ := div_pos P.hk₃ (mul_pos two_pos hA1.kernelMass_pos)
  have hex : ∀ t ≥ 0, ∃ dL : ℝ,
      HasDerivWithinAt (lyapunovL P g N N₁ N₂ N₄ N₅ φ₁t ψ₁t w₁t) dL (Ici 0) t ∧
      (t₀ ≤ t →
        dL ≤ -k * energy P g φ₁t ψ₁t w₁t t +
          (N - c_L) * energyDeriv P g ψ₁t t +
          c_m * memoryConv g (fun s ↦ h1DerivL P.L (ψ₁t s)) t +
          (P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂) *
            ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ) := by
    intro t ht
    obtain ⟨d₁, hd₁_has, hd₁_le⟩ := multiplierI1_deriv_le_explicit hA1 hW t ht δ hδ hδ_le1
    obtain ⟨d₂, hd₂_has, hd₂_le⟩ := multiplierI2_deriv_le_explicit hW t ht ε₀ hε₀ 1 zero_lt_one
    obtain ⟨d₃, hd₃_has, hd₃_le⟩ := multiplierI3_deriv_le_explicit hS t ht ε₀ hε₀
    obtain ⟨d₄, hd₄_has, hd₄_le⟩ := multiplierI4_deriv_le_explicit hA1 hW t ht δ hδ
    obtain ⟨d₅, hd₅_has, hd₅_le⟩ := multiplierI5_deriv_le_explicit hA1 hW t ht δ hδ δ₂ hδ₂
    obtain ⟨d₆, hd₆_has, hd₆_le⟩ :=
      multiplierI6_deriv_le_explicit hA1 hS t ht ε₀ hε₀ hε₀_le1 ε₁ hε₁ ε₂ hε₂ δ hδ
    have hdE := hasDerivWithinAt_energy_strong hA1 hS ht
    have hsum_has : HasDerivWithinAt (lyapunovL P g N N₁ N₂ N₄ N₅ φ₁t ψ₁t w₁t)
        (N * energyDeriv P g ψ₁t t + N₁ * d₁ + N₂ * d₂ + d₃ + N₄ * d₄ + N₅ * d₅ + d₆)
        (Ici 0) t := by
      have h0 := ((((((hdE.const_mul N).fun_add (hd₁_has.const_mul N₁)).fun_add
        (hd₂_has.const_mul N₂)).fun_add hd₃_has).fun_add
        (hd₄_has.const_mul N₄)).fun_add (hd₅_has.const_mul N₅)).fun_add hd₆_has
      refine h0.congr (fun τ _ ↦ ?_) ?_
      · rw [lyapunovL_def]
      · rw [lyapunovL_def]
    refine ⟨_, hsum_has, fun ht_t0 ↦ ?_⟩
    let X_φt := ‖h1ValL P.L (dtH1 φ t)‖ ^ 2
    let X_ψt := ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2
    let X_wt := ‖h1ValL P.L (dtH1 w t)‖ ^ 2
    let X_ψx := ‖h1DerivL P.L (ψ₁t t)‖ ^ 2
    let X_B := ‖h1DerivL P.L (w₁t t) - P.l • h2ValL P.L (φ t)‖ ^ 2
    let X_D := ‖h1DerivL P.L (φ₁t t) + h2ValL P.L (ψ t) + P.l • h2ValL P.L (w t)‖ ^ 2
    let M_g := memoryConv g (fun s ↦ h1DerivL P.L (ψ₁t s)) t
    let M_gd := memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (ψ₁t s)) t
    have hM_g_nn : 0 ≤ M_g := memoryConv_nonneg hA1.nonneg _ ht
    have hM_gd_np : M_gd ≤ 0 := by
      dsimp only [M_gd]; rw [memoryConv_def]
      have hpos : 0 ≤ ∫ s in (0 : ℝ)..t,
          -(kernelDeriv g (t - s) * ‖h1DerivL P.L (ψ₁t t) - h1DerivL P.L (ψ₁t s)‖ ^ 2) :=
        intervalIntegral.integral_nonneg ht fun s hs ↦
          neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
            (hA1.kernelDeriv_nonpos (sub_nonneg.mpr hs.2)) (sq_nonneg _))
      rw [intervalIntegral.integral_neg] at hpos
      linarith only [hpos]
    have hE_eq : energy P g φ₁t ψ₁t w₁t t = (1 / 2 : ℝ) * (P.ρ₁ * X_φt + P.ρ₂ * X_ψt +
        P.ρ₁ * X_wt + (P.k₂ - ∫ s in (0 : ℝ)..t, g s) * X_ψx + P.k₃ * X_B + P.k₁ * X_D) +
        (1 / 2 : ℝ) * M_g := by
      dsimp only [X_φt, X_ψt, X_wt, X_ψx, X_B, X_D, M_g, φ₁t, ψ₁t, w₁t]
      exact energy_comp_h2ToH1L g hS.diff_φ hS.diff_ψ hS.diff_w ht
    have hE'_eq : energyDeriv P g ψ₁t t = -(1 / 2 : ℝ) * g t * X_ψx + (1 / 2 : ℝ) * M_gd := by
      dsimp only [X_ψx, M_gd]; rw [energyDeriv_def]
    have hc1_le : cI1 P g ≤ c_max := le_max_left _ _
    have hc2_le : cI2 P ≤ c_max := (le_max_left _ _).trans (le_max_right _ _)
    have hc3_le : cI3 P ≤ c_max :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hc4_le : cI4 g ≤ c_max :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)
    have hc5_le : cI5 g ≤ c_max :=
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)
    have hc6_le : cI6 P g ≤ c_max :=
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)
    have hd1' : d₁ ≤ -P.ρ₂ * ((∫ s in (0 : ℝ)..t, g s) - δ) * X_ψt + δ * X_D +
        c_max * δ * X_ψx + (c_max / δ) * (M_g - M_gd) := by
      rw [dtL2_comp_h2ToH1L hS.diff_ψ ht] at hd₁_le
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1_le hδ.le)
        (sq_nonneg ‖h1DerivL P.L (ψ₁t t)‖)
      have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc1_le hδ.le)
        (sub_nonneg.mpr (hM_gd_np.trans hM_g_nn))
      dsimp only [X_ψt, X_D, X_ψx, M_g, M_gd, φ₁t, ψ₁t, w₁t] at hd₁_le h1 h2 ⊢
      rw [h2ValL_apply P.L (ψ t), h2ValL_apply P.L (w t)]
      linarith only [hd₁_le, h1, h2]
    have hd2' : d₂ ≤ P.k₁ ^ 2 * X_D - P.k₃ ^ 2 * X_B + (c_max / ε₀) * X_ψt +
        (ε₀ - P.ρ₁ * P.k₁) * X_φt + P.ρ₁ * P.k₃ * X_wt := by
      rw [dtL2_comp_h2ToH1L hS.diff_φ ht, dtL2_comp_h2ToH1L hS.diff_ψ ht,
        dtL2_comp_h2ToH1L hS.diff_w ht] at hd₂_le
      have hk_diff : P.k₃ - P.k₁ = 0 := by rw [hk₁₃, sub_self]
      simp only [hk_diff, abs_zero, mul_zero, zero_mul, zero_div, add_zero] at hd₂_le
      have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc2_le hε₀.le)
        (sq_nonneg ‖h1ValL P.L (dtH1 ψ t)‖)
      dsimp only [X_φt, X_ψt, X_wt, X_B, X_D, φ₁t, ψ₁t, w₁t] at hd₂_le h1 ⊢
      rw [h2ValL_apply P.L (φ t), h2ValL_apply P.L (ψ t), h2ValL_apply P.L (w t)]
      linarith only [hd₂_le, h1]
    have hd3' : d₃ ≤ P.l * P.k₁ * X_D - P.l * P.k₃ * X_B + (c_max / ε₀) * X_ψt +
        P.l * P.ρ₁ * X_φt + (ε₀ - P.l * P.ρ₁) * X_wt := by
      have hk_rat : P.k₃ / P.k₁ = 1 := by rw [hk₁₃, div_self P.hk₃.ne']
      have hk_sq : P.l * P.k₃ ^ 2 / P.k₁ = P.l * P.k₃ := by
        rw [hk₁₃]; field_simp [P.hk₃.ne']
      have hk_ρ : P.l * P.ρ₁ * P.k₃ / P.k₁ = P.l * P.ρ₁ := by
        rw [hk₁₃]; field_simp [P.hk₃.ne']
      rw [hk_rat, hk_sq, hk_ρ] at hd₃_le
      simp only [sub_self, mul_zero, zero_mul, add_zero] at hd₃_le
      have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc3_le hε₀.le)
        (sq_nonneg ‖h1ValL P.L (dtH1 ψ t)‖)
      dsimp only [X_φt, X_ψt, X_wt, X_B, X_D, φ₁t, ψ₁t, w₁t] at hd₃_le h1 ⊢
      linarith only [hd₃_le, h1]
    have hd4' : d₄ ≤ -(P.ρ₁ * X_φt + P.ρ₂ * X_ψt + P.ρ₁ * X_wt) + P.k₁ * X_D + P.k₃ * X_B +
        (P.k₂ + δ - ∫ s in (0 : ℝ)..t, g s) * X_ψx + (c_max / δ) * M_g := by
      rw [dtL2_comp_h2ToH1L hS.diff_φ ht, dtL2_comp_h2ToH1L hS.diff_ψ ht,
        dtL2_comp_h2ToH1L hS.diff_w ht] at hd₄_le
      have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc4_le hδ.le) hM_g_nn
      dsimp only [X_φt, X_ψt, X_wt, X_ψx, X_B, X_D, M_g, φ₁t, ψ₁t, w₁t] at hd₄_le h1 ⊢
      rw [h2ValL_apply P.L (φ t), h2ValL_apply P.L (ψ t), h2ValL_apply P.L (w t)]
      linarith only [hd₄_le, h1]
    have hd5' : d₅ ≤ P.ρ₂ * X_ψt +
        (P.k₁ / (2 * (P.k₁ / (P.k₂ - g₀))) + (∫ s in (0 : ℝ)..t, g s) + δ - P.k₂) * X_ψx +
        (c₀ * P.k₁ * (P.k₁ / (P.k₂ - g₀)) / 2) * X_D + (c_max / δ) * M_g := by
      rw [dtL2_comp_h2ToH1L hS.diff_ψ ht] at hd₅_le
      have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc5_le hδ.le) hM_g_nn
      dsimp only [X_ψt, X_ψx, X_D, M_g, c₀, δ₂, φ₁t, ψ₁t, w₁t] at hd₅_le h1 ⊢
      rw [h2ValL_apply P.L (ψ t), h2ValL_apply P.L (w t)]
      linarith only [hd₅_le, h1]
    have hd6' : d₆ - (P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂) *
        ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ ≤
        -P.k₁ * X_D +
          (P.l * P.k₂ * (P.k₃ / P.k₂) / 2 +
            (P.l * (P.k₃ / (2 * g₀)) / 2) * (∫ s in (0 : ℝ)..t, g s) + δ) * X_B +
          δ * X_φt +
          (P.l * P.k₂ / (2 * (P.k₃ / P.k₂)) +
            (P.l / (2 * (P.k₃ / (2 * g₀)))) * (∫ s in (0 : ℝ)..t, g s) +
            (c_max / δ) * g t) * X_ψx +
          ε₀ * X_wt + (c_max / ε₀) * X_ψt + (c_max / δ) * (M_g - M_gd) := by
      have hid1 : P.l * P.k₂ * P.k₃ * ε₁ / (2 * P.k₁) = P.l * P.k₂ * (P.k₃ / P.k₂) / 2 := by
        dsimp only [ε₁]; rw [hk₁₃]; field_simp [P.hk₃.ne', P.hk₂.ne']
      have hid2 : P.l * P.k₃ * ε₂ / (2 * P.k₁) = P.l * (P.k₃ / (2 * g₀)) / 2 := by
        dsimp only [ε₂]; rw [hk₁₃]; field_simp [P.hk₃.ne', hA1.kernelMass_pos.ne']
      have hid3 : P.l * P.k₂ * P.k₃ / (2 * P.k₁ * ε₁) = P.l * P.k₂ / (2 * (P.k₃ / P.k₂)) := by
        dsimp only [ε₁]; rw [hk₁₃]; field_simp [P.hk₃.ne', P.hk₂.ne']
      have hid4 : P.l * P.k₃ / (2 * P.k₁ * ε₂) = P.l / (2 * (P.k₃ / (2 * g₀))) := by
        dsimp only [ε₂]; rw [hk₁₃]; field_simp [P.hk₃.ne', hA1.kernelMass_pos.ne']
      rw [hid1, hid2, hid3, hid4] at hd₆_le
      have h1 : (P.l * P.k₂ / (2 * (P.k₃ / P.k₂)) +
          (P.l / (2 * (P.k₃ / (2 * g₀)))) * (∫ s in (0 : ℝ)..t, g s) +
          (cI6 P g / δ) * g t) * X_ψx ≤
          (P.l * P.k₂ / (2 * (P.k₃ / P.k₂)) +
          (P.l / (2 * (P.k₃ / (2 * g₀)))) * (∫ s in (0 : ℝ)..t, g s) +
          (c_max / δ) * g t) * X_ψx :=
        mul_le_mul_of_nonneg_right
          (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc6_le hδ.le)
              (hA1.nonneg t ht)))
          (sq_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc6_le hε₀.le)
        (sq_nonneg ‖h1ValL P.L (dtH1 ψ t)‖)
      have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc6_le hδ.le)
        (sub_nonneg.mpr (hM_gd_np.trans hM_g_nn))
      dsimp only [X_φt, X_ψt, X_wt, X_ψx, X_B, X_D, M_g, M_gd, φ₁t, ψ₁t,
        w₁t] at hd₆_le h1 h2 h3 ⊢
      linarith only [hd₆_le, h1, h2, h3]
    have h_alg := halg ht_t0 (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (sq_nonneg _) (sq_nonneg _) hM_g_nn hM_gd_np (energy_nonneg hA1 φ₁t ψ₁t w₁t ht)
      hE_eq hE'_eq hd1' hd2' hd3' hd4' hd5' hd6'
    dsimp only [N₄, N₅, M_g, φ₁t, ψ₁t, w₁t] at h_alg ⊢
    linarith only [h_alg,
      show N * energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t +
          (-c_L) * energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t =
        (N - c_L) * energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t by ring]
  refine ⟨fun t ↦ if ht : 0 ≤ t then Classical.choose (hex t ht) else 0,
    fun t ht ↦ ?_, fun t ht_t0 ↦ ?_⟩
  · simpa only [ht, ↓reduceDIte] using (Classical.choose_spec (hex t ht)).1
  · have ht : 0 ≤ t := ht₀.le.trans ht_t0
    simpa only [ht, ↓reduceDIte] using (Classical.choose_spec (hex t ht)).2 ht_t0

/-- **Equal-Speed Lyapunov Differential Inequality** (`\eqref{e6s4}`, `main.tex:727-730`):
under `(A1)`, equal wave speeds (`k₁ / ρ₁ = k₂ / ρ₂` and `k₁ = k₃`), and
`l ≤ lyapunovSmallLThreshold P g`, for any `t₀ > 0` there exist constants `c₁, c₂, k, c_m > 0`
(depending only on `P, g, t₀` and independent of initial data) such that for every strong
solution `(φ, ψ, w)`, there exists `L : ℝ → ℝ` with `c₁ E(t) ≤ L(t) ≤ c₂ E(t)` on `[0, ∞)` and
`L'(t) ≤ -k E(t) + c_m (g ∘ ψ_x)(t)` for all `t ≥ t₀`. -/
theorem lyapunovL_deriv_equalWaveSpeeds {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (hEqual : P.EqualWaveSpeeds)
    (hl : P.l ≤ lyapunovSmallLThreshold P g) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ k > 0, ∃ c_m > 0,
      ∀ {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
        {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
        {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
        {φ ψ w : ℝ → SpaceH2 P.L},
        IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w →
        ∃ L L' : ℝ → ℝ,
          (∀ t ≥ 0,
            c₁ * energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
              (fun τ ↦ h2ToH1L P.L (w τ)) t ≤ L t ∧
            L t ≤ c₂ * energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
              (fun τ ↦ h2ToH1L P.L (w τ)) t) ∧
          (∀ t ≥ 0, HasDerivWithinAt L (L' t) (Ici 0) t) ∧
          (∀ t ≥ t₀,
            L' t ≤ -k * energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
                (fun τ ↦ h2ToH1L P.L (w τ)) t +
              c_m * memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t) := by
  obtain ⟨N₁, hN₁, N₂, hN₂, N₄, hN₄, N₅, hN₅, k, hk, c_L, hc_L, c_m, hc_m, C_sum, hC_sum, hgen⟩ :=
    lyapunovL_deriv_general hA1 ((BresseParams.equalWaveSpeeds_iff P).mp hEqual).2 hl ht₀
  let N := max (c_L + 1) (C_sum + 1)
  have hN_cL : 0 < N - c_L := by
    have : c_L + 1 ≤ N := le_max_left _ _; linarith only [this]
  have hN_Csum : 0 < N - C_sum := by
    have : C_sum + 1 ≤ N := le_max_right _ _; linarith only [this]
  refine ⟨N - C_sum, hN_Csum, N + C_sum, by positivity, k, hk, c_m, hc_m, ?_⟩
  intro φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w hS
  obtain ⟨hrem, L', hL'_has, hL'_le⟩ := hgen hS N
  let φ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
  let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
  let w₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
  refine ⟨lyapunovL P g N N₁ N₂ N₄ N₅ φ₁t ψ₁t w₁t, L', fun t ht ↦ ?_, hL'_has, fun t ht ↦ ?_⟩
  · have h := abs_le.mp (hrem t ht)
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · have ht0 : 0 ≤ t := ht₀.le.trans ht
    have h1 := hL'_le t ht
    have hcoup : P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂ = 0 := by
      have hsp := ((BresseParams.equalWaveSpeeds_iff P).mp hEqual).1
      field_simp [P.hk₁.ne', P.hρ₁.ne', P.hρ₂.ne'] at hsp ⊢; linarith only [hsp]
    have hdiss : (N - c_L) * energyDeriv P g ψ₁t t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hN_cL.le (energyDeriv_nonpos hA1 ψ₁t ht0)
    rw [hcoup, zero_mul, add_zero] at h1
    dsimp only [φ₁t, ψ₁t, w₁t] at h1 hdiss ⊢
    linarith only [h1, hdiss]

end Papers.arxiv_2102_12590
end
