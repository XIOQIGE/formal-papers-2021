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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2102_12590.Solutions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Section 2 Kernel Integrability and Spatial-Mean Reduction

This module formalizes the first part of Section 2 of `arXiv:2102.12590v1`:
1. Strict positivity of the total kernel mass `g₀ = ∫_0^∞ g(s) ds` and **Lemma 2.1**
   (`\label{l1s2}`, `main.tex:359-371`): integrability of `t ↦ ξ(t) g(t)^{1 - σ}` on `(0, ∞)`
   for `0 < σ < 2 - p` under hypotheses `(A1)` and `(A2)`.
2. The coupled second-order spatial-mean ODEs (`main.tex:373-380`), the exact mean-zero change of
   variables `(φ, ψ̃, w̃)` (`main.tex:381-420`), PDE invariance under the shift, and the
   **Errata Item 1** counterexample (`main.tex:400`) showing that the printed `+` sign in `a₄`
   violates zero spatial mean at `t = 0`.
-/

public section

namespace Papers.arxiv_2102_12590

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

/-! ### 1. Kernel Mass Positivity and Lemma 2.1 (`\label{l1s2}`) -/

/-- Strict positivity `0 < g₀ = ∫_0^∞ g(s) ds` under `(A1)`. -/
theorem RelaxationHypA1.kernelMass_pos {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) : 0 < kernelMass g :=
  (hA1.integral_pos_of_pos zero_lt_one).trans_le (integral_kernel_le_kernelMass hA1 zero_le_one)

/-- Continuity of `t ↦ ξ t * (g t) ^ (1 - σ)` on `[0, ∞)` when `σ < 1`. -/
theorem continuousOn_xi_mul_rpow {P : BresseParams} {g ξ : ℝ → ℝ} {p σ : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p) (hσ1 : σ < 1) :
    ContinuousOn (fun t ↦ ξ t * (g t) ^ (1 - σ)) (Ici 0) :=
  hA2.xi_continuousOn.mul (hA1.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith))

/-- Interval integrability of `s ↦ ξ s * (g s) ^ (1 - σ)` on `[a, b] ⊆ [0, ∞)` when `σ < 1`. -/
theorem intervalIntegrable_xi_mul_rpow {P : BresseParams} {g ξ : ℝ → ℝ} {p σ : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p) (hσ1 : σ < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ ξ s * (g s) ^ (1 - σ)) volume a b :=
  ((continuousOn_xi_mul_rpow hA1 hA2 hσ1).mono
    fun _ (hx : _ ∈ Icc a b) ↦ le_trans ha hx.1).intervalIntegrable_of_Icc hab

private lemma intervalIntegral_xi_mul_rpow_le_of_pos {P : BresseParams} {g ξ : ℝ → ℝ} {p σ b : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    (hσ : σ < 2 - p) (hb : 0 ≤ b) (hgb : 0 < g b) :
    ∫ s in (0 : ℝ)..b, ξ s * (g s) ^ (1 - σ) ≤ (g 0) ^ (2 - σ - p) / (2 - σ - p) := by
  have hα : 0 < 2 - σ - p := by linarith
  have hσ1 : σ < 1 := by linarith [hA2.p_ge_one]
  set α := 2 - σ - p
  let F : ℝ → ℝ := fun s ↦ -((g s) ^ α / α)
  let f' : ℝ → ℝ := fun s ↦ -(g s) ^ (α - 1) * kernelDeriv g s
  have hgs : ∀ s ∈ Icc 0 b, 0 < g s := fun s hs ↦ lt_of_lt_of_le hgb (hA1.antitone hs.1 hb hs.2)
  have hF_cont : ContinuousOn F (Icc 0 b) :=
    (((hA1.continuousOn.mono Icc_subset_Ici_self).rpow_const
      fun _ _ ↦ Or.inr hα.le).div_const α).neg
  have hF_deriv : ∀ x ∈ Ioo 0 b, HasDerivAt F (f' x) x := fun x hx ↦ by
    have hd0 := HasDerivAt.rpow_const (p := α) (hA1.differentiableAt_of_pos hx.1).hasDerivAt
      (Or.inl (ne_of_gt (hgs x (Ioo_subset_Icc_self hx))))
    refine ((hd0.div_const α).neg).congr_deriv ?_
    simp only [f', kernelDeriv_eq_deriv_of_pos g hx.1]; field_simp [ne_of_gt hα]
  have hf'_nn : ∀ x ∈ Ioo 0 b, 0 ≤ f' x := fun x hx ↦ by
    dsimp only [f']
    nlinarith [Real.rpow_nonneg (hgs x (Ioo_subset_Icc_self hx)).le (α - 1),
      hA1.kernelDeriv_nonpos hx.1.le]
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    hb hF_cont hF_deriv hf'_nn
  have hf'_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_deriv hf'_nn)
  have hmono : ∫ s in (0 : ℝ)..b, ξ s * (g s) ^ (1 - σ) ≤ ∫ s in (0 : ℝ)..b, f' s := by
    refine intervalIntegral.integral_mono_on hb
      (intervalIntegrable_xi_mul_rpow hA1 hA2 hσ1 le_rfl hb) hf'_int fun s hs ↦ ?_
    have hgp := hgs s hs
    have hsplit : (g s) ^ (1 - σ) = (g s) ^ p * (g s) ^ (α - 1) := by
      rw [← Real.rpow_add hgp]; congr 1; dsimp only [α]; ring
    have hxi : ξ s * (g s) ^ p ≤ -kernelDeriv g s := by linarith [hA2.deriv_le s hs.1]
    rw [hsplit, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hxi (Real.rpow_nonneg hgp.le _)).trans_eq
      (by dsimp only [f']; ring)
  have hgb_nn : 0 ≤ (g b) ^ α / α := div_nonneg (Real.rpow_nonneg hgb.le _) hα.le
  exact hmono.trans (hftc.trans_le (by dsimp only [F]; linarith))

/-- Finite-horizon bound for Lemma 2.1 (`\label{l1s2}`):
`∫_0^t ξ(s) g(s)^{1 - σ} ds ≤ g(0)^{2 - σ - p} / (2 - σ - p)`. -/
theorem intervalIntegral_xi_mul_rpow_le {P : BresseParams} {g ξ : ℝ → ℝ} {p σ : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    (_hσ0 : 0 < σ) (hσ : σ < 2 - p) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, ξ s * (g s) ^ (1 - σ) ≤ (g 0) ^ (2 - σ - p) / (2 - σ - p) := by
  have hα : 0 < 2 - σ - p := by linarith
  have hσ1 : σ < 1 := by linarith [hA2.p_ge_one]
  set S : Set ℝ := {s ∈ Icc 0 t | 0 < g s}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht⟩, hA1.zero_pos⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  set t₀ : ℝ := sSup S
  have ht₀_nn : 0 ≤ t₀ := le_csSup hS_bdd h0S
  have ht₀_le : t₀ ≤ t := csSup_le ⟨0, h0S⟩ fun _ hs ↦ hs.1.2
  have htail : ∫ s in t₀..t, ξ s * (g s) ^ (1 - σ) = 0 := by
    rw [intervalIntegral.integral_of_le ht₀_le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hs_not : s ∉ S := fun hsS ↦ not_lt_of_ge (le_csSup hS_bdd hsS) hs.1
    have hgs0 : g s = 0 := le_antisymm
      (not_lt.mp fun hpos ↦ hs_not ⟨⟨ht₀_nn.trans hs.1.le, hs.2⟩, hpos⟩)
      (hA1.nonneg s (ht₀_nn.trans hs.1.le))
    simp [hgs0, Real.zero_rpow (ne_of_gt (by linarith : 0 < 1 - σ))]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_xi_mul_rpow hA1 hA2 hσ1 le_rfl ht₀_nn)
    (intervalIntegrable_xi_mul_rpow hA1 hA2 hσ1 ht₀_nn ht₀_le)
  have hhead : ∫ s in (0 : ℝ)..t₀, ξ s * (g s) ^ (1 - σ) ≤ (g 0) ^ (2 - σ - p) / (2 - σ - p) := by
    rcases eq_or_lt_of_le ht₀_nn with ht₀_eq | ht₀_pos
    · rw [← ht₀_eq, intervalIntegral.integral_same]
      exact div_nonneg (Real.rpow_nonneg hA1.zero_pos.le _) hα.le
    · have hint := (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_pos.le).mp
        (intervalIntegrable_xi_mul_rpow hA1 hA2 hσ1 le_rfl ht₀_pos.le)).mono_set
        Ioo_subset_Ioc_self)
      have hcont := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        hint (left_mem_Icc.mpr ht₀_pos.le)
      have hcl : t₀ ∈ closure (Ioo 0 t₀) := by
        rw [closure_Ioo ht₀_pos.ne]; exact ⟨ht₀_pos.le, le_rfl⟩
      have hne_nhds := mem_closure_iff_nhdsWithin_neBot.mp hcl
      refine le_of_tendsto ((hcont t₀ (right_mem_Icc.mpr ht₀_pos.le)).mono Ioo_subset_Icc_self) ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      obtain ⟨r, hrS, hbr⟩ := (lt_csSup_iff hS_bdd ⟨0, h0S⟩).mp hb.2
      exact intervalIntegral_xi_mul_rpow_le_of_pos hA1 hA2 hσ hb.1.le
        (lt_of_lt_of_le hrS.2 (hA1.antitone hb.1.le hrS.1.1 hbr.le))
  linarith

/-- **Lemma 2.1** (`\label{l1s2}`, `main.tex:359-371`): `ξ g^{1 - σ}` is integrable on `(0, ∞)`. -/
theorem integrableOn_xi_mul_rpow_Ioi {P : BresseParams} {g ξ : ℝ → ℝ} {p σ : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p) (hσ0 : 0 < σ) (hσ : σ < 2 - p) :
    IntegrableOn (fun t ↦ ξ t * (g t) ^ (1 - σ)) (Ioi 0) volume := by
  have hσ1 : σ < 1 := by linarith [hA2.p_ge_one]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
    ((g 0) ^ (2 - σ - p) / (2 - σ - p)) 0 (b := fun n : ℕ ↦ (n : ℝ))
    (fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp
      (intervalIntegrable_xi_mul_rpow hA1 hA2 hσ1 le_rfl (Nat.cast_nonneg n)))
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
  have heq : ∫ s in (0 : ℝ)..n, ‖ξ s * (g s) ^ (1 - σ)‖ =
      ∫ s in (0 : ℝ)..n, ξ s * (g s) ^ (1 - σ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ Real.norm_of_nonneg ?_
    rw [uIcc_of_le (Nat.cast_nonneg n)] at hs
    exact mul_nonneg (hA2.xi_pos s hs.1).le (Real.rpow_nonneg (hA1.nonneg s hs.1) _)
  exact heq.trans_le (intervalIntegral_xi_mul_rpow_le hA1 hA2 hσ0 hσ (Nat.cast_nonneg n))

/-- Global improper-integral bound for Lemma 2.1 (`\label{l1s2}`). -/
theorem setIntegral_xi_mul_rpow_Ioi_le {P : BresseParams} {g ξ : ℝ → ℝ} {p σ : ℝ}
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p) (hσ0 : 0 < σ) (hσ : σ < 2 - p) :
    ∫ t in Ioi (0 : ℝ), ξ t * (g t) ^ (1 - σ) ≤ (g 0) ^ (2 - σ - p) / (2 - σ - p) :=
  le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_xi_mul_rpow_Ioi hA1 hA2 hσ0 hσ)
      tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun n ↦
      intervalIntegral_xi_mul_rpow_le hA1 hA2 hσ0 hσ (Nat.cast_nonneg n))

/-! ### 2. Spatial-Mean ODEs, Mean-Zero Reduction, and Errata Item 1 (`main.tex:373-420`) -/

namespace BresseParams

private lemma rho_mul_meanZeroFreq_sq (P : BresseParams) :
    P.ρ₁ * P.ρ₂ * P.meanZeroFreq ^ 2 = P.ρ₁ * P.k₁ + P.ρ₂ * P.l ^ 2 * P.k₁ := by
  rw [P.meanZeroFreq_sq]; field_simp [ne_of_gt P.hρ₁, ne_of_gt P.hρ₂]

private lemma deriv_trig_comb (c₁ c₂ c₃ c₄ ω t : ℝ) :
    deriv (fun τ ↦ c₁ * Real.cos (ω * τ) + c₂ * Real.sin (ω * τ) + c₃ * τ + c₄) t =
      -c₁ * ω * Real.sin (ω * t) + c₂ * ω * Real.cos (ω * t) + c₃ := by
  have hcos : HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-Real.sin (ω * t) * ω) t := by
    simpa using ((hasDerivAt_id t).const_mul ω).cos
  have hsin : HasDerivAt (fun τ ↦ Real.sin (ω * τ)) (Real.cos (ω * t) * ω) t := by
    simpa using ((hasDerivAt_id t).const_mul ω).sin
  have hlin : HasDerivAt (fun τ ↦ c₃ * τ) c₃ t := by simpa using (hasDerivAt_id t).const_mul c₃
  have hd := (((hcos.const_mul c₁).add (hsin.const_mul c₂)).add hlin).add_const c₄
  exact ((hd.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [Pi.add_apply])).congr_deriv (by ring)).deriv

/-- Smoothness (`C^∞`) of `P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁`. -/
theorem contDiff_meanTrajectoryPsi (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁) := by
  rw [funext (P.meanTrajectoryPsi_def ψ₀ ψ₁ w₀ w₁)]; fun_prop

/-- Smoothness (`C^∞`) of `P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁`. -/
theorem contDiff_meanTrajectoryW (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁) := by
  rw [funext (P.meanTrajectoryW_def ψ₀ ψ₁ w₀ w₁)]; fun_prop

/-- First time derivative of `P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁`. -/
theorem deriv_meanTrajectoryPsi (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (t : ℝ) :
    deriv (P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁) t =
      -P.meanZeroCoeff1 ψ₀ w₀ * P.meanZeroFreq * Real.sin (P.meanZeroFreq * t) +
        P.meanZeroCoeff2 ψ₁ w₁ * P.meanZeroFreq * Real.cos (P.meanZeroFreq * t) +
        P.meanZeroCoeff3 ψ₁ w₁ := by
  rw [funext (P.meanTrajectoryPsi_def ψ₀ ψ₁ w₀ w₁)]; exact deriv_trig_comb _ _ _ _ _ t

/-- Second time derivative of `P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁`. -/
theorem deriv2_meanTrajectoryPsi (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (t : ℝ) :
    deriv (deriv (P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁)) t =
      -P.meanZeroCoeff1 ψ₀ w₀ * P.meanZeroFreq ^ 2 * Real.cos (P.meanZeroFreq * t) -
        P.meanZeroCoeff2 ψ₁ w₁ * P.meanZeroFreq ^ 2 * Real.sin (P.meanZeroFreq * t) := by
  have heq : deriv (P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁) = fun τ ↦
      (P.meanZeroCoeff2 ψ₁ w₁ * P.meanZeroFreq) * Real.cos (P.meanZeroFreq * τ) +
      (-P.meanZeroCoeff1 ψ₀ w₀ * P.meanZeroFreq) * Real.sin (P.meanZeroFreq * τ) +
      0 * τ + P.meanZeroCoeff3 ψ₁ w₁ :=
    funext fun τ ↦ by rw [P.deriv_meanTrajectoryPsi]; ring
  rw [heq, deriv_trig_comb]; ring

/-- First time derivative of `P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁`. -/
theorem deriv_meanTrajectoryW (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (t : ℝ) :
    deriv (P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁) t =
      -(P.meanZeroCoeff1 ψ₀ w₀ / P.l) * (P.ρ₂ * P.meanZeroFreq ^ 2 / P.k₁ - 1) *
          P.meanZeroFreq * Real.sin (P.meanZeroFreq * t) +
        (P.meanZeroCoeff2 ψ₁ w₁ / P.l) * (P.ρ₂ * P.meanZeroFreq ^ 2 / P.k₁ - 1) *
          P.meanZeroFreq * Real.cos (P.meanZeroFreq * t) - P.meanZeroCoeff3 ψ₁ w₁ / P.l := by
  have heq : P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁ = fun τ ↦
      ((P.meanZeroCoeff1 ψ₀ w₀ / P.l) * (P.ρ₂ * P.meanZeroFreq ^ 2 / P.k₁ - 1)) *
        Real.cos (P.meanZeroFreq * τ) +
      ((P.meanZeroCoeff2 ψ₁ w₁ / P.l) * (P.ρ₂ * P.meanZeroFreq ^ 2 / P.k₁ - 1)) *
        Real.sin (P.meanZeroFreq * τ) +
      (-(P.meanZeroCoeff3 ψ₁ w₁ / P.l)) * τ + (-(P.meanZeroCoeff4 ψ₀ w₀ / P.l)) :=
    funext fun τ ↦ by rw [P.meanTrajectoryW_def]; ring
  rw [heq, deriv_trig_comb]; ring

/-- Second time derivative of `P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁`. -/
theorem deriv2_meanTrajectoryW (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (t : ℝ) :
    deriv (deriv (P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁)) t =
      -(P.meanZeroCoeff1 ψ₀ w₀ / P.l) * (P.ρ₂ * P.meanZeroFreq ^ 2 / P.k₁ - 1) *
          P.meanZeroFreq ^ 2 * Real.cos (P.meanZeroFreq * t) -
        (P.meanZeroCoeff2 ψ₁ w₁ / P.l) * (P.ρ₂ * P.meanZeroFreq ^ 2 / P.k₁ - 1) *
          P.meanZeroFreq ^ 2 * Real.sin (P.meanZeroFreq * t) := by
  have heq : deriv (P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁) = fun τ ↦
      ((P.meanZeroCoeff2 ψ₁ w₁ / P.l) * (P.ρ₂ * P.meanZeroFreq ^ 2 / P.k₁ - 1) *
        P.meanZeroFreq) * Real.cos (P.meanZeroFreq * τ) +
      (-(P.meanZeroCoeff1 ψ₀ w₀ / P.l) * (P.ρ₂ * P.meanZeroFreq ^ 2 / P.k₁ - 1) *
        P.meanZeroFreq) * Real.sin (P.meanZeroFreq * τ) +
      0 * τ + (-(P.meanZeroCoeff3 ψ₁ w₁ / P.l)) :=
    funext fun τ ↦ by rw [P.deriv_meanTrajectoryW]; ring
  rw [heq, deriv_trig_comb]; ring

/-- First spatial-mean ODE (`main.tex:375`): `y₁'' + (k₁ / ρ₂) y₁ + (l k₁ / ρ₂) y₂ = 0`. -/
theorem meanTrajectoryPsi_ode (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (t : ℝ) :
    deriv (deriv (P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁)) t +
      (P.k₁ / P.ρ₂) * P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁ t +
      (P.l * P.k₁ / P.ρ₂) * P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁ t = 0 := by
  rw [P.deriv2_meanTrajectoryPsi, P.meanTrajectoryPsi_def, P.meanTrajectoryW_def]
  field_simp [ne_of_gt P.hl, ne_of_gt P.hk₁, ne_of_gt P.hρ₂]; ring

/-- Second spatial-mean ODE (`main.tex:379`): `y₂'' + (l² k₁ / ρ₁) y₂ + (l k₁ / ρ₁) y₁ = 0`. -/
theorem meanTrajectoryW_ode (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (t : ℝ) :
    deriv (deriv (P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁)) t +
      (P.l ^ 2 * P.k₁ / P.ρ₁) * P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁ t +
      (P.l * P.k₁ / P.ρ₁) * P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁ t = 0 := by
  rw [P.deriv2_meanTrajectoryW, P.meanTrajectoryPsi_def, P.meanTrajectoryW_def]
  have hfreq := P.rho_mul_meanZeroFreq_sq
  field_simp [ne_of_gt P.hl, ne_of_gt P.hk₁, ne_of_gt P.hρ₁]
  linear_combination (-(P.meanZeroCoeff1 ψ₀ w₀ * Real.cos (P.meanZeroFreq * t) +
    P.meanZeroCoeff2 ψ₁ w₁ * Real.sin (P.meanZeroFreq * t)) * P.meanZeroFreq ^ 2) * hfreq

/-- Initial value `y₁(0) = ∫_0^L ψ₀(x) dx`. -/
theorem meanTrajectoryPsi_zero (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) :
    P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁ 0 = ∫ x in (0 : ℝ)..P.L, ψ₀ x := by
  rw [P.meanTrajectoryPsi_def, P.meanZeroCoeff1_def, P.meanZeroCoeff4_def]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero]; ring

/-- Initial velocity `y₁'(0) = ∫_0^L ψ₁(x) dx`. -/
theorem deriv_meanTrajectoryPsi_zero (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) :
    deriv (P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁) 0 = ∫ x in (0 : ℝ)..P.L, ψ₁ x := by
  rw [P.deriv_meanTrajectoryPsi, P.meanZeroCoeff2_def, P.meanZeroCoeff3_def]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one]
  field_simp [ne_of_gt P.meanZeroFreq_pos, ne_of_gt P.hρ₂]; ring

/-- Initial value `y₂(0) = ∫_0^L w₀(x) dx`. -/
theorem meanTrajectoryW_zero (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) :
    P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁ 0 = ∫ x in (0 : ℝ)..P.L, w₀ x := by
  rw [P.meanTrajectoryW_def, P.meanZeroCoeff1_def, P.meanZeroCoeff4_def]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero, add_zero]
  field_simp [ne_of_gt P.hl, ne_of_gt P.hk₁, ne_of_gt P.hρ₂, ne_of_gt P.meanZeroFreq_pos]; ring

/-- Initial velocity `y₂'(0) = ∫_0^L w₁(x) dx`. -/
theorem deriv_meanTrajectoryW_zero (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) :
    deriv (P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁) 0 = ∫ x in (0 : ℝ)..P.L, w₁ x := by
  rw [P.deriv_meanTrajectoryW, P.meanZeroCoeff2_def, P.meanZeroCoeff3_def]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one]
  field_simp [ne_of_gt P.hl, ne_of_gt P.hk₁, ne_of_gt P.hρ₂, ne_of_gt P.meanZeroFreq_pos]; ring

/-- Spatial mean-zero property `∫_0^L ψ̃(x, t) dx = 0` (`main.tex:411`). -/
theorem integral_shiftPsi_eq_zero (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ)
    {ψ : ℝ → ℝ → ℝ} {t : ℝ} (hint : IntervalIntegrable (fun x ↦ ψ x t) volume 0 P.L)
    (hmean : ∫ x in (0 : ℝ)..P.L, ψ x t = P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁ t) :
    ∫ x in (0 : ℝ)..P.L, P.shiftPsi ψ₀ ψ₁ w₀ w₁ ψ x t = 0 := by
  simp only [shiftPsi_apply]
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const, hmean,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [ne_of_gt P.hL]; ring

/-- Spatial mean-zero property `∫_0^L w̃(x, t) dx = 0` (`main.tex:411`). -/
theorem integral_shiftW_eq_zero (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ)
    {w : ℝ → ℝ → ℝ} {t : ℝ} (hint : IntervalIntegrable (fun x ↦ w x t) volume 0 P.L)
    (hmean : ∫ x in (0 : ℝ)..P.L, w x t = P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁ t) :
    ∫ x in (0 : ℝ)..P.L, P.shiftW ψ₀ ψ₁ w₀ w₁ w x t = 0 := by
  simp only [shiftW_apply]
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const, hmean,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [ne_of_gt P.hL]; ring

/-- Spatial derivative invariance `∂_x ψ̃ = ∂_x ψ` (preserving Neumann boundary conditions). -/
theorem deriv_shiftPsi_space (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    deriv (fun x' ↦ P.shiftPsi ψ₀ ψ₁ w₀ w₁ ψ x' t) x = deriv (fun x' ↦ ψ x' t) x := by
  simp only [shiftPsi_apply]; exact deriv_sub_const (f := fun x' ↦ ψ x' t) _

/-- Spatial derivative invariance `∂_x w̃ = ∂_x w` (preserving Neumann boundary conditions). -/
theorem deriv_shiftW_space (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    deriv (fun x' ↦ P.shiftW ψ₀ ψ₁ w₀ w₁ w x' t) x = deriv (fun x' ↦ w x' t) x := by
  simp only [shiftW_apply]; exact deriv_sub_const (f := fun x' ↦ w x' t) _

/-- Second spatial derivative invariance `∂_xx ψ̃ = ∂_xx ψ`. -/
theorem deriv2_shiftPsi_space (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    deriv (fun x' ↦ deriv (fun y ↦ P.shiftPsi ψ₀ ψ₁ w₀ w₁ ψ y t) x') x =
      deriv (fun x' ↦ deriv (fun y ↦ ψ y t) x') x := by simp only [deriv_shiftPsi_space]

/-- Second spatial derivative invariance `∂_xx w̃ = ∂_xx w`. -/
theorem deriv2_shiftW_space (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    deriv (fun x' ↦ deriv (fun y ↦ P.shiftW ψ₀ ψ₁ w₀ w₁ w y t) x') x =
      deriv (fun x' ↦ deriv (fun y ↦ w y t) x') x := by simp only [deriv_shiftW_space]

private lemma deriv2_sub_div_const {u y : ℝ → ℝ} {L t : ℝ}
    (hu₁ : Differentiable ℝ u) (hu₂ : DifferentiableAt ℝ (deriv u) t)
    (hy₁ : Differentiable ℝ y) (hy₂ : Differentiable ℝ (deriv y)) :
    deriv (deriv (u - fun τ ↦ y τ / L)) t = deriv (deriv u) t - deriv (deriv y) t / L := by
  have hd : deriv (u - fun τ ↦ y τ / L) = deriv u - fun τ ↦ deriv y τ / L :=
    funext fun τ ↦ by rw [Pi.sub_apply, deriv_sub (hu₁ τ) ((hy₁ τ).div_const L), deriv_div_const]
  rw [hd, deriv_sub hu₂ ((hy₂ t).div_const L), deriv_div_const]

/-- Classical invariance of the three Bresse PDEs under `(φ, ψ̃, w̃)` (`main.tex:412`). -/
theorem shift_pde_invariance (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (g : ℝ → ℝ)
    (φ ψ w : ℝ → ℝ → ℝ) (x t : ℝ)
    (hψ₁ : Differentiable ℝ (ψ x)) (hψ₂ : DifferentiableAt ℝ (deriv (ψ x)) t)
    (hw₁ : Differentiable ℝ (w x)) (hw₂ : DifferentiableAt ℝ (deriv (w x)) t) :
    let ψ' := P.shiftPsi ψ₀ ψ₁ w₀ w₁ ψ
    let w' := P.shiftW ψ₀ ψ₁ w₀ w₁ w
    (P.ρ₁ * deriv (deriv (φ x)) t -
        P.k₁ * (deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x +
          deriv (fun y ↦ ψ' y t) x + P.l * deriv (fun y ↦ w' y t) x) -
        P.l * P.k₃ * (deriv (fun y ↦ w' y t) x - P.l * φ x t) =
      P.ρ₁ * deriv (deriv (φ x)) t -
        P.k₁ * (deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x +
          deriv (fun y ↦ ψ y t) x + P.l * deriv (fun y ↦ w y t) x) -
        P.l * P.k₃ * (deriv (fun y ↦ w y t) x - P.l * φ x t)) ∧
    (P.ρ₂ * deriv (deriv (ψ' x)) t - P.k₂ * deriv (fun y ↦ deriv (fun z ↦ ψ' z t) y) x +
        P.k₁ * (deriv (fun y ↦ φ y t) x + ψ' x t + P.l * w' x t) +
        (∫ s in (0 : ℝ)..t, g (t - s) * deriv (fun y ↦ deriv (fun z ↦ ψ' z s) y) x) =
      P.ρ₂ * deriv (deriv (ψ x)) t - P.k₂ * deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x +
        P.k₁ * (deriv (fun y ↦ φ y t) x + ψ x t + P.l * w x t) +
        (∫ s in (0 : ℝ)..t, g (t - s) * deriv (fun y ↦ deriv (fun z ↦ ψ z s) y) x)) ∧
    (P.ρ₁ * deriv (deriv (w' x)) t -
        P.k₃ * (deriv (fun y ↦ deriv (fun z ↦ w' z t) y) x - P.l * deriv (fun y ↦ φ y t) x) +
        P.l * P.k₁ * (deriv (fun y ↦ φ y t) x + ψ' x t + P.l * w' x t) =
      P.ρ₁ * deriv (deriv (w x)) t -
        P.k₃ * (deriv (fun y ↦ deriv (fun z ↦ w z t) y) x - P.l * deriv (fun y ↦ φ y t) x) +
        P.l * P.k₁ * (deriv (fun y ↦ φ y t) x + ψ x t + P.l * w x t)) := by
  dsimp only
  have hy₁_d : Differentiable ℝ (deriv (P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁)) := by
    rw [funext (P.deriv_meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁)]; fun_prop
  have hy₂_d : Differentiable ℝ (deriv (P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁)) := by
    rw [funext (P.deriv_meanTrajectoryW ψ₀ ψ₁ w₀ w₁)]; fun_prop
  have hdψ : deriv (deriv (P.shiftPsi ψ₀ ψ₁ w₀ w₁ ψ x)) t =
      deriv (deriv (ψ x)) t - deriv (deriv (P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁)) t / P.L := by
    rw [show P.shiftPsi ψ₀ ψ₁ w₀ w₁ ψ x = ψ x - fun τ ↦ P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁ τ / P.L
      from funext fun τ ↦ P.shiftPsi_apply ψ₀ ψ₁ w₀ w₁ ψ x τ]
    exact deriv2_sub_div_const hψ₁ hψ₂
      ((P.contDiff_meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁).differentiable (by decide)) hy₁_d
  have hdw : deriv (deriv (P.shiftW ψ₀ ψ₁ w₀ w₁ w x)) t =
      deriv (deriv (w x)) t - deriv (deriv (P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁)) t / P.L := by
    rw [show P.shiftW ψ₀ ψ₁ w₀ w₁ w x = w x - fun τ ↦ P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁ τ / P.L
      from funext fun τ ↦ P.shiftW_apply ψ₀ ψ₁ w₀ w₁ w x τ]
    exact deriv2_sub_div_const hw₁ hw₂
      ((P.contDiff_meanTrajectoryW ψ₀ ψ₁ w₀ w₁).differentiable (by decide)) hy₂_d
  refine ⟨by simp only [deriv_shiftPsi_space, deriv_shiftW_space], ?_, ?_⟩
  · simp only [hdψ, deriv2_shiftPsi_space]; simp only [shiftPsi_apply, shiftW_apply]
    have hode := congrArg (fun z ↦ P.ρ₂ * z) (P.meanTrajectoryPsi_ode ψ₀ ψ₁ w₀ w₁ t)
    field_simp [ne_of_gt P.hρ₂] at hode; field_simp [ne_of_gt P.hL]; linarith
  · simp only [hdw, deriv2_shiftW_space]; simp only [shiftPsi_apply, shiftW_apply]
    have hode := congrArg (fun z ↦ P.ρ₁ * z) (P.meanTrajectoryW_ode ψ₀ ψ₁ w₀ w₁ t)
    field_simp [ne_of_gt P.hρ₁] at hode; field_simp [ne_of_gt P.hL]; linarith

/-- Printed coefficient `a₄` in `main.tex:400` with `+` before `(l k₁ / (ρ₂ a₀²)) ∫_0^L w₀`. -/
noncomputable def printedMeanZeroCoeff4 (P : BresseParams) (ψ₀ w₀ : ℝ → ℝ) : ℝ :=
  (1 - P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2)) * (∫ x in (0 : ℝ)..P.L, ψ₀ x) +
    P.l * P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2) * (∫ x in (0 : ℝ)..P.L, w₀ x)

/-- Printed shifted shear angle `ψ̃_printed(x, t)` using `printedMeanZeroCoeff4`. -/
noncomputable def printedShiftPsi (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ)
    (ψ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ψ x t - (P.meanZeroCoeff1 ψ₀ w₀ * Real.cos (P.meanZeroFreq * t) +
    P.meanZeroCoeff2 ψ₁ w₁ * Real.sin (P.meanZeroFreq * t) +
    P.meanZeroCoeff3 ψ₁ w₁ * t + P.printedMeanZeroCoeff4 ψ₀ w₀) / P.L

end BresseParams

/-- Canonical unit physical parameters `L = l = k₁ = k₂ = k₃ = ρ₁ = ρ₂ = 1`. -/
def unitBresseParams : BresseParams :=
  { L := 1, l := 1, k₁ := 1, k₂ := 1, k₃ := 1, ρ₁ := 1, ρ₂ := 1,
    hL := zero_lt_one, hl := zero_lt_one, hk₁ := zero_lt_one, hk₂ := zero_lt_one,
    hk₃ := zero_lt_one, hρ₁ := zero_lt_one, hρ₂ := zero_lt_one }

/-- **Errata Item 1 Counterexample** (`main.tex:400`, `arXiv:2102.12590v1`): for unit parameters
and `(ψ₀, ψ₁, w₀, w₁) = (0, 0, 1, 0)`, `printedShiftPsi` has spatial integral `-1 ≠ 0` at `t = 0`.
-/
theorem errata_meanZeroCoeff4_printed_counterexample :
    (∫ x in (0 : ℝ)..unitBresseParams.L,
        unitBresseParams.printedShiftPsi (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
          (fun _ _ ↦ 0) x 0 = -1) ∧
      (∫ x in (0 : ℝ)..unitBresseParams.L,
        unitBresseParams.shiftPsi (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
          (fun _ _ ↦ 0) x 0 = 0) := by
  have hfreq_sq : unitBresseParams.meanZeroFreq ^ 2 = 2 := by
    have h := unitBresseParams.meanZeroFreq_sq; norm_num [unitBresseParams] at h; exact h
  refine ⟨?_, unitBresseParams.integral_shiftPsi_eq_zero _ _ _ _ intervalIntegrable_const
    (unitBresseParams.meanTrajectoryPsi_zero _ _ _ _).symm⟩
  unfold BresseParams.printedShiftPsi BresseParams.printedMeanZeroCoeff4
  simp only [BresseParams.meanZeroCoeff1_def, hfreq_sq]; norm_num [unitBresseParams]

end Papers.arxiv_2102_12590
end
