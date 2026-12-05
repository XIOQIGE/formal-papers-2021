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

public import Papers.arxiv_2111_04583.VacuumMaxwellBounds
public import Papers.arxiv_2111_04583.LinearVlasovTransport

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform Short-Time Local Existence via Nonlinear Picard Iteration

This module constructs local-in-time classical $C^1$ solutions to the axisymmetric relativistic
Vlasov–Maxwell initial-boundary value problem (`exists_local_vlasov_maxwell_ibvp_uniform`) on a
uniform step size $T_{\mathrm{step}} > 0$ depending only on the data bounds for Jang, Strain, and
Wong (`arXiv:2111.04583`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».exists_local_vlasov_maxwell_ibvp_uniform`:
  nonlinear Picard contraction existence on $[0, T'] \times [r_1, r_2] \times \mathbb{R}^2$
  for any $T' \in (0, T_{\mathrm{step}}]$ with $T_{\mathrm{step}} > 0$ determined solely by the
  data bounds.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

private lemma isVlasovSolutionOn_zero (r₁ r₂ T : ℝ) {Bext Er Eθ B : ℝ → ℝ → ℝ} :
    IsVlasovSolutionOn r₁ r₂ T Bext (fun _ _ _ ↦ 0) Er Eθ B := by
  rw [isVlasovSolutionOn_def]
  exact ⟨contDiffOn_const, fun _ _ _ _ _ ↦ by
    simp [derivWithin_fun_const, fderiv_fun_const]⟩

private lemma isVlasovSolutionOn_add_ext {r₁ r₂ T : ℝ} {Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hv : IsVlasovSolutionOn r₁ r₂ T (fun _ _ ↦ 0) f Er Eθ (fun t r ↦ B t r + Bext t r)) :
    IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B := by
  rw [isVlasovSolutionOn_def] at hv ⊢
  refine ⟨hv.1, fun t ht r hr_m p ↦ ?_⟩
  simpa only [add_zero] using hv.2 t ht r hr_m p

private structure PicardState (r₁ r₂ T' lam Rp M_f M_E L_EB_self : ℝ)
    (Eθ₀ B₀ : ℝ → ℝ) (Eb Bext : ℝ → ℝ → ℝ) where
  f : ℝ → ℝ → Vec2 → ℝ
  Er : ℝ → ℝ → ℝ
  Eθ : ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ
  prevEr : ℝ → ℝ → ℝ
  prevEθ : ℝ → ℝ → ℝ
  prevB : ℝ → ℝ → ℝ
  hvlasov : IsVlasovSolutionOn r₁ r₂ T' Bext f prevEr prevEθ prevB
  hlin : IsLinearMaxwellSolutionOn r₁ r₂ T' (chargeDensity f) (radialCurrent f)
    (angularCurrent f) Er Eθ B
  hf_supp : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0
  hf_bd : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f t r p| ≤ M_f
  hJr_r₁ : ∀ t ∈ Icc 0 T', radialCurrent f t r₁ = 0
  hEr_lam : Er 0 r₁ = lam
  hEθ_0 : ∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r
  hB_0 : ∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r
  hEθ_bdy : ∀ t ∈ Icc 0 T', Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂
  hEr_bd : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |Er t r| ≤ M_E
  hEθ_bd : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |Eθ t r| ≤ M_E
  hB_bd : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |B t r| ≤ M_E
  hEr_dr : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |derivWithin (Er t) (Icc r₁ r₂) r| ≤ L_EB_self
  hEθ_dr : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |derivWithin (Eθ t) (Icc r₁ r₂) r| ≤ L_EB_self
  hB_dr : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |derivWithin (B t) (Icc r₁ r₂) r| ≤ L_EB_self
  hprev_bd : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
    |prevEr t r| ≤ M_E ∧ |prevEθ t r| ≤ M_E ∧ |prevB t r| ≤ M_E

private def picardZeroState {r₁ r₂ T' lam Rp M_f M_E L_EB_self M_vac L_vac M_lam : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT' : 0 < T')
    (hMf : 0 ≤ M_f) (hMvac_E : M_vac ≤ M_E) (hMlam_E : M_lam ≤ M_E)
    (hLvac_LEB : L_vac ≤ L_EB_self) (hLlam_LEB : M_lam / r₁ ≤ L_EB_self)
    (hlam_bd : |lam| ≤ M_lam)
    {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext Eθ_vac B_vac : ℝ → ℝ → ℝ}
    (hvac_lin : IsLinearMaxwellSolutionOn r₁ r₂ T' (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) Eθ_vac B_vac)
    (hEθ₀_eq : ∀ r ∈ Icc r₁ r₂, Eθ_vac 0 r = Eθ₀ r)
    (hB₀_eq : ∀ r ∈ Icc r₁ r₂, B_vac 0 r = B₀ r)
    (hEb_eq : ∀ t ∈ Icc 0 T', Eθ_vac t r₁ = Eb t r₁ ∧ Eθ_vac t r₂ = Eb t r₂)
    (hvac_bd : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |Eθ_vac t r| ≤ M_vac ∧ |B_vac t r| ≤ M_vac ∧
      |derivWithin (Eθ_vac t) (Icc r₁ r₂) r| ≤ L_vac ∧
      |derivWithin (B_vac t) (Icc r₁ r₂) r| ≤ L_vac ∧
      |derivWithin (fun τ ↦ Eθ_vac τ r) (Icc 0 T') t| ≤ L_vac ∧
      |derivWithin (fun τ ↦ B_vac τ r) (Icc 0 T') t| ≤ L_vac) :
    PicardState r₁ r₂ T' lam Rp M_f M_E L_EB_self Eθ₀ B₀ Eb Bext := by
  have hMlam_nn : 0 ≤ M_lam := (abs_nonneg _).trans hlam_bd
  have hME_nn : 0 ≤ M_E := hMlam_nn.trans hMlam_E
  have h0_c1 : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (Icc 0 T' ×ˢ Icc r₁ r₂) :=
    contDiffOn_const
  have hcont0 : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T') t +
        (1 / r) * derivWithin (fun s ↦ s * (0 : ℝ)) (Icc r₁ r₂) r = 0 := fun t ht r hr_m ↦ by
    have hd1 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T') t = 0 :=
      (hasDerivWithinAt_const t (Icc 0 T') (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hT' t ht)
    have hd2 : derivWithin (fun s ↦ s * (0 : ℝ)) (Icc r₁ r₂) r = 0 := by
      simp_rw [mul_zero]
      exact (hasDerivWithinAt_const r (Icc r₁ r₂) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hr r hr_m)
    rw [hd1, hd2, mul_zero, add_zero]
  obtain ⟨hEr_c1, hEr_0, hGauss, hAmp_r⟩ :=
    linearRadialElectric_solves_gauss_ampere (lam := lam) hr₁ hr hT' h0_c1 h0_c1 hcont0
      fun _ _ ↦ rfl
  obtain ⟨_, hEθ_c1, hB_c1, _, _, hAmp_θ, hFar⟩ := isLinearMaxwellSolutionOn_iff.mp hvac_lin
  have hlin0 : IsLinearMaxwellSolutionOn r₁ r₂ T'
      (chargeDensity (fun _ _ _ ↦ 0)) (radialCurrent (fun _ _ _ ↦ 0))
      (angularCurrent (fun _ _ _ ↦ 0)) (linearRadialElectric r₁ lam fun _ _ ↦ 0)
      Eθ_vac B_vac := by
    have hρ0 : chargeDensity (fun _ _ _ ↦ (0 : ℝ)) = fun _ _ ↦ 0 := by
      ext t r; simp [chargeDensity_apply]
    have hjr0 : radialCurrent (fun _ _ _ ↦ (0 : ℝ)) = fun _ _ ↦ 0 := by
      ext t r; simp [radialCurrent_apply]
    have hjθ0 : angularCurrent (fun _ _ _ ↦ (0 : ℝ)) = fun _ _ ↦ 0 := by
      ext t r; simp [angularCurrent_apply]
    rw [hρ0, hjr0, hjθ0]
    exact isLinearMaxwellSolutionOn_iff.mpr
      ⟨hEr_c1, hEθ_c1, hB_c1, hGauss, hAmp_r, hAmp_θ, hFar⟩
  have hEr_bd : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |linearRadialElectric r₁ lam (fun _ _ ↦ 0) t r| ≤ M_E := fun t _ r hr_m ↦ by
    have hr_pos : 0 < r := hr₁.trans_le hr_m.1
    rw [linearRadialElectric_apply]
    simp only [mul_zero, intervalIntegral.integral_zero, mul_zero, zero_add]
    rw [abs_mul, abs_div, abs_of_pos hr₁, abs_of_pos hr_pos]
    have h1 : (r₁ / r) * |lam| ≤ 1 * M_lam :=
      mul_le_mul ((div_le_one hr_pos).mpr hr_m.1) hlam_bd (abs_nonneg _) zero_le_one
    linarith
  have hEr_dr : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |derivWithin (linearRadialElectric r₁ lam (fun _ _ ↦ 0) t) (Icc r₁ r₂) r| ≤ L_EB_self := by
    have hbd0 := abs_derivWithin_radialElectric_le (M_J := 0) (M_Er := M_lam) hr₁ hr hT'
      (isLinearMaxwellSolutionOn_iff.mpr
        ⟨hEr_c1, hEθ_c1, hB_c1, hGauss, hAmp_r, hAmp_θ, hFar⟩)
      (fun _ _ _ _ ↦ by simp) fun t _ r hr_m ↦ by
        have hr_pos : 0 < r := hr₁.trans_le hr_m.1
        rw [linearRadialElectric_apply]
        simp only [mul_zero, intervalIntegral.integral_zero, mul_zero, zero_add]
        rw [abs_mul, abs_div, abs_of_pos hr₁, abs_of_pos hr_pos]
        exact (mul_le_mul ((div_le_one hr_pos).mpr hr_m.1) hlam_bd (abs_nonneg _)
          zero_le_one).trans_eq (one_mul _)
    intro t ht r hr_m
    exact (hbd0 t ht r hr_m).trans (by linarith)
  exact ⟨fun _ _ _ ↦ 0, linearRadialElectric r₁ lam (fun _ _ ↦ 0), Eθ_vac, B_vac,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, isVlasovSolutionOn_zero r₁ r₂ T', hlin0,
    fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ by simp [hMf],
    fun _ _ ↦ by simp [radialCurrent_apply], hEr_0, hEθ₀_eq, hB₀_eq, hEb_eq,
    hEr_bd, fun t ht r hr_m ↦ (hvac_bd t ht r hr_m).1.trans hMvac_E,
    fun t ht r hr_m ↦ (hvac_bd t ht r hr_m).2.1.trans hMvac_E,
    hEr_dr, fun t ht r hr_m ↦ (hvac_bd t ht r hr_m).2.2.1.trans hLvac_LEB,
    fun t ht r hr_m ↦ (hvac_bd t ht r hr_m).2.2.2.1.trans hLvac_LEB,
    fun _ _ _ _ ↦ ⟨by simpa using hME_nn, by simpa using hME_nn, by simpa using hME_nn⟩⟩

private def picardNextState {r₁ r₂ δ₀ M₀ T_max T' lam M_f L_f M_lam M_vac L_vac M_Bext L_Bext
    Rp M_J C_vol M_E M_tot L_EB_self L_EB ME_ext K C_GS0 : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (_hδ₀ : 0 < δ₀) (_hT_max : 0 < T_max)
    (hT' : 0 < T') (hT'_le : T' ≤ T_max) (hT'_δ : T' ≤ δ₀ / 2)
    (hT'_step : T' ≤ min ((r₂ - r₁) / 2) (r₁ / 4))
    (hM₀ : 0 ≤ M₀) (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) (_hMlam : 0 ≤ M_lam)
    (hMBext : 0 ≤ M_Bext) (hLBext : 0 ≤ L_Bext)
    (hRp_nn : 0 ≤ Rp) (hME_nn : 0 ≤ M_E) (hMtot_nn : 0 ≤ M_tot) (hLEB_nn : 0 ≤ L_EB)
    (hRp_def : M₀ + 2 * ME_ext * T' ≤ Rp) (hMEext_def : ME_ext = 2 * M_tot + (r₁ / 2) * L_EB)
    (hMJ_def : Real.pi * Rp ^ 2 * M_f = M_J)
    (hME_tot : M_E + M_Bext = M_tot)
    (hLEB_tot : L_EB_self + L_Bext = L_EB)
    (hEr_bound : C_vol * M_J + M_lam ≤ M_E) (hCvol_def : (r₂ ^ 2 - r₁ ^ 2) / (2 * r₁) = C_vol)
    (hMvac_E : M_vac + 1 ≤ M_E)
    (hT_J : (2 * r₂ / r₁) * T' * M_J ≤ 1)
    (hL_Er_le : M_J + M_E / r₁ ≤ L_EB_self)
    (hL_GS_le : L_vac + C_GS0 * (1 + M_f + 2 * M_E) ≤ L_EB_self)
    (hlam_bd : |lam| ≤ M_lam)
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext Eθ_vac B_vac : ℝ → ℝ → ℝ}
    (hf₀_c1 : ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2))
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hf₀_bd0 : ∀ r p, |f₀ r p| ≤ M_f)
    (hf₀_bd1 : ∀ z : ℝ × Vec2, ‖fderiv ℝ (fun w : ℝ × Vec2 ↦ f₀ w.1 w.2) z‖ ≤ L_f)
    (hEθ₀_c1 : ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂)) (hB₀_c1 : ContDiffOn ℝ 1 B₀ (Icc r₁ r₂))
    (hEb₁_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Icc 0 T'))
    (hEb₂_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Icc 0 T'))
    (hcompat : HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb)
    (hBext_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bext q.1 q.2) (Icc 0 T' ×ˢ Icc r₁ r₂))
    (hBext_bd0 : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |Bext t r| ≤ M_Bext)
    (hBext_dr : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |derivWithin (fun s ↦ Bext t s) (Icc r₁ r₂) r| ≤ L_Bext)
    (hvac_lin : IsLinearMaxwellSolutionOn r₁ r₂ T' (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) Eθ_vac B_vac)
    (hEθ₀_vac : ∀ r ∈ Icc r₁ r₂, Eθ_vac 0 r = Eθ₀ r)
    (hB₀_vac : ∀ r ∈ Icc r₁ r₂, B_vac 0 r = B₀ r)
    (hEb_vac : ∀ t ∈ Icc 0 T', Eθ_vac t r₁ = Eb t r₁ ∧ Eθ_vac t r₂ = Eb t r₂)
    (hvac_bd : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |Eθ_vac t r| ≤ M_vac ∧ |B_vac t r| ≤ M_vac ∧
      |derivWithin (Eθ_vac t) (Icc r₁ r₂) r| ≤ L_vac ∧
      |derivWithin (B_vac t) (Icc r₁ r₂) r| ≤ L_vac ∧
      |derivWithin (fun τ ↦ Eθ_vac τ r) (Icc 0 T') t| ≤ L_vac ∧
      |derivWithin (fun τ ↦ B_vac τ r) (Icc 0 T') t| ≤ L_vac)
    (hreg : ∀ {T : ℝ} (_hT : 0 < T) {Er Eθ Bbar : ℝ → ℝ → ℝ},
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Er q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bbar q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
        |Er t r| ≤ M_tot ∧ |Eθ t r| ≤ M_tot ∧ |Bbar t r| ≤ M_tot) →
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
        |derivWithin (Er t) (Icc r₁ r₂) r| ≤ L_EB ∧
        |derivWithin (Eθ t) (Icc r₁ r₂) r| ≤ L_EB ∧
        |derivWithin (Bbar t) (Icc r₁ r₂) r| ≤ L_EB) →
      let V := smoothCharField r₁ r₂ Rp Er Eθ Bbar
      ContinuousOn (uncurry V) (Icc 0 T ×ˢ univ) ∧
      (∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (V τ)) ∧
      ContinuousOn (fun p : ℝ × (ℝ × Vec2) ↦ fderiv ℝ (V p.1) p.2) (Icc 0 T ×ˢ univ) ∧
      (∀ τ ∈ Icc 0 T, ∀ z : ℝ × Vec2, ‖fderiv ℝ (V τ) z‖ ≤ K) ∧
      (∀ τ ∈ Icc 0 T, ∀ z₁ z₂ : ℝ × Vec2, ‖V τ z₁ - V τ z₂‖ ≤ K * ‖z₁ - z₂‖))
    (hGS0 : ∀ {T' df dE_in dB_in M_EB : ℝ},
      0 < T' → T' ≤ T_max → 0 ≤ df → 0 ≤ dE_in → 0 ≤ dB_in → 0 ≤ M_EB →
      ∀ {Bext' f₁_Er f₁_Eθ f₁_B f₂_Er f₂_Eθ f₂_B Eθ₁ B₁ Eθ₂ B₂ : ℝ → ℝ → ℝ}
        {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ},
        IsVlasovSolutionOn r₁ r₂ T' Bext' f₁ f₁_Er f₁_Eθ f₁_B →
        IsVlasovSolutionOn r₁ r₂ T' Bext' f₂ f₂_Er f₂_Eθ f₂_B →
        IsAzimuthalMaxwellOn r₁ r₂ T' f₁ Eθ₁ B₁ →
        IsAzimuthalMaxwellOn r₁ r₂ T' f₂ Eθ₂ B₂ →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p| ≤ M_f) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p - f₂ t r p| ≤ df) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |f₂_Er t r| ≤ 0 ∧ |f₂_Eθ t r| ≤ 0) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |f₂_B t r + Bext' t r| ≤ M_Bext) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
          |f₁_Er t r - f₂_Er t r| ≤ dE_in ∧ |f₁_Eθ t r - f₂_Eθ t r| ≤ dE_in) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |f₁_B t r - f₂_B t r| ≤ dB_in) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |Eθ₁ t r - Eθ₂ t r| ≤ M_EB ∧ |B₁ t r - B₂ t r| ≤ M_EB) →
        (∀ s ∈ Icc r₁ r₂, Eθ₁ 0 s = Eθ₂ 0 s ∧ B₁ 0 s = B₂ 0 s) →
        (∀ s ∈ Icc 0 T', Eθ₁ s r₁ = Eθ₂ s r₁ ∧ Eθ₁ s r₂ = Eθ₂ s r₂) →
        ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
          let A : ℝ := M_EB + df + dE_in + dB_in
          |derivWithin (fun s ↦ Eθ₁ t s - Eθ₂ t s) (Icc r₁ r₂) r| ≤ C_GS0 * A ∧
          |derivWithin (fun s ↦ B₁ t s - B₂ t s) (Icc r₁ r₂) r| ≤ C_GS0 * A ∧
          |derivWithin (fun τ ↦ Eθ₁ τ r - Eθ₂ τ r) (Icc 0 T') t| ≤ C_GS0 * A ∧
          |derivWithin (fun τ ↦ B₁ τ r - B₂ τ r) (Icc 0 T') t| ≤ C_GS0 * A)
    (hK_nn : 0 ≤ K)
    (st : PicardState r₁ r₂ T' lam Rp M_f M_E L_EB_self Eθ₀ B₀ Eb Bext) :
    { st' : PicardState r₁ r₂ T' lam Rp M_f M_E L_EB_self Eθ₀ B₀ Eb Bext //
      st'.f = linearVlasovSol r₁ r₂ Rp T' st.Er st.Eθ (fun t r ↦ st.B t r + Bext t r) f₀ ∧
      st'.prevEr = st.Er ∧ st'.prevEθ = st.Eθ ∧ st'.prevB = st.B } := by
  classical
  have hBbar_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ st.B q.1 q.2 + Bext q.1 q.2)
      (Icc 0 T' ×ˢ Icc r₁ r₂) := st.hlin.2.2.1.add hBext_c1
  have hbd0_tot : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |st.Er t r| ≤ M_tot ∧ |st.Eθ t r| ≤ M_tot ∧ |st.B t r + Bext t r| ≤ M_tot := by
    intro t ht r hr_m
    refine ⟨(st.hEr_bd t ht r hr_m).trans (by linarith),
      (st.hEθ_bd t ht r hr_m).trans (by linarith), ?_⟩
    linarith [abs_add_le (st.B t r) (Bext t r), st.hB_bd t ht r hr_m, hBext_bd0 t ht r hr_m]
  have hbd1_tot : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |derivWithin (st.Er t) (Icc r₁ r₂) r| ≤ L_EB ∧
      |derivWithin (st.Eθ t) (Icc r₁ r₂) r| ≤ L_EB ∧
      |derivWithin (fun s ↦ st.B t s + Bext t s) (Icc r₁ r₂) r| ≤ L_EB := by
    intro t ht r hr_m
    refine ⟨(st.hEr_dr t ht r hr_m).trans (by linarith),
      (st.hEθ_dr t ht r hr_m).trans (by linarith), ?_⟩
    have hd1 := hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr st.hlin.2.2.1 ht hr_m
    have hd2 := hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hBext_c1 ht hr_m
    have heq := (hd1.add hd2).derivWithin (uniqueDiffOn_Icc hr r hr_m)
    change derivWithin (fun s ↦ st.B t s + Bext t s) (Icc r₁ r₂) r =
      derivWithin (st.B t) (Icc r₁ r₂) r +
        derivWithin (fun s ↦ Bext t s) (Icc r₁ r₂) r at heq
    rw [heq]
    linarith [abs_add_le (derivWithin (st.B t) (Icc r₁ r₂) r)
      (derivWithin (fun s ↦ Bext t s) (Icc r₁ r₂) r),
      st.hB_dr t ht r hr_m, hBext_dr t ht r hr_m]
  obtain ⟨hV_cont, hV_sm, hV_fd_c, _, hV_lip⟩ :=
    hreg hT' st.hlin.1 st.hlin.2.1 hBbar_c1 hbd0_tot hbd1_tot
  let f_next := linearVlasovSol r₁ r₂ Rp T' st.Er st.Eθ (fun t r ↦ st.B t r + Bext t r) f₀
  obtain ⟨hv_raw, _, hf_bd, _, hsupp_box, hf_bdry, _⟩ :=
    linear_vlasov_solve hr₁ hr hT' hT'_δ hM₀ hMtot_nn hLEB_nn hLf hK_nn
      (hp_max := by rw [← hMEext_def]; exact hRp_def)
      hV_cont hV_sm hV_fd_c hV_lip
      hbd0_tot (fun t ht r hr_m ↦ ⟨(hbd1_tot t ht r hr_m).1, (hbd1_tot t ht r hr_m).2.1⟩)
      hf₀_c1 hsupp₀ hf₀_bd0 hf₀_bd1
  have hv_next : IsVlasovSolutionOn r₁ r₂ T' Bext f_next st.Er st.Eθ st.B :=
    isVlasovSolutionOn_add_ext hv_raw
  have hf_supp : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f_next t r p = 0 := by
    intro t ht r hr_m p hp_gt
    by_contra hne
    have h1 := (hsupp_box t ht r hr_m p hne).2
    rw [← hMEext_def] at h1
    linarith
  obtain ⟨hρ_c1, hJr_c1, hJθ_c1, hcont_eq, hJr_bdry, hJθ_bdry0, hmom_bd⟩ :=
    moments_contDiffOn_of_vlasov hr₁ hr hT' hRp_nn hMf hv_next hf_supp hf_bd hf_bdry
  let Er_next := linearRadialElectric r₁ lam (chargeDensity f_next)
  have hex := exists_linear_maxwell_ibvp_solution (lam := lam)
    (ρ := chargeDensity f_next) (Jr := radialCurrent f_next) (Jθ := angularCurrent f_next)
    hr₁ hr hT' hT'_step hEθ₀_c1 hB₀_c1 hEb₁_c1 hEb₂_c1 hcompat
    hρ_c1 hJr_c1 hJθ_c1 hcont_eq (fun t ht ↦ (hJr_bdry t ht).1)
    (hJθ_bdry0 0 (left_mem_Icc.mpr hT'.le))
  let Eθ_next := Classical.choose hex
  let B_next := Classical.choose (Classical.choose_spec hex)
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  obtain ⟨hlin_next, hEr_0, hEθ_0, hB_0, hEb_eq⟩ := hspec
  have hmom_MJ : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |chargeDensity f_next t r| ≤ M_J ∧ |radialCurrent f_next t r| ≤ M_J ∧
      |angularCurrent f_next t r| ≤ M_J := fun t ht r hr_m ↦ by
    have h := hmom_bd t ht r hr_m
    rw [hMJ_def] at h
    exact h
  have hEr_bd : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |Er_next t r| ≤ M_E := fun t ht r hr_m ↦ by
    have hsub := abs_sub_linearRadialElectric_le (lam := lam) (Mρ := M_J) (t := t) (R := r)
      (ρ₁ := chargeDensity f_next) (ρ₂ := fun _ _ ↦ 0) hr₁ hr_m
      (hρ_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩)
      continuousOn_const fun s hs ↦ by simpa only [sub_zero] using (hmom_MJ t ht s hs).1
    have hvac_er : |linearRadialElectric r₁ lam (fun _ _ ↦ 0) t r| ≤ M_lam := by
      have hr_pos : 0 < r := hr₁.trans_le hr_m.1
      rw [linearRadialElectric_apply]
      simp only [mul_zero, intervalIntegral.integral_zero, mul_zero, zero_add]
      rw [abs_mul, abs_div, abs_of_pos hr₁, abs_of_pos hr_pos]
      exact (mul_le_mul ((div_le_one hr_pos).mpr hr_m.1) hlam_bd (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    rw [hCvol_def] at hsub
    have htri := abs_sub_le (Er_next t r) (linearRadialElectric r₁ lam (fun _ _ ↦ 0) t r) 0
    rw [sub_zero, sub_zero] at htri
    linarith [abs_sub_comm (Er_next t r) (linearRadialElectric r₁ lam (fun _ _ ↦ 0) t r)]
  have hdiff_vac : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |Eθ_next t r - Eθ_vac t r| ≤ 1 ∧ |B_next t r - B_vac t r| ≤ 1 := fun t ht r hr_m ↦ by
    have hT_half : T' ≤ min ((r₂ - r₁) / 2) (r₁ / 2) :=
      hT'_step.trans (min_le_min_left _ (by linarith))
    have h := abs_sub_angular_magnetic_of_linear_maxwell_le hr₁ hr hT' hT_half
      hlin_next hvac_lin hEθ_0 hEθ₀_vac hB_0 hB₀_vac hEb_eq hEb_vac
      (fun τ hτ s hs ↦ by simpa only [sub_zero] using (hmom_MJ τ hτ s hs).2.2) ht hr_m
    exact ⟨h.1.trans hT_J, h.2.trans hT_J⟩
  have hEθ_bd : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |Eθ_next t r| ≤ M_E := fun t ht r hr_m ↦ by
    have h1 := (hdiff_vac t ht r hr_m).1
    have h2 := (hvac_bd t ht r hr_m).1
    have h3 := abs_add_le (Eθ_next t r - Eθ_vac t r) (Eθ_vac t r)
    rw [sub_add_cancel] at h3
    linarith
  have hB_bd : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |B_next t r| ≤ M_E := fun t ht r hr_m ↦ by
    have h1 := (hdiff_vac t ht r hr_m).2
    have h2 := (hvac_bd t ht r hr_m).2.1
    have h3 := abs_add_le (B_next t r - B_vac t r) (B_vac t r)
    rw [sub_add_cancel] at h3
    linarith
  have hEr_dr : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |derivWithin (Er_next t) (Icc r₁ r₂) r| ≤ L_EB_self := fun t ht r hr_m ↦
    (abs_derivWithin_radialElectric_le hr₁ hr hT' hlin_next (fun τ hτ s hs ↦ (hmom_MJ τ hτ s hs).1)
      hEr_bd t ht r hr_m).trans hL_Er_le
  have hGS_diff := hGS0 (df := M_f) (dE_in := M_E) (dB_in := M_E) (M_EB := 1)
    hT' hT'_le hMf hME_nn hME_nn zero_le_one
    (Bext' := Bext) (f₁_Er := st.Er) (f₁_Eθ := st.Eθ) (f₁_B := st.B)
    (f₂_Er := fun _ _ ↦ 0) (f₂_Eθ := fun _ _ ↦ 0) (f₂_B := fun _ _ ↦ 0)
    (Eθ₁ := Eθ_next) (B₁ := B_next) (Eθ₂ := Eθ_vac) (B₂ := B_vac)
    (f₁ := f_next) (f₂ := fun _ _ _ ↦ 0)
    hv_next (isVlasovSolutionOn_zero r₁ r₂ T')
    (isAzimuthalMaxwellOn_of_linear_maxwell hlin_next)
    (isAzimuthalMaxwellOn_of_linear_maxwell (by
      have hjθ0 : angularCurrent (fun _ _ _ ↦ (0 : ℝ)) = fun _ _ ↦ 0 := by
        ext t r; simp [angularCurrent_apply]
      rw [hjθ0]; exact hvac_lin))
    hf_supp (fun _ _ _ _ _ _ ↦ rfl) hf_bd
    (fun t ht r hr_m p ↦ by simpa only [sub_zero] using hf_bd t ht r hr_m p)
    (fun _ _ _ _ ↦ by simp)
    (fun t ht r hr_m ↦ by simpa only [zero_add] using hBext_bd0 t ht r hr_m)
    (fun t ht r hr_m ↦ by
      simpa only [sub_zero] using ⟨st.hEr_bd t ht r hr_m, st.hEθ_bd t ht r hr_m⟩)
    (fun t ht r hr_m ↦ by simpa only [sub_zero] using st.hB_bd t ht r hr_m)
    hdiff_vac (fun s hs ↦ ⟨(hEθ_0 s hs).trans (hEθ₀_vac s hs).symm,
      (hB_0 s hs).trans (hB₀_vac s hs).symm⟩)
    (fun s hs ↦ ⟨(hEb_eq s hs).1.trans (hEb_vac s hs).1.symm,
      (hEb_eq s hs).2.trans (hEb_vac s hs).2.symm⟩)
  have hEθ_dr : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |derivWithin (Eθ_next t) (Icc r₁ r₂) r| ≤ L_EB_self := fun t ht r hr_m ↦ by
    have hd1 := (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hlin_next.2.1 ht hr_m).sub
      (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hvac_lin.2.1 ht hr_m)
    have hd_eq := hd1.derivWithin (uniqueDiffOn_Icc hr r hr_m)
    have hgs := (hGS_diff t ht r hr_m).1
    have hA_eq : 1 + M_f + M_E + M_E = 1 + M_f + 2 * M_E := by ring
    rw [hA_eq] at hgs
    have hv := (hvac_bd t ht r hr_m).2.2.1
    change derivWithin (fun s ↦ Eθ_next t s - Eθ_vac t s) (Icc r₁ r₂) r =
      derivWithin (Eθ_next t) (Icc r₁ r₂) r - derivWithin (Eθ_vac t) (Icc r₁ r₂) r at hd_eq
    rw [hd_eq] at hgs
    have htri := abs_add_le
      (derivWithin (Eθ_next t) (Icc r₁ r₂) r - derivWithin (Eθ_vac t) (Icc r₁ r₂) r)
      (derivWithin (Eθ_vac t) (Icc r₁ r₂) r)
    rw [sub_add_cancel] at htri
    linarith
  have hB_dr : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |derivWithin (B_next t) (Icc r₁ r₂) r| ≤ L_EB_self := fun t ht r hr_m ↦ by
    have hd1 := (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hlin_next.2.2.1 ht hr_m).sub
      (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hvac_lin.2.2.1 ht hr_m)
    have hd_eq := hd1.derivWithin (uniqueDiffOn_Icc hr r hr_m)
    have hgs := (hGS_diff t ht r hr_m).2.1
    have hA_eq : 1 + M_f + M_E + M_E = 1 + M_f + 2 * M_E := by ring
    rw [hA_eq] at hgs
    have hv := (hvac_bd t ht r hr_m).2.2.2.1
    change derivWithin (fun s ↦ B_next t s - B_vac t s) (Icc r₁ r₂) r =
      derivWithin (B_next t) (Icc r₁ r₂) r - derivWithin (B_vac t) (Icc r₁ r₂) r at hd_eq
    rw [hd_eq] at hgs
    have htri := abs_add_le
      (derivWithin (B_next t) (Icc r₁ r₂) r - derivWithin (B_vac t) (Icc r₁ r₂) r)
      (derivWithin (B_vac t) (Icc r₁ r₂) r)
    rw [sub_add_cancel] at htri
    linarith
  refine ⟨⟨f_next, Er_next, Eθ_next, B_next, st.Er, st.Eθ, st.B,
    hv_next, hlin_next, hf_supp, hf_bd, fun t ht ↦ (hJr_bdry t ht).1,
    hEr_0, hEθ_0, hB_0, hEb_eq,
    hEr_bd, hEθ_bd, hB_bd, hEr_dr, hEθ_dr, hB_dr,
    fun t ht r hr_m ↦ ⟨st.hEr_bd t ht r hr_m, st.hEθ_bd t ht r hr_m, st.hB_bd t ht r hr_m⟩⟩,
    rfl, rfl, rfl, rfl⟩

/-- **Uniform local-in-time existence**: there exists a strictly positive step size
$T_{\mathrm{step}} > 0$ depending **only** on the domain $(r_1, r_2, \delta_0, M_0)$ and uniform
$C^0/C^1$ data bounds $(M_f, L_f, M_{\mathrm{init}}, L_{\mathrm{init}}, M_{E^b}, L_{E^b},
M_\lambda, M_{B_{\mathrm{ext}}}, L_{B_{\mathrm{ext}}})$ such that for every $T' \in
(0, T_{\mathrm{step}}]$ and every compatible data tuple satisfying those bounds on $[0, T']$,
the nonlinear Vlasov–Maxwell IBVP admits a classical $C^1$ solution on $[0, T']$ preserving
non-negativity of $f^0$. -/
theorem exists_local_vlasov_maxwell_ibvp_uniform
    {r₁ r₂ δ₀ M₀ M_f L_f M_init L_init M_Eb L_Eb M_lam M_Bext L_Bext : ℝ}
    (hr₁ : 0 < r₁) (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2) (hM₀ : 0 ≤ M₀)
    (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) (hMi : 0 ≤ M_init) (hLi : 0 ≤ L_init)
    (hMEb : 0 ≤ M_Eb) (hLEb : 0 ≤ L_Eb) (hMlam : 0 ≤ M_lam)
    (hMBext : 0 ≤ M_Bext) (hLBext : 0 ≤ L_Bext) :
    ∃ T_step > 0, T_step ≤ min (δ₀ / 2) (min ((r₂ - r₁) / 2) (r₁ / 4)) ∧
      ∀ {T' lam : ℝ}, 0 < T' → T' ≤ T_step →
        ∀ {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ},
          |lam| ≤ M_lam →
          ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) →
          HasInitialSupport r₁ r₂ δ₀ M₀ f₀ →
          (∀ r p, |f₀ r p| ≤ M_f) →
          (∀ z : ℝ × Vec2, ‖fderiv ℝ (fun w : ℝ × Vec2 ↦ f₀ w.1 w.2) z‖ ≤ L_f) →
          (∀ z₁ z₂ : ℝ × Vec2, |f₀ z₁.1 z₁.2 - f₀ z₂.1 z₂.2| ≤ L_f * ‖z₁ - z₂‖) →
          ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂) →
          ContDiffOn ℝ 1 B₀ (Icc r₁ r₂) →
          (∀ r ∈ Icc r₁ r₂, |Eθ₀ r| ≤ M_init ∧ |B₀ r| ≤ M_init) →
          (∀ r ∈ Icc r₁ r₂,
            |derivWithin Eθ₀ (Icc r₁ r₂) r| ≤ L_init ∧
            |derivWithin B₀ (Icc r₁ r₂) r| ≤ L_init) →
          ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Icc 0 T') →
          ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Icc 0 T') →
          (∀ τ ∈ Icc 0 T', |Eb τ r₁| ≤ M_Eb ∧ |Eb τ r₂| ≤ M_Eb) →
          (∀ τ ∈ Icc 0 T',
            |derivWithin (fun s ↦ Eb s r₁) (Icc 0 T') τ| ≤ L_Eb ∧
            |derivWithin (fun s ↦ Eb s r₂) (Icc 0 T') τ| ≤ L_Eb) →
          HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb →
          ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bext q.1 q.2) (Icc 0 T' ×ˢ Icc r₁ r₂) →
          (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |Bext t r| ≤ M_Bext) →
          (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
            |derivWithin (fun s ↦ Bext t s) (Icc r₁ r₂) r| ≤ L_Bext) →
          ∃ f Er Eθ B,
            IsVlasovMaxwellIBVPOn r₁ r₂ T' lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B ∧
            ((∀ r p, 0 ≤ f₀ r p) → ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p) := by
  have hr : r₁ < r₂ := by linarith
  have hr₂ : 0 < r₂ := hr₁.trans hr
  let T_max : ℝ := min (δ₀ / 2) (min ((r₂ - r₁) / 2) (r₁ / 4))
  have hT_max_pos : 0 < T_max := by dsimp only [T_max]; positivity
  have hT_max_step : T_max ≤ min ((r₂ - r₁) / 2) (r₁ / 4) := min_le_right _ _
  have hT_max_δ : T_max ≤ δ₀ / 2 := min_le_left _ _
  obtain ⟨M_vac, L_vac, hMvac_nn, hLvac_nn, hvac_unif⟩ :=
    vacuum_maxwell_bounds_from_data hr₁ hr hT_max_pos hT_max_step hMi hLi hMEb hLEb
  let Rp : ℝ := M₀ + 1
  have hRp_nn : 0 ≤ Rp := by dsimp only [Rp]; positivity
  let Vp : ℝ := Real.pi * Rp ^ 2
  have hVp_nn : 0 ≤ Vp := by dsimp only [Vp]; positivity
  let M_J : ℝ := Vp * M_f
  have hMJ_nn : 0 ≤ M_J := mul_nonneg hVp_nn hMf
  let C_vol : ℝ := (r₂ ^ 2 - r₁ ^ 2) / (2 * r₁)
  have hCvol_nn : 0 ≤ C_vol := by
    dsimp only [C_vol]; exact div_nonneg (by nlinarith [hr, hr₁]) (by positivity)
  let M_Er : ℝ := C_vol * M_J + M_lam
  have hMEr_nn : 0 ≤ M_Er := by positivity
  let M_E : ℝ := max M_Er (M_vac + 1)
  have hME_nn : 0 ≤ M_E := hMEr_nn.trans (le_max_left _ _)
  let M_tot : ℝ := M_E + M_Bext
  have hMtot_nn : 0 ≤ M_tot := add_nonneg hME_nn hMBext
  obtain ⟨C_GS0, hCGS0_nn, hGS0⟩ :=
    glassey_schaeffer_diff_bound_uniform hr₁ hr hT_max_pos hRp_nn hMf le_rfl hMBext
  let L_EB_self : ℝ := max (M_J + M_E / r₁) (L_vac + C_GS0 * (1 + M_f + 2 * M_E))
  have hLEBself_nn : 0 ≤ L_EB_self := le_trans (by positivity) (le_max_left _ _)
  let L_EB : ℝ := L_EB_self + L_Bext
  have hLEB_nn : 0 ≤ L_EB := add_nonneg hLEBself_nn hLBext
  let ME_ext : ℝ := 2 * M_tot + (r₁ / 2) * L_EB
  have hMEext_nn : 0 ≤ ME_ext := by dsimp only [ME_ext]; positivity
  obtain ⟨K, hK_nn, hreg⟩ := smoothCharField_reg_bounds hr₁ hr hRp_nn hMtot_nn hLEB_nn
  obtain ⟨C_GS1, hCGS1_nn, hGS1⟩ :=
    glassey_schaeffer_diff_bound_uniform hr₁ hr hT_max_pos hRp_nn hMf hME_nn hMtot_nn
  let C_field : ℝ := (C_vol + 4 * (r₂ / r₁) * T_max) * Vp
  have hCfield_nn : 0 ≤ C_field :=
    mul_nonneg (add_nonneg hCvol_nn (mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg hr₂.le hr₁.le)) hT_max_pos.le)) hVp_nn
  let T_step : ℝ := min T_max (min (1 / (2 * ME_ext + 1))
    (min (1 / ((2 * r₂ / r₁) * M_J + 1))
      (1 / (2 * L_f * C_field * Real.exp (K * T_max) + 1))))
  have h1_pos : 0 < 1 / (2 * ME_ext + 1) := by positivity
  have h2_pos : 0 < 1 / ((2 * r₂ / r₁) * M_J + 1) := by positivity
  have h3_pos : 0 < 1 / (2 * L_f * C_field * Real.exp (K * T_max) + 1) := by positivity
  have hT_step_pos : 0 < T_step := lt_min hT_max_pos (lt_min h1_pos (lt_min h2_pos h3_pos))
  have hT_step_le_max : T_step ≤ T_max := min_le_left _ _
  refine ⟨T_step, hT_step_pos, hT_step_le_max.trans (le_min hT_max_δ hT_max_step), ?_⟩
  intro T' lam hT' hT'_le f₀ Eθ₀ B₀ Eb Bext hlam_bd hf₀_c1 hsupp₀ hf₀_bd0 hf₀_bd1 hf₀_lip
    hEθ₀_c1 hB₀_c1 hE₀_bd hE₀_d1 hEb₁_c1 hEb₂_c1 hEb_bd hEb_d1 hcompat hBext_c1 hBext_bd0
    hBext_dr
  have hT'_max : T' ≤ T_max := hT'_le.trans hT_step_le_max
  have hT'_δ : T' ≤ δ₀ / 2 := hT'_max.trans hT_max_δ
  have hT'_step : T' ≤ min ((r₂ - r₁) / 2) (r₁ / 4) := hT'_max.trans hT_max_step
  have h2ME : 2 * ME_ext * T' ≤ 1 := by
    have h1 : T' ≤ 1 / (2 * ME_ext + 1) :=
      hT'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hpos : 0 < 2 * ME_ext + 1 := by positivity
    calc 2 * ME_ext * T' ≤ 2 * ME_ext * (1 / (2 * ME_ext + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * ME_ext) / (2 * ME_ext + 1) := by ring
      _ ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hT_J : (2 * r₂ / r₁) * T' * M_J ≤ 1 := by
    have h1 : T' ≤ 1 / ((2 * r₂ / r₁) * M_J + 1) :=
      hT'_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hpos : 0 < (2 * r₂ / r₁) * M_J + 1 := by positivity
    calc (2 * r₂ / r₁) * T' * M_J = ((2 * r₂ / r₁) * M_J) * T' := by ring
      _ ≤ ((2 * r₂ / r₁) * M_J) * (1 / ((2 * r₂ / r₁) * M_J + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 * r₂ / r₁) * M_J) / ((2 * r₂ / r₁) * M_J + 1) := by ring
      _ ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hcontract : L_f * C_field * T' * Real.exp (K * T_max) ≤ 1 / 2 := by
    have h1 : T' ≤ 1 / (2 * L_f * C_field * Real.exp (K * T_max) + 1) :=
      hT'_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpos : 0 < 2 * L_f * C_field * Real.exp (K * T_max) + 1 := by positivity
    have hmul : 2 * (L_f * C_field * T' * Real.exp (K * T_max)) ≤ 1 := by
      calc 2 * (L_f * C_field * T' * Real.exp (K * T_max))
          = (2 * L_f * C_field * Real.exp (K * T_max)) * T' := by ring
        _ ≤ (2 * L_f * C_field * Real.exp (K * T_max)) *
              (1 / (2 * L_f * C_field * Real.exp (K * T_max) + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * L_f * C_field * Real.exp (K * T_max)) /
              (2 * L_f * C_field * Real.exp (K * T_max) + 1) := by ring
        _ ≤ 1 := (div_le_one hpos).mpr (by linarith)
    linarith
  obtain ⟨Eθ_vac, B_vac, hvac_lin, hEθ₀_vac, hB₀_vac, hEb_vac, hvac_bd⟩ :=
    hvac_unif hT' hT'_max hEθ₀_c1 hB₀_c1 hEb₁_c1 hEb₂_c1 hE₀_bd hE₀_d1 hEb_bd hEb_d1 hcompat
  have hMvac_E : M_vac ≤ M_E := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  have hMlam_E : M_lam ≤ M_E := (le_add_of_nonneg_left (mul_nonneg hCvol_nn hMJ_nn)).trans
    (le_max_left _ _)
  have hLvac_LEB : L_vac ≤ L_EB_self :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ C_GS0 * (1 + M_f + 2 * M_E))).trans
      (le_max_right _ _)
  have hLlam_LEB : M_lam / r₁ ≤ L_EB_self :=
    ((div_le_div_of_nonneg_right hMlam_E hr₁.le).trans
      (le_add_of_nonneg_left hMJ_nn)).trans (le_max_left _ _)
  let st0 : PicardState r₁ r₂ T' lam Rp M_f M_E L_EB_self Eθ₀ B₀ Eb Bext :=
    picardZeroState (Rp := Rp) (Bext := Bext) hr₁ hr hT' hMf hMvac_E hMlam_E hLvac_LEB
      hLlam_LEB hlam_bd hvac_lin hEθ₀_vac hB₀_vac hEb_vac hvac_bd
  let stepFn : ∀ st : PicardState r₁ r₂ T' lam Rp M_f M_E L_EB_self Eθ₀ B₀ Eb Bext,
      { st' : PicardState r₁ r₂ T' lam Rp M_f M_E L_EB_self Eθ₀ B₀ Eb Bext //
        st'.f = linearVlasovSol r₁ r₂ Rp T' st.Er st.Eθ (fun t r ↦ st.B t r + Bext t r) f₀ ∧
        st'.prevEr = st.Er ∧ st'.prevEθ = st.Eθ ∧ st'.prevB = st.B } :=
    fun st ↦ picardNextState hr₁ hr hδ₀ hT_max_pos hT' hT'_max hT'_δ hT'_step hM₀ hMf hLf
      hMlam hMBext hLBext hRp_nn hME_nn hMtot_nn hLEB_nn
      (by dsimp only [Rp]; dsimp only [ME_ext] at h2ME; linarith) rfl rfl
      rfl rfl (le_max_left _ _) rfl (le_max_right _ _) hT_J
      (le_max_left _ _) (le_max_right _ _) hlam_bd hf₀_c1 hsupp₀ hf₀_bd0 hf₀_bd1
      hEθ₀_c1 hB₀_c1 hEb₁_c1 hEb₂_c1 hcompat hBext_c1 hBext_bd0 hBext_dr
      hvac_lin hEθ₀_vac hB₀_vac hEb_vac hvac_bd hreg
      (fun hT'' hT''_le hdf hdE hdB hMEB => hGS0 hT'' hT''_le hdf hdE hdB hMEB) hK_nn st
  let seq : ℕ → PicardState r₁ r₂ T' lam Rp M_f M_E L_EB_self Eθ₀ B₀ Eb Bext :=
    fun n ↦ Nat.rec st0 (fun _ st ↦ (stepFn st).1) n
  have hseq_succ_f : ∀ n, (seq (n + 1)).f =
      linearVlasovSol r₁ r₂ Rp T' (seq n).Er (seq n).Eθ (fun t r ↦ (seq n).B t r + Bext t r) f₀ :=
    fun n ↦ (stepFn (seq n)).2.1
  have hseq_prevEr : ∀ n, (seq (n + 1)).prevEr = (seq n).Er := fun n ↦ (stepFn (seq n)).2.2.1
  have hseq_prevEθ : ∀ n, (seq (n + 1)).prevEθ = (seq n).Eθ := fun n ↦ (stepFn (seq n)).2.2.2.1
  have hseq_prevB : ∀ n, (seq (n + 1)).prevB = (seq n).B := fun n ↦ (stepFn (seq n)).2.2.2.2
  have hreg_seq : ∀ k : ℕ, ContinuousOn (uncurry (smoothCharField r₁ r₂ Rp (seq k).Er (seq k).Eθ
      (fun τ s ↦ (seq k).B τ s + Bext τ s))) (Icc 0 T' ×ˢ univ) ∧
      ∀ τ ∈ Icc 0 T', ∀ z₁ z₂,
        ‖smoothCharField r₁ r₂ Rp (seq k).Er (seq k).Eθ
            (fun τ s ↦ (seq k).B τ s + Bext τ s) τ z₁ -
          smoothCharField r₁ r₂ Rp (seq k).Er (seq k).Eθ
            (fun τ s ↦ (seq k).B τ s + Bext τ s) τ z₂‖ ≤ K * ‖z₁ - z₂‖ := fun k ↦ by
    have hres := hreg hT' (seq k).hlin.1 (seq k).hlin.2.1 ((seq k).hlin.2.2.1.add hBext_c1)
      (fun τ hτ s hs ↦ ⟨((seq k).hEr_bd τ hτ s hs).trans (by dsimp [M_tot]; linarith),
        ((seq k).hEθ_bd τ hτ s hs).trans (by dsimp [M_tot]; linarith),
        (abs_add_le ((seq k).B τ s) (Bext τ s)).trans
          (add_le_add ((seq k).hB_bd τ hτ s hs) (hBext_bd0 τ hτ s hs))⟩)
      (fun τ hτ s hs ↦ ⟨((seq k).hEr_dr τ hτ s hs).trans (by dsimp [L_EB]; linarith),
        ((seq k).hEθ_dr τ hτ s hs).trans (by dsimp [L_EB]; linarith), by
          have hd1 := hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr (seq k).hlin.2.2.1 hτ hs
          have hd2 := hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hBext_c1 hτ hs
          have heq := (hd1.add hd2).derivWithin (uniqueDiffOn_Icc hr s hs)
          change derivWithin (fun y ↦ (seq k).B τ y + Bext τ y) (Icc r₁ r₂) s =
            derivWithin ((seq k).B τ) (Icc r₁ r₂) s +
              derivWithin (fun y ↦ Bext τ y) (Icc r₁ r₂) s at heq
          rw [heq]
          exact (abs_add_le _ _).trans
            (add_le_add ((seq k).hB_dr τ hτ s hs) (hBext_dr τ hτ s hs))⟩)
    exact ⟨hres.1, hres.2.2.2.2⟩
  let Q : Set (ℝ × ℝ) := Icc 0 T' ×ˢ Icc r₁ r₂
  let C_Er_step : ℝ := C_vol * Vp * M_f
  let C_EB_step : ℝ := 2 * (r₂ / r₁) * T_max * Vp * M_f
  have hCEr_nn : 0 ≤ C_Er_step := by dsimp only [C_Er_step]; positivity
  have hCEB_nn : 0 ≤ C_EB_step := by dsimp only [C_EB_step]; positivity
  have hf_step : ∀ n, ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      |(seq n).f t r p - (seq (n + 1)).f t r p| ≤ M_f * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro t ht r hr_m p
      change |(seq 0).f t r p - (seq 1).f t r p| ≤ M_f * (1 / 2 : ℝ) ^ 0
      have hf0_z : (seq 0).f t r p = 0 := rfl
      rw [hf0_z, zero_sub, abs_neg, pow_zero, mul_one]
      exact (seq 1).hf_bd t ht r hr_m p
    | succ m ih =>
      intro t ht r hr_m p
      let df_m : ℝ := M_f * (1 / 2 : ℝ) ^ m
      let dEr_m : ℝ := C_Er_step * (1 / 2 : ℝ) ^ m
      let dEB_m : ℝ := C_EB_step * (1 / 2 : ℝ) ^ m
      have hdf_m_nn : 0 ≤ df_m := by dsimp only [df_m]; positivity
      have hdEr_m_nn : 0 ≤ dEr_m := by dsimp only [dEr_m]; positivity
      have hdEB_m_nn : 0 ≤ dEB_m := by dsimp only [dEB_m]; positivity
      have hmom_diff : ∀ τ ∈ Icc 0 T', ∀ s ∈ Icc r₁ r₂,
          |chargeDensity (seq m).f τ s - chargeDensity (seq (m + 1)).f τ s| ≤ Vp * df_m ∧
          |angularCurrent (seq m).f τ s - angularCurrent (seq (m + 1)).f τ s| ≤ Vp * df_m := by
        have h := abs_moments_diff_le hRp_nn (seq m).hvlasov.1.continuousOn
          (seq (m + 1)).hvlasov.1.continuousOn (seq m).hf_supp (seq (m + 1)).hf_supp ih
        exact fun τ hτ s hs ↦ ⟨(h τ hτ s hs).1, (h τ hτ s hs).2.2⟩
      have hEr_diff : ∀ τ ∈ Icc 0 T', ∀ s ∈ Icc r₁ r₂,
          |(seq m).Er τ s - (seq (m + 1)).Er τ s| ≤ dEr_m := fun τ hτ s hs ↦ by
        have hm := abs_sub_radialElectric_of_linear_maxwell_le hr₁ hr hT' (seq m).hlin
          (seq (m + 1)).hlin (seq m).hEr_lam (seq (m + 1)).hEr_lam
          (seq m).hJr_r₁ (seq (m + 1)).hJr_r₁ hτ hs fun y hy ↦ (hmom_diff τ hτ y hy).1
        dsimp only [dEr_m, C_Er_step, df_m, C_vol, Vp] at hm ⊢
        linarith
      have hEB_diff : ∀ τ ∈ Icc 0 T', ∀ s ∈ Icc r₁ r₂,
          |(seq m).Eθ τ s - (seq (m + 1)).Eθ τ s| ≤ dEB_m ∧
          |(seq m).B τ s - (seq (m + 1)).B τ s| ≤ dEB_m := fun τ hτ s hs ↦ by
        have hT_half : T' ≤ min ((r₂ - r₁) / 2) (r₁ / 2) :=
          hT'_step.trans (min_le_min_left _ (by linarith))
        have hm := abs_sub_angular_magnetic_of_linear_maxwell_le hr₁ hr hT' hT_half
          (seq m).hlin (seq (m + 1)).hlin (seq m).hEθ_0 (seq (m + 1)).hEθ_0
          (seq m).hB_0 (seq (m + 1)).hB_0 (seq m).hEθ_bdy (seq (m + 1)).hEθ_bdy
          (fun σ hσ y hy ↦ (hmom_diff σ hσ y hy).2) hτ hs
        have hle : (2 * r₂ / r₁) * T' * (Vp * df_m) ≤ dEB_m := by
          dsimp only [dEB_m, C_EB_step, df_m, Vp]
          have hT'le : (2 * r₂ / r₁) * T' ≤ 2 * (r₂ / r₁) * T_max := by
            calc (2 * r₂ / r₁) * T' = 2 * (r₂ / r₁) * T' := by ring
              _ ≤ 2 * (r₂ / r₁) * T_max := mul_le_mul_of_nonneg_left hT'_max (by positivity)
          have hrest : 0 ≤ Real.pi * Rp ^ 2 * (M_f * (1 / 2 : ℝ) ^ m) := by positivity
          calc (2 * r₂ / r₁) * T' * (Real.pi * Rp ^ 2 * (M_f * (1 / 2 : ℝ) ^ m))
              ≤ (2 * (r₂ / r₁) * T_max) * (Real.pi * Rp ^ 2 * (M_f * (1 / 2 : ℝ) ^ m)) :=
                mul_le_mul_of_nonneg_right hT'le hrest
            _ = 2 * (r₂ / r₁) * T_max * (Real.pi * Rp ^ 2) * M_f * (1 / 2 : ℝ) ^ m := by ring
        exact ⟨hm.1.trans hle, hm.2.trans hle⟩
      have hlv := linear_vlasov_diff_le (K₁ := K) (K₂ := K) (dEr := dEr_m) (dEθ := dEB_m)
        (dB := dEB_m) hT' hT'_δ hLf hK_nn hK_nn hdEr_m_nn hdEB_m_nn hdEB_m_nn
        (hreg_seq m).1 (hreg_seq m).2 (hreg_seq (m + 1)).1 (hreg_seq (m + 1)).2 hsupp₀ hf₀_lip
        (fun τ hτ s hs ↦ ⟨hEr_diff τ hτ s hs, (hEB_diff τ hτ s hs).1, by
          have hBeq : ((seq m).B τ s + Bext τ s) - ((seq (m + 1)).B τ s + Bext τ s) =
              (seq m).B τ s - (seq (m + 1)).B τ s := by ring
          rw [hBeq]
          exact (hEB_diff τ hτ s hs).2⟩) t ht r hr_m p
      rw [← hseq_succ_f m, ← hseq_succ_f (m + 1)] at hlv
      have hsum_eq : dEr_m + dEB_m + dEB_m = C_field * df_m := by
        dsimp only [dEr_m, dEB_m, C_Er_step, C_EB_step, C_field, df_m]
        ring
      have hexp_le : Real.exp (max K K * T') ≤ Real.exp (K * T_max) := by
        rw [max_self]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT'_max hK_nn)
      have hbd1 : L_f * (dEr_m + dEB_m + dEB_m) * T' * Real.exp (max K K * T') ≤
          (L_f * C_field * T' * Real.exp (K * T_max)) * df_m := by
        rw [hsum_eq]
        calc L_f * (C_field * df_m) * T' * Real.exp (max K K * T')
            = (L_f * C_field * T' * Real.exp (max K K * T')) * df_m := by ring
          _ ≤ (L_f * C_field * T' * Real.exp (K * T_max)) * df_m :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hdf_m_nn
      have hbd2 : (L_f * C_field * T' * Real.exp (K * T_max)) * df_m ≤ (1 / 2 : ℝ) * df_m :=
        mul_le_mul_of_nonneg_right hcontract hdf_m_nn
      have hpow : (1 / 2 : ℝ) * df_m = M_f * (1 / 2 : ℝ) ^ (m + 1) := by
        dsimp only [df_m]; rw [pow_succ]; ring
      exact hlv.trans ((hbd1.trans hbd2).trans_eq hpow)
  have hmom_step : ∀ n, ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |chargeDensity (seq n).f t r - chargeDensity (seq (n + 1)).f t r| ≤
        Vp * M_f * (1 / 2 : ℝ) ^ n ∧
      |radialCurrent (seq n).f t r - radialCurrent (seq (n + 1)).f t r| ≤
        Vp * M_f * (1 / 2 : ℝ) ^ n ∧
      |angularCurrent (seq n).f t r - angularCurrent (seq (n + 1)).f t r| ≤
        Vp * M_f * (1 / 2 : ℝ) ^ n :=
    fun n t ht r hr_m ↦ by
      have h := abs_moments_diff_le hRp_nn (seq n).hvlasov.1.continuousOn
        (seq (n + 1)).hvlasov.1.continuousOn (seq n).hf_supp (seq (n + 1)).hf_supp
        (hf_step n) t ht r hr_m
      have hvp : Real.pi * Rp ^ 2 * (M_f * (1 / 2 : ℝ) ^ n) = Vp * M_f * (1 / 2 : ℝ) ^ n := by
        dsimp only [Vp]; ring
      rw [hvp] at h
      exact h
  have hEr_step : ∀ n, ∀ q ∈ Q, |(seq n).Er q.1 q.2 - (seq (n + 1)).Er q.1 q.2| ≤
      C_Er_step * (1 / 2 : ℝ) ^ n := fun n q hq ↦ by
    have hm := abs_sub_radialElectric_of_linear_maxwell_le hr₁ hr hT' (seq n).hlin
      (seq (n + 1)).hlin (seq n).hEr_lam (seq (n + 1)).hEr_lam
      (seq n).hJr_r₁ (seq (n + 1)).hJr_r₁ hq.1 hq.2 fun s hs ↦ (hmom_step n q.1 hq.1 s hs).1
    dsimp only [C_Er_step, C_vol] at hm ⊢
    linarith
  have hEB_step : ∀ n, ∀ q ∈ Q,
      |(seq n).Eθ q.1 q.2 - (seq (n + 1)).Eθ q.1 q.2| ≤ C_EB_step * (1 / 2 : ℝ) ^ n ∧
      |(seq n).B q.1 q.2 - (seq (n + 1)).B q.1 q.2| ≤ C_EB_step * (1 / 2 : ℝ) ^ n :=
    fun n q hq ↦ by
      have hT_half : T' ≤ min ((r₂ - r₁) / 2) (r₁ / 2) :=
        hT'_step.trans (min_le_min_left _ (by linarith))
      have hm := abs_sub_angular_magnetic_of_linear_maxwell_le hr₁ hr hT' hT_half
        (seq n).hlin (seq (n + 1)).hlin (seq n).hEθ_0 (seq (n + 1)).hEθ_0
        (seq n).hB_0 (seq (n + 1)).hB_0 (seq n).hEθ_bdy (seq (n + 1)).hEθ_bdy
        (fun τ hτ s hs ↦ (hmom_step n τ hτ s hs).2.2) hq.1 hq.2
      have hle : (2 * r₂ / r₁) * T' * (Vp * M_f * (1 / 2 : ℝ) ^ n) ≤
          C_EB_step * (1 / 2 : ℝ) ^ n := by
        have hT'le : (2 * r₂ / r₁) * T' ≤ 2 * (r₂ / r₁) * T_max := by
          calc (2 * r₂ / r₁) * T' = 2 * (r₂ / r₁) * T' := by ring
            _ ≤ 2 * (r₂ / r₁) * T_max := mul_le_mul_of_nonneg_left hT'_max (by positivity)
        have hrest : 0 ≤ Vp * M_f * (1 / 2 : ℝ) ^ n := by positivity
        calc (2 * r₂ / r₁) * T' * (Vp * M_f * (1 / 2 : ℝ) ^ n)
            ≤ (2 * (r₂ / r₁) * T_max) * (Vp * M_f * (1 / 2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_right hT'le hrest
          _ = C_EB_step * (1 / 2 : ℝ) ^ n := by dsimp only [C_EB_step]; ring
      exact ⟨hm.1.trans hle, hm.2.trans hle⟩
  let C_Ert_step : ℝ := Vp * M_f
  let C_Err_step : ℝ := Vp * M_f + C_Er_step / r₁
  have hErt_step : ∀ n, ∀ q ∈ Q,
      |derivWithin (fun τ ↦ (seq n).Er τ q.2) (Icc 0 T') q.1 -
        derivWithin (fun τ ↦ (seq (n + 1)).Er τ q.2) (Icc 0 T') q.1| ≤
        C_Ert_step * (1 / 2 : ℝ) ^ n := fun n q hq ↦ by
    rw [(seq n).hlin.2.2.2.2.1 q.1 hq.1 q.2 hq.2, (seq (n + 1)).hlin.2.2.2.2.1 q.1 hq.1 q.2 hq.2,
      neg_sub_neg, abs_sub_comm]
    exact (hmom_step n q.1 hq.1 q.2 hq.2).2.1
  have hErr_step : ∀ n, ∀ q ∈ Q,
      |derivWithin ((seq n).Er q.1) (Icc r₁ r₂) q.2 -
        derivWithin ((seq (n + 1)).Er q.1) (Icc r₁ r₂) q.2| ≤
        C_Err_step * (1 / 2 : ℝ) ^ n := fun n q hq ↦ by
    have hdr_eq : ∀ (k : ℕ), derivWithin ((seq k).Er q.1) (Icc r₁ r₂) q.2 =
        chargeDensity (seq k).f q.1 q.2 - (seq k).Er q.1 q.2 / q.2 := fun k ↦ by
      have hdr := hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr (seq k).hlin.1 hq.1 hq.2
      have hprod := ((hasDerivWithinAt_id q.2 (Icc r₁ r₂)).fun_mul hdr).derivWithin
        (uniqueDiffOn_Icc hr q.2 hq.2)
      simp only [id_eq] at hprod
      have hG := (seq k).hlin.2.2.2.1 q.1 hq.1 q.2 hq.2
      have hr_pos : 0 < q.2 := hr₁.trans_le hq.2.1
      field_simp [hr_pos.ne'] at hG hprod ⊢
      linarith
    rw [hdr_eq n, hdr_eq (n + 1),
      show (chargeDensity (seq n).f q.1 q.2 - (seq n).Er q.1 q.2 / q.2) -
        (chargeDensity (seq (n + 1)).f q.1 q.2 - (seq (n + 1)).Er q.1 q.2 / q.2) =
        (chargeDensity (seq n).f q.1 q.2 - chargeDensity (seq (n + 1)).f q.1 q.2) -
          ((seq n).Er q.1 q.2 - (seq (n + 1)).Er q.1 q.2) / q.2 by ring]
    have h1 := (hmom_step n q.1 hq.1 q.2 hq.2).1
    have h2 : |((seq n).Er q.1 q.2 - (seq (n + 1)).Er q.1 q.2) / q.2| ≤
        (C_Er_step / r₁) * (1 / 2 : ℝ) ^ n := by
      have hr_pos : 0 < q.2 := hr₁.trans_le hq.2.1
      rw [abs_div, abs_of_pos hr_pos]
      exact (div_le_div₀ (by positivity) (hEr_step n q hq) hr₁ hq.2.1).trans_eq (by ring)
    dsimp only [C_Err_step]
    linarith [abs_sub (chargeDensity (seq n).f q.1 q.2 - chargeDensity (seq (n + 1)).f q.1 q.2)
      (((seq n).Er q.1 q.2 - (seq (n + 1)).Er q.1 q.2) / q.2)]
  let A_shift : ℝ := C_EB_step / 2 + M_f / 2 + C_Er_step + 2 * C_EB_step
  let C_GS_step : ℝ := C_GS1 * A_shift
  have hEB_deriv_step : ∀ m, ∀ q ∈ Q,
      |derivWithin ((seq (m + 1)).Eθ q.1) (Icc r₁ r₂) q.2 -
        derivWithin ((seq (m + 2)).Eθ q.1) (Icc r₁ r₂) q.2| ≤ C_GS_step * (1 / 2 : ℝ) ^ m ∧
      |derivWithin ((seq (m + 1)).B q.1) (Icc r₁ r₂) q.2 -
        derivWithin ((seq (m + 2)).B q.1) (Icc r₁ r₂) q.2| ≤ C_GS_step * (1 / 2 : ℝ) ^ m ∧
      |derivWithin (fun τ ↦ (seq (m + 1)).Eθ τ q.2) (Icc 0 T') q.1 -
        derivWithin (fun τ ↦ (seq (m + 2)).Eθ τ q.2) (Icc 0 T') q.1| ≤
        C_GS_step * (1 / 2 : ℝ) ^ m ∧
      |derivWithin (fun τ ↦ (seq (m + 1)).B τ q.2) (Icc 0 T') q.1 -
        derivWithin (fun τ ↦ (seq (m + 2)).B τ q.2) (Icc 0 T') q.1| ≤
        C_GS_step * (1 / 2 : ℝ) ^ m := by
    intro m q hq
    have hpow1 : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by rw [pow_succ]; ring
    have hMEB_nn : 0 ≤ (C_EB_step / 2) * (1 / 2 : ℝ) ^ m := by positivity
    have hdf_nn : 0 ≤ (M_f / 2) * (1 / 2 : ℝ) ^ m := by positivity
    have hdB_nn : 0 ≤ C_EB_step * (1 / 2 : ℝ) ^ m := by positivity
    have hgs := hGS1 hT' hT'_max hdf_nn
      (show 0 ≤ max (C_Er_step * (1 / 2 : ℝ) ^ m) (C_EB_step * (1 / 2 : ℝ) ^ m) by positivity)
      hdB_nn hMEB_nn
      (Bext := Bext) (f₁_Er := (seq m).Er) (f₁_Eθ := (seq m).Eθ) (f₁_B := (seq m).B)
      (f₂_Er := (seq (m + 1)).Er) (f₂_Eθ := (seq (m + 1)).Eθ) (f₂_B := (seq (m + 1)).B)
      (Eθ₁ := (seq (m + 1)).Eθ) (B₁ := (seq (m + 1)).B)
      (Eθ₂ := (seq (m + 2)).Eθ) (B₂ := (seq (m + 2)).B)
      (f₁ := (seq (m + 1)).f) (f₂ := (seq (m + 2)).f)
      (hseq_prevEr m ▸ hseq_prevEθ m ▸ hseq_prevB m ▸ (seq (m + 1)).hvlasov)
      (hseq_prevEr (m + 1) ▸ hseq_prevEθ (m + 1) ▸ hseq_prevB (m + 1) ▸ (seq (m + 2)).hvlasov)
      (isAzimuthalMaxwellOn_of_linear_maxwell (seq (m + 1)).hlin)
      (isAzimuthalMaxwellOn_of_linear_maxwell (seq (m + 2)).hlin)
      (seq (m + 1)).hf_supp (seq (m + 2)).hf_supp (seq (m + 1)).hf_bd
      (fun τ hτ s hs p ↦ by
        have h := hf_step (m + 1) τ hτ s hs p
        rw [hpow1] at h
        linarith)
      (fun τ hτ s hs ↦ ⟨(seq (m + 1)).hEr_bd τ hτ s hs, (seq (m + 1)).hEθ_bd τ hτ s hs⟩)
      (fun τ hτ s hs ↦ (abs_add_le ((seq (m + 1)).B τ s) (Bext τ s)).trans
        (add_le_add ((seq (m + 1)).hB_bd τ hτ s hs) (hBext_bd0 τ hτ s hs)))
      (fun τ hτ s hs ↦ ⟨(hEr_step m (τ, s) ⟨hτ, hs⟩).trans (le_max_left _ _),
        (hEB_step m (τ, s) ⟨hτ, hs⟩).1.trans (le_max_right _ _)⟩)
      (fun τ hτ s hs ↦ (hEB_step m (τ, s) ⟨hτ, hs⟩).2)
      (fun τ hτ s hs ↦ by
        have h := hEB_step (m + 1) (τ, s) ⟨hτ, hs⟩
        rw [hpow1] at h
        exact ⟨h.1.trans_eq (by ring), h.2.trans_eq (by ring)⟩)
      (fun s hs ↦ ⟨((seq (m + 1)).hEθ_0 s hs).trans ((seq (m + 2)).hEθ_0 s hs).symm,
        ((seq (m + 1)).hB_0 s hs).trans ((seq (m + 2)).hB_0 s hs).symm⟩)
      (fun s hs ↦ ⟨((seq (m + 1)).hEθ_bdy s hs).1.trans ((seq (m + 2)).hEθ_bdy s hs).1.symm,
        ((seq (m + 1)).hEθ_bdy s hs).2.trans ((seq (m + 2)).hEθ_bdy s hs).2.symm⟩)
      q.1 hq.1 q.2 hq.2
    have hA_le : C_EB_step / 2 * (1 / 2 : ℝ) ^ m + M_f / 2 * (1 / 2 : ℝ) ^ m +
        max (C_Er_step * (1 / 2 : ℝ) ^ m) (C_EB_step * (1 / 2 : ℝ) ^ m) +
        C_EB_step * (1 / 2 : ℝ) ^ m ≤ A_shift * (1 / 2 : ℝ) ^ m := by
      have hmax_le : max (C_Er_step * (1 / 2 : ℝ) ^ m) (C_EB_step * (1 / 2 : ℝ) ^ m) ≤
          (C_Er_step + C_EB_step) * (1 / 2 : ℝ) ^ m :=
        max_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      dsimp only [A_shift]
      linarith [hmax_le,
        show (C_EB_step / 2 + M_f / 2 + C_Er_step + 2 * C_EB_step) * (1 / 2 : ℝ) ^ m =
          C_EB_step / 2 * (1 / 2) ^ m + M_f / 2 * (1 / 2) ^ m +
            (C_Er_step + C_EB_step) * (1 / 2) ^ m + C_EB_step * (1 / 2) ^ m by ring]
    have hscale : C_GS1 * (C_EB_step / 2 * (1 / 2 : ℝ) ^ m + M_f / 2 * (1 / 2 : ℝ) ^ m +
        max (C_Er_step * (1 / 2 : ℝ) ^ m) (C_EB_step * (1 / 2 : ℝ) ^ m) +
        C_EB_step * (1 / 2 : ℝ) ^ m) ≤ C_GS_step * (1 / 2 : ℝ) ^ m :=
      (mul_le_mul_of_nonneg_left hA_le hCGS1_nn).trans_eq (by dsimp [C_GS_step]; ring)
    have hr_Eθ : derivWithin (fun s ↦ (seq (m + 1)).Eθ q.1 s - (seq (m + 2)).Eθ q.1 s)
        (Icc r₁ r₂) q.2 =
        derivWithin ((seq (m + 1)).Eθ q.1) (Icc r₁ r₂) q.2 -
          derivWithin ((seq (m + 2)).Eθ q.1) (Icc r₁ r₂) q.2 :=
      ((hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr (seq (m + 1)).hlin.2.1 hq.1 hq.2).sub
        (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr (seq (m + 2)).hlin.2.1 hq.1
          hq.2)).derivWithin (uniqueDiffOn_Icc hr q.2 hq.2)
    have hr_B : derivWithin (fun s ↦ (seq (m + 1)).B q.1 s - (seq (m + 2)).B q.1 s)
        (Icc r₁ r₂) q.2 =
        derivWithin ((seq (m + 1)).B q.1) (Icc r₁ r₂) q.2 -
          derivWithin ((seq (m + 2)).B q.1) (Icc r₁ r₂) q.2 :=
      ((hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr (seq (m + 1)).hlin.2.2.1 hq.1 hq.2).sub
        (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr (seq (m + 2)).hlin.2.2.1 hq.1
          hq.2)).derivWithin (uniqueDiffOn_Icc hr q.2 hq.2)
    have ht_Eθ : derivWithin (fun τ ↦ (seq (m + 1)).Eθ τ q.2 - (seq (m + 2)).Eθ τ q.2)
        (Icc 0 T') q.1 =
        derivWithin (fun τ ↦ (seq (m + 1)).Eθ τ q.2) (Icc 0 T') q.1 -
          derivWithin (fun τ ↦ (seq (m + 2)).Eθ τ q.2) (Icc 0 T') q.1 :=
      ((hasDerivWithinAt_fst_of_contDiffOn_prod hT' hr (seq (m + 1)).hlin.2.1 hq.1 hq.2).sub
        (hasDerivWithinAt_fst_of_contDiffOn_prod hT' hr (seq (m + 2)).hlin.2.1 hq.1
          hq.2)).derivWithin (uniqueDiffOn_Icc hT' q.1 hq.1)
    have ht_B : derivWithin (fun τ ↦ (seq (m + 1)).B τ q.2 - (seq (m + 2)).B τ q.2)
        (Icc 0 T') q.1 =
        derivWithin (fun τ ↦ (seq (m + 1)).B τ q.2) (Icc 0 T') q.1 -
          derivWithin (fun τ ↦ (seq (m + 2)).B τ q.2) (Icc 0 T') q.1 :=
      ((hasDerivWithinAt_fst_of_contDiffOn_prod hT' hr (seq (m + 1)).hlin.2.2.1 hq.1 hq.2).sub
        (hasDerivWithinAt_fst_of_contDiffOn_prod hT' hr
          (seq (m + 2)).hlin.2.2.1 hq.1 hq.2)).derivWithin
        (uniqueDiffOn_Icc hT' q.1 hq.1)
    dsimp only at hgs
    rw [hr_Eθ, hr_B, ht_Eθ, ht_B] at hgs
    exact ⟨hgs.1.trans hscale, hgs.2.1.trans hscale,
      hgs.2.2.1.trans hscale, hgs.2.2.2.trans hscale⟩
  have hhalf_0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf_1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨Er_lim, hEr_lim_c, hEr_lim_pt, hEr_lim_err⟩ :=
    exists_uniform_limit_of_le_geometric hhalf_0 hhalf_1
      (fun n ↦ (seq n).hlin.1.continuousOn) hEr_step
  obtain ⟨Eθ_lim, hEθ_lim_c, hEθ_lim_pt, hEθ_lim_err⟩ :=
    exists_uniform_limit_of_le_geometric hhalf_0 hhalf_1
      (fun n ↦ (seq n).hlin.2.1.continuousOn) fun n q hq ↦ (hEB_step n q hq).1
  obtain ⟨B_lim, hB_lim_c, hB_lim_pt, hB_lim_err⟩ :=
    exists_uniform_limit_of_le_geometric hhalf_0 hhalf_1
      (fun n ↦ (seq n).hlin.2.2.1.continuousOn) fun n q hq ↦ (hEB_step n q hq).2
  obtain ⟨Er_t_lim, hErt_c, hErt_pt, hErt_err⟩ :=
    exists_uniform_limit_of_le_geometric (K := Q)
      (u := fun n t s ↦ derivWithin (fun τ ↦ (seq n).Er τ s) (Icc 0 T') t)
      hhalf_0 hhalf_1 (fun n ↦ (partials_of_contDiffOn_rect hT' hr (seq n).hlin.1).1) hErt_step
  obtain ⟨Er_r_lim, hErr_c, hErr_pt, hErr_err⟩ :=
    exists_uniform_limit_of_le_geometric (K := Q)
      (u := fun n t s ↦ derivWithin ((seq n).Er t) (Icc r₁ r₂) s)
      hhalf_0 hhalf_1 (fun n ↦ (partials_of_contDiffOn_rect hT' hr (seq n).hlin.1).2.1) hErr_step
  obtain ⟨Eθ_t_lim, hEθt_c, hEθt_pt, hEθt_err⟩ :=
    exists_uniform_limit_of_le_geometric (K := Q)
      (u := fun m t s ↦ derivWithin (fun τ ↦ (seq (m + 1)).Eθ τ s) (Icc 0 T') t)
      hhalf_0 hhalf_1 (fun m ↦ (partials_of_contDiffOn_rect hT' hr (seq (m + 1)).hlin.2.1).1)
      fun m q hq ↦ (hEB_deriv_step m q hq).2.2.1
  obtain ⟨Eθ_r_lim, hEθr_c, hEθr_pt, hEθr_err⟩ :=
    exists_uniform_limit_of_le_geometric (K := Q)
      (u := fun m t s ↦ derivWithin ((seq (m + 1)).Eθ t) (Icc r₁ r₂) s)
      hhalf_0 hhalf_1 (fun m ↦ (partials_of_contDiffOn_rect hT' hr (seq (m + 1)).hlin.2.1).2.1)
      fun m q hq ↦ (hEB_deriv_step m q hq).1
  obtain ⟨B_t_lim, hBt_c, hBt_pt, hBt_err⟩ :=
    exists_uniform_limit_of_le_geometric (K := Q)
      (u := fun m t s ↦ derivWithin (fun τ ↦ (seq (m + 1)).B τ s) (Icc 0 T') t)
      hhalf_0 hhalf_1 (fun m ↦ (partials_of_contDiffOn_rect hT' hr (seq (m + 1)).hlin.2.2.1).1)
      fun m q hq ↦ (hEB_deriv_step m q hq).2.2.2
  obtain ⟨B_r_lim, hBr_c, hBr_pt, hBr_err⟩ :=
    exists_uniform_limit_of_le_geometric (K := Q)
      (u := fun m t s ↦ derivWithin ((seq (m + 1)).B t) (Icc r₁ r₂) s)
      hhalf_0 hhalf_1 (fun m ↦ (partials_of_contDiffOn_rect hT' hr (seq (m + 1)).hlin.2.2.1).2.1)
      fun m q hq ↦ (hEB_deriv_step m q hq).2.1
  have hpow_lim : ∀ C : ℝ, Tendsto (fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ n / (1 - 1 / 2 : ℝ))
      atTop (𝓝 0) := fun C ↦ by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hhalf_0 hhalf_1).const_mul C).div_const
      (1 - 1 / 2 : ℝ)
  have hEr_dt : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun τ ↦ Er_lim τ r) (Er_t_lim t r) (Icc 0 T') t := fun t ht r hr_m ↦
    hasDerivWithinAt_of_uniform_limit hT'
      (fun n ↦ (seq n).hlin.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨hτ, hr_m⟩)
      (fun n ↦ (partials_of_contDiffOn_rect hT' hr (seq n).hlin.1).1.comp
        (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hr_m⟩)
      (hErt_c.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hr_m⟩)
      (fun n τ hτ ↦ (partials_of_contDiffOn_rect hT' hr (seq n).hlin.1).2.2.1 τ hτ r hr_m)
      (fun τ hτ ↦ hEr_lim_pt τ r ⟨hτ, hr_m⟩)
      (fun n τ hτ ↦ hErt_err n (τ, r) ⟨hτ, hr_m⟩) (hpow_lim C_Ert_step) t ht
  have hEr_dr : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ Er_lim t s) (Er_r_lim t r) (Icc r₁ r₂) r := fun t ht r hr_m ↦
    hasDerivWithinAt_of_uniform_limit hr
      (fun n ↦ (seq n).hlin.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨ht, hs⟩)
      (fun n ↦ (partials_of_contDiffOn_rect hT' hr (seq n).hlin.1).2.1.comp
        (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩)
      (hErr_c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩)
      (fun n s hs ↦ (partials_of_contDiffOn_rect hT' hr (seq n).hlin.1).2.2.2 t ht s hs)
      (fun s hs ↦ hEr_lim_pt t s ⟨ht, hs⟩)
      (fun n s hs ↦ hErr_err n (t, s) ⟨ht, hs⟩) (hpow_lim C_Err_step) r hr_m
  have hEθ_dt : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun τ ↦ Eθ_lim τ r) (Eθ_t_lim t r) (Icc 0 T') t := fun t ht r hr_m ↦
    hasDerivWithinAt_of_uniform_limit hT'
      (fun m ↦ (seq (m + 1)).hlin.2.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨hτ, hr_m⟩)
      (fun m ↦ (partials_of_contDiffOn_rect hT' hr (seq (m + 1)).hlin.2.1).1.comp
        (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hr_m⟩)
      (hEθt_c.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hr_m⟩)
      (fun m τ hτ ↦ (partials_of_contDiffOn_rect hT' hr (seq (m + 1)).hlin.2.1).2.2.1 τ hτ r hr_m)
      (fun τ hτ ↦ (tendsto_add_atTop_iff_nat 1).mpr (hEθ_lim_pt τ r ⟨hτ, hr_m⟩))
      (fun m τ hτ ↦ hEθt_err m (τ, r) ⟨hτ, hr_m⟩) (hpow_lim C_GS_step) t ht
  have hEθ_dr : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ Eθ_lim t s) (Eθ_r_lim t r) (Icc r₁ r₂) r := fun t ht r hr_m ↦
    hasDerivWithinAt_of_uniform_limit hr
      (fun m ↦ (seq (m + 1)).hlin.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨ht, hs⟩)
      (fun m ↦ (partials_of_contDiffOn_rect hT' hr (seq (m + 1)).hlin.2.1).2.1.comp
        (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩)
      (hEθr_c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩)
      (fun m s hs ↦ (partials_of_contDiffOn_rect hT' hr (seq (m + 1)).hlin.2.1).2.2.2 t ht s hs)
      (fun s hs ↦ (tendsto_add_atTop_iff_nat 1).mpr (hEθ_lim_pt t s ⟨ht, hs⟩))
      (fun m s hs ↦ hEθr_err m (t, s) ⟨ht, hs⟩) (hpow_lim C_GS_step) r hr_m
  have hB_dt : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun τ ↦ B_lim τ r) (B_t_lim t r) (Icc 0 T') t := fun t ht r hr_m ↦
    hasDerivWithinAt_of_uniform_limit hT'
      (fun m ↦ (seq (m + 1)).hlin.2.2.1.continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hr_m⟩)
      (fun m ↦ (partials_of_contDiffOn_rect hT' hr (seq (m + 1)).hlin.2.2.1).1.comp
        (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hr_m⟩)
      (hBt_c.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hr_m⟩)
      (fun m τ hτ ↦
        (partials_of_contDiffOn_rect hT' hr (seq (m + 1)).hlin.2.2.1).2.2.1 τ hτ r hr_m)
      (fun τ hτ ↦ (tendsto_add_atTop_iff_nat 1).mpr (hB_lim_pt τ r ⟨hτ, hr_m⟩))
      (fun m τ hτ ↦ hBt_err m (τ, r) ⟨hτ, hr_m⟩) (hpow_lim C_GS_step) t ht
  have hB_dr : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ B_lim t s) (B_r_lim t r) (Icc r₁ r₂) r := fun t ht r hr_m ↦
    hasDerivWithinAt_of_uniform_limit hr
      (fun m ↦ (seq (m + 1)).hlin.2.2.1.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩)
      (fun m ↦ (partials_of_contDiffOn_rect hT' hr (seq (m + 1)).hlin.2.2.1).2.1.comp
        (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩)
      (hBr_c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩)
      (fun m s hs ↦
        (partials_of_contDiffOn_rect hT' hr (seq (m + 1)).hlin.2.2.1).2.2.2 t ht s hs)
      (fun s hs ↦ (tendsto_add_atTop_iff_nat 1).mpr (hB_lim_pt t s ⟨ht, hs⟩))
      (fun m s hs ↦ hBr_err m (t, s) ⟨ht, hs⟩) (hpow_lim C_GS_step) r hr_m
  have hEr_lim_c1 := contDiffOn_one_rect_of_partials hT' hr hErt_c hErr_c hEr_dt hEr_dr
  have hEθ_lim_c1 := contDiffOn_one_rect_of_partials hT' hr hEθt_c hEθr_c hEθ_dt hEθ_dr
  have hB_lim_c1 := contDiffOn_one_rect_of_partials hT' hr hBt_c hBr_c hB_dt hB_dr
  have hlim_bd0 : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |Er_lim t r| ≤ M_tot ∧ |Eθ_lim t r| ≤ M_tot ∧ |B_lim t r + Bext t r| ≤ M_tot :=
    fun t ht r hr_m ↦ by
      have h1 : |Er_lim t r| ≤ M_E := isClosed_Iic.mem_of_tendsto (hEr_lim_pt t r ⟨ht, hr_m⟩).abs
        (Eventually.of_forall fun n ↦ (seq n).hEr_bd t ht r hr_m)
      have h2 : |Eθ_lim t r| ≤ M_E := isClosed_Iic.mem_of_tendsto (hEθ_lim_pt t r ⟨ht, hr_m⟩).abs
        (Eventually.of_forall fun n ↦ (seq n).hEθ_bd t ht r hr_m)
      have h3 : |B_lim t r| ≤ M_E := isClosed_Iic.mem_of_tendsto (hB_lim_pt t r ⟨ht, hr_m⟩).abs
        (Eventually.of_forall fun n ↦ (seq n).hB_bd t ht r hr_m)
      refine ⟨h1.trans (by dsimp [M_tot]; linarith), h2.trans (by dsimp [M_tot]; linarith), ?_⟩
      linarith [abs_add_le (B_lim t r) (Bext t r), hBext_bd0 t ht r hr_m]
  have hlim_bd1 : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |derivWithin (Er_lim t) (Icc r₁ r₂) r| ≤ L_EB ∧
      |derivWithin (Eθ_lim t) (Icc r₁ r₂) r| ≤ L_EB ∧
      |derivWithin (fun s ↦ B_lim t s + Bext t s) (Icc r₁ r₂) r| ≤ L_EB :=
    fun t ht r hr_m ↦ by
      have h1 : |Er_r_lim t r| ≤ L_EB_self := isClosed_Iic.mem_of_tendsto
        (hErr_pt t r ⟨ht, hr_m⟩).abs (Eventually.of_forall fun n ↦ (seq n).hEr_dr t ht r hr_m)
      have h2 : |Eθ_r_lim t r| ≤ L_EB_self := isClosed_Iic.mem_of_tendsto
        (hEθr_pt t r ⟨ht, hr_m⟩).abs
        (Eventually.of_forall fun m ↦ (seq (m + 1)).hEθ_dr t ht r hr_m)
      have h3 : |B_r_lim t r| ≤ L_EB_self := isClosed_Iic.mem_of_tendsto
        (hBr_pt t r ⟨ht, hr_m⟩).abs (Eventually.of_forall fun m ↦ (seq (m + 1)).hB_dr t ht r hr_m)
      have heq1 : derivWithin (Er_lim t) (Icc r₁ r₂) r = Er_r_lim t r :=
        (hEr_dr t ht r hr_m).derivWithin (uniqueDiffOn_Icc hr r hr_m)
      have heq2 : derivWithin (Eθ_lim t) (Icc r₁ r₂) r = Eθ_r_lim t r :=
        (hEθ_dr t ht r hr_m).derivWithin (uniqueDiffOn_Icc hr r hr_m)
      have heq3 : derivWithin (fun s ↦ B_lim t s + Bext t s) (Icc r₁ r₂) r =
          B_r_lim t r + derivWithin (fun s ↦ Bext t s) (Icc r₁ r₂) r := by
        have hdB := hB_dr t ht r hr_m
        have hdBx := hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hBext_c1 ht hr_m
        exact (hdB.add hdBx).derivWithin (uniqueDiffOn_Icc hr r hr_m)
      rw [heq1, heq2, heq3]
      refine ⟨h1.trans (by dsimp [L_EB]; linarith), h2.trans (by dsimp [L_EB]; linarith), ?_⟩
      linarith [abs_add_le (B_r_lim t r) (derivWithin (fun s ↦ Bext t s) (Icc r₁ r₂) r),
        hBext_dr t ht r hr_m]
  obtain ⟨hVlim_c, hVlim_sm, hVlim_fd, _, hVlim_lip⟩ :=
    hreg hT' hEr_lim_c1 hEθ_lim_c1 (hB_lim_c1.add hBext_c1) hlim_bd0 hlim_bd1
  let f_lim := linearVlasovSol r₁ r₂ Rp T' Er_lim Eθ_lim (fun t r ↦ B_lim t r + Bext t r) f₀
  obtain ⟨hv_lim_raw, hf_lim_0, _, hf_lim_nn, hf_lim_supp_box, hf_lim_bdry, _⟩ :=
    linear_vlasov_solve hr₁ hr hT' hT'_δ hM₀ hMtot_nn hLEB_nn hLf hK_nn
      (hp_max := by dsimp only [Rp]; dsimp only [ME_ext] at h2ME; linarith)
      hVlim_c hVlim_sm hVlim_fd hVlim_lip hlim_bd0
      (fun t ht r hr_m ↦ ⟨(hlim_bd1 t ht r hr_m).1, (hlim_bd1 t ht r hr_m).2.1⟩)
      hf₀_c1 hsupp₀ hf₀_bd0 hf₀_bd1
  have hv_lim : IsVlasovSolutionOn r₁ r₂ T' Bext f_lim Er_lim Eθ_lim B_lim :=
    isVlasovSolutionOn_add_ext hv_lim_raw
  have hf_lim_supp : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f_lim t r p = 0 :=
    fun t ht r hr_m p hp ↦ by
      by_contra hne
      dsimp only [Rp] at hp
      dsimp only [ME_ext] at h2ME
      linarith [(hf_lim_supp_box t ht r hr_m p hne).2, h2ME]
  have hf_unif_err : ∀ n, ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      |(seq (n + 1)).f t r p - f_lim t r p| ≤
        L_f * ((C_Er_step + 2 * C_EB_step) * (1 / 2 : ℝ) ^ n / (1 - 1 / 2 : ℝ)) * T' *
          Real.exp (K * T') := fun n t ht r hr_m p ↦ by
    let dEr_t : ℝ := C_Er_step * (1 / 2 : ℝ) ^ n / (1 - 1 / 2 : ℝ)
    let dEB_t : ℝ := C_EB_step * (1 / 2 : ℝ) ^ n / (1 - 1 / 2 : ℝ)
    have hlv := linear_vlasov_diff_le (K₁ := K) (K₂ := K) (dEr := dEr_t) (dEθ := dEB_t)
      (dB := dEB_t) hT' hT'_δ hLf hK_nn hK_nn (by positivity) (by positivity) (by positivity)
      (hreg_seq n).1 (hreg_seq n).2 hVlim_c hVlim_lip hsupp₀ hf₀_lip
      (fun τ hτ s hs ↦ ⟨hEr_lim_err n (τ, s) ⟨hτ, hs⟩, hEθ_lim_err n (τ, s) ⟨hτ, hs⟩, by
        have hBeq : ((seq n).B τ s + Bext τ s) - (B_lim τ s + Bext τ s) =
            (seq n).B τ s - B_lim τ s := by ring
        rw [hBeq]
        exact hB_lim_err n (τ, s) ⟨hτ, hs⟩⟩) t ht r hr_m p
    rw [← hseq_succ_f n, max_self] at hlv
    exact hlv.trans_eq (by dsimp only [dEr_t, dEB_t]; ring)
  have hmom_lim : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      Tendsto (fun n ↦ chargeDensity (seq (n + 1)).f t r) atTop (𝓝 (chargeDensity f_lim t r)) ∧
      Tendsto (fun n ↦ radialCurrent (seq (n + 1)).f t r) atTop (𝓝 (radialCurrent f_lim t r)) ∧
      Tendsto (fun n ↦ angularCurrent (seq (n + 1)).f t r)
        atTop (𝓝 (angularCurrent f_lim t r)) := by
    intro t ht r hr_m
    let C_m : ℝ := Vp * L_f * (C_Er_step + 2 * C_EB_step) * T' * Real.exp (K * T')
    have hC_lim : Tendsto (fun n : ℕ ↦ C_m * (1 / 2 : ℝ) ^ n / (1 - 1 / 2 : ℝ)) atTop (𝓝 0) :=
      hpow_lim C_m
    have hdiff_n : ∀ n,
        |chargeDensity (seq (n + 1)).f t r - chargeDensity f_lim t r| ≤
          C_m * (1 / 2 : ℝ) ^ n / (1 - 1 / 2 : ℝ) ∧
        |radialCurrent (seq (n + 1)).f t r - radialCurrent f_lim t r| ≤
          C_m * (1 / 2 : ℝ) ^ n / (1 - 1 / 2 : ℝ) ∧
        |angularCurrent (seq (n + 1)).f t r - angularCurrent f_lim t r| ≤
          C_m * (1 / 2 : ℝ) ^ n / (1 - 1 / 2 : ℝ) := fun n ↦ by
      have hm := abs_moments_diff_le hRp_nn (seq (n + 1)).hvlasov.1.continuousOn
        hv_lim.1.continuousOn (seq (n + 1)).hf_supp hf_lim_supp (hf_unif_err n) t ht r hr_m
      have heq : Real.pi * Rp ^ 2 * (L_f * ((C_Er_step + 2 * C_EB_step) * (1 / 2 : ℝ) ^ n /
          (1 - 1 / 2 : ℝ)) * T' * Real.exp (K * T')) =
          C_m * (1 / 2 : ℝ) ^ n / (1 - 1 / 2 : ℝ) := by
        dsimp only [C_m, Vp]; ring
      rw [heq] at hm
      exact hm
    refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ Real.norm_eq_abs _ ▸ (hdiff_n n).1) hC_lim),
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ Real.norm_eq_abs _ ▸ (hdiff_n n).2.1) hC_lim),
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ Real.norm_eq_abs _ ▸ (hdiff_n n).2.2) hC_lim)⟩
  have hmax_lim : IsMaxwellSolutionOn r₁ r₂ T' f_lim Er_lim Eθ_lim B_lim := by
    rw [isMaxwellSolutionOn_def]
    refine ⟨hEr_lim_c1, hEθ_lim_c1, hB_lim_c1, ?_, ?_, ?_, ?_⟩
    · intro t ht r hr_m
      have h_eq_r : derivWithin (fun s ↦ s * Er_lim t s) (Icc r₁ r₂) r =
          Er_lim t r + r * Er_r_lim t r := by
        simpa [one_mul, id_eq] using ((hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul
          (hEr_dr t ht r hr_m)).derivWithin (uniqueDiffOn_Icc hr r hr_m)
      have h_lhs : Tendsto (fun n ↦ (1 / r) *
          derivWithin (fun s ↦ s * (seq (n + 1)).Er t s) (Icc r₁ r₂) r) atTop
          (𝓝 ((1 / r) * (Er_lim t r + r * Er_r_lim t r))) := by
        have h_seq_eq : ∀ n, derivWithin (fun s ↦ s * (seq (n + 1)).Er t s) (Icc r₁ r₂) r =
            (seq (n + 1)).Er t r + r * derivWithin ((seq (n + 1)).Er t) (Icc r₁ r₂) r := fun n ↦ by
          simpa [one_mul, id_eq] using ((hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul
            (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr (seq (n + 1)).hlin.1 ht
              hr_m)).derivWithin (uniqueDiffOn_Icc hr r hr_m)
        simp_rw [h_seq_eq]
        exact tendsto_const_nhds.mul (((tendsto_add_atTop_iff_nat 1).mpr
          (hEr_lim_pt t r ⟨ht, hr_m⟩)).add (tendsto_const_nhds.mul
            ((tendsto_add_atTop_iff_nat 1).mpr (hErr_pt t r ⟨ht, hr_m⟩))))
      have h_lhs' : Tendsto (fun n ↦ (1 / r) *
          derivWithin (fun s ↦ s * (seq (n + 1)).Er t s) (Icc r₁ r₂) r) atTop
          (𝓝 (chargeDensity f_lim t r)) :=
        (hmom_lim t ht r hr_m).1.congr fun n ↦ ((seq (n + 1)).hlin.2.2.2.1 t ht r hr_m).symm
      rw [h_eq_r]
      exact tendsto_nhds_unique h_lhs h_lhs'
    · intro t ht r hr_m
      have h_eq_t : derivWithin (fun τ ↦ Er_lim τ r) (Icc 0 T') t = Er_t_lim t r :=
        (hEr_dt t ht r hr_m).derivWithin (uniqueDiffOn_Icc hT' t ht)
      have h1 : Tendsto (fun n ↦ derivWithin (fun τ ↦ (seq (n + 1)).Er τ r) (Icc 0 T') t)
          atTop (𝓝 (Er_t_lim t r)) :=
        (tendsto_add_atTop_iff_nat 1).mpr (hErt_pt t r ⟨ht, hr_m⟩)
      have h2 : Tendsto (fun n ↦ derivWithin (fun τ ↦ (seq (n + 1)).Er τ r) (Icc 0 T') t)
          atTop (𝓝 (-radialCurrent f_lim t r)) :=
        (hmom_lim t ht r hr_m).2.1.neg.congr fun n ↦
          ((seq (n + 1)).hlin.2.2.2.2.1 t ht r hr_m).symm
      rw [h_eq_t]
      exact tendsto_nhds_unique h1 h2
    · intro t ht r hr_m
      have h_dt : derivWithin (fun τ ↦ Eθ_lim τ r) (Icc 0 T') t = Eθ_t_lim t r :=
        (hEθ_dt t ht r hr_m).derivWithin (uniqueDiffOn_Icc hT' t ht)
      have h_dr : derivWithin (fun s ↦ B_lim t s) (Icc r₁ r₂) r = B_r_lim t r :=
        (hB_dr t ht r hr_m).derivWithin (uniqueDiffOn_Icc hr r hr_m)
      have h1 : Tendsto (fun n ↦ derivWithin (fun τ ↦ (seq (n + 1)).Eθ τ r) (Icc 0 T') t)
          atTop (𝓝 (Eθ_t_lim t r)) := hEθt_pt t r ⟨ht, hr_m⟩
      have h2 : Tendsto (fun n ↦ derivWithin (fun τ ↦ (seq (n + 1)).Eθ τ r) (Icc 0 T') t)
          atTop (𝓝 (-B_r_lim t r - angularCurrent f_lim t r)) :=
        ((hBr_pt t r ⟨ht, hr_m⟩).neg.sub (hmom_lim t ht r hr_m).2.2).congr fun n ↦
          ((seq (n + 1)).hlin.2.2.2.2.2.1 t ht r hr_m).symm
      rw [h_dt, h_dr]
      exact tendsto_nhds_unique h1 h2
    · intro t ht r hr_m
      have h_dt : derivWithin (fun τ ↦ B_lim τ r) (Icc 0 T') t = B_t_lim t r :=
        (hB_dt t ht r hr_m).derivWithin (uniqueDiffOn_Icc hT' t ht)
      have h_eq_r : derivWithin (fun s ↦ s * Eθ_lim t s) (Icc r₁ r₂) r =
          Eθ_lim t r + r * Eθ_r_lim t r := by
        simpa [one_mul, id_eq] using ((hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul
          (hEθ_dr t ht r hr_m)).derivWithin (uniqueDiffOn_Icc hr r hr_m)
      have h_seq_eq : ∀ n, derivWithin (fun s ↦ s * (seq (n + 1)).Eθ t s) (Icc r₁ r₂) r =
          (seq (n + 1)).Eθ t r + r * derivWithin ((seq (n + 1)).Eθ t) (Icc r₁ r₂) r := fun n ↦ by
        simpa [one_mul, id_eq] using ((hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul
          (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr (seq (n + 1)).hlin.2.1 ht
            hr_m)).derivWithin (uniqueDiffOn_Icc hr r hr_m)
      have h1 : Tendsto (fun n ↦ derivWithin (fun τ ↦ (seq (n + 1)).B τ r) (Icc 0 T') t)
          atTop (𝓝 (B_t_lim t r)) := hBt_pt t r ⟨ht, hr_m⟩
      have h_rhs : Tendsto (fun n ↦ -(1 / r) *
          derivWithin (fun s ↦ s * (seq (n + 1)).Eθ t s) (Icc r₁ r₂) r) atTop
          (𝓝 (-(1 / r) * (Eθ_lim t r + r * Eθ_r_lim t r))) := by
        simp_rw [h_seq_eq]
        exact tendsto_const_nhds.mul (((tendsto_add_atTop_iff_nat 1).mpr
          (hEθ_lim_pt t r ⟨ht, hr_m⟩)).add (tendsto_const_nhds.mul (hEθr_pt t r ⟨ht, hr_m⟩)))
      have h2 : Tendsto (fun n ↦ derivWithin (fun τ ↦ (seq (n + 1)).B τ r) (Icc 0 T') t)
          atTop (𝓝 (-(1 / r) * (Eθ_lim t r + r * Eθ_r_lim t r))) :=
        h_rhs.congr fun n ↦ ((seq (n + 1)).hlin.2.2.2.2.2.2 t ht r hr_m).symm
      rw [h_dt, h_eq_r]
      exact tendsto_nhds_unique h1 h2
  have hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T' lam f₀ Eθ₀ B₀ Eb Bext f_lim Er_lim Eθ_lim B_lim :=
    isVlasovMaxwellIBVPOn_iff.mpr ⟨hv_lim, hmax_lim, hf_lim_0,
      fun r hr_m ↦ tendsto_nhds_unique (hEθ_lim_pt 0 r ⟨left_mem_Icc.mpr hT'.le, hr_m⟩)
        (tendsto_const_nhds.congr fun n ↦ ((seq n).hEθ_0 r hr_m).symm),
      fun r hr_m ↦ tendsto_nhds_unique (hB_lim_pt 0 r ⟨left_mem_Icc.mpr hT'.le, hr_m⟩)
        (tendsto_const_nhds.congr fun n ↦ ((seq n).hB_0 r hr_m).symm),
      tendsto_nhds_unique (hEr_lim_pt 0 r₁ ⟨left_mem_Icc.mpr hT'.le, left_mem_Icc.mpr hr.le⟩)
        (tendsto_const_nhds.congr fun n ↦ (seq n).hEr_lam.symm),
      fun t ht ↦ ⟨tendsto_nhds_unique (hEθ_lim_pt t r₁ ⟨ht, left_mem_Icc.mpr hr.le⟩)
          (tendsto_const_nhds.congr fun n ↦ ((seq n).hEθ_bdy t ht).1.symm),
        tendsto_nhds_unique (hEθ_lim_pt t r₂ ⟨ht, right_mem_Icc.mpr hr.le⟩)
          (tendsto_const_nhds.congr fun n ↦ ((seq n).hEθ_bdy t ht).2.symm)⟩,
      fun t ht p ↦ ⟨fun _ ↦ (hf_lim_bdry t ht p).1, fun _ ↦ (hf_lim_bdry t ht p).2⟩⟩
  exact ⟨f_lim, Er_lim, Eθ_lim, B_lim, hibvp, hf_lim_nn⟩

end Papers.arxiv_2111_04583
