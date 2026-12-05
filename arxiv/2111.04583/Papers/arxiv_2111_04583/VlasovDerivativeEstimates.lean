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

public import Papers.arxiv_2111_04583.VlasovBoundaryBootstrap
public import Papers.arxiv_2111_04583.LinearVlasovTransport
public import Papers.arxiv_2111_04583.DerivativeEstimates

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform $C^1$ Estimate on the Distribution Function (Lemma 5.2)

This module proves Lemma 5.2 (`\label{sec:derivatives}`) of Jang, Strain, and Wong
(`arXiv:2111.04583`) under standard Lean axioms, establishing a uniform $C^1$ derivative bound
`C_f ≥ 0` on $f$ over all sub-horizon classical IBVP solutions on $[0, T'] \subseteq [0, T]$.

## Main declarations

- `Papers.«arxiv-2111.04583».vlasov_c1_bound_uniform`:
  uniform $C^1$ estimate on $f$ independent of $T' \in (0, T]$ (`\label{sec:derivatives}`).
- `Papers.«arxiv-2111.04583».vlasov_c1_bound`:
  fixed-horizon specialization on $[0, T]$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-- **Uniform Lemma 5.2 (`\label{sec:derivatives}`)**: for any horizon $T > 0$ and compactly
supported $C^1$ initial/boundary data, there exists $C_f \ge 0$ depending **only** on
$(r_1, r_2, \delta, \delta_0, M_0, T, \lambda)$, $f^0$, $\psi_{\mathrm{ext}}$, $E_\theta^0$, $B^0$,
and $E_\theta^b$ such that any classical IBVP solution $(f, E_r, E_\theta, B)$ on any sub-horizon
$[0, T'] \subseteq [0, T]$ satisfies $\|\partial_t f\|_{L^\infty}, \|\partial_r f\|_{L^\infty},
\|\nabla_p f\|_{L^\infty} \le C_f$. -/
theorem vlasov_c1_bound_uniform {r₁ r₂ δ δ₀ M₀ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hT : 0 < T) (hM₀ : 0 ≤ M₀)
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hf₀_c1 : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) (Ioo r₁ r₂ ×ˢ univ))
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hf₀_nn : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f₀ r p)
    (hEθ₀_c1 : ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂)) (hB₀_c1 : ContDiffOn ℝ 1 B₀ (Icc r₁ r₂))
    (hEb₁_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Icc 0 T))
    (hEb₂_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Icc 0 T)) :
    ∃ C_f ≥ 0, ∀ {T' : ℝ} (_hT' : 0 < T') (_hT'_le : T' ≤ T)
      {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ},
      IsVlasovMaxwellIBVPOn r₁ r₂ T' lam f₀ Eθ₀ B₀ Eb
        (externalMagField r₁ r₂ ψext) f Er Eθ B →
      ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
        |derivWithin (fun τ ↦ f τ r p) (Icc 0 T') t| ≤ C_f ∧
        |derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r| ≤ C_f ∧
        ‖fderiv ℝ (fun q : Vec2 ↦ f t r q) p‖ ≤ C_f := by
  have hr : r₁ < r₂ := by linarith
  have hf₀_glob : ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) :=
    contDiff_f0_of_Ioo (hδ.trans hδ₀) hδ₀_lt hsupp₀ hf₀_c1
  obtain ⟨_, L_f, _, hLf_nn, _, hf₀_bd1, _⟩ :=
    exists_global_c0_c1_bounds_of_initialSupport hδ₀_lt hM₀ hsupp₀ hf₀_glob
  have hBext_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ externalMagField r₁ r₂ ψext q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_externalMagField hr₁ hr hT hψext.2.1
  obtain ⟨MB_ext, LB_ext, hMBext_nn, hLBext_nn, hBext_bd0, hBext_bd1⟩ :=
    exists_rect_c0_c1_bounds hr hT hBext_c1
  obtain ⟨_, M_EB_max, Rp_max, _, _, hMEB_nn, hRpmax_nn, hunif_T⟩ :=
    exists_uniform_horizon_field_bounds hr₁ hδ hδ₀ hδ₀_lt hT hM₀ lam f₀ Eθ₀ B₀ Eb ψbase
      ⟨hEb₁_c1.continuousOn, hEb₂_c1.continuousOn⟩ hψext.1
  obtain ⟨C_T, hCT_nn, hderiv_T⟩ := deriv_rEθ_and_rB_bound_uniform hr₁ hδ hδ₀ hδ₀_lt hT hM₀
    hψext hEθ₀_c1 hB₀_c1 hEb₁_c1 hEb₂_c1
  let M_tot : ℝ := M_EB_max + MB_ext
  have hM_tot_nn : 0 ≤ M_tot := by dsimp only [M_tot]; positivity
  let M_rho : ℝ := Real.pi * initialVlasovSup r₁ r₂ f₀ * Rp_max ^ 2
  have hM_rho_nn : 0 ≤ M_rho := by
    have h0_nn : 0 ≤ initialVlasovSup r₁ r₂ f₀ := by
      have hbdd : BddAbove ((fun z : ℝ × Vec2 ↦ |f₀ z.1 z.2|) '' (Icc r₁ r₂ ×ˢ univ)) := by
        obtain ⟨Mf0, _, _, _, hbd0, _, _⟩ :=
          exists_global_c0_c1_bounds_of_initialSupport hδ₀_lt hM₀ hsupp₀ hf₀_glob
        exact ⟨Mf0, by rintro _ ⟨z, _, rfl⟩; exact hbd0 z.1 z.2⟩
      rw [initialVlasovSup_apply]
      exact (abs_nonneg (f₀ r₁ 0)).trans
        (le_csSup hbdd ⟨(r₁, 0), ⟨left_mem_Icc.mpr hr.le, mem_univ _⟩, rfl⟩)
    dsimp only [M_rho]; positivity
  let L_Er : ℝ := M_rho + M_EB_max / r₁
  let L_field : ℝ := max L_Er (C_T + LB_ext)
  have hLfield_nn : 0 ≤ L_field := le_trans (by dsimp only [L_Er]; positivity) (le_max_left _ _)
  let ME_ext : ℝ := 2 * M_tot + (r₁ / 2) * L_field
  have hME_ext_nn : 0 ≤ ME_ext := by dsimp only [ME_ext]; positivity
  let p_max : ℝ := max (Rp_max + 1) (M₀ + 2 * ME_ext * T)
  have hp_max_nn : 0 ≤ p_max := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨K, hK_nn, hreg⟩ := smoothCharField_reg_bounds (r₁ := r₁) (r₂ := r₂) (p_max := p_max)
    hr₁ hr hp_max_nn hM_tot_nn hLfield_nn
  let M_V : ℝ := max 1 (2 * (2 * M_tot + Real.sqrt (1 + p_max ^ 2) / r₁))
  let C_f : ℝ := L_f * Real.exp (K * T) * M_V
  have hCf_nn : 0 ≤ C_f := by dsimp only [C_f, M_V]; positivity
  refine ⟨C_f, hCf_nn, ?_⟩
  intro T' hT' hT'_le f Er Eθ B hibvp
  obtain ⟨_, _, w_Rp, _, _, _, _, _, _, hEB, _, hcollar⟩ :=
    ibvp_hbdry_and_field_bounds hr₁ hδ hδ₀ hδ₀_lt hT hT' hT'_le hM₀
      ⟨hEb₁_c1.continuousOn, hEb₂_c1.continuousOn⟩ hψext hsupp₀ hf₀_nn hibvp
  have hfield_unif : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |Er t r| ≤ M_EB_max ∧ |Eθ t r| ≤ M_EB_max ∧ |B t r| ≤ M_EB_max := by
    intro t ht r hr_m
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hT'_le⟩
    obtain ⟨hE, hB⟩ := hEB t ht t (right_mem_Icc.mpr ht.1) r hr_m
    have hM := (hunif_T t htT).2.2.1
    have hle_Er : |Er t r| ≤ Real.sqrt (Er t r ^ 2 + Eθ t r ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Eθ t r)])
    have hle_Eθ : |Eθ t r| ≤ Real.sqrt (Er t r ^ 2 + Eθ t r ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Er t r)])
    exact ⟨hle_Er.trans (hE.trans hM), hle_Eθ.trans (hE.trans hM), hB.trans hM⟩
  have hC_T_bd := hderiv_T hT' hT'_le hEB hibvp hsupp₀
  let Bbar : ℝ → ℝ → ℝ := fun t r ↦ B t r + externalMagField r₁ r₂ ψext t r
  have hsub_prod : Icc 0 T' ×ˢ Icc r₁ r₂ ⊆ Icc 0 T ×ˢ Icc r₁ r₂ :=
    Set.prod_mono (Icc_subset_Icc_right hT'_le) Subset.rfl
  have hEr_c1 := hibvp.2.1.1
  have hEθ_c1 := hibvp.2.1.2.1
  have hBbar_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bbar q.1 q.2) (Icc 0 T' ×ˢ Icc r₁ r₂) :=
    hibvp.2.1.2.2.1.add (hBext_c1.mono hsub_prod)
  have hbd0_tot : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |Er t r| ≤ M_tot ∧ |Eθ t r| ≤ M_tot ∧ |Bbar t r| ≤ M_tot := fun t ht r hr_m ↦ by
    have h1 := hfield_unif t ht r hr_m
    have h2 := hBext_bd0 t ⟨ht.1, ht.2.trans hT'_le⟩ r hr_m
    refine ⟨by dsimp only [M_tot]; linarith, by dsimp only [M_tot]; linarith, ?_⟩
    dsimp only [Bbar, M_tot]
    linarith [abs_add_le (B t r) (externalMagField r₁ r₂ ψext t r)]
  have hbd1_tot : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |derivWithin (Er t) (Icc r₁ r₂) r| ≤ L_field ∧
      |derivWithin (Eθ t) (Icc r₁ r₂) r| ≤ L_field ∧
      |derivWithin (Bbar t) (Icc r₁ r₂) r| ≤ L_field := fun t ht r hr_m ↦ by
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hT'_le⟩
    have hEr_dr : |derivWithin (Er t) (Icc r₁ r₂) r| ≤ L_Er := by
      have hdr := hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hEr_c1 ht hr_m
      have hprod_dr := (hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul hdr
      have heq_mul : derivWithin (fun s ↦ s * Er t s) (Icc r₁ r₂) r =
          1 * Er t r + r * derivWithin (Er t) (Icc r₁ r₂) r :=
        hprod_dr.derivWithin (uniqueDiffOn_Icc hr r hr_m)
      have hG := hibvp.2.1.2.2.2.1 t ht r hr_m
      have hr_pos : 0 < r := hr₁.trans_le hr_m.1
      have hrho_bd : |chargeDensity f t r| ≤ M_rho := by
        have hcr := (chargeDensity_and_current_le hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB hψext hibvp
          hsupp₀ ht hr_m).1
        have hRp_le_max := (hunif_T t htT).2.2.2.1
        have h1 : 0 ≤ M₀ + 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t *
            Real.exp (fieldGrowthRate r₁ r₂ Eb t * t) / fieldGrowthRate r₁ r₂ Eb t := by
          have hrate_pos := fieldGrowthRate_pos hr₁ hr Eb ht.1
          have hamp_nn := (hunif_T t htT).2.1
          positivity
        have h0_nn : 0 ≤ initialVlasovSup r₁ r₂ f₀ := by
          rw [initialVlasovSup_apply]
          obtain ⟨Mf0, _, _, _, hbd0, _, _⟩ :=
            exists_global_c0_c1_bounds_of_initialSupport hδ₀_lt hM₀ hsupp₀ hf₀_glob
          exact (abs_nonneg (f₀ r₁ 0)).trans
            (le_csSup ⟨Mf0, by rintro _ ⟨z, _, rfl⟩; exact hbd0 z.1 z.2⟩
              ⟨(r₁, 0), ⟨left_mem_Icc.mpr hr.le, mem_univ _⟩, rfl⟩)
        dsimp only [M_rho]
        nlinarith [mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hRp_le_max)
          (mul_nonneg Real.pi_pos.le h0_nn)]
      have heq_d : derivWithin (Er t) (Icc r₁ r₂) r = chargeDensity f t r - Er t r / r := by
        field_simp [hr_pos.ne'] at hG heq_mul ⊢
        linarith
      rw [heq_d]
      have hEr_div : |Er t r / r| ≤ M_EB_max / r₁ := by
        rw [abs_div, abs_of_pos hr_pos]
        exact div_le_div₀ hMEB_nn (hfield_unif t ht r hr_m).1 hr₁ hr_m.1
      linarith [abs_sub (chargeDensity f t r) (Er t r / r)]
    have hCT_pt := hC_T_bd t ht r hr_m
    have hB_dr := hCT_pt.2.2.2.1
    have hEθ_dr := hCT_pt.2.2.1
    have hBext_dr := (hBext_bd1 t htT r hr_m).2
    have hBbar_dr : |derivWithin (Bbar t) (Icc r₁ r₂) r| ≤ C_T + LB_ext := by
      have hd1 := hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hibvp.2.1.2.2.1 ht hr_m
      have hd2 := hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hBext_c1 htT hr_m
      have heq : derivWithin (Bbar t) (Icc r₁ r₂) r =
          derivWithin (B t) (Icc r₁ r₂) r +
            derivWithin (fun s ↦ externalMagField r₁ r₂ ψext t s) (Icc r₁ r₂) r :=
        (hd1.add hd2).derivWithin (uniqueDiffOn_Icc hr r hr_m)
      rw [heq]
      linarith [abs_add_le (derivWithin (B t) (Icc r₁ r₂) r)
        (derivWithin (fun s ↦ externalMagField r₁ r₂ ψext t s) (Icc r₁ r₂) r)]
    exact ⟨hEr_dr.trans (le_max_left _ _),
      (hEθ_dr.trans (by linarith)).trans (le_max_right _ _),
      hBbar_dr.trans (le_max_right _ _)⟩
  obtain ⟨hV_cont, hV_sm, hV_fd_c, _, hV_lip⟩ :=
    hreg hT' hEr_c1 hEθ_c1 hBbar_c1 hbd0_tot hbd1_tot
  let V := smoothCharField r₁ r₂ p_max Er Eθ Bbar
  let f_char := linearVlasovSol r₁ r₂ p_max T' Er Eθ Bbar f₀
  have hΦ_c1 : ContDiffOn ℝ 1
      (fun q : ℝ × (ℝ × Vec2) ↦ ODE.nonautFlow V 0 T' q.1 q.2 0) (Icc 0 T' ×ˢ univ) :=
    contDiffOn_nonautFlow_joint hT' (left_mem_Icc.mpr hT'.le) hV_cont hV_sm hV_fd_c hV_lip
  have hE_ext_bd : ∀ τ ∈ Icc 0 T', ∀ s ∈ Icc (3 * r₁ / 4) (r₂ + r₁ / 4),
      Real.sqrt (spatialExt r₁ r₂ Er τ s ^ 2 + spatialExt r₁ r₂ Eθ τ s ^ 2) ≤ ME_ext :=
    fun τ hτ s hs ↦ by
      have h1 := abs_spatialExt_le_on_margin hr₁.le hLfield_nn
        (fun y hy ↦ (hbd0_tot τ hτ y hy).1) (fun y hy ↦ (hbd1_tot τ hτ y hy).1) hr hτ hs
      have h2 := abs_spatialExt_le_on_margin hr₁.le hLfield_nn
        (fun y hy ↦ (hbd0_tot τ hτ y hy).2.1) (fun y hy ↦ (hbd1_tot τ hτ y hy).2.1) hr hτ hs
      have hsq : Real.sqrt (spatialExt r₁ r₂ Er τ s ^ 2 + spatialExt r₁ r₂ Eθ τ s ^ 2) ≤
          |spatialExt r₁ r₂ Er τ s| + |spatialExt r₁ r₂ Eθ τ s| := by
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        have : 0 ≤ 2 * (|spatialExt r₁ r₂ Er τ s| * |spatialExt r₁ r₂ Eθ τ s|) := by positivity
        nlinarith [sq_abs (spatialExt r₁ r₂ Er τ s), sq_abs (spatialExt r₁ r₂ Eθ τ s)]
      have heq : 2 * (M_tot + (r₁ / 4) * L_field) = ME_ext := by dsimp only [ME_ext]; ring
      linarith
  have hf_eq_char : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f t r p = f_char t r p := by
    intro t ht r hr_m p
    let Φ := ODE.nonautFlow V 0 T' t (r, p) 0
    have hdir1 : f t r p ≠ 0 → f t r p = f_char t r p := fun hf_ne ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [f_char, linearVlasovSol_apply]
        rw [ODE.nonautFlow_init V (left_mem_Icc.mpr hT'.le)]
        exact hibvp.2.2.1 r hr_m p
      · obtain ⟨R, P, hchar, hRt, hPt, hconst⟩ :=
          exists_backward_characteristic_of_vlasov_ne_zero hr₁ hr hψext.2.1 hibvp ht hr_m hf_ne
        have hbox : ∀ τ ∈ Icc 0 t, (R τ, P τ).1 ∈ Icc r₁ r₂ ∧ ‖(R τ, P τ).2‖ ≤ p_max :=
          fun τ hτ ↦ by
            have hτT' : τ ∈ Icc 0 T' := ⟨hτ.1, hτ.2.trans ht.2⟩
            have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτT'.2.trans hT'_le⟩
            have hRτ := (hchar τ hτ).1
            have hfτ_ne : f τ (R τ) (P τ) ≠ 0 := (hconst τ hτ).symm ▸ hf_ne
            have hM_rad := momentumSupportRadius_le hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB hψext hibvp
              hsupp₀ hτT'
            have hp_mem : P τ ∈ momentumSupport r₁ r₂ f τ := ⟨R τ, hRτ, hfτ_ne⟩
            have hbdd_M : BddAbove (norm '' momentumSupport r₁ r₂ f τ) :=
              ⟨w_Rp, by
                rintro _ ⟨q, ⟨y, hy, hq_ne⟩, rfl⟩
                exact (hcollar τ hτT' y hy q hq_ne).2⟩
            have hp_le_M : ‖P τ‖ ≤ momentumSupportRadius r₁ r₂ f τ := by
              rw [momentumSupportRadius_apply]; exact le_csSup hbdd_M ⟨P τ, hp_mem, rfl⟩
            exact ⟨hRτ, ((hp_le_M.trans hM_rad).trans (hunif_T τ hτT).2.2.2.1).trans
              ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))⟩
        have heq_flow : EqOn (fun τ ↦ (R τ, P τ)) (ODE.nonautFlow V 0 t t (r, p)) (Icc 0 t) :=
          ODE.eq_nonautFlow_of_hasDerivWithinAt (right_mem_Icc.mpr ht_pos.le)
            (hV_cont.mono (Set.prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl))
            (fun τ hτ z₁ z₂ ↦ hV_lip τ ⟨hτ.1, hτ.2.trans ht.2⟩ z₁ z₂)
            ((hchar.continuousOn_R).prodMk hchar.continuousOn_P)
            (Prod.ext hRt hPt)
            (fun τ hτ ↦ by
              have heqV := smoothCharField_eq_of_mem hr₁ hp_max_nn Er Eθ Bbar τ
                (hbox τ hτ).1 (hbox τ hτ).2
              rw [heqV]
              exact (hchar τ hτ).2.1.prodMk (hchar τ hτ).2.2)
        have hpt0_t : (R 0, P 0) = ODE.nonautFlow V 0 t t (r, p) 0 :=
          heq_flow (left_mem_Icc.mpr ht_pos.le)
        have hgl_t : ODE.nonautFlowGlobal V t (r, p) 0 = ODE.nonautFlow V 0 t t (r, p) 0 :=
          ODE.nonautFlowGlobal_eq_nonautFlow (right_mem_Icc.mpr ht_pos.le)
            (left_mem_Icc.mpr ht_pos.le)
            (hV_cont.mono (Set.prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl))
            (fun τ hτ z₁ z₂ ↦ hV_lip τ ⟨hτ.1, hτ.2.trans ht.2⟩ z₁ z₂) (r, p)
        have hgl_T : ODE.nonautFlowGlobal V t (r, p) 0 = ODE.nonautFlow V 0 T' t (r, p) 0 :=
          ODE.nonautFlowGlobal_eq_nonautFlow ht (left_mem_Icc.mpr hT'.le) hV_cont hV_lip (r, p)
        have hpt0 : (R 0, P 0) = Φ := hpt0_t.trans (hgl_t.symm.trans hgl_T)
        have hR0 : R 0 = Φ.1 := congrArg Prod.fst hpt0
        have hP0 : P 0 = Φ.2 := congrArg Prod.snd hpt0
        have h0 := hconst 0 (left_mem_Icc.mpr ht_pos.le)
        rw [hibvp.2.2.1 (R 0) (hchar 0 (left_mem_Icc.mpr ht_pos.le)).1 (P 0)] at h0
        change f t r p = f₀ Φ.1 Φ.2
        rw [← h0, hR0, hP0]
    have hdir2 : f_char t r p ≠ 0 → f t r p = f_char t r p := fun hfc_ne ↦ by
      have hz₀ := hsupp₀ Φ.1 Φ.2 hfc_ne
      obtain ⟨R', P', hchar', hR'0, hP'0, _, _⟩ := exists_unique_confined_characteristic hr₁ hδ hδ₀
        hδ₀_lt hT' hM₀ hibvp.2.1 hψext hEB hz₀.1 hz₀.2
      have hbox' : ∀ τ ∈ Icc 0 T', (R' τ, P' τ).1 ∈ Icc r₁ r₂ ∧ ‖(R' τ, P' τ).2‖ ≤ p_max :=
        fun τ hτ ↦ by
          have hR'τ := (hchar' τ hτ).1
          have hC_pos : 0 < fieldGrowthRate r₁ r₂ Eb T' := fieldGrowthRate_pos hr₁ hr Eb hT'.le
          have hCt_nn : 0 ≤ totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb T' :=
            (hunif_T T' ⟨hT'.le, hT'_le⟩).2.1
          have hP'τ := characteristic_momentum_bound_four hT'.le hC_pos hCt_nn hchar'
            (fun u hu ↦ (hEB T' (right_mem_Icc.mpr hT'.le) u hu (R' u) (hchar' u hu).1).1) τ hτ
          rw [hP'0] at hP'τ
          have h1 : ‖P' τ‖ ≤ M₀ + 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb T' *
              Real.exp (fieldGrowthRate r₁ r₂ Eb T' * T') / fieldGrowthRate r₁ r₂ Eb T' :=
            hP'τ.trans (add_le_add_left hz₀.2 _)
          exact ⟨hR'τ, (h1.trans (hunif_T T' ⟨hT'.le, hT'_le⟩).2.2.2.1).trans
            ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))⟩
      have heq_flow : EqOn (fun τ ↦ (R' τ, P' τ)) (ODE.nonautFlow V 0 T' 0 Φ) (Icc 0 T') :=
        ODE.eq_nonautFlow_of_hasDerivWithinAt (left_mem_Icc.mpr hT'.le) hV_cont hV_lip
          (hchar'.continuousOn_R.prodMk hchar'.continuousOn_P) (Prod.ext hR'0 hP'0)
          (fun τ hτ ↦ by
            have heqV := smoothCharField_eq_of_mem hr₁ hp_max_nn Er Eθ Bbar τ
              (hbox' τ hτ).1 (hbox' τ hτ).2
            rw [heqV]
            exact (hchar' τ hτ).2.1.prodMk (hchar' τ hτ).2.2)
      have hpt_t := (heq_flow ht).trans
        (ODE.nonautFlow_inv ht (left_mem_Icc.mpr hT'.le) hV_cont hV_lip (r, p))
      have hconst := vlasov_const_along_characteristic hr ht.1 (Icc_subset_Icc_right ht.2)
        hibvp.1 (hchar'.mono (Icc_subset_Icc_right ht.2)) t (right_mem_Icc.mpr ht.1)
      have hRt : R' t = r := congrArg Prod.fst hpt_t
      have hPt : P' t = p := congrArg Prod.snd hpt_t
      rw [hRt, hPt, hR'0, hP'0, hibvp.2.2.1 Φ.1 ⟨by linarith [hδ, hδ₀, hz₀.1.1],
        by linarith [hδ, hδ₀, hz₀.1.2]⟩ Φ.2] at hconst
      exact hconst
    by_cases h1 : f t r p = 0
    · by_cases h2 : f_char t r p = 0
      · rw [h1, h2]
      · exact hdir2 h2
    · exact hdir1 h1
  intro t ht r hr_m p
  have hdt_congr : derivWithin (fun τ ↦ f τ r p) (Icc 0 T') t =
      derivWithin (fun τ ↦ f_char τ r p) (Icc 0 T') t :=
    derivWithin_congr (fun τ hτ ↦ hf_eq_char τ hτ r hr_m p) (hf_eq_char t ht r hr_m p)
  have hdr_congr : derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r =
      derivWithin (fun s ↦ f_char t s p) (Icc r₁ r₂) r :=
    derivWithin_congr (fun s hs ↦ hf_eq_char t ht s hs p) (hf_eq_char t ht r hr_m p)
  have hdp_congr : fderiv ℝ (fun q : Vec2 ↦ f t r q) p =
      fderiv ℝ (fun q : Vec2 ↦ f_char t r q) p :=
    Filter.EventuallyEq.fderiv_eq (Eventually.of_forall fun q ↦ hf_eq_char t ht r hr_m q)
  rw [hdt_congr, hdr_congr, hdp_congr]
  have hKT_le : Real.exp (K * T') ≤ Real.exp (K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT'_le hK_nn)
  have hscale : L_f * Real.exp (K * T') ≤ L_f * Real.exp (K * T) :=
    mul_le_mul_of_nonneg_left hKT_le hLf_nn
  have hscale_V : L_f * Real.exp (K * T') * M_V ≤ C_f := by
    dsimp only [C_f]; exact mul_le_mul_of_nonneg_right hscale (zero_le_one.trans (le_max_left _ _))
  have hscale_1 : L_f * Real.exp (K * T') ≤ C_f := by
    have h1_MV : 1 ≤ M_V := le_max_left _ _
    calc L_f * Real.exp (K * T') = L_f * Real.exp (K * T') * 1 := (mul_one _).symm
      _ ≤ L_f * Real.exp (K * T') * M_V := mul_le_mul_of_nonneg_left h1_MV (by positivity)
      _ ≤ C_f := hscale_V
  let Φ_pt := ODE.nonautFlow V 0 T' t (r, p) 0
  by_cases hz₀ : Φ_pt ∈ Icc (r₁ + δ₀) (r₂ - δ₀) ×ˢ closedBall (0 : Vec2) M₀
  · have hp_le : ‖p‖ ≤ p_max := by
      have hγ_t : ODE.nonautFlow V 0 T' 0 Φ_pt t = (r, p) :=
        ODE.nonautFlow_inv ht (left_mem_Icc.mpr hT'.le) hV_cont hV_lip (r, p)
      have hP_bd := smoothCharField_momentum_bound hr₁ hp_max_nn hME_ext_nn
        (left_mem_Icc.mpr hT'.le) hE_ext_bd
        (rfl : V = smoothCharField r₁ r₂ p_max Er Eθ Bbar) hV_cont hV_lip Φ_pt ht
      rw [hγ_t, zero_sub, abs_neg, abs_of_nonneg ht.1] at hP_bd
      have h1 : ‖Φ_pt.2‖ ≤ M₀ := mem_closedBall_zero_iff.mp hz₀.2
      have h2 : 2 * ME_ext * t ≤ 2 * ME_ext * T :=
        mul_le_mul_of_nonneg_left (ht.2.trans hT'_le) (by positivity)
      exact hP_bd.trans ((add_le_add h1 h2).trans (le_max_right _ _))
    have hres := (linearVlasovSol_c1_bounds_at hr₁ hr hT' hp_max_nn hLf_nn hK_nn hV_cont
      hV_sm hV_fd_c hV_lip hf₀_glob hf₀_bd1 hbd0_tot ht hr_m hp_le).2.2
    exact ⟨hres.1.trans hscale_V, hres.2.1.trans hscale_1, hres.2.2.trans hscale_1⟩
  · obtain ⟨h_t, h_r, h_p⟩ := linearVlasovSol_vanish_derivs hr hT' hΦ_c1 hsupp₀ ht hr_m hz₀
    change |derivWithin (fun τ ↦ linearVlasovSol r₁ r₂ p_max T' Er Eθ Bbar f₀ τ r p)
        (Icc 0 T') t| ≤ C_f ∧
      |derivWithin (fun s ↦ linearVlasovSol r₁ r₂ p_max T' Er Eθ Bbar f₀ t s p)
        (Icc r₁ r₂) r| ≤ C_f ∧
      ‖fderiv ℝ (fun q : Vec2 ↦ linearVlasovSol r₁ r₂ p_max T' Er Eθ Bbar f₀ t r q) p‖ ≤ C_f
    rw [h_t, h_r, h_p, abs_zero, norm_zero]
    exact ⟨hCf_nn, hCf_nn, hCf_nn⟩

/-- **Lemma 5.2 (`\label{sec:derivatives}`)**: fixed-horizon $C^1$ bound on $f$ on
$[0, T] \times [r_1, r_2] \times \mathbb{R}^2$. -/
theorem vlasov_c1_bound {r₁ r₂ δ δ₀ M₀ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hT : 0 < T) (hM₀ : 0 ≤ M₀)
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hf₀_c1 : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) (Ioo r₁ r₂ ×ˢ univ))
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hf₀_nn : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f₀ r p)
    (hEθ₀_c1 : ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂)) (hB₀_c1 : ContDiffOn ℝ 1 B₀ (Icc r₁ r₂))
    (hEb₁_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Icc 0 T))
    (hEb₂_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Icc 0 T))
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb
      (externalMagField r₁ r₂ ψext) f Er Eθ B) :
    ∃ C_f ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      |derivWithin (fun τ ↦ f τ r p) (Icc 0 T) t| ≤ C_f ∧
      |derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r| ≤ C_f ∧
      ‖fderiv ℝ (fun q : Vec2 ↦ f t r q) p‖ ≤ C_f := by
  obtain ⟨C_f, hCf_nn, hC_f⟩ := vlasov_c1_bound_uniform hr₁ hδ hδ₀ hδ₀_lt hT hM₀ hψext
    hf₀_c1 hsupp₀ hf₀_nn hEθ₀_c1 hB₀_c1 hEb₁_c1 hEb₂_c1
  exact ⟨C_f, hCf_nn, hC_f hT le_rfl hibvp⟩

end Papers.arxiv_2111_04583
