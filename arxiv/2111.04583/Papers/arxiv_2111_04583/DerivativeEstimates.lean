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

public import Papers.arxiv_2111_04583.GlasseySchaefferWaves

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Glassey–Schaeffer $C^1$ Field Derivative Estimates (Section 5.1, Lemma 5.1)

This module completes Section 5.1 of Jang, Strain, and Wong (`arXiv:2111.04583`) under standard
Lean axioms:

1. **Slab-iteration Glassey–Schaeffer bound** (`gs_ray_split_bound`, `gs_slab_step_bound`,
   `glassey_schaeffer_deriv_char_bound_uniform`, `glassey_schaeffer_deriv_char_bound`):
   finite-step Grönwall-by-slabs closure of the coupled incoming/outgoing reflected-wave derivative
   inequalities on any horizon $[0, T'] \subseteq [0, T]$, with constant $C_{\mathrm{GS}}$
   independent of $T' \in (0, T]$ and of the specific solution.
2. **Short-time $C^0 \to C^1$ Picard upgrade** (`glassey_schaeffer_diff_bound`):
   when two linear-Vlasov / azimuthal-Maxwell pairs match at $t = 0$ and on $\partial\Omega$, first
   derivatives of $(E_{\theta,1} - E_{\theta,2}, B_1 - B_2)$ are controlled purely by the $C^0$
   differences.
3. **Lemma 5.1 (`deriv_rEθ_and_rB_bound_uniform`, `deriv_rEθ_and_rB_bound`)**:
   uniform $L^\infty$ bounds on $\partial_r(r E_\theta)$, $\partial_r(r B)$, $\partial_r E_\theta$,
   $\partial_r B$, $\partial_t E_\theta$, and $\partial_t B$ on $[0, T'] \times [r_1, r_2]$.

## Main declarations

- `Papers.«arxiv-2111.04583».glassey_schaeffer_deriv_char_bound_uniform`,
  `Papers.«arxiv-2111.04583».glassey_schaeffer_deriv_char_bound`:
  uniform and fixed-horizon decoupled Glassey–Schaeffer $C^1$ bounds.
- `Papers.«arxiv-2111.04583».glassey_schaeffer_diff_bound`:
  short-time two-solution Glassey–Schaeffer difference bound with zero initial/boundary mismatch.
- `Papers.«arxiv-2111.04583».deriv_rEθ_and_rB_bound_uniform`,
  `Papers.«arxiv-2111.04583».deriv_rEθ_and_rB_bound`:
  Lemma 5.1 uniform $L^\infty$ bounds on $\partial_r(r E_\theta)$, $\partial_r(r B)$,
  $\partial_r E_\theta$, $\partial_r B$, $\partial_t E_\theta$, and $\partial_t B$.

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`),
  Section 5.1 (`\label{sec:derivatives}`, `\label{partialrP+}`, `\label{Q}`, `\label{splittingop}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Slab iteration for the decoupled Glassey–Schaeffer system -/

private lemma gs_ray_split_bound {r₁ r₂ T Δ : ℝ} {Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hΔ_r₁ : Δ ≤ r₁ / 4)
    (hD_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      |derivWithin (charPlus Eθ B q.1) (Icc r₁ r₂) q.2| +
      |derivWithin (charMinus Eθ B q.1) (Icc r₁ r₂) q.2|) (Icc 0 T ×ˢ Icc r₁ r₂))
    {u v a : ℝ} {ρ : ℝ → ℝ}
    (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (huv : u ≤ v) (hvu : v - u ≤ Δ)
    (ha : a ∈ Icc 0 v) (hρ_c : Continuous ρ) (hρ_mem : ∀ τ ∈ Icc a v, ρ τ ∈ Icc r₁ r₂) :
    let D_pt : ℝ × ℝ → ℝ := fun q ↦
      |derivWithin (charPlus Eθ B q.1) (Icc r₁ r₂) q.2| +
        |derivWithin (charMinus Eθ B q.1) (Icc r₁ r₂) q.2|
    let D_sup : ℝ → ℝ := fun w ↦ sSup (D_pt '' (Icc 0 w ×ˢ Icc r₁ r₂))
    (∫ τ in a..v, (1 / (2 * r₁)) * D_pt (τ, ρ τ)) ≤
      (T / (2 * r₁)) * D_sup u + (1 / 8) * D_sup v := by
  intro D_pt D_sup
  have hD_le : ∀ {w : ℝ}, w ∈ Icc 0 T → ∀ q ∈ Icc 0 w ×ˢ Icc r₁ r₂, D_pt q ≤ D_sup w :=
    fun {w} hw q hq ↦ le_csSup ((isCompact_Icc.prod isCompact_Icc).bddAbove_image
      (hD_cont.mono (Set.prod_mono (Icc_subset_Icc_right hw.2) Subset.rfl))) ⟨q, hq, rfl⟩
  have hD_nn : ∀ {w : ℝ}, w ∈ Icc 0 T → 0 ≤ D_sup w := fun {w} hw ↦
    (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
      (hD_le hw (0, r₁) ⟨⟨le_rfl, hw.1⟩, left_mem_Icc.mpr hr.le⟩)
  set mid : ℝ := max a u
  have ha_mid : a ≤ mid := le_max_left a u
  have hmid_v : mid ≤ v := max_le ha.2 huv
  have hg_cont : ContinuousOn (fun τ ↦ (1 / (2 * r₁)) * D_pt (τ, ρ τ)) (Icc a v) :=
    continuousOn_const.fun_mul (hD_cont.comp (continuousOn_id.prodMk hρ_c.continuousOn)
      fun τ hτ ↦ ⟨⟨ha.1.trans hτ.1, hτ.2.trans hv.2⟩, hρ_mem τ hτ⟩)
  have hadj := (intervalIntegral.integral_add_adjacent_intervals
    ((hg_cont.mono (uIcc_subset_Icc ⟨le_rfl, ha.2⟩ ⟨ha_mid, hmid_v⟩)).intervalIntegrable
      (μ := volume))
    ((hg_cont.mono (uIcc_subset_Icc ⟨ha_mid, hmid_v⟩ ⟨ha.2, le_rfl⟩)).intervalIntegrable
      (μ := volume))).symm
  have hI1 : (∫ τ in a..mid, (1 / (2 * r₁)) * D_pt (τ, ρ τ)) ≤ (T / (2 * r₁)) * D_sup u := by
    rcases le_or_gt a u with hau | hua
    · rw [show mid = u by exact max_eq_right hau]
      have h1 : ‖∫ τ in a..u, (1 / (2 * r₁)) * D_pt (τ, ρ τ)‖ ≤
          ((1 / (2 * r₁)) * D_sup u) * |u - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
          have hτ_m := uIcc_of_le hau ▸ uIoc_subset_uIcc hτ
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
            (add_nonneg (abs_nonneg _) (abs_nonneg _)))]
          exact mul_le_mul_of_nonneg_left (hD_le hu (τ, ρ τ) ⟨⟨ha.1.trans hτ_m.1, hτ_m.2⟩,
            hρ_mem τ ⟨hτ_m.1, hτ_m.2.trans huv⟩⟩) (by positivity)
      have hlen : |u - a| ≤ T := by
        rw [abs_of_nonneg (sub_nonneg.mpr hau)]; linarith [ha.1, hu.2]
      have h2 := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h1).trans
        (mul_le_mul_of_nonneg_left hlen (mul_nonneg (by positivity) (hD_nn hu))))
      linarith [show ((1 / (2 * r₁)) * D_sup u) * T = (T / (2 * r₁)) * D_sup u by ring]
    · rw [show mid = a by exact max_eq_left hua.le, intervalIntegral.integral_same]
      exact mul_nonneg (by positivity) (hD_nn hu)
  have hI2 : (∫ τ in mid..v, (1 / (2 * r₁)) * D_pt (τ, ρ τ)) ≤ (1 / 8) * D_sup v := by
    have h1 : ‖∫ τ in mid..v, (1 / (2 * r₁)) * D_pt (τ, ρ τ)‖ ≤
        ((1 / (2 * r₁)) * D_sup v) * |v - mid| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        have hτ_m := uIcc_of_le hmid_v ▸ uIoc_subset_uIcc hτ
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
          (add_nonneg (abs_nonneg _) (abs_nonneg _)))]
        exact mul_le_mul_of_nonneg_left (hD_le hv (τ, ρ τ)
          ⟨⟨ha.1.trans (ha_mid.trans hτ_m.1), hτ_m.2⟩,
            hρ_mem τ ⟨ha_mid.trans hτ_m.1, hτ_m.2⟩⟩) (by positivity)
    have hlen : |v - mid| ≤ r₁ / 4 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hmid_v)]
      exact (sub_le_sub_left (le_max_right a u) v).trans (hvu.trans hΔ_r₁)
    have h2 := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h1).trans
      (mul_le_mul_of_nonneg_left hlen (mul_nonneg (by positivity) (hD_nn hv))))
    have h3 : ((1 / (2 * r₁)) * D_sup v) * (r₁ / 4) = (1 / 8) * D_sup v := by
      field_simp [hr₁.ne']; ring
    linarith
  linarith

private theorem gs_slab_step_bound {r₁ r₂ T Rp C_ker Mf ME_in MB_in df dE_in dB_in M_EB M_init
    Wp C_bdy C_bulk C_step A Km Δ u0 u1 : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hRp : 0 ≤ Rp) (hC_nn : 0 ≤ C_ker)
    (hMf : 0 ≤ Mf) (hME : 0 ≤ ME_in) (hMB : 0 ≤ MB_in)
    (hdf : 0 ≤ df) (hdE : 0 ≤ dE_in) (hdB : 0 ≤ dB_in) (hM_EB : 0 ≤ M_EB)
    (hA_nn : 0 ≤ A) (hKm_nn : 0 ≤ Km) (hWp_def : Wp = (2 * (Rp + 1)) ^ 2)
    (hCbdy_nn : 0 ≤ C_bdy) (hCstep_def : C_step = 1 + C_bdy + C_bulk)
    (hΔ_half : Δ ≤ (r₂ - r₁) / 2) (hΔ_r₁ : Δ ≤ r₁ / 4)
    (hker_p : ∀ p : Vec2, ‖p‖ ≤ Rp → |glasseyKernelPlus p| ≤ C_ker ∧
      ∀ v ∈ ({vec2 1 0, vec2 0 1} : Set Vec2), |fderiv ℝ glasseyKernelPlus p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelPlus q * relVelTheta q) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelPlus q * (-relVelR q)) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelPlus q *
          (MeasureTheory.lorentzFactor q * relVelTheta q ^ 2)) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelPlus q *
          (-(MeasureTheory.lorentzFactor q * relVelR q * relVelTheta q))) p v| ≤ C_ker)
    (hker_m : ∀ p : Vec2, ‖p‖ ≤ Rp → |glasseyKernelMinus p| ≤ C_ker ∧
      ∀ v ∈ ({vec2 1 0, vec2 0 1} : Set Vec2), |fderiv ℝ glasseyKernelMinus p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelMinus q * relVelTheta q) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelMinus q * (-relVelR q)) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelMinus q *
          (MeasureTheory.lorentzFactor q * relVelTheta q ^ 2)) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelMinus q *
          (-(MeasureTheory.lorentzFactor q * relVelR q * relVelTheta q))) p v| ≤ C_ker)
    {Bext f₁_Er f₁_Eθ f₁_B f₂_Er f₂_Eθ f₂_B Eθ B : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ}
    (hv₁ : IsVlasovSolutionOn r₁ r₂ T Bext f₁ f₁_Er f₁_Eθ f₁_B)
    (hv₂ : IsVlasovSolutionOn r₁ r₂ T Bext f₂ f₂_Er f₂_Eθ f₂_B)
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T (fun t r p ↦ f₁ t r p - f₂ t r p) Eθ B)
    (hsupp₁ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0)
    (hsupp₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0)
    (hbd_f₁ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p| ≤ Mf)
    (hbd_df : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p - f₂ t r p| ≤ df)
    (hbd_E₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_Er t r| ≤ ME_in ∧ |f₂_Eθ t r| ≤ ME_in)
    (hbd_B₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_B t r + Bext t r| ≤ MB_in)
    (hbd_dE : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      |f₁_Er t r - f₂_Er t r| ≤ dE_in ∧ |f₁_Eθ t r - f₂_Eθ t r| ≤ dE_in)
    (hbd_dB : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₁_B t r - f₂_B t r| ≤ dB_in)
    (hEB_bd : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |Eθ t r| ≤ M_EB ∧ |B t r| ≤ M_EB)
    (hinit_bd : ∀ s ∈ Icc r₁ r₂,
      |derivWithin (charPlus Eθ B 0) (Icc r₁ r₂) s| ≤ M_init ∧
      |derivWithin (charMinus Eθ B 0) (Icc r₁ r₂) s| ≤ M_init)
    (hM_init_le : M_init ≤ A)
    (hbdy_trace_le : ∀ s ∈ Icc 0 T,
      |-derivWithin (fun τ ↦ charPlus Eθ B τ r₁) (Icc 0 T) s +
          (B s r₁ - r₁ * angularCurrent (fun a b p ↦ f₁ a b p - f₂ a b p) s r₁)| ≤
        C_bdy * A + |derivWithin (charMinus Eθ B s) (Icc r₁ r₂) r₁| ∧
      |derivWithin (fun τ ↦ charMinus Eθ B τ r₂) (Icc 0 T) s -
          (B s r₂ - r₂ * angularCurrent (fun a b p ↦ f₁ a b p - f₂ a b p) s r₂)| ≤
        C_bdy * A + |derivWithin (charPlus Eθ B s) (Icc r₁ r₂) r₂|)
    (hbulk_le : ∀ {t : ℝ}, t ∈ Icc 0 T →
      2 * M_EB + 2 * r₂ * Wp * C_ker * df +
        t * (M_EB / r₁ + Wp * (C_ker + 2) * df +
          r₂ * Wp * (2 * C_ker * (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))) ≤
        C_bulk * A)
    (hCbulk_nn : 0 ≤ C_bulk) (hum : u0 ∈ Icc 0 T) (hum1 : u1 ∈ Icc 0 T)
    (_hu_le : u0 ≤ u1) (hu_gap : u1 - u0 ≤ Δ)
    (hD_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      |derivWithin (charPlus Eθ B q.1) (Icc r₁ r₂) q.2| +
      |derivWithin (charMinus Eθ B q.1) (Icc r₁ r₂) q.2|) (Icc 0 T ×ˢ Icc r₁ r₂))
    (ih : sSup ((fun q : ℝ × ℝ ↦
      |derivWithin (charPlus Eθ B q.1) (Icc r₁ r₂) q.2| +
      |derivWithin (charMinus Eθ B q.1) (Icc r₁ r₂) q.2|) '' (Icc 0 u0 ×ˢ Icc r₁ r₂)) ≤ Km * A) :
    sSup ((fun q : ℝ × ℝ ↦
      |derivWithin (charPlus Eθ B q.1) (Icc r₁ r₂) q.2| +
      |derivWithin (charMinus Eθ B q.1) (Icc r₁ r₂) q.2|) '' (Icc 0 u1 ×ˢ Icc r₁ r₂)) ≤
      (12 * C_step + 4 * (1 + T / r₁) * Km) * A := by
  let D_pt : ℝ × ℝ → ℝ := fun q ↦
    |derivWithin (charPlus Eθ B q.1) (Icc r₁ r₂) q.2| +
      |derivWithin (charMinus Eθ B q.1) (Icc r₁ r₂) q.2|
  let D_sup : ℝ → ℝ := fun u ↦ sSup (D_pt '' (Icc 0 u ×ˢ Icc r₁ r₂))
  have hD_le_sup : ∀ {u : ℝ}, u ∈ Icc 0 T → ∀ q ∈ Icc 0 u ×ˢ Icc r₁ r₂, D_pt q ≤ D_sup u :=
    fun {u} hu q hq ↦ le_csSup ((isCompact_Icc.prod isCompact_Icc).bddAbove_image
      (hD_cont.mono (Set.prod_mono (Icc_subset_Icc_right hu.2) Subset.rfl))) ⟨q, hq, rfl⟩
  have hD_sup_nn : ∀ {u : ℝ}, u ∈ Icc 0 T → 0 ≤ D_sup u := fun {u} hu ↦
    (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
      (hD_le_sup hu (0, r₁) ⟨⟨le_rfl, hu.1⟩, left_mem_Icc.mpr hr.le⟩)
  have hD_mono : ∀ {a b : ℝ}, b ∈ Icc 0 T → a ≤ b → D_sup a ≤ D_sup b := fun {a b} hb hab ↦ by
    rcases lt_or_ge a 0 with ha | ha
    · have hemp : Icc 0 a ×ˢ Icc r₁ r₂ = ∅ :=
        Set.prod_eq_empty_iff.mpr (Or.inl (Icc_eq_empty (by linarith)))
      dsimp only [D_sup]; rw [hemp, image_empty, Real.sSup_empty]
      exact hD_sup_nn hb
    · refine csSup_le ⟨D_pt (0, r₁), (0, r₁), ⟨⟨le_rfl, ha⟩, left_mem_Icc.mpr hr.le⟩, rfl⟩ ?_
      rintro _ ⟨q, hq, rfl⟩; exact hD_le_sup hb q ⟨⟨hq.1.1, hq.1.2.trans hab⟩, hq.2⟩
  have hCstep_ge1 : 1 ≤ C_step := by rw [hCstep_def]; linarith
  have hCstep_nn : 0 ≤ C_step := zero_le_one.trans hCstep_ge1
  have hCbdy_le : C_bdy ≤ C_step := by rw [hCstep_def]; linarith
  have hCbulk_le : C_bulk ≤ C_step := by rw [hCstep_def]; linarith
  have hpt_step : ∀ t ∈ Icc 0 u1, ∀ r ∈ Icc r₁ r₂,
      D_pt (t, r) ≤ 6 * C_step * A + 2 * (1 + T / r₁) * (Km * A) + (1 / 2) * D_sup u1 := by
    intro t ht_u r hr_m
    have hDu1_nn : 0 ≤ D_sup u1 := hD_sup_nn hum1
    rcases le_or_gt t u0 with ht_old | ht_new
    · have h1 := (hD_le_sup hum (t, r) ⟨⟨ht_u.1, ht_old⟩, hr_m⟩).trans ih
      have h2 : Km * A ≤ 2 * (1 + T / r₁) * (Km * A) :=
        le_mul_of_one_le_left (mul_nonneg hKm_nn hA_nn)
          (by linarith [show 0 ≤ T / r₁ by positivity])
      have h3 : 0 ≤ 6 * C_step * A + (1 / 2) * D_sup u1 :=
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCstep_nn) hA_nn)
          (mul_nonneg (by norm_num) hDu1_nn)
      linarith
    · have ht_T : t ∈ Icc 0 T := ⟨ht_u.1, ht_u.2.trans hum1.2⟩
      set r_mid : ℝ := (r₁ + r₂) / 2
      have hr₁_mid : r₁ < r_mid := by dsimp [r_mid]; linarith
      have hmid_r₂ : r_mid < r₂ := by dsimp [r_mid]; linarith
      have hbdy_refl_m : ∀ s ∈ Icc 0 t,
          |derivWithin (charMinus Eθ B s) (Icc r₁ r₂) r₁| ≤
            C_step * A + (1 + T / (2 * r₁)) * (Km * A) + (1 / 8) * D_sup u1 ∧
          |derivWithin (charPlus Eθ B s) (Icc r₁ r₂) r₂| ≤
            C_step * A + (1 + T / (2 * r₁)) * (Km * A) + (1 / 8) * D_sup u1 := by
        intro s hs_t
        have hs_T : s ∈ Icc 0 T := ⟨hs_t.1, hs_t.2.trans ht_T.2⟩
        have hs_um1 : s ∈ Icc 0 u1 := ⟨hs_t.1, hs_t.2.trans ht_u.2⟩
        rcases le_or_gt s u0 with hs_old | hs_new
        · have hd1 : |derivWithin (charMinus Eθ B s) (Icc r₁ r₂) r₁| ≤ Km * A :=
            (le_add_of_nonneg_left (abs_nonneg _)).trans
              ((hD_le_sup hum (s, r₁) ⟨⟨hs_t.1, hs_old⟩, left_mem_Icc.mpr hr.le⟩).trans ih)
          have hd2 : |derivWithin (charPlus Eθ B s) (Icc r₁ r₂) r₂| ≤ Km * A :=
            (le_add_of_nonneg_right (abs_nonneg _)).trans
              ((hD_le_sup hum (s, r₂) ⟨⟨hs_t.1, hs_old⟩, right_mem_Icc.mpr hr.le⟩).trans ih)
          have hextra : 0 ≤ C_step * A + (T / (2 * r₁)) * (Km * A) + (1 / 8) * D_sup u1 :=
            add_nonneg (add_nonneg (mul_nonneg hCstep_nn hA_nn)
              (mul_nonneg (by positivity) (mul_nonneg hKm_nn hA_nn)))
              (mul_nonneg (by norm_num) hDu1_nn)
          have hsplit_Km : (1 + T / (2 * r₁)) * (Km * A) =
              Km * A + (T / (2 * r₁)) * (Km * A) := by ring
          exact ⟨by linarith, by linarith⟩
        · have hs_gap : s - u0 ≤ Δ := by linarith [hs_um1.2, hu_gap]
          have hwin_m : min s (max 0 (s - r₂ + r_mid)) ≤ u0 :=
            (min_le_right _ _).trans (max_le hum.1 (by dsimp [r_mid]; linarith [hs_gap, hΔ_half]))
          have hwin_p : min s (max 0 (s - r_mid + r₁)) ≤ u0 :=
            (min_le_right _ _).trans (max_le hum.1 (by dsimp [r_mid]; linarith [hs_gap, hΔ_half]))
          have hm_at_r₁ := deriv_charMinus_step_bound hr₁ hr hT hRp hC_nn hMf hME hMB
            hdf hdE hdB hM_EB hker_m hv₁ hv₂ hm hsupp₁ hsupp₂ hbd_f₁ hbd_df hbd_E₂ hbd_B₂
            hbd_dE hbd_dB hEB_bd (fun b hb ↦ (hinit_bd b hb).2) hs_T hr₁_mid hmid_r₂.le
            (M_bdy_minus := C_bdy * A + Km * A) (fun σ hσ ↦ by
              have hσ_um : σ ∈ Icc 0 u0 := ⟨hσ.1, hσ.2.trans hwin_m⟩
              have hdP : |derivWithin (charPlus Eθ B σ) (Icc r₁ r₂) r₂| ≤ Km * A :=
                (le_add_of_nonneg_right (abs_nonneg _)).trans
                  ((hD_le_sup hum (σ, r₂) ⟨hσ_um, right_mem_Icc.mpr hr.le⟩).trans ih)
              linarith [(hbdy_trace_le σ ⟨hσ.1, hσ_um.2.trans hum.2⟩).2])
            r₁ ⟨le_rfl, hr₁_mid.le⟩
          have hp_at_r₂ := deriv_charPlus_step_bound hr₁ hr hT hRp hC_nn hMf hME hMB
            hdf hdE hdB hM_EB hker_p hv₁ hv₂ hm hsupp₁ hsupp₂ hbd_f₁ hbd_df hbd_E₂ hbd_B₂
            hbd_dE hbd_dB hEB_bd (fun b hb ↦ (hinit_bd b hb).1) hs_T hr₁_mid.le hmid_r₂
            (M_bdy_plus := C_bdy * A + Km * A) (fun σ hσ ↦ by
              have hσ_um : σ ∈ Icc 0 u0 := ⟨hσ.1, hσ.2.trans hwin_p⟩
              have hdM : |derivWithin (charMinus Eθ B σ) (Icc r₁ r₂) r₁| ≤ Km * A :=
                (le_add_of_nonneg_left (abs_nonneg _)).trans
                  ((hD_le_sup hum (σ, r₁) ⟨hσ_um, left_mem_Icc.mpr hr.le⟩).trans ih)
              linarith [(hbdy_trace_le σ ⟨hσ.1, hσ_um.2.trans hum.2⟩).1])
            r₂ ⟨hmid_r₂.le, le_rfl⟩
          have hmax_le : max M_init (C_bdy * A + Km * A) ≤ (1 + C_bdy) * A + Km * A :=
            max_le (by have : 0 ≤ C_bdy * A + Km * A :=
                add_nonneg (by positivity) (mul_nonneg hKm_nn hA_nn); linarith) (by linarith)
          have hray_m := gs_ray_split_bound hr₁ hr hT hΔ_r₁ hD_cont hum hs_T hs_new.le hs_gap
            (charHitTimeRight_mem_Icc hs_t.1 hr.le)
            (by fun_prop : Continuous fun τ : ℝ ↦ r₁ + s - τ)
            (fun τ hτ ↦ radius_along_right_mem_Icc (left_mem_Icc.mpr hr.le) hτ)
          have hray_p := gs_ray_split_bound hr₁ hr hT hΔ_r₁ hD_cont hum hs_T hs_new.le hs_gap
            (charHitTimeLeft_mem_Icc hs_t.1 hr.le)
            (by fun_prop : Continuous fun τ : ℝ ↦ r₂ - s + τ)
            (fun τ hτ ↦ radius_along_left_mem_Icc (right_mem_Icc.mpr hr.le) hτ)
          dsimp only at hray_m hray_p
          have hray_m' : (∫ τ in charHitTimeRight r₂ s r₁..s, (1 / (2 * r₁)) *
              (|derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (r₁ + s - τ)| +
                |derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (r₁ + s - τ)|)) ≤
              (T / (2 * r₁)) * (Km * A) + (1 / 8) * D_sup u1 := by
            have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ T / (2 * r₁) by positivity)
            have h3 := hD_mono hum1 hs_um1.2
            change _ ≤ (T / (2 * r₁)) * D_sup u0 + (1 / 8) * D_sup s at hray_m
            change (T / (2 * r₁)) * D_sup u0 ≤ (T / (2 * r₁)) * (Km * A) at h2
            linarith
          have hray_p' : (∫ τ in charHitTimeLeft r₁ s r₂..s, (1 / (2 * r₁)) *
              (|derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (r₂ - s + τ)| +
                |derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (r₂ - s + τ)|)) ≤
              (T / (2 * r₁)) * (Km * A) + (1 / 8) * D_sup u1 := by
            have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ T / (2 * r₁) by positivity)
            have h3 := hD_mono hum1 hs_um1.2
            change _ ≤ (T / (2 * r₁)) * D_sup u0 + (1 / 8) * D_sup s at hray_p
            change (T / (2 * r₁)) * D_sup u0 ≤ (T / (2 * r₁)) * (Km * A) at h2
            linarith
          have hbuk_s := hbulk_le hs_T; rw [hWp_def] at hbuk_s
          have hstep_id : (1 + C_bdy) * A + C_bulk * A = C_step * A := by rw [hCstep_def]; ring
          have hsum_Km : Km * A + (T / (2 * r₁)) * (Km * A) =
              (1 + T / (2 * r₁)) * (Km * A) := by ring
          exact ⟨by linarith, by linarith⟩
      set M_bdy_curr : ℝ := C_bdy * A +
        (C_step * A + (1 + T / (2 * r₁)) * (Km * A) + (1 / 8) * D_sup u1)
      have hmax_curr : max M_init M_bdy_curr ≤
          (2 * C_step) * A + (1 + T / (2 * r₁)) * (Km * A) + (1 / 8) * D_sup u1 :=
        max_le (by
            have h2 : 0 ≤ C_step * A + (1 + T / (2 * r₁)) * (Km * A) + (1 / 8) * D_sup u1 :=
              add_nonneg (add_nonneg (mul_nonneg hCstep_nn hA_nn)
                (mul_nonneg (by positivity) (mul_nonneg hKm_nn hA_nn)))
                (mul_nonneg (by norm_num) hDu1_nn)
            linarith [mul_le_mul_of_nonneg_right hCstep_ge1 hA_nn])
          (by dsimp only [M_bdy_curr]; linarith [mul_le_mul_of_nonneg_right hCbdy_le hA_nn])
      have hp_tr := deriv_charPlus_step_bound hr₁ hr hT hRp hC_nn hMf hME hMB
        hdf hdE hdB hM_EB hker_p hv₁ hv₂ hm hsupp₁ hsupp₂ hbd_f₁ hbd_df hbd_E₂ hbd_B₂
        hbd_dE hbd_dB hEB_bd (fun b hb ↦ (hinit_bd b hb).1) ht_T le_rfl hr
        (M_bdy_plus := M_bdy_curr) (fun s hs ↦ by
          have hs_t : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
          dsimp only [M_bdy_curr]
          linarith [(hbdy_trace_le s ⟨hs.1, hs_t.2.trans ht_T.2⟩).1, (hbdy_refl_m s hs_t).1])
        r hr_m
      have hm_tr := deriv_charMinus_step_bound hr₁ hr hT hRp hC_nn hMf hME hMB
        hdf hdE hdB hM_EB hker_m hv₁ hv₂ hm hsupp₁ hsupp₂ hbd_f₁ hbd_df hbd_E₂ hbd_B₂
        hbd_dE hbd_dB hEB_bd (fun b hb ↦ (hinit_bd b hb).2) ht_T hr le_rfl
        (M_bdy_minus := M_bdy_curr) (fun s hs ↦ by
          have hs_t : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
          dsimp only [M_bdy_curr]
          linarith [(hbdy_trace_le s ⟨hs.1, hs_t.2.trans ht_T.2⟩).2, (hbdy_refl_m s hs_t).2])
        r hr_m
      have ht_gap : t - u0 ≤ Δ := by linarith [ht_u.2, hu_gap]
      have hray_tr_p := gs_ray_split_bound hr₁ hr hT hΔ_r₁ hD_cont hum ht_T ht_new.le ht_gap
        (charHitTimeLeft_mem_Icc ht_T.1 hr_m.1)
        (by fun_prop : Continuous fun τ : ℝ ↦ r - t + τ)
        (fun τ hτ ↦ radius_along_left_mem_Icc hr_m hτ)
      have hray_tr_m := gs_ray_split_bound hr₁ hr hT hΔ_r₁ hD_cont hum ht_T ht_new.le ht_gap
        (charHitTimeRight_mem_Icc ht_T.1 hr_m.2)
        (by fun_prop : Continuous fun τ : ℝ ↦ r + t - τ)
        (fun τ hτ ↦ radius_along_right_mem_Icc hr_m hτ)
      dsimp only at hray_tr_p hray_tr_m
      have hray_p' : (∫ τ in charHitTimeLeft r₁ t r..t, (1 / (2 * r₁)) *
          (|derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (r - t + τ)| +
            |derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (r - t + τ)|)) ≤
          (T / (2 * r₁)) * (Km * A) + (1 / 8) * D_sup u1 := by
        have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ T / (2 * r₁) by positivity)
        have h3 := hD_mono hum1 ht_u.2
        change _ ≤ (T / (2 * r₁)) * D_sup u0 + (1 / 8) * D_sup t at hray_tr_p
        change (T / (2 * r₁)) * D_sup u0 ≤ (T / (2 * r₁)) * (Km * A) at h2
        linarith
      have hray_m' : (∫ τ in charHitTimeRight r₂ t r..t, (1 / (2 * r₁)) *
          (|derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (r + t - τ)| +
            |derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (r + t - τ)|)) ≤
          (T / (2 * r₁)) * (Km * A) + (1 / 8) * D_sup u1 := by
        have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ T / (2 * r₁) by positivity)
        have h3 := hD_mono hum1 ht_u.2
        change _ ≤ (T / (2 * r₁)) * D_sup u0 + (1 / 8) * D_sup t at hray_tr_m
        change (T / (2 * r₁)) * D_sup u0 ≤ (T / (2 * r₁)) * (Km * A) at h2
        linarith
      have hbuk_t := hbulk_le ht_T; rw [hWp_def] at hbuk_t
      have hbulk_Cstep : C_bulk * A ≤ C_step * A := mul_le_mul_of_nonneg_right hCbulk_le hA_nn
      have hsum_Km2 : 2 * ((1 + T / (2 * r₁)) * (Km * A) + (T / (2 * r₁)) * (Km * A)) =
          2 * (1 + T / r₁) * (Km * A) := by ring
      dsimp only [D_pt]
      linarith
  have hsup_half : D_sup u1 ≤
      6 * C_step * A + 2 * (1 + T / r₁) * (Km * A) + (1 / 2) * D_sup u1 := by
    refine csSup_le ⟨D_pt (0, r₁), (0, r₁),
      ⟨⟨le_rfl, hum1.1⟩, left_mem_Icc.mpr hr.le⟩, rfl⟩ ?_
    rintro _ ⟨⟨t, r⟩, ⟨ht_u, hr_m⟩, rfl⟩; exact hpt_step t ht_u r hr_m
  change D_sup u1 ≤ (12 * C_step + 4 * (1 + T / r₁) * Km) * A
  linarith

private lemma glassey_kernel_plus_minus_bounds (Rp : ℝ) :
    ∃ C_ker ≥ 0,
      (∀ p : Vec2, ‖p‖ ≤ Rp → |glasseyKernelPlus p| ≤ C_ker ∧
        ∀ v ∈ ({vec2 1 0, vec2 0 1} : Set Vec2), |fderiv ℝ glasseyKernelPlus p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelPlus q * relVelTheta q) p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelPlus q * (-relVelR q)) p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelPlus q *
            (MeasureTheory.lorentzFactor q * relVelTheta q ^ 2)) p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelPlus q *
            (-(MeasureTheory.lorentzFactor q * relVelR q * relVelTheta q))) p v| ≤ C_ker) ∧
      (∀ p : Vec2, ‖p‖ ≤ Rp → |glasseyKernelMinus p| ≤ C_ker ∧
        ∀ v ∈ ({vec2 1 0, vec2 0 1} : Set Vec2), |fderiv ℝ glasseyKernelMinus p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelMinus q * relVelTheta q) p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelMinus q * (-relVelR q)) p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelMinus q *
            (MeasureTheory.lorentzFactor q * relVelTheta q ^ 2)) p v| ≤ C_ker ∧
          |fderiv ℝ (fun q ↦ glasseyKernelMinus q *
            (-(MeasureTheory.lorentzFactor q * relVelR q * relVelTheta q))) p v| ≤ C_ker) := by
  obtain ⟨C_ker, hC_nn, hker⟩ := exists_glassey_kernel_bound Rp
  exact ⟨C_ker, hC_nn,
    fun p hp ↦ ⟨(hker p hp).1, fun v hv ↦ ⟨((hker p hp).2.2.2.2 v hv).1,
      ((hker p hp).2.2.2.2 v hv).2.2.1, ((hker p hp).2.2.2.2 v hv).2.2.2.2.1,
      ((hker p hp).2.2.2.2 v hv).2.2.2.2.2.2.1, ((hker p hp).2.2.2.2 v hv).2.2.2.2.2.2.2.2.1⟩⟩,
    fun p hp ↦ ⟨(hker p hp).2.1, fun v hv ↦ ⟨((hker p hp).2.2.2.2 v hv).2.1,
      ((hker p hp).2.2.2.2 v hv).2.2.2.1, ((hker p hp).2.2.2.2 v hv).2.2.2.2.2.1,
      ((hker p hp).2.2.2.2 v hv).2.2.2.2.2.2.2.1,
      ((hker p hp).2.2.2.2 v hv).2.2.2.2.2.2.2.2.2⟩⟩⟩

/-- **Uniform decoupled two-solution Glassey–Schaeffer $C^1$ estimate on sub-horizons
$[0, T'] \subseteq [0, T]$**: the constant $C_{\mathrm{GS}} \ge 0$ depends **only** on
$(r_1, r_2, T, R_p, M_f, M_{E,\mathrm{in}}, M_{B,\mathrm{in}})$ and applies uniformly across
every $T' \in (0, T]$ and all linear Vlasov / azimuthal Maxwell pairs $(f_1, f_2, E_\theta, B)$. -/
theorem glassey_schaeffer_deriv_char_bound_uniform {r₁ r₂ T Rp Mf ME_in MB_in : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hRp : 0 ≤ Rp)
    (hMf : 0 ≤ Mf) (hME : 0 ≤ ME_in) (hMB : 0 ≤ MB_in) :
    ∃ C_GS ≥ 0,
      ∀ {T' df dE_in dB_in M_EB M_init M_bdy_dt : ℝ}
        (_hT' : 0 < T') (_hT'_le : T' ≤ T)
        (_hdf : 0 ≤ df) (_hdE : 0 ≤ dE_in) (_hdB : 0 ≤ dB_in)
        (_hM_EB : 0 ≤ M_EB) (_hM_init : 0 ≤ M_init) (_hM_bdy : 0 ≤ M_bdy_dt)
        {Bext f₁_Er f₁_Eθ f₁_B f₂_Er f₂_Eθ f₂_B Eθ B : ℝ → ℝ → ℝ}
        {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ},
        IsVlasovSolutionOn r₁ r₂ T' Bext f₁ f₁_Er f₁_Eθ f₁_B →
        IsVlasovSolutionOn r₁ r₂ T' Bext f₂ f₂_Er f₂_Eθ f₂_B →
        IsAzimuthalMaxwellOn r₁ r₂ T' (fun t r p ↦ f₁ t r p - f₂ t r p) Eθ B →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p| ≤ Mf) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p - f₂ t r p| ≤ df) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |f₂_Er t r| ≤ ME_in ∧ |f₂_Eθ t r| ≤ ME_in) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |f₂_B t r + Bext t r| ≤ MB_in) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
          |f₁_Er t r - f₂_Er t r| ≤ dE_in ∧ |f₁_Eθ t r - f₂_Eθ t r| ≤ dE_in) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |f₁_B t r - f₂_B t r| ≤ dB_in) →
        (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |Eθ t r| ≤ M_EB ∧ |B t r| ≤ M_EB) →
        (∀ s ∈ Icc r₁ r₂,
          |derivWithin (charPlus Eθ B 0) (Icc r₁ r₂) s| ≤ M_init ∧
          |derivWithin (charMinus Eθ B 0) (Icc r₁ r₂) s| ≤ M_init) →
        (∀ s ∈ Icc 0 T',
          |derivWithin (fun τ ↦ Eθ τ r₁) (Icc 0 T') s| ≤ M_bdy_dt ∧
          |derivWithin (fun τ ↦ Eθ τ r₂) (Icc 0 T') s| ≤ M_bdy_dt) →
        ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
          let A : ℝ := M_init + M_bdy_dt + M_EB + df + dE_in + dB_in
          |derivWithin (charPlus Eθ B t) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (charMinus Eθ B t) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (fun s ↦ s * B t s) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (Eθ t) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (B t) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T') t| ≤ C_GS * A ∧
          |derivWithin (fun τ ↦ B τ r) (Icc 0 T') t| ≤ C_GS * A := by
  have hr₂_pos : 0 < r₂ := hr₁.trans hr
  obtain ⟨C_ker, hC_nn, hker_p, hker_m⟩ := glassey_kernel_plus_minus_bounds Rp
  obtain ⟨Wp, hWp_nn, hWp_def⟩ : ∃ Wp ≥ 0, Wp = (2 * (Rp + 1)) ^ 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨C_bdy, hCbdy_nn, hCbdy_def⟩ : ∃ C_bdy ≥ 0, C_bdy = 2 * r₂ + 2 + 2 * r₂ * Wp :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_bulk, hCbulk_nn, hCbulk_def⟩ : ∃ C_bulk ≥ 0, C_bulk = 2 + 2 * r₂ * Wp * C_ker +
      T * (1 / r₁ + Wp * (C_ker + 2) + r₂ * Wp * (2 * C_ker * (Mf + ME_in + MB_in + 1 / r₁))) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_step, hCstep_nn, hCstep_def⟩ : ∃ C_step ≥ 0, C_step = 1 + C_bdy + C_bulk :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨Δ, hΔ_pos, hΔ_def⟩ : ∃ Δ > 0, Δ = min ((r₂ - r₁) / 2) (r₁ / 4) :=
    ⟨_, lt_min (half_pos (sub_pos.mpr hr)) (by positivity), rfl⟩
  have hΔ_half : Δ ≤ (r₂ - r₁) / 2 := hΔ_def ▸ min_le_left _ _
  have hΔ_r₁ : Δ ≤ r₁ / 4 := hΔ_def ▸ min_le_right _ _
  set N_steps : ℕ := ⌈T / Δ⌉₊
  let K_seq : ℕ → ℝ := Nat.rec 2 (fun _ Km ↦ 12 * C_step + 4 * (1 + T / r₁) * Km)
  have hK_nn : ∀ m : ℕ, 0 ≤ K_seq m := fun m ↦ by
    induction m with
    | zero => exact zero_le_two
    | succ m ih => exact add_nonneg (by positivity) (mul_nonneg (by positivity) ih)
  have hK_mono : Monotone K_seq := monotone_nat_of_le_succ fun m ↦ by
    have h4 : 1 ≤ 4 * (1 + T / r₁) := by linarith [show 0 ≤ T / r₁ by positivity]
    have hkm : K_seq m ≤ 4 * (1 + T / r₁) * K_seq m := le_mul_of_one_le_left (hK_nn m) h4
    change K_seq m ≤ 12 * C_step + 4 * (1 + T / r₁) * K_seq m
    linarith
  obtain ⟨K_fin, hKfin_nn, hKfin_eq⟩ : ∃ K_fin ≥ 0, K_fin = K_seq N_steps :=
    ⟨K_seq N_steps, hK_nn N_steps, rfl⟩
  obtain ⟨C_GS, hCGS_nn, hCGS_def⟩ :
      ∃ C_GS ≥ 0, C_GS = K_fin + K_fin / r₁ + 1 / r₁ + Wp := ⟨_, by positivity, rfl⟩
  refine ⟨C_GS, hCGS_nn, ?_⟩
  intro T' df dE_in dB_in M_EB M_init M_bdy_dt hT' hT'_le hdf hdE hdB hM_EB hM_init hM_bdy
    Bext f₁_Er f₁_Eθ f₁_B f₂_Er f₂_Eθ f₂_B Eθ B f₁ f₂
    hv₁ hv₂ hm hsupp₁ hsupp₂ hbd_f₁ hbd_df hbd_E₂ hbd_B₂ hbd_dE hbd_dB hEB_bd hinit_bd hbdy_dt_bd
  set A : ℝ := M_init + M_bdy_dt + M_EB + df + dE_in + dB_in
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  let f_diff : ℝ → ℝ → Vec2 → ℝ := fun a b p ↦ f₁ a b p - f₂ a b p
  have hf_c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f_diff z.1 z.2.1 z.2.2)
      (Icc 0 T' ×ˢ Icc r₁ r₂ ×ˢ univ) := by
    rw [isVlasovSolutionOn_def] at hv₁ hv₂; exact hv₁.1.sub hv₂.1
  have hm_raw := hm; rw [isAzimuthalMaxwellOn_def] at hm_raw
  have hPp_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ charPlus Eθ B q.1 q.2)
      (Icc 0 T' ×ˢ Icc r₁ r₂) :=
    (contDiffOn_snd.mul hm_raw.1).add (contDiffOn_snd.mul hm_raw.2.1)
  have hPm_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ charMinus Eθ B q.1 q.2)
      (Icc 0 T' ×ˢ Icc r₁ r₂) :=
    (contDiffOn_snd.mul hm_raw.1).sub (contDiffOn_snd.mul hm_raw.2.1)
  let D_pt : ℝ × ℝ → ℝ := fun q ↦
    |derivWithin (charPlus Eθ B q.1) (Icc r₁ r₂) q.2| +
      |derivWithin (charMinus Eθ B q.1) (Icc r₁ r₂) q.2|
  have hD_cont : ContinuousOn D_pt (Icc 0 T' ×ˢ Icc r₁ r₂) :=
    (continuous_abs.comp_continuousOn (continuousOn_derivWithin_snd_of_contDiffOn_prod
      hT' hr hPp_c1)).add
      (continuous_abs.comp_continuousOn (continuousOn_derivWithin_snd_of_contDiffOn_prod
        hT' hr hPm_c1))
  let D_sup : ℝ → ℝ := fun u ↦ sSup (D_pt '' (Icc 0 u ×ˢ Icc r₁ r₂))
  have hD_le_sup : ∀ {u : ℝ}, u ∈ Icc 0 T' → ∀ q ∈ Icc 0 u ×ˢ Icc r₁ r₂, D_pt q ≤ D_sup u :=
    fun {u} hu q hq ↦ le_csSup ((isCompact_Icc.prod isCompact_Icc).bddAbove_image
      (hD_cont.mono (Set.prod_mono (Icc_subset_Icc_right hu.2) Subset.rfl))) ⟨q, hq, rfl⟩
  have hj_bd : ∀ s ∈ Icc 0 T', ∀ b ∈ Icc r₁ r₂, |angularCurrent f_diff s b| ≤ Wp * df := by
    intro s hs b hb
    have hcont_f : Continuous (f_diff s b) := continuousOn_univ.mp (hf_c1.continuousOn.comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun p _ ↦ ⟨hs, hb, mem_univ p⟩)
    rw [angularCurrent_apply, integral_vec2_eq_iterated_intervalIntegral_of_norm_gt
      (contDiff_relVelTheta.continuous.fun_mul hcont_f) hRp
      fun p hp ↦ by
        dsimp [f_diff]; rw [hsupp₁ s hs b hb p hp, hsupp₂ s hs b hb p hp, sub_self, mul_zero]]
    set R : ℝ := Rp + 1
    have hin : ∀ x : ℝ, |∫ y in (-R)..R, relVelTheta (vec2 x y) * f_diff s b (vec2 x y)| ≤
        (2 * R) * df := fun x ↦ by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := df) fun y _ ↦ ?_).trans
        (by rw [abs_of_nonneg (by dsimp [R]; linarith)]; exact le_of_eq (by ring))
      rw [Real.norm_eq_abs, abs_mul]
      simpa [one_mul] using mul_le_mul (abs_relVelTheta_le_one (vec2 x y))
        (hbd_df s hs b hb (vec2 x y)) (abs_nonneg _) zero_le_one
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 * R) * df)
      fun x _ ↦ by rw [Real.norm_eq_abs]; exact hin x).trans
      (by rw [abs_of_nonneg (by dsimp [R]; linarith), hWp_def]; dsimp [R]; exact le_of_eq (by ring))
  have hbdy_trace_le : ∀ s ∈ Icc 0 T',
      |-derivWithin (fun τ ↦ charPlus Eθ B τ r₁) (Icc 0 T') s +
          (B s r₁ - r₁ * angularCurrent f_diff s r₁)| ≤
        C_bdy * A + |derivWithin (charMinus Eθ B s) (Icc r₁ r₂) r₁| ∧
      |derivWithin (fun τ ↦ charMinus Eθ B τ r₂) (Icc 0 T') s -
          (B s r₂ - r₂ * angularCurrent f_diff s r₂)| ≤
        C_bdy * A + |derivWithin (charPlus Eθ B s) (Icc r₁ r₂) r₂| := fun s hs ↦ by
    obtain ⟨heq1, heq2⟩ := boundary_reflection_char_eq hr₁ hr hT' hm hs
    have hj1 := hj_bd s hs r₁ (left_mem_Icc.mpr hr.le)
    have hj2 := hj_bd s hs r₂ (right_mem_Icc.mpr hr.le)
    have hB1 := (hEB_bd s hs r₁ (left_mem_Icc.mpr hr.le)).2
    have hB2 := (hEB_bd s hs r₂ (right_mem_Icc.mpr hr.le)).2
    have hdt1 := (hbdy_dt_bd s hs).1
    have hdt2 := (hbdy_dt_bd s hs).2
    have hC1 : 2 * r₁ * M_bdy_dt + 2 * (M_EB + r₁ * (Wp * df)) ≤ C_bdy * A := by
      have h1 : 2 * r₁ * M_bdy_dt ≤ (2 * r₂) * A :=
        mul_le_mul (by linarith) (by dsimp [A]; linarith) hM_bdy (by positivity)
      have h2 : 2 * M_EB ≤ 2 * A :=
        mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) zero_le_two
      have h3 : 2 * r₁ * (Wp * df) ≤ (2 * r₂ * Wp) * A := by
        have hdf_A : df ≤ A := by dsimp [A]; linarith
        calc 2 * r₁ * (Wp * df) = (2 * r₁ * Wp) * df := by ring
          _ ≤ (2 * r₂ * Wp) * A := mul_le_mul (by gcongr) hdf_A hdf (by positivity)
      rw [hCbdy_def]; linarith
    have hC2 : 2 * r₂ * M_bdy_dt + 2 * (M_EB + r₂ * (Wp * df)) ≤ C_bdy * A := by
      have h1 : 2 * r₂ * M_bdy_dt ≤ (2 * r₂) * A :=
        mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) (by positivity)
      have h2 : 2 * M_EB ≤ 2 * A :=
        mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) zero_le_two
      have h3 : 2 * r₂ * (Wp * df) ≤ (2 * r₂ * Wp) * A :=
        calc 2 * r₂ * (Wp * df) = (2 * r₂ * Wp) * df := by ring
          _ ≤ (2 * r₂ * Wp) * A :=
              mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) (by positivity)
      rw [hCbdy_def]; linarith
    refine ⟨?_, ?_⟩
    · rw [heq1]
      have ht1 : |-2 * r₁ * derivWithin (fun τ ↦ Eθ τ r₁) (Icc 0 T') s| ≤ 2 * r₁ * M_bdy_dt := by
        rw [abs_mul, show |-2 * r₁| = 2 * r₁ by
          rw [show -2 * r₁ = -(2 * r₁) by ring, abs_neg, abs_of_pos (by positivity)]]
        exact mul_le_mul_of_nonneg_left hdt1 (by positivity)
      have ht2 : |2 * (B s r₁ - r₁ * angularCurrent f_diff s r₁)| ≤
          2 * (M_EB + r₁ * (Wp * df)) := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        have hsr : |r₁ * angularCurrent f_diff s r₁| ≤ r₁ * (Wp * df) := by
          rw [abs_mul, abs_of_pos hr₁]; exact mul_le_mul_of_nonneg_left hj1 hr₁.le
        linarith [abs_sub (B s r₁) (r₁ * angularCurrent f_diff s r₁)]
      linarith [abs_add_le (-2 * r₁ * derivWithin (fun τ ↦ Eθ τ r₁) (Icc 0 T') s +
          2 * (B s r₁ - r₁ * angularCurrent f_diff s r₁))
          (derivWithin (charMinus Eθ B s) (Icc r₁ r₂) r₁),
        abs_add_le (-2 * r₁ * derivWithin (fun τ ↦ Eθ τ r₁) (Icc 0 T') s)
          (2 * (B s r₁ - r₁ * angularCurrent f_diff s r₁))]
    · rw [heq2]
      have ht1 : |2 * r₂ * derivWithin (fun τ ↦ Eθ τ r₂) (Icc 0 T') s| ≤ 2 * r₂ * M_bdy_dt := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left hdt2 (by positivity)
      have ht2 : |2 * (B s r₂ - r₂ * angularCurrent f_diff s r₂)| ≤
          2 * (M_EB + r₂ * (Wp * df)) := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        have hsr : |r₂ * angularCurrent f_diff s r₂| ≤ r₂ * (Wp * df) := by
          rw [abs_mul, abs_of_pos hr₂_pos]; exact mul_le_mul_of_nonneg_left hj2 hr₂_pos.le
        linarith [abs_sub (B s r₂) (r₂ * angularCurrent f_diff s r₂)]
      linarith [abs_add_le (2 * r₂ * derivWithin (fun τ ↦ Eθ τ r₂) (Icc 0 T') s -
          2 * (B s r₂ - r₂ * angularCurrent f_diff s r₂))
          (derivWithin (charPlus Eθ B s) (Icc r₁ r₂) r₂),
        abs_sub (2 * r₂ * derivWithin (fun τ ↦ Eθ τ r₂) (Icc 0 T') s)
          (2 * (B s r₂ - r₂ * angularCurrent f_diff s r₂))]
  have hbulk_le : ∀ {t : ℝ}, t ∈ Icc 0 T' →
      2 * M_EB + 2 * r₂ * Wp * C_ker * df +
        t * (M_EB / r₁ + Wp * (C_ker + 2) * df +
          r₂ * Wp * (2 * C_ker * (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))) ≤
        C_bulk * A := fun {t} ht ↦ by
    have hMEB_A : M_EB ≤ A := by dsimp [A]; linarith
    have hdf_A : df ≤ A := by dsimp [A]; linarith
    have hdEB_A : dE_in + dB_in ≤ A := by dsimp [A]; linarith
    have hc1 : 2 * M_EB ≤ 2 * A := by linarith
    have hc2 : 2 * r₂ * Wp * C_ker * df ≤ (2 * r₂ * Wp * C_ker) * A := by
      have : 0 ≤ 2 * r₂ * Wp * C_ker := by positivity
      calc 2 * r₂ * Wp * C_ker * df = (2 * r₂ * Wp * C_ker) * df := by ring
        _ ≤ (2 * r₂ * Wp * C_ker) * A := mul_le_mul_of_nonneg_left hdf_A this
    have hc3 : M_EB / r₁ ≤ (1 / r₁) * A := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div]
      exact (mul_le_mul_of_nonneg_right hMEB_A (by positivity)).trans_eq (mul_comm _ _)
    have hc4 : Wp * (C_ker + 2) * df ≤ (Wp * (C_ker + 2)) * A :=
      mul_le_mul_of_nonneg_left hdf_A (by positivity)
    have hc5 : r₂ * Wp * (2 * C_ker * (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df)) ≤
        (r₂ * Wp * (2 * C_ker * (Mf + ME_in + MB_in + 1 / r₁))) * A := by
      have hmid : Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df ≤
          (Mf + ME_in + MB_in + 1 / r₁) * A := by
        have ha1 : Mf * (dE_in + dB_in) ≤ Mf * A := mul_le_mul_of_nonneg_left hdEB_A hMf
        have ha2 : (ME_in + MB_in + 1 / r₁) * df ≤ (ME_in + MB_in + 1 / r₁) * A :=
          mul_le_mul_of_nonneg_left hdf_A (by positivity)
        linarith
      calc r₂ * Wp * (2 * C_ker * (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))
          ≤ r₂ * Wp * (2 * C_ker * ((Mf + ME_in + MB_in + 1 / r₁) * A)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by positivity))
              (by positivity)
        _ = (r₂ * Wp * (2 * C_ker * (Mf + ME_in + MB_in + 1 / r₁))) * A := by ring
    have ht_fac : t * (M_EB / r₁ + Wp * (C_ker + 2) * df +
        r₂ * Wp * (2 * C_ker * (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))) ≤
        T * (1 / r₁ + Wp * (C_ker + 2) + r₂ * Wp * (2 * C_ker * (Mf + ME_in + MB_in + 1 / r₁))) *
          A := by
      have hpos_inner : 0 ≤ M_EB / r₁ + Wp * (C_ker + 2) * df +
          r₂ * Wp * (2 * C_ker * (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df)) := by
        positivity
      calc t * (M_EB / r₁ + Wp * (C_ker + 2) * df +
            r₂ * Wp * (2 * C_ker * (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df)))
          ≤ T * (M_EB / r₁ + Wp * (C_ker + 2) * df +
              r₂ * Wp * (2 * C_ker * (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))) :=
            mul_le_mul_of_nonneg_right (ht.2.trans hT'_le) hpos_inner
        _ ≤ T * ((1 / r₁ + Wp * (C_ker + 2) +
              r₂ * Wp * (2 * C_ker * (Mf + ME_in + MB_in + 1 / r₁))) * A) :=
            mul_le_mul_of_nonneg_left (by linarith) hT.le
        _ = T * (1 / r₁ + Wp * (C_ker + 2) +
              r₂ * Wp * (2 * C_ker * (Mf + ME_in + MB_in + 1 / r₁))) * A := by ring
    rw [hCbulk_def]; linarith
  have hind : ∀ m : ℕ, D_sup (min T' (m * Δ)) ≤ K_seq m * A := by
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_mul, min_eq_right hT'.le]
      refine csSup_le ⟨D_pt (0, r₁), (0, r₁), ⟨⟨le_rfl, le_rfl⟩, left_mem_Icc.mpr hr.le⟩, rfl⟩ ?_
      rintro _ ⟨⟨s, r⟩, ⟨hs, hr_m⟩, rfl⟩
      obtain rfl : s = 0 := le_antisymm hs.2 hs.1
      have h0 := hinit_bd r hr_m
      have hMA : M_init ≤ A := by dsimp [A]; linarith
      dsimp only [D_pt]
      rw [show K_seq 0 = 2 from rfl]
      linarith
    | succ m ih =>
      have hum : min T' ((m : ℝ) * Δ) ∈ Icc 0 T' :=
        ⟨le_min hT'.le (mul_nonneg (Nat.cast_nonneg m) hΔ_pos.le), min_le_left _ _⟩
      have hum1 : min T' (((m + 1 : ℕ) : ℝ) * Δ) ∈ Icc 0 T' :=
        ⟨le_min hT'.le (mul_nonneg (Nat.cast_nonneg (m + 1)) hΔ_pos.le), min_le_left _ _⟩
      have hu_le : min T' ((m : ℝ) * Δ) ≤ min T' (((m + 1 : ℕ) : ℝ) * Δ) :=
        min_le_min_left T' (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.le_succ m) hΔ_pos.le)
      have hu_gap : min T' (((m + 1 : ℕ) : ℝ) * Δ) - min T' ((m : ℝ) * Δ) ≤ Δ := by
        have hstep_eq : ((m + 1 : ℕ) : ℝ) * Δ - (m : ℝ) * Δ = Δ := by push_cast; ring
        rcases le_total T' ((m : ℝ) * Δ) with hTm | hmT
        · rw [min_eq_left hTm, min_eq_left (hTm.trans (by linarith)), sub_self]; exact hΔ_pos.le
        · rcases le_total T' (((m + 1 : ℕ) : ℝ) * Δ) with hTm1 | hm1T
          · rw [min_eq_left hTm1, min_eq_right hmT]; linarith
          · rw [min_eq_right hm1T, min_eq_right hmT]; linarith
      have hstep' := gs_slab_step_bound hr₁ hr hT' hRp hC_nn hMf hME hMB hdf hdE hdB hM_EB hA_nn
        (hK_nn m) hWp_def hCbdy_nn hCstep_def hΔ_half hΔ_r₁ hker_p hker_m hv₁ hv₂ hm hsupp₁
        hsupp₂ hbd_f₁ hbd_df hbd_E₂ hbd_B₂ hbd_dE hbd_dB hEB_bd hinit_bd
        (by dsimp [A]; linarith) hbdy_trace_le hbulk_le hCbulk_nn hum hum1 hu_le hu_gap
        hD_cont ih
      have hle_T : (12 * C_step + 4 * (1 + T' / r₁) * K_seq m) * A ≤
          (12 * C_step + 4 * (1 + T / r₁) * K_seq m) * A := by
        have hkm := hK_nn m
        have hdiv : T' / r₁ ≤ T / r₁ := div_le_div_of_nonneg_right hT'_le hr₁.le
        gcongr
      exact hstep'.trans hle_T
  set N' : ℕ := ⌈T' / Δ⌉₊
  have hN'_le : N' ≤ N_steps :=
    Nat.ceil_mono (div_le_div_of_nonneg_right hT'_le hΔ_pos.le)
  have hT'_min : min T' ((N' : ℝ) * Δ) = T' :=
    min_eq_left ((div_le_iff₀ hΔ_pos).mp (Nat.le_ceil (T' / Δ)))
  have hD_T : D_sup T' ≤ K_fin * A := by
    rw [← hT'_min, hKfin_eq]
    exact (hind N').trans (mul_le_mul_of_nonneg_right (hK_mono hN'_le) hA_nn)
  intro t ht r hr_m
  have hr_pos : 0 < r := hr₁.trans_le hr_m.1
  have hD_pt_le : D_pt (t, r) ≤ K_fin * A :=
    (hD_le_sup (right_mem_Icc.mpr hT'.le) (t, r) ⟨ht, hr_m⟩).trans hD_T
  have hPp_bd : |derivWithin (charPlus Eθ B t) (Icc r₁ r₂) r| ≤ K_fin * A :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hD_pt_le
  have hPm_bd : |derivWithin (charMinus Eθ B t) (Icc r₁ r₂) r| ≤ K_fin * A :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hD_pt_le
  have hdr_rEθ_eq : derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r =
      (1 / 2) * (derivWithin (charPlus Eθ B t) (Icc r₁ r₂) r +
        derivWithin (charMinus Eθ B t) (Icc r₁ r₂) r) := by
    have hd_sum := (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hPp_c1 ht hr_m).add
      (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hPm_c1 ht hr_m)
    have hcongr : ∀ s ∈ Icc r₁ r₂,
        2 * (s * Eθ t s) = charPlus Eθ B t s + charMinus Eθ B t s :=
      fun s _ ↦ (charPlus_add_charMinus Eθ B t s).symm
    have hd_2 : HasDerivWithinAt (fun s ↦ 2 * (s * Eθ t s))
        (2 * derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r) (Icc r₁ r₂) r :=
      (hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun τ s ↦ s * Eθ τ s)
        hT' hr (contDiffOn_snd.mul hm_raw.1) ht hr_m).const_mul 2
    have heq := ((hd_sum.congr hcongr (hcongr r hr_m)).derivWithin
      (uniqueDiffOn_Icc hr r hr_m)).symm.trans (hd_2.derivWithin (uniqueDiffOn_Icc hr r hr_m))
    linarith
  have hdr_rB_eq : derivWithin (fun s ↦ s * B t s) (Icc r₁ r₂) r =
      (1 / 2) * (derivWithin (charPlus Eθ B t) (Icc r₁ r₂) r -
        derivWithin (charMinus Eθ B t) (Icc r₁ r₂) r) := by
    have hd_sub := (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hPp_c1 ht hr_m).sub
      (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hPm_c1 ht hr_m)
    have hcongr : ∀ s ∈ Icc r₁ r₂,
        2 * (s * B t s) = charPlus Eθ B t s - charMinus Eθ B t s :=
      fun s _ ↦ (charPlus_sub_charMinus Eθ B t s).symm
    have hd_2 : HasDerivWithinAt (fun s ↦ 2 * (s * B t s))
        (2 * derivWithin (fun s ↦ s * B t s) (Icc r₁ r₂) r) (Icc r₁ r₂) r :=
      (hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun τ s ↦ s * B τ s)
        hT' hr (contDiffOn_snd.mul hm_raw.2.1) ht hr_m).const_mul 2
    have heq := ((hd_sub.congr hcongr (hcongr r hr_m)).derivWithin
      (uniqueDiffOn_Icc hr r hr_m)).symm.trans (hd_2.derivWithin (uniqueDiffOn_Icc hr r hr_m))
    linarith
  have hdr_rEθ_bd : |derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r| ≤ K_fin * A := by
    rw [hdr_rEθ_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_add_le (derivWithin (charPlus Eθ B t) (Icc r₁ r₂) r)
      (derivWithin (charMinus Eθ B t) (Icc r₁ r₂) r)]
  have hdr_rB_bd : |derivWithin (fun s ↦ s * B t s) (Icc r₁ r₂) r| ≤ K_fin * A := by
    rw [hdr_rB_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_sub (derivWithin (charPlus Eθ B t) (Icc r₁ r₂) r)
      (derivWithin (charMinus Eθ B t) (Icc r₁ r₂) r)]
  have hdr_Eθ_eq : derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r =
      Eθ t r + r * derivWithin (Eθ t) (Icc r₁ r₂) r := by
    simpa [one_mul, id_eq] using ((hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul
      (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hm_raw.1 ht hr_m)).derivWithin
      (uniqueDiffOn_Icc hr r hr_m)
  have hdr_B_eq : derivWithin (fun s ↦ s * B t s) (Icc r₁ r₂) r =
      B t r + r * derivWithin (B t) (Icc r₁ r₂) r := by
    simpa [one_mul, id_eq] using ((hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul
      (hasDerivWithinAt_snd_of_contDiffOn_prod hT' hr hm_raw.2.1 ht hr_m)).derivWithin
      (uniqueDiffOn_Icc hr r hr_m)
  have hdr_Eθ_bd : |derivWithin (Eθ t) (Icc r₁ r₂) r| ≤ (K_fin / r₁ + 1 / r₁) * A := by
    have hrem : r * |derivWithin (Eθ t) (Icc r₁ r₂) r| ≤ K_fin * A + M_EB := by
      have htri : |r * derivWithin (Eθ t) (Icc r₁ r₂) r| ≤
          |derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r| + |Eθ t r| := by
        rw [hdr_Eθ_eq]
        simpa [add_sub_cancel_left] using
          abs_sub_le (Eθ t r + r * derivWithin (Eθ t) (Icc r₁ r₂) r) 0 (Eθ t r)
      rw [abs_mul, abs_of_pos hr_pos] at htri; linarith [(hEB_bd t ht r hr_m).1]
    have hr1_le := (mul_le_mul_of_nonneg_right hr_m.1 (abs_nonneg _)).trans hrem
    have hMEB_A : M_EB ≤ A := by dsimp [A]; linarith
    calc |derivWithin (Eθ t) (Icc r₁ r₂) r|
        = (1 / r₁) * (r₁ * |derivWithin (Eθ t) (Icc r₁ r₂) r|) := by field_simp [hr₁.ne']
      _ ≤ (1 / r₁) * (K_fin * A + A) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (K_fin / r₁ + 1 / r₁) * A := by ring
  have hdr_B_bd : |derivWithin (B t) (Icc r₁ r₂) r| ≤ (K_fin / r₁ + 1 / r₁) * A := by
    have hrem : r * |derivWithin (B t) (Icc r₁ r₂) r| ≤ K_fin * A + M_EB := by
      have htri : |r * derivWithin (B t) (Icc r₁ r₂) r| ≤
          |derivWithin (fun s ↦ s * B t s) (Icc r₁ r₂) r| + |B t r| := by
        rw [hdr_B_eq]
        simpa [add_sub_cancel_left] using
          abs_sub_le (B t r + r * derivWithin (B t) (Icc r₁ r₂) r) 0 (B t r)
      rw [abs_mul, abs_of_pos hr_pos] at htri; linarith [(hEB_bd t ht r hr_m).2]
    have hr1_le := (mul_le_mul_of_nonneg_right hr_m.1 (abs_nonneg _)).trans hrem
    have hMEB_A : M_EB ≤ A := by dsimp [A]; linarith
    calc |derivWithin (B t) (Icc r₁ r₂) r|
        = (1 / r₁) * (r₁ * |derivWithin (B t) (Icc r₁ r₂) r|) := by field_simp [hr₁.ne']
      _ ≤ (1 / r₁) * (K_fin * A + A) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (K_fin / r₁ + 1 / r₁) * A := by ring
  have hdt_Eθ_bd :
      |derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T') t| ≤ (K_fin / r₁ + 1 / r₁ + Wp) * A := by
    rw [hm_raw.2.2.1 t ht r hr_m]
    have hj_A : |angularCurrent f_diff t r| ≤ Wp * A :=
      (hj_bd t ht r hr_m).trans (mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) hWp_nn)
    linarith [abs_sub (-derivWithin (B t) (Icc r₁ r₂) r) (angularCurrent f_diff t r),
      abs_neg (derivWithin (B t) (Icc r₁ r₂) r)]
  have hdt_B_bd : |derivWithin (fun τ ↦ B τ r) (Icc 0 T') t| ≤ (K_fin / r₁) * A := by
    rw [hm_raw.2.2.2 t ht r hr_m, abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hr_pos]
    have hmul1 : (1 / r) * |derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r| ≤
        (1 / r₁) * (K_fin * A) :=
      mul_le_mul (one_div_le_one_div_of_le hr₁ hr_m.1) hdr_rEθ_bd (abs_nonneg _)
        (div_nonneg zero_le_one hr₁.le)
    exact hmul1.trans_eq (by ring)
  have hle1 : K_fin ≤ C_GS := by
    rw [hCGS_def]; linarith [show 0 ≤ K_fin / r₁ + 1 / r₁ + Wp by positivity]
  have hle2 : K_fin / r₁ + 1 / r₁ ≤ C_GS := by rw [hCGS_def]; linarith
  have hle3 : K_fin / r₁ + 1 / r₁ + Wp ≤ C_GS := by rw [hCGS_def]; linarith
  have hle4 : K_fin / r₁ ≤ C_GS := by
    rw [hCGS_def]; linarith [show 0 ≤ K_fin + 1 / r₁ + Wp by positivity]
  exact ⟨hPp_bd.trans (mul_le_mul_of_nonneg_right hle1 hA_nn),
    hPm_bd.trans (mul_le_mul_of_nonneg_right hle1 hA_nn),
    hdr_rEθ_bd.trans (mul_le_mul_of_nonneg_right hle1 hA_nn),
    hdr_rB_bd.trans (mul_le_mul_of_nonneg_right hle1 hA_nn),
    hdr_Eθ_bd.trans (mul_le_mul_of_nonneg_right hle2 hA_nn),
    hdr_B_bd.trans (mul_le_mul_of_nonneg_right hle2 hA_nn),
    hdt_Eθ_bd.trans (mul_le_mul_of_nonneg_right hle3 hA_nn),
    hdt_B_bd.trans (mul_le_mul_of_nonneg_right hle4 hA_nn)⟩

/-- **Decoupled two-solution Glassey–Schaeffer $C^1$ estimate on $[0, T] \times [r_1, r_2]$**:
for any horizon $T > 0$, there exists a constant $C_{\mathrm{GS}} \ge 0$ depending **only** on
$(r_1, r_2, T, R_p, M_f, M_{E,\mathrm{in}}, M_{B,\mathrm{in}})$ such that for any two linear
Vlasov solutions $(f_1, f_2)$ supported in $\{\|p\| \le R_p\}$ and any azimuthal Maxwell solution
$(E_\theta, B)$ driven by $f_1 - f_2$, all first derivatives of $(P_\pm, r E_\theta, r B,
E_\theta, B)$ are bounded linearly by $M_{\mathrm{init}} + M_{\mathrm{bdy}} + M_{EB} + d_f +
d_{E,\mathrm{in}} + d_{B,\mathrm{in}}$ (without requiring any a priori bound on
$\partial_t B|_{\partial\Omega}$). -/
theorem glassey_schaeffer_deriv_char_bound {r₁ r₂ T Rp Mf ME_in MB_in : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hRp : 0 ≤ Rp)
    (hMf : 0 ≤ Mf) (hME : 0 ≤ ME_in) (hMB : 0 ≤ MB_in) :
    ∃ C_GS ≥ 0,
      ∀ {df dE_in dB_in M_EB M_init M_bdy_dt : ℝ}
        (_hdf : 0 ≤ df) (_hdE : 0 ≤ dE_in) (_hdB : 0 ≤ dB_in)
        (_hM_EB : 0 ≤ M_EB) (_hM_init : 0 ≤ M_init) (_hM_bdy : 0 ≤ M_bdy_dt)
        {Bext f₁_Er f₁_Eθ f₁_B f₂_Er f₂_Eθ f₂_B Eθ B : ℝ → ℝ → ℝ}
        {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ},
        IsVlasovSolutionOn r₁ r₂ T Bext f₁ f₁_Er f₁_Eθ f₁_B →
        IsVlasovSolutionOn r₁ r₂ T Bext f₂ f₂_Er f₂_Eθ f₂_B →
        IsAzimuthalMaxwellOn r₁ r₂ T (fun t r p ↦ f₁ t r p - f₂ t r p) Eθ B →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p| ≤ Mf) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p - f₂ t r p| ≤ df) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_Er t r| ≤ ME_in ∧ |f₂_Eθ t r| ≤ ME_in) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_B t r + Bext t r| ≤ MB_in) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
          |f₁_Er t r - f₂_Er t r| ≤ dE_in ∧ |f₁_Eθ t r - f₂_Eθ t r| ≤ dE_in) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₁_B t r - f₂_B t r| ≤ dB_in) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |Eθ t r| ≤ M_EB ∧ |B t r| ≤ M_EB) →
        (∀ s ∈ Icc r₁ r₂,
          |derivWithin (charPlus Eθ B 0) (Icc r₁ r₂) s| ≤ M_init ∧
          |derivWithin (charMinus Eθ B 0) (Icc r₁ r₂) s| ≤ M_init) →
        (∀ s ∈ Icc 0 T,
          |derivWithin (fun τ ↦ Eθ τ r₁) (Icc 0 T) s| ≤ M_bdy_dt ∧
          |derivWithin (fun τ ↦ Eθ τ r₂) (Icc 0 T) s| ≤ M_bdy_dt) →
        ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
          let A : ℝ := M_init + M_bdy_dt + M_EB + df + dE_in + dB_in
          |derivWithin (charPlus Eθ B t) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (charMinus Eθ B t) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (fun s ↦ s * B t s) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (Eθ t) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (B t) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T) t| ≤ C_GS * A ∧
          |derivWithin (fun τ ↦ B τ r) (Icc 0 T) t| ≤ C_GS * A := by
  obtain ⟨C_GS, hC_nn, hbound⟩ :=
    glassey_schaeffer_deriv_char_bound_uniform hr₁ hr hT hRp hMf hME hMB
  exact ⟨C_GS, hC_nn, fun hdf hdE hdB hM_EB hM_init hM_bdy ↦
    hbound hT le_rfl hdf hdE hdB hM_EB hM_init hM_bdy⟩

/-- **Short-time Glassey–Schaeffer difference bound** for Picard $C^0 \to C^1$ upgrades:
when two linear-Vlasov / azimuthal-Maxwell pairs match at $t = 0$ and on $\partial\Omega$
($M_{\mathrm{init}} = 0$, $M_{\mathrm{bdy}} = 0$), all first derivatives of
$(E_{\theta,1} - E_{\theta,2}, B_1 - B_2)$ are controlled purely by the $C^0$ differences
$(d_f, d_{E,\mathrm{in}}, d_{B,\mathrm{in}}, M_{EB})$ with a constant depending only on
$(r_1, r_2, T, R_p, M_f, M_{E,\mathrm{in}}, M_{B,\mathrm{in}})$. -/
theorem glassey_schaeffer_diff_bound {r₁ r₂ T Rp Mf ME_in MB_in : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hRp : 0 ≤ Rp)
    (hMf : 0 ≤ Mf) (hME : 0 ≤ ME_in) (hMB : 0 ≤ MB_in) :
    ∃ C_GS ≥ 0,
      ∀ {df dE_in dB_in M_EB : ℝ}
        (_hdf : 0 ≤ df) (_hdE : 0 ≤ dE_in) (_hdB : 0 ≤ dB_in) (_hM_EB : 0 ≤ M_EB)
        {Bext f₁_Er f₁_Eθ f₁_B f₂_Er f₂_Eθ f₂_B Eθ₁ B₁ Eθ₂ B₂ : ℝ → ℝ → ℝ}
        {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ},
        IsVlasovSolutionOn r₁ r₂ T Bext f₁ f₁_Er f₁_Eθ f₁_B →
        IsVlasovSolutionOn r₁ r₂ T Bext f₂ f₂_Er f₂_Eθ f₂_B →
        IsAzimuthalMaxwellOn r₁ r₂ T f₁ Eθ₁ B₁ →
        IsAzimuthalMaxwellOn r₁ r₂ T f₂ Eθ₂ B₂ →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p| ≤ Mf) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p - f₂ t r p| ≤ df) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_Er t r| ≤ ME_in ∧ |f₂_Eθ t r| ≤ ME_in) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_B t r + Bext t r| ≤ MB_in) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
          |f₁_Er t r - f₂_Er t r| ≤ dE_in ∧ |f₁_Eθ t r - f₂_Eθ t r| ≤ dE_in) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₁_B t r - f₂_B t r| ≤ dB_in) →
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |Eθ₁ t r - Eθ₂ t r| ≤ M_EB ∧ |B₁ t r - B₂ t r| ≤ M_EB) →
        (∀ s ∈ Icc r₁ r₂, Eθ₁ 0 s = Eθ₂ 0 s ∧ B₁ 0 s = B₂ 0 s) →
        (∀ s ∈ Icc 0 T, Eθ₁ s r₁ = Eθ₂ s r₁ ∧ Eθ₁ s r₂ = Eθ₂ s r₂) →
        ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
          let A : ℝ := M_EB + df + dE_in + dB_in
          |derivWithin (fun s ↦ Eθ₁ t s - Eθ₂ t s) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (fun s ↦ B₁ t s - B₂ t s) (Icc r₁ r₂) r| ≤ C_GS * A ∧
          |derivWithin (fun τ ↦ Eθ₁ τ r - Eθ₂ τ r) (Icc 0 T) t| ≤ C_GS * A ∧
          |derivWithin (fun τ ↦ B₁ τ r - B₂ τ r) (Icc 0 T) t| ≤ C_GS * A := by
  obtain ⟨C_GS, hC_nn, hbound⟩ :=
    glassey_schaeffer_deriv_char_bound hr₁ hr hT hRp hMf hME hMB
  refine ⟨C_GS, hC_nn, fun {df dE_in dB_in M_EB} hdf hdE hdB hM_EB Bext f₁_Er f₁_Eθ f₁_B f₂_Er
      f₂_Eθ f₂_B Eθ₁ B₁ Eθ₂ B₂ f₁ f₂ hv₁ hv₂ hm₁ hm₂ hsupp₁ hsupp₂ hbd_f₁ hbd_df hbd_E₂
      hbd_B₂ hbd_dE hbd_dB hEB_bd hinit_eq hbdy_eq t ht r hr_m ↦ ?_⟩
  have hv₁_r := hv₁; have hv₂_r := hv₂
  rw [isVlasovSolutionOn_def] at hv₁_r hv₂_r
  have hm_sub := isAzimuthalMaxwellOn_sub hr hT hRp hv₁_r.1.continuousOn hv₂_r.1.continuousOn
    hsupp₁ hsupp₂ hm₁ hm₂
  have hinit_zero : ∀ s ∈ Icc r₁ r₂,
      |derivWithin (charPlus (fun τ y ↦ Eθ₁ τ y - Eθ₂ τ y) (fun τ y ↦ B₁ τ y - B₂ τ y) 0)
        (Icc r₁ r₂) s| ≤ 0 ∧
      |derivWithin (charMinus (fun τ y ↦ Eθ₁ τ y - Eθ₂ τ y) (fun τ y ↦ B₁ τ y - B₂ τ y) 0)
        (Icc r₁ r₂) s| ≤ 0 := fun s hs ↦ by
    have hzp : EqOn (charPlus (fun τ y ↦ Eθ₁ τ y - Eθ₂ τ y) (fun τ y ↦ B₁ τ y - B₂ τ y) 0)
        (fun _ ↦ 0) (Icc r₁ r₂) := fun y hy ↦ by
      rw [charPlus_apply, sub_eq_zero.mpr (hinit_eq y hy).1, sub_eq_zero.mpr (hinit_eq y hy).2]
      ring
    have hzm : EqOn (charMinus (fun τ y ↦ Eθ₁ τ y - Eθ₂ τ y) (fun τ y ↦ B₁ τ y - B₂ τ y) 0)
        (fun _ ↦ 0) (Icc r₁ r₂) := fun y hy ↦ by
      rw [charMinus_apply, sub_eq_zero.mpr (hinit_eq y hy).1, sub_eq_zero.mpr (hinit_eq y hy).2]
      ring
    have hconst_d : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc r₁ r₂) s = 0 :=
      (hasDerivWithinAt_const s (Icc r₁ r₂) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hr s hs)
    rw [derivWithin_congr hzp (hzp hs), derivWithin_congr hzm (hzm hs), hconst_d, abs_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hbdy_zero : ∀ s ∈ Icc 0 T,
      |derivWithin (fun τ ↦ Eθ₁ τ r₁ - Eθ₂ τ r₁) (Icc 0 T) s| ≤ 0 ∧
      |derivWithin (fun τ ↦ Eθ₁ τ r₂ - Eθ₂ τ r₂) (Icc 0 T) s| ≤ 0 := fun s hs ↦ by
    have hz1 : EqOn (fun τ ↦ Eθ₁ τ r₁ - Eθ₂ τ r₁) (fun _ ↦ 0) (Icc 0 T) :=
      fun τ hτ ↦ sub_eq_zero.mpr (hbdy_eq τ hτ).1
    have hz2 : EqOn (fun τ ↦ Eθ₁ τ r₂ - Eθ₂ τ r₂) (fun _ ↦ 0) (Icc 0 T) :=
      fun τ hτ ↦ sub_eq_zero.mpr (hbdy_eq τ hτ).2
    have hconst_d : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T) s = 0 :=
      (hasDerivWithinAt_const s (Icc 0 T) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hT s hs)
    rw [derivWithin_congr hz1 (hz1 hs), derivWithin_congr hz2 (hz2 hs), hconst_d, abs_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hres := hbound (df := df) (dE_in := dE_in) (dB_in := dB_in) (M_EB := M_EB)
    (M_init := 0) (M_bdy_dt := 0) hdf hdE hdB hM_EB le_rfl le_rfl hv₁ hv₂ hm_sub
    hsupp₁ hsupp₂ hbd_f₁ hbd_df hbd_E₂ hbd_B₂ hbd_dE hbd_dB hEB_bd hinit_zero hbdy_zero t ht r hr_m
  dsimp only at hres
  have hA_eq : 0 + 0 + M_EB + df + dE_in + dB_in = M_EB + df + dE_in + dB_in := by ring
  rw [hA_eq] at hres
  exact ⟨hres.2.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩

/-! ### 2. Monotonicity helpers and Lemma 5.1 -/

private lemma radialMassL1_nonneg {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (f₀ : ℝ → Vec2 → ℝ) :
    0 ≤ radialMassL1 r₁ r₂ f₀ := by
  rw [radialMassL1_apply]
  exact intervalIntegral.integral_nonneg hr fun r hr_m ↦
    MeasureTheory.integral_nonneg fun p ↦ mul_nonneg (hr₁.trans hr_m.1) (abs_nonneg _)

private lemma radialEnergyL1_nonneg {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (f₀ : ℝ → Vec2 → ℝ) :
    0 ≤ radialEnergyL1 r₁ r₂ f₀ := by
  rw [radialEnergyL1_apply]
  exact intervalIntegral.integral_nonneg hr fun r hr_m ↦
    MeasureTheory.integral_nonneg fun p ↦
      mul_nonneg (mul_nonneg (hr₁.trans hr_m.1) (MeasureTheory.lorentzFactor_pos p).le)
        (abs_nonneg _)

private lemma supNormIcc_mono_of_continuousOn {g : ℝ → ℝ} {T s t : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    supNormIcc g 0 s ≤ supNormIcc g 0 t := by
  refine csSup_le ⟨|g 0|, 0, ⟨le_rfl, hs.1⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact le_supNormIcc_of_continuousOn (hg.mono (Icc_subset_Icc_right ht.2)) ⟨hx.1, hx.2.trans hst⟩

private lemma boundarySupNorm_mono_of_continuousOn {r₁ r₂ T s t : ℝ} {Eb : ℝ → ℝ → ℝ}
    (hEb1 : ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 T))
    (hEb2 : ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 T))
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    boundarySupNorm r₁ r₂ Eb s ≤ boundarySupNorm r₁ r₂ Eb t :=
  max_le_max (supNormIcc_mono_of_continuousOn hEb1 hs ht hst)
    (supNormIcc_mono_of_continuousOn hEb2 hs ht hst)

private lemma fieldGrowthRate_mono_of_continuousOn {r₁ r₂ T s t : ℝ} {Eb : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hEb1 : ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 T))
    (hEb2 : ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 T))
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    fieldGrowthRate r₁ r₂ Eb s ≤ fieldGrowthRate r₁ r₂ Eb t := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hbn := boundarySupNorm_mono_of_continuousOn hEb1 hEb2 hs ht hst
  have hbn_nn := boundarySupNorm_nonneg r₁ r₂ Eb hs.1
  have hN : ((⌈s / (r₂ - r₁)⌉₊ : ℕ) : ℝ) ≤ ((⌈t / (r₂ - r₁)⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right hst (sub_pos.mpr hr).le)
  have hN_nn : (0 : ℝ) ≤ (⌈s / (r₂ - r₁)⌉₊ : ℕ) := Nat.cast_nonneg _
  rw [fieldGrowthRate_apply, fieldGrowthRate_apply]
  gcongr

private lemma totalFieldAmp_nonneg_of_data {r₁ r₂ lam t : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (ht : 0 ≤ t) (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ) (Eb : ℝ → ℝ → ℝ) :
    0 ≤ totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hm_nn := radialMassL1_nonneg hr₁.le hr.le f₀
  have he_nn := radialEnergyL1_nonneg hr₁.le hr.le f₀
  have hEθ_nn := supNormIcc_nonneg (g := Eθ₀) hr.le
  have hB_nn := supNormIcc_nonneg (g := B₀) hr.le
  have hbn_nn := boundarySupNorm_nonneg r₁ r₂ Eb ht
  have hEr_nn : 0 ≤ radialFieldBound r₁ r₂ lam f₀ := by
    rw [radialFieldBound_apply]; positivity
  have hN_nn : (0 : ℝ) ≤ (⌈t / (r₂ - r₁)⌉₊ : ℕ) := Nat.cast_nonneg _
  rw [totalFieldAmp_apply, fieldGrowthAmp_apply]
  positivity

private lemma totalFieldAmp_mono_of_continuousOn {r₁ r₂ lam T s t : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ) {Eb : ℝ → ℝ → ℝ}
    (hEb1 : ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 T))
    (hEb2 : ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 T))
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s ≤ totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hm_nn := radialMassL1_nonneg hr₁.le hr.le f₀
  have he_nn := radialEnergyL1_nonneg hr₁.le hr.le f₀
  have hEθ_nn := supNormIcc_nonneg (g := Eθ₀) hr.le
  have hB_nn := supNormIcc_nonneg (g := B₀) hr.le
  have hbn_nn := boundarySupNorm_nonneg r₁ r₂ Eb hs.1
  have hEr_nn : 0 ≤ radialFieldBound r₁ r₂ lam f₀ := by
    rw [radialFieldBound_apply]; positivity
  have hbn := boundarySupNorm_mono_of_continuousOn hEb1 hEb2 hs ht hst
  have hN : ((⌈s / (r₂ - r₁)⌉₊ : ℕ) : ℝ) ≤ ((⌈t / (r₂ - r₁)⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right hst (sub_pos.mpr hr).le)
  have hN_nn : (0 : ℝ) ≤ (⌈s / (r₂ - r₁)⌉₊ : ℕ) := Nat.cast_nonneg _
  rw [totalFieldAmp_apply, totalFieldAmp_apply, fieldGrowthAmp_apply, fieldGrowthAmp_apply]
  gcongr

private lemma compact_momentum_support_of_growth {r₁ r₂ δ δ₀ M₀ T T' lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hT' : 0 < T') (hT'_le : T' ≤ T)
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hEb1 : ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 T))
    (hEb2 : ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 T))
    (hEB : ∀ s ∈ Icc 0 T', ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
      |B τ r| ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ))
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T' lam f₀ Eθ₀ B₀ Eb
      (externalMagField r₁ r₂ ψext) f Er Eθ B)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀) :
    let Rp : ℝ := M₀ + 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb T *
      Real.exp (fieldGrowthRate r₁ r₂ Eb T * T) / fieldGrowthRate r₁ r₂ Eb T
    ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0 := by
  intro Rp t ht r hr_m p hp
  by_contra hf_ne
  obtain ⟨R, P, hchar, _, hPt, hconst⟩ :=
    exists_backward_characteristic_of_vlasov_ne_zero hr₁ hr hψext.2.1 hibvp ht hr_m hf_ne
  have hf0_ne : f₀ (R 0) (P 0) ≠ 0 := by
    have h0 := hconst 0 (left_mem_Icc.mpr ht.1)
    rw [hibvp.2.2.1 (R 0) (hchar 0 (left_mem_Icc.mpr ht.1)).1 (P 0)] at h0
    exact h0 ▸ hf_ne
  have hP0_le : ‖P 0‖ ≤ M₀ := (hsupp₀ (R 0) (P 0) hf0_ne).2
  have hCrate_pos : 0 < fieldGrowthRate r₁ r₂ Eb T := fieldGrowthRate_pos hr₁ hr Eb hT.le
  have hCamp_nn : 0 ≤ totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb T :=
    totalFieldAmp_nonneg_of_data hr₁ hr hT.le f₀ Eθ₀ B₀ Eb
  have hCamp_le : totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb T' ≤
      totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb T :=
    totalFieldAmp_mono_of_continuousOn hr₁ hr f₀ Eθ₀ B₀ hEb1 hEb2 ⟨hT'.le, hT'_le⟩
      (right_mem_Icc.mpr hT.le) hT'_le
  have hCrate_le : fieldGrowthRate r₁ r₂ Eb T' ≤ fieldGrowthRate r₁ r₂ Eb T :=
    fieldGrowthRate_mono_of_continuousOn hr₁ hr hEb1 hEb2 ⟨hT'.le, hT'_le⟩
      (right_mem_Icc.mpr hT.le) hT'_le
  have hp_bd := characteristic_momentum_bound_four ht.1 hCrate_pos hCamp_nn hchar
    (fun τ hτ ↦ by
      have hEτ := (hEB T' (right_mem_Icc.mpr hT'.le) τ ⟨hτ.1, hτ.2.trans ht.2⟩
        (R τ) (hchar τ hτ).1).1
      have hexp : Real.exp (fieldGrowthRate r₁ r₂ Eb T' * τ) ≤
          Real.exp (fieldGrowthRate r₁ r₂ Eb T * τ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCrate_le hτ.1)
      exact hEτ.trans (mul_le_mul hCamp_le hexp (Real.exp_pos _).le hCamp_nn))
    t (right_mem_Icc.mpr ht.1)
  have hexp_T : Real.exp (fieldGrowthRate r₁ r₂ Eb T * t) ≤
      Real.exp (fieldGrowthRate r₁ r₂ Eb T * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hT'_le) hCrate_pos.le)
  have htail_le : 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb T *
      Real.exp (fieldGrowthRate r₁ r₂ Eb T * t) / fieldGrowthRate r₁ r₂ Eb T ≤
      4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb T *
        Real.exp (fieldGrowthRate r₁ r₂ Eb T * T) / fieldGrowthRate r₁ r₂ Eb T := by
    gcongr
  rw [hPt] at hp_bd
  dsimp [Rp] at hp
  linarith

private lemma externalMagField_bound_on_rect {r₁ r₂ T : ℝ} {ψext : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hψ_c2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ψext q.1 q.2) (Ici 0 ×ˢ Icc r₁ r₂)) :
    ∃ MB_ext ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |externalMagField r₁ r₂ ψext t r| ≤ MB_ext := by
  have hsub : Icc 0 T ×ˢ Icc r₁ r₂ ⊆ Ici 0 ×ˢ Icc r₁ r₂ := fun _ hq ↦ ⟨hq.1.1, hq.2⟩
  have hψ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.2 * ψext q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    contDiffOn_snd.mul ((hψ_c2.of_le one_le_two).mono hsub)
  have hdr_c : ContinuousOn (fun q : ℝ × ℝ ↦ derivWithin (fun s ↦ s * ψext q.1 s) (Icc r₁ r₂) q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) :=
    continuousOn_derivWithin_snd_of_contDiffOn_prod (u := fun τ s ↦ s * ψext τ s) hT hr hψ_c1
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hdr_c
  refine ⟨max M 0 / r₁, by positivity, fun t ht r hr_m ↦ ?_⟩
  rw [externalMagField_apply, abs_mul, abs_div, abs_one, abs_of_pos (hr₁.trans_le hr_m.1),
    one_div_mul_eq_div]
  have hnum : |derivWithin (fun s ↦ s * ψext t s) (Icc r₁ r₂) r| ≤ max M 0 :=
    (Real.norm_eq_abs _ ▸ hM (t, r) ⟨ht, hr_m⟩).trans (le_max_left _ _)
  exact div_le_div₀ (by positivity) hnum hr₁ hr_m.1

/-- **Uniform Lemma 5.1 (`\label{sec:derivatives}`)**: the $C^1$ field derivative bound $C_T$ on
$(\partial_r(r E_\theta), \partial_r(r B), \partial_r E_\theta, \partial_r B, \partial_t E_\theta,
\partial_t B)$ depends **only** on $(r_1, r_2, \delta, \delta_0, M_0, T, \lambda)$, $f^0$,
$\psi_{\mathrm{ext}}$, $E_\theta^0$, $B^0$, and $E_\theta^b$, and applies uniformly to any
classical IBVP solution on any sub-horizon $[0, T'] \subseteq [0, T]$. -/
theorem deriv_rEθ_and_rB_bound_uniform {r₁ r₂ δ δ₀ M₀ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hT : 0 < T) (hM₀ : 0 ≤ M₀)
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hEθ₀_c1 : ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂)) (hB₀_c1 : ContDiffOn ℝ 1 B₀ (Icc r₁ r₂))
    (hEb₁_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Icc 0 T))
    (hEb₂_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Icc 0 T)) :
    ∃ C_T ≥ 0, ∀ {T' : ℝ} (_hT' : 0 < T') (_hT'_le : T' ≤ T)
      {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ},
      (∀ s ∈ Icc 0 T', ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
        Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
          totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
        |B τ r| ≤
          totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ)) →
      IsVlasovMaxwellIBVPOn r₁ r₂ T' lam f₀ Eθ₀ B₀ Eb
        (externalMagField r₁ r₂ ψext) f Er Eθ B →
      HasInitialSupport r₁ r₂ δ₀ M₀ f₀ →
      ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
        |derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r| ≤ C_T ∧
        |derivWithin (fun s ↦ s * B t s) (Icc r₁ r₂) r| ≤ C_T ∧
        |derivWithin (Eθ t) (Icc r₁ r₂) r| ≤ C_T ∧
        |derivWithin (B t) (Icc r₁ r₂) r| ≤ C_T ∧
        |derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T') t| ≤ C_T ∧
        |derivWithin (fun τ ↦ B τ r) (Icc 0 T') t| ≤ C_T := by
  have hr : r₁ < r₂ := by linarith
  have hT_nn : 0 ≤ T := hT.le
  set C_rate : ℝ := fieldGrowthRate r₁ r₂ Eb T
  set C_amp : ℝ := totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb T
  have hCrate_pos : 0 < C_rate := fieldGrowthRate_pos hr₁ hr Eb hT_nn
  have hCamp_nn : 0 ≤ C_amp := totalFieldAmp_nonneg_of_data hr₁ hr hT_nn f₀ Eθ₀ B₀ Eb
  set Rp : ℝ := M₀ + 4 * C_amp * Real.exp (C_rate * T) / C_rate
  have hRp_nn : 0 ≤ Rp := by dsimp [Rp]; positivity
  set M_EB : ℝ := C_amp * Real.exp (C_rate * T)
  have hMEB_nn : 0 ≤ M_EB := by dsimp [M_EB]; positivity
  set Mf : ℝ := max (initialVlasovSup r₁ r₂ f₀) 0
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  obtain ⟨MB_ext, hMBext_nn, hBext_bd⟩ := externalMagField_bound_on_rect hr₁ hr hT hψext.2.1
  have hPp0_c1 : ContDiffOn ℝ 1 (fun s ↦ s * (Eθ₀ s + B₀ s)) (Icc r₁ r₂) :=
    contDiffOn_id.mul (hEθ₀_c1.add hB₀_c1)
  have hPm0_c1 : ContDiffOn ℝ 1 (fun s ↦ s * (Eθ₀ s - B₀ s)) (Icc r₁ r₂) :=
    contDiffOn_id.mul (hEθ₀_c1.sub hB₀_c1)
  have hPp0_dc : ContinuousOn (derivWithin (fun s ↦ s * (Eθ₀ s + B₀ s)) (Icc r₁ r₂)) (Icc r₁ r₂) :=
    (ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_continuousOn
      (hPp0_c1.continuousOn_fderivWithin (uniqueDiffOn_Icc hr) le_rfl) |>.congr fun s hs ↦
        (hPp0_c1.differentiableOn one_ne_zero s hs).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hr s hs) |>.symm
  have hPm0_dc : ContinuousOn (derivWithin (fun s ↦ s * (Eθ₀ s - B₀ s)) (Icc r₁ r₂)) (Icc r₁ r₂) :=
    (ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_continuousOn
      (hPm0_c1.continuousOn_fderivWithin (uniqueDiffOn_Icc hr) le_rfl) |>.congr fun s hs ↦
        (hPm0_c1.differentiableOn one_ne_zero s hs).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hr s hs) |>.symm
  obtain ⟨Mp0, hMp0⟩ := isCompact_Icc.exists_bound_of_continuousOn hPp0_dc
  obtain ⟨Mm0, hMm0⟩ := isCompact_Icc.exists_bound_of_continuousOn hPm0_dc
  set M_init : ℝ := max (max Mp0 Mm0) 0
  have hMinit_nn : 0 ≤ M_init := le_max_right _ _
  have hEb1_dc : ContinuousOn (derivWithin (fun τ ↦ Eb τ r₁) (Icc 0 T)) (Icc 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_continuousOn
      (hEb₁_c1.continuousOn_fderivWithin (uniqueDiffOn_Icc hT) le_rfl) |>.congr fun s hs ↦
        (hEb₁_c1.differentiableOn one_ne_zero s hs).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hT s hs) |>.symm
  have hEb2_dc : ContinuousOn (derivWithin (fun τ ↦ Eb τ r₂) (Icc 0 T)) (Icc 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_continuousOn
      (hEb₂_c1.continuousOn_fderivWithin (uniqueDiffOn_Icc hT) le_rfl) |>.congr fun s hs ↦
        (hEb₂_c1.differentiableOn one_ne_zero s hs).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hT s hs) |>.symm
  obtain ⟨Mb1, hMb1⟩ := isCompact_Icc.exists_bound_of_continuousOn hEb1_dc
  obtain ⟨Mb2, hMb2⟩ := isCompact_Icc.exists_bound_of_continuousOn hEb2_dc
  set M_bdy_dt : ℝ := max (max Mb1 Mb2) 0
  have hMbdy_nn : 0 ≤ M_bdy_dt := le_max_right _ _
  obtain ⟨C_GS, hCGS_nn, hGS⟩ :=
    glassey_schaeffer_deriv_char_bound_uniform hr₁ hr hT hRp_nn hMf_nn zero_le_one hMBext_nn
  set A : ℝ := M_init + M_bdy_dt + M_EB + Mf + M_EB + M_EB
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C_GS * A, mul_nonneg hCGS_nn hA_nn, ?_⟩
  intro T' hT' hT'_le f Er Eθ B hEB hibvp hsupp₀
  have hT'_nn : 0 ≤ T' := hT'.le
  have hEB_uni : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      |Er t r| ≤ M_EB ∧ |Eθ t r| ≤ M_EB ∧ |B t r| ≤ M_EB := fun t ht r hr_m ↦ by
    obtain ⟨hE_t, hB_t⟩ := hEB T' (right_mem_Icc.mpr hT'_nn) t ht r hr_m
    have hCamp_le := totalFieldAmp_mono_of_continuousOn (lam := lam) hr₁ hr f₀ Eθ₀ B₀
      hEb₁_c1.continuousOn hEb₂_c1.continuousOn ⟨hT'_nn, hT'_le⟩ (right_mem_Icc.mpr hT_nn) hT'_le
    have hCrate_le := fieldGrowthRate_mono_of_continuousOn hr₁ hr
      hEb₁_c1.continuousOn hEb₂_c1.continuousOn ⟨hT'_nn, hT'_le⟩ (right_mem_Icc.mpr hT_nn) hT'_le
    have hexp_le : Real.exp (fieldGrowthRate r₁ r₂ Eb T' * t) ≤ Real.exp (C_rate * T) :=
      Real.exp_le_exp.mpr (calc fieldGrowthRate r₁ r₂ Eb T' * t
          ≤ C_rate * t := mul_le_mul_of_nonneg_right hCrate_le ht.1
        _ ≤ C_rate * T := mul_le_mul_of_nonneg_left (ht.2.trans hT'_le) hCrate_pos.le)
    have hM_le : totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb T' *
        Real.exp (fieldGrowthRate r₁ r₂ Eb T' * t) ≤ M_EB :=
      mul_le_mul hCamp_le hexp_le (Real.exp_pos _).le hCamp_nn
    have hle_Er : |Er t r| ≤ Real.sqrt (Er t r ^ 2 + Eθ t r ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Eθ t r)])
    have hle_Eθ : |Eθ t r| ≤ Real.sqrt (Er t r ^ 2 + Eθ t r ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Er t r)])
    exact ⟨hle_Er.trans (hE_t.trans hM_le), hle_Eθ.trans (hE_t.trans hM_le), hB_t.trans hM_le⟩
  have hsupp_f := compact_momentum_support_of_growth hr₁ hr hT hT' hT'_le hψext
    hEb₁_c1.continuousOn hEb₂_c1.continuousOn hEB hibvp hsupp₀
  have hMf_bd : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f t r p| ≤ Mf := fun t ht r hr_m p ↦
    (vlasov_abs_le_initial_sup hr₁ hr hT'_nn hψext.2.1 hibvp hsupp₀ ht hr_m p).trans
      (le_max_left _ _)
  have hv0 : IsVlasovSolutionOn r₁ r₂ T' (externalMagField r₁ r₂ ψext)
      (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    rw [isVlasovSolutionOn_def]
    refine ⟨contDiffOn_const, fun t _ r _ p ↦ ?_⟩
    simp only [derivWithin_fun_const, fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero,
      add_zero]
  have hm_sub : IsAzimuthalMaxwellOn r₁ r₂ T' (fun t r p ↦ f t r p - 0) Eθ B := by
    simpa only [sub_zero] using isAzimuthalMaxwellOn_of_maxwell hibvp.2.1
  have hinit_bd : ∀ s ∈ Icc r₁ r₂,
      |derivWithin (charPlus Eθ B 0) (Icc r₁ r₂) s| ≤ M_init ∧
      |derivWithin (charMinus Eθ B 0) (Icc r₁ r₂) s| ≤ M_init := fun s hs ↦ by
    have hqp : EqOn (charPlus Eθ B 0) (fun y ↦ y * (Eθ₀ y + B₀ y)) (Icc r₁ r₂) := fun y hy ↦ by
      rw [charPlus_apply, hibvp.2.2.2.1 y hy, hibvp.2.2.2.2.1 y hy]; ring
    have hqm : EqOn (charMinus Eθ B 0) (fun y ↦ y * (Eθ₀ y - B₀ y)) (Icc r₁ r₂) := fun y hy ↦ by
      rw [charMinus_apply, hibvp.2.2.2.1 y hy, hibvp.2.2.2.2.1 y hy]; ring
    rw [derivWithin_congr hqp (hqp hs), derivWithin_congr hqm (hqm hs)]
    exact ⟨(Real.norm_eq_abs _ ▸ hMp0 s hs).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (Real.norm_eq_abs _ ▸ hMm0 s hs).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hbdy_dt_bd : ∀ s ∈ Icc 0 T',
      |derivWithin (fun τ ↦ Eθ τ r₁) (Icc 0 T') s| ≤ M_bdy_dt ∧
      |derivWithin (fun τ ↦ Eθ τ r₂) (Icc 0 T') s| ≤ M_bdy_dt := fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hT'_le⟩
    have he1 : EqOn (fun τ ↦ Eθ τ r₁) (fun τ ↦ Eb τ r₁) (Icc 0 T') :=
      fun τ hτ ↦ (hibvp.2.2.2.2.2.2.1 τ hτ).1
    have he2 : EqOn (fun τ ↦ Eθ τ r₂) (fun τ ↦ Eb τ r₂) (Icc 0 T') :=
      fun τ hτ ↦ (hibvp.2.2.2.2.2.2.1 τ hτ).2
    have hd1 : derivWithin (fun τ ↦ Eb τ r₁) (Icc 0 T') s =
        derivWithin (fun τ ↦ Eb τ r₁) (Icc 0 T) s :=
      ((hEb₁_c1.differentiableOn one_ne_zero s hsT).hasDerivWithinAt.mono
        (Icc_subset_Icc_right hT'_le)).derivWithin (uniqueDiffOn_Icc hT' s hs)
    have hd2 : derivWithin (fun τ ↦ Eb τ r₂) (Icc 0 T') s =
        derivWithin (fun τ ↦ Eb τ r₂) (Icc 0 T) s :=
      ((hEb₂_c1.differentiableOn one_ne_zero s hsT).hasDerivWithinAt.mono
        (Icc_subset_Icc_right hT'_le)).derivWithin (uniqueDiffOn_Icc hT' s hs)
    rw [derivWithin_congr he1 (he1 hs), derivWithin_congr he2 (he2 hs), hd1, hd2]
    exact ⟨(Real.norm_eq_abs _ ▸ hMb1 s hsT).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (Real.norm_eq_abs _ ▸ hMb2 s hsT).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hres := hGS hT' hT'_le hMf_nn hMEB_nn hMEB_nn hMEB_nn hMinit_nn hMbdy_nn
    hibvp.1 hv0 hm_sub hsupp_f (fun _ _ _ _ _ _ ↦ rfl) hMf_bd
    (fun t ht r hr_m p ↦ by simpa only [sub_zero] using hMf_bd t ht r hr_m p)
    (fun _ _ _ _ ↦ by norm_num)
    (fun t ht r hr_m ↦ by simpa only [zero_add] using hBext_bd t ⟨ht.1, ht.2.trans hT'_le⟩ r hr_m)
    (fun t ht r hr_m ↦ by
      simpa only [sub_zero] using ⟨(hEB_uni t ht r hr_m).1, (hEB_uni t ht r hr_m).2.1⟩)
    (fun t ht r hr_m ↦ by simpa only [sub_zero] using (hEB_uni t ht r hr_m).2.2)
    (fun t ht r hr_m ↦ ⟨(hEB_uni t ht r hr_m).2.1, (hEB_uni t ht r hr_m).2.2⟩)
    hinit_bd hbdy_dt_bd
  intro t ht r hr_m
  have hpt := hres t ht r hr_m
  dsimp only at hpt
  exact ⟨hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2.1, hpt.2.2.2.2.2.1,
    hpt.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2⟩

/-- **Lemma 5.1 (`\label{sec:derivatives}`)**: for any classical IBVP solution `(f, Er, Eθ, B)`
satisfying the electromagnetic field growth bound `hEB` and compact initial support `hsupp₀`, the
first derivatives of `(r Eθ, r B, Eθ, B)` are bounded uniformly on `[0, T] × [r₁, r₂]`. -/
theorem deriv_rEθ_and_rB_bound {r₁ r₂ δ δ₀ M₀ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hT : 0 < T) (hM₀ : 0 ≤ M₀)
    (hEB : ∀ s ∈ Icc 0 T, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
      |B τ r| ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ))
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb
      (externalMagField r₁ r₂ ψext) f Er Eθ B)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hEθ₀_c1 : ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂)) (hB₀_c1 : ContDiffOn ℝ 1 B₀ (Icc r₁ r₂)) :
    ∃ C_T ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      |derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r| ≤ C_T ∧
      |derivWithin (fun s ↦ s * B t s) (Icc r₁ r₂) r| ≤ C_T ∧
      |derivWithin (Eθ t) (Icc r₁ r₂) r| ≤ C_T ∧
      |derivWithin (B t) (Icc r₁ r₂) r| ≤ C_T ∧
      |derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T) t| ≤ C_T ∧
      |derivWithin (fun τ ↦ B τ r) (Icc 0 T) t| ≤ C_T := by
  have hr : r₁ < r₂ := by linarith
  have hEb1_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Icc 0 T) :=
    (hibvp.2.1.2.1.comp (contDiffOn_id.prodMk contDiffOn_const)
      fun τ hτ ↦ ⟨hτ, left_mem_Icc.mpr hr.le⟩).congr (f₁ := fun τ ↦ Eb τ r₁)
      fun τ hτ ↦ (hibvp.2.2.2.2.2.2.1 τ hτ).1.symm
  have hEb2_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Icc 0 T) :=
    (hibvp.2.1.2.1.comp (contDiffOn_id.prodMk contDiffOn_const)
      fun τ hτ ↦ ⟨hτ, right_mem_Icc.mpr hr.le⟩).congr (f₁ := fun τ ↦ Eb τ r₂)
      fun τ hτ ↦ (hibvp.2.2.2.2.2.2.1 τ hτ).2.symm
  obtain ⟨C_T, hC_nn, hbound⟩ := deriv_rEθ_and_rB_bound_uniform hr₁ hδ hδ₀ hδ₀_lt hT hM₀
    hψext hEθ₀_c1 hB₀_c1 hEb1_c1 hEb2_c1
  exact ⟨C_T, hC_nn, hbound hT le_rfl hEB hibvp hsupp₀⟩

end Papers.arxiv_2111_04583
