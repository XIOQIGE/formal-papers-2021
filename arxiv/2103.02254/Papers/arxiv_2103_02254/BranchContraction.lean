/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mayer, Mariusz Urbański, "The exact
   value of Hausdorff dimension of escaping sets of class $${\mathcal {B}}$$ meromorphic
   functions", arXiv:2103.02254, https://arxiv.org/abs/2103.02254, DOI:
   https://doi.org/10.1007/s00039-021-00582-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AnnulusDistortion.Koebe
public import Papers.arxiv_2103_02254.ConeDesingularization

/-!
# Desingularized Branches, 3-Step Contractions, and Uniform Koebe Distortion (Section 5.2–5.3)

This module formalizes the branch derivative bounds, 3-step contractions, and uniform nested-disk
Koebe distortion of Section 5.2–5.3 of Volker Mayer and Mariusz Urbański, *The exact value of
Hausdorff dimension of escaping sets of class $\mathcal{B}$ meromorphic functions*
(`main.tex`):

* `desingBranch`, `desingBranch_props`: desingularized inverse branches
  $\varphi = u_*^{-1} \circ g \circ u$ on $\Omega$.
* `norm_deriv_desingBranch_bounds` (**Lemma 5.3**): single-step derivative bounds.
* `norm_deriv_threeStepBranch_bounds` and `norm_deriv_threeStepBranch_le_quarter`
  (**Lemma 5.4**): 3-step composition bounds and uniform `≤ 1 / 4` contraction.
* `norm_deriv_comp_threeStep_le` (**Lemma 5.5**): uniform Koebe distortion for arbitrary
  compositions of 3-step branches via `Complex.exists_koebe_distortion_of_nested_conformalDisk`.

## Main declarations

* `desingBranch`, `desingBranch_props`
* `norm_deriv_desingBranch_bounds`
* `norm_deriv_threeStepBranch_bounds`, `norm_deriv_threeStepBranch_le_quarter`
* `exists_conformalDisk_nest_of_poleTract`, `norm_deriv_comp_threeStep_le`

## Source correspondence

Corresponds to `main.tex` Sections 5.2–5.3:
* Lemma `\ref{26}` (`norm_deriv_desingBranch_bounds`),
* Lemma `\ref{30}` (`norm_deriv_threeStepBranch_bounds`,
  `norm_deriv_threeStepBranch_le_quarter`),
* Lemma `\ref{30'}` (`norm_deriv_comp_threeStep_le`).
-/

@[expose] public section

namespace Papers.arxiv_2103_02254

open Dynamics Filter MeasureTheory Metric Set Topology ValueDistribution
open scoped ENNReal NNReal Real

/-! ### Desingularized Branches, 3-Step Contractions, and Uniform Distortion -/

section DesingularizedBranches

/-- Desingularized inverse branch $\varphi := u_*^{-1} \circ g \circ u$ on $\Omega$. -/
noncomputable def desingBranch (θ₀ : ℝ) (M : ℕ) (g : ℂ → ℂ) : ℂ → ℂ :=
  desingInv θ₀ M ∘ g ∘ desingPow M

/-- Definitional formula for `desingBranch`. -/
theorem desingBranch_def (θ₀ : ℝ) (M : ℕ) (g : ℂ → ℂ) :
    desingBranch θ₀ M g = desingInv θ₀ M ∘ g ∘ desingPow M := rfl

/-- Evaluation formula for `desingBranch`. -/
@[simp, grind =]
theorem desingBranch_apply (θ₀ : ℝ) (M : ℕ) (g : ℂ → ℂ) (ξ : ℂ) :
    desingBranch θ₀ M g ξ = desingInv θ₀ M (g (desingPow M ξ)) := rfl


private lemma norm_desingPow_eq {M : ℕ} {ξ : ℂ} :
    ‖desingPow M ξ‖ = (‖ξ‖ ^ M)⁻¹ := by
  simp [desingPow_apply]

private lemma hasDerivAt_desingPow {M : ℕ} {ξ : ℂ} (hξ : ξ ≠ 0) :
    HasDerivAt (desingPow M) (-(M : ℂ) * ξ ^ (M - 1) / (ξ ^ M) ^ 2) ξ := by
  have hd : HasDerivAt (fun ζ : ℂ ↦ ζ ^ M) ((M : ℂ) * ξ ^ (M - 1)) ξ := by
    simpa using hasDerivAt_pow M ξ
  have hinv := hd.inv (pow_ne_zero M hξ)
  refine hinv.congr_deriv ?_
  ring

private lemma norm_deriv_desingPow {M : ℕ} (hM : 1 ≤ M) {ξ : ℂ} (hξ : ξ ≠ 0) :
    ‖deriv (desingPow M) ξ‖ = (M : ℝ) / ‖ξ‖ ^ (M + 1) := by
  rw [(hasDerivAt_desingPow hξ).deriv, norm_div, norm_mul, norm_neg, Complex.norm_natCast,
    norm_pow, norm_pow, norm_pow]
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hexp : 2 * M = (M - 1) + (M + 1) := by omega
  have hpow_eq : (‖ξ‖ ^ M) ^ 2 = ‖ξ‖ ^ (M - 1) * ‖ξ‖ ^ (M + 1) := by
    rw [← pow_mul, mul_comm M 2, hexp, pow_add]
  rw [hpow_eq]
  field_simp [hξ_pos.ne']

private lemma norm_deriv_desingInv {θ₁ θ₂ R : ℝ} (hlt : θ₂ - θ₁ < 2 * π) {M : ℕ} (hM : 1 ≤ M)
    (hR : 0 < R) {w : ℂ} (hw : w ∈ openExteriorCone θ₁ θ₂ R) :
    ‖deriv (desingInv ((θ₁ + θ₂) / 2) M) w‖ =
      ‖desingInv ((θ₁ + θ₂) / 2) M w‖ ^ (M + 1) / (M : ℝ) := by
  let θ₀ := (θ₁ + θ₂) / 2
  let Ω_hat := openExteriorCone θ₁ θ₂ R
  let Ω := desingInv θ₀ M '' Ω_hat
  have hΩ_hat_open : IsOpen Ω_hat := isOpen_openExteriorCone hlt.le hR
  have hη_mem : desingInv θ₀ M w ∈ Ω := mem_image_of_mem _ hw
  have hη0 : desingInv θ₀ M w ≠ 0 := by
    dsimp only [Ω, Ω_hat, θ₀] at hη_mem
    rw [desingInv_image_openExteriorCone_eq hlt hM hR] at hη_mem
    exact fun h0 ↦ zero_notMem_openCone _ _ (h0 ▸ hη_mem.1)
  have hd_inv : HasDerivAt (desingInv θ₀ M) (deriv (desingInv θ₀ M) w) w :=
    ((analyticOnNhd_desingInv_openCone hlt M w hw.1).differentiableAt).hasDerivAt
  have hd_pow := hasDerivAt_desingPow (M := M) hη0
  have hd_comp := hd_pow.comp w hd_inv
  have hev : id =ᶠ[𝓝 w] (desingPow M ∘ desingInv θ₀ M) :=
    Filter.eventually_of_mem (hΩ_hat_open.mem_nhds hw) fun ζ hζ ↦
      (desingPow_desingInv_eq hlt hM hζ.1).symm
  have hprod_one : deriv (desingPow M) (desingInv θ₀ M w) * deriv (desingInv θ₀ M) w = 1 := by
    rw [hd_pow.deriv]
    exact (hd_comp.congr_of_eventuallyEq hev).unique (hasDerivAt_id w)
  have hnorm_prod : ‖deriv (desingPow M) (desingInv θ₀ M w)‖ *
      ‖deriv (desingInv θ₀ M) w‖ = 1 := by
    rw [← norm_mul, hprod_one, norm_one]
  rw [norm_deriv_desingPow hM hη0] at hnorm_prod
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hη_pos : 0 < ‖desingInv θ₀ M w‖ := norm_pos_iff.mpr hη0
  have hη_pow_pos : 0 < ‖desingInv θ₀ M w‖ ^ (M + 1) := pow_pos hη_pos _
  field_simp [hM_pos.ne', hη_pow_pos.ne'] at hnorm_prod ⊢
  linarith

private lemma norm_desingInv_ratio_rpow {θ₁ θ₂ R : ℝ} (hlt : θ₂ - θ₁ < 2 * π) {M : ℕ}
    (hM : 1 ≤ M) (hR : 0 < R) {ξ w : ℂ}
    (hξ : ξ ∈ desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R)
    (hw : w ∈ openExteriorCone θ₁ θ₂ R) :
    ‖desingInv ((θ₁ + θ₂) / 2) M w‖ ^ (M + 1) / ‖ξ‖ ^ (M + 1) =
      (‖desingPow M ξ‖ / ‖w‖) ^ (1 + 1 / (M : ℝ)) := by
  let θ₀ := (θ₁ + θ₂) / 2
  let η := desingInv θ₀ M w
  have hξ_mem := hξ
  rw [desingInv_image_openExteriorCone_eq hlt hM hR] at hξ_mem
  have hξ0 : ξ ≠ 0 := fun h0 ↦ zero_notMem_openCone _ _ (h0 ▸ hξ_mem.1)
  have hη_mem : η ∈ desingInv θ₀ M '' openExteriorCone θ₁ θ₂ R := mem_image_of_mem _ hw
  rw [desingInv_image_openExteriorCone_eq hlt hM hR] at hη_mem
  have hη0 : η ≠ 0 := fun h0 ↦ zero_notMem_openCone _ _ (h0 ▸ hη_mem.1)
  have hz0 : desingPow M ξ ≠ 0 := inv_ne_zero (pow_ne_zero M hξ0)
  have hw0 : w ≠ 0 := fun h0 ↦ zero_notMem_openCone _ _ (h0 ▸ hw.1)
  have hz_pos : 0 < ‖desingPow M ξ‖ := norm_pos_iff.mpr hz0
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hpow_η : ‖η‖ ^ M = ‖w‖⁻¹ := by
    have h := congrArg norm (desingPow_desingInv_eq hlt hM hw.1)
    rw [desingPow_apply, norm_inv, norm_pow] at h
    exact inv_eq_iff_eq_inv.mp h
  have hpow_ξ : ‖ξ‖ ^ M = ‖desingPow M ξ‖⁻¹ := by
    rw [norm_desingPow_eq, inv_inv]
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpow_ratio : (‖η‖ / ‖ξ‖) ^ M = ‖desingPow M ξ‖ / ‖w‖ := by
    rw [div_pow, hpow_η, hpow_ξ, inv_div_inv]
  have hleft : (‖η‖ ^ (M + 1) / ‖ξ‖ ^ (M + 1)) ^ M = (‖desingPow M ξ‖ / ‖w‖) ^ (M + 1) := by
    rw [← div_pow, ← pow_mul, mul_comm (M + 1) M, pow_mul, hpow_ratio]
  have hright : ((‖desingPow M ξ‖ / ‖w‖) ^ (1 + 1 / (M : ℝ))) ^ M =
      (‖desingPow M ξ‖ / ‖w‖) ^ (M + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hz_pos hw_pos).le]
    have hexp : (1 + 1 / (M : ℝ)) * (M : ℝ) = ((M + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hM_pos.ne']
    rw [hexp, Real.rpow_natCast]
  exact (pow_left_inj₀ (by positivity) (by positivity) (by omega : M ≠ 0)).mp
    (hleft.trans hright.symm)


/-- Holomorphy, injectivity, image containment, and power conjugacy of a desingularized branch
`desingBranch ((θ₁ + θ₂) / 2) M g` on
`Ω := desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R`. -/
theorem desingBranch_props {θ₁ θ₂ R : ℝ} (hlt : θ₂ - θ₁ < 2 * π) {M : ℕ} (hM : 1 ≤ M)
    (hR : 0 < R) {U : Set ℂ} (hU_sub : U ⊆ openExteriorCone θ₁ θ₂ R)
    {g : ℂ → ℂ} (hg_an : AnalyticOnNhd ℂ g (openExteriorCone θ₁ θ₂ R))
    (hg_inj : InjOn g (openExteriorCone θ₁ θ₂ R))
    (hg_maps : MapsTo g (openExteriorCone θ₁ θ₂ R) U) :
    let θ₀ := (θ₁ + θ₂) / 2
    let Ω := desingInv θ₀ M '' openExteriorCone θ₁ θ₂ R
    let φ := desingBranch θ₀ M g
    DifferentiableOn ℂ φ Ω ∧ InjOn φ Ω ∧ MapsTo φ Ω (desingInv θ₀ M '' U) ∧
      ∀ ξ ∈ Ω, desingPow M (φ ξ) = g (desingPow M ξ) := by
  intro θ₀ Ω φ
  have hbih := Complex.isBiholomorphicOn_iff.mp
    (isBiholomorphicOn_desingPow_openExteriorCone hlt hM hR)
  have hpow_diff := hbih.1
  have hpow_inj := hbih.2.1.injOn
  have hpow_maps := hbih.2.1.mapsTo
  have hinv_diff : DifferentiableOn ℂ (desingInv θ₀ M) (openExteriorCone θ₁ θ₂ R) :=
    (analyticOnNhd_desingInv_openCone hlt M).differentiableOn.mono inter_subset_left
  have hinv_inj : InjOn (desingInv θ₀ M) (openExteriorCone θ₁ θ₂ R) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have h := congrArg (desingPow M) heq
    rwa [desingPow_desingInv_eq hlt hM hw₁.1, desingPow_desingInv_eq hlt hM hw₂.1] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hinv_diff.comp (hg_an.differentiableOn.comp hpow_diff hpow_maps)
      (fun ξ hξ ↦ hU_sub (hg_maps (hpow_maps hξ)))
  · exact (hinv_inj.mono hU_sub).comp (hg_inj.comp hpow_inj hpow_maps)
      (fun ξ hξ ↦ hg_maps (hpow_maps hξ))
  · exact fun ξ hξ ↦ mem_image_of_mem _ (hg_maps (hpow_maps hξ))
  · exact fun ξ hξ ↦ desingPow_desingInv_eq hlt hM (hU_sub (hg_maps (hpow_maps hξ))).1

/-- **Lemma 5.3 (Derivative bounds for a single desingularized inverse branch)**:
on $\Omega = u_*^{-1}(\hat{\Omega})$, every desingularized inverse branch
$\varphi = u_*^{-1} \circ g \circ u$
for a pole $a \in \mathcal{P}_{\le M}(f)$ ($a \ne 0$) of multiplicity $m = m_f(a)$ satisfies
$$\frac{1}{48 M} \frac{\sigma_f(a)}{\|a\|^{1+1/M}} \|u(\xi)\|^{1/M - 1/m} \le \|\varphi'(\xi)\|
\le 48 \frac{\sigma_f(a)}{\|a\|^{1+1/M}} \|u(\xi)\|^{1/M - 1/m}.$$ -/
theorem norm_deriv_desingBranch_bounds {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ} (hM : 1 ≤ M)
    {θ₁ θ₂ R₂ : ℝ} (hlt : θ₂ - θ₁ < 2 * π)
    (hR₂ : (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂)
    {a : ℂ} (ha : a ∈ meromorphicPolesLE f M) (ha0 : a ≠ 0)
    (hU_sub : poleTract f a R₂ ⊆ openExteriorCone θ₁ θ₂ R₂)
    {g : ℂ → ℂ} (hg_an : AnalyticOnNhd ℂ g (openExteriorCone θ₁ θ₂ R₂))
    (hg_maps : MapsTo g (openExteriorCone θ₁ θ₂ R₂) (poleTract f a R₂ \ {a}))
    (hg_inv : ∀ w ∈ openExteriorCone θ₁ θ₂ R₂, meroEval f (g w) = w)
    {ξ : ℂ} (hξ : ξ ∈ desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R₂) :
    let θ₀ := (θ₁ + θ₂) / 2
    let φ := desingBranch θ₀ M g
    let m := poleMultiplicity f a
    let z := desingPow M ξ
    1 / (48 * (M : ℝ)) * (poleScale f a / ‖a‖ ^ (1 + 1 / (M : ℝ))) *
        ‖z‖ ^ (1 / (M : ℝ) - 1 / (m : ℝ)) ≤ ‖deriv φ ξ‖ ∧
      ‖deriv φ ξ‖ ≤ 48 * (poleScale f a / ‖a‖ ^ (1 + 1 / (M : ℝ))) *
        ‖z‖ ^ (1 / (M : ℝ) - 1 / (m : ℝ)) := by
  intro θ₀ φ m z
  obtain ⟨hm_pos, hm_le⟩ := mem_meromorphicPolesLE_iff.mp ha
  have ha_pole : a ∈ meromorphicPoles f := mem_meromorphicPoles_iff.mpr hm_pos
  have hRz_pos : 0 < zeroAvoidanceThreshold f R₀ := zeroAvoidanceThreshold_pos f hR₀
  have hRz_le : R₀ ≤ zeroAvoidanceThreshold f R₀ := le_zeroAvoidanceThreshold f R₀
  have hR₂_pos : 0 < R₂ :=
    (by positivity : 0 < (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀).trans_le hR₂
  have hΩ_hat_open : IsOpen (openExteriorCone θ₁ θ₂ R₂) := isOpen_openExteriorCone hlt.le hR₂_pos
  have hbih := Complex.isBiholomorphicOn_iff.mp
    (isBiholomorphicOn_desingPow_openExteriorCone hlt hM hR₂_pos)
  have hz_mem : z ∈ openExteriorCone θ₁ θ₂ R₂ := hbih.2.1.mapsTo hξ
  have hw_tract : g z ∈ poleTract f a R₂ := (hg_maps hz_mem).1
  have hw_mem : g z ∈ openExteriorCone θ₁ θ₂ R₂ := hU_sub hw_tract
  have hξ0 : ξ ≠ 0 := by
    have hξ_mem := hξ
    rw [desingInv_image_openExteriorCone_eq hlt hM hR₂_pos] at hξ_mem
    exact fun h0 ↦ zero_notMem_openCone _ _ (h0 ▸ hξ_mem.1)
  have hd_pow := hasDerivAt_desingPow (M := M) hξ0
  have hd_g : HasDerivAt g (deriv g z) z :=
    ((hg_an z hz_mem).differentiableAt).hasDerivAt
  have hd_inv : HasDerivAt (desingInv θ₀ M) (deriv (desingInv θ₀ M) (g z)) (g z) :=
    ((analyticOnNhd_desingInv_openCone hlt M (g z) hw_mem.1).differentiableAt).hasDerivAt
  have hφ_comp : φ = (desingInv θ₀ M ∘ g) ∘ desingPow M := rfl
  rw [hφ_comp, ((hd_inv.comp z hd_g).comp ξ hd_pow).deriv, ← hd_pow.deriv, norm_mul, norm_mul,
    norm_deriv_desingInv hlt hM hR₂_pos hw_mem, norm_deriv_desingPow hM hξ0]
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hm_r_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hη_pos : 0 < ‖desingInv θ₀ M (g z)‖ := by
    have hη_mem : desingInv θ₀ M (g z) ∈ desingInv θ₀ M '' openExteriorCone θ₁ θ₂ R₂ :=
      mem_image_of_mem _ hw_mem
    rw [desingInv_image_openExteriorCone_eq hlt hM hR₂_pos] at hη_mem
    exact norm_pos_iff.mpr fun h0 ↦ zero_notMem_openCone _ _ (h0 ▸ hη_mem.1)
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  have hprod_ratio :
      ‖desingInv ((θ₁ + θ₂) / 2) M (g z)‖ ^ (M + 1) / (M : ℝ) * ‖deriv g z‖ *
        ((M : ℝ) / ‖ξ‖ ^ (M + 1)) =
        (‖z‖ / ‖g z‖) ^ (1 + 1 / (M : ℝ)) * ‖deriv g z‖ := by
    have hrat : ‖desingInv ((θ₁ + θ₂) / 2) M (g z)‖ ^ (M + 1) / (M : ℝ) *
        ((M : ℝ) / ‖ξ‖ ^ (M + 1)) =
        (‖z‖ / ‖g z‖) ^ (1 + 1 / (M : ℝ)) := by
      rw [← norm_desingInv_ratio_rpow hlt hM hR₂_pos hξ hw_mem]
      field_simp [hM_ne]
    rw [mul_right_comm, hrat]
  rw [hprod_ratio]
  have h2m_le : (2 : ℝ) ^ m * R₀ ≤ R₂ := by
    have hpow2 : (2 : ℝ) ^ m ≤ (32 : ℝ) ^ M :=
      (pow_le_pow_right₀ (by norm_num) hm_le).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) M)
    exact (mul_le_mul hpow2 hRz_le hR₀.le (by positivity)).trans hR₂
  obtain ⟨hg_low, hg_high⟩ := norm_deriv_inverse_branch_bounds hfB hR₀ hS ha_pole h2m_le
    hΩ_hat_open (fun _ h ↦ h.2) hg_an (fun w hw ↦ (hg_maps hw).1) hg_inv hz_mem
  obtain ⟨hκ_gt, hκ_le, hnorm_bds⟩ := norm_mem_poleTract_bounds hfB hR₀ hS hM hR₂
  obtain ⟨_, hw_low_κ, hw_high_κ⟩ := hnorm_bds a ha ha0 (g z) hw_tract
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hκ_pos : 0 < (1 - 16 * (zeroAvoidanceThreshold f R₀ / R₂) ^ (1 / (M : ℝ)))⁻¹ := by linarith
  have hw_low : (1 / 2 : ℝ) * ‖a‖ ≤ ‖g z‖ :=
    (mul_le_mul_of_nonneg_right (by rw [one_div]; exact inv_anti₀ hκ_pos hκ_le) ha_pos.le).trans
      hw_low_κ
  have hw_high : ‖g z‖ ≤ 2 * ‖a‖ :=
    hw_high_κ.trans (mul_le_mul_of_nonneg_right hκ_le ha_pos.le)
  have hw_pos : 0 < ‖g z‖ := (by positivity : 0 < (1 / 2 : ℝ) * ‖a‖).trans_le hw_low
  have hz_pos : 0 < ‖z‖ := hR₂_pos.trans hz_mem.2
  have hps_pos : 0 < poleScale f a := poleScale_pos hfB.meromorphicOn ha_pole
  have he_pos : (0 : ℝ) < 1 + 1 / (M : ℝ) := by positivity
  have he_le2 : 1 + 1 / (M : ℝ) ≤ 2 := by
    have h1 : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hM) hM_pos.le
    linarith
  have hz_split : ‖z‖ ^ (1 + 1 / (M : ℝ)) / ‖z‖ ^ (1 + 1 / (m : ℝ)) =
      ‖z‖ ^ (1 / (M : ℝ) - 1 / (m : ℝ)) := by
    rw [← Real.rpow_sub hz_pos]; congr 1; ring
  have h2pow_le4 : (2 : ℝ) ^ (1 + 1 / (M : ℝ)) ≤ 4 := by
    calc (2 : ℝ) ^ (1 + 1 / (M : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le2
      _ = 4 := by norm_num
  have hhalf_ge : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(1 + 1 / (M : ℝ))) := by
    rw [Real.rpow_neg (by norm_num), one_div]
    exact inv_anti₀ (by positivity) h2pow_le4
  have hw_rpow_low : 1 / 4 * ‖a‖ ^ (-(1 + 1 / (M : ℝ))) ≤ ‖g z‖ ^ (-(1 + 1 / (M : ℝ))) := by
    have h1 : (2 * ‖a‖) ^ (-(1 + 1 / (M : ℝ))) ≤ ‖g z‖ ^ (-(1 + 1 / (M : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hw_pos hw_high (by linarith)
    rw [Real.mul_rpow (by norm_num) ha_pos.le] at h1
    exact (mul_le_mul_of_nonneg_right hhalf_ge (Real.rpow_nonneg ha_pos.le _)).trans h1
  have hw_rpow_high : ‖g z‖ ^ (-(1 + 1 / (M : ℝ))) ≤ 4 * ‖a‖ ^ (-(1 + 1 / (M : ℝ))) := by
    have h1 : ‖g z‖ ^ (-(1 + 1 / (M : ℝ))) ≤ ((1 / 2 : ℝ) * ‖a‖) ^ (-(1 + 1 / (M : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hw_low (by linarith)
    have hhalf_eq : (1 / 2 : ℝ) ^ (-(1 + 1 / (M : ℝ))) = (2 : ℝ) ^ (1 + 1 / (M : ℝ)) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv]
    rw [Real.mul_rpow (by norm_num) ha_pos.le, hhalf_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2pow_le4 (Real.rpow_nonneg ha_pos.le _))
  have hzw_split : (‖z‖ / ‖g z‖) ^ (1 + 1 / (M : ℝ)) =
      ‖g z‖ ^ (-(1 + 1 / (M : ℝ))) * ‖z‖ ^ (1 + 1 / (M : ℝ)) := by
    rw [Real.div_rpow hz_pos.le hw_pos.le, div_eq_mul_inv, ← Real.rpow_neg hw_pos.le, mul_comm]
  have ha_neg_eq : ‖a‖ ^ (-(1 + 1 / (M : ℝ))) = (‖a‖ ^ (1 + 1 / (M : ℝ)))⁻¹ :=
    Real.rpow_neg ha_pos.le _
  rw [hzw_split]
  refine ⟨?_, ?_⟩
  · have hm_le_M : (m : ℝ) ≤ M := Nat.cast_le.mpr hm_le
    have hlow1 : poleScale f a / (12 * (M : ℝ) * ‖z‖ ^ (1 + 1 / (m : ℝ))) ≤ ‖deriv g z‖ :=
      (div_le_div_of_nonneg_left hps_pos.le (by positivity) (by gcongr)).trans hg_low
    calc 1 / (48 * (M : ℝ)) * (poleScale f a / ‖a‖ ^ (1 + 1 / (M : ℝ))) *
          ‖z‖ ^ (1 / (M : ℝ) - 1 / (m : ℝ))
        = (1 / 4 * ‖a‖ ^ (-(1 + 1 / (M : ℝ)))) *
            (‖z‖ ^ (1 + 1 / (M : ℝ)) *
              (poleScale f a / (12 * (M : ℝ) * ‖z‖ ^ (1 + 1 / (m : ℝ))))) := by
          rw [← hz_split, ha_neg_eq]; ring
      _ ≤ ‖g z‖ ^ (-(1 + 1 / (M : ℝ))) * (‖z‖ ^ (1 + 1 / (M : ℝ)) * ‖deriv g z‖) :=
          mul_le_mul hw_rpow_low (mul_le_mul_of_nonneg_left hlow1 (by positivity))
            (by positivity) (by positivity)
      _ = ‖g z‖ ^ (-(1 + 1 / (M : ℝ))) * ‖z‖ ^ (1 + 1 / (M : ℝ)) * ‖deriv g z‖ := by ring
  · have h1_le_m : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
    have hhigh1 : ‖deriv g z‖ ≤ 12 * poleScale f a / ‖z‖ ^ (1 + 1 / (m : ℝ)) := by
      refine hg_high.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
      simpa using mul_le_mul_of_nonneg_right h1_le_m (Real.rpow_nonneg hz_pos.le _)
    calc ‖g z‖ ^ (-(1 + 1 / (M : ℝ))) * ‖z‖ ^ (1 + 1 / (M : ℝ)) * ‖deriv g z‖
        = ‖g z‖ ^ (-(1 + 1 / (M : ℝ))) * (‖z‖ ^ (1 + 1 / (M : ℝ)) * ‖deriv g z‖) := by ring
      _ ≤ (4 * ‖a‖ ^ (-(1 + 1 / (M : ℝ)))) *
            (‖z‖ ^ (1 + 1 / (M : ℝ)) * (12 * poleScale f a / ‖z‖ ^ (1 + 1 / (m : ℝ)))) :=
          mul_le_mul hw_rpow_high (mul_le_mul_of_nonneg_left hhigh1 (by positivity))
            (by positivity) (by positivity)
      _ = 48 * (poleScale f a / ‖a‖ ^ (1 + 1 / (M : ℝ))) *
            ‖z‖ ^ (1 / (M : ℝ) - 1 / (m : ℝ)) := by
          rw [← hz_split, ha_neg_eq]; ring

/-- **Lemma 5.4 (Part 1 — Derivative bounds for 3-step branches)**: for a maximal-multiplicity pole
$a_1$ ($m_f(a_1) = M$) and any pole $a_2 \in \mathcal{P}_{\le M}(f)$ of multiplicity $m_2$, the
3-step composition $\Phi = \varphi_1 \circ \varphi_2 \circ \varphi_1$ satisfies
$$c_{\mathrm{low}} \frac{\sigma_f(a_1)^2}{\|a_1\|^{2 + 1/m_2 + 1/M}}
  \frac{\sigma_f(a_2)}{\|a_2\|^{1 + 1/M}}
\le \|\Phi'(\xi)\| \le c_{\mathrm{high}} \frac{\sigma_f(a_1)^2}{\|a_1\|^{2 + 1/m_2 + 1/M}}
\frac{\sigma_f(a_2)}{\|a_2\|^{1 + 1/M}}$$
on $\Omega$, with $c_{\mathrm{low}} = \frac{1}{2(48M)^3}$ and $c_{\mathrm{high}} = 2 \cdot 48^3$. -/
theorem norm_deriv_threeStepBranch_bounds {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ} (hM : 1 ≤ M)
    {θ₁ θ₂ R₂ : ℝ} (hlt : θ₂ - θ₁ < 2 * π)
    (hR₂ : (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂)
    {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ meromorphicPoles f) (hm₁ : poleMultiplicity f a₁ = M) (ha₁0 : a₁ ≠ 0)
    (ha₂ : a₂ ∈ meromorphicPolesLE f M) (ha₂0 : a₂ ≠ 0)
    (hU₁_sub : poleTract f a₁ R₂ ⊆ openExteriorCone θ₁ θ₂ R₂)
    (hU₂_sub : poleTract f a₂ R₂ ⊆ openExteriorCone θ₁ θ₂ R₂)
    {g₁ g₂ : ℂ → ℂ}
    (hg₁_an : AnalyticOnNhd ℂ g₁ (openExteriorCone θ₁ θ₂ R₂))
    (hg₁_maps : MapsTo g₁ (openExteriorCone θ₁ θ₂ R₂) (poleTract f a₁ R₂ \ {a₁}))
    (hg₁_inv : ∀ w ∈ openExteriorCone θ₁ θ₂ R₂, meroEval f (g₁ w) = w)
    (hg₂_an : AnalyticOnNhd ℂ g₂ (openExteriorCone θ₁ θ₂ R₂))
    (hg₂_maps : MapsTo g₂ (openExteriorCone θ₁ θ₂ R₂) (poleTract f a₂ R₂ \ {a₂}))
    (hg₂_inv : ∀ w ∈ openExteriorCone θ₁ θ₂ R₂, meroEval f (g₂ w) = w)
    {ξ : ℂ} (hξ : ξ ∈ desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R₂) :
    let θ₀ := (θ₁ + θ₂) / 2
    let φ₁ := desingBranch θ₀ M g₁
    let φ₂ := desingBranch θ₀ M g₂
    let m₂ := poleMultiplicity f a₂
    1 / (2 * (48 * (M : ℝ)) ^ 3) *
        (poleScale f a₁ ^ 2 / ‖a₁‖ ^ (2 + 1 / (m₂ : ℝ) + 1 / (M : ℝ)) *
          (poleScale f a₂ / ‖a₂‖ ^ (1 + 1 / (M : ℝ)))) ≤ ‖deriv (φ₁ ∘ φ₂ ∘ φ₁) ξ‖ ∧
      ‖deriv (φ₁ ∘ φ₂ ∘ φ₁) ξ‖ ≤ 2 * (48 : ℝ) ^ 3 *
        (poleScale f a₁ ^ 2 / ‖a₁‖ ^ (2 + 1 / (m₂ : ℝ) + 1 / (M : ℝ)) *
          (poleScale f a₂ / ‖a₂‖ ^ (1 + 1 / (M : ℝ)))) := by
  intro θ₀ φ₁ φ₂ m₂
  have ha₁_le : a₁ ∈ meromorphicPolesLE f M :=
    mem_meromorphicPolesLE_iff.mpr ⟨mem_meromorphicPoles_iff.mp ha₁, hm₁.le⟩
  have hRz_pos : 0 < zeroAvoidanceThreshold f R₀ := zeroAvoidanceThreshold_pos f hR₀
  have hR₂_pos : 0 < R₂ :=
    (by positivity : 0 < (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀).trans_le hR₂
  have hΩ_open : IsOpen (desingInv θ₀ M '' openExteriorCone θ₁ θ₂ R₂) :=
    (isBiholomorphicOn_desingPow_openExteriorCone hlt hM hR₂_pos).isOpen_iff.mpr
      (isOpen_openExteriorCone hlt.le hR₂_pos)
  obtain ⟨hφ₁_diff, _, hφ₁_maps, hφ₁_pow⟩ :=
    desingBranch_props hlt hM hR₂_pos hU₁_sub hg₁_an (fun w₁ hw₁ w₂ hw₂ heq ↦ by
      rw [← hg₁_inv w₁ hw₁, ← hg₁_inv w₂ hw₂, heq]) (fun w hw ↦ (hg₁_maps hw).1)
  obtain ⟨hφ₂_diff, _, hφ₂_maps, _⟩ :=
    desingBranch_props hlt hM hR₂_pos hU₂_sub hg₂_an (fun w₁ hw₁ w₂ hw₂ heq ↦ by
      rw [← hg₂_inv w₁ hw₁, ← hg₂_inv w₂ hw₂, heq]) (fun w hw ↦ (hg₂_maps hw).1)
  have hφ₁_Ω : MapsTo φ₁ (desingInv θ₀ M '' openExteriorCone θ₁ θ₂ R₂)
      (desingInv θ₀ M '' openExteriorCone θ₁ θ₂ R₂) :=
    hφ₁_maps.mono_right (image_mono hU₁_sub)
  have hφ₂_Ω : MapsTo φ₂ (desingInv θ₀ M '' openExteriorCone θ₁ θ₂ R₂)
      (desingInv θ₀ M '' openExteriorCone θ₁ θ₂ R₂) :=
    hφ₂_maps.mono_right (image_mono hU₂_sub)
  let η₁ := φ₁ ξ
  let η₂ := φ₂ η₁
  have hη₁ : η₁ ∈ desingInv θ₀ M '' openExteriorCone θ₁ θ₂ R₂ := hφ₁_Ω hξ
  have hη₂ : η₂ ∈ desingInv θ₀ M '' openExteriorCone θ₁ θ₂ R₂ := hφ₂_Ω hη₁
  have hd₁ := (hφ₁_diff.differentiableAt (hΩ_open.mem_nhds hξ)).hasDerivAt
  have hd₂ := (hφ₂_diff.differentiableAt (hΩ_open.mem_nhds hη₁)).hasDerivAt
  have hd₃ := (hφ₁_diff.differentiableAt (hΩ_open.mem_nhds hη₂)).hasDerivAt
  have hcomp_assoc : φ₁ ∘ φ₂ ∘ φ₁ = (φ₁ ∘ φ₂) ∘ φ₁ := rfl
  rw [hcomp_assoc, ((hd₃.comp η₁ hd₂).comp ξ hd₁).deriv, norm_mul, norm_mul]
  have hb₁ := norm_deriv_desingBranch_bounds hfB hR₀ hS hM hlt hR₂ ha₁_le ha₁0 hU₁_sub
    hg₁_an hg₁_maps hg₁_inv hξ
  have hb₃ := norm_deriv_desingBranch_bounds hfB hR₀ hS hM hlt hR₂ ha₁_le ha₁0 hU₁_sub
    hg₁_an hg₁_maps hg₁_inv hη₂
  have hb₂ := norm_deriv_desingBranch_bounds hfB hR₀ hS hM hlt hR₂ ha₂ ha₂0 hU₂_sub
    hg₂_an hg₂_maps hg₂_inv hη₁
  dsimp only at hb₁ hb₃
  simp only [hm₁, sub_self, Real.rpow_zero, mul_one] at hb₁ hb₃
  let w₁ := desingPow M η₁
  have hw₁_tract : w₁ ∈ poleTract f a₁ R₂ := by
    have hpow := hφ₁_pow ξ hξ
    change w₁ = g₁ (desingPow M ξ) at hpow
    rw [hpow]
    exact (hg₁_maps ((Complex.isBiholomorphicOn_iff.mp
      (isBiholomorphicOn_desingPow_openExteriorCone hlt hM hR₂_pos)).2.1.mapsTo hξ)).1
  obtain ⟨hκ_gt, hκ_le, hnorm_bds⟩ := norm_mem_poleTract_bounds hfB hR₀ hS hM hR₂
  obtain ⟨_, hw₁_low_κ, hw₁_high_κ⟩ := hnorm_bds a₁ ha₁_le ha₁0 w₁ hw₁_tract
  have ha₁_pos : 0 < ‖a₁‖ := norm_pos_iff.mpr ha₁0
  have hκ_pos : 0 < (1 - 16 * (zeroAvoidanceThreshold f R₀ / R₂) ^ (1 / (M : ℝ)))⁻¹ := by linarith
  have hw₁_low : (1 / 2 : ℝ) * ‖a₁‖ ≤ ‖w₁‖ :=
    (mul_le_mul_of_nonneg_right (by rw [one_div]; exact inv_anti₀ hκ_pos hκ_le) ha₁_pos.le).trans
      hw₁_low_κ
  have hw₁_high : ‖w₁‖ ≤ 2 * ‖a₁‖ :=
    hw₁_high_κ.trans (mul_le_mul_of_nonneg_right hκ_le ha₁_pos.le)
  have hw₁_pos : 0 < ‖w₁‖ := (by positivity : 0 < (1 / 2 : ℝ) * ‖a₁‖).trans_le hw₁_low
  obtain ⟨hm₂_pos, hm₂_le⟩ := mem_meromorphicPolesLE_iff.mp ha₂
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hm₂_r_pos : 0 < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂_pos
  have hexp_np : 1 / (M : ℝ) - 1 / (m₂ : ℝ) ≤ 0 :=
    sub_nonpos.mpr (one_div_le_one_div_of_le hm₂_r_pos (Nat.cast_le.mpr hm₂_le))
  have hexp_ge_neg1 : -1 ≤ 1 / (M : ℝ) - 1 / (m₂ : ℝ) := by
    have h1 : 1 / (m₂ : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hm₂_pos) hm₂_r_pos.le
    linarith [div_nonneg one_pos.le hM_pos.le]
  have h2_ge_half : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) := by
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge_neg1
  have h2_le_two : (2 : ℝ) ^ (-(1 / (M : ℝ) - 1 / (m₂ : ℝ))) ≤ 2 := by
    calc (2 : ℝ) ^ (-(1 / (M : ℝ) - 1 / (m₂ : ℝ))) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := by norm_num
  have hw₁_rpow_low : 1 / 2 * ‖a₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) ≤
      ‖w₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hw₁_pos hw₁_high hexp_np
    rw [Real.mul_rpow (by norm_num) ha₁_pos.le] at h1
    exact (mul_le_mul_of_nonneg_right h2_ge_half (Real.rpow_nonneg ha₁_pos.le _)).trans h1
  have hw₁_rpow_high : ‖w₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) ≤
      2 * ‖a₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hw₁_low hexp_np
    have hhalf_eq : (1 / 2 : ℝ) ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) =
        (2 : ℝ) ^ (-(1 / (M : ℝ) - 1 / (m₂ : ℝ))) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num)]
    rw [Real.mul_rpow (by norm_num) ha₁_pos.le, hhalf_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2_le_two (Real.rpow_nonneg ha₁_pos.le _))
  have ha₁_pow_id : ‖a₁‖ ^ (1 + 1 / (M : ℝ)) * ‖a₁‖ ^ (1 + 1 / (M : ℝ)) /
      ‖a₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) = ‖a₁‖ ^ (2 + 1 / (m₂ : ℝ) + 1 / (M : ℝ)) := by
    rw [← Real.rpow_add ha₁_pos, ← Real.rpow_sub ha₁_pos]; congr 1; ring
  have hps₁_nn : 0 ≤ poleScale f a₁ := poleScale_nonneg f a₁
  have hps₂_nn : 0 ≤ poleScale f a₂ := poleScale_nonneg f a₂
  have ha₂_pos : 0 < ‖a₂‖ := norm_pos_iff.mpr ha₂0
  have hstep2_low_nn : 0 ≤ 1 / (2 * 48 * (M : ℝ)) * (poleScale f a₂ / ‖a₂‖ ^ (1 + 1 / (M : ℝ))) *
      ‖a₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg hps₂_nn (Real.rpow_nonneg ha₂_pos.le _)))
      (Real.rpow_nonneg ha₁_pos.le _)
  have hstep1_low_nn : 0 ≤ 1 / (48 * (M : ℝ)) * (poleScale f a₁ / ‖a₁‖ ^ (1 + 1 / (M : ℝ))) :=
    mul_nonneg (by positivity) (div_nonneg hps₁_nn (Real.rpow_nonneg ha₁_pos.le _))
  have hstep1_high_nn : 0 ≤ 48 * (poleScale f a₁ / ‖a₁‖ ^ (1 + 1 / (M : ℝ))) :=
    mul_nonneg (by positivity) (div_nonneg hps₁_nn (Real.rpow_nonneg ha₁_pos.le _))
  have hstep2_low : 1 / (2 * 48 * (M : ℝ)) * (poleScale f a₂ / ‖a₂‖ ^ (1 + 1 / (M : ℝ))) *
      ‖a₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) ≤ ‖deriv φ₂ η₁‖ := by
    have h1 := (mul_le_mul_of_nonneg_left hw₁_rpow_low
      (mul_nonneg (by positivity : 0 ≤ 1 / (48 * (M : ℝ)))
        (div_nonneg hps₂_nn (Real.rpow_nonneg ha₂_pos.le _)))).trans hb₂.1
    linarith [show 1 / (48 * (M : ℝ)) * (poleScale f a₂ / ‖a₂‖ ^ (1 + 1 / (M : ℝ))) *
        (1 / 2 * ‖a₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ))) =
      1 / (2 * 48 * (M : ℝ)) * (poleScale f a₂ / ‖a₂‖ ^ (1 + 1 / (M : ℝ))) *
        ‖a₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) by ring]
  have hstep2_high : ‖deriv φ₂ η₁‖ ≤ 2 * 48 * (poleScale f a₂ / ‖a₂‖ ^ (1 + 1 / (M : ℝ))) *
      ‖a₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) := by
    have h1 := hb₂.2.trans (mul_le_mul_of_nonneg_left hw₁_rpow_high
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48)
        (div_nonneg hps₂_nn (Real.rpow_nonneg ha₂_pos.le _))))
    linarith [show 48 * (poleScale f a₂ / ‖a₂‖ ^ (1 + 1 / (M : ℝ))) *
        (2 * ‖a₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ))) =
      2 * 48 * (poleScale f a₂ / ‖a₂‖ ^ (1 + 1 / (M : ℝ))) *
        ‖a₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) by ring]
  refine ⟨?_, ?_⟩
  · have hprod := mul_le_mul (mul_le_mul hb₃.1 hstep2_low hstep2_low_nn (norm_nonneg _)) hb₁.1
      hstep1_low_nn (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine le_trans ?_ hprod
    rw [← ha₁_pow_id]
    have ha₁_rpow_pos : 0 < ‖a₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) := Real.rpow_pos_of_pos ha₁_pos _
    have hden_pos : 0 < ‖a₁‖ ^ (1 + 1 / (M : ℝ)) := Real.rpow_pos_of_pos ha₁_pos _
    field_simp [hM_pos.ne', ha₁_rpow_pos.ne', hden_pos.ne']
    ring_nf; norm_num
  · have hprod := mul_le_mul (mul_le_mul hb₃.2 hstep2_high (norm_nonneg _) hstep1_high_nn) hb₁.2
      (norm_nonneg _) (mul_nonneg hstep1_high_nn (by
        exact mul_nonneg
          (mul_nonneg (by norm_num) (div_nonneg hps₂_nn (Real.rpow_nonneg ha₂_pos.le _)))
          (Real.rpow_nonneg ha₁_pos.le _)))
    refine hprod.trans ?_
    rw [← ha₁_pow_id]
    have ha₁_rpow_pos : 0 < ‖a₁‖ ^ (1 / (M : ℝ) - 1 / (m₂ : ℝ)) := Real.rpow_pos_of_pos ha₁_pos _
    have hden_pos : 0 < ‖a₁‖ ^ (1 + 1 / (M : ℝ)) := Real.rpow_pos_of_pos ha₁_pos _
    field_simp [ha₁_rpow_pos.ne', hden_pos.ne']
    ring_nf; norm_num

/-- **Lemma 5.4 (Part 2 — Uniform `≤ 1 / 4` contraction for 3-step branches)**:
under the hypotheses of `norm_deriv_threeStepBranch_bounds`, if
`R₂ ≥ max 1 (256 * (2 * 48 ^ 3) * Rz ^ (2 / M) * max 1 Rz) ^ M` and `R₂ < ‖a₁‖`, `R₂ < ‖a₂‖`,
then `‖deriv (φ₁ ∘ φ₂ ∘ φ₁) ξ‖ ≤ 1 / 4` on `Ω`. -/
theorem norm_deriv_threeStepBranch_le_quarter {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ}
    (hM : 1 ≤ M) {θ₁ θ₂ R₂ : ℝ} (hlt : θ₂ - θ₁ < 2 * π)
    (hR₂ : (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂)
    (hR₂_ge1 : 1 ≤ R₂)
    (hR₂_contr : (256 * (2 * (48 : ℝ) ^ 3) *
      (zeroAvoidanceThreshold f R₀) ^ (2 / (M : ℝ)) * max 1 (zeroAvoidanceThreshold f R₀)) ^ M ≤
        R₂)
    {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ meromorphicPoles f) (hm₁ : poleMultiplicity f a₁ = M) (ha₁0 : a₁ ≠ 0)
    (ha₂ : a₂ ∈ meromorphicPolesLE f M) (ha₂0 : a₂ ≠ 0)
    (ha₁_norm : R₂ < ‖a₁‖) (ha₂_norm : R₂ < ‖a₂‖)
    (hU₁_sub : poleTract f a₁ R₂ ⊆ openExteriorCone θ₁ θ₂ R₂)
    (hU₂_sub : poleTract f a₂ R₂ ⊆ openExteriorCone θ₁ θ₂ R₂)
    {g₁ g₂ : ℂ → ℂ}
    (hg₁_an : AnalyticOnNhd ℂ g₁ (openExteriorCone θ₁ θ₂ R₂))
    (hg₁_maps : MapsTo g₁ (openExteriorCone θ₁ θ₂ R₂) (poleTract f a₁ R₂ \ {a₁}))
    (hg₁_inv : ∀ w ∈ openExteriorCone θ₁ θ₂ R₂, meroEval f (g₁ w) = w)
    (hg₂_an : AnalyticOnNhd ℂ g₂ (openExteriorCone θ₁ θ₂ R₂))
    (hg₂_maps : MapsTo g₂ (openExteriorCone θ₁ θ₂ R₂) (poleTract f a₂ R₂ \ {a₂}))
    (hg₂_inv : ∀ w ∈ openExteriorCone θ₁ θ₂ R₂, meroEval f (g₂ w) = w)
    {ξ : ℂ} (hξ : ξ ∈ desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R₂) :
    ‖deriv (desingBranch ((θ₁ + θ₂) / 2) M g₁ ∘ desingBranch ((θ₁ + θ₂) / 2) M g₂ ∘
      desingBranch ((θ₁ + θ₂) / 2) M g₁) ξ‖ ≤ 1 / 4 := by
  have hb := (norm_deriv_threeStepBranch_bounds hfB hR₀ hS hM hlt hR₂ ha₁ hm₁ ha₁0 ha₂ ha₂0
    hU₁_sub hU₂_sub hg₁_an hg₁_maps hg₁_inv hg₂_an hg₂_maps hg₂_inv hξ).2
  set Rz := zeroAvoidanceThreshold f R₀
  have hRz_pos : 0 < Rz := zeroAvoidanceThreshold_pos f hR₀
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨hm₂_pos, hm₂_le⟩ := mem_meromorphicPolesLE_iff.mp ha₂
  have ha₂_pole : a₂ ∈ meromorphicPoles f := mem_meromorphicPoles_iff.mpr hm₂_pos
  have hs₁ := poleScale_le_four_mul_norm hfB hR₀ hS ha₁ ha₁0
  rw [hm₁] at hs₁
  have hs₂ := poleScale_le_four_mul_norm hfB hR₀ hS ha₂_pole ha₂0
  have ha₁_pos : 0 < ‖a₁‖ := norm_pos_iff.mpr ha₁0
  have ha₂_pos : 0 < ‖a₂‖ := norm_pos_iff.mpr ha₂0
  have ha₁_ge1 : 1 ≤ ‖a₁‖ := hR₂_ge1.trans ha₁_norm.le
  have ha₂_ge1 : 1 ≤ ‖a₂‖ := hR₂_ge1.trans ha₂_norm.le
  have hterm1 : poleScale f a₁ ^ 2 / ‖a₁‖ ^ (2 + 1 / (poleMultiplicity f a₂ : ℝ) + 1 / (M : ℝ)) ≤
      16 * Rz ^ (2 / (M : ℝ)) / ‖a₁‖ ^ (2 / (M : ℝ)) := by
    have hsq : poleScale f a₁ ^ 2 ≤ 16 * Rz ^ (2 / (M : ℝ)) * ‖a₁‖ ^ 2 := by
      have h1 : poleScale f a₁ ^ 2 ≤ (4 * Rz ^ (1 / (M : ℝ)) * ‖a₁‖) ^ 2 :=
        pow_le_pow_left₀ (poleScale_nonneg f a₁) hs₁ 2
      have hr2 : (Rz ^ (1 / (M : ℝ))) ^ 2 = Rz ^ (2 / (M : ℝ)) := by
        rw [← Real.rpow_natCast (Rz ^ _), ← Real.rpow_mul hRz_pos.le]; congr 1; ring
      rw [show (4 * Rz ^ (1 / (M : ℝ)) * ‖a₁‖) ^ 2 =
        16 * (Rz ^ (1 / (M : ℝ))) ^ 2 * ‖a₁‖ ^ 2 by ring, hr2] at h1
      exact h1
    have hexp_le : 2 + 2 / (M : ℝ) ≤ 2 + 1 / (poleMultiplicity f a₂ : ℝ) + 1 / (M : ℝ) := by
      have h1 : 1 / (M : ℝ) ≤ 1 / (poleMultiplicity f a₂ : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr hm₂_pos) (Nat.cast_le.mpr hm₂_le)
      linarith [show 2 / (M : ℝ) = 1 / (M : ℝ) + 1 / (M : ℝ) by ring]
    have hden_ge : ‖a₁‖ ^ (2 + 2 / (M : ℝ)) ≤
        ‖a₁‖ ^ (2 + 1 / (poleMultiplicity f a₂ : ℝ) + 1 / (M : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le ha₁_ge1 hexp_le
    calc poleScale f a₁ ^ 2 / ‖a₁‖ ^ (2 + 1 / (poleMultiplicity f a₂ : ℝ) + 1 / (M : ℝ))
        ≤ (16 * Rz ^ (2 / (M : ℝ)) * ‖a₁‖ ^ 2) / ‖a₁‖ ^ (2 + 2 / (M : ℝ)) :=
          div_le_div₀ (by positivity) hsq (by positivity) hden_ge
      _ = 16 * Rz ^ (2 / (M : ℝ)) / ‖a₁‖ ^ (2 / (M : ℝ)) := by
          rw [Real.rpow_add ha₁_pos, Real.rpow_two]; field_simp [ha₁_pos.ne']
  have hterm2 : poleScale f a₂ / ‖a₂‖ ^ (1 + 1 / (M : ℝ)) ≤
      4 * max 1 Rz / ‖a₂‖ ^ (1 / (M : ℝ)) := by
    have hrz_le : Rz ^ (1 / (poleMultiplicity f a₂ : ℝ)) ≤ max 1 Rz := by
      have h1 : Rz ≤ max 1 Rz := le_max_right 1 Rz
      have hm2_ge1 : (1 : ℝ) ≤ poleMultiplicity f a₂ := Nat.one_le_cast.mpr hm₂_pos
      have he_le : 1 / (poleMultiplicity f a₂ : ℝ) ≤ 1 := div_le_one_of_le₀ hm2_ge1 (by positivity)
      calc Rz ^ (1 / (poleMultiplicity f a₂ : ℝ))
          ≤ (max 1 Rz) ^ (1 / (poleMultiplicity f a₂ : ℝ)) :=
            Real.rpow_le_rpow hRz_pos.le h1 (by positivity)
        _ ≤ (max 1 Rz) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left 1 Rz) he_le
        _ = max 1 Rz := Real.rpow_one _
    have hnum : poleScale f a₂ ≤ 4 * max 1 Rz * ‖a₂‖ :=
      hs₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrz_le (by norm_num))
        ha₂_pos.le)
    calc poleScale f a₂ / ‖a₂‖ ^ (1 + 1 / (M : ℝ))
        ≤ (4 * max 1 Rz * ‖a₂‖) / ‖a₂‖ ^ (1 + 1 / (M : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 4 * max 1 Rz / ‖a₂‖ ^ (1 / (M : ℝ)) := by
          rw [Real.rpow_add ha₂_pos, Real.rpow_one]; field_simp [ha₂_pos.ne']
  have hr₂_pow_ge : R₂ ^ (1 / (M : ℝ)) ≤ ‖a₁‖ ^ (2 / (M : ℝ)) * ‖a₂‖ ^ (1 / (M : ℝ)) := by
    have h1 : 1 ≤ ‖a₁‖ ^ (2 / (M : ℝ)) := Real.one_le_rpow ha₁_ge1 (by positivity)
    have h2 : R₂ ^ (1 / (M : ℝ)) ≤ ‖a₂‖ ^ (1 / (M : ℝ)) :=
      Real.rpow_le_rpow (by linarith) ha₂_norm.le (by positivity)
    simpa using mul_le_mul h1 h2 (by positivity) (by positivity)
  let C : ℝ := 256 * (2 * (48 : ℝ) ^ 3) * Rz ^ (2 / (M : ℝ)) * max 1 Rz
  have hC_pos : 0 < C := by positivity
  have hC_le : C ≤ R₂ ^ (1 / (M : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hR₂_contr (one_div_nonneg.mpr hM_pos.le)
    change (C ^ M) ^ (1 / (M : ℝ)) ≤ R₂ ^ (1 / (M : ℝ)) at h1
    rw [← Real.rpow_natCast C M, ← Real.rpow_mul hC_pos.le] at h1
    have hexp : (M : ℝ) * (1 / (M : ℝ)) = 1 := by field_simp [hM_pos.ne']
    rwa [hexp, Real.rpow_one] at h1
  calc ‖deriv (desingBranch ((θ₁ + θ₂) / 2) M g₁ ∘ desingBranch ((θ₁ + θ₂) / 2) M g₂ ∘
        desingBranch ((θ₁ + θ₂) / 2) M g₁) ξ‖
      ≤ 2 * (48 : ℝ) ^ 3 * (16 * Rz ^ (2 / (M : ℝ)) / ‖a₁‖ ^ (2 / (M : ℝ)) *
          (4 * max 1 Rz / ‖a₂‖ ^ (1 / (M : ℝ)))) :=
        hb.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul hterm1 hterm2 (div_nonneg (poleScale_nonneg f a₂) (by positivity))
            (by positivity))
          (by positivity))
    _ = (C / 4) / (‖a₁‖ ^ (2 / (M : ℝ)) * ‖a₂‖ ^ (1 / (M : ℝ))) := by dsimp [C]; ring
    _ ≤ (C / 4) / R₂ ^ (1 / (M : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hr₂_pow_ge
    _ ≤ (C / 4) / C := div_le_div_of_nonneg_left (by positivity) hC_pos hC_le
    _ = 1 / 4 := by field_simp [hC_pos.ne']


/-- If `z ∈ poleTract f a (R₂ / 2)` satisfies `R₂ < ‖meroEval f z‖`, then `z ∈ poleTract f a R₂`. -/
theorem mem_poleTract_of_mem_half_of_norm_meroEval {f : ℂ → ℂ} (hfB : InClassB f)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀)
    {a : ℂ} (ha : a ∈ meromorphicPoles f) {R₂ : ℝ} (hR₂ : 2 * R₀ ≤ R₂) {z : ℂ}
    (hz : z ∈ poleTract f a (R₂ / 2)) (hfz : R₂ < ‖meroEval f z‖) :
    z ∈ poleTract f a R₂ := by
  obtain ⟨R', Φ, hR'_pos, hR'_lt, _, _, hΦ_0, _, hΦ_spec, hΦ_tract⟩ :=
    exists_poleTract_parametrization hfB hR₀ hS ha
  set m := poleMultiplicity f a
  have hm_pos : 0 < m := mem_meromorphicPoles_iff.mp ha
  have hm_r_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hR₂_half : R₀ ≤ R₂ / 2 := by linarith
  have hR₂_ge : R₀ ≤ R₂ := by linarith
  rw [← (hΦ_tract (R₂ / 2) hR₂_half).1] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  have hu_ne : u ≠ 0 := by
    rintro rfl
    rw [hΦ_0, meroEval_eq_zero_of_poleMultiplicity_pos hm_pos, norm_zero] at hfz
    linarith
  have hu_lt' : u ∈ Metric.ball 0 (R' ^ (-1 / (m : ℝ))) := by
    refine ball_subset_ball ?_ hu
    exact Real.rpow_le_rpow_of_nonpos hR'_pos (hR'_lt.le.trans hR₂_half)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm_r_pos.le)
  have hev := (hΦ_spec u hu_lt' hu_ne).2
  rw [hev, norm_inv, norm_pow] at hfz
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hpow_lt : ‖u‖ ^ m < R₂⁻¹ := by
    simpa using inv_strictAnti₀ (by linarith : 0 < R₂) hfz
  have hu_lt_r : ‖u‖ < R₂ ^ (-1 / (m : ℝ)) := by
    have hpow_m : (R₂ ^ (-1 / (m : ℝ))) ^ m = R₂⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have hexp : (-1 / (m : ℝ)) * (m : ℝ) = -1 := by field_simp [hm_r_pos.ne']
      rw [hexp, Real.rpow_neg (by linarith), Real.rpow_one]
    rw [← hpow_m] at hpow_lt
    exact (pow_lt_pow_iff_left₀ hu_pos.le (Real.rpow_nonneg (by linarith) _) hm_pos.ne').mp
      hpow_lt
  rw [← (hΦ_tract R₂ hR₂_ge).1]
  exact mem_image_of_mem Φ (mem_ball_zero_iff.mpr hu_lt_r)


/-- Nested conformal-disk pair `(U, V)` obtained by pulling back `poleTract f a R₂` and
`poleTract f a (R₂ / 2)` via `desingInv ((θ₁ + θ₂) / 2) M`, with uniform ring modulus lower bound
`(2 * π * M)⁻¹ * Real.log 2 ≤ ringModulus (V \ closure U)`. -/
theorem exists_conformalDisk_nest_of_poleTract {f : ℂ → ℂ} (hfB : InClassB f)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀)
    {M : ℕ} (hM : 1 ≤ M) {θ₁ θ₂ R₂ : ℝ} (hlt : θ₂ - θ₁ < 2 * π) (hR₂ : 2 * R₀ ≤ R₂)
    {a : ℂ} (ha : a ∈ meromorphicPolesLE f M)
    (hV_sub : poleTract f a (R₂ / 2) ⊆ openExteriorCone θ₁ θ₂ (R₂ / 2)) :
    let θ₀ := (θ₁ + θ₂) / 2
    let U := desingInv θ₀ M '' poleTract f a R₂
    let V := desingInv θ₀ M '' poleTract f a (R₂ / 2)
    Complex.IsConformalDisk U ∧ Complex.IsConformalDisk V ∧ closure U ⊆ V ∧
      (2 * π * (M : ℝ))⁻¹ * Real.log 2 ≤ Complex.ringModulus (V \ closure U) := by
  intro θ₀ U V
  obtain ⟨hm_pos, hm_le⟩ := mem_meromorphicPolesLE_iff.mp ha
  have ha_pole : a ∈ meromorphicPoles f := mem_meromorphicPoles_iff.mpr hm_pos
  obtain ⟨R', Φ, hR'_pos, hR'_lt, hΦ_an, hΦ_inj, _, _, _, hΦ_tract⟩ :=
    exists_poleTract_parametrization hfB hR₀ hS ha_pole
  set m := poleMultiplicity f a
  have hm_r_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let r_in : ℝ := R₂ ^ (-1 / (m : ℝ))
  let r_out : ℝ := (R₂ / 2) ^ (-1 / (m : ℝ))
  let r_max : ℝ := R' ^ (-1 / (m : ℝ))
  have hr_in_pos : 0 < r_in := Real.rpow_pos_of_pos (by linarith) _
  have hr_out_pos : 0 < r_out := Real.rpow_pos_of_pos (by linarith) _
  have hr_in_lt_out : r_in < r_out :=
    Real.rpow_lt_rpow_of_neg (by linarith) (by linarith)
      (div_neg_of_neg_of_pos (by norm_num) hm_r_pos)
  have hr_out_lt_max : r_out < r_max :=
    Real.rpow_lt_rpow_of_neg hR'_pos (by linarith) (div_neg_of_neg_of_pos (by norm_num) hm_r_pos)
  have hR₂_half : R₀ ≤ R₂ / 2 := by linarith
  have hR₂_ge : R₀ ≤ R₂ := by linarith
  have hΦ_out_eq : Φ '' Metric.ball 0 r_out = poleTract f a (R₂ / 2) :=
    (hΦ_tract (R₂ / 2) hR₂_half).1
  have hΦ_in_eq : Φ '' Metric.ball 0 r_in = poleTract f a R₂ := (hΦ_tract R₂ hR₂_ge).1
  have hΦ_cl_eq : Φ '' Metric.closedBall 0 r_in = closure (poleTract f a R₂) :=
    (hΦ_tract R₂ hR₂_ge).2.symm
  let F := desingInv θ₀ M ∘ Φ
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 r_out) := by
    refine ((analyticOnNhd_desingInv_openCone hlt M).differentiableOn.comp
      (hΦ_an.differentiableOn.mono (ball_subset_ball hr_out_lt_max.le)) ?_)
    intro u hu
    exact (hV_sub (hΦ_out_eq ▸ mem_image_of_mem Φ hu)).1
  have hF_inj : InjOn F (Metric.ball 0 r_out) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : Φ u₁ ∈ openExteriorCone θ₁ θ₂ (R₂ / 2) := hV_sub (hΦ_out_eq ▸ mem_image_of_mem Φ hu₁)
    have h2 : Φ u₂ ∈ openExteriorCone θ₁ θ₂ (R₂ / 2) := hV_sub (hΦ_out_eq ▸ mem_image_of_mem Φ hu₂)
    have hpow := congrArg (desingPow M) heq
    dsimp only [F, Function.comp_apply] at hpow
    rw [desingPow_desingInv_eq hlt hM h1.1, desingPow_desingInv_eq hlt hM h2.1] at hpow
    exact hΦ_inj (ball_subset_ball hr_out_lt_max.le hu₁)
      (ball_subset_ball hr_out_lt_max.le hu₂) hpow
  have hF_bih_out : Complex.IsBiholomorphicOn F (Metric.ball 0 r_out) V := by
    rw [Complex.isBiholomorphicOn_iff_of_isOpen isOpen_ball]
    refine ⟨hF_diff, ?_⟩
    rw [show V = F '' Metric.ball 0 r_out by simp only [V, F, image_comp, hΦ_out_eq]]
    exact hF_inj.bijOn_image
  have hF_bih_in : Complex.IsBiholomorphicOn F (Metric.ball 0 r_in) U := by
    rw [Complex.isBiholomorphicOn_iff_of_isOpen isOpen_ball]
    refine ⟨hF_diff.mono (ball_subset_ball hr_in_lt_out.le), ?_⟩
    rw [show U = F '' Metric.ball 0 r_in by simp only [U, F, image_comp, hΦ_in_eq]]
    exact (hF_inj.mono (ball_subset_ball hr_in_lt_out.le)).bijOn_image
  have hU_disk : Complex.IsConformalDisk U :=
    hF_bih_in.isConformalDisk_iff.mp (Complex.isConformalDisk_ball 0 hr_in_pos)
  have hV_disk : Complex.IsConformalDisk V :=
    hF_bih_out.isConformalDisk_iff.mp (Complex.isConformalDisk_ball 0 hr_out_pos)
  have hcl_eq : closure U = F '' Metric.closedBall 0 r_in := by
    have hcl_ball : Metric.closedBall (0 : ℂ) r_in ⊆ Metric.ball 0 r_out :=
      closedBall_subset_ball hr_in_lt_out
    have hcompact : IsCompact (F '' Metric.closedBall 0 r_in) :=
      isCompact_closedBall (0 : ℂ) r_in |>.image_of_continuousOn
        (hF_diff.continuousOn.mono hcl_ball)
    have hU_eq : U = F '' Metric.ball 0 r_in := by simp only [U, F, image_comp, hΦ_in_eq]
    refine Subset.antisymm ?_ ?_
    · exact closure_minimal (hU_eq ▸ image_mono ball_subset_closedBall) hcompact.isClosed
    · rintro _ ⟨u, hu, rfl⟩
      rw [hU_eq, mem_closure_iff_nhds]
      intro t ht
      have hFu : ContinuousAt F u :=
        (hF_diff.differentiableAt (isOpen_ball.mem_nhds (hcl_ball hu))).continuousAt
      have hne : u ∈ closure (Metric.ball (0 : ℂ) r_in) :=
        closure_ball (0 : ℂ) hr_in_pos.ne' ▸ hu
      obtain ⟨v, hv_pre, hv_ball⟩ := (mem_closure_iff_nhds.mp hne) (F ⁻¹' t) (hFu ht)
      exact ⟨F v, hv_pre, mem_image_of_mem F hv_ball⟩
  have hcl_sub : closure U ⊆ V := by
    rw [hcl_eq, show V = F '' Metric.ball 0 r_out by simp only [V, F, image_comp, hΦ_out_eq]]
    exact image_mono (closedBall_subset_ball hr_in_lt_out)
  have hdiff_eq : V \ closure U = F '' Complex.openAnnulusAt 0 r_in r_out := by
    rw [hcl_eq, show V = F '' Metric.ball 0 r_out by simp only [V, F, image_comp, hΦ_out_eq]]
    ext w
    simp only [Set.mem_sdiff, mem_image, Complex.mem_openAnnulusAt, sub_zero]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
      rw [mem_ball_zero_iff] at hu
      refine ⟨u, ⟨not_le.mp fun hle ↦ hnot ⟨u, mem_closedBall_zero_iff.mpr hle, rfl⟩, hu⟩, rfl⟩
    · rintro ⟨u, ⟨hu_gt, hu_lt⟩, rfl⟩
      refine ⟨⟨u, mem_ball_zero_iff.mpr hu_lt, rfl⟩, ?_⟩
      rintro ⟨v, hv, heq⟩
      have hv_lt : v ∈ Metric.ball 0 r_out := closedBall_subset_ball hr_in_lt_out hv
      have huv : v = u := hF_inj hv_lt (mem_ball_zero_iff.mpr hu_lt) heq
      subst huv
      exact hu_gt.not_ge (mem_closedBall_zero_iff.mp hv)
  have hbih_ann :
      Complex.IsBiholomorphicOn F (Complex.openAnnulusAt 0 r_in r_out) (V \ closure U) := by
    rw [Complex.isBiholomorphicOn_iff_of_isOpen (Complex.isOpen_openAnnulusAt 0 r_in r_out),
      hdiff_eq]
    have hann_sub : Complex.openAnnulusAt 0 r_in r_out ⊆ Metric.ball 0 r_out := fun _ h ↦
      mem_ball_zero_iff.mpr (by simpa using (Complex.mem_openAnnulusAt.mp h).2)
    exact ⟨hF_diff.mono hann_sub, (hF_inj.mono hann_sub).bijOn_image⟩
  have hmod_eq : Complex.ringModulus (V \ closure U) =
      (2 * π)⁻¹ * Real.log (r_out / r_in) := by
    rw [← hbih_ann.ringModulus_eq, Complex.ringModulus_openAnnulusAt 0 hr_in_pos hr_in_lt_out]
  have hratio : r_out / r_in = (2 : ℝ) ^ (1 / (m : ℝ)) := by
    dsimp [r_out, r_in]
    rw [← Real.div_rpow (by linarith) (by linarith),
      show (R₂ / 2) / R₂ = (2 : ℝ)⁻¹ by field_simp [(by linarith : R₂ ≠ 0)],
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_div, neg_neg]
  have hlog_ge : (1 / (M : ℝ)) * Real.log 2 ≤ Real.log (r_out / r_in) := by
    rw [hratio, Real.log_rpow (by norm_num)]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hm_r_pos (Nat.cast_le.mpr hm_le))
      (Real.log_nonneg (by norm_num))
  refine ⟨hU_disk, hV_disk, hcl_sub, ?_⟩
  rw [hmod_eq]
  have h1 : (2 * π * (M : ℝ))⁻¹ * Real.log 2 = (2 * π)⁻¹ * ((1 / (M : ℝ)) * Real.log 2) := by
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left hlog_ge (by positivity)

/-- **Lemma 5.5 (Uniform Koebe distortion for arbitrary compositions of 3-step branches)**:
there exists $K \ge 1$ depending only on $M$ (via the uniform annulus modulus
$m = (2 \pi M)^{-1} \log 2$) such that every finite composition
$F = \Phi_1 \circ \dots \circ \Phi_n$ ($n \ge 1$) of 3-step branches satisfies
$\|F'(\xi_1)\| \le K \|F'(\xi_2)\|$ for all $\xi_1, \xi_2 \in \Omega$. -/
private lemma threeStepBranch_props_and_range {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ} (hM : 1 ≤ M)
    {θ₁ θ₂ R₂ : ℝ} (hlt : θ₂ - θ₁ < 2 * π)
    (hR₂_half : (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂ / 2)
    {a₁ : ℂ} (ha₁ : a₁ ∈ meromorphicPoles f ∧ poleMultiplicity f a₁ = M ∧
      4 * R₂ < ‖a₁‖ ∧ poleTract f a₁ (R₂ / 2) ⊆ openExteriorCone θ₁ θ₂ (R₂ / 2))
    {a₂ : ℂ} (ha₂ : a₂ ∈ meromorphicPolesLE f M ∧ 4 * R₂ < ‖a₂‖ ∧
      poleTract f a₂ (R₂ / 2) ⊆ openExteriorCone θ₁ θ₂ (R₂ / 2))
    {g₁ : ℂ → ℂ} (hg₁ : AnalyticOnNhd ℂ g₁ (openExteriorCone θ₁ θ₂ (R₂ / 2)) ∧
      MapsTo g₁ (openExteriorCone θ₁ θ₂ (R₂ / 2)) (poleTract f a₁ (R₂ / 2) \ {a₁}) ∧
      ∀ w ∈ openExteriorCone θ₁ θ₂ (R₂ / 2), meroEval f (g₁ w) = w)
    {g₂ : ℂ → ℂ} (hg₂ : AnalyticOnNhd ℂ g₂ (openExteriorCone θ₁ θ₂ (R₂ / 2)) ∧
      MapsTo g₂ (openExteriorCone θ₁ θ₂ (R₂ / 2)) (poleTract f a₂ (R₂ / 2) \ {a₂}) ∧
      ∀ w ∈ openExteriorCone θ₁ θ₂ (R₂ / 2), meroEval f (g₂ w) = w) :
    let θ₀ := (θ₁ + θ₂) / 2
    let Ω := desingInv θ₀ M '' openExteriorCone θ₁ θ₂ (R₂ / 2)
    let Φ := desingBranch θ₀ M g₁ ∘ desingBranch θ₀ M g₂ ∘ desingBranch θ₀ M g₁
    DifferentiableOn ℂ Φ Ω ∧ InjOn Φ Ω ∧
      MapsTo Φ Ω (desingInv θ₀ M '' poleTract f a₁ R₂) ∧ MapsTo Φ Ω Ω := by
  intro θ₀ Ω Φ
  have hRz_le : R₀ ≤ zeroAvoidanceThreshold f R₀ := le_zeroAvoidanceThreshold f R₀
  have hRz_pos : 0 < zeroAvoidanceThreshold f R₀ := zeroAvoidanceThreshold_pos f hR₀
  have hR₂_half_pos : 0 < R₂ / 2 :=
    (by positivity : 0 < (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀).trans_le hR₂_half
  have h2R₀_le : 2 * R₀ ≤ R₂ := by
    have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    nlinarith
  have hU₁_sub := ha₁.2.2.2
  have hU₂_sub := ha₂.2.2
  obtain ⟨hd₁, hi₁, hm₁_maps, _⟩ := desingBranch_props hlt hM hR₂_half_pos hU₁_sub
    hg₁.1 (fun w₁ hw₁ w₂ hw₂ heq ↦ by rw [← hg₁.2.2 w₁ hw₁, ← hg₁.2.2 w₂ hw₂, heq])
    (fun w hw ↦ (hg₁.2.1 hw).1)
  obtain ⟨hd₂, hi₂, hm₂_maps, hp₂⟩ := desingBranch_props hlt hM hR₂_half_pos hU₂_sub
    hg₂.1 (fun w₁ hw₁ w₂ hw₂ heq ↦ by rw [← hg₂.2.2 w₁ hw₁, ← hg₂.2.2 w₂ hw₂, heq])
    (fun w hw ↦ (hg₂.2.1 hw).1)
  have hmaps₁_Ω : MapsTo (desingBranch θ₀ M g₁) Ω Ω := hm₁_maps.mono_right (image_mono hU₁_sub)
  have hmaps₂_Ω : MapsTo (desingBranch θ₀ M g₂) Ω Ω := hm₂_maps.mono_right (image_mono hU₂_sub)
  have hmaps_in_R₂ : MapsTo Φ Ω (desingInv θ₀ M '' poleTract f a₁ R₂) := by
    intro ξ hξ
    have hη₁ : desingBranch θ₀ M g₁ ξ ∈ Ω := hmaps₁_Ω hξ
    let w₂ := desingPow M (desingBranch θ₀ M g₂ (desingBranch θ₀ M g₁ ξ))
    have hw₂_tract : w₂ ∈ poleTract f a₂ (R₂ / 2) := by
      change desingPow M (desingBranch θ₀ M g₂ _) ∈ _
      rw [hp₂ _ hη₁]
      exact (hg₂.2.1 ((Complex.isBiholomorphicOn_iff.mp
        (isBiholomorphicOn_desingPow_openExteriorCone hlt hM hR₂_half_pos)).2.1.mapsTo hη₁)).1
    obtain ⟨_, hκ_le, hnb⟩ := norm_mem_poleTract_bounds hfB hR₀ hS hM hR₂_half
    have ha₂0 : a₂ ≠ 0 := norm_pos_iff.mp (by linarith [ha₂.2.1])
    have hw₂_norm : R₂ < ‖w₂‖ := by
      have hlow := (hnb a₂ ha₂.1 ha₂0 w₂ hw₂_tract).2.1
      have hκ_pos :
          0 < (1 - 16 * (zeroAvoidanceThreshold f R₀ / (R₂ / 2)) ^ (1 / (M : ℝ)))⁻¹ := by
        linarith
      have h12 : (1 / 2 : ℝ) * ‖a₂‖ ≤ ‖w₂‖ :=
        (mul_le_mul_of_nonneg_right (by rw [one_div]; exact inv_anti₀ hκ_pos hκ_le)
          (norm_nonneg _)).trans hlow
      linarith [ha₂.2.1]
    have hw₂_cone : w₂ ∈ openExteriorCone θ₁ θ₂ (R₂ / 2) := hU₂_sub hw₂_tract
    have hg₁_w₂_half : g₁ w₂ ∈ poleTract f a₁ (R₂ / 2) := (hg₁.2.1 hw₂_cone).1
    have hg₁_w₂_R₂ : g₁ w₂ ∈ poleTract f a₁ R₂ :=
      mem_poleTract_of_mem_half_of_norm_meroEval hfB hR₀ hS ha₁.1 h2R₀_le hg₁_w₂_half
        (by rw [hg₁.2.2 w₂ hw₂_cone]; exact hw₂_norm)
    change desingInv θ₀ M (g₁ w₂) ∈ desingInv θ₀ M '' poleTract f a₁ R₂
    exact mem_image_of_mem _ hg₁_w₂_R₂
  refine ⟨hd₁.comp (hd₂.comp hd₁ hmaps₁_Ω) (fun ξ hξ ↦ hmaps₂_Ω (hmaps₁_Ω hξ)),
    hi₁.comp (hi₂.comp hi₁ hmaps₁_Ω) (fun ξ hξ ↦ hmaps₂_Ω (hmaps₁_Ω hξ)),
    hmaps_in_R₂,
    hmaps_in_R₂.mono_right
      (image_mono ((antitone_poleTract f a₁ (by linarith)).trans hU₁_sub))⟩

private lemma foldr_threeStep_comp (m : ℕ) (Ψ : Fin m → ℂ → ℂ) (g : ℂ → ℂ) :
    Fin.foldr m (fun k acc ↦ Ψ k ∘ acc) g = (Fin.foldr m (fun k acc ↦ Ψ k ∘ acc) id) ∘ g := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih => rw [Fin.foldr_succ, Fin.foldr_succ, ih (fun k ↦ Ψ k.succ) g,
      ih (fun k ↦ Ψ k.succ) id]; rfl

private lemma foldr_threeStep_props (Ω : Set ℂ) (m : ℕ) (Ψ : Fin m → ℂ → ℂ)
    (hΨ : ∀ k, DifferentiableOn ℂ (Ψ k) Ω ∧ InjOn (Ψ k) Ω ∧ MapsTo (Ψ k) Ω Ω) :
    DifferentiableOn ℂ (Fin.foldr m (fun k acc ↦ Ψ k ∘ acc) id) Ω ∧
      InjOn (Fin.foldr m (fun k acc ↦ Ψ k ∘ acc) id) Ω ∧
      MapsTo (Fin.foldr m (fun k acc ↦ Ψ k ∘ acc) id) Ω Ω := by
  induction m with
  | zero => exact ⟨differentiableOn_id, Function.injective_id.injOn, mapsTo_id _⟩
  | succ m ih =>
    obtain ⟨hd_t, hi_t, hm_t⟩ := ih (fun k ↦ Ψ k.succ) (fun k ↦ hΨ k.succ)
    rw [Fin.foldr_succ]
    exact ⟨(hΨ 0).1.comp hd_t hm_t, (hΨ 0).2.1.comp hi_t hm_t, (hΨ 0).2.2.comp hm_t⟩

private lemma single_threeStep_osc {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ} (hM : 1 ≤ M)
    {θ₁ θ₂ R₂ : ℝ} (hlt : θ₂ - θ₁ < 2 * π)
    (hR₂_half : (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂ / 2)
    {a₁ : ℂ} (ha₁ : a₁ ∈ meromorphicPoles f ∧ poleMultiplicity f a₁ = M ∧
      4 * R₂ < ‖a₁‖ ∧ poleTract f a₁ (R₂ / 2) ⊆ openExteriorCone θ₁ θ₂ (R₂ / 2))
    {a₂ : ℂ} (ha₂ : a₂ ∈ meromorphicPolesLE f M ∧ 4 * R₂ < ‖a₂‖ ∧
      poleTract f a₂ (R₂ / 2) ⊆ openExteriorCone θ₁ θ₂ (R₂ / 2))
    {g₁ : ℂ → ℂ} (hg₁ : AnalyticOnNhd ℂ g₁ (openExteriorCone θ₁ θ₂ (R₂ / 2)) ∧
      MapsTo g₁ (openExteriorCone θ₁ θ₂ (R₂ / 2)) (poleTract f a₁ (R₂ / 2) \ {a₁}) ∧
      ∀ w ∈ openExteriorCone θ₁ θ₂ (R₂ / 2), meroEval f (g₁ w) = w)
    {g₂ : ℂ → ℂ} (hg₂ : AnalyticOnNhd ℂ g₂ (openExteriorCone θ₁ θ₂ (R₂ / 2)) ∧
      MapsTo g₂ (openExteriorCone θ₁ θ₂ (R₂ / 2)) (poleTract f a₂ (R₂ / 2) \ {a₂}) ∧
      ∀ w ∈ openExteriorCone θ₁ θ₂ (R₂ / 2), meroEval f (g₂ w) = w)
    {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ ∈ desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ (R₂ / 2))
    (hζ₂ : ζ₂ ∈ desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ (R₂ / 2)) :
    let θ₀ := (θ₁ + θ₂) / 2
    let Φ := desingBranch θ₀ M g₁ ∘ desingBranch θ₀ M g₂ ∘ desingBranch θ₀ M g₁
    let K₁ : ℝ := (2 * (48 : ℝ) ^ 3) * (2 * (48 * (M : ℝ)) ^ 3)
    ‖deriv Φ ζ₁‖ ≤ K₁ * ‖deriv Φ ζ₂‖ := by
  intro θ₀ Φ K₁
  have hRz_pos : 0 < zeroAvoidanceThreshold f R₀ := zeroAvoidanceThreshold_pos f hR₀
  have hR₂_half_pos : 0 < R₂ / 2 :=
    (by positivity : 0 < (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀).trans_le hR₂_half
  have ha₁0 : a₁ ≠ 0 := norm_pos_iff.mp (by linarith [ha₁.2.2.1])
  have ha₂0 : a₂ ≠ 0 := norm_pos_iff.mp (by linarith [ha₂.2.1])
  have hb₁ := norm_deriv_threeStepBranch_bounds hfB hR₀ hS hM hlt hR₂_half ha₁.1
    ha₁.2.1 ha₁0 ha₂.1 ha₂0 ha₁.2.2.2 ha₂.2.2 hg₁.1 hg₁.2.1 hg₁.2.2 hg₂.1 hg₂.2.1 hg₂.2.2 hζ₁
  have hb₂ := norm_deriv_threeStepBranch_bounds hfB hR₀ hS hM hlt hR₂_half ha₁.1
    ha₁.2.1 ha₁0 ha₂.1 ha₂0 ha₁.2.2.2 ha₂.2.2 hg₁.1 hg₁.2.1 hg₁.2.2 hg₂.1 hg₂.2.1 hg₂.2.2 hζ₂
  let W : ℝ := poleScale f a₁ ^ 2 /
      ‖a₁‖ ^ (2 + 1 / (poleMultiplicity f a₂ : ℝ) + 1 / (M : ℝ)) *
    (poleScale f a₂ / ‖a₂‖ ^ (1 + 1 / (M : ℝ)))
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : W ≤ 2 * (48 * (M : ℝ)) ^ 3 * ‖deriv Φ ζ₂‖ := by
    have hmul := mul_le_mul_of_nonneg_left hb₂.1 (by positivity : 0 ≤ 2 * (48 * (M : ℝ)) ^ 3)
    have hcancel : 2 * (48 * (M : ℝ)) ^ 3 * (1 / (2 * (48 * (M : ℝ)) ^ 3) * W) = W := by
      field_simp [hM_pos.ne']
    linarith
  calc ‖deriv Φ ζ₁‖ ≤ 2 * (48 : ℝ) ^ 3 * W := hb₁.2
    _ ≤ 2 * (48 : ℝ) ^ 3 * (2 * (48 * (M : ℝ)) ^ 3 * ‖deriv Φ ζ₂‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K₁ * ‖deriv Φ ζ₂‖ := by dsimp [K₁]; ring

theorem norm_deriv_comp_threeStep_le {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ} (hM : 1 ≤ M)
    {θ₁ θ₂ R₂ : ℝ} (hlt : θ₂ - θ₁ < 2 * π)
    (hR₂_half : (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂ / 2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (a₁ : Fin n → ℂ),
        (∀ k, a₁ k ∈ meromorphicPoles f ∧ poleMultiplicity f (a₁ k) = M ∧
          4 * R₂ < ‖a₁ k‖ ∧ poleTract f (a₁ k) (R₂ / 2) ⊆ openExteriorCone θ₁ θ₂ (R₂ / 2)) →
      ∀ (a₂ : Fin n → ℂ),
        (∀ k, a₂ k ∈ meromorphicPolesLE f M ∧ 4 * R₂ < ‖a₂ k‖ ∧
          poleTract f (a₂ k) (R₂ / 2) ⊆ openExteriorCone θ₁ θ₂ (R₂ / 2)) →
      ∀ (g₁ : Fin n → ℂ → ℂ),
        (∀ k, AnalyticOnNhd ℂ (g₁ k) (openExteriorCone θ₁ θ₂ (R₂ / 2)) ∧
          MapsTo (g₁ k) (openExteriorCone θ₁ θ₂ (R₂ / 2)) (poleTract f (a₁ k) (R₂ / 2) \ {a₁ k}) ∧
          ∀ w ∈ openExteriorCone θ₁ θ₂ (R₂ / 2), meroEval f (g₁ k w) = w) →
      ∀ (g₂ : Fin n → ℂ → ℂ),
        (∀ k, AnalyticOnNhd ℂ (g₂ k) (openExteriorCone θ₁ θ₂ (R₂ / 2)) ∧
          MapsTo (g₂ k) (openExteriorCone θ₁ θ₂ (R₂ / 2)) (poleTract f (a₂ k) (R₂ / 2) \ {a₂ k}) ∧
          ∀ w ∈ openExteriorCone θ₁ θ₂ (R₂ / 2), meroEval f (g₂ k w) = w) →
      ∀ {ξ₁ ξ₂ : ℂ},
      ξ₁ ∈ desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ (R₂ / 2) →
      ξ₂ ∈ desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ (R₂ / 2) →
      let θ₀ := (θ₁ + θ₂) / 2
      let Φ : Fin n → ℂ → ℂ := fun k ↦
        desingBranch θ₀ M (g₁ k) ∘ desingBranch θ₀ M (g₂ k) ∘ desingBranch θ₀ M (g₁ k)
      ‖deriv (Fin.foldr n (fun k acc ↦ Φ k ∘ acc) id) ξ₁‖ ≤
        K * ‖deriv (Fin.foldr n (fun k acc ↦ Φ k ∘ acc) id) ξ₂‖ := by
  have hm_pos : 0 < (2 * π * (M : ℝ))⁻¹ * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
    positivity
  obtain ⟨K₂, hK₂_ge1, hKoebe⟩ := Complex.exists_koebe_distortion_of_nested_conformalDisk hm_pos
  let K₁ : ℝ := (2 * (48 : ℝ) ^ 3) * (2 * (48 * (M : ℝ)) ^ 3)
  have hK₁_ge1 : 1 ≤ K₁ := by
    have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
    have h48 : (1 : ℝ) ≤ (48 * (M : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
    dsimp [K₁]; nlinarith
  refine ⟨K₂ * K₁, one_le_mul_of_one_le_of_one_le hK₂_ge1 hK₁_ge1, ?_⟩
  intro n hn a₁ ha₁ a₂ ha₂ g₁ hg₁ g₂ hg₂ ξ₁ ξ₂ hξ₁ hξ₂ θ₀ Φ
  have hRz_le : R₀ ≤ zeroAvoidanceThreshold f R₀ := le_zeroAvoidanceThreshold f R₀
  have hRz_pos : 0 < zeroAvoidanceThreshold f R₀ := zeroAvoidanceThreshold_pos f hR₀
  have hR₂_half_pos : 0 < R₂ / 2 :=
    (by positivity : 0 < (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀).trans_le hR₂_half
  have h2R₀_le : 2 * R₀ ≤ R₂ := by
    have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    nlinarith
  let Ω_hat := openExteriorCone θ₁ θ₂ (R₂ / 2)
  let Ω := desingInv θ₀ M '' Ω_hat
  have hΩ_open : IsOpen Ω :=
    (isBiholomorphicOn_desingPow_openExteriorCone hlt hM hR₂_half_pos).isOpen_iff.mpr
      (isOpen_openExteriorCone hlt.le hR₂_half_pos)
  have hΦ_props : ∀ k : Fin n, DifferentiableOn ℂ (Φ k) Ω ∧ InjOn (Φ k) Ω ∧
      MapsTo (Φ k) Ω (desingInv θ₀ M '' poleTract f (a₁ k) R₂) ∧ MapsTo (Φ k) Ω Ω := fun k ↦
    threeStepBranch_props_and_range hfB hR₀ hS hM hlt hR₂_half (ha₁ k) (ha₂ k) (hg₁ k) (hg₂ k)
  have hsingle : ∀ (k : Fin n) {ζ₁ ζ₂ : ℂ}, ζ₁ ∈ Ω → ζ₂ ∈ Ω →
      ‖deriv (Φ k) ζ₁‖ ≤ K₁ * ‖deriv (Φ k) ζ₂‖ := fun k _ _ hζ₁ hζ₂ ↦
    single_threeStep_osc hfB hR₀ hS hM hlt hR₂_half (ha₁ k) (ha₂ k) (hg₁ k) (hg₂ k) hζ₁ hζ₂
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  cases m with
  | zero =>
    have hfun : Fin.foldr 1 (fun k acc ↦ Φ k ∘ acc) id = Φ 0 := by ext z; simp [Fin.foldr_succ]
    rw [hfun]
    calc ‖deriv (Φ 0) ξ₁‖ ≤ K₁ * ‖deriv (Φ 0) ξ₂‖ := hsingle 0 hξ₁ hξ₂
      _ = 1 * (K₁ * ‖deriv (Φ 0) ξ₂‖) := (one_mul _).symm
      _ ≤ K₂ * (K₁ * ‖deriv (Φ 0) ξ₂‖) := mul_le_mul_of_nonneg_right hK₂_ge1 (by positivity)
      _ = (K₂ * K₁) * ‖deriv (Φ 0) ξ₂‖ := by ring
  | succ p =>
    let m := p + 1
    let F_front := Fin.foldr m (fun k acc ↦ Φ k.castSucc ∘ acc) id
    let φ_last := Φ (Fin.last m)
    have hsplit : Fin.foldr (m + 1) (fun k acc ↦ Φ k ∘ acc) id = F_front ∘ φ_last := by
      rw [Fin.foldr_succ_last, foldr_threeStep_comp]
      rfl
    obtain ⟨hF_diff, hF_inj, _⟩ := foldr_threeStep_props Ω m (fun k ↦ Φ k.castSucc) fun k ↦
      ⟨(hΦ_props k.castSucc).1, (hΦ_props k.castSucc).2.1, (hΦ_props k.castSucc).2.2.2⟩
    have ha₁_last_le : a₁ (Fin.last m) ∈ meromorphicPolesLE f M :=
      mem_meromorphicPolesLE_iff.mpr
        ⟨mem_meromorphicPoles_iff.mp (ha₁ (Fin.last m)).1, (ha₁ (Fin.last m)).2.1.le⟩
    have hV_sub : poleTract f (a₁ (Fin.last m)) (R₂ / 2) ⊆ Ω_hat := (ha₁ (Fin.last m)).2.2.2
    obtain ⟨hU_disk, hV_disk, hcl_sub, hmod⟩ :=
      exists_conformalDisk_nest_of_poleTract hfB hR₀ hS hM hlt h2R₀_le ha₁_last_le hV_sub
    let U := desingInv θ₀ M '' poleTract f (a₁ (Fin.last m)) R₂
    let V := desingInv θ₀ M '' poleTract f (a₁ (Fin.last m)) (R₂ / 2)
    have hV_Ω : V ⊆ Ω := image_mono hV_sub
    have hw₁_U : φ_last ξ₁ ∈ U := (hΦ_props (Fin.last m)).2.2.1 hξ₁
    have hw₂_U : φ_last ξ₂ ∈ U := (hΦ_props (Fin.last m)).2.2.1 hξ₂
    have hkoebe_front : ‖deriv F_front (φ_last ξ₁)‖ ≤ K₂ * ‖deriv F_front (φ_last ξ₂)‖ :=
      (hKoebe hU_disk hV_disk hcl_sub hmod (hF_diff.mono hV_Ω) (hF_inj.mono hV_Ω)
        (subset_closure hw₂_U) (subset_closure hw₁_U)).2.1
    have hlast_single : ‖deriv φ_last ξ₁‖ ≤ K₁ * ‖deriv φ_last ξ₂‖ :=
      hsingle (Fin.last m) hξ₁ hξ₂
    have hd_last₁ : HasDerivAt φ_last (deriv φ_last ξ₁) ξ₁ :=
      ((hΦ_props (Fin.last m)).1.differentiableAt (hΩ_open.mem_nhds hξ₁)).hasDerivAt
    have hd_last₂ : HasDerivAt φ_last (deriv φ_last ξ₂) ξ₂ :=
      ((hΦ_props (Fin.last m)).1.differentiableAt (hΩ_open.mem_nhds hξ₂)).hasDerivAt
    have hd_front₁ : HasDerivAt F_front (deriv F_front (φ_last ξ₁)) (φ_last ξ₁) :=
      (hF_diff.differentiableAt (hΩ_open.mem_nhds ((hΦ_props (Fin.last m)).2.2.2 hξ₁))).hasDerivAt
    have hd_front₂ : HasDerivAt F_front (deriv F_front (φ_last ξ₂)) (φ_last ξ₂) :=
      (hF_diff.differentiableAt (hΩ_open.mem_nhds ((hΦ_props (Fin.last m)).2.2.2 hξ₂))).hasDerivAt
    rw [hsplit, (hd_front₁.comp ξ₁ hd_last₁).deriv, (hd_front₂.comp ξ₂ hd_last₂).deriv,
      norm_mul, norm_mul]
    calc ‖deriv F_front (φ_last ξ₁)‖ * ‖deriv φ_last ξ₁‖
        ≤ (K₂ * ‖deriv F_front (φ_last ξ₂)‖) * (K₁ * ‖deriv φ_last ξ₂‖) :=
          mul_le_mul hkoebe_front hlast_single (by positivity) (by positivity)
      _ = (K₂ * K₁) * (‖deriv F_front (φ_last ξ₂)‖ * ‖deriv φ_last ξ₂‖) := by ring

end DesingularizedBranches

end Papers.arxiv_2103_02254
