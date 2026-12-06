module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Rodriguez, "Longitudinal shock waves
   in a class of semi-infinite stretch-limited elastic strings", arXiv:2102.07600,
   https://arxiv.org/abs/2102.07600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07600.WaveDomain

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Local Well-Posedness, Arbitrary-Horizon Uniqueness, Continuation, and Maximal Solutions

Local existence and uniqueness of classical shock solutions for classical shock front initial data,
arbitrary-horizon uniqueness, local continuation at arbitrary pre-blowup time `T₀ ≥ 0` via the
implicit function theorem, and existence and uniqueness of maximal classical shock solutions on
`[0, T_+)`.

## Main declarations

- `Papers.arxiv_2102_07600.IsShockSolutionOn.toIco`,
  `Papers.arxiv_2102_07600.IsShockSolutionOn.congr`,
  `Papers.arxiv_2102_07600.IsShockSolutionOn.σ_deriv_eq_barChi`,
  `Papers.arxiv_2102_07600.IsShockSolutionOn.hasDerivWithinAt_σ_Ici`: ODE characterization and
  restriction/congruence utilities for classical shock solutions on `[0, T]`.
- `Papers.arxiv_2102_07600.IsShockSolutionOnIco.σ_strictMonoOn`,
  `Papers.arxiv_2102_07600.IsShockSolutionOnIco.σ_sub_t_ge`,
  `Papers.arxiv_2102_07600.IsShockSolutionOnIco.hasDerivAt_σ`,
  `Papers.arxiv_2102_07600.IsShockSolutionOnIco.deriv_σ_eq_barChi`,
  `Papers.arxiv_2102_07600.IsShockSolutionOnIco.deriv_σ_gt_one`,
  `Papers.arxiv_2102_07600.IsShockSolutionOnIco.barChi_partialS_bounds`: structural properties
  of half-open solutions on `[0, T)`.
- `Papers.arxiv_2102_07600.shockSolutionOn_unique`,
  `Papers.arxiv_2102_07600.shockSolutionOnIco_unique`: arbitrary-horizon uniqueness of classical
  shock solutions on `[0, T]` and `[0, T)`.
- `Papers.arxiv_2102_07600.local_shockSolution_exists`,
  `Papers.arxiv_2102_07600.extend_shockSolutionOn_at_time`,
  `Papers.arxiv_2102_07600.wellposedness`: local existence, local continuation at arbitrary
  `T₀ < p.finalTime` via the implicit function theorem, and local well-posedness.
- `Papers.arxiv_2102_07600.maximal_shock_solution_exists`,
  `Papers.arxiv_2102_07600.IsMaximalShockSolution.unique`: existence and uniqueness of maximal
  classical shock solutions on `[0, T_+)`.

## Source correspondence

- Local existence, arbitrary-horizon uniqueness, and maximal interval `[0, T_+)`:
  `LongMotionSLStrings2.tex`, Section 3.2, Theorem 3.3 (`p:wellposedness`)
  and Proposition 3.4 (`p:cont_criterion`).

## Formalization Notes

- Local continuation across `T₀` requires `(T₀ : WithTop ℝ) < p.finalTime` (when `ζ > 0`,
  `T₀ < (N₁ - τ) / ζ`) so that the asymptotic tension at infinity stays strictly below `N₁`.
-/

namespace Papers.arxiv_2102_07600

open Filter Set Topology
open scoped NNReal

public section

/-! ### 1. ODE Characterization, Congruence, and Half-Open Utilities -/

namespace IsShockSolutionOn

/-- Every classical shock solution on `[0, T]` restricts to a classical shock solution on
`[0, T)`. -/
theorem toIco {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ) :
    IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ (T : WithTop ℝ) χ N σ :=
  isShockSolutionOnIco_mk (WithTop.coe_pos.mpr h.hT_pos) fun _ ht0 htT ↦
    h.mono ht0 (WithTop.coe_lt_coe.mp htT).le

/-- Congruence of classical shock solutions on `[0, T]` along equal values on `[0, T]` and
`[0, ∞) × [0, T]` when `σ₀ ≥ 0`. -/
theorem congr {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N χ' N' : ℝ × ℝ → ℝ} {σ σ' : ℝ → ℝ} (hσ₀ : 0 ≤ σ₀)
    (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    (hσ_eq : Set.EqOn σ' σ (Set.Icc 0 T))
    (hχ_eq : Set.EqOn χ' χ (Set.Ici 0 ×ˢ Set.Icc 0 T))
    (hN_eq' : Set.EqOn N' N (Set.Ici 0 ×ˢ Set.Icc 0 T)) :
    IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ' N' σ' := by
  have hE_eq : extensibleRegion σ' (Set.Icc 0 T) = extensibleRegion σ (Set.Icc 0 T) := by
    ext ⟨s, t⟩
    simp only [mem_extensibleRegion]
    exact ⟨fun ⟨ht, hs⟩ ↦ ⟨ht, hσ_eq ht ▸ hs⟩, fun ⟨ht, hs⟩ ↦ ⟨ht, (hσ_eq ht).symm ▸ hs⟩⟩
  have hE_sub : extensibleRegion σ (Set.Icc 0 T) ⊆ Set.Ici 0 ×ˢ Set.Icc 0 T := by
    rintro ⟨s, t⟩ hq
    rw [mem_extensibleRegion] at hq
    exact ⟨le_trans (le_trans hσ₀ (h.hσ_ge t hq.1)) hq.2, hq.1⟩
  have hχ_E : Set.EqOn χ' χ (extensibleRegion σ (Set.Icc 0 T)) := hχ_eq.mono hE_sub
  have hN_E : Set.EqOn N' N (extensibleRegion σ (Set.Icc 0 T)) := hN_eq'.mono hE_sub
  have hS_E : Set.EqOn (partialS (extensibleRegion σ (Set.Icc 0 T)) χ')
      (partialS (extensibleRegion σ (Set.Icc 0 T)) χ) (extensibleRegion σ (Set.Icc 0 T)) :=
    fun q hq ↦ partialS_congrOn hχ_E hq
  have hT_E : Set.EqOn (partialT (extensibleRegion σ (Set.Icc 0 T)) χ')
      (partialT (extensibleRegion σ (Set.Icc 0 T)) χ) (extensibleRegion σ (Set.Icc 0 T)) :=
    fun q hq ↦ partialT_congrOn hχ_E hq
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, h.hT_pos.le⟩
  refine
    { hT_pos := h.hT_pos
      hχ_cont := h.hχ_cont.congr hχ_eq
      hσ_smooth := h.hσ_smooth.congr hσ_eq
      hσ_zero := by rw [hσ_eq h0_mem, h.hσ_zero]
      hσ_ge := fun t ht ↦ by rw [hσ_eq ht]; exact h.hσ_ge t ht
      hχ_smooth := hE_eq ▸ h.hχ_smooth.congr hχ_E
      hN_smooth := hE_eq ▸ h.hN_smooth.congr hN_E
      hN_eq := fun q hq ↦ by
        rw [hE_eq] at hq ⊢; rw [hN_E hq, hS_E hq]; exact h.hN_eq q hq
      hN_bounds := fun q hq ↦ by
        rw [hE_eq] at hq; rw [hN_E hq]; exact h.hN_bounds q hq
      hχ_front := fun t ht ↦ by
        have hq : (σ t, t) ∈ Set.Ici 0 ×ˢ Set.Icc 0 T := ⟨le_trans hσ₀ (h.hσ_ge t ht), ht⟩
        rw [hσ_eq ht, hχ_eq hq]; exact h.hχ_front t ht
      hσ_deriv := fun t ht ↦ by
        have hq : (σ t, t) ∈ extensibleRegion σ (Set.Icc 0 T) :=
          mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
        rw [hE_eq, derivWithin_congr hσ_eq (hσ_eq ht), hσ_eq ht, hT_E hq, hN_E hq]
        exact h.hσ_deriv t ht
      hσ_deriv_gt_one := fun t ht ↦ by
        rw [derivWithin_congr hσ_eq (hσ_eq ht)]; exact h.hσ_deriv_gt_one t ht
      hχ_inext := fun t ht s hs ↦ by
        rw [hσ_eq ht] at hs
        have hmem : (s, t) ∈ Set.Ici 0 ×ˢ Set.Icc 0 T := ⟨hs.1, ht⟩
        rw [hχ_eq hmem]; exact h.hχ_inext t ht s hs
      hN_inext := fun t ht s hs ↦ by
        rw [hσ_eq ht] at hs
        have hmem : (s, t) ∈ Set.Ici 0 ×ˢ Set.Icc 0 T := ⟨hs.1, ht⟩
        have hq : (σ t, t) ∈ Set.Ici 0 ×ˢ Set.Icc 0 T := ⟨le_trans hσ₀ (h.hσ_ge t ht), ht⟩
        rw [hN_eq' hmem, hσ_eq ht, hN_eq' hq, derivWithin_congr hσ_eq (hσ_eq ht)]
        exact h.hN_inext t ht s hs
      hwave := fun q hq ↦ by
        rw [hE_eq] at hq ⊢
        rw [partialT_congrOn hT_E hq, partialS_congrOn hS_E hq]; exact h.hwave q hq
      hbc_inf := fun t ht ↦ by
        rw [hE_eq]
        refine (h.hbc_inf t ht).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (σ t)] with s hs
        exact (hS_E (mem_extensibleRegion.mpr ⟨ht, hs⟩)).symm
      hinit_χ := fun s hs ↦ by
        have hmem : (s, (0 : ℝ)) ∈ Set.Ici 0 ×ˢ Set.Icc 0 T := ⟨le_trans hσ₀ hs, h0_mem⟩
        rw [hχ_eq hmem]; exact h.hinit_χ s hs
      hinit_χt := fun s hs ↦ by
        have hq : (s, (0 : ℝ)) ∈ extensibleRegion σ (Set.Icc 0 T) :=
          mem_extensibleRegion.mpr ⟨h0_mem, by simpa [h.hσ_zero] using hs⟩
        rw [hE_eq, hT_E hq]; exact h.hinit_χt s hs }

/-- On `[0, T]`, the shock front derivative satisfies the ODE driven by `barChi`. -/
theorem σ_deriv_eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    derivWithin σ (Set.Icc 0 T) t =
      fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (0, 1) /
        (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0)) := by
  have hq : (σ t, t) ∈ extensibleRegion σ (Set.Icc 0 T) := mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
  rw [h.hσ_deriv t ht, h.partialT_eq_barChi hq, h.hN_eq (σ t, t) hq, h.partialS_eq_barChi hq]

/-- For `t ∈ [0, T)`, the shock front `σ` satisfies `HasDerivWithinAt` on `[t, ∞)` for the
`barChi` shock-speed ODE. -/
theorem hasDerivWithinAt_σ_Ici {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt σ
      (fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (0, 1) /
        (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0)))
      (Set.Ici t) t := by
  have ht_icc : t ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self ht
  have hd : HasDerivWithinAt σ (derivWithin σ (Set.Icc 0 T) t) (Set.Icc 0 T) t :=
    ((h.hσ_smooth.of_le (by norm_num)).differentiableOn one_ne_zero t ht_icc).hasDerivWithinAt
  rw [h.σ_deriv_eq_barChi ht_icc] at hd
  exact hd.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Ico_mem_nhdsGE ht.2) fun _ hτ ↦ ⟨le_trans ht.1 hτ.1, hτ.2.le⟩)

end IsShockSolutionOn

namespace IsShockSolutionOnIco

private theorem exists_restrict_gt {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < T) :
    ∃ T' : ℝ, t < T' ∧ 0 < T' ∧ (T' : WithTop ℝ) < T ∧
      IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T' χ N σ := by
  cases T with
  | top =>
    refine ⟨t + 1, by linarith, by linarith, WithTop.coe_lt_top _,
      h.on_Icc (by linarith) (WithTop.coe_lt_top _)⟩
  | coe Tr =>
    have ht_lt : t < Tr := WithTop.coe_lt_coe.mp ht
    refine ⟨(t + Tr) / 2, by linarith, by linarith, WithTop.coe_lt_coe.mpr (by linarith),
      h.on_Icc (by linarith) (WithTop.coe_lt_coe.mpr (by linarith))⟩

/-- On `[0, T)`, the shock front `σ` is strictly increasing. -/
theorem σ_strictMonoOn {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ) :
    StrictMonoOn σ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T} := by
  intro t₁ ht₁ t₂ ht₂ hlt
  obtain ⟨T', _, ht₂T', _, hsol⟩ := h.exists_restrict ht₂.1 ht₂.2
  exact hsol.σ_strictMonoOn ⟨ht₁.1, le_trans hlt.le ht₂T'⟩ ⟨ht₂.1, ht₂T'⟩ hlt

/-- For every `t ∈ [0, T)`, `σ₀ ≤ σ t - t`. -/
theorem σ_sub_t_ge {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < T) :
    σ₀ ≤ σ t - t := by
  obtain ⟨T', _, htT', _, hsol⟩ := h.exists_restrict ht0 ht
  exact hsol.σ_sub_t_ge ⟨ht0, htT'⟩

/-- At every interior time `t ∈ (0, T)`, `σ` is differentiable with derivative given by the
`barChi` shock-speed ODE. -/
theorem hasDerivAt_σ {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {t : ℝ} (ht0 : 0 < t) (ht : (t : WithTop ℝ) < T) :
    HasDerivAt σ
      (fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (0, 1) /
        (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0))) t := by
  obtain ⟨T', htT', _, _, hsol⟩ := h.exists_restrict_gt ht0.le ht
  have hnhds : Set.Icc 0 T' ∈ 𝓝 t := Icc_mem_nhds ht0 htT'
  have hdiff : DifferentiableAt ℝ σ t :=
    ((hsol.hσ_smooth.of_le (by norm_num)).differentiableOn one_ne_zero t
      ⟨ht0.le, htT'.le⟩).differentiableAt hnhds
  have hd : deriv σ t = derivWithin σ (Set.Icc 0 T') t := (derivWithin_of_mem_nhds hnhds).symm
  rw [hsol.σ_deriv_eq_barChi ⟨ht0.le, htT'.le⟩] at hd
  exact hd ▸ hdiff.hasDerivAt

/-- At every interior time `t ∈ (0, T)`, `deriv σ t` satisfies the `barChi` shock-speed ODE. -/
theorem deriv_σ_eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {t : ℝ} (ht0 : 0 < t) (ht : (t : WithTop ℝ) < T) :
    deriv σ t =
      fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (0, 1) /
        (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0)) :=
  (h.hasDerivAt_σ ht0 ht).deriv

/-- At every interior time `t ∈ (0, T)`, the shock speed `deriv σ t` strictly exceeds `1`. -/
theorem deriv_σ_gt_one {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {t : ℝ} (ht0 : 0 < t) (ht : (t : WithTop ℝ) < T) :
    1 < deriv σ t := by
  obtain ⟨T', htT', _, _, hsol⟩ := h.exists_restrict_gt ht0.le ht
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht0 htT')]
  exact hsol.hσ_deriv_gt_one t ⟨ht0.le, htT'.le⟩

/-- On `[0, T)`, `∂_s barChi (s, t)` lies strictly in `(η, N₁)` whenever `σ t ≤ s`. -/
theorem barChi_partialS_bounds {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {s t : ℝ} (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < T) (hs : σ t ≤ s) :
    p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) ∧
      fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) < p.N₁ := by
  obtain ⟨T', _, htT', _, hsol⟩ := h.exists_restrict ht0 ht
  have hq : (s, t) ∈ extensibleRegion σ (Set.Icc 0 T') :=
    mem_extensibleRegion.mpr ⟨⟨ht0, htT'⟩, hs⟩
  rw [← hsol.partialS_eq_barChi hq, ← hsol.hN_eq (s, t) hq]
  exact hsol.hN_bounds (s, t) hq

end IsShockSolutionOnIco

/-! ### 2. Arbitrary-Horizon Uniqueness -/

/-- Any two classical shock solutions on `[0, T]` with the same parameters and initial data
coincide everywhere on `[0, T]` and `[0, ∞) × [0, T]`. -/
theorem shockSolutionOn_unique {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N χ' N' : ℝ × ℝ → ℝ} {σ σ' : ℝ → ℝ}
    (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    (h' : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ' N' σ') :
    Set.EqOn σ σ' (Set.Icc 0 T) ∧
      Set.EqOn χ χ' (Set.Ici 0 ×ˢ Set.Icc 0 T) ∧
      Set.EqOn N N' (Set.Ici 0 ×ˢ Set.Icc 0 T) := by
  have hσ_eq : Set.EqOn σ σ' (Set.Icc 0 T) := by
    by_contra hne
    let S : Set ℝ := {t ∈ Set.Icc 0 T | σ t ≠ σ' t}
    have hS_ne : S.Nonempty := by
      by_contra hemp
      apply hne
      intro t ht
      by_contra hneq
      exact hemp ⟨t, ht, hneq⟩
    have hBdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    set t_star : ℝ := sInf S
    have ht_nonneg : 0 ≤ t_star := le_csInf hS_ne fun _ ht ↦ ht.1.1
    have ht_le_T : t_star ≤ T := by
      obtain ⟨t₀, ht₀⟩ := hS_ne
      exact le_trans (csInf_le hBdd ht₀) ht₀.1.2
    have heq_lt : ∀ τ ∈ Set.Ico 0 t_star, σ τ = σ' τ := by
      intro τ hτ
      by_contra hneq
      exact notMem_of_lt_csInf hτ.2 hBdd ⟨⟨hτ.1, le_trans hτ.2.le ht_le_T⟩, hneq⟩
    have hσ_star : σ t_star = σ' t_star := by
      rcases eq_or_lt_of_le ht_nonneg with h0 | ht_pos
      · rw [← h0, h.hσ_zero, h'.hσ_zero]
      · have hIoo_mem : Set.Ioo 0 t_star ∈ 𝓝[<] t_star := Ioo_mem_nhdsLT ht_pos
        have hnhds_le : 𝓝[<] t_star ≤ 𝓝[Set.Icc 0 T] t_star :=
          nhdsWithin_le_of_mem
            (Filter.mem_of_superset hIoo_mem fun _ hτ ↦ ⟨hτ.1.le, le_trans hτ.2.le ht_le_T⟩)
        have h1 : Tendsto σ (𝓝[<] t_star) (𝓝 (σ t_star)) :=
          ((h.hσ_smooth.continuousOn).continuousWithinAt ⟨ht_nonneg, ht_le_T⟩).tendsto.mono_left
            hnhds_le
        have h2 : Tendsto σ' (𝓝[<] t_star) (𝓝 (σ' t_star)) :=
          ((h'.hσ_smooth.continuousOn).continuousWithinAt ⟨ht_nonneg, ht_le_T⟩).tendsto.mono_left
            hnhds_le
        have hev : σ =ᶠ[𝓝[<] t_star] σ' := by
          filter_upwards [hIoo_mem] with τ hτ
          exact heq_lt τ ⟨hτ.1.le, hτ.2⟩
        exact tendsto_nhds_unique (h1.congr' hev) h2
    have ht_lt_T : t_star < T := by
      by_contra hge
      have hTeq : t_star = T := le_antisymm ht_le_T (not_lt.mp hge)
      obtain ⟨t₀, ht₀⟩ := hS_ne
      have ht₀_eq : t₀ = T := le_antisymm ht₀.1.2 (hTeq ▸ csInf_le hBdd ht₀)
      subst ht₀_eq
      exact ht₀.2 (hTeq ▸ hσ_star)
    set s_star : ℝ := σ t_star
    let F : ℝ × ℝ → ℝ := barChi χ₀ χ₁ σ₀
    have hF2 : ContDiff ℝ 2 F := contDiff_barChi h.contDiffOn_χ₀ h.contDiffOn_χ₁
    have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ F) := hF2.fderiv_right (m := 1) one_add_one_eq_two.le
    let pS : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ F q (1, 0)
    let pT : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ F q (0, 1)
    have hpS_c1 : ContDiff ℝ 1 pS :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd_c1
    have hpT_c1 : ContDiff ℝ 1 pT :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd_c1
    have hq_mem : (s_star, t_star) ∈ extensibleRegion σ (Set.Icc 0 T) :=
      mem_extensibleRegion.mpr ⟨⟨ht_nonneg, ht_lt_T.le⟩, le_rfl⟩
    have hpS_lt : pS (s_star, t_star) < p.N₁ := by
      have hN := (h.hN_bounds (s_star, t_star) hq_mem).2
      rwa [h.hN_eq (s_star, t_star) hq_mem, h.partialS_eq_barChi hq_mem] at hN
    let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | pS q < p.N₁}
    have hU_open : IsOpen U := isOpen_lt hpS_c1.continuous continuous_const
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hpS_lt)
    set r : ℝ := ρ / 2
    have hr_pos : 0 < r := half_pos hρ_pos
    let w : ℝ × ℝ → ℝ := fun q ↦ pT q / (p.N₁ - pS q)
    have hw_c1 : ContDiffOn ℝ 1 w U :=
      hpT_c1.contDiffOn.div (contDiff_const.contDiffOn.sub hpS_c1.contDiffOn)
        fun q hq ↦ sub_ne_zero.mpr (ne_of_gt hq)
    have hw_fd_cont : ContinuousOn (fun q ↦ ‖fderiv ℝ w q (1, 0)‖) U :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        (hw_c1.continuousOn_fderiv_of_isOpen hU_open le_rfl)).norm
    let Kbox : Set (ℝ × ℝ) := Set.Icc (s_star - r) (s_star + r) ×ˢ Set.Icc t_star (t_star + r)
    have hKbox_sub : Kbox ⊆ U := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      apply hρ_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      dsimp only [r] at hs ht
      refine max_lt ?_ ?_ <;> rw [Real.dist_eq, abs_lt]
      · constructor <;> linarith [hs.1, hs.2]
      · constructor <;> linarith [ht.1, ht.2]
    obtain ⟨qₘ, _, hqₘ_max⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact Kbox).exists_isMaxOn
      ⟨(s_star, t_star), ⟨by linarith, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
      (hw_fd_cont.mono hKbox_sub)
    set K : ℝ≥0 := ‖fderiv ℝ w qₘ (1, 0)‖₊
    let v : ℝ → ℝ → ℝ := fun t s ↦ w (s, t)
    have hv_lip : ∀ t ∈ Set.Icc t_star (t_star + r),
        LipschitzOnWith K (v t) (Set.Icc (s_star - r) (s_star + r)) := by
      intro t ht
      apply (convex_Icc (s_star - r) (s_star + r)).lipschitzOnWith_of_nnNorm_deriv_le
      · intro s hs
        have hmem_U : (s, t) ∈ U := hKbox_sub ⟨hs, ht⟩
        have hw_diff : DifferentiableAt ℝ w (s, t) :=
          (hw_c1.differentiableOn one_ne_zero (s, t) hmem_U).differentiableAt
            (hU_open.mem_nhds hmem_U)
        have hline : HasDerivAt (fun x : ℝ ↦ (x, t)) ((1 : ℝ), (0 : ℝ)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
        exact (hw_diff.hasFDerivAt.comp_hasDerivAt s hline).differentiableAt
      · intro s hs
        have hmem_U : (s, t) ∈ U := hKbox_sub ⟨hs, ht⟩
        have hw_diff : DifferentiableAt ℝ w (s, t) :=
          (hw_c1.differentiableOn one_ne_zero (s, t) hmem_U).differentiableAt
            (hU_open.mem_nhds hmem_U)
        have hline : HasDerivAt (fun x : ℝ ↦ (x, t)) ((1 : ℝ), (0 : ℝ)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
        have hcomp : HasDerivAt (v t) (fderiv ℝ w (s, t) (1, 0)) s := by
          simpa [v, Function.comp_def] using
            HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x, t)) s hw_diff.hasFDerivAt hline
        rw [hcomp.deriv]
        exact NNReal.coe_le_coe.mp (isMaxOn_iff.mp hqₘ_max (s, t) ⟨hs, ht⟩)
    have hσ_nhds : ∀ᶠ t in 𝓝[Set.Icc 0 T] t_star, σ t ∈ Set.Icc (s_star - r) (s_star + r) :=
      ((h.hσ_smooth.continuousOn).continuousWithinAt ⟨ht_nonneg, ht_lt_T.le⟩).tendsto.eventually
        (Icc_mem_nhds (by linarith) (by linarith))
    have hσ'_nhds : ∀ᶠ t in 𝓝[Set.Icc 0 T] t_star, σ' t ∈ Set.Icc (s_star - r) (s_star + r) := by
      have hcont := ((h'.hσ_smooth.continuousOn).continuousWithinAt ⟨ht_nonneg, ht_lt_T.le⟩).tendsto
      rw [← hσ_star] at hcont
      exact hcont.eventually (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hσ_nhds.and hσ'_nhds)
    set δ : ℝ := min (min (δ₀ / 2) r) (T - t_star)
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₀_pos) hr_pos) (sub_pos.mpr ht_lt_T)
    have hIcc_sub_T : Set.Icc t_star (t_star + δ) ⊆ Set.Icc 0 T := fun t ht ↦
      ⟨le_trans ht_nonneg ht.1, by linarith [ht.2, min_le_right (min (δ₀ / 2) r) (T - t_star)]⟩
    have hIco_sub_T : Set.Ico t_star (t_star + δ) ⊆ Set.Ico 0 T := fun t ht ↦
      ⟨le_trans ht_nonneg ht.1, by linarith [ht.2, min_le_right (min (δ₀ / 2) r) (T - t_star)]⟩
    have hmem_ball : ∀ t ∈ Set.Icc t_star (t_star + δ),
        t ∈ Metric.ball t_star δ₀ ∩ Set.Icc 0 T := by
      intro t ht
      refine ⟨?_, hIcc_sub_T ht⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hδ_le : δ ≤ δ₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      constructor <;> linarith [ht.1, ht.2]
    have hode_eq : Set.EqOn σ σ' (Set.Icc t_star (t_star + δ)) := by
      refine ODE_solution_unique_of_mem_Icc_right (K := K) (v := v)
        (s := fun _ ↦ Set.Icc (s_star - r) (s_star + r))
        (fun t ht ↦ hv_lip t ⟨ht.1, by
          have hδ_le_r : δ ≤ r := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith [ht.2]⟩)
        (h.hσ_smooth.continuousOn.mono hIcc_sub_T)
        (fun t ht ↦ h.hasDerivWithinAt_σ_Ici (hIco_sub_T ht))
        (fun t ht ↦ (hδ₀_sub (hmem_ball t (Set.Ico_subset_Icc_self ht))).1)
        (h'.hσ_smooth.continuousOn.mono hIcc_sub_T)
        (fun t ht ↦ h'.hasDerivWithinAt_σ_Ici (hIco_sub_T ht))
        (fun t ht ↦ (hδ₀_sub (hmem_ball t (Set.Ico_subset_Icc_self ht))).2)
        hσ_star
    obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : t_star < t_star + δ)
    exact ht₁_mem.2 (hode_eq ⟨csInf_le hBdd ht₁_mem, ht₁_lt.le⟩)
  refine ⟨hσ_eq, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    rcases le_or_gt (σ t) s with hle | hlt
    · have hq : (s, t) ∈ extensibleRegion σ (Set.Icc 0 T) := mem_extensibleRegion.mpr ⟨ht, hle⟩
      have hq' : (s, t) ∈ extensibleRegion σ' (Set.Icc 0 T) :=
        mem_extensibleRegion.mpr ⟨ht, hσ_eq ht ▸ hle⟩
      rw [h.eqOn_barChi hq, h'.eqOn_barChi hq']
    · rw [h.hχ_inext t ht s ⟨hs, hlt.le⟩, h'.hχ_inext t ht s ⟨hs, hσ_eq ht ▸ hlt.le⟩]
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    rcases le_or_gt (σ t) s with hle | hlt
    · have hq : (s, t) ∈ extensibleRegion σ (Set.Icc 0 T) := mem_extensibleRegion.mpr ⟨ht, hle⟩
      have hq' : (s, t) ∈ extensibleRegion σ' (Set.Icc 0 T) :=
        mem_extensibleRegion.mpr ⟨ht, hσ_eq ht ▸ hle⟩
      rw [h.hN_eq (s, t) hq, h.partialS_eq_barChi hq, h'.hN_eq (s, t) hq',
        h'.partialS_eq_barChi hq']
    · have hq : (σ t, t) ∈ extensibleRegion σ (Set.Icc 0 T) := mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
      have hq' : (σ' t, t) ∈ extensibleRegion σ' (Set.Icc 0 T) :=
        mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
      have hN_front : N (σ t, t) = N' (σ' t, t) := by
        rw [h.hN_eq (σ t, t) hq, h.partialS_eq_barChi hq, h'.hN_eq (σ' t, t) hq',
          h'.partialS_eq_barChi hq', hσ_eq ht]
      rw [h.hN_inext t ht s ⟨hs, hlt⟩, h'.hN_inext t ht s ⟨hs, hσ_eq ht ▸ hlt⟩, hN_front,
        derivWithin_congr hσ_eq (hσ_eq ht)]

/-- Uniqueness of classical shock solutions on overlapping half-open intervals `[0, T₁)` and
`[0, T₂)`. -/
theorem shockSolutionOnIco_unique {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T₁ T₂ : WithTop ℝ} {χ N χ' N' : ℝ × ℝ → ℝ} {σ σ' : ℝ → ℝ}
    (h₁ : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T₁ χ N σ)
    (h₂ : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T₂ χ' N' σ') :
    (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₁ → (t : WithTop ℝ) < T₂ → σ t = σ' t) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (t : WithTop ℝ) < T₁ → (t : WithTop ℝ) < T₂ →
        χ (s, t) = χ' (s, t) ∧ N (s, t) = N' (s, t)) := by
  have h_pt : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₁ → (t : WithTop ℝ) < T₂ →
      ∃ T' : ℝ, 0 < T' ∧ t ≤ T' ∧ IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T' χ N σ ∧
        IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T' χ' N' σ' := by
    intro t ht0 ht₁ ht₂
    obtain ⟨T₁', hT₁'0, htT₁', _, hsol₁⟩ := h₁.exists_restrict ht0 ht₁
    obtain ⟨T₂', hT₂'0, htT₂', _, hsol₂⟩ := h₂.exists_restrict ht0 ht₂
    set m : ℝ := min T₁' T₂'
    have hm0 : 0 < m := lt_min hT₁'0 hT₂'0
    exact ⟨m, hm0, le_min htT₁' htT₂', hsol₁.mono hm0 (min_le_left _ _),
      hsol₂.mono hm0 (min_le_right _ _)⟩
  constructor
  · intro t ht0 ht₁ ht₂
    obtain ⟨T', _, htT', hsol₁, hsol₂⟩ := h_pt t ht0 ht₁ ht₂
    exact (shockSolutionOn_unique hsol₁ hsol₂).1 ⟨ht0, htT'⟩
  · intro s t hs0 ht0 ht₁ ht₂
    obtain ⟨T', _, htT', hsol₁, hsol₂⟩ := h_pt t ht0 ht₁ ht₂
    have hu := shockSolutionOn_unique hsol₁ hsol₂
    exact ⟨hu.2.1 ⟨hs0, ⟨ht0, htT'⟩⟩, hu.2.2 ⟨hs0, ⟨ht0, htT'⟩⟩⟩

/-! ### 3. Local Existence, Continuation at Time `T₀`, and Local Well-Posedness -/

private theorem local_shockCurve_at_time {p : StringParams} {χ₀ χ₁ : ℝ → ℝ} {σ₀ T₀ σ_T : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hχ₀'_lim : Filter.Tendsto (derivWithin χ₀ (Set.Ici σ₀)) Filter.atTop (nhds p.τ))
    (hχ₁'_lim : Filter.Tendsto (derivWithin χ₁ (Set.Ici σ₀)) Filter.atTop (nhds p.ζ))
    (hT₀ : 0 ≤ T₀) (hT₀_lt : (T₀ : WithTop ℝ) < p.finalTime)
    (hbounds_T : ∀ s ∈ Set.Ici σ_T,
      p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, T₀) (1, 0) ∧
        fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, T₀) (1, 0) < p.N₁)
    (hfront : barChi χ₀ χ₁ σ₀ (σ_T, T₀) = p.N₁ * σ_T)
    (hspeed : 1 < fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_T, T₀) (0, 1) /
      (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_T, T₀) (1, 0))) :
    ∃ ε > 0, ∃ σ_loc : ℝ → ℝ,
      ContDiffOn ℝ 2 σ_loc (Set.Icc (T₀ - ε) (T₀ + ε)) ∧
      σ_loc T₀ = σ_T ∧
      (∀ t ∈ Set.Icc (T₀ - ε) (T₀ + ε),
        barChi χ₀ χ₁ σ₀ (σ_loc t, t) = p.N₁ * σ_loc t) ∧
      (∀ t ∈ Set.Icc (T₀ - ε) (T₀ + ε),
        HasDerivAt σ_loc
          (fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_loc t, t) (0, 1) /
            (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_loc t, t) (1, 0))) t) ∧
      (∀ t ∈ Set.Icc (T₀ - ε) (T₀ + ε),
        1 < fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_loc t, t) (0, 1) /
          (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_loc t, t) (1, 0))) ∧
      (∀ t ∈ Set.Icc (T₀ - ε) (T₀ + ε), ∀ s ∈ Set.Ici (σ_loc t),
        p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) ∧
          fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) < p.N₁) := by
  obtain ⟨δ₁, _, ε₁, _, hnear⟩ :=
    barChi_partialS_bounds_near_time hχ₀ hχ₁ hχ₀'_lim hχ₁'_lim hT₀ hT₀_lt hbounds_T
  let F : ℝ × ℝ → ℝ := barChi χ₀ χ₁ σ₀
  have hF2 : ContDiff ℝ 2 F := contDiff_barChi hχ₀ hχ₁
  have hF_diff : Differentiable ℝ F := hF2.differentiable two_ne_zero
  let f : ℝ × ℝ → ℝ := fun q ↦ p.N₁ * q.2 - F (q.2, q.1)
  have hf2 : ContDiff ℝ 2 f :=
    (contDiff_const.mul contDiff_snd).sub (hF2.comp (contDiff_snd.prodMk contDiff_fst))
  have hf_fd : HasFDerivAt f
      (p.N₁ • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (fderiv ℝ F (σ_T, T₀)).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)))
      (T₀, σ_T) :=
    (hasFDerivAt_snd.const_mul p.N₁).sub
      ((hF_diff (σ_T, T₀)).hasFDerivAt.comp (T₀, σ_T) (hasFDerivAt_snd.prodMk hasFDerivAt_fst))
  let D : ℝ →L[ℝ] ℝ := fderiv ℝ f (T₀, σ_T) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hD_one : D 1 = p.N₁ - fderiv ℝ F (σ_T, T₀) (1, 0) := by
    change fderiv ℝ f (T₀, σ_T) ((0 : ℝ), (1 : ℝ)) = _
    rw [hf_fd.fderiv]
    simp
  have hD_ne : D 1 ≠ 0 := by rw [hD_one]; linarith [(hbounds_T σ_T Set.self_mem_Ici).2]
  have hinv : D.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (D 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_ <;>
      · ext; simp [inv_mul_cancel₀ hD_ne]
  have hcdf : ContDiffAt ℝ 2 f (T₀, σ_T) := hf2.contDiffAt
  let σ_loc : ℝ → ℝ := hcdf.implicitFunction (by norm_num) hinv
  have hσ_T₀ : σ_loc T₀ = σ_T := hcdf.implicitFunction_apply_self (by norm_num) hinv
  have hσ_cd : ContDiffAt ℝ 2 σ_loc T₀ := hcdf.contDiffAt_implicitFunction (by norm_num) hinv
  obtain ⟨U, hU_mem, hU_cd⟩ := hσ_cd.contDiffOn le_rfl (by simp)
  have hev_eq : ∀ᶠ t in 𝓝 T₀, F (σ_loc t, t) = p.N₁ * σ_loc t := by
    filter_upwards [hcdf.eventually_apply_implicitFunction (by norm_num) hinv] with t ht
    dsimp only [f] at ht
    linarith [ht, hfront]
  have hev_ge : ∀ᶠ t in 𝓝 T₀, σ_T - δ₁ ≤ σ_loc t :=
    (hσ_cd.continuousAt.tendsto.eventually
      (Ioi_mem_nhds (by linarith [hσ_T₀] : σ_T - δ₁ < σ_loc T₀))).mono fun _ ht ↦ ht.le
  have hev_Icc : ∀ᶠ t in 𝓝 T₀, t ∈ Set.Icc (T₀ - ε₁) (T₀ + ε₁) :=
    Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Set.Ioo_subset_Icc_self
  have hfd_cont : Continuous (fderiv ℝ F) :=
    (hF2.fderiv_right (m := 1) one_add_one_eq_two.le).continuous
  have hpS_cont : ContinuousAt (fun t ↦ fderiv ℝ F (σ_loc t, t) (1, 0)) T₀ :=
    (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hfd_cont).continuousAt
      |>.comp (hσ_cd.continuousAt.prodMk continuousAt_id))
  have hpT_cont : ContinuousAt (fun t ↦ fderiv ℝ F (σ_loc t, t) (0, 1)) T₀ :=
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hfd_cont).continuousAt
      |>.comp (hσ_cd.continuousAt.prodMk continuousAt_id))
  let v_loc : ℝ → ℝ := fun t ↦
    fderiv ℝ F (σ_loc t, t) (0, 1) / (p.N₁ - fderiv ℝ F (σ_loc t, t) (1, 0))
  have hv_cont : ContinuousAt v_loc T₀ :=
    hpT_cont.div (continuousAt_const.sub hpS_cont)
      (by rw [hσ_T₀]; linarith [(hbounds_T σ_T Set.self_mem_Ici).2])
  have hev_lt_N₁ : ∀ᶠ t in 𝓝 T₀, fderiv ℝ F (σ_loc t, t) (1, 0) < p.N₁ :=
    hpS_cont.tendsto.eventually
      (Iio_mem_nhds (by rw [hσ_T₀]; exact (hbounds_T σ_T Set.self_mem_Ici).2))
  have hev_speed : ∀ᶠ t in 𝓝 T₀, 1 < v_loc t :=
    hv_cont.tendsto.eventually (Ioi_mem_nhds (by dsimp only [v_loc]; rw [hσ_T₀]; exact hspeed))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (Filter.inter_mem hU_mem hev_eq) hev_ge) hev_Icc) hev_lt_N₁) hev_speed
  set ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr_pos
  have hIcc_ball : Set.Icc (T₀ - ε) (T₀ + ε) ⊆ Metric.ball T₀ r := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [ε] at ht
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨ε, hε, σ_loc, hU_cd.mono (fun t ht ↦ (hr_sub (hIcc_ball ht)).1.1.1.1.1), hσ_T₀,
    fun t ht ↦ (hr_sub (hIcc_ball ht)).1.1.1.1.2, ?_,
    fun t ht ↦ (hr_sub (hIcc_ball ht)).2, fun t ht s hs ↦ ?_⟩
  · intro t ht
    have hball_U : Metric.ball T₀ r ⊆ U := fun τ hτ ↦ (hr_sub hτ).1.1.1.1.1
    have ht_nhds : Metric.ball T₀ r ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds (hIcc_ball ht)
    have hσ_diff : DifferentiableAt ℝ σ_loc t :=
      ((hU_cd.mono hball_U).differentiableOn two_ne_zero t (hIcc_ball ht)).differentiableAt ht_nhds
    have hσ_hd : HasDerivAt σ_loc (deriv σ_loc t) t := hσ_diff.hasDerivAt
    have hline_τ : HasDerivAt (fun τ : ℝ ↦ (σ_loc τ, τ)) (deriv σ_loc t, (1 : ℝ)) t := by
      simpa using (hσ_hd.hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt).hasDerivAt
    have hcomp : HasDerivAt (fun τ ↦ F (σ_loc τ, τ))
        (fderiv ℝ F (σ_loc t, t) (deriv σ_loc t, (1 : ℝ))) t := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ ↦ (σ_loc τ, τ)) t
          (hF_diff (σ_loc t, t)).hasFDerivAt hline_τ
    have hsub : HasDerivAt (fun τ ↦ p.N₁ * σ_loc τ - F (σ_loc τ, τ))
        (p.N₁ * deriv σ_loc t - fderiv ℝ F (σ_loc t, t) (deriv σ_loc t, (1 : ℝ))) t :=
      (hσ_hd.const_mul p.N₁).sub hcomp
    have hzero : HasDerivAt (fun τ ↦ p.N₁ * σ_loc τ - F (σ_loc τ, τ)) 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [ht_nhds] with τ hτ
      have hτ_eq : F (σ_loc τ, τ) = p.N₁ * σ_loc τ := (hr_sub hτ).1.1.1.1.2
      rw [hτ_eq, sub_self]
    have huniq := hsub.unique hzero
    have hvec : (deriv σ_loc t, (1 : ℝ)) =
        deriv σ_loc t • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul] at huniq
    have hd_eq : deriv σ_loc t = v_loc t :=
      eq_div_of_mul_eq (sub_ne_zero.mpr (hr_sub (hIcc_ball ht)).1.2.ne') (by linarith)
    rw [hd_eq] at hσ_hd
    exact hσ_hd
  · have hm := hr_sub (hIcc_ball ht)
    exact hnear (s, t) ⟨le_trans hm.1.1.1.2 hs, hm.1.1.2⟩

private theorem isShockSolutionOn_of_curve {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {σ : ℝ → ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hχ₀'_lim : Filter.Tendsto (derivWithin χ₀ (Set.Ici σ₀)) Filter.atTop (nhds p.τ))
    (hχ₁'_lim : Filter.Tendsto (derivWithin χ₁ (Set.Ici σ₀)) Filter.atTop (nhds p.ζ))
    (hT : 0 < T) (hσ_smooth : ContDiffOn ℝ 2 σ (Set.Icc 0 T)) (hσ_zero : σ 0 = σ₀)
    (hσ_front : ∀ t ∈ Set.Icc 0 T, barChi χ₀ χ₁ σ₀ (σ t, t) = p.N₁ * σ t)
    (hσ_deriv : ∀ t ∈ Set.Icc 0 T,
      derivWithin σ (Set.Icc 0 T) t =
        fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (0, 1) /
          (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0)))
    (hσ_gt : ∀ t ∈ Set.Icc 0 T, 1 < derivWithin σ (Set.Icc 0 T) t)
    (hbounds : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Ici (σ t),
      p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) ∧
        fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) < p.N₁) :
    ∃ χ N : ℝ × ℝ → ℝ, IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ := by
  let F : ℝ × ℝ → ℝ := barChi χ₀ χ₁ σ₀
  have hF2 : ContDiff ℝ 2 F := contDiff_barChi hχ₀ hχ₁
  have hF_diff : Differentiable ℝ F := hF2.differentiable two_ne_zero
  have hσ_c1 : ContDiffOn ℝ 1 σ (Set.Icc 0 T) := hσ_smooth.of_le (by norm_num)
  have hσ_cont : ContinuousOn σ (Set.Icc 0 T) := hσ_c1.continuousOn
  have hσ_mono : StrictMonoOn σ (Set.Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 T) hσ_cont
    intro t ht
    rw [interior_Icc] at ht
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    linarith [hσ_gt t (Set.Ioo_subset_Icc_self ht)]
  have hσ_ge : ∀ t ∈ Set.Icc 0 T, σ₀ ≤ σ t := fun t ht ↦
    hσ_zero ▸ hσ_mono.monotoneOn ⟨le_rfl, hT.le⟩ ht ht.1
  let χ : ℝ × ℝ → ℝ := fun q ↦ if σ q.2 ≤ q.1 then F q else p.N₁ * q.1
  let N : ℝ × ℝ → ℝ := fun q ↦
    if σ q.2 ≤ q.1 then fderiv ℝ F q (1, 0)
    else
      let n_plus := fderiv ℝ F (σ q.2, q.2) (1, 0)
      let σ' := fderiv ℝ F (σ q.2, q.2) (0, 1) / (p.N₁ - n_plus)
      n_plus + σ' ^ 2 * (p.N₁ - n_plus)
  let E : Set (ℝ × ℝ) := extensibleRegion σ (Set.Icc 0 T)
  have hE_uniq : UniqueDiffOn ℝ E := uniqueDiffOn_extensibleRegion hT hσ_c1
  have hχ_eq_E : Set.EqOn χ F E := fun q hq ↦ ite_eq_left_iff.mpr fun hnot ↦
    absurd (mem_extensibleRegion.mp hq).2 hnot
  have hN_eq_E : Set.EqOn N (fun q ↦ fderiv ℝ F q (1, 0)) E := fun q hq ↦
    ite_eq_left_iff.mpr fun hnot ↦ absurd (mem_extensibleRegion.mp hq).2 hnot
  have hS_E : ∀ q ∈ E, partialS E χ q = fderiv ℝ F q (1, 0) := fun q hq ↦ by
    rw [partialS_congrOn hχ_eq_E hq, partialS_def,
      fderivWithin_subset (Set.subset_univ _) (hE_uniq q hq) (hF_diff q).differentiableWithinAt,
      fderivWithin_univ]
  have hT_E : ∀ q ∈ E, partialT E χ q = fderiv ℝ F q (0, 1) := fun q hq ↦ by
    rw [partialT_congrOn hχ_eq_E hq, partialT_def,
      fderivWithin_subset (Set.subset_univ _) (hE_uniq q hq) (hF_diff q).differentiableWithinAt,
      fderivWithin_univ]
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ F) := hF2.fderiv_right (m := 1) one_add_one_eq_two.le
  have h10_c1 : ContDiff ℝ 1 (fun q ↦ fderiv ℝ F q (1, 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd_c1
  have h01_c1 : ContDiff ℝ 1 (fun q ↦ fderiv ℝ F q (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd_c1
  have hχ_cont : ContinuousOn χ (Set.Ici 0 ×ˢ Set.Icc 0 T) := by
    intro q hq
    rcases lt_trichotomy (σ q.2) q.1 with hgt | heq | hlt
    · have hopen : {r : ℝ × ℝ | 0 < r.1 - σ r.2} ∈ 𝓝[Set.Ici 0 ×ˢ Set.Icc 0 T] q :=
        (continuousWithinAt_fst.sub (hσ_cont.continuousWithinAt hq.2 |>.comp continuousWithinAt_snd
          fun _ (hr : _ ∈ Set.Ici 0 ×ˢ Set.Icc 0 T) ↦ hr.2)).preimage_mem_nhdsWithin
          (Ioi_mem_nhds (sub_pos.mpr hgt))
      refine ((hF2.continuous.continuousWithinAt).congr_of_eventuallyEq ?_ ?_).mono_left le_rfl
      · filter_upwards [hopen] with r hr
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd (sub_pos.mp hr).le hnot
      · exact ite_eq_left_iff.mpr fun hnot ↦ absurd hgt.le hnot
    · rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      have hχq : χ q = F q := ite_eq_left_iff.mpr fun hnot ↦ absurd heq.le hnot
      have hFq_eq : F q = p.N₁ * q.1 := by
        dsimp only [F]
        have hq' : (σ q.2, q.2) = q := Prod.ext heq rfl
        rw [← hq']
        exact hσ_front q.2 hq.2
      have h1 : ∀ᶠ r in 𝓝 q, dist (F r) (χ q) < ε := by
        rw [hχq]
        exact (hF2.continuous.continuousAt (x := q)).tendsto.eventually
          (Metric.ball_mem_nhds (F q) hε)
      have h2 : ∀ᶠ r in 𝓝 q, dist (p.N₁ * r.1) (χ q) < ε := by
        rw [hχq, hFq_eq]
        have hc : ContinuousAt (fun r : ℝ × ℝ ↦ p.N₁ * r.1) q :=
          continuousAt_const.mul continuousAt_fst
        exact hc.tendsto.eventually (Metric.ball_mem_nhds (p.N₁ * q.1) hε)
      filter_upwards [nhdsWithin_le_nhds (h1.and h2)] with r ⟨hr1, hr2⟩
      by_cases hle : σ r.2 ≤ r.1
      · rw [show χ r = F r from ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot]
        exact hr1
      · rw [show χ r = p.N₁ * r.1 from ite_eq_right_iff.mpr fun hle' ↦ absurd hle' hle]
        exact hr2
    · have hopen : {r : ℝ × ℝ | 0 < σ r.2 - r.1} ∈ 𝓝[Set.Ici 0 ×ˢ Set.Icc 0 T] q :=
        ((hσ_cont.continuousWithinAt hq.2 |>.comp continuousWithinAt_snd
          fun _ (hr : _ ∈ Set.Ici 0 ×ˢ Set.Icc 0 T) ↦ hr.2).sub
          continuousWithinAt_fst).preimage_mem_nhdsWithin (Ioi_mem_nhds (sub_pos.mpr hlt))
      have hc : ContinuousWithinAt (fun r : ℝ × ℝ ↦ p.N₁ * r.1) (Set.Ici 0 ×ˢ Set.Icc 0 T) q :=
        continuousWithinAt_const.mul continuousWithinAt_fst
      refine hc.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hopen] with r hr
        exact ite_eq_right_iff.mpr fun hle ↦ absurd (sub_pos.mp hr) (not_lt_of_ge hle)
      · exact ite_eq_right_iff.mpr fun hle ↦ absurd hlt (not_lt_of_ge hle)
  refine ⟨χ, N, ?_⟩
  exact
    { hT_pos := hT
      hχ_cont := hχ_cont
      hσ_smooth := hσ_smooth
      hσ_zero := hσ_zero
      hσ_ge := hσ_ge
      hχ_smooth := hF2.contDiffOn.congr hχ_eq_E
      hN_smooth := h10_c1.contDiffOn.congr hN_eq_E
      hN_eq := fun q hq ↦ by rw [hN_eq_E hq, hS_E q hq]
      hN_bounds := fun ⟨s, t⟩ hq ↦ by
        have hq' := mem_extensibleRegion.mp hq
        rw [hN_eq_E hq]
        exact hbounds t hq'.1 s hq'.2
      hχ_front := fun t ht ↦ by
        rw [hχ_eq_E (mem_extensibleRegion.mpr ⟨ht, le_rfl⟩)]
        exact hσ_front t ht
      hσ_deriv := fun t ht ↦ by
        have hq : (σ t, t) ∈ E := mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
        rw [hT_E _ hq, hN_eq_E hq]
        exact hσ_deriv t ht
      hσ_deriv_gt_one := hσ_gt
      hχ_inext := fun t ht s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · rw [hχ_eq_E (mem_extensibleRegion.mpr ⟨ht, le_rfl⟩)]; exact hσ_front t ht
        · exact ite_eq_right_iff.mpr fun hle ↦ absurd hlt (not_lt_of_ge hle)
      hN_inext := fun t ht s hs ↦ by
        have hq : (σ t, t) ∈ E := mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
        have hN_lt : N (s, t) = _ :=
          ite_eq_right_iff.mpr fun hle ↦ absurd hs.2 (not_lt_of_ge hle)
        rw [hN_lt, hN_eq_E hq, hσ_deriv t ht]
      hwave := fun q hq ↦ by
        have hTT : partialT E (partialT E χ) q =
            fderiv ℝ (fun r ↦ fderiv ℝ F r (0, 1)) q (0, 1) := by
          rw [partialT_congrOn (fun r hr ↦ hT_E r hr) hq, partialT_def,
            fderivWithin_subset (Set.subset_univ _) (hE_uniq q hq)
              (h01_c1.differentiable one_ne_zero q).differentiableWithinAt, fderivWithin_univ]
        have hSS : partialS E (partialS E χ) q =
            fderiv ℝ (fun r ↦ fderiv ℝ F r (1, 0)) q (1, 0) := by
          rw [partialS_congrOn (fun r hr ↦ hS_E r hr) hq, partialS_def,
            fderivWithin_subset (Set.subset_univ _) (hE_uniq q hq)
              (h10_c1.differentiable one_ne_zero q).differentiableWithinAt, fderivWithin_univ]
        rw [hTT, hSS]
        exact barChi_wave_fderiv hχ₀ hχ₁ q.1 q.2
      hbc_inf := fun t ht ↦ by
        refine (barChi_partialS_tendsto hχ₀ hχ₁ hχ₀'_lim hχ₁'_lim t).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (σ t)] with s hs
        exact (hS_E (s, t) (mem_extensibleRegion.mpr ⟨ht, hs⟩)).symm
      hinit_χ := fun s hs ↦ by
        rw [hχ_eq_E (mem_extensibleRegion.mpr ⟨⟨le_rfl, hT.le⟩, by simpa [hσ_zero] using hs⟩)]
        exact barChi_at_zero χ₀ χ₁ hs
      hinit_χt := fun s hs ↦ by
        rw [hT_E _ (mem_extensibleRegion.mpr ⟨⟨le_rfl, hT.le⟩, by simpa [hσ_zero] using hs⟩)]
        exact fderiv_barChi_zero_one_at_zero hχ₀ hχ₁ hs }

/-- Local existence of a classical shock solution on `[0, T]` for some `T > 0` given classical
shock front initial data. -/
theorem local_shockSolution_exists {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    (hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀) :
    ∃ T : ℝ, 0 < T ∧ ∃ χ N : ℝ × ℝ → ℝ, ∃ σ : ℝ → ℝ,
      IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ := by
  have hbounds_0 : ∀ s ∈ Set.Ici σ₀,
      p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, 0) (1, 0) ∧
        fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, 0) (1, 0) < p.N₁ := by
    intro s hs
    have hd := fderiv_barChi_one_zero hdata.hχ₀_smooth hdata.hχ₁_smooth le_rfl (by simpa using hs)
    simp only [add_zero, sub_zero] at hd
    have heq : fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, 0) (1, 0) = N₀ s := by
      rw [hd, hdata.hN₀_eq s hs]; ring
    rw [heq]; exact hdata.hN₀_bounds s hs
  have hfront_0 : barChi χ₀ χ₁ σ₀ (σ₀, 0) = p.N₁ * σ₀ := by
    rw [barChi_at_zero χ₀ χ₁ le_rfl, hdata.hχ₀_at_σ₀]
  have hspeed_0 : 1 < fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ₀, 0) (0, 1) /
      (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ₀, 0) (1, 0)) := by
    have hd : fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ₀, 0) (1, 0) =
        (1 / 2 : ℝ) * (derivWithin χ₀ (Set.Ici σ₀) (σ₀ + 0) + χ₁ (σ₀ + 0)) +
          (1 / 2 : ℝ) * (derivWithin χ₀ (Set.Ici σ₀) (σ₀ - 0) - χ₁ (σ₀ - 0)) :=
      fderiv_barChi_one_zero hdata.hχ₀_smooth hdata.hχ₁_smooth le_rfl (by simp)
    simp only [add_zero, sub_zero] at hd
    have hS0 : fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ₀, 0) (1, 0) = derivWithin χ₀ (Set.Ici σ₀) σ₀ := by
      linarith
    have hT0 : fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ₀, 0) (0, 1) = χ₁ σ₀ :=
      fderiv_barChi_zero_one_at_zero hdata.hχ₀_smooth hdata.hχ₁_smooth le_rfl
    rw [hS0, hT0, ← initialShockSpeed_def]
    exact hdata.hσ₁_gt_one
  obtain ⟨ε, hε, σ_loc, hcd, hσ₀, hfront, hderiv, hgt, hbounds⟩ :=
    local_shockCurve_at_time hdata.hχ₀_smooth hdata.hχ₁_smooth hdata.hχ₀'_lim hdata.hχ₁'_lim
      le_rfl p.finalTime_pos hbounds_0 hfront_0 hspeed_0
  have hsub : Set.Icc 0 ε ⊆ Set.Icc (0 - ε) (0 + ε) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hσ_deriv : ∀ t ∈ Set.Icc 0 ε,
      derivWithin σ_loc (Set.Icc 0 ε) t =
        fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_loc t, t) (0, 1) /
          (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_loc t, t) (1, 0)) := fun t ht ↦
    (hderiv t (hsub ht)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hε t ht)
  obtain ⟨χ, N, hsol⟩ := isShockSolutionOn_of_curve hdata.hχ₀_smooth hdata.hχ₁_smooth
    hdata.hχ₀'_lim hdata.hχ₁'_lim hε (hcd.mono hsub) hσ₀ (fun t ht ↦ hfront t (hsub ht))
    hσ_deriv (fun t ht ↦ by rw [hσ_deriv t ht]; exact hgt t (hsub ht))
    (fun t ht ↦ hbounds t (hsub ht))
  exact ⟨ε, hε, χ, N, σ_loc, hsol⟩

/-- Local continuation of a classical shock solution on `[0, T₀)` past `T₀` when
`T₀ < p.finalTime`, `σ(T₀⁻) = σ_T` exists, the extensible-side tension along `{T₀} × [σ_T, ∞)`
remains strictly in `(η, N₁)`, and the Lax entropy speed condition holds at `(σ_T, T₀)`. -/
theorem extend_shockSolutionOn_at_time {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ T₀ σ_T : ℝ}
    (hχ₀'_lim : Filter.Tendsto (derivWithin χ₀ (Set.Ici σ₀)) Filter.atTop (nhds p.τ))
    (hχ₁'_lim : Filter.Tendsto (derivWithin χ₁ (Set.Ici σ₀)) Filter.atTop (nhds p.ζ))
    (hT₀_lt : (T₀ : WithTop ℝ) < p.finalTime)
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ (T₀ : WithTop ℝ) χ N σ)
    (hσ_lim : Filter.Tendsto σ (𝓝[<] T₀) (𝓝 σ_T))
    (hbounds_T : ∀ s ∈ Set.Ici σ_T,
      p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, T₀) (1, 0) ∧
        fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, T₀) (1, 0) < p.N₁)
    (hspeed : 1 < fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_T, T₀) (0, 1) /
      (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_T, T₀) (1, 0))) :
    ∃ T_bar : ℝ, T₀ < T_bar ∧ ∃ χ' N' : ℝ × ℝ → ℝ, ∃ σ' : ℝ → ℝ,
      IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T_bar χ' N' σ' ∧
        Set.EqOn σ' σ (Set.Ico 0 T₀) ∧
        Set.EqOn χ' χ (Set.Ici 0 ×ˢ Set.Ico 0 T₀) ∧
        Set.EqOn N' N (Set.Ici 0 ×ˢ Set.Ico 0 T₀) := by
  have hT₀_pos : 0 < T₀ := WithTop.coe_pos.mp hsol.pos
  have hsol_half := hsol.on_Icc (half_pos hT₀_pos) (WithTop.coe_lt_coe.mpr (half_lt_self hT₀_pos))
  have hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀) := hsol_half.contDiffOn_χ₀
  have hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀) := hsol_half.contDiffOn_χ₁
  let F : ℝ × ℝ → ℝ := barChi χ₀ χ₁ σ₀
  have hF2 : ContDiff ℝ 2 F := contDiff_barChi hχ₀ hχ₁
  have hfront : F (σ_T, T₀) = p.N₁ * σ_T := by
    have hev : (fun t ↦ F (σ t, t)) =ᶠ[𝓝[<] T₀] (fun t ↦ p.N₁ * σ t) := by
      filter_upwards [Ioo_mem_nhdsLT hT₀_pos] with t ht
      have hsub := hsol.on_Icc ht.1 (WithTop.coe_lt_coe.mpr ht.2)
      have hq : (σ t, t) ∈ extensibleRegion σ (Set.Icc 0 t) :=
        mem_extensibleRegion.mpr ⟨⟨ht.1.le, le_rfl⟩, le_rfl⟩
      dsimp only [F]
      rw [← hsub.eqOn_barChi hq, hsub.hχ_front t ⟨ht.1.le, le_rfl⟩]
    have h1 : Tendsto (fun t ↦ F (σ t, t)) (𝓝[<] T₀) (𝓝 (F (σ_T, T₀))) :=
      (hF2.continuous.continuousAt (x := (σ_T, T₀))).tendsto.comp
        (hσ_lim.prodMk_nhds continuousWithinAt_id.tendsto)
    exact tendsto_nhds_unique (h1.congr' hev) (tendsto_const_nhds.mul hσ_lim)
  obtain ⟨ε, hε, σ_loc, hloc_cd, hloc_T₀, hloc_front, hloc_deriv, hloc_gt, hloc_bounds⟩ :=
    local_shockCurve_at_time hχ₀ hχ₁ hχ₀'_lim hχ₁'_lim hT₀_pos.le hT₀_lt hbounds_T hfront hspeed
  set T_bar : ℝ := T₀ + ε
  have hT_bar_pos : 0 < T_bar := add_pos hT₀_pos hε
  let σ_ext : ℝ → ℝ := fun t ↦ if t < T₀ then σ t else σ_loc t
  let v : ℝ → ℝ := fun t ↦
    fderiv ℝ F (σ_ext t, t) (0, 1) / (p.N₁ - fderiv ℝ F (σ_ext t, t) (1, 0))
  have hσ_ext_lt : ∀ {t : ℝ}, t < T₀ → σ_ext t = σ t := fun ht ↦
    ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
  have hσ_ext_ge : ∀ {t : ℝ}, ¬t < T₀ → σ_ext t = σ_loc t := fun ht ↦
    ite_eq_right_iff.mpr fun hlt ↦ absurd hlt ht
  have hσ_ext_cont : ContinuousOn σ_ext (Set.Icc 0 T_bar) := by
    intro t ht
    rcases lt_trichotomy t T₀ with ht_lt | ht_eq | ht_gt
    · set t' : ℝ := (t + T₀) / 2
      have ht'_pos : 0 < t' := by dsimp only [t']; linarith [ht.1]
      have ht_lt_t' : t < t' := by dsimp only [t']; linarith
      have ht'_lt : t' < T₀ := by dsimp only [t']; linarith
      have hsol' := hsol.on_Icc ht'_pos (WithTop.coe_lt_coe.mpr ht'_lt)
      have hmem : Set.Icc 0 t' ∈ 𝓝[Set.Icc 0 T_bar] t := by
        filter_upwards [inter_mem_nhdsWithin (Set.Icc 0 T_bar) (Iio_mem_nhds ht_lt_t')] with τ hτ
        exact ⟨hτ.1.1, hτ.2.le⟩
      have h_eq : Set.EqOn σ_ext σ (Set.Icc 0 t') := fun τ hτ ↦
        hσ_ext_lt (lt_of_le_of_lt hτ.2 ht'_lt)
      have hc := (hsol'.hσ_smooth.continuousOn.continuousWithinAt ⟨ht.1, ht_lt_t'.le⟩).congr
        h_eq (h_eq ⟨ht.1, ht_lt_t'.le⟩)
      exact hc.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
    · rw [ht_eq, ← Set.Ico_union_Icc_eq_Icc hT₀_pos.le (by linarith : T₀ ≤ T_bar)]
      refine ContinuousWithinAt.union ?_ ?_
      · have hσ_ext_T₀ : σ_ext T₀ = σ_T := (hσ_ext_ge (lt_irrefl T₀)).trans hloc_T₀
        have heq_Ico : σ_ext =ᶠ[𝓝[Set.Ico 0 T₀] T₀] σ := by
          filter_upwards [self_mem_nhdsWithin] with τ hτ
          exact hσ_ext_lt hτ.2
        have hlim : Tendsto σ (𝓝[Set.Ico 0 T₀] T₀) (𝓝 σ_T) :=
          hσ_lim.mono_left (nhdsWithin_mono T₀ Set.Ico_subset_Iio_self)
        rw [ContinuousWithinAt, hσ_ext_T₀]
        exact hlim.congr' heq_Ico.symm
      · have hsub_loc : Set.Icc T₀ T_bar ⊆ Set.Icc (T₀ - ε) (T₀ + ε) :=
          fun τ hτ ↦ ⟨by linarith [hτ.1], hτ.2⟩
        have h_eq : Set.EqOn σ_ext σ_loc (Set.Icc T₀ T_bar) :=
          fun τ hτ ↦ hσ_ext_ge hτ.1.not_gt
        exact ((hloc_cd.mono hsub_loc).continuousOn.continuousWithinAt
          ⟨le_rfl, by linarith⟩).congr h_eq (h_eq ⟨le_rfl, by linarith⟩)
    · have hsub_loc : Set.Icc T₀ T_bar ⊆ Set.Icc (T₀ - ε) (T₀ + ε) :=
        fun τ hτ ↦ ⟨by linarith [hτ.1], hτ.2⟩
      have h_eq : Set.EqOn σ_ext σ_loc (Set.Icc T₀ T_bar) :=
        fun τ hτ ↦ hσ_ext_ge hτ.1.not_gt
      have hc := ((hloc_cd.mono hsub_loc).continuousOn.continuousWithinAt ⟨ht_gt.le, ht.2⟩).congr
        h_eq (h_eq ⟨ht_gt.le, ht.2⟩)
      have hmem : Set.Icc T₀ T_bar ∈ 𝓝[Set.Icc 0 T_bar] t := by
        filter_upwards [inter_mem_nhdsWithin (Set.Icc 0 T_bar) (Ioi_mem_nhds ht_gt)] with τ hτ
        exact ⟨hτ.2.le, hτ.1.2⟩
      exact hc.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
  have hσ_ext_bounds : ∀ t ∈ Set.Icc 0 T_bar, ∀ s ∈ Set.Ici (σ_ext t),
      p.η < fderiv ℝ F (s, t) (1, 0) ∧ fderiv ℝ F (s, t) (1, 0) < p.N₁ := by
    intro t ht s hs
    by_cases ht_lt : t < T₀
    · rw [hσ_ext_lt ht_lt] at hs
      exact hsol.barChi_partialS_bounds ht.1 (WithTop.coe_lt_coe.mpr ht_lt) hs
    · rw [hσ_ext_ge ht_lt] at hs
      exact hloc_bounds t ⟨by linarith [not_lt.mp ht_lt], ht.2⟩ s hs
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ F) := hF2.fderiv_right (m := 1) one_add_one_eq_two.le
  have hpS_c1 : ContDiff ℝ 1 (fun q ↦ fderiv ℝ F q (1, 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd_c1
  have hpT_c1 : ContDiff ℝ 1 (fun q ↦ fderiv ℝ F q (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd_c1
  have hv_cont : ContinuousOn v (Set.Icc 0 T_bar) := by
    have hcurve : ContinuousOn (fun t ↦ (σ_ext t, t)) (Set.Icc 0 T_bar) :=
      hσ_ext_cont.prodMk continuousOn_id
    exact (hpT_c1.continuous.comp_continuousOn hcurve).div
      (continuousOn_const.sub (hpS_c1.continuous.comp_continuousOn hcurve))
      fun t ht ↦ sub_ne_zero.mpr (hσ_ext_bounds t ht (σ_ext t) Set.self_mem_Ici).2.ne'
  have hσ_ext_deriv : ∀ t ∈ Set.Icc 0 T_bar,
      HasDerivWithinAt σ_ext (v t) (Set.Icc 0 T_bar) t := by
    intro t ht
    rcases lt_trichotomy t T₀ with ht_lt | ht_eq | ht_gt
    · set t' : ℝ := (t + T₀) / 2
      have ht'_pos : 0 < t' := by dsimp only [t']; linarith [ht.1]
      have ht_lt_t' : t < t' := by dsimp only [t']; linarith
      have ht'_lt : t' < T₀ := by dsimp only [t']; linarith
      have hsol' := hsol.on_Icc ht'_pos (WithTop.coe_lt_coe.mpr ht'_lt)
      have hd_sub : HasDerivWithinAt σ (derivWithin σ (Set.Icc 0 t') t) (Set.Icc 0 t') t :=
        ((hsol'.hσ_smooth.of_le (by norm_num)).differentiableOn one_ne_zero t
          ⟨ht.1, ht_lt_t'.le⟩).hasDerivWithinAt
      rw [hsol'.σ_deriv_eq_barChi ⟨ht.1, ht_lt_t'.le⟩] at hd_sub
      have heq_sub : Set.EqOn σ_ext σ (Set.Icc 0 t') :=
        fun τ hτ ↦ hσ_ext_lt (lt_of_le_of_lt hτ.2 ht'_lt)
      have hσ_t : σ_ext t = σ t := heq_sub ⟨ht.1, ht_lt_t'.le⟩
      have hd_ext : HasDerivWithinAt σ_ext (v t) (Set.Icc 0 t') t := by
        simpa only [v, hσ_t] using hd_sub.congr heq_sub hσ_t
      have hmem : Set.Icc 0 t' ∈ 𝓝[Set.Icc 0 T_bar] t := by
        filter_upwards [inter_mem_nhdsWithin (Set.Icc 0 T_bar) (Iio_mem_nhds ht_lt_t')] with τ hτ
        exact ⟨hτ.1.1, hτ.2.le⟩
      exact hd_ext.mono_of_mem_nhdsWithin hmem
    · rw [ht_eq]
      have hd_right : HasDerivWithinAt σ_ext (v T₀) (Set.Ici T₀) T₀ := by
        have hloc_at := hloc_deriv T₀ ⟨by linarith, by linarith⟩
        have heq_right : Set.EqOn σ_ext σ_loc (Set.Ici T₀) :=
          fun τ hτ ↦ hσ_ext_ge hτ.not_gt
        have hT₀_eq : σ_ext T₀ = σ_loc T₀ := heq_right le_rfl
        simpa only [v, hT₀_eq] using hloc_at.hasDerivWithinAt.congr heq_right hT₀_eq
      have hd_left : HasDerivWithinAt σ_ext (v T₀) (Set.Iic T₀) T₀ := by
        rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right, Metric.tendsto_nhds]
        intro δ hδ
        have hv_lim : Tendsto v (𝓝[<] T₀) (𝓝 (v T₀)) := by
          have hmem_Icc : Set.Icc 0 T_bar ∈ 𝓝[<] T₀ :=
            Filter.mem_of_superset (Ioo_mem_nhdsLT hT₀_pos)
              fun τ hτ ↦ ⟨hτ.1.le, le_trans hτ.2.le (by linarith)⟩
          exact (hv_cont.continuousWithinAt ⟨hT₀_pos.le, by linarith⟩).tendsto.mono_left
            (nhdsWithin_le_of_mem hmem_Icc)
        obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ :=
          Metric.mem_nhdsWithin_iff.mp (hv_lim.eventually (Metric.ball_mem_nhds (v T₀) hδ))
        set η : ℝ := min η₀ T₀
        have hη_pos : 0 < η := lt_min hη₀_pos hT₀_pos
        filter_upwards [inter_mem_nhdsWithin (Set.Iio T₀)
          (Ioi_mem_nhds (by linarith : T₀ - η < T₀))] with τ ⟨hτ_lt, hτ_gt⟩
        have hτ_pos : 0 < τ := by
          have hτ_gt' : T₀ - η < τ := hτ_gt
          have hη_le : η ≤ T₀ := min_le_right η₀ T₀
          linarith
        have hsub_τ : Set.Icc τ T₀ ⊆ Set.Icc 0 T_bar :=
          fun c hc ↦ ⟨le_trans hτ_pos.le hc.1, le_trans hc.2 (by linarith)⟩
        have hc_deriv : ∀ c ∈ Set.Ioo τ T₀, HasDerivAt σ_ext (v c) c := by
          intro c hc
          have hsol_c := hsol.hasDerivAt_σ (lt_trans hτ_pos hc.1) (WithTop.coe_lt_coe.mpr hc.2)
          have hev_c : σ_ext =ᶠ[𝓝 c] σ := by
            filter_upwards [Iio_mem_nhds hc.2] with y hy
            exact hσ_ext_lt hy
          have hσ_c : σ_ext c = σ c := hσ_ext_lt hc.2
          simpa only [v, hσ_c] using hsol_c.congr_of_eventuallyEq hev_c
        obtain ⟨c, hc_mem, hc_slope⟩ :=
          exists_hasDerivAt_eq_slope σ_ext v hτ_lt (hσ_ext_cont.mono hsub_τ) hc_deriv
        have hslope_eq : slope σ_ext T₀ τ = v c := by
          rw [slope_comm, slope_def_field]
          exact hc_slope.symm
        rw [hslope_eq]
        apply hη₀_sub
        refine ⟨?_, hc_mem.2⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hc_mem.2)]
        have hτ_gt' : T₀ - η < τ := hτ_gt
        have hη_le : η ≤ η₀ := min_le_left η₀ T₀
        linarith [hc_mem.1]
      have hd_univ : HasDerivWithinAt σ_ext (v T₀) Set.univ T₀ := by
        simpa only [Set.Iic_union_Ici] using hd_left.union hd_right
      exact hd_univ.mono (Set.subset_univ _)
    · have hloc_at := hloc_deriv t ⟨by linarith, ht.2⟩
      have hev_t : σ_ext =ᶠ[𝓝 t] σ_loc := by
        filter_upwards [Ioi_mem_nhds ht_gt] with τ hτ
        exact hσ_ext_ge hτ.not_gt
      have hσ_t : σ_ext t = σ_loc t := hσ_ext_ge ht_gt.not_gt
      have hd_at : HasDerivAt σ_ext (v t) t := by
        simpa only [v, hσ_t] using hloc_at.congr_of_eventuallyEq hev_t
      exact hd_at.hasDerivWithinAt
  have hσ_ext_dw : ∀ t ∈ Set.Icc 0 T_bar, derivWithin σ_ext (Set.Icc 0 T_bar) t = v t :=
    fun t ht ↦ (hσ_ext_deriv t ht).derivWithin (uniqueDiffOn_Icc hT_bar_pos t ht)
  have hσ_ext_diff : DifferentiableOn ℝ σ_ext (Set.Icc 0 T_bar) :=
    fun t ht ↦ (hσ_ext_deriv t ht).differentiableWithinAt
  have hσ_ext_c1 : ContDiffOn ℝ 1 σ_ext (Set.Icc 0 T_bar) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT_bar_pos)).mpr
      ⟨hσ_ext_diff, hv_cont.congr fun t ht ↦ hσ_ext_dw t ht⟩
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc 0 T_bar) := by
    have hcurve : ContDiffOn ℝ 1 (fun t : ℝ ↦ (σ_ext t, t)) (Set.Icc 0 T_bar) :=
      hσ_ext_c1.prodMk contDiffOn_id
    exact (hpT_c1.comp_contDiffOn hcurve).div (contDiffOn_const.sub (hpS_c1.comp_contDiffOn hcurve))
      fun t ht ↦ sub_ne_zero.mpr (hσ_ext_bounds t ht (σ_ext t) Set.self_mem_Ici).2.ne'
  have hσ_ext_c2 : ContDiffOn ℝ 2 σ_ext (Set.Icc 0 T_bar) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hT_bar_pos)]
    exact ⟨hσ_ext_diff, by simp, hv_c1.congr fun t ht ↦ hσ_ext_dw t ht⟩
  have hσ_ext_zero : σ_ext 0 = σ₀ := by
    rw [hσ_ext_lt hT₀_pos]
    exact hsol_half.hσ_zero
  have hσ_ext_front : ∀ t ∈ Set.Icc 0 T_bar, F (σ_ext t, t) = p.N₁ * σ_ext t := by
    intro t ht
    dsimp only [F]
    by_cases ht_lt : t < T₀
    · rw [hσ_ext_lt ht_lt]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [← hsol_half.eqOn_barChi
          (mem_extensibleRegion.mpr ⟨⟨le_rfl, hsol_half.hT_pos.le⟩, le_rfl⟩)]
        exact hsol_half.hχ_front 0 ⟨le_rfl, hsol_half.hT_pos.le⟩
      · have hsub := hsol.on_Icc ht_pos (WithTop.coe_lt_coe.mpr ht_lt)
        rw [← hsub.eqOn_barChi (mem_extensibleRegion.mpr ⟨⟨ht_pos.le, le_rfl⟩, le_rfl⟩)]
        exact hsub.hχ_front t ⟨ht_pos.le, le_rfl⟩
    · rw [hσ_ext_ge ht_lt]
      exact hloc_front t ⟨by linarith [not_lt.mp ht_lt], ht.2⟩
  have hσ_ext_gt : ∀ t ∈ Set.Icc 0 T_bar, 1 < derivWithin σ_ext (Set.Icc 0 T_bar) t := by
    intro t ht
    rw [hσ_ext_dw t ht]
    by_cases ht_lt : t < T₀
    · dsimp only [v]
      rw [hσ_ext_lt ht_lt]
      set t' : ℝ := (t + T₀) / 2
      have ht'_pos : 0 < t' := by dsimp only [t']; linarith [ht.1]
      have ht_le_t' : t ≤ t' := by dsimp only [t']; linarith [ht_lt]
      have ht'_lt : t' < T₀ := by dsimp only [t']; linarith [ht_lt]
      have hsol' := hsol.on_Icc ht'_pos (WithTop.coe_lt_coe.mpr ht'_lt)
      rw [← hsol'.σ_deriv_eq_barChi ⟨ht.1, ht_le_t'⟩]
      exact hsol'.hσ_deriv_gt_one t ⟨ht.1, ht_le_t'⟩
    · dsimp only [v]
      rw [hσ_ext_ge ht_lt]
      exact hloc_gt t ⟨by linarith [not_lt.mp ht_lt], ht.2⟩
  obtain ⟨χ', N', hsol'⟩ := isShockSolutionOn_of_curve hχ₀ hχ₁ hχ₀'_lim hχ₁'_lim hT_bar_pos
    hσ_ext_c2 hσ_ext_zero hσ_ext_front hσ_ext_dw hσ_ext_gt hσ_ext_bounds
  have h_agree : ∀ s t : ℝ, 0 ≤ s → t ∈ Set.Ico 0 T₀ →
      χ' (s, t) = χ (s, t) ∧ N' (s, t) = N (s, t) := by
    intro s t hs0 ht
    set t' : ℝ := (t + T₀) / 2
    have ht'_pos : 0 < t' := by dsimp only [t']; linarith [ht.1, ht.2]
    have ht_le_t' : t ≤ t' := by dsimp only [t']; linarith [ht.2]
    have ht'_lt : t' < T₀ := by dsimp only [t']; linarith [ht.2]
    have hu := shockSolutionOn_unique (hsol'.mono ht'_pos (by linarith [ht'_lt]))
      (hsol.on_Icc ht'_pos (WithTop.coe_lt_coe.mpr ht'_lt))
    exact ⟨hu.2.1 ⟨hs0, ⟨ht.1, ht_le_t'⟩⟩, hu.2.2 ⟨hs0, ⟨ht.1, ht_le_t'⟩⟩⟩
  exact ⟨T_bar, by linarith, χ', N', σ_ext, hsol',
    fun t ht ↦ hσ_ext_lt ht.2,
    fun ⟨s, t⟩ ⟨hs0, ht⟩ ↦ (h_agree s t hs0 ht).1,
    fun ⟨s, t⟩ ⟨hs0, ht⟩ ↦ (h_agree s t hs0 ht).2⟩

/-- Theorem 3.3 (`p:wellposedness`, `LongMotionSLStrings2.tex:1025-1028`): local well-posedness for
classical shock front initial data; there exists `T > 0` and a unique classical shock solution
`(χ, N, σ)` on `[0, T]`. -/
theorem wellposedness {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    (hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀) :
    ∃ T : ℝ, 0 < T ∧ ∃ χ N : ℝ × ℝ → ℝ, ∃ σ : ℝ → ℝ,
      IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ ∧
        ∀ (χ' N' : ℝ × ℝ → ℝ) (σ' : ℝ → ℝ),
          IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ' N' σ' →
            Set.EqOn σ' σ (Set.Icc 0 T) ∧
              Set.EqOn χ' χ (Set.Ici 0 ×ˢ Set.Icc 0 T) ∧
              Set.EqOn N' N (Set.Ici 0 ×ˢ Set.Icc 0 T) := by
  obtain ⟨T, hT, χ, N, σ, hsol⟩ := local_shockSolution_exists hdata
  exact ⟨T, hT, χ, N, σ, hsol, fun χ' N' σ' hsol' ↦ shockSolutionOn_unique hsol' hsol⟩

/-! ### 4. Maximal Classical Shock Solutions on `[0, T_+)` -/

/-- Existence of a unique maximal classical shock solution `(χ, N, σ)` on `[0, T_+)` with
`0 < T_+ ≤ p.finalTime` for any classical shock front initial data. -/
theorem maximal_shock_solution_exists {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    (hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀) :
    ∃ T_plus : WithTop ℝ, (0 : WithTop ℝ) < T_plus ∧ T_plus ≤ p.finalTime ∧
      ∃ χ N : ℝ × ℝ → ℝ, ∃ σ : ℝ → ℝ,
        IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ := by
  classical
  let S : Set (WithTop ℝ) :=
    {T' : WithTop ℝ | ∃ χ' N' : ℝ × ℝ → ℝ, ∃ σ' : ℝ → ℝ,
      IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T' χ' N' σ'}
  obtain ⟨T₀, hT₀, χ₀_s, N₀_s, σ₀_s, hsol₀⟩ := local_shockSolution_exists hdata
  have hS_ne : S.Nonempty := ⟨(T₀ : WithTop ℝ), χ₀_s, N₀_s, σ₀_s, hsol₀.toIco⟩
  set T_plus : WithTop ℝ := sSup S
  have hlub : IsLUB S T_plus := WithTop.isLUB_sSup' hS_ne
  have hT_plus_pos : (0 : WithTop ℝ) < T_plus :=
    lt_of_lt_of_le (WithTop.coe_pos.mpr hT₀) (hlub.1 ⟨χ₀_s, N₀_s, σ₀_s, hsol₀.toIco⟩)
  have hT_plus_le : T_plus ≤ p.finalTime :=
    hlub.2 fun _ ⟨_, _, _, hsol'⟩ ↦ hsol'.le_finalTime
  have h_sol_at : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T_plus →
      ∃ t₁ : ℝ, 0 < t₁ ∧ t ≤ t₁ ∧ (t₁ : WithTop ℝ) < T_plus ∧
        ∃ χ' N' : ℝ × ℝ → ℝ, ∃ σ' : ℝ → ℝ,
          IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ t₁ χ' N' σ' := by
    intro t ht0 ht
    have h_ex : ∃ T' ∈ S, (t : WithTop ℝ) < T' := by
      by_contra hnone
      push Not at hnone
      exact not_le_of_gt ht (hlub.2 hnone)
    obtain ⟨T', ⟨χ', N', σ', hsol'⟩, htT'⟩ := h_ex
    have hT'_le : T' ≤ T_plus := hlub.1 ⟨χ', N', σ', hsol'⟩
    have h_mid : ∃ t₁ : ℝ, 0 < t₁ ∧ t ≤ t₁ ∧ (t₁ : WithTop ℝ) < T' := by
      cases T' with
      | top => exact ⟨t + 1, by linarith, by linarith, WithTop.coe_lt_top _⟩
      | coe Tr =>
        have hlt : t < Tr := WithTop.coe_lt_coe.mp htT'
        exact ⟨(t + Tr) / 2, by linarith, by linarith, WithTop.coe_lt_coe.mpr (by linarith)⟩
    obtain ⟨t₁, ht₁_pos, ht_le, ht₁_lt⟩ := h_mid
    exact ⟨t₁, ht₁_pos, ht_le, lt_of_lt_of_le ht₁_lt hT'_le, χ', N', σ',
      hsol'.on_Icc ht₁_pos ht₁_lt⟩
  have h_ex_prod : ∀ t : ℝ, ∃ w : ℝ × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ → ℝ),
      0 ≤ t → (t : WithTop ℝ) < T_plus →
        0 < w.1 ∧ t ≤ w.1 ∧ (w.1 : WithTop ℝ) < T_plus ∧
          IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ w.1 w.2.1 w.2.2.1 w.2.2.2 := by
    intro t
    by_cases ht : 0 ≤ t ∧ (t : WithTop ℝ) < T_plus
    · obtain ⟨t₁, ht₁_pos, ht_le, ht₁_lt, χ', N', σ', hsol⟩ := h_sol_at t ht.1 ht.2
      exact ⟨(t₁, χ', N', σ'), fun _ _ ↦ ⟨ht₁_pos, ht_le, ht₁_lt, hsol⟩⟩
    · exact ⟨(1, 0, 0, 0), fun h0 hlt ↦ absurd ⟨h0, hlt⟩ ht⟩
  choose pick hpick using h_ex_prod
  let σ_max : ℝ → ℝ := fun t ↦ (pick t).2.2.2 t
  let χ_max : ℝ × ℝ → ℝ := fun q ↦ (pick q.2).2.1 q
  let N_max : ℝ × ℝ → ℝ := fun q ↦ (pick q.2).2.2.1 q
  have hIco : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T_plus χ_max N_max σ_max := by
    refine isShockSolutionOnIco_mk hT_plus_pos fun T_end hT_end_pos hT_end_lt ↦ ?_
    obtain ⟨t_end, _, hT_le, _, χ_e, N_e, σ_e, hsol_e⟩ :=
      h_sol_at T_end hT_end_pos.le hT_end_lt
    have hsol_end := hsol_e.mono hT_end_pos hT_le
    have h_match : ∀ t ∈ Set.Icc 0 T_end,
        σ_max t = σ_e t ∧ ∀ s ≥ 0, χ_max (s, t) = χ_e (s, t) ∧ N_max (s, t) = N_e (s, t) := by
      intro t ht
      have ht_lt : (t : WithTop ℝ) < T_plus :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hT_end_lt
      obtain ⟨ht₁_pos, ht_le, _, hsol_t⟩ := hpick t ht.1 ht_lt
      set m : ℝ := min T_end (pick t).1
      have hm_pos : 0 < m := lt_min hT_end_pos ht₁_pos
      have hu := shockSolutionOn_unique (hsol_t.mono hm_pos (min_le_right _ _))
        (hsol_end.mono hm_pos (min_le_left _ _))
      exact ⟨hu.1 ⟨ht.1, le_min ht.2 ht_le⟩, fun s hs0 ↦
        ⟨hu.2.1 ⟨hs0, ⟨ht.1, le_min ht.2 ht_le⟩⟩, hu.2.2 ⟨hs0, ⟨ht.1, le_min ht.2 ht_le⟩⟩⟩⟩
    exact hsol_end.congr hdata.hσ₀_pos.le
      (fun t ht ↦ (h_match t ht).1)
      (fun ⟨s, t⟩ ⟨hs0, ht⟩ ↦ ((h_match t ht).2 s hs0).1)
      (fun ⟨s, t⟩ ⟨hs0, ht⟩ ↦ ((h_match t ht).2 s hs0).2)
  exact ⟨T_plus, hT_plus_pos, hT_plus_le, χ_max, N_max, σ_max,
    isMaximalShockSolution_mk hIco fun T' χ' N' σ' h' ↦ hlub.1 ⟨χ', N', σ', h'⟩⟩

namespace IsMaximalShockSolution

/-- Uniqueness of the maximal classical shock solution `(T_+, χ, N, σ)` for given initial data:
any two maximal classical shock solutions share the same maximal time `T_+` and agree on
`[0, T_+)` and `[0, ∞) × [0, T_+)`. -/
theorem unique {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T₁ T₂ : WithTop ℝ} {χ₁' N₁' χ₂' N₂' : ℝ × ℝ → ℝ} {σ₁' σ₂' : ℝ → ℝ}
    (h₁ : IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T₁ χ₁' N₁' σ₁')
    (h₂ : IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T₂ χ₂' N₂' σ₂') :
    T₁ = T₂ ∧
      (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₁ → σ₁' t = σ₂' t) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (t : WithTop ℝ) < T₁ →
        χ₁' (s, t) = χ₂' (s, t) ∧ N₁' (s, t) = N₂' (s, t)) := by
  have hT_eq : T₁ = T₂ := unique_finalTime h₁ h₂
  have hu := shockSolutionOnIco_unique h₁.isShockSolutionOnIco h₂.isShockSolutionOnIco
  refine ⟨hT_eq, fun t ht0 ht₁ ↦ hu.1 t ht0 ht₁ (hT_eq ▸ ht₁),
    fun s t hs0 ht0 ht₁ ↦ hu.2 s t hs0 ht0 ht₁ (hT_eq ▸ ht₁)⟩

end IsMaximalShockSolution

end

end Papers.arxiv_2102_07600
