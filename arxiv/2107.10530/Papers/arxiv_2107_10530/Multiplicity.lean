module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/

public import Papers.arxiv_2107_10530.FirstOrderSolvability
public import Papers.arxiv_2107_10530.Equivalence

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Multiplicity, Uniqueness, and Regularity of Wavefronts

This module formalizes the main multiplicity and uniqueness classification of admissible wavefront
speeds and profiles across the three diffusivity-reaction ordering regimes `γ < α`, `α = γ`, and
`α < γ` (Theorem 2.1), together with strict negativity of `φ'` away from degenerate/plateau levels
and classicality at the equilibria `0` and `1` when `D(0) > 0` or `D(1) < 0`, for Diego Berti,
Andrea Corli, and Luisa Malaguti, *Diffusion-convection reaction equations with sign-changing
diffusivity and bistable reaction term* (`arXiv:2107.10530v1`, Sections 2 and 5).

## Main declarations (`namespace Papers.arxiv_2107_10530`)

* **Regime `(a)` (`γ < α`)**: `mem_admissibleSpeedSet_iff_of_gt`, `th_multiplicity_gt`.
* **Regime `(b)` (`α = γ`)**: `th_multiplicity_eq`.
* **Regime `(c)` (`α < γ`)**: `minSlopeAtGamma`, `minSlopeAtGamma_def`, `minSlopeAtGamma_apply`,
  `th_multiplicity_lt`.
* **Slope negativity and combined Theorem 2.1**: `th_multiplicity_deriv_neg`, `th_multiplicity`.
* **Equilibrium regularity comments**: `wavefront_strict_crossing_at_alpha`,
  `wavefront_isClassicalTWAt_zero_of_pos`, `wavefront_isClassicalTWAt_one_of_neg`.

## Source correspondence (`BCM3_21_07_21.tex`, `arXiv:2107.10530v1`)

* Section 2 (``, L475–496, L544) and Section 5 (proof of
  ``, L1620–1632): `th_multiplicity_gt`, `th_multiplicity_eq`,
  `minSlopeAtGamma`, `th_multiplicity_lt`, `th_multiplicity_deriv_neg`, `th_multiplicity`,
  `wavefront_strict_crossing_at_alpha`, `wavefront_isClassicalTWAt_zero_of_pos`,
  `wavefront_isClassicalTWAt_one_of_neg`.

## Formalization notes

None. Note that at level `α` when `α ≠ γ`, a wavefront crosses `α` at a unique point `ξ_α` without
forming a plateau (`wavefront_strict_crossing_at_alpha`), while `φ` may be sharp at `ξ_α` with
infinite slope or distinct one-sided finite negative slopes (as analyzed in Appendix A and excluded
from finite differentiability in the final sentence of Theorem 2.1).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 1. Internal Flux, Interval, and Closedness Helpers -/

section Helpers

private lemma flux_everywhere_of_zeros {D z φ : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) (hφ_mem : ∀ ξ : ℝ, φ ξ ∈ Icc (0 : ℝ) 1)
    (hz0 : z 0 = 0) (hzα : z α = 0) (hz1 : z 1 = 0)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ) (ξ : ℝ) :
    z (φ ξ) = D (φ ξ) * deriv φ ξ := by
  by_cases hDne : D (φ ξ) ≠ 0
  · exact hflux ξ hDne
  · push Not at hDne
    rw [hDne, zero_mul]
    have hm := hφ_mem ξ
    rcases lt_trichotomy (φ ξ) α with hlt | heq | hgt
    · rcases eq_or_lt_of_le hm.1 with h0 | hpos
      · rw [← h0, hz0]
      · exact absurd hDne (hD.pos_left ⟨hpos, hlt⟩).ne'
    · rw [heq, hzα]
    · rcases eq_or_lt_of_le hm.2 with h1 | hlt1
      · rw [h1, hz1]
      · exact absurd hDne (hD.neg_right ⟨hgt, hlt1⟩).ne

private lemma isClosed_ereal_Icc {L U : EReal} (hL_bot : L ≠ ⊥) (hU_bot : U ≠ ⊥)
    (hU_top : U ≠ ⊤) :
    IsClosed {c : ℝ | L ≤ (c : EReal) ∧ (c : EReal) ≤ U} := by
  lift U to ℝ using ⟨hU_top, hU_bot⟩ with u hu
  by_cases hL_top : L = ⊤
  · have hemp : {c : ℝ | L ≤ (c : EReal) ∧ (c : EReal) ≤ (u : EReal)} = ∅ :=
      eq_empty_of_forall_notMem fun c hc ↦
        EReal.coe_ne_top c (top_le_iff.mp (hL_top ▸ hc.1))
    rw [hemp]
    exact isClosed_empty
  · lift L to ℝ using ⟨hL_top, hL_bot⟩ with l hl
    have heq : {c : ℝ | (l : EReal) ≤ (c : EReal) ∧ (c : EReal) ≤ (u : EReal)} = Icc l u := by
      ext c
      simp [EReal.coe_le_coe_iff]
    rw [heq]
    exact isClosed_Icc

private lemma sandwich_interval_props {S : Set ℝ} {L U : EReal}
    (hL_bot : L ≠ ⊥) (hU_bot : U ≠ ⊥) (hU_top : U ≠ ⊤)
    (hsub_open : {c : ℝ | L < (c : EReal) ∧ (c : EReal) < U} ⊆ S)
    (hsub_closed : S ⊆ {c : ℝ | L ≤ (c : EReal) ∧ (c : EReal) ≤ U}) :
    Bornology.IsBounded S ∧ OrdConnected S ∧
      interior S = {c : ℝ | L < (c : EReal) ∧ (c : EReal) < U} := by
  lift U to ℝ using ⟨hU_top, hU_bot⟩ with u hu
  by_cases hL_top : L = ⊤
  · have hopen_emp : {c : ℝ | L < (c : EReal) ∧ (c : EReal) < (u : EReal)} = ∅ :=
      eq_empty_of_forall_notMem fun c hc ↦ not_top_lt (hL_top ▸ hc.1)
    have hclosed_emp : {c : ℝ | L ≤ (c : EReal) ∧ (c : EReal) ≤ (u : EReal)} = ∅ :=
      eq_empty_of_forall_notMem fun c hc ↦ EReal.coe_ne_top c (top_le_iff.mp (hL_top ▸ hc.1))
    have hS_emp : S = ∅ := eq_empty_of_subset hsub_closed hclosed_emp
    rw [hS_emp, hopen_emp]
    exact ⟨Bornology.isBounded_empty, ordConnected_empty, interior_empty⟩
  · lift L to ℝ using ⟨hL_top, hL_bot⟩ with l hl
    have hopen_eq : {c : ℝ | (l : EReal) < (c : EReal) ∧ (c : EReal) < (u : EReal)} = Ioo l u := by
      ext c
      simp [EReal.coe_lt_coe_iff]
    have hclosed_eq :
        {c : ℝ | (l : EReal) ≤ (c : EReal) ∧ (c : EReal) ≤ (u : EReal)} = Icc l u := by
      ext c
      simp [EReal.coe_le_coe_iff]
    rw [hopen_eq] at hsub_open ⊢
    rw [hclosed_eq] at hsub_closed
    refine ⟨isCompact_Icc.isBounded.subset hsub_closed, ordConnected_iff.mpr ?_, ?_⟩
    · intro x hx y hy _ z hz
      rcases eq_or_lt_of_le hz.1 with rfl | hxz
      · exact hx
      · rcases eq_or_lt_of_le hz.2 with rfl | hzy
        · exact hy
        · exact hsub_open ⟨(hsub_closed hx).1.trans_lt hxz, hzy.trans_le (hsub_closed hy).2⟩
    · exact subset_antisymm
        ((interior_mono hsub_closed).trans_eq interior_Icc)
        (isOpen_Ioo.subset_interior_iff.mpr hsub_open)

private lemma redSolPrime_eqOn_of_eq_gamma {f D g : ℝ → ℝ} {α γ c : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hz₁ : IsFirstOrderRedSolPrime f D g α γ c z₁)
    (hz₂ : IsFirstOrderRedSolPrime f D g α γ c z₂) (hγ_eq : z₁ γ = z₂ γ) :
    EqOn z₁ z₂ (Icc 0 1) := by
  have hα := hs.diffusivity.alpha_mem
  have hγ := hs.reaction.gamma_mem
  have hsub_mid := Icc_subset_Icc hα.1.le hγ.2.le
  have hq_mid : ∀ φ ∈ Ioo α γ, 0 ≤ D φ * g φ := fun φ hφ ↦ (Dg_pos_mid_lt hs φ hφ).le
  obtain ⟨_, _, _, hq_right⟩ := rightGammaData hs hαγ.le
  have hL1 : LeftBranchSol f D g α c z₁ :=
    ⟨hz₁.1.mono (Icc_subset_Icc_right hα.2.le), hz₁.2.1, hz₁.2.2.2.1, hz₁.2.2.2.2.1,
      fun φ hφ ↦ hz₁.2.2.2.2.2.2 φ
        ⟨⟨hφ.1, hφ.2.trans hα.2⟩, fun h ↦ h.elim hφ.2.ne (hφ.2.trans hαγ).ne⟩⟩
  have hL2 : LeftBranchSol f D g α c z₂ :=
    ⟨hz₂.1.mono (Icc_subset_Icc_right hα.2.le), hz₂.2.1, hz₂.2.2.2.1, hz₂.2.2.2.2.1,
      fun φ hφ ↦ hz₂.2.2.2.2.2.2 φ
        ⟨⟨hφ.1, hφ.2.trans hα.2⟩, fun h ↦ h.elim hφ.2.ne (hφ.2.trans hαγ).ne⟩⟩
  have heq_left := leftBranch_eqOn_of_le hs hαγ.le hL1 hL2
  have hM1 := (neg_negSol_iff hαγ).mpr ⟨hz₁.1.mono hsub_mid,
    fun φ hφ ↦ hz₁.2.2.1 φ (Or.inl hφ),
    fun φ hφ ↦ hz₁.2.2.2.2.2.2 φ ⟨⟨hα.1.trans hφ.1, hφ.2.trans hγ.2⟩,
      fun h ↦ h.elim hφ.1.ne' hφ.2.ne⟩⟩
  have hM2 := (neg_negSol_iff hαγ).mpr ⟨hz₂.1.mono hsub_mid,
    fun φ hφ ↦ hz₂.2.2.1 φ (Or.inl hφ),
    fun φ hφ ↦ hz₂.2.2.2.2.2.2 φ ⟨⟨hα.1.trans hφ.1, hφ.2.trans hγ.2⟩,
      fun h ↦ h.elim hφ.1.ne' hφ.2.ne⟩⟩
  have heq_mid_neg := ODE.eqOn_Icc_of_right_eq hM1 hM2 hq_mid (by simp [hγ_eq])
  have hR1 := (negReflFun_negSol_iff hγ).mpr ⟨hz₁.1.mono (Icc_subset_Icc_left hγ.1.le),
    fun φ hφ ↦ hz₁.2.2.1 φ (Or.inr hφ),
    fun φ hφ ↦ hz₁.2.2.2.2.2.2 φ ⟨⟨hγ.1.trans hφ.1, hφ.2⟩,
      fun h ↦ h.elim (hαγ.trans hφ.1).ne' hφ.1.ne'⟩⟩
  have hR2 := (negReflFun_negSol_iff hγ).mpr ⟨hz₂.1.mono (Icc_subset_Icc_left hγ.1.le),
    fun φ hφ ↦ hz₂.2.2.1 φ (Or.inr hφ),
    fun φ hφ ↦ hz₂.2.2.2.2.2.2 φ ⟨⟨hγ.1.trans hφ.1, hφ.2⟩,
      fun h ↦ h.elim (hαγ.trans hφ.1).ne' hφ.1.ne'⟩⟩
  have heq_right_neg := ODE.eqOn_Icc_of_right_eq hR1 hR2
    (fun ψ hψ ↦ (hq_right ψ hψ).le) (by simp [negReflFun_apply, hγ_eq])
  intro φ hφ
  rcases le_or_gt φ α with hle_α | hgt_α
  · exact heq_left ⟨hφ.1, hle_α⟩
  · rcases le_or_gt φ γ with hle_γ | hgt_γ
    · have hpt := heq_mid_neg ⟨hgt_α.le, hle_γ⟩
      dsimp at hpt
      linarith
    · have hpt := heq_right_neg (x := 1 - φ) ⟨by linarith [hφ.2], by linarith [hgt_γ]⟩
      simp only [negReflFun_apply, sub_sub_cancel] at hpt
      linarith

end Helpers

/-! ### 2. Theorem 2.1(a): Unique Speed and Unique Profile up to Shift When `γ < α` -/

section SubcaseAlphaGtGamma

/-- Characterization of admissible wavefront speeds when `γ < α`: `c` is admissible if and only if
`critSpeedC11 < critSpeedC12`, `critSpeedC32 ≤ critSpeedC1`, and `c = critSpeedC1`. -/
theorem mem_admissibleSpeedSet_iff_of_gt {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) :
    c ∈ admissibleSpeedSet f D g ↔
      critSpeedC11 f D g α γ < critSpeedC12 f D g α γ ∧
        critSpeedC32 f D g α γ ≤ (critSpeedC1 f D g α γ : EReal) ∧
        c = critSpeedC1 f D g α γ := by
  rw [mem_admissibleSpeedSet, ← prop1_iff_of_speed hs hαγ]
  constructor
  · rintro ⟨φ, hwf⟩
    obtain ⟨z, hz, _⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.le hwf
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨φ, hwf, _⟩ := wavefront_of_firstOrderRedSol_ne hs hαγ.ne' hz
    exact ⟨φ, hwf⟩

/-- **Theorem 2.1(a) (``, case `α > γ`)**:
when `γ < α`, either `admissibleSpeedSet f D g = ∅` or `admissibleSpeedSet f D g` consists of the
single speed `critSpeedC1 f D g α γ` (with `critSpeedC11 < critSpeedC12` and
`critSpeedC32 ≤ critSpeedC1`); any two wavefronts of the same speed agree up to a spatial shift;
and every wavefront crosses `γ` at a unique point `ξ_γ` with `deriv φ ξ_γ < 0`, forbidding any
nontrivial plateau stretching at level `γ`. -/
theorem th_multiplicity_gt {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) :
    (admissibleSpeedSet f D g = ∅ ∨
      (critSpeedC11 f D g α γ < critSpeedC12 f D g α γ ∧
        critSpeedC32 f D g α γ ≤ (critSpeedC1 f D g α γ : EReal) ∧
        admissibleSpeedSet f D g = {critSpeedC1 f D g α γ})) ∧
    (∀ c : ℝ, ∀ φ₁ φ₂ : ℝ → ℝ,
      IsWavefront f D g c φ₁ → IsWavefront f D g c φ₂ → IsUniqueUpToShift φ₁ φ₂) ∧
    (∀ c : ℝ, ∀ φ : ℝ → ℝ, IsWavefront f D g c φ →
      (∃! ξ_γ : ℝ, φ ξ_γ = γ) ∧
      (∀ ξ_γ : ℝ, φ ξ_γ = γ → HasDerivAt φ (deriv φ ξ_γ) ξ_γ ∧ deriv φ ξ_γ < 0) ∧
      (∀ ξ_γ δ₁ δ₂ : ℝ, φ ξ_γ = γ → 0 ≤ δ₁ → 0 ≤ δ₂ → 0 < δ₁ + δ₂ →
        ¬ IsWavefront f D g c (stretchProfile φ γ ξ_γ δ₁ δ₂))) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases hne : (admissibleSpeedSet f D g).Nonempty
    · right
      obtain ⟨c₀, hc₀⟩ := hne
      obtain ⟨hlt, hc32, _⟩ := (mem_admissibleSpeedSet_iff_of_gt hs hαγ).mp hc₀
      refine ⟨hlt, hc32, ?_⟩
      ext c
      rw [mem_admissibleSpeedSet_iff_of_gt hs hαγ, mem_singleton_iff]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hlt, hc32, h⟩⟩
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)
  · intro c φ₁ φ₂ hwf₁ hwf₂
    obtain ⟨z₁, hz₁, hflux₁⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.le hwf₁
    obtain ⟨z₂, hz₂, hflux₂⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.le hwf₂
    have heq := (prop1_unique hs hαγ hz₁ hz₂).2.2
    exact isUniqueUpToShift_of_firstOrderRedSol_ne hs hαγ.ne' hz₁ hwf₁ hwf₂ hflux₁
      fun ξ hD ↦ (heq (hwf₂.range_subset_Icc ξ)).trans (hflux₂ ξ hD)
  · intro c φ hwf
    obtain ⟨huniq, hslope⟩ := existsUnique_eq_gamma_and_deriv_neg_of_wavefront hs (Or.inl hαγ) hwf
    refine ⟨huniq, hslope, fun ξ_γ δ₁ δ₂ _ hδ₁ hδ₂ hsum hwf_s ↦ ?_⟩
    obtain ⟨ξ₀, _, huniq_s⟩ :=
      (existsUnique_eq_gamma_and_deriv_neg_of_wavefront hs (Or.inl hαγ) hwf_s).1
    have hL : stretchProfile φ γ ξ_γ δ₁ δ₂ (ξ_γ - δ₁) = γ :=
      stretchProfile_of_mem_Icc le_rfl (by linarith)
    have hR : stretchProfile φ γ ξ_γ δ₁ δ₂ (ξ_γ + δ₂) = γ :=
      stretchProfile_of_mem_Icc (by linarith) le_rfl
    have heq_pts : ξ_γ - δ₁ = ξ_γ + δ₂ := (huniq_s _ hL).trans (huniq_s _ hR).symm
    linarith

end SubcaseAlphaGtGamma

/-! ### 3. Theorem 2.1(b): Bounded Interval and Plateau Stretchings When `α = γ` -/

section SubcaseAlphaEqGamma

/-- **Theorem 2.1(b) (``, case `α = γ`)**:
when `α = γ`, `admissibleSpeedSet f D g` is a bounded interval (`Bornology.IsBounded` and
`OrdConnected`); for every speed `c`, wavefront profiles are closed under arbitrary non-negative
plateau stretchings at level `γ` and unique up to shifts and stretchings at `γ`; and under the
integrability/steepness condition `(2.3)` (`IsIntegrableSteepAtGamma g γ`), `admissibleSpeedSet`
coincides with `{c : ℝ | critSpeedC32 ≤ c ≤ critSpeedC11}` and is closed in `ℝ`. -/
theorem th_multiplicity_eq {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ) :
    Bornology.IsBounded (admissibleSpeedSet f D g) ∧
      OrdConnected (admissibleSpeedSet f D g) ∧
      (∀ c : ℝ, ∀ φ₁ φ₂ : ℝ → ℝ,
        IsWavefront f D g c φ₁ → IsWavefront f D g c φ₂ →
          IsUniqueUpToShiftAndStretch γ φ₁ φ₂) ∧
      (∀ c : ℝ, ∀ φ : ℝ → ℝ, IsWavefront f D g c φ →
        ∀ ξ_γ δ₁ δ₂ : ℝ, φ ξ_γ = γ → 0 ≤ δ₁ → 0 ≤ δ₂ →
          IsWavefront f D g c (stretchProfile φ γ ξ_γ δ₁ δ₂)) ∧
      (IsIntegrableSteepAtGamma g γ →
        admissibleSpeedSet f D g =
          {c : ℝ | critSpeedC32 f D g α γ ≤ (c : EReal) ∧
            (c : EReal) ≤ critSpeedC11 f D g α γ} ∧
        IsClosed (admissibleSpeedSet f D g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (isCompact_Icc (a := derivWithin f (Icc 0 1) 1)
      (b := derivWithin f (Icc 0 1) α)).isBounded.subset ?_
    rintro c ⟨φ, hwf⟩
    have hb := nec_bounds hs hαγ.le hwf
    exact ⟨hb.2.2.1, hb.2.2.2⟩
  · exact ordConnected_iff.mpr fun c₁ hc₁ c₂ hc₂ _ c hc ↦
      isWavefront_mem_Icc_of_alpha_eq_gamma hs hαγ hc₁ hc₂ hc.1 hc.2
  · intro c φ₁ φ₂ hwf₁ hwf₂
    obtain ⟨z₁, hz₁, hflux₁⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.ge hwf₁
    obtain ⟨z₂, hz₂, hflux₂⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.ge hwf₂
    have heq := (prop2_iff_of_speed hs hαγ).2 z₁ z₂ hz₁ hz₂
    exact isUniqueUpToShiftAndStretch_of_firstOrderRedSol_eq hs hαγ hz₁ hwf₁ hwf₂ hflux₁
      fun ξ hD ↦ (heq (hwf₂.range_subset_Icc ξ)).trans (hflux₂ ξ hD)
  · intro c φ hwf ξ_γ δ₁ δ₂ hφ_γ hδ₁ hδ₂
    obtain ⟨z, hz, hflux⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.ge hwf
    refine isWavefront_stretchProfile hs hwf hφ_γ
      (hz.1.comp_continuous hwf.continuous hwf.range_subset_Icc)
      (Filter.Eventually.of_forall fun ξ ↦
        flux_everywhere_of_zeros hs.diffusivity hwf.range_subset_Icc
          hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2.1 hflux ξ)
      (by simp only [Function.comp_apply, hφ_γ, ← hαγ, hz.2.2.2.2.1]) hδ₁ hδ₂
  · intro hsteep
    have hset : admissibleSpeedSet f D g =
        {c : ℝ | critSpeedC32 f D g α γ ≤ (c : EReal) ∧
          (c : EReal) ≤ critSpeedC11 f D g α γ} := by
      ext c
      simp only [mem_admissibleSpeedSet]
      change (∃ φ, IsWavefront f D g c φ) ↔
        critSpeedC32 f D g α γ ≤ (c : EReal) ∧ (c : EReal) ≤ critSpeedC11 f D g α γ
      rw [← (prop2_iff_of_speed hs hαγ (c := c)).1]
      exact ⟨fun ⟨φ, hwf⟩ ↦
          let ⟨z, hz, _⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.ge hwf; ⟨z, hz⟩,
        fun ⟨z, hz⟩ ↦
          let ⟨φ, hwf, _⟩ := wavefront_of_firstOrderRedSol_eq hs hαγ hsteep hz; ⟨φ, hwf⟩⟩
    obtain ⟨h11_bot, h11_top⟩ := prop2_c11_finite hs hαγ
    exact ⟨hset, hset ▸ isClosed_ereal_Icc (critSpeedC32_ne_bot hs) h11_bot h11_top⟩

end SubcaseAlphaEqGamma

/-! ### 4. Theorem 2.1(c): One-Parameter Slope Families and Zero-Slope Profiles When `α < γ` -/

section SubcaseAlphaLtGamma

/-- Minimum admissible crossing slope `λ_c := β(c) / D(γ)` at level `γ` for an interior speed `c`
in the regime `α < γ` (Theorem 2.1(c)). -/
def minSlopeAtGamma (f D g : ℝ → ℝ) (α γ c : ℝ) : ℝ :=
  betaThreshold f D g α γ c / D γ

theorem minSlopeAtGamma_def (f D g : ℝ → ℝ) (α γ : ℝ) :
    minSlopeAtGamma f D g α γ = fun c ↦ betaThreshold f D g α γ c / D γ := by rfl

@[simp, grind =]
theorem minSlopeAtGamma_apply (f D g : ℝ → ℝ) (α γ c : ℝ) :
    minSlopeAtGamma f D g α γ c = betaThreshold f D g α γ c / D γ := by rfl

/-- **Theorem 2.1(c) (``, case `α < γ`)**:
when `α < γ`, `admissibleSpeedSet f D g` is a bounded interval with interior
`{c : ℝ | critSpeedC32 < c < min critSpeedC11 critSpeedC31}`. For every
`c ∈ interior (admissibleSpeedSet f D g)`, `minSlopeAtGamma f D g α γ c < 0` and the negative
crossing slopes `μ ∈ [minSlopeAtGamma f D g α γ c, 0)` parameterize a family of wavefronts `φ_μ`,
each crossing `γ` at a unique `ξ_γ` with `HasDerivAt φ_μ μ ξ_γ` and unique up to spatial shift.
Under `(2.3)` (`IsIntegrableSteepAtGamma g γ`), `admissibleSpeedSet f D g` equals the closed
interval `{c : ℝ | critSpeedC32 ≤ c ≤ min critSpeedC11 critSpeedC31}`, and every admissible speed
`c` also admits zero-slope wavefronts `φ₀` (`IsZeroSlopeAtGamma γ φ₀`), closed under plateau
stretchings at `γ` and unique up to shifts and stretchings at `γ`. -/
theorem th_multiplicity_lt {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) :
    Bornology.IsBounded (admissibleSpeedSet f D g) ∧
      OrdConnected (admissibleSpeedSet f D g) ∧
      interior (admissibleSpeedSet f D g) =
        {c : ℝ | critSpeedC32 f D g α γ < (c : EReal) ∧
          (c : EReal) < min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ)} ∧
      (∀ c ∈ interior (admissibleSpeedSet f D g),
        minSlopeAtGamma f D g α γ c < 0 ∧
        (∀ μ ∈ Ico (minSlopeAtGamma f D g α γ c) 0,
          ∃ φ_μ : ℝ → ℝ, IsWavefront f D g c φ_μ ∧
            (∃! ξ_γ : ℝ, φ_μ ξ_γ = γ) ∧
            (∀ ξ_γ : ℝ, φ_μ ξ_γ = γ → HasDerivAt φ_μ μ ξ_γ) ∧
            ∀ ψ : ℝ → ℝ, IsWavefront f D g c ψ →
              (∃ ξ_γ : ℝ, ψ ξ_γ = γ ∧ deriv ψ ξ_γ = μ) → IsUniqueUpToShift φ_μ ψ) ∧
        (∀ ψ : ℝ → ℝ, IsWavefront f D g c ψ → ∀ ξ_γ : ℝ, ψ ξ_γ = γ → deriv ψ ξ_γ < 0 →
          deriv ψ ξ_γ ∈ Ico (minSlopeAtGamma f D g α γ c) 0)) ∧
      (IsIntegrableSteepAtGamma g γ →
        admissibleSpeedSet f D g =
          {c : ℝ | critSpeedC32 f D g α γ ≤ (c : EReal) ∧
            (c : EReal) ≤ min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ)} ∧
        IsClosed (admissibleSpeedSet f D g) ∧
        ∀ c ∈ admissibleSpeedSet f D g,
          ∃ φ₀ : ℝ → ℝ, IsWavefront f D g c φ₀ ∧ IsZeroSlopeAtGamma γ φ₀ ∧
            (∀ ξ_γ : ℝ, φ₀ ξ_γ = γ → HasDerivAt φ₀ 0 ξ_γ) ∧
            (∀ ψ : ℝ → ℝ, IsWavefront f D g c ψ → IsZeroSlopeAtGamma γ ψ →
              ∀ ξ_γ δ₁ δ₂ : ℝ, ψ ξ_γ = γ → 0 ≤ δ₁ → 0 ≤ δ₂ →
                IsWavefront f D g c (stretchProfile ψ γ ξ_γ δ₁ δ₂)) ∧
            (∀ ψ : ℝ → ℝ, IsWavefront f D g c ψ → IsZeroSlopeAtGamma γ ψ →
              IsUniqueUpToShiftAndStretch γ φ₀ ψ)) := by
  obtain ⟨⟨h11_bot, h11_top⟩, ⟨h31_bot, h31_top⟩⟩ := prop3_finite hs hαγ
  have hmin_bot : min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) ≠ ⊥ :=
    fun h ↦ (min_eq_bot.mp h).elim h11_bot h31_bot
  have hmin_top : min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) ≠ ⊤ :=
    ((min_le_left _ _).trans_lt (lt_top_iff_ne_top.mpr h11_top)).ne
  have hsub_open : {c : ℝ | critSpeedC32 f D g α γ < (c : EReal) ∧
      (c : EReal) < min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ)} ⊆
      admissibleSpeedSet f D g := by
    intro c ⟨hc32, hcm⟩
    obtain ⟨hc11, hc31⟩ := lt_min_iff.mp hcm
    obtain ⟨hβ_pos, hfam⟩ := prop3_of_mem hs hαγ hc32 hc31 hc11.le
    obtain ⟨z, hz, _⟩ := (hfam (betaThreshold f D g α γ c) hβ_pos).mpr le_rfl
    obtain ⟨φ, hwf, _⟩ := wavefront_of_firstOrderRedSol_ne hs hαγ.ne hz
    exact ⟨φ, hwf⟩
  have hsub_closed : admissibleSpeedSet f D g ⊆
      {c : ℝ | critSpeedC32 f D g α γ ≤ (c : EReal) ∧
        (c : EReal) ≤ min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ)} := by
    rintro c ⟨φ, hwf⟩
    obtain ⟨z, hz, _⟩ := exists_firstOrderRedSolPrime_of_wavefront_lt hs hαγ hwf
    exact ((rem_problem0prime hs hαγ).1 c).mp ⟨z, hz⟩
  obtain ⟨hbdd, hord, hint_eq⟩ :=
    sandwich_interval_props (critSpeedC32_ne_bot hs) hmin_bot hmin_top hsub_open hsub_closed
  have hDγ_neg : D γ < 0 := hs.diffusivity.neg_right ⟨hαγ, hs.reaction.gamma_lt_one⟩
  refine ⟨hbdd, hord, hint_eq, ?_, ?_⟩
  · intro c hc_int
    have hc_mem : critSpeedC32 f D g α γ < (c : EReal) ∧
        (c : EReal) < min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) := by
      rwa [hint_eq] at hc_int
    obtain ⟨hc11, hc31⟩ := lt_min_iff.mp hc_mem.2
    obtain ⟨hβ_pos, hfam⟩ := prop3_of_mem hs hαγ hc_mem.1 hc31 hc11.le
    refine ⟨by rw [minSlopeAtGamma_apply]; exact div_neg_of_pos_of_neg hβ_pos hDγ_neg, ?_, ?_⟩
    · intro μ hμ
      let s : ℝ := D γ * μ
      have hs_pos : 0 < s := mul_pos_of_neg_of_neg hDγ_neg hμ.2
      have hs_le : s ≤ betaThreshold f D g α γ c := by
        have h1 := hμ.1
        rw [minSlopeAtGamma_apply, div_le_iff_of_neg hDγ_neg] at h1
        dsimp [s]
        linarith
      obtain ⟨z, hz, hzγ, hz_uniq⟩ := (hfam s hs_pos).mpr hs_le
      obtain ⟨φ_μ, hwf_μ, hflux_μ⟩ := wavefront_of_firstOrderRedSol_ne hs hαγ.ne hz
      obtain ⟨huniq_γ, hslope_γ⟩ :=
        existsUnique_eq_gamma_and_deriv_eq_div_neg_of_redSol_pos hs hαγ hwf_μ hflux_μ
          (hzγ ▸ hs_pos)
      have hdiv_eq : z γ / D γ = μ := by
        rw [hzγ]
        exact mul_div_cancel_left₀ μ hDγ_neg.ne
      refine ⟨φ_μ, hwf_μ, huniq_γ, fun ξ_γ hξ_γ ↦ hdiv_eq ▸ (hslope_γ ξ_γ hξ_γ).1,
        fun ψ hψ ⟨ξ₀, hξ₀, hdξ₀⟩ ↦ ?_⟩
      obtain ⟨w, _, hw_flux, hw_upg⟩ := exists_firstOrderRedSolPrime_of_wavefront_lt hs hαγ hψ
      have hwγ : w γ = s := by
        have h1 := hw_flux ξ₀ (by rw [hξ₀]; exact hDγ_neg.ne)
        rw [hξ₀, hdξ₀] at h1
        exact h1
      have hw_red : IsFirstOrderRedSol f D g α c w := (hw_upg (hwγ ▸ hs_pos.ne')).2
      have heq_wz : EqOn w z (Icc 0 1) := hz_uniq w hw_red hwγ
      exact isUniqueUpToShift_of_firstOrderRedSol_ne hs hαγ.ne hz hwf_μ hψ hflux_μ
        fun ξ hD ↦ (heq_wz (hψ.range_subset_Icc ξ)).symm.trans (hw_flux ξ hD)
    · intro ψ hψ ξ_γ hξ_γ hd_neg
      obtain ⟨w, _, hw_flux, hw_upg⟩ := exists_firstOrderRedSolPrime_of_wavefront_lt hs hαγ hψ
      have hwγ_eq : w γ = D γ * deriv ψ ξ_γ := by
        have h1 := hw_flux ξ_γ (by rw [hξ_γ]; exact hDγ_neg.ne)
        rwa [hξ_γ] at h1
      have hwγ_pos : 0 < w γ := hwγ_eq ▸ mul_pos_of_neg_of_neg hDγ_neg hd_neg
      have hw_red : IsFirstOrderRedSol f D g α c w := (hw_upg hwγ_pos.ne').2
      have hw_le : w γ ≤ betaThreshold f D g α γ c :=
        (hfam (w γ) hwγ_pos).mp ⟨w, hw_red, rfl, fun u hu huγ ↦
          redSolPrime_eqOn_of_eq_gamma hs hαγ (hu.toPrime hs.reaction.gamma_mem hαγ.le)
            (hw_red.toPrime hs.reaction.gamma_mem hαγ.le) huγ⟩
      rw [mem_Ico, minSlopeAtGamma_apply, div_le_iff_of_neg hDγ_neg]
      exact ⟨by linarith, hd_neg⟩
  · intro hsteep
    have hset : admissibleSpeedSet f D g =
        {c : ℝ | critSpeedC32 f D g α γ ≤ (c : EReal) ∧
          (c : EReal) ≤ min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ)} := by
      refine subset_antisymm hsub_closed fun c hc ↦ ?_
      obtain ⟨z, hz, hzγ⟩ := (rem_problem0prime_zero_gamma hs hαγ).mpr hc
      obtain ⟨φ₀, hwf₀, _⟩ := wavefront_of_firstOrderRedSolPrime_zero hs hαγ hsteep hz hzγ
      exact ⟨φ₀, hwf₀⟩
    refine ⟨hset, hset ▸ isClosed_ereal_Icc (critSpeedC32_ne_bot hs) hmin_bot hmin_top,
      fun c hc ↦ ?_⟩
    have hc_mem : critSpeedC32 f D g α γ ≤ (c : EReal) ∧
        (c : EReal) ≤ min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) := by
      rwa [hset] at hc
    obtain ⟨z₀, hz₀, hz₀γ⟩ := (rem_problem0prime_zero_gamma hs hαγ).mpr hc_mem
    obtain ⟨φ₀, hwf₀, hflux₀, _, hd₀⟩ :=
      wavefront_of_firstOrderRedSolPrime_zero hs hαγ hsteep hz₀ hz₀γ
    have hzero₀ : IsZeroSlopeAtGamma γ φ₀ := isZeroSlopeAtGamma_iff.mpr fun ξ hξ ↦ (hd₀ ξ hξ).deriv
    refine ⟨φ₀, hwf₀, hzero₀, hd₀, ?_, ?_⟩
    · intro ψ hψ hψ_zero ξ_γ δ₁ δ₂ hψ_γ hδ₁ hδ₂
      obtain ⟨w, hw, hw_flux, _⟩ := exists_firstOrderRedSolPrime_of_wavefront_lt hs hαγ hψ
      have hwγ : w γ = 0 :=
        (isZeroSlopeAtGamma_iff_redSol_apply_gamma_eq_zero hs hαγ hψ hw_flux).mp hψ_zero
      exact isWavefront_stretchProfile hs hψ hψ_γ
        (hw.1.comp_continuous hψ.continuous hψ.range_subset_Icc)
        (Filter.Eventually.of_forall fun ξ ↦
          flux_everywhere_of_zeros hs.diffusivity hψ.range_subset_Icc
            hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1 hw_flux ξ)
        (by simp only [Function.comp_apply, hψ_γ, hwγ]) hδ₁ hδ₂
    · intro ψ hψ hψ_zero
      obtain ⟨w, hw, hw_flux, _⟩ := exists_firstOrderRedSolPrime_of_wavefront_lt hs hαγ hψ
      have hwγ : w γ = 0 :=
        (isZeroSlopeAtGamma_iff_redSol_apply_gamma_eq_zero hs hαγ hψ hw_flux).mp hψ_zero
      have heq := redSolPrime_eqOn_of_eq_gamma hs hαγ hz₀ hw (hz₀γ.trans hwγ.symm)
      exact isUniqueUpToShiftAndStretch_of_firstOrderRedSolPrime_zero hs hαγ hz₀ hz₀γ hwf₀ hψ
        hflux₀ fun ξ hD ↦ (heq (hψ.range_subset_Icc ξ)).trans (hw_flux ξ hD)

end SubcaseAlphaLtGamma

/-! ### 5. Strict Negativity of `φ'`, Master Theorem 2.1, and Equilibrium Regularity -/

section DerivativeAndEquilibria

/-- **Strict negativity of `φ'` (Theorem 2.1, final part)**:
for any wavefront `φ` of a sign-changing bistable system `(f, D, g)`:
- if `γ ≤ α`, then `HasDerivAt φ (deriv φ ξ) ξ ∧ deriv φ ξ < 0` wherever `φ ξ ∉ {0, α, 1}`;
- if `α < γ`, then `HasDerivAt φ (deriv φ ξ) ξ ∧ deriv φ ξ < 0` wherever `φ ξ ∉ {0, α, γ, 1}`;
- if `α < γ` and `(2.2)` (`IsSublinearAtGamma g γ`) holds, then
  `HasDerivAt φ (deriv φ ξ) ξ ∧ deriv φ ξ < 0` wherever `φ ξ ∉ {0, α, 1}`. -/
theorem th_multiplicity_deriv_neg {f D g : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hwf : IsWavefront f D g c φ) :
    (γ ≤ α → ∀ ξ : ℝ, φ ξ ∉ ({0, α, 1} : Set ℝ) →
      HasDerivAt φ (deriv φ ξ) ξ ∧ deriv φ ξ < 0) ∧
    (α < γ → ∀ ξ : ℝ, φ ξ ∉ ({0, α, γ, 1} : Set ℝ) →
      HasDerivAt φ (deriv φ ξ) ξ ∧ deriv φ ξ < 0) ∧
    (α < γ → IsSublinearAtGamma g γ → ∀ ξ : ℝ, φ ξ ∉ ({0, α, 1} : Set ℝ) →
      HasDerivAt φ (deriv φ ξ) ξ ∧ deriv φ ξ < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hαγ ξ hξ
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hξ
    by_cases hγ : φ ξ = γ
    · have hlt : γ < α := lt_of_le_of_ne hαγ (hγ ▸ hξ.2.1)
      exact (existsUnique_eq_gamma_and_deriv_neg_of_wavefront hs (Or.inl hlt) hwf).2 ξ hγ
    · exact wavefront_strictAnti_off_zeros hs hwf (by simp [hξ.1, hξ.2.1, hξ.2.2, hγ])
  · intro _ ξ hξ
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hξ
    exact wavefront_strictAnti_off_zeros hs hwf (by simp [hξ.1, hξ.2.1, hξ.2.2.1, hξ.2.2.2])
  · intro hαγ hsub ξ hξ
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hξ
    by_cases hγ : φ ξ = γ
    · exact (existsUnique_eq_gamma_and_deriv_neg_of_wavefront hs (Or.inr ⟨hαγ, hsub⟩) hwf).2 ξ hγ
    · exact wavefront_strictAnti_off_zeros hs hwf (by simp [hξ.1, hξ.2.1, hξ.2.2, hγ])

/-- **Theorem 2.1 (``)**: complete speed-set structure, profile uniqueness
and family classification, and strict negativity of `φ'` across `(a)` `γ < α`, `(b)` `α = γ`, and
`(c)` `α < γ`. -/
theorem th_multiplicity {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) :
    ((admissibleSpeedSet f D g = ∅) ∨
      ((γ < α → critSpeedC11 f D g α γ < critSpeedC12 f D g α γ ∧
          critSpeedC32 f D g α γ ≤ (critSpeedC1 f D g α γ : EReal) ∧
          admissibleSpeedSet f D g = {critSpeedC1 f D g α γ} ∧
          ∀ c : ℝ, ∀ φ₁ φ₂ : ℝ → ℝ,
            IsWavefront f D g c φ₁ → IsWavefront f D g c φ₂ → IsUniqueUpToShift φ₁ φ₂) ∧
       (α = γ → Bornology.IsBounded (admissibleSpeedSet f D g) ∧
          OrdConnected (admissibleSpeedSet f D g) ∧
          (∀ c : ℝ, ∀ φ₁ φ₂ : ℝ → ℝ,
            IsWavefront f D g c φ₁ → IsWavefront f D g c φ₂ →
              IsUniqueUpToShiftAndStretch γ φ₁ φ₂) ∧
          (IsIntegrableSteepAtGamma g γ → IsClosed (admissibleSpeedSet f D g))) ∧
       (α < γ → Bornology.IsBounded (admissibleSpeedSet f D g) ∧
          OrdConnected (admissibleSpeedSet f D g) ∧
          (∀ c ∈ interior (admissibleSpeedSet f D g),
            minSlopeAtGamma f D g α γ c < 0 ∧
            ∀ μ ∈ Ico (minSlopeAtGamma f D g α γ c) 0,
              ∃ φ_μ : ℝ → ℝ, IsWavefront f D g c φ_μ ∧
                (∃! ξ_γ : ℝ, φ_μ ξ_γ = γ) ∧
                (∀ ξ_γ : ℝ, φ_μ ξ_γ = γ → HasDerivAt φ_μ μ ξ_γ) ∧
                ∀ ψ : ℝ → ℝ, IsWavefront f D g c ψ →
                  (∃ ξ_γ : ℝ, ψ ξ_γ = γ ∧ deriv ψ ξ_γ = μ) → IsUniqueUpToShift φ_μ ψ) ∧
          (IsIntegrableSteepAtGamma g γ → IsClosed (admissibleSpeedSet f D g) ∧
            ∀ c ∈ admissibleSpeedSet f D g,
              ∃ φ₀ : ℝ → ℝ, IsWavefront f D g c φ₀ ∧ IsZeroSlopeAtGamma γ φ₀ ∧
                ∀ ψ : ℝ → ℝ, IsWavefront f D g c ψ → IsZeroSlopeAtGamma γ ψ →
                  IsUniqueUpToShiftAndStretch γ φ₀ ψ)))) ∧
    (∀ c : ℝ, ∀ φ : ℝ → ℝ, IsWavefront f D g c φ →
      (γ ≤ α → ∀ ξ : ℝ, φ ξ ∉ ({0, α, 1} : Set ℝ) →
        HasDerivAt φ (deriv φ ξ) ξ ∧ deriv φ ξ < 0) ∧
      (α < γ → ∀ ξ : ℝ, φ ξ ∉ ({0, α, γ, 1} : Set ℝ) →
        HasDerivAt φ (deriv φ ξ) ξ ∧ deriv φ ξ < 0) ∧
      (α < γ → IsSublinearAtGamma g γ → ∀ ξ : ℝ, φ ξ ∉ ({0, α, 1} : Set ℝ) →
        HasDerivAt φ (deriv φ ξ) ξ ∧ deriv φ ξ < 0)) := by
  refine ⟨?_, fun _ _ hwf ↦ th_multiplicity_deriv_neg hs hwf⟩
  by_cases hemp : admissibleSpeedSet f D g = ∅
  · exact Or.inl hemp
  · right
    refine ⟨fun hgt ↦ ?_, fun heq ↦ ?_, fun hlt ↦ ?_⟩
    · obtain ⟨hor, huniq, _⟩ := th_multiplicity_gt hs hgt
      obtain ⟨h1, h2, h3⟩ := hor.resolve_left hemp
      exact ⟨h1, h2, h3, huniq⟩
    · obtain ⟨hbdd, hord, huniq, _, hcl⟩ := th_multiplicity_eq hs heq
      exact ⟨hbdd, hord, huniq, fun hst ↦ (hcl hst).2⟩
    · obtain ⟨hbdd, hord, _, hfam, hcl⟩ := th_multiplicity_lt hs hlt
      exact ⟨hbdd, hord, fun c hc ↦ ⟨(hfam c hc).1, (hfam c hc).2.1⟩,
        fun hst ↦ ⟨(hcl hst).2.1, fun c hc ↦
          let ⟨φ₀, hwf₀, hz₀, _, _, hu₀⟩ := (hcl hst).2.2 c hc; ⟨φ₀, hwf₀, hz₀, hu₀⟩⟩⟩

/-- When `α ≠ γ`, any wavefront `φ` crosses `α` at a unique point `ξ_α`, with `φ > α` strictly to
the left of `ξ_α` and `φ < α` strictly to the right of `ξ_α` (no plateau at level `α`). -/
theorem wavefront_strict_crossing_at_alpha {f D g : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hne : α ≠ γ)
    (hwf : IsWavefront f D g c φ) :
    ∃! ξ_α : ℝ, φ ξ_α = α ∧ (∀ ξ < ξ_α, α < φ ξ) ∧ (∀ ξ > ξ_α, φ ξ < α) := by
  obtain ⟨ξ_α, hξ_α, huniq⟩ := existsUnique_eq_alpha_of_wavefront hs hne hwf
  refine ⟨ξ_α, ⟨hξ_α, ?_, ?_⟩, fun y hy ↦ huniq y hy.1⟩
  · exact fun ξ hξ ↦ lt_of_le_of_ne (hξ_α ▸ hwf.antitone hξ.le) fun h ↦ hξ.ne (huniq ξ h.symm)
  · exact fun ξ hξ ↦ lt_of_le_of_ne (hξ_α ▸ hwf.antitone hξ.le) fun h ↦ hξ.ne' (huniq ξ h)

private lemma wavefront_isClassicalTWAt_of_D_ne_zero {f D g : ℝ → ℝ} {α γ c ℓ : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hwf : IsWavefront f D g c φ) (hDℓ : D ℓ ≠ 0) :
    IsClassicalTWAt f D g univ c φ ℓ := by
  intro ξ₀ _ hξ₀
  let U : Set ℝ := {ξ : ℝ | D (φ ξ) ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne_fun (hs.diffusivity.continuousOn.comp_continuous hwf.continuous hwf.range_subset_Icc)
      continuous_const
  exact ⟨U, hU_open, show D (φ ξ₀) ≠ 0 by rwa [hξ₀], subset_univ U,
    isClassicalTWOn_of_isTravelingWave_ne_zero hs.convection.contDiffOn hs.diffusivity.contDiffOn
      hs.reaction.continuousOn (hwf.globalTW.mono hU_open (subset_univ U)) fun _ hξ ↦ hξ⟩

/-- **Classicality at equilibrium `0` when `D(0) > 0` (Section 2, L544)**:
if `0 < D 0`, every wavefront `φ` is classical at level `0` (`IsClassicalTWAt f D g univ c φ 0`)
and satisfies `HasDerivAt φ 0 ξ₀` at every point `ξ₀` where `φ ξ₀ = 0`. -/
theorem wavefront_isClassicalTWAt_zero_of_pos {f D g : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hwf : IsWavefront f D g c φ) (hD0 : 0 < D 0) :
    IsClassicalTWAt f D g univ c φ 0 ∧ ∀ ξ₀ : ℝ, φ ξ₀ = 0 → HasDerivAt φ 0 ξ₀ := by
  have hcls := wavefront_isClassicalTWAt_of_D_ne_zero hs hwf hD0.ne'
  refine ⟨hcls, fun ξ₀ hξ₀ ↦ ?_⟩
  obtain ⟨U, _, hξU, _, hclsU⟩ := hcls ξ₀ (mem_univ ξ₀) hξ₀
  have hdiff : HasDerivAt φ (deriv φ ξ₀) ξ₀ := (hclsU.2.1 ξ₀ hξU).hasDerivAt
  have hmin : IsLocalMin φ ξ₀ :=
    Filter.Eventually.of_forall fun ξ ↦ hξ₀ ▸ (hwf.range_subset_Icc ξ).1
  rwa [hmin.deriv_eq_zero] at hdiff

/-- **Classicality at equilibrium `1` when `D(1) < 0` (Section 2, L544)**:
if `D 1 < 0`, every wavefront `φ` is classical at level `1` (`IsClassicalTWAt f D g univ c φ 1`)
and satisfies `HasDerivAt φ 0 ξ₁` at every point `ξ₁` where `φ ξ₁ = 1`. -/
theorem wavefront_isClassicalTWAt_one_of_neg {f D g : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hwf : IsWavefront f D g c φ) (hD1 : D 1 < 0) :
    IsClassicalTWAt f D g univ c φ 1 ∧ ∀ ξ₁ : ℝ, φ ξ₁ = 1 → HasDerivAt φ 0 ξ₁ := by
  have hcls := wavefront_isClassicalTWAt_of_D_ne_zero hs hwf hD1.ne
  refine ⟨hcls, fun ξ₁ hξ₁ ↦ ?_⟩
  obtain ⟨U, _, hξU, _, hclsU⟩ := hcls ξ₁ (mem_univ ξ₁) hξ₁
  have hdiff : HasDerivAt φ (deriv φ ξ₁) ξ₁ := (hclsU.2.1 ξ₁ hξU).hasDerivAt
  have hmax : IsLocalMax φ ξ₁ :=
    Filter.Eventually.of_forall fun ξ ↦ hξ₁ ▸ (hwf.range_subset_Icc ξ).2
  rwa [hmax.deriv_eq_zero] at hdiff

end DerivativeAndEquilibria

end Papers.arxiv_2107_10530

end
