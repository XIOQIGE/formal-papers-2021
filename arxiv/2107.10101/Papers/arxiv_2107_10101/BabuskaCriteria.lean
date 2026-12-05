/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Vasquez-Beltran, B. Jayawardhana, R.
   Peletier, "Modeling and analysis of Duhem hysteresis operators with butterfly loops",
   arXiv:2107.10101v1, https://arxiv.org/abs/2107.10101. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10101.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Babuška Accommodation, Periodic Orbit Uniqueness, and Divergence Criteria

This module formalizes the Babuška convergence and divergence theorems of Section III.B
(`main.tex` lines 526–672) of M. A. Vasquez-Beltran, B. Jayawardhana, and R. Peletier,
*Modeling and analysis of Duhem hysteresis operators with butterfly loops*
(`arXiv:2107.10101v1`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2107_10101`:

1. **Babuška accommodation (`duhem_accommodation`)**:
   under `IsBabuskaMonotone f₁ f₂` and `IsAnhysteresisFunction f₁ f₂ α` (without backward one-sided
   Lipschitz regularity), the discrete Poincaré sequences `poincareGamma` and `poincareZeta`
   converge to a fixed-point pair `(γ_*, ζ_*)`, the response `duhemOp f₁ f₂ u γ_*` is
   `T`-periodic, and `duhemOp f₁ f₂ u γ₀ (t + n * T)` converges uniformly on `[0, T]` to
   `duhemOp f₁ f₂ u γ_* t`.
2. **Uniqueness of the accommodating periodic orbit (`duhem_periodicOrbit_unique`)**:
   under `IsBabuskaStrictMonotone f₁ f₂` (without backward one-sided Lipschitz regularity),
   `poincareMap` admits at most one fixed point on `ℝ`.
3. **Babuška divergence criterion (`poincareMap_sub_strictMono`,
   `poincareMap_fixedPoint_unique_of_divergent`, `duhem_divergence_pos`,
   `duhem_divergence_neg`)**:
   under `IsBabuskaDivergent f₁ f₂` and forward one-sided Lipschitz regularity,
   `γ ↦ poincareMap ... γ - γ` is strictly increasing, `poincareMap` admits at most one fixed
   point, and away from the equilibrium point both sequences diverge to `+∞` (when `P(γ₀) > γ₀`)
   or `-∞` (when `P(γ₀) < γ₀`).

## Source correspondence

* `main.tex`: Section III.B
  (``, ``,
  ``, and ``).

## Formalization notes

* In `arXiv:2107.10101v1`, Corollary 1 (``, lines 663–672) omits
  the non-equilibrium condition $P(\gamma_0) \neq \gamma_0$ (see
  `Papers/arxiv_2107_10101/README.md`, `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2107_10101

open DuhemHysteresis Filter Function MeasureTheory Set
open scoped Topology

section BabuskaAccommodation

private lemma upBranch_gt_of_end_gt {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) {α : ℝ → ℝ} (hα : Continuous α)
    {v_min v_max : ℝ} (hv : v_min ≤ v_max) :
    ∃ R₁ : ℝ, ∀ γ v : ℝ, v ∈ Icc v_min v_max →
      R₁ < duhemUpBranch f₁ f₂ v_min γ v_max → α v < duhemUpBranch f₁ f₂ v_min γ v := by
  have hLip := hBab.isDuhemOneSidedLipschitz
  obtain ⟨vM, _, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv) hα.continuousOn
  set M := α vM
  have hf₁α_cont : ContinuousOn (fun v ↦ max (f₁ v (α v)) 0) (Icc v_min v_max) :=
    ((hf₁.comp (continuous_id.prodMk hα)).max continuous_const).continuousOn
  obtain ⟨vC1, _, hC1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv) hf₁α_cont
  set C₁ := max (f₁ vC1 (α vC1)) 0
  have hC₁_nonneg : 0 ≤ C₁ := le_max_right _ _
  refine ⟨M + C₁ * (v_max - v_min), fun γ v hv_mem hζR ↦ ?_⟩
  by_contra! hle
  set y : ℝ → ℝ := duhemUpBranch f₁ f₂ v_min γ
  have hy_cont : ContinuousOn y (Ici v_min) :=
    continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const v_min γ
  let S : Set ℝ := {w ∈ Icc v v_max | y w ≤ M}
  have hvS : v ∈ S := ⟨⟨le_rfl, hv_mem.2⟩, hle.trans (hM hv_mem)⟩
  have hS_eq : S = Icc v v_max ∩ (Ici v_min ∩ y ⁻¹' Iic M) := by
    ext w
    simp only [S, mem_inter_iff, mem_Icc, mem_Ici, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨⟨hvw, hwv⟩, hyw⟩ ↦ ⟨⟨hvw, hwv⟩, hv_mem.1.trans hvw, hyw⟩,
      fun ⟨hmem, _, hyw⟩ ↦ ⟨hmem, hyw⟩⟩
  have hS_closed : IsClosed S :=
    hS_eq ▸ isClosed_Icc.inter (hy_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)
  obtain ⟨hw₀_mem, hyw₀_le⟩ := hS_closed.csSup_mem ⟨v, hvS⟩ ⟨v_max, fun w hw ↦ hw.1.2⟩
  have hv_le : v ≤ sSup S := hw₀_mem.1
  have hsSup_le : sSup S ≤ v_max := hw₀_mem.2
  set w₀ := sSup S
  have hw₀_lt : w₀ < v_max := by
    refine hsSup_le.lt_of_ne fun heq ↦ ?_
    have hy_end : y v_max ≤ M := heq ▸ hyw₀_le
    have h0 : M ≤ M + C₁ * (v_max - v_min) :=
      le_add_of_nonneg_right (mul_nonneg hC₁_nonneg (sub_nonneg.mpr hv))
    exact not_lt.mpr (hy_end.trans h0) hζR
  have hw₀_ge_min : v_min ≤ w₀ := hv_mem.1.trans hv_le
  have h_mvt : ∃ ξ ∈ Ioo w₀ v_max, f₁ ξ (y ξ) = (y v_max - y w₀) / (v_max - w₀) := by
    refine exists_hasDerivAt_eq_slope y (fun w ↦ f₁ w (y w)) hw₀_lt
      (hy_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hw₀_ge_min)))
      fun w hw ↦ hasDerivAt_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const
        v_min γ (hw₀_ge_min.trans_lt hw.1)
  obtain ⟨ξ, hξ, hslope⟩ := h_mvt
  have hξ_ge_w₀ : w₀ ≤ ξ := hξ.1.le
  have hξ_le_max : ξ ≤ v_max := hξ.2.le
  have hyξ_gt : M < y ξ := by
    by_contra! hle_ξ
    exact hξ.1.not_ge (le_csSup ⟨v_max, fun w hw ↦ hw.1.2⟩
      ⟨⟨hv_le.trans hξ_ge_w₀, hξ_le_max⟩, hle_ξ⟩)
  have hξ_mem : ξ ∈ Icc v_min v_max := ⟨hw₀_ge_min.trans hξ_ge_w₀, hξ_le_max⟩
  have hf₁_le : f₁ ξ (y ξ) ≤ C₁ := by
    have hαξ : α ξ ≤ y ξ := (hM hξ_mem).trans hyξ_gt.le
    exact (hBab.1 ξ (α ξ) (y ξ) hαξ).trans ((le_max_left _ _).trans (hC1 hξ_mem))
  have hdiff : y v_max - y w₀ ≤ C₁ * (v_max - v_min) := by
    have hpos : 0 < v_max - w₀ := sub_pos.mpr hw₀_lt
    rw [eq_div_iff hpos.ne'] at hslope
    calc
      y v_max - y w₀ = f₁ ξ (y ξ) * (v_max - w₀) := hslope.symm
      _ ≤ C₁ * (v_max - w₀) := mul_le_mul_of_nonneg_right hf₁_le hpos.le
      _ ≤ C₁ * (v_max - v_min) := mul_le_mul_of_nonneg_left
          (sub_le_sub_left hw₀_ge_min v_max) hC₁_nonneg
  have hbd : y v_max ≤ M + C₁ * (v_max - v_min) := by linarith only [hyw₀_le, hdiff]
  exact not_lt.mpr hbd hζR

private lemma downBranch_gt_of_end_gt {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) {α : ℝ → ℝ} (hα : Continuous α)
    {v_min v_max : ℝ} (hv : v_min ≤ v_max) :
    ∃ R₂ : ℝ, ∀ ζ v : ℝ, v ∈ Icc v_min v_max →
      R₂ < duhemDownBranch f₁ f₂ v_max ζ v_min → α v < duhemDownBranch f₁ f₂ v_max ζ v := by
  have hLip := hBab.isDuhemOneSidedLipschitz
  obtain ⟨vM, _, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv) hα.continuousOn
  set M := α vM
  have hf₂α_cont : ContinuousOn (fun v ↦ max (-f₂ v (α v)) 0) (Icc v_min v_max) :=
    ((hf₂.comp (continuous_id.prodMk hα)).neg.max continuous_const).continuousOn
  obtain ⟨vC2, _, hC2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv) hf₂α_cont
  set C₂ := max (-f₂ vC2 (α vC2)) 0
  have hC₂_nonneg : 0 ≤ C₂ := le_max_right _ _
  refine ⟨M + C₂ * (v_max - v_min), fun ζ v hv_mem hγR ↦ ?_⟩
  by_contra! hle
  set z : ℝ → ℝ := duhemDownBranch f₁ f₂ v_max ζ
  have hz_cont : ContinuousOn z (Iic v_max) :=
    continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const v_max ζ
  let S : Set ℝ := {w ∈ Icc v_min v | z w ≤ M}
  have hvS : v ∈ S := ⟨⟨hv_mem.1, le_rfl⟩, hle.trans (hM hv_mem)⟩
  have hS_eq : S = Icc v_min v ∩ (Iic v_max ∩ z ⁻¹' Iic M) := by
    ext w
    simp only [S, mem_inter_iff, mem_Icc, mem_Iic, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨⟨hvw, hwv⟩, hzw⟩ ↦ ⟨⟨hvw, hwv⟩, hwv.trans hv_mem.2, hzw⟩,
      fun ⟨hmem, _, hzw⟩ ↦ ⟨hmem, hzw⟩⟩
  have hS_closed : IsClosed S :=
    hS_eq ▸ isClosed_Icc.inter (hz_cont.preimage_isClosed_of_isClosed isClosed_Iic isClosed_Iic)
  obtain ⟨hw₀_mem, hzw₀_le⟩ := hS_closed.csInf_mem ⟨v, hvS⟩ ⟨v_min, fun w hw ↦ hw.1.1⟩
  have hv_min_le : v_min ≤ sInf S := hw₀_mem.1
  have hsInf_le : sInf S ≤ v := hw₀_mem.2
  set w₀ := sInf S
  have hw₀_gt : v_min < w₀ := by
    refine hv_min_le.lt_of_ne' fun heq ↦ ?_
    have hz0 : z v_min ≤ M := heq ▸ hzw₀_le
    have h0 : M ≤ M + C₂ * (v_max - v_min) :=
      le_add_of_nonneg_right (mul_nonneg hC₂_nonneg (sub_nonneg.mpr hv))
    exact not_lt.mpr (hz0.trans h0) hγR
  have hw₀_le_max : w₀ ≤ v_max := hsInf_le.trans hv_mem.2
  have h_mvt : ∃ ξ ∈ Ioo v_min w₀, f₂ ξ (z ξ) = (z w₀ - z v_min) / (w₀ - v_min) := by
    refine exists_hasDerivAt_eq_slope z (fun w ↦ f₂ w (z w)) hw₀_gt
      (hz_cont.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hw₀_le_max)))
      fun w hw ↦ hasDerivAt_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const
        v_max ζ (hw.2.trans_le hw₀_le_max)
  obtain ⟨ξ, hξ, hslope⟩ := h_mvt
  have hξ_ge_min : v_min ≤ ξ := hξ.1.le
  have hξ_le_w₀ : ξ ≤ w₀ := hξ.2.le
  have hzξ_gt : M < z ξ := by
    by_contra! hle_ξ
    exact hξ.2.not_ge (csInf_le ⟨v_min, fun w hw ↦ hw.1.1⟩
      ⟨⟨hξ_ge_min, hξ_le_w₀.trans hsInf_le⟩, hle_ξ⟩)
  have hξ_mem : ξ ∈ Icc v_min v_max := ⟨hξ_ge_min, hξ_le_w₀.trans hw₀_le_max⟩
  have hf₂_ge : -C₂ ≤ f₂ ξ (z ξ) := by
    have hαξ : α ξ ≤ z ξ := (hM hξ_mem).trans hzξ_gt.le
    have h1 : -C₂ ≤ f₂ ξ (α ξ) := by
      have hle2 : -f₂ ξ (α ξ) ≤ C₂ := (le_max_left _ _).trans (hC2 hξ_mem)
      linarith
    exact h1.trans (hBab.2 ξ (α ξ) (z ξ) hαξ)
  have hdiff : z v_min - z w₀ ≤ C₂ * (v_max - v_min) := by
    have hpos : 0 < w₀ - v_min := sub_pos.mpr hw₀_gt
    rw [eq_div_iff hpos.ne'] at hslope
    have hle1 : -C₂ * (w₀ - v_min) ≤ z w₀ - z v_min := by
      rw [← hslope]
      exact mul_le_mul_of_nonneg_right hf₂_ge hpos.le
    calc
      z v_min - z w₀ ≤ C₂ * (w₀ - v_min) := by linarith
      _ ≤ C₂ * (v_max - v_min) := mul_le_mul_of_nonneg_left
          (sub_le_sub_right hw₀_le_max v_min) hC₂_nonneg
  have hbd : z v_min ≤ M + C₂ * (v_max - v_min) := by linarith only [hzw₀_le, hdiff]
  exact not_lt.mpr hbd hγR

private lemma upBranch_lt_of_end_lt {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) {α : ℝ → ℝ} (hα : Continuous α)
    {v_min v_max : ℝ} (hv : v_min ≤ v_max) :
    ∃ r₁ : ℝ, ∀ γ v : ℝ, v ∈ Icc v_min v_max →
      duhemUpBranch f₁ f₂ v_min γ v_max < r₁ → duhemUpBranch f₁ f₂ v_min γ v < α v := by
  have hLip := hBab.isDuhemOneSidedLipschitz
  obtain ⟨vm, _, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hv) hα.continuousOn
  set m := α vm
  have hf₁α_cont : ContinuousOn (fun v ↦ max (-f₁ v (α v)) 0) (Icc v_min v_max) :=
    ((hf₁.comp (continuous_id.prodMk hα)).neg.max continuous_const).continuousOn
  obtain ⟨vC1, _, hC1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv) hf₁α_cont
  set C₁ := max (-f₁ vC1 (α vC1)) 0
  have hC₁_nonneg : 0 ≤ C₁ := le_max_right _ _
  refine ⟨m - C₁ * (v_max - v_min), fun γ v hv_mem hζr ↦ ?_⟩
  by_contra! hle
  set y : ℝ → ℝ := duhemUpBranch f₁ f₂ v_min γ
  have hy_cont : ContinuousOn y (Ici v_min) :=
    continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const v_min γ
  let S : Set ℝ := {w ∈ Icc v v_max | m ≤ y w}
  have hvS : v ∈ S := ⟨⟨le_rfl, hv_mem.2⟩, (hm hv_mem).trans hle⟩
  have hS_eq : S = Icc v v_max ∩ (Ici v_min ∩ y ⁻¹' Ici m) := by
    ext w
    simp only [S, mem_inter_iff, mem_Icc, mem_Ici, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨⟨hvw, hwv⟩, hyw⟩ ↦ ⟨⟨hvw, hwv⟩, hv_mem.1.trans hvw, hyw⟩,
      fun ⟨hmem, _, hyw⟩ ↦ ⟨hmem, hyw⟩⟩
  have hS_closed : IsClosed S :=
    hS_eq ▸ isClosed_Icc.inter (hy_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici)
  obtain ⟨hw₀_mem, hyw₀_ge⟩ := hS_closed.csSup_mem ⟨v, hvS⟩ ⟨v_max, fun w hw ↦ hw.1.2⟩
  have hv_le : v ≤ sSup S := hw₀_mem.1
  have hsSup_le : sSup S ≤ v_max := hw₀_mem.2
  set w₀ := sSup S
  have hw₀_lt : w₀ < v_max := by
    refine hsSup_le.lt_of_ne fun heq ↦ ?_
    have hy_end : m ≤ y v_max := heq ▸ hyw₀_ge
    have h0 : m - C₁ * (v_max - v_min) ≤ m :=
      sub_le_self m (mul_nonneg hC₁_nonneg (sub_nonneg.mpr hv))
    exact not_lt.mpr (h0.trans hy_end) hζr
  have hw₀_ge_min : v_min ≤ w₀ := hv_mem.1.trans hv_le
  have h_mvt : ∃ ξ ∈ Ioo w₀ v_max, f₁ ξ (y ξ) = (y v_max - y w₀) / (v_max - w₀) := by
    refine exists_hasDerivAt_eq_slope y (fun w ↦ f₁ w (y w)) hw₀_lt
      (hy_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hw₀_ge_min)))
      fun w hw ↦ hasDerivAt_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const
        v_min γ (hw₀_ge_min.trans_lt hw.1)
  obtain ⟨ξ, hξ, hslope⟩ := h_mvt
  have hξ_ge_w₀ : w₀ ≤ ξ := hξ.1.le
  have hξ_le_max : ξ ≤ v_max := hξ.2.le
  have hyξ_lt : y ξ < m := by
    by_contra! hge_ξ
    exact hξ.1.not_ge (le_csSup ⟨v_max, fun w hw ↦ hw.1.2⟩
      ⟨⟨hv_le.trans hξ_ge_w₀, hξ_le_max⟩, hge_ξ⟩)
  have hξ_mem : ξ ∈ Icc v_min v_max := ⟨hw₀_ge_min.trans hξ_ge_w₀, hξ_le_max⟩
  have hf₁_ge : -C₁ ≤ f₁ ξ (y ξ) := by
    have hαξ : y ξ ≤ α ξ := hyξ_lt.le.trans (hm hξ_mem)
    have h1 : -C₁ ≤ f₁ ξ (α ξ) := by
      have hle2 : -f₁ ξ (α ξ) ≤ C₁ := (le_max_left _ _).trans (hC1 hξ_mem)
      linarith
    exact h1.trans (hBab.1 ξ (y ξ) (α ξ) hαξ)
  have hdiff : y w₀ - y v_max ≤ C₁ * (v_max - v_min) := by
    have hpos : 0 < v_max - w₀ := sub_pos.mpr hw₀_lt
    rw [eq_div_iff hpos.ne'] at hslope
    have hle1 : -C₁ * (v_max - w₀) ≤ y v_max - y w₀ := by
      rw [← hslope]
      exact mul_le_mul_of_nonneg_right hf₁_ge hpos.le
    calc
      y w₀ - y v_max ≤ C₁ * (v_max - w₀) := by linarith
      _ ≤ C₁ * (v_max - v_min) := mul_le_mul_of_nonneg_left
          (sub_le_sub_left hw₀_ge_min v_max) hC₁_nonneg
  have hbd : m - C₁ * (v_max - v_min) ≤ y v_max := by linarith only [hyw₀_ge, hdiff]
  exact not_lt.mpr hbd hζr

private lemma downBranch_lt_of_end_lt {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) {α : ℝ → ℝ} (hα : Continuous α)
    {v_min v_max : ℝ} (hv : v_min ≤ v_max) :
    ∃ r₂ : ℝ, ∀ ζ v : ℝ, v ∈ Icc v_min v_max →
      duhemDownBranch f₁ f₂ v_max ζ v_min < r₂ → duhemDownBranch f₁ f₂ v_max ζ v < α v := by
  have hLip := hBab.isDuhemOneSidedLipschitz
  obtain ⟨vm, _, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hv) hα.continuousOn
  set m := α vm
  have hf₂α_cont : ContinuousOn (fun v ↦ max (f₂ v (α v)) 0) (Icc v_min v_max) :=
    ((hf₂.comp (continuous_id.prodMk hα)).max continuous_const).continuousOn
  obtain ⟨vC2, _, hC2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv) hf₂α_cont
  set C₂ := max (f₂ vC2 (α vC2)) 0
  have hC₂_nonneg : 0 ≤ C₂ := le_max_right _ _
  refine ⟨m - C₂ * (v_max - v_min), fun ζ v hv_mem hγr ↦ ?_⟩
  by_contra! hle
  set z : ℝ → ℝ := duhemDownBranch f₁ f₂ v_max ζ
  have hz_cont : ContinuousOn z (Iic v_max) :=
    continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const v_max ζ
  let S : Set ℝ := {w ∈ Icc v_min v | m ≤ z w}
  have hvS : v ∈ S := ⟨⟨hv_mem.1, le_rfl⟩, (hm hv_mem).trans hle⟩
  have hS_eq : S = Icc v_min v ∩ (Iic v_max ∩ z ⁻¹' Ici m) := by
    ext w
    simp only [S, mem_inter_iff, mem_Icc, mem_Iic, mem_preimage, mem_Ici, mem_ofPred_eq]
    exact ⟨fun ⟨⟨hvw, hwv⟩, hzw⟩ ↦ ⟨⟨hvw, hwv⟩, hwv.trans hv_mem.2, hzw⟩,
      fun ⟨hmem, _, hzw⟩ ↦ ⟨hmem, hzw⟩⟩
  have hS_closed : IsClosed S :=
    hS_eq ▸ isClosed_Icc.inter (hz_cont.preimage_isClosed_of_isClosed isClosed_Iic isClosed_Ici)
  obtain ⟨hw₀_mem, hzw₀_ge⟩ := hS_closed.csInf_mem ⟨v, hvS⟩ ⟨v_min, fun w hw ↦ hw.1.1⟩
  have hv_min_le : v_min ≤ sInf S := hw₀_mem.1
  have hsInf_le : sInf S ≤ v := hw₀_mem.2
  set w₀ := sInf S
  have hw₀_gt : v_min < w₀ := by
    refine hv_min_le.lt_of_ne' fun heq ↦ ?_
    have hz0 : m ≤ z v_min := heq ▸ hzw₀_ge
    have h0 : m - C₂ * (v_max - v_min) ≤ m :=
      sub_le_self m (mul_nonneg hC₂_nonneg (sub_nonneg.mpr hv))
    exact not_lt.mpr (h0.trans hz0) hγr
  have hw₀_le_max : w₀ ≤ v_max := hsInf_le.trans hv_mem.2
  have h_mvt : ∃ ξ ∈ Ioo v_min w₀, f₂ ξ (z ξ) = (z w₀ - z v_min) / (w₀ - v_min) := by
    refine exists_hasDerivAt_eq_slope z (fun w ↦ f₂ w (z w)) hw₀_gt
      (hz_cont.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hw₀_le_max)))
      fun w hw ↦ hasDerivAt_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const
        v_max ζ (hw.2.trans_le hw₀_le_max)
  obtain ⟨ξ, hξ, hslope⟩ := h_mvt
  have hξ_ge_min : v_min ≤ ξ := hξ.1.le
  have hξ_le_w₀ : ξ ≤ w₀ := hξ.2.le
  have hzξ_lt : z ξ < m := by
    by_contra! hge_ξ
    exact hξ.2.not_ge (csInf_le ⟨v_min, fun w hw ↦ hw.1.1⟩
      ⟨⟨hξ_ge_min, hξ_le_w₀.trans hsInf_le⟩, hge_ξ⟩)
  have hξ_mem : ξ ∈ Icc v_min v_max := ⟨hξ_ge_min, hξ_le_w₀.trans hw₀_le_max⟩
  have hf₂_le : f₂ ξ (z ξ) ≤ C₂ := by
    have hαξ : z ξ ≤ α ξ := hzξ_lt.le.trans (hm hξ_mem)
    exact (hBab.2 ξ (z ξ) (α ξ) hαξ).trans ((le_max_left _ _).trans (hC2 hξ_mem))
  have hdiff : z w₀ - z v_min ≤ C₂ * (v_max - v_min) := by
    have hpos : 0 < w₀ - v_min := sub_pos.mpr hw₀_gt
    rw [eq_div_iff hpos.ne'] at hslope
    calc
      z w₀ - z v_min = f₂ ξ (z ξ) * (w₀ - v_min) := hslope.symm
      _ ≤ C₂ * (w₀ - v_min) := mul_le_mul_of_nonneg_right hf₂_le hpos.le
      _ ≤ C₂ * (v_max - v_min) := mul_le_mul_of_nonneg_left
          (sub_le_sub_right hw₀_le_max v_min) hC₂_nonneg
  have hbd : m - C₂ * (v_max - v_min) ≤ z v_min := by linarith only [hzw₀_ge, hdiff]
  exact not_lt.mpr hbd hγr

private lemma babuska_increasing_poincare_bddAbove {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) {α : ℝ → ℝ} (hα : IsAnhysteresisFunction f₁ f₂ α)
    {v_min v_max : ℝ} (hv : v_min ≤ v_max) (γ₀ : ℝ)
    (h01 : γ₀ ≤ poincareGamma f₁ f₂ v_min v_max γ₀ 1) :
    BddAbove (range (poincareGamma f₁ f₂ v_min v_max γ₀)) := by
  have hLip := hBab.isDuhemOneSidedLipschitz
  set γ := poincareGamma f₁ f₂ v_min v_max γ₀
  set ζ := poincareZeta f₁ f₂ v_min v_max γ₀
  have hmono := poincare_mono_of_le hf₁ hf₂ hLip continuous_const continuous_const hv h01
  by_contra hnot_bdd
  obtain ⟨R₁, hR₁⟩ := upBranch_gt_of_end_gt hf₁ hf₂ hBab hα.1 hv
  obtain ⟨R₂, hR₂⟩ := downBranch_gt_of_end_gt hf₁ hf₂ hBab hα.1 hv
  have hbdd_ζ : ¬ BddAbove (range ζ) := by
    intro ⟨B, hB⟩
    have hB' : ∀ n : ℕ, γ (n + 1) ≤ duhemDownBranch f₁ f₂ v_max B v_min := fun n ↦
      duhemDownBranch_mono_initial hf₁ hf₂ hLip continuous_const continuous_const hv
        (hB ⟨n, rfl⟩)
    refine hnot_bdd ⟨max (γ 0) (duhemDownBranch f₁ f₂ v_max B v_min), fun _ ⟨k, hk⟩ ↦ hk ▸ ?_⟩
    cases k with
    | zero => exact le_max_left _ _
    | succ k => exact (hB' k).trans (le_max_right _ _)
  obtain ⟨_, ⟨n₁, rfl⟩, hn₁⟩ := not_bddAbove_iff.mp hbdd_ζ R₁
  obtain ⟨_, ⟨n₂, rfl⟩, hn₂⟩ := not_bddAbove_iff.mp hnot_bdd R₂
  set n := max n₁ n₂
  have hγ_mono : Monotone γ := monotone_nat_of_le_succ fun k ↦ (hmono k).1
  have hζ_mono : Monotone ζ := monotone_nat_of_le_succ fun k ↦ (hmono k).2
  have hζn_gt : R₁ < ζ n := hn₁.trans_le (hζ_mono (le_max_left n₁ n₂))
  have hγn1_gt : R₂ < γ (n + 1) :=
    hn₂.trans_le (hγ_mono ((le_max_right n₁ n₂).trans (Nat.le_succ n)))
  have hζ_def : ζ n = duhemUpBranch f₁ f₂ v_min (γ n) v_max :=
    poincareZeta_eq f₁ f₂ v_min v_max γ₀ n
  have hγ_def : γ (n + 1) = duhemDownBranch f₁ f₂ v_max (ζ n) v_min := rfl
  have hint_nonpos : ∫ v in v_min..v_max,
      (f₁ v (duhemUpBranch f₁ f₂ v_min (γ n) v) -
        f₂ v (duhemDownBranch f₁ f₂ v_max (ζ n) v)) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hv fun v hv_mem ↦ neg_nonneg.mpr ?_
    have hup_gt := hR₁ (γ n) v hv_mem (hζ_def ▸ hζn_gt)
    have hdown_gt := hR₂ (ζ n) v hv_mem (hγ_def ▸ hγn1_gt)
    have h1 : f₁ v (duhemUpBranch f₁ f₂ v_min (γ n) v) ≤ f₁ v (α v) :=
      hBab.1 v (α v) _ hup_gt.le
    have h2 : f₂ v (α v) ≤ f₂ v (duhemDownBranch f₁ f₂ v_max (ζ n) v) :=
      hBab.2 v (α v) _ hdown_gt.le
    linarith [hα.2 v]
  have hinc_eq := poincareMap_sub_eq_integral hf₁ hf₂ hLip continuous_const continuous_const
    hv (γ n)
  rw [← poincareGamma_succ_eq_poincareMap, ← hζ_def] at hinc_eq
  have hγ_succ_le : γ (n + 1) ≤ γ n := by linarith [hinc_eq, hint_nonpos]
  have heq_step : γ n = γ (n + 1) := le_antisymm (hmono n).1 hγ_succ_le
  have hstab := poincare_eq_of_eq_step f₁ f₂ heq_step
  have hbdd_all : ∀ k : ℕ, γ k ≤ γ n := fun k ↦ by
    rcases le_total k n with hkn | hnk
    · exact hγ_mono hkn
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnk
      exact (hstab m).1.le
  exact hnot_bdd ⟨γ n, fun _ ⟨k, hk⟩ ↦ hk ▸ hbdd_all k⟩

private lemma babuska_decreasing_poincare_bddBelow {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) {α : ℝ → ℝ} (hα : IsAnhysteresisFunction f₁ f₂ α)
    {v_min v_max : ℝ} (hv : v_min ≤ v_max) (γ₀ : ℝ)
    (h10 : poincareGamma f₁ f₂ v_min v_max γ₀ 1 ≤ γ₀) :
    BddBelow (range (poincareGamma f₁ f₂ v_min v_max γ₀)) := by
  have hLip := hBab.isDuhemOneSidedLipschitz
  set γ := poincareGamma f₁ f₂ v_min v_max γ₀
  set ζ := poincareZeta f₁ f₂ v_min v_max γ₀
  have hanti := poincare_anti_of_le hf₁ hf₂ hLip continuous_const continuous_const hv h10
  by_contra hnot_bdd
  obtain ⟨r₁, hr₁⟩ := upBranch_lt_of_end_lt hf₁ hf₂ hBab hα.1 hv
  obtain ⟨r₂, hr₂⟩ := downBranch_lt_of_end_lt hf₁ hf₂ hBab hα.1 hv
  have hbdd_ζ : ¬ BddBelow (range ζ) := by
    intro ⟨B, hB⟩
    have hB' : ∀ n : ℕ, duhemDownBranch f₁ f₂ v_max B v_min ≤ γ (n + 1) := fun n ↦
      duhemDownBranch_mono_initial hf₁ hf₂ hLip continuous_const continuous_const hv
        (hB ⟨n, rfl⟩)
    refine hnot_bdd ⟨min (γ 0) (duhemDownBranch f₁ f₂ v_max B v_min), fun _ ⟨k, hk⟩ ↦ hk ▸ ?_⟩
    cases k with
    | zero => exact min_le_left _ _
    | succ k => exact (min_le_right _ _).trans (hB' k)
  obtain ⟨_, ⟨n₁, rfl⟩, hn₁⟩ := not_bddBelow_iff.mp hbdd_ζ r₁
  obtain ⟨_, ⟨n₂, rfl⟩, hn₂⟩ := not_bddBelow_iff.mp hnot_bdd r₂
  set n := max n₁ n₂
  have hγ_anti : Antitone γ := antitone_nat_of_succ_le fun k ↦ (hanti k).1
  have hζ_anti : Antitone ζ := antitone_nat_of_succ_le fun k ↦ (hanti k).2
  have hζn_lt : ζ n < r₁ := (hζ_anti (le_max_left n₁ n₂)).trans_lt hn₁
  have hγn1_lt : γ (n + 1) < r₂ :=
    (hγ_anti ((le_max_right n₁ n₂).trans (Nat.le_succ n))).trans_lt hn₂
  have hζ_def : ζ n = duhemUpBranch f₁ f₂ v_min (γ n) v_max :=
    poincareZeta_eq f₁ f₂ v_min v_max γ₀ n
  have hγ_def : γ (n + 1) = duhemDownBranch f₁ f₂ v_max (ζ n) v_min := rfl
  have hint_nonneg : 0 ≤ ∫ v in v_min..v_max,
      (f₁ v (duhemUpBranch f₁ f₂ v_min (γ n) v) -
        f₂ v (duhemDownBranch f₁ f₂ v_max (ζ n) v)) := by
    refine intervalIntegral.integral_nonneg hv fun v hv_mem ↦ ?_
    have hup_lt := hr₁ (γ n) v hv_mem (hζ_def ▸ hζn_lt)
    have hdown_lt := hr₂ (ζ n) v hv_mem (hγ_def ▸ hγn1_lt)
    have h1 : f₁ v (α v) ≤ f₁ v (duhemUpBranch f₁ f₂ v_min (γ n) v) :=
      hBab.1 v _ (α v) hup_lt.le
    have h2 : f₂ v (duhemDownBranch f₁ f₂ v_max (ζ n) v) ≤ f₂ v (α v) :=
      hBab.2 v _ (α v) hdown_lt.le
    linarith [hα.2 v]
  have hinc_eq := poincareMap_sub_eq_integral hf₁ hf₂ hLip continuous_const continuous_const
    hv (γ n)
  rw [← poincareGamma_succ_eq_poincareMap, ← hζ_def] at hinc_eq
  have hγ_le_succ : γ n ≤ γ (n + 1) := by linarith [hinc_eq, hint_nonneg]
  have heq_step : γ n = γ (n + 1) := le_antisymm hγ_le_succ (hanti n).1
  have hstab := poincare_eq_of_eq_step f₁ f₂ heq_step
  have hbdd_all : ∀ k : ℕ, γ n ≤ γ k := fun k ↦ by
    rcases le_total k n with hkn | hnk
    · exact hγ_anti hkn
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnk
      exact (hstab m).1.ge
  exact hnot_bdd ⟨γ n, fun _ ⟨k, hk⟩ ↦ hk ▸ hbdd_all k⟩

private lemma accommodation_of_tendsto {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂)
    {u : ℝ → ℝ} {T t₁ : ℝ} (hu : IsSimplePeriodicInput u T t₁) (γ₀ γ_star : ℝ)
    (htend_γ : Tendsto (poincareGamma f₁ f₂ (u 0) (u t₁) γ₀) atTop (𝓝 γ_star)) :
    Tendsto (poincareZeta f₁ f₂ (u 0) (u t₁) γ₀) atTop
        (𝓝 (duhemUpBranch f₁ f₂ (u 0) γ_star (u t₁))) ∧
      poincareMap f₁ f₂ (u 0) (u t₁) γ_star = γ_star ∧
      (∀ t : ℝ, 0 ≤ t → duhemOp f₁ f₂ u γ_star (t + T) = duhemOp f₁ f₂ u γ_star t) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
        |duhemOp f₁ f₂ u γ₀ (t + (n : ℝ) * T) - duhemOp f₁ f₂ u γ_star t| ≤ ε := by
  have hLip := hBab.isDuhemOneSidedLipschitz
  have hv : u 0 ≤ u t₁ := hu.2.2.2.2.2.2.1.le
  have hT_nonneg : 0 ≤ T := (hu.2.1.trans hu.2.2.1).le
  set γ := poincareGamma f₁ f₂ (u 0) (u t₁) γ₀
  have htend_ζ : Tendsto (poincareZeta f₁ f₂ (u 0) (u t₁) γ₀) atTop
      (𝓝 (duhemUpBranch f₁ f₂ (u 0) γ_star (u t₁))) := by
    have hζ_eq : poincareZeta f₁ f₂ (u 0) (u t₁) γ₀ =
        fun n ↦ duhemUpBranch f₁ f₂ (u 0) (γ n) (u t₁) :=
      funext (poincareZeta_eq f₁ f₂ (u 0) (u t₁) γ₀)
    rw [hζ_eq]
    exact (continuous_duhemUpBranch_initial hf₁ hf₂ hLip continuous_const continuous_const
      hv).continuousAt.tendsto.comp htend_γ
  have hfix : poincareMap f₁ f₂ (u 0) (u t₁) γ_star = γ_star := by
    have h1 := (continuous_poincareMap hf₁ hf₂ hLip continuous_const continuous_const
      hv).continuousAt.tendsto.comp htend_γ
    have h2 : Tendsto (fun n ↦ poincareMap f₁ f₂ (u 0) (u t₁) (γ n)) atTop (𝓝 γ_star) := by
      have hsucc : (fun n ↦ poincareMap f₁ f₂ (u 0) (u t₁) (γ n)) = fun n ↦ γ (n + 1) := by
        ext n; exact (poincareGamma_succ_eq_poincareMap f₁ f₂ (u 0) (u t₁) γ₀ n).symm
      rw [hsucc]
      exact (tendsto_add_atTop_iff_nat 1).mpr htend_γ
    exact tendsto_nhds_unique h1 h2
  have hper : ∀ t : ℝ, 0 ≤ t → duhemOp f₁ f₂ u γ_star (t + T) = duhemOp f₁ f₂ u γ_star t := by
    intro t ht
    have hc := (duhemOp_simplePeriodic_cycle hf₁ hf₂ hLip continuous_const continuous_const
      hu γ_star 1).2.2 t ht
    have h1_fix : poincareGamma f₁ f₂ (u 0) (u t₁) γ_star 1 = γ_star := by
      rw [poincareGamma_succ_eq_poincareMap, poincareGamma_zero, hfix]
    have hadd : (↑(1 : ℕ) : ℝ) * T + t = t + T := by simp only [Nat.cast_one, one_mul, add_comm]
    rw [h1_fix, hadd] at hc
    exact hc
  refine ⟨htend_ζ, hfix, hper, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_γ ε hε
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  have hc := (duhemOp_simplePeriodic_cycle hf₁ hf₂ hLip continuous_const continuous_const
    hu γ₀ n).2.2 t ht.1
  have hadd : t + (n : ℝ) * T = (n : ℝ) * T + t := add_comm t _
  rw [hadd, hc]
  have hstab := abs_duhemOp_sub_le hf₁ hf₂ hLip continuous_const continuous_const hu.1
    hT_nonneg le_rfl (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (γ n) γ_star t ht
  simp only [zero_mul, Real.exp_zero, mul_one] at hstab
  exact hstab.trans (hN n hn).le

/-- **Babuška accommodation theorem** (``):
for any Babuška-monotone pair `(f₁, f₂)` admitting an anhysteresis curve `α`, any simple
`T`-periodic input `u`, and any initial state `γ₀ ∈ ℝ`:
1. `poincareGamma f₁ f₂ (u 0) (u t₁) γ₀` converges to a fixed point `γ_*` of `poincareMap`.
2. `poincareZeta f₁ f₂ (u 0) (u t₁) γ₀` converges to `duhemUpBranch f₁ f₂ (u 0) γ_* (u t₁)`.
3. `y_* = duhemOp f₁ f₂ u γ_*` is `T`-periodic on `[0, ∞)`.
4. `duhemOp f₁ f₂ u γ₀ (t + n * T)` converges uniformly on `[0, T]` to `y_* t` as `n → ∞`. -/
theorem duhem_accommodation {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) {α : ℝ → ℝ} (hα : IsAnhysteresisFunction f₁ f₂ α)
    {u : ℝ → ℝ} {T t₁ : ℝ} (hu : IsSimplePeriodicInput u T t₁) (γ₀ : ℝ) :
    ∃ γ_star : ℝ,
      Tendsto (poincareGamma f₁ f₂ (u 0) (u t₁) γ₀) atTop (𝓝 γ_star) ∧
      Tendsto (poincareZeta f₁ f₂ (u 0) (u t₁) γ₀) atTop
        (𝓝 (duhemUpBranch f₁ f₂ (u 0) γ_star (u t₁))) ∧
      poincareMap f₁ f₂ (u 0) (u t₁) γ_star = γ_star ∧
      (∀ t : ℝ, 0 ≤ t → duhemOp f₁ f₂ u γ_star (t + T) = duhemOp f₁ f₂ u γ_star t) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
        |duhemOp f₁ f₂ u γ₀ (t + (n : ℝ) * T) - duhemOp f₁ f₂ u γ_star t| ≤ ε := by
  have hLip := hBab.isDuhemOneSidedLipschitz
  have hv : u 0 ≤ u t₁ := hu.2.2.2.2.2.2.1.le
  set γ := poincareGamma f₁ f₂ (u 0) (u t₁) γ₀
  rcases le_total γ₀ (γ 1) with h01 | h10
  · have hmono : Monotone γ := monotone_nat_of_le_succ fun k ↦
      (poincare_mono_of_le hf₁ hf₂ hLip continuous_const continuous_const hv h01 k).1
    have hbdd := babuska_increasing_poincare_bddAbove hf₁ hf₂ hBab hα hv γ₀ h01
    refine ⟨⨆ n, γ n, tendsto_atTop_ciSup hmono hbdd, ?_⟩
    exact accommodation_of_tendsto hf₁ hf₂ hBab hu γ₀ (⨆ n, γ n)
      (tendsto_atTop_ciSup hmono hbdd)
  · have hanti : Antitone γ := antitone_nat_of_succ_le fun k ↦
      (poincare_anti_of_le hf₁ hf₂ hLip continuous_const continuous_const hv h10 k).1
    have hbdd := babuska_decreasing_poincare_bddBelow hf₁ hf₂ hBab hα hv γ₀ h10
    refine ⟨⨅ n, γ n, tendsto_atTop_ciInf hanti hbdd, ?_⟩
    exact accommodation_of_tendsto hf₁ hf₂ hBab hu γ₀ (⨅ n, γ n)
      (tendsto_atTop_ciInf hanti hbdd)

/-- **Uniqueness of the accommodating periodic orbit** (``):
under strict Babuška vertical monotonicity (`IsBabuskaStrictMonotone`),
`poincareMap f₁ f₂ v_min v_max` admits at most one fixed point on `ℝ`. -/
theorem duhem_periodicOrbit_unique {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hStrict : IsBabuskaStrictMonotone f₁ f₂)
    {v_min v_max : ℝ} (hv : v_min < v_max)
    {γ₁ γ₂ : ℝ}
    (hfix₁ : poincareMap f₁ f₂ v_min v_max γ₁ = γ₁)
    (hfix₂ : poincareMap f₁ f₂ v_min v_max γ₂ = γ₂) :
    γ₁ = γ₂ := by
  by_contra! hne
  wlog hlt : γ₁ < γ₂ with hsym
  · exact hsym hf₁ hf₂ hStrict hv hfix₂ hfix₁ hne.symm
      (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hLip := hStrict.isBabuskaMonotone.isDuhemOneSidedLipschitz
  set ζ₁ := duhemUpBranch f₁ f₂ v_min γ₁ v_max
  set ζ₂ := duhemUpBranch f₁ f₂ v_min γ₂ v_max
  have hup_le : ∀ v ∈ Icc v_min v_max,
      duhemUpBranch f₁ f₂ v_min γ₁ v ≤ duhemUpBranch f₁ f₂ v_min γ₂ v := fun v hv_mem ↦
    duhemUpBranch_mono_initial hf₁ hf₂ hLip continuous_const continuous_const hv_mem.1 hlt.le
  have hdown_end_lt :
      duhemDownBranch f₁ f₂ v_max ζ₁ v_min < duhemDownBranch f₁ f₂ v_max ζ₂ v_min := by
    have h1 : duhemDownBranch f₁ f₂ v_max ζ₁ v_min = γ₁ := hfix₁
    have h2 : duhemDownBranch f₁ f₂ v_max ζ₂ v_min = γ₂ := hfix₂
    rwa [h1, h2]
  have hdown_lt : ∀ v ∈ Icc v_min v_max,
      duhemDownBranch f₁ f₂ v_max ζ₁ v < duhemDownBranch f₁ f₂ v_max ζ₂ v :=
    duhemDownBranch_lt_of_end_lt hf₁ hf₂ hLip continuous_const continuous_const hv.le
      hdown_end_lt
  let h : ℝ → ℝ := fun v ↦
    (f₁ v (duhemUpBranch f₁ f₂ v_min γ₁ v) - f₁ v (duhemUpBranch f₁ f₂ v_min γ₂ v)) +
      (f₂ v (duhemDownBranch f₁ f₂ v_max ζ₂ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ₁ v))
  have hc_h : ContinuousOn h (Icc v_min v_max) := by
    have hc1a : ContinuousOn (duhemUpBranch f₁ f₂ v_min γ₁) (Icc v_min v_max) :=
      (continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const v_min γ₁).mono
        Icc_subset_Ici_self
    have hc1b : ContinuousOn (duhemUpBranch f₁ f₂ v_min γ₂) (Icc v_min v_max) :=
      (continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const v_min γ₂).mono
        Icc_subset_Ici_self
    have hc2a : ContinuousOn (duhemDownBranch f₁ f₂ v_max ζ₂) (Icc v_min v_max) :=
      (continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const
        v_max ζ₂).mono Icc_subset_Iic_self
    have hc2b : ContinuousOn (duhemDownBranch f₁ f₂ v_max ζ₁) (Icc v_min v_max) :=
      (continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const
        v_max ζ₁).mono Icc_subset_Iic_self
    exact ((hf₁.comp_continuousOn (continuousOn_id.prodMk hc1a)).sub
      (hf₁.comp_continuousOn (continuousOn_id.prodMk hc1b))).add
      ((hf₂.comp_continuousOn (continuousOn_id.prodMk hc2a)).sub
        (hf₂.comp_continuousOn (continuousOn_id.prodMk hc2b)))
  have hpos_h : ∀ v ∈ Icc v_min v_max, 0 < h v := fun v hv_mem ↦ by
    have h1 : 0 ≤ f₁ v (duhemUpBranch f₁ f₂ v_min γ₁ v) -
        f₁ v (duhemUpBranch f₁ f₂ v_min γ₂ v) :=
      sub_nonneg.mpr ((hStrict.1 v).antitone (hup_le v hv_mem))
    have h2 : 0 < f₂ v (duhemDownBranch f₁ f₂ v_max ζ₂ v) -
        f₂ v (duhemDownBranch f₁ f₂ v_max ζ₁ v) :=
      sub_pos.mpr (hStrict.2 v (hdown_lt v hv_mem))
    exact add_pos_of_nonneg_of_pos h1 h2
  have hint_pos : 0 < ∫ v in v_min..v_max, h v :=
    intervalIntegral.integral_pos hv hc_h
      (fun v hv_mem ↦ (hpos_h v (Ioc_subset_Icc_self hv_mem)).le)
      ⟨v_min, left_mem_Icc.mpr hv.le, hpos_h v_min (left_mem_Icc.mpr hv.le)⟩
  have hinc₁ :=
    poincareMap_sub_eq_integral hf₁ hf₂ hLip continuous_const continuous_const hv.le γ₁
  have hinc₂ :=
    poincareMap_sub_eq_integral hf₁ hf₂ hLip continuous_const continuous_const hv.le γ₂
  rw [hfix₁, sub_self] at hinc₁
  rw [hfix₂, sub_self] at hinc₂
  have heq_int : ∫ v in v_min..v_max, h v =
      (∫ v in v_min..v_max,
        (f₁ v (duhemUpBranch f₁ f₂ v_min γ₁ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ₁ v))) -
      (∫ v in v_min..v_max,
        (f₁ v (duhemUpBranch f₁ f₂ v_min γ₂ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ₂ v))) := by
    have hi1 : IntervalIntegrable (fun v ↦
        f₁ v (duhemUpBranch f₁ f₂ v_min γ₁ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ₁ v))
        volume v_min v_max := by
      refine ContinuousOn.intervalIntegrable_of_Icc hv.le ?_
      exact (hf₁.comp_continuousOn (continuousOn_id.prodMk
        ((continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const
          v_min γ₁).mono Icc_subset_Ici_self))).sub
        (hf₂.comp_continuousOn (continuousOn_id.prodMk
          ((continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const
            v_max ζ₁).mono Icc_subset_Iic_self)))
    have hi2 : IntervalIntegrable (fun v ↦
        f₁ v (duhemUpBranch f₁ f₂ v_min γ₂ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ₂ v))
        volume v_min v_max := by
      refine ContinuousOn.intervalIntegrable_of_Icc hv.le ?_
      exact (hf₁.comp_continuousOn (continuousOn_id.prodMk
        ((continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const
          v_min γ₂).mono Icc_subset_Ici_self))).sub
        (hf₂.comp_continuousOn (continuousOn_id.prodMk
          ((continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const
            v_max ζ₂).mono Icc_subset_Iic_self)))
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun v _ ↦ by simp only [h]; ring
  linarith [hint_pos, heq_int, hinc₁, hinc₂]

end BabuskaAccommodation

section BabuskaDivergence

/-- Strict monotonicity of `γ ↦ poincareMap f₁ f₂ v_min v_max γ - γ` under `IsBabuskaDivergent`
and forward one-sided Lipschitz regularity. -/
theorem poincareMap_sub_strictMono {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hDiv : IsBabuskaDivergent f₁ f₂) {v_min v_max : ℝ} (hv : v_min < v_max) :
    StrictMono (fun γ : ℝ ↦ poincareMap f₁ f₂ v_min v_max γ - γ) := by
  intro γₐ γ_b hγ
  set ζₐ := duhemUpBranch f₁ f₂ v_min γₐ v_max
  set ζ_b := duhemUpBranch f₁ f₂ v_min γ_b v_max
  have hup_le : ∀ v ∈ Icc v_min v_max,
      duhemUpBranch f₁ f₂ v_min γₐ v ≤ duhemUpBranch f₁ f₂ v_min γ_b v := fun v hv_mem ↦
    duhemUpBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv_mem.1 hγ.le
  have hζ_le : ζₐ ≤ ζ_b := hup_le v_max ⟨hv.le, le_rfl⟩
  have hdown_le : ∀ v ∈ Icc v_min v_max,
      duhemDownBranch f₁ f₂ v_max ζₐ v ≤ duhemDownBranch f₁ f₂ v_max ζ_b v := fun v hv_mem ↦
    duhemDownBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv_mem.2 hζ_le
  have hinca := poincareMap_sub_eq_integral hf₁ hf₂ hLip hμ₁ hμ₂ hv.le γₐ
  have hincb := poincareMap_sub_eq_integral hf₁ hf₂ hLip hμ₁ hμ₂ hv.le γ_b
  have hia : IntervalIntegrable (fun v ↦
      f₁ v (duhemUpBranch f₁ f₂ v_min γₐ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζₐ v))
      volume v_min v_max := by
    refine ContinuousOn.intervalIntegrable_of_Icc hv.le ?_
    exact (hf₁.comp_continuousOn (continuousOn_id.prodMk
      ((continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_min γₐ).mono
        Icc_subset_Ici_self))).sub
      (hf₂.comp_continuousOn (continuousOn_id.prodMk
        ((continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_max ζₐ).mono
          Icc_subset_Iic_self)))
  have hib : IntervalIntegrable (fun v ↦
      f₁ v (duhemUpBranch f₁ f₂ v_min γ_b v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ_b v))
      volume v_min v_max := by
    refine ContinuousOn.intervalIntegrable_of_Icc hv.le ?_
    exact (hf₁.comp_continuousOn (continuousOn_id.prodMk
      ((continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_min γ_b).mono
        Icc_subset_Ici_self))).sub
      (hf₂.comp_continuousOn (continuousOn_id.prodMk
        ((continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_max ζ_b).mono
          Icc_subset_Iic_self)))
  have hinc_le : poincareMap f₁ f₂ v_min v_max γₐ - γₐ ≤
      poincareMap f₁ f₂ v_min v_max γ_b - γ_b := by
    rw [hinca, hincb]
    refine intervalIntegral.integral_mono_on hv.le hia hib fun v hv_mem ↦ ?_
    have h1 : f₁ v (duhemUpBranch f₁ f₂ v_min γₐ v) ≤ f₁ v (duhemUpBranch f₁ f₂ v_min γ_b v) :=
      (hDiv.1 v).monotone (hup_le v hv_mem)
    have h2 : f₂ v (duhemDownBranch f₁ f₂ v_max ζ_b v) ≤
        f₂ v (duhemDownBranch f₁ f₂ v_max ζₐ v) :=
      (hDiv.2 v).antitone (hdown_le v hv_mem)
    linarith
  have hP_lt : duhemDownBranch f₁ f₂ v_max ζₐ v_min < duhemDownBranch f₁ f₂ v_max ζ_b v_min := by
    change poincareMap f₁ f₂ v_min v_max γₐ < poincareMap f₁ f₂ v_min v_max γ_b
    linarith
  have hdown_lt : ∀ v ∈ Icc v_min v_max,
      duhemDownBranch f₁ f₂ v_max ζₐ v < duhemDownBranch f₁ f₂ v_max ζ_b v :=
    duhemDownBranch_lt_of_end_lt hf₁ hf₂ hLip hμ₁ hμ₂ hv.le hP_lt
  let h : ℝ → ℝ := fun v ↦
    (f₁ v (duhemUpBranch f₁ f₂ v_min γ_b v) - f₁ v (duhemUpBranch f₁ f₂ v_min γₐ v)) +
      (f₂ v (duhemDownBranch f₁ f₂ v_max ζₐ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ_b v))
  have hc_h : ContinuousOn h (Icc v_min v_max) := by
    have hc1b : ContinuousOn (duhemUpBranch f₁ f₂ v_min γ_b) (Icc v_min v_max) :=
      (continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_min γ_b).mono Icc_subset_Ici_self
    have hc1a : ContinuousOn (duhemUpBranch f₁ f₂ v_min γₐ) (Icc v_min v_max) :=
      (continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_min γₐ).mono Icc_subset_Ici_self
    have hc2a : ContinuousOn (duhemDownBranch f₁ f₂ v_max ζₐ) (Icc v_min v_max) :=
      (continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_max ζₐ).mono Icc_subset_Iic_self
    have hc2b : ContinuousOn (duhemDownBranch f₁ f₂ v_max ζ_b) (Icc v_min v_max) :=
      (continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_max ζ_b).mono Icc_subset_Iic_self
    exact ((hf₁.comp_continuousOn (continuousOn_id.prodMk hc1b)).sub
      (hf₁.comp_continuousOn (continuousOn_id.prodMk hc1a))).add
      ((hf₂.comp_continuousOn (continuousOn_id.prodMk hc2a)).sub
        (hf₂.comp_continuousOn (continuousOn_id.prodMk hc2b)))
  have hpos_h : ∀ v ∈ Icc v_min v_max, 0 < h v := fun v hv_mem ↦
    add_pos_of_nonneg_of_pos
      (sub_nonneg.mpr ((hDiv.1 v).monotone (hup_le v hv_mem)))
      (sub_pos.mpr (hDiv.2 v (hdown_lt v hv_mem)))
  have hint_pos : 0 < ∫ v in v_min..v_max, h v :=
    intervalIntegral.integral_pos hv hc_h
      (fun v hv_mem ↦ (hpos_h v (Ioc_subset_Icc_self hv_mem)).le)
      ⟨v_min, left_mem_Icc.mpr hv.le, hpos_h v_min (left_mem_Icc.mpr hv.le)⟩
  have heq_int : ∫ v in v_min..v_max, h v =
      (∫ v in v_min..v_max,
        (f₁ v (duhemUpBranch f₁ f₂ v_min γ_b v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ_b v))) -
      (∫ v in v_min..v_max,
        (f₁ v (duhemUpBranch f₁ f₂ v_min γₐ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζₐ v))) := by
    rw [← intervalIntegral.integral_sub hib hia]
    exact intervalIntegral.integral_congr fun v _ ↦ by simp only [h]; ring
  dsimp only
  linarith

/-- Uniqueness of fixed points of `poincareMap f₁ f₂ v_min v_max` under `IsBabuskaDivergent`. -/
theorem poincareMap_fixedPoint_unique_of_divergent {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hDiv : IsBabuskaDivergent f₁ f₂) {v_min v_max : ℝ} (hv : v_min < v_max)
    {γ₁ γ₂ : ℝ}
    (hfix₁ : poincareMap f₁ f₂ v_min v_max γ₁ = γ₁)
    (hfix₂ : poincareMap f₁ f₂ v_min v_max γ₂ = γ₂) :
    γ₁ = γ₂ := by
  have hsm := poincareMap_sub_strictMono hf₁ hf₂ hLip hμ₁ hμ₂ hDiv hv
  exact hsm.injective (by simp only [hfix₁, hfix₂, sub_self])

/-- Positive divergence criterion (``): under `IsBabuskaDivergent`,
if `poincareMap f₁ f₂ v_min v_max γ₀ > γ₀`, then `poincareGamma ... n → +∞` and
`poincareZeta ... n → +∞`. -/
theorem duhem_divergence_pos {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hDiv : IsBabuskaDivergent f₁ f₂) {v_min v_max : ℝ} (hv : v_min < v_max)
    {γ₀ : ℝ} (hpos : 0 < poincareMap f₁ f₂ v_min v_max γ₀ - γ₀) :
    Tendsto (poincareGamma f₁ f₂ v_min v_max γ₀) atTop atTop ∧
      Tendsto (poincareZeta f₁ f₂ v_min v_max γ₀) atTop atTop := by
  set P := poincareMap f₁ f₂ v_min v_max
  set δ := P γ₀ - γ₀
  set γ := poincareGamma f₁ f₂ v_min v_max γ₀
  set ζ := poincareZeta f₁ f₂ v_min v_max γ₀
  have hsm := poincareMap_sub_strictMono hf₁ hf₂ hLip hμ₁ hμ₂ hDiv hv
  have hstep : ∀ n : ℕ, γ₀ + (n : ℝ) * δ ≤ γ n ∧ δ ≤ P (γ n) - γ n := by
    intro n
    induction n with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_mul, add_zero]
      exact ⟨le_rfl, le_rfl⟩
    | succ n ih =>
      have hsucc : γ (n + 1) = P (γ n) := poincareGamma_succ_eq_poincareMap f₁ f₂ v_min v_max γ₀ n
      have hge1 : γ₀ + ((n : ℝ) + 1) * δ ≤ γ (n + 1) := by linarith [ih.1, ih.2, hsucc]
      have hge0 : γ₀ ≤ γ (n + 1) := by
        have hn0 : (0 : ℝ) ≤ ((n : ℝ) + 1) * δ :=
          mul_nonneg (by positivity) hpos.le
        linarith
      refine ⟨by push_cast; exact hge1, ?_⟩
      simpa only [δ] using hsm.monotone hge0
  have htend_γ : Tendsto γ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - γ₀) / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' : (b - γ₀) / δ < n := hN.trans_le (Nat.cast_le.mpr hn)
    have hmul : b - γ₀ < (n : ℝ) * δ := (div_lt_iff₀ hpos).mp hn'
    linarith [(hstep n).1]
  refine ⟨htend_γ, ?_⟩
  have h01 : γ 0 ≤ γ 1 := by
    have h1 : γ 1 = P (γ 0) := poincareGamma_succ_eq_poincareMap f₁ f₂ v_min v_max γ₀ 0
    have h0 : γ 0 = γ₀ := poincareGamma_zero f₁ f₂ v_min v_max γ₀
    rw [h1, h0]
    linarith [(show 0 < P γ₀ - γ₀ from hpos)]
  have hζ_mono : Monotone ζ :=
    monotone_nat_of_le_succ fun k ↦ (poincare_mono_of_le hf₁ hf₂ hLip hμ₁ hμ₂ hv.le h01 k).2
  rw [tendsto_atTop_atTop]
  intro R
  rw [tendsto_atTop_atTop] at htend_γ
  obtain ⟨N, hN⟩ := htend_γ (duhemDownBranch f₁ f₂ v_max R v_min + 1)
  have hζN : R < ζ N := by
    by_contra! hle
    have hle_down : γ (N + 1) ≤ duhemDownBranch f₁ f₂ v_max R v_min :=
      duhemDownBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv.le hle
    linarith [hN (N + 1) (Nat.le_succ N), hle_down]
  exact ⟨N, fun n hn ↦ (hζN.trans_le (hζ_mono hn)).le⟩

/-- Negative divergence criterion (``): under `IsBabuskaDivergent`,
if `poincareMap f₁ f₂ v_min v_max γ₀ < γ₀`, then `poincareGamma ... n → -∞` and
`poincareZeta ... n → -∞`. -/
theorem duhem_divergence_neg {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hDiv : IsBabuskaDivergent f₁ f₂) {v_min v_max : ℝ} (hv : v_min < v_max)
    {γ₀ : ℝ} (hneg : poincareMap f₁ f₂ v_min v_max γ₀ - γ₀ < 0) :
    Tendsto (poincareGamma f₁ f₂ v_min v_max γ₀) atTop atBot ∧
      Tendsto (poincareZeta f₁ f₂ v_min v_max γ₀) atTop atBot := by
  set P := poincareMap f₁ f₂ v_min v_max
  set δ := γ₀ - P γ₀
  set γ := poincareGamma f₁ f₂ v_min v_max γ₀
  set ζ := poincareZeta f₁ f₂ v_min v_max γ₀
  have hδ_pos : 0 < δ := by linarith
  have hsm := poincareMap_sub_strictMono hf₁ hf₂ hLip hμ₁ hμ₂ hDiv hv
  have hstep : ∀ n : ℕ, γ n ≤ γ₀ - (n : ℝ) * δ ∧ δ ≤ γ n - P (γ n) := by
    intro n
    induction n with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_mul, sub_zero]
      exact ⟨le_rfl, le_rfl⟩
    | succ n ih =>
      have hsucc : γ (n + 1) = P (γ n) := poincareGamma_succ_eq_poincareMap f₁ f₂ v_min v_max γ₀ n
      have hle1 : γ (n + 1) ≤ γ₀ - ((n : ℝ) + 1) * δ := by linarith [ih.1, ih.2, hsucc]
      have hle0 : γ (n + 1) ≤ γ₀ := by
        have hn0 : (0 : ℝ) ≤ ((n : ℝ) + 1) * δ :=
          mul_nonneg (by positivity) hδ_pos.le
        linarith
      refine ⟨by push_cast; exact hle1, ?_⟩
      have hmono := hsm.monotone hle0
      linarith
  have htend_γ : Tendsto γ atTop atBot := by
    rw [tendsto_atTop_atBot]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((γ₀ - b) / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' : (γ₀ - b) / δ < n := hN.trans_le (Nat.cast_le.mpr hn)
    have hmul : γ₀ - b < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn'
    linarith [(hstep n).1]
  refine ⟨htend_γ, ?_⟩
  have h10 : γ 1 ≤ γ 0 := by
    have h1 : γ 1 = P (γ 0) := poincareGamma_succ_eq_poincareMap f₁ f₂ v_min v_max γ₀ 0
    have h0 : γ 0 = γ₀ := poincareGamma_zero f₁ f₂ v_min v_max γ₀
    rw [h1, h0]
    linarith [(show 0 < γ₀ - P γ₀ from hδ_pos)]
  have hζ_anti : Antitone ζ :=
    antitone_nat_of_succ_le fun k ↦ (poincare_anti_of_le hf₁ hf₂ hLip hμ₁ hμ₂ hv.le h10 k).2
  rw [tendsto_atTop_atBot]
  intro R
  rw [tendsto_atTop_atBot] at htend_γ
  obtain ⟨N, hN⟩ := htend_γ (duhemDownBranch f₁ f₂ v_max R v_min - 1)
  have hζN : ζ N < R := by
    by_contra! hge
    have hge_down : duhemDownBranch f₁ f₂ v_max R v_min ≤ γ (N + 1) :=
      duhemDownBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv.le hge
    linarith [hN (N + 1) (Nat.le_succ N), hge_down]
  exact ⟨N, fun n hn ↦ ((hζ_anti hn).trans_lt hζN).le⟩

end BabuskaDivergence

end Papers.arxiv_2107_10101
