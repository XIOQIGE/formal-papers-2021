module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Astamur Bagapsh, "The perturbation method for the skew-symmetric strongly elliptic systems of
PDEs", arXiv:2105.13063 (v1), https://arxiv.org/abs/2105.13063. Original paper copyright (c) 2021
Astamur Bagapsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2105_13063.PoissonSobolev

import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Perturbation Corollaries on the Unit Disk

This module establishes the full-exponent-range (`0 < p < (1 - α)⁻¹`, including the sub-Banach
range `0 < p < 1`) Sobolev regularity corollary for the unit-disk Poisson operator `diskPoissonOp`
corresponding to Lemma 1 (`Pois-Wp-lem`) of `arXiv:2105.13063v1`, all proved under standard Lean
axioms.

## Main declarations (`Papers.«arxiv-2105.13063»`)

* `memLp_grad_and_hasWeakFDerivOn_diskPoissonOp_of_holderOn`: full exponent range
  `0 < p < (1 - α)⁻¹` for Lemma 1 (`Pois-Wp-lem`), yielding `L^p(𝔻)` membership of
  `diskPoissonOp φ`, its real Fréchet derivative, and the gradients of its real and imaginary parts,
  weak Fréchet differentiability on `unitDisk`, and `TauCeti.W1p` representatives at `max p 1`.

## Source correspondence

`main.tex` (`arXiv:2105.13063v1`): Lemma `\label{Pois-Wp-lem}`
(line 270).
-/

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal Gradient Interval NNReal Real Topology

noncomputable section

public section

namespace Papers.arxiv_2105_13063

private lemma hasWeakFDerivOn_clm_comp_diskPoissonOp {H : ℝ≥0} {α : ℝ≥0} (hα0 : 0 < α)
    {φ : ℂ → ℂ} (hφ : HolderOnWith H α φ (Metric.sphere 0 1)) (L : ℂ →L[ℝ] ℝ)
    (hweak : TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (diskPoissonOp φ)
      (fderiv ℝ (diskPoissonOp φ))) :
    TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (fun z ↦ L (diskPoissonOp φ z))
      (fderiv ℝ (fun z ↦ L (diskPoissonOp φ z))) := by
  have hφ_cont : ContinuousOn φ (Metric.sphere 0 1) := hφ.continuousOn hα0
  have hφ_ci : CircleIntegrable φ 0 1 := by
    rw [← abs_one] at hφ_cont; exact hφ_cont.circleIntegrable'
  have hdiff : DifferentiableOn ℝ (diskPoissonOp φ) unitDisk :=
    ((contDiffOn_ball_diskPoissonOp hφ_ci).of_le (by simp)).differentiableOn one_ne_zero
  refine (hweak.clm_comp L).congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with z hz
  have hdz := (hdiff.differentiableAt (unitDisk.isOpen.mem_nhds hz)).hasFDerivAt
  exact (L.hasFDerivAt.comp z hdz).fderiv.symm

/-- **Lemma 1 (`Pois-Wp-lem`) for the full exponent range `0 < p < (1 - α)⁻¹`** (including
`0 < p < 1`): for `φ ∈ C^α(𝕋)` (`0 < α < 1`) and any `0 < p < (1 - α)⁻¹`, `diskPoissonOp φ`,
its real Fréchet derivative, and the gradients of its real and imaginary parts belong to
`L^p(𝔻)` and satisfy weak differentiability on `unitDisk`, and `(re, im)` belong to
`TauCeti.W1p` at exponent `max p 1 < (1 - α)⁻¹` (which equals `p` when `1 ≤ p`). -/
theorem memLp_grad_and_hasWeakFDerivOn_diskPoissonOp_of_holderOn {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) {H : ℝ≥0} {φ : ℂ → ℂ} (hφ : HolderOnWith H α φ (Metric.sphere 0 1))
    {p : ℝ} (hp0 : 0 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹) :
    MemLp (diskPoissonOp φ) (ENNReal.ofReal p) ((volume : Measure ℂ).restrict unitDisk) ∧
    MemLp (fderiv ℝ (diskPoissonOp φ)) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk) ∧
    MemLp (∇ (fun z ↦ (diskPoissonOp φ z).re)) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk) ∧
    MemLp (∇ (fun z ↦ (diskPoissonOp φ z).im)) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk) ∧
    TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (diskPoissonOp φ)
      (fderiv ℝ (diskPoissonOp φ)) ∧
    TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (fun z ↦ (diskPoissonOp φ z).re)
      (fderiv ℝ (fun z ↦ (diskPoissonOp φ z).re)) ∧
    TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (fun z ↦ (diskPoissonOp φ z).im)
      (fderiv ℝ (fun z ↦ (diskPoissonOp φ z).im)) ∧
    (let _ : Fact (1 ≤ ENNReal.ofReal (max p 1)) :=
      ⟨ENNReal.one_le_ofReal.mpr (le_max_right p 1)⟩
    ∃ u v : TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal (max p 1)),
      TauCeti.W1p.value u =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        (fun z ↦ (diskPoissonOp φ z).re) ∧
      TauCeti.W1p.gradient u =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        ∇ (fun z ↦ (diskPoissonOp φ z).re) ∧
      TauCeti.W1p.value v =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        (fun z ↦ (diskPoissonOp φ z).im) ∧
      TauCeti.W1p.gradient v =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        ∇ (fun z ↦ (diskPoissonOp φ z).im)) := by
  have h1α_pos : 0 < 1 - (α : ℝ) := sub_pos.mpr hα1
  have h1α_lt : 1 - (α : ℝ) < 1 := by have : (0 : ℝ) < α := hα0; linarith
  have hq_lt : max p 1 < (1 - (α : ℝ))⁻¹ := max_lt hp_lt ((one_lt_inv₀ h1α_pos).mpr h1α_lt)
  let _ : Fact (1 ≤ ENNReal.ofReal (max p 1)) := ⟨ENNReal.one_le_ofReal.mpr (le_max_right p 1)⟩
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict unitDisk) :=
    ⟨by rw [Measure.restrict_apply_univ, unitDisk_def]; exact measure_ball_lt_top⟩
  have hp_le_q : ENNReal.ofReal p ≤ ENNReal.ofReal (max p 1) :=
    ENNReal.ofReal_le_ofReal (le_max_left p 1)
  obtain ⟨⟨u, hu_val, hu_grad⟩, ⟨v, hv_val, hv_grad⟩, hweak⟩ :=
    exists_w1p_re_im_diskPoissonOp_of_holderOn hα0 hα1 hφ (p := max p 1) hq_lt
  have hgrad_re : MemLp (∇ (fun z ↦ (diskPoissonOp φ z).re)) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk) :=
    ((Lp.memLp (TauCeti.W1p.gradient u)).mono_exponent hp_le_q).ae_eq hu_grad
  have hgrad_im : MemLp (∇ (fun z ↦ (diskPoissonOp φ z).im)) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk) :=
    ((Lp.memLp (TauCeti.W1p.gradient v)).mono_exponent hp_le_q).ae_eq hv_grad
  exact ⟨memLp_diskPoissonOp_of_continuousOn (hφ.continuousOn hα0) (ENNReal.ofReal p),
    memLp_fderiv_diskPoissonOp_of_holderOn hα0 hα1 hφ hp0 hp_lt,
    hgrad_re, hgrad_im, hweak,
    hasWeakFDerivOn_clm_comp_diskPoissonOp hα0 hφ Complex.reCLM hweak,
    hasWeakFDerivOn_clm_comp_diskPoissonOp hα0 hφ Complex.imCLM hweak,
    ⟨u, v, hu_val, hu_grad, hv_val, hv_grad⟩⟩

end Papers.arxiv_2105_13063
end
