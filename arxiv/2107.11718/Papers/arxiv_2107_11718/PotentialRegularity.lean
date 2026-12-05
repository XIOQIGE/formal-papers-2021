module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2107_11718.ShellDisintegration

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Kernel Coercivity, Potential Regularity, and A Priori Minimizer Estimates

This module establishes regularity of the convolution potential
`potentialConv (interactionKernel α β) μ`, coercivity and moment bounds, the global
Euler–Lagrange condition, compact support, and the uniform support diameter bound by
`zeroRadius α β` for global minimizers (`Proposition 2.1`, `\label{exist}`).

## Main declarations

* Kernel coercivity, moment bounds, and convolution potential regularity:
  `Papers.«arxiv-2107.11718».norm_sub_rpow_le`, `Papers.«arxiv-2107.11718».norm_rpow_le_sub_add`,
  `Papers.«arxiv-2107.11718».integrable_norm_rpow_of_le`,
  `Papers.«arxiv-2107.11718».exists_pos_interactionKernel_ge_norm_rpow`,
  `Papers.«arxiv-2107.11718».monotoneOn_radialPotential_one`,
  `Papers.«arxiv-2107.11718».integrable_interactionKernel_sub`,
  `Papers.«arxiv-2107.11718».continuous_potentialConv_interactionKernel`,
  `Papers.«arxiv-2107.11718».tendsto_potentialConv_interactionKernel_cocompact`,
  `Papers.«arxiv-2107.11718».hasFDerivAt_interactionKernel_sub`,
  `Papers.«arxiv-2107.11718».hasFDerivAt_potentialConv_interactionKernel`,
  `Papers.«arxiv-2107.11718».differentiable_potentialConv_interactionKernel`,
  `Papers.«arxiv-2107.11718».fderiv_potentialConv_interactionKernel`,
  `Papers.«arxiv-2107.11718».fderiv_potentialConv_interactionKernel_apply`,
  `Papers.«arxiv-2107.11718».contDiff_potentialConv_interactionKernel`.
* Bilinear interaction pairing and normalized restriction helpers:
  `Papers.«arxiv-2107.11718».integrable_interactionKernel_prod_of_moments`,
  `Papers.«arxiv-2107.11718».pairIntegral`, `Papers.«arxiv-2107.11718».pairIntegral_def`,
  `Papers.«arxiv-2107.11718».pairIntegral_symm`,
  `Papers.«arxiv-2107.11718».pairIntegral_eq_integral_potentialConv`,
  `Papers.«arxiv-2107.11718».pairIntegral_le_of_interactionEnergy_le`,
  `Papers.«arxiv-2107.11718».pairIntegral_eq_of_add_smul`,
  `Papers.«arxiv-2107.11718».isProbabilityMeasure_normalizedRestrict`,
  `Papers.«arxiv-2107.11718».normalizedRestrict_compl`.
* Global minimizer a priori estimates, Euler–Lagrange, and diameter bound:
  `Papers.«arxiv-2107.11718».integrable_interactionKernel_prod_of_interactionEnergy_lt_top`,
  `Papers.«arxiv-2107.11718».integrable_norm_rpow_of_interactionEnergy_lt_top`,
  `Papers.«arxiv-2107.11718».interactionEnergy_lt_top_of_isGlobalMinimizer`,
  `Papers.«arxiv-2107.11718».IsGlobalMinimizer.integrable_norm_rpow`,
  `Papers.«arxiv-2107.11718».IsGlobalMinimizer.isMinOn_potentialConv`,
  `Papers.«arxiv-2107.11718».IsGlobalMinimizer.measure_isMinOn_potentialConv`,
  `Papers.«arxiv-2107.11718».IsGlobalMinimizer.hasCompactSupportMeasure`,
  `Papers.«arxiv-2107.11718».norm_sub_le_zeroRadius_of_isGlobalMinimizer_support`,
  `Papers.«arxiv-2107.11718».IsGlobalMinimizer.norm_sub_le_zeroRadius`,
  `Papers.«arxiv-2107.11718».IsGlobalMinimizer.norm_sub_lt_exp_inv`,
  `Papers.«arxiv-2107.11718».IsGlobalMinimizer.norm_le_zeroRadius_of_isCentered`.

## Source correspondence

* `main.tex`:
  - Proposition `\ref{exist}` and `\eqref{Euler-Lagrange}` (lines 570–583).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11718

/-! ### Section 1: Kernel coercivity, moment bounds, and potential regularity -/

section Regularity

/-- Triangle-type power bound `‖x - y‖ ^ γ ≤ 2 ^ γ * (‖x‖ ^ γ + ‖y‖ ^ γ)` for `0 ≤ γ`. -/
theorem norm_sub_rpow_le {E : Type*} [SeminormedAddCommGroup E] {γ : ℝ} (hγ : 0 ≤ γ) (x y : E) :
    ‖x - y‖ ^ γ ≤ (2 : ℝ) ^ γ * (‖x‖ ^ γ + ‖y‖ ^ γ) := by
  have hmax : ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ :=
    (norm_sub_le x y).trans (by linarith [le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖])
  refine (Real.rpow_le_rpow (norm_nonneg _) hmax hγ).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left (norm_nonneg _))]
  gcongr
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · rw [max_eq_right hxy]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [max_eq_left hyx]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)

/-- Reverse-triangle power bound `‖x‖ ^ γ ≤ 2 ^ γ * (‖x - y‖ ^ γ + ‖y‖ ^ γ)` for `0 ≤ γ`. -/
theorem norm_rpow_le_sub_add {E : Type*} [SeminormedAddCommGroup E] {γ : ℝ} (hγ : 0 ≤ γ)
    (x y : E) : ‖x‖ ^ γ ≤ (2 : ℝ) ^ γ * (‖x - y‖ ^ γ + ‖y‖ ^ γ) := by
  simpa only [sub_neg_eq_add, sub_add_cancel, norm_neg] using norm_sub_rpow_le hγ (x - y) (-y)

/-- Lower-order moment integrability from a higher-order moment on a finite measure space. -/
theorem integrable_norm_rpow_of_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {γ α : ℝ} (hγ : 0 ≤ γ) (hγα : γ ≤ α)
    (hint : Integrable (fun y : E ↦ ‖y‖ ^ α) μ) : Integrable (fun y : E ↦ ‖y‖ ^ γ) μ := by
  have hasm : AEStronglyMeasurable (fun y : E ↦ ‖y‖ ^ γ) μ := by
    rcases hγ.eq_or_lt with rfl | hγpos
    · simpa using aestronglyMeasurable_const (μ := μ)
    · have hαpos : 0 < α := hγpos.trans_le hγα
      have heq : (fun y : E ↦ ‖y‖ ^ γ) = fun y : E ↦ (‖y‖ ^ α) ^ (γ / α) := by
        ext y; rw [← Real.rpow_mul (norm_nonneg y), mul_div_cancel₀ _ hαpos.ne']
      rw [heq]
      exact (continuous_id.rpow_const fun _ ↦
        Or.inr (div_nonneg hγ hαpos.le)).comp_aestronglyMeasurable hint.aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hint).mono' hasm (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) γ), Pi.add_apply]
  rcases le_or_gt ‖y‖ 1 with hy1 | hy1
  · exact le_add_of_le_of_nonneg
      (Real.rpow_le_one (norm_nonneg y) hy1 hγ) (Real.rpow_nonneg (norm_nonneg y) α)
  · exact le_add_of_nonneg_of_le zero_le_one (Real.rpow_le_rpow_of_exponent_le hy1.le hγα)

/-- Coercive lower bound on `interactionKernel α β` for `0 < β < α`: there exists `C > 0`
such that `(1 / (2 * α)) * ‖x‖ ^ α - C ≤ interactionKernel α β x` for all `x`. -/
theorem exists_pos_interactionKernel_ge_norm_rpow {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      (1 / (2 * α)) * ‖x‖ ^ α - C ≤ interactionKernel α β x := by
  have hα : 0 < α := hβ.trans hβα
  let k : ℝ := (1 / 2 : ℝ) ^ (1 / (α - β))
  have hk_pos : 0 < k := Real.rpow_pos_of_pos (by norm_num) _
  have hk_sub : k ^ (α - β) = 1 / 2 := by
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (sub_pos.mpr hβα).ne', Real.rpow_one]
  have hk_alpha : k ^ α = (1 / 2 : ℝ) * k ^ β := by
    rw [show α = (α - β) + β by ring, Real.rpow_add hk_pos, hk_sub]
  have hkβ_pos : 0 < k ^ β := Real.rpow_pos_of_pos hk_pos β
  refine ⟨(1 / β - 1 / α) / k ^ β,
    div_pos (by rw [sub_pos]; exact one_div_lt_one_div_of_lt hβ hβα) hkβ_pos, fun x ↦ ?_⟩
  have hge := radialPotential_ge hβ hβα (mul_nonneg hk_pos.le (norm_nonneg x))
  rw [radialPotential_apply, Real.mul_rpow hk_pos.le (norm_nonneg x),
    Real.mul_rpow hk_pos.le (norm_nonneg x), hk_alpha] at hge
  have hdiv := div_le_div_of_nonneg_right hge hkβ_pos.le
  have hlhs : (1 / α - 1 / β) / k ^ β = -((1 / β - 1 / α) / k ^ β) := by ring
  have hrhs : ((1 / 2 * k ^ β * ‖x‖ ^ α) / α - k ^ β * ‖x‖ ^ β / β) / k ^ β =
      (1 / (2 * α)) * ‖x‖ ^ α - ‖x‖ ^ β / β := by field_simp
  rw [hlhs, hrhs] at hdiv
  have hsplit : ‖x‖ ^ α / α = (1 / (2 * α)) * ‖x‖ ^ α + (1 / (2 * α)) * ‖x‖ ^ α := by ring
  rw [interactionKernel_apply, powerKernel_apply, powerKernel_apply, hsplit]
  linarith

/-- The radial profile `radialPotential α β` is monotone on `[1, ∞)` for `0 < β < α`. -/
theorem monotoneOn_radialPotential_one {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    MonotoneOn (radialPotential α β) (Ici 1) := by
  have hα : 0 < α := hβ.trans hβα
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
    (f' := fun r ↦ r ^ (α - 1) - r ^ (β - 1)) ?_ ?_ ?_
  · rw [radialPotential_def]
    intro r hr
    have hne : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
    exact ((Real.continuousAt_rpow_const r α (Or.inl hne)).div_const α |>.sub
      ((Real.continuousAt_rpow_const r β (Or.inl hne)).div_const β)).continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    have hrpos : 0 < r := zero_lt_one.trans hr
    have h1 := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hrpos.ne')).div_const α).sub
      ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hrpos.ne')).div_const β)
    have hder : (α * r ^ (α - 1) / α - β * r ^ (β - 1) / β) = r ^ (α - 1) - r ^ (β - 1) := by
      field_simp [hα.ne', hβ.ne']
    rw [hder] at h1
    have h1' : HasDerivAt (radialPotential α β) (r ^ (α - 1) - r ^ (β - 1)) r := by
      simpa [radialPotential_def, Pi.sub_def] using h1
    exact h1'.hasDerivWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hr.le (by linarith))

/-- For `0 < β ≤ α` and `Integrable (‖·‖ ^ α) μ`, `y ↦ interactionKernel α β (x - y)` is
`μ`-integrable for every `x`. -/
theorem integrable_interactionKernel_sub {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ interactionKernel α β (x - y)) μ := by
  have hα : 0 < α := hβ.trans_le hβα
  have hβ_int := integrable_norm_rpow_of_le hβ.le hβα hμ
  have hbound : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ((2 : ℝ) ^ α / α) * (‖x‖ ^ α + ‖y‖ ^ α) + ((2 : ℝ) ^ β / β) * (‖x‖ ^ β + ‖y‖ ^ β)) μ :=
    (((integrable_const _).add hμ).const_mul _).add (((integrable_const _).add hβ_int).const_mul _)
  refine hbound.mono' ((continuous_interactionKernel hα.le hβ.le).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [interactionKernel_apply, powerKernel_apply, powerKernel_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hα.le),
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hβ.le)]
  exact add_le_add
    ((div_le_div_of_nonneg_right (norm_sub_rpow_le hα.le x y) hα.le).trans_eq (by ring))
    ((div_le_div_of_nonneg_right (norm_sub_rpow_le hβ.le x y) hβ.le).trans_eq (by ring))

/-- For `0 < β ≤ α` and `Integrable (‖·‖ ^ α) μ`, the convolution potential
`potentialConv (interactionKernel α β) μ` is continuous on `ℝ^n`. -/
theorem continuous_potentialConv_interactionKernel {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) μ) :
    Continuous (potentialConv (interactionKernel α β) μ) := by
  have hα : 0 < α := hβ.trans_le hβα
  have hβ_int := integrable_norm_rpow_of_le hβ.le hβα hμ
  rw [continuous_iff_continuousAt]
  intro x₀
  simp_rw [potentialConv_def]
  let R : ℝ := ‖x₀‖ + 1
  have hR : 0 ≤ R := by positivity
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    ((2 : ℝ) ^ α / α) * (R ^ α + ‖y‖ ^ α) + ((2 : ℝ) ^ β / β) * (R ^ β + ‖y‖ ^ β)
  refine continuousAt_of_dominated (F := fun x y ↦ interactionKernel α β (x - y))
    (bound := bound) ?_ ?_ ?_ ?_
  · exact .of_forall fun x ↦ ((continuous_interactionKernel hα.le hβ.le).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
    refine .of_forall fun y ↦ ?_
    have hxR : ‖x‖ ≤ R := by
      calc ‖x‖ = ‖x - x₀ + x₀‖ := by abel_nf
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₀‖ := by linarith [mem_ball_iff_norm.mp hx]
        _ = R := by ring
    rw [interactionKernel_apply, powerKernel_apply, powerKernel_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hα.le),
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hβ.le)]
    have h1 : ‖x - y‖ ^ α ≤ (2 : ℝ) ^ α * (R ^ α + ‖y‖ ^ α) :=
      (norm_sub_rpow_le hα.le x y).trans (by gcongr)
    have h2 : ‖x - y‖ ^ β ≤ (2 : ℝ) ^ β * (R ^ β + ‖y‖ ^ β) :=
      (norm_sub_rpow_le hβ.le x y).trans (by gcongr)
    exact add_le_add ((div_le_div_of_nonneg_right h1 hα.le).trans_eq (by ring))
      ((div_le_div_of_nonneg_right h2 hβ.le).trans_eq (by ring))
  · exact (((integrable_const _).add hμ).const_mul _).add
      (((integrable_const _).add hβ_int).const_mul _)
  · exact .of_forall fun y ↦ ((continuous_interactionKernel hα.le hβ.le).continuousAt.comp
      (continuousAt_id.sub continuousAt_const))

/-- Coercivity of `potentialConv (interactionKernel α β) μ`: for `0 < β < α` and a probability
measure `μ` with finite `α`-th moment, `(W_{α,β} * μ)(x) → +∞` as `‖x‖ → ∞`. -/
theorem tendsto_potentialConv_interactionKernel_cocompact {n : ℕ} {α β : ℝ} (hβ : 0 < β)
    (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) μ) :
    Tendsto (potentialConv (interactionKernel α β) μ) (cocompact _) atTop := by
  have hα : 0 < α := hβ.trans hβα
  obtain ⟨C, _, hC⟩ := exists_pos_interactionKernel_ge_norm_rpow (n := n) hβ hβα
  let c₁ : ℝ := 1 / (2 * α * (2 : ℝ) ^ α)
  let c₂ : ℝ := (1 / (2 * α)) * (∫ y, ‖y‖ ^ α ∂μ) + C
  have hlower : ∀ x : EuclideanSpace ℝ (Fin n),
      c₁ * ‖x‖ ^ α - c₂ ≤ potentialConv (interactionKernel α β) μ x := fun x ↦ by
    have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
        c₁ * ‖x‖ ^ α - ((1 / (2 * α)) * ‖y‖ ^ α + C) ≤ interactionKernel α β (x - y) := fun y ↦ by
      have hdiv : ‖x‖ ^ α / (2 : ℝ) ^ α - ‖y‖ ^ α ≤ ‖x - y‖ ^ α := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ α := by positivity
        linarith [(div_le_iff₀' hpos).mpr (norm_rpow_le_sub_add hα.le x y)]
      have hmul : (1 / (2 * α)) * (‖x‖ ^ α / (2 : ℝ) ^ α - ‖y‖ ^ α) - C ≤
          (1 / (2 * α)) * ‖x - y‖ ^ α - C :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hdiv (by positivity)) C
      have heq : c₁ * ‖x‖ ^ α - ((1 / (2 * α)) * ‖y‖ ^ α + C) =
          (1 / (2 * α)) * (‖x‖ ^ α / (2 : ℝ) ^ α - ‖y‖ ^ α) - C := by dsimp [c₁]; ring
      exact heq.le.trans (hmul.trans (hC (x - y)))
    have hint1 : Integrable (fun _y : EuclideanSpace ℝ (Fin n) ↦ c₁ * ‖x‖ ^ α) μ :=
      integrable_const _
    have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 / (2 * α)) * ‖y‖ ^ α + C) μ := (hμ.const_mul _).add (integrable_const _)
    have hint := integral_mono (hint1.sub hint2)
      (integrable_interactionKernel_sub hβ hβα.le hμ x) hpt
    change (∫ y, c₁ * ‖x‖ ^ α - ((1 / (2 * α)) * ‖y‖ ^ α + C) ∂μ) ≤ _ at hint
    rw [integral_sub hint1 hint2, integral_add (hμ.const_mul _) (integrable_const _),
      integral_const, integral_const, integral_const_mul] at hint
    simpa [probReal_univ, potentialConv_apply, c₂] using hint
  exact tendsto_atTop_mono hlower (tendsto_atTop_add_const_right _ (-c₂)
    (((tendsto_rpow_atTop hα).comp tendsto_norm_cocompact_atTop).const_mul_atTop (by positivity)))

private lemma norm_smul_innerSL_rpow {n : ℕ} {p : ℝ} (hp : 1 < p)
    (z : EuclideanSpace ℝ (Fin n)) : ‖‖z‖ ^ (p - 2) • innerSL ℝ z‖ = ‖z‖ ^ (p - 1) := by
  have hid := norm_fderiv_norm_id_rpow z hp
  rw [fderiv_norm_rpow z hp, mul_smul, norm_smul,
    Real.norm_of_nonneg (zero_le_one.trans hp.le)] at hid
  exact mul_left_cancel₀ (zero_lt_one.trans hp).ne' hid

/-- Explicit Fréchet derivative of `x ↦ interactionKernel α β (x - y)` for `1 < β < α`. -/
theorem hasFDerivAt_interactionKernel_sub {n : ℕ} {α β : ℝ} (hβ : 1 < β) (hβα : β < α)
    (x y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z ↦ interactionKernel α β (z - y))
      ((‖x - y‖ ^ (α - 2) - ‖x - y‖ ^ (β - 2)) • innerSL ℝ (x - y)) x := by
  have hα : 1 < α := hβ.trans hβα
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - y)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const y
  have hfα := ((hasFDerivAt_norm_rpow (x - y) hα).comp x hsub).const_smul α⁻¹
  have hfβ := ((hasFDerivAt_norm_rpow (x - y) hβ).comp x hsub).const_smul β⁻¹
  have hrew : ∀ p : ℝ, p ≠ 0 →
      p⁻¹ • (((p * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y)).comp
        (ContinuousLinearMap.id ℝ _)) = (‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y) := fun p hp ↦ by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    field_simp [hp]
  rw [hrew α (zero_lt_one.trans hα).ne'] at hfα
  rw [hrew β (zero_lt_one.trans hβ).ne'] at hfβ
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ interactionKernel α β (z - y)) =
      fun z ↦ α⁻¹ • ‖z - y‖ ^ α - β⁻¹ • ‖z - y‖ ^ β := by
    ext z; simp [interactionKernel_apply, powerKernel_apply, smul_eq_mul, div_eq_inv_mul]
  rw [heq, sub_smul]
  exact hfα.sub hfβ

private lemma integrable_fderiv_interactionKernel_sub {n : ℕ} {α β : ℝ} (hβ : 1 < β) (hβα : β < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦
      (‖x - y‖ ^ (α - 2) - ‖x - y‖ ^ (β - 2)) • innerSL ℝ (x - y)) μ := by
  have hα : 1 < α := hβ.trans hβα
  have hα1 := integrable_norm_rpow_of_le (sub_nonneg.mpr hα.le) (by linarith) hμ
  have hβ1 := integrable_norm_rpow_of_le (sub_nonneg.mpr hβ.le) (by linarith) hμ
  have hm1 : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖x - y‖ ^ (α - 2) - ‖x - y‖ ^ (β - 2) :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const _).sub
      ((continuous_const.sub continuous_id).norm.measurable.pow_const _)
  have hm2 : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ (x - y) :=
    (innerSL ℝ).continuous.measurable.comp (continuous_const.sub continuous_id).measurable
  have hbd : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (2 : ℝ) ^ (α - 1) * (‖x‖ ^ (α - 1) + ‖y‖ ^ (α - 1)) +
        (2 : ℝ) ^ (β - 1) * (‖x‖ ^ (β - 1) + ‖y‖ ^ (β - 1))) μ :=
    (((integrable_const _).add hα1).const_mul _).add (((integrable_const _).add hβ1).const_mul _)
  refine hbd.mono' (hm1.smul hm2).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [sub_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul_innerSL_rpow hα (x - y), norm_smul_innerSL_rpow hβ (x - y)]
  exact add_le_add (norm_sub_rpow_le (sub_nonneg.mpr hα.le) x y)
    (norm_sub_rpow_le (sub_nonneg.mpr hβ.le) x y)

/-- Differentiation under the integral sign for `potentialConv (interactionKernel α β) μ` when
`1 < β < α` and `Integrable (‖·‖ ^ α) μ`. -/
theorem hasFDerivAt_potentialConv_interactionKernel {n : ℕ} {α β : ℝ} (hβ : 1 < β) (hβα : β < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) μ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (potentialConv (interactionKernel α β) μ)
      (∫ y, (‖x₀ - y‖ ^ (α - 2) - ‖x₀ - y‖ ^ (β - 2)) • innerSL ℝ (x₀ - y) ∂μ) x₀ := by
  have hα : 1 < α := hβ.trans hβα
  have hα0 : (0 : ℝ) < α := zero_lt_one.trans hα
  have hβ0 : (0 : ℝ) < β := zero_lt_one.trans hβ
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ interactionKernel α β (x - y)
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun x y ↦ (‖x - y‖ ^ (α - 2) - ‖x - y‖ ^ (β - 2)) • innerSL ℝ (x - y)
  let R : ℝ := ‖x₀‖ + 1
  have hR : 0 ≤ R := by positivity
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (2 : ℝ) ^ (α - 1) * (R ^ (α - 1) + ‖y‖ ^ (α - 1)) +
      (2 : ℝ) ^ (β - 1) * (R ^ (β - 1) + ‖y‖ ^ (β - 1))
  have bound_int : Integrable bound μ :=
    (((integrable_const _).add (integrable_norm_rpow_of_le (sub_nonneg.mpr hα.le)
      (by linarith) hμ)).const_mul _).add
      (((integrable_const _).add (integrable_norm_rpow_of_le (sub_nonneg.mpr hβ.le)
        (by linarith) hμ)).const_mul _)
  simpa only [potentialConv_def] using
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
      (ball_mem_nhds x₀ one_pos)
      (.of_forall fun x ↦ ((continuous_interactionKernel hα0.le hβ0.le).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (integrable_interactionKernel_sub hβ0 hβα.le hμ x₀)
      (integrable_fderiv_interactionKernel_sub hβ hβα hμ x₀).aestronglyMeasurable
      (.of_forall fun y x hx ↦ by
        have hxR : ‖x‖ ≤ R := by
          calc ‖x‖ = ‖x - x₀ + x₀‖ := by abel_nf
            _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
            _ ≤ 1 + ‖x₀‖ := by linarith [mem_ball_iff_norm.mp hx]
            _ = R := by ring
        dsimp only [F', bound]
        rw [sub_smul]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul_innerSL_rpow hα (x - y), norm_smul_innerSL_rpow hβ (x - y)]
        have h1 : ‖x - y‖ ^ (α - 1) ≤ (2 : ℝ) ^ (α - 1) * (R ^ (α - 1) + ‖y‖ ^ (α - 1)) :=
          (norm_sub_rpow_le (sub_nonneg.mpr hα.le) x y).trans (by gcongr)
        have h2 : ‖x - y‖ ^ (β - 1) ≤ (2 : ℝ) ^ (β - 1) * (R ^ (β - 1) + ‖y‖ ^ (β - 1)) :=
          (norm_sub_rpow_le (sub_nonneg.mpr hβ.le) x y).trans (by gcongr)
        exact add_le_add h1 h2)
      bound_int (.of_forall fun y x _ ↦ hasFDerivAt_interactionKernel_sub hβ hβα x y)

/-- Differentiability of `potentialConv (interactionKernel α β) μ` when `1 < β < α` and
`Integrable (‖·‖ ^ α) μ`. -/
theorem differentiable_potentialConv_interactionKernel {n : ℕ} {α β : ℝ} (hβ : 1 < β) (hβα : β < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) μ) :
    Differentiable ℝ (potentialConv (interactionKernel α β) μ) :=
  fun x ↦ (hasFDerivAt_potentialConv_interactionKernel hβ hβα hμ x).differentiableAt

/-- Formula for `fderiv ℝ (potentialConv (interactionKernel α β) μ) x` when `1 < β < α` and
`Integrable (‖·‖ ^ α) μ`. -/
theorem fderiv_potentialConv_interactionKernel {n : ℕ} {α β : ℝ} (hβ : 1 < β) (hβα : β < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (potentialConv (interactionKernel α β) μ) x =
      ∫ y, (‖x - y‖ ^ (α - 2) - ‖x - y‖ ^ (β - 2)) • innerSL ℝ (x - y) ∂μ :=
  (hasFDerivAt_potentialConv_interactionKernel hβ hβα hμ x).fderiv

/-- Directional derivative formula for `fderiv ℝ (potentialConv (interactionKernel α β) μ) x v`. -/
theorem fderiv_potentialConv_interactionKernel_apply {n : ℕ} {α β : ℝ} (hβ : 1 < β)
    (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) μ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (potentialConv (interactionKernel α β) μ) x v =
      ∫ y, (‖x - y‖ ^ (α - 2) - ‖x - y‖ ^ (β - 2)) * ⟪x - y, v⟫ ∂μ := by
  rw [fderiv_potentialConv_interactionKernel hβ hβα hμ x,
    ContinuousLinearMap.integral_apply (integrable_fderiv_interactionKernel_sub hβ hβα hμ x) v]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]

/-- Continuous differentiability (`ContDiff ℝ 1`) of `potentialConv (interactionKernel α β) μ`
when `1 < β < α` and `HasCompactSupportMeasure μ`. -/
theorem contDiff_potentialConv_interactionKernel {n : ℕ} {α β : ℝ} (hβ : 1 < β) (hβα : β < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : HasCompactSupportMeasure μ) :
    ContDiff ℝ 1 (potentialConv (interactionKernel α β) μ) := by
  have hα : 1 < α := hβ.trans hβα
  have := hμ.isProbabilityMeasure
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ interactionKernel α β (x - y)
  have hf_cd : ContDiff ℝ 1 f.uncurry := by
    have hfeq : f.uncurry = fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.1 - p.2‖ ^ α / α - ‖p.1 - p.2‖ ^ β / β := by
      ext p; simp [f, interactionKernel_apply, powerKernel_apply, Function.uncurry]
    rw [hfeq]
    exact (((contDiff_fst.sub contDiff_snd).norm_rpow hα).div_const α).sub
      (((contDiff_fst.sub contDiff_snd).norm_rpow hβ).div_const β)
  have hcon := ContDiffOn.parametric_integral (μ := μ) (f := f) isOpen_univ
    hμ.isCompact_support subset_rfl hf_cd.contDiffOn (measure_ne_top μ _)
  have heq : (fun x ↦ ∫ y in μ.support, f x y ∂μ) = potentialConv (interactionKernel α β) μ := by
    ext x; rw [Measure.restrict_eq_self_of_ae_mem hμ.ae_mem_support, potentialConv_apply]
  rwa [heq, contDiffOn_univ] at hcon

end Regularity

/-! ### Section 2: Bilinear pairing, a priori moments, Euler–Lagrange, and diameter bound -/

section GlobalMinimizerProperties

/-- The normalized restriction `(μ A)⁻¹ • μ.restrict A` is a probability measure whenever
`0 < μ A` and `μ` is finite. -/
theorem isProbabilityMeasure_normalizedRestrict {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {A : Set E} (hA_pos : 0 < μ A) :
    IsProbabilityMeasure ((μ A)⁻¹ • μ.restrict A) := ⟨by
  simp only [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hA_pos.ne' (measure_ne_top μ A)⟩

/-- The normalized restriction `(μ A)⁻¹ • μ.restrict A` gives zero mass to `Aᶜ`. -/
theorem normalizedRestrict_compl {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {A : Set E} (hA : MeasurableSet A) :
    ((μ A)⁻¹ • μ.restrict A) Aᶜ = 0 := by
  rw [smul_apply, Measure.restrict_apply hA.compl, compl_inter_self, measure_empty, smul_zero]

private lemma ofReal_div_smul_normalizedRestrict {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {A : Set E} {ε : ℝ} (hA_pos : 0 < μ A) :
    ENNReal.ofReal (ε / (μ A).toReal) • μ.restrict A =
      ENNReal.ofReal ε • ((μ A)⁻¹ • μ.restrict A) := by
  have hm_pos : 0 < (μ A).toReal := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A)
  rw [smul_smul, ENNReal.ofReal_div_of_pos hm_pos, ENNReal.ofReal_toReal (measure_ne_top μ A),
    div_eq_mul_inv, mul_comm]

private lemma interactionEnergy_eq_real_iff_integrable {n : ℕ} {α β : ℝ} (hβ : 0 < β)
    (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] :
    interactionEnergy (interactionKernel α β) μ < ⊤ ↔
      Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        interactionKernel α β (z.1 - z.2)) (μ.prod μ) := by
  have hα : 0 < α := hβ.trans hβα
  have hne_bot := interactionEnergy_interactionKernel_ne_bot hβ hβα μ
  have hasm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      interactionKernel α β (z.1 - z.2) / 2) (μ.prod μ) :=
    (((continuous_interactionKernel hα.le hβ.le).comp
      (continuous_fst.sub continuous_snd)).div_const 2).aestronglyMeasurable
  rw [interactionEnergy_def, TauCeti.interactionEnergy_def] at hne_bot ⊢
  constructor
  · intro hlt
    have hint2 := (TauCeti.integrable_iff_potentialEnergy_ne_top_and_ne_bot hasm).mpr
      ⟨hlt.ne, hne_bot⟩
    exact (hint2.const_mul 2).congr (.of_forall fun z ↦ by ring)
  · intro hint
    rw [TauCeti.potentialEnergy_of_integrable (hint.div_const 2)]
    exact EReal.coe_lt_top _

/-- Any probability measure with finite interaction energy for `0 < β < α` integrates
`interactionKernel α β (x - y)` on the product `μ × μ`. -/
theorem integrable_interactionKernel_prod_of_interactionEnergy_lt_top {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hlt : interactionEnergy (interactionKernel α β) μ < ⊤) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      interactionKernel α β (z.1 - z.2)) (μ.prod μ) :=
  (interactionEnergy_eq_real_iff_integrable hβ hβα).mp hlt

/-- Any probability measure with finite interaction energy for `0 < β < α` has finite `α`-th
moment: `Integrable (fun x ↦ ‖x‖ ^ α) μ`. -/
theorem integrable_norm_rpow_of_interactionEnergy_lt_top {n : ℕ} {α β : ℝ} (hβ : 0 < β)
    (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hlt : interactionEnergy (interactionKernel α β) μ < ⊤) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) μ := by
  have hα : 0 < α := hβ.trans hβα
  have hint := integrable_interactionKernel_prod_of_interactionEnergy_lt_top hβ hβα hlt
  obtain ⟨C, _, hC⟩ := exists_pos_interactionKernel_ge_norm_rpow (n := n) hβ hβα
  have hprod_norm : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖z.1 - z.2‖ ^ α) (μ.prod μ) := by
    have hsm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖z.1 - z.2‖ ^ α) (μ.prod μ) :=
      ((continuous_fst.sub continuous_snd).norm.rpow_const
        fun _ ↦ Or.inr hα.le).aestronglyMeasurable
    refine ((hint.add (integrable_const C)).const_mul (2 * α)).mono' hsm (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hz := hC (z.1 - z.2)
    have hpos : (0 : ℝ) < 2 * α := by positivity
    calc ‖z.1 - z.2‖ ^ α = (2 * α) * ((1 / (2 * α)) * ‖z.1 - z.2‖ ^ α) := by field_simp
      _ ≤ (2 * α) * (interactionKernel α β (z.1 - z.2) + C) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos.le
  obtain ⟨x₀, hx₀⟩ := ((integrable_prod_iff hprod_norm.aestronglyMeasurable).mp hprod_norm).1.exists
  refine (((integrable_const (‖x₀‖ ^ α)).add hx₀).const_mul ((2 : ℝ) ^ α)).mono'
    (continuous_norm.rpow_const (fun _ ↦ Or.inr hα.le)).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  change ‖‖y‖ ^ α‖ ≤ (2 : ℝ) ^ α * (‖x₀‖ ^ α + ‖x₀ - y‖ ^ α)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) α)]
  simpa only [sub_sub_cancel] using norm_sub_rpow_le hα.le x₀ (x₀ - y)

/-- A global minimizer over probability measures has finite energy (`≤ 0 < ⊤`). -/
theorem interactionEnergy_lt_top_of_isGlobalMinimizer {n : ℕ} {α β : ℝ} (hβ : 0 < β)
    (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ) :
    interactionEnergy (interactionKernel α β) μ < ⊤ := by
  have hα : 0 < α := hβ.trans hβα
  have hdir : interactionEnergy (interactionKernel α β)
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) = 0 := by
    rw [interactionEnergy_dirac, interactionKernel_zero_arg hα hβ, zero_div, EReal.coe_zero]
  exact (hmin.le (inferInstance : IsProbabilityMeasure
    (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))))).trans_lt (hdir ▸ EReal.coe_lt_top 0)

/-- A global minimizer over probability measures has finite `α`-th moment. -/
theorem IsGlobalMinimizer.integrable_norm_rpow {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) μ :=
  have : IsProbabilityMeasure μ := hmin.mem
  integrable_norm_rpow_of_interactionEnergy_lt_top hβ hβα
    (interactionEnergy_lt_top_of_isGlobalMinimizer hβ hβα hmin)

/-- Product integrability of `interactionKernel α β (z.1 - z.2)` against `ρ × σ` from finite
`α`-th moments of `ρ` and `σ`. -/
theorem integrable_interactionKernel_prod_of_moments {n : ℕ} {α β : ℝ} (hβ : 0 < β)
    (hβα : β ≤ α) {ρ σ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ρ]
    [IsFiniteMeasure σ] (hρ : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) ρ)
    (hσ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) σ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      interactionKernel α β (z.1 - z.2)) (ρ.prod σ) := by
  have hα : 0 < α := hβ.trans_le hβα
  have hpow : ∀ {γ : ℝ}, 0 < γ →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ) ρ →
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ γ) σ →
      Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖z.1 - z.2‖ ^ γ) (ρ.prod σ) := fun {γ} hγ hγρ hγσ ↦ by
    refine (((hγρ.comp_fst σ).add (hγσ.comp_snd ρ)).const_mul ((2 : ℝ) ^ γ)).mono'
      ((continuous_fst.sub continuous_snd).norm.rpow_const
        fun _ ↦ Or.inr hγ.le).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact norm_sub_rpow_le hγ.le z.1 z.2
  exact ((hpow hα hρ hσ).div_const α |>.sub ((hpow hβ (integrable_norm_rpow_of_le hβ.le hβα hρ)
    (integrable_norm_rpow_of_le hβ.le hβα hσ)).div_const β)).congr
    (.of_forall fun z ↦ by simp [interactionKernel_apply, powerKernel_apply])

/-- Bilinear interaction pairing `∬ W(x - y) dρ(x) dσ(y)`. -/
def pairIntegral {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ σ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), W (z.1 - z.2) ∂(ρ.prod σ)

/-- Definitional expansion of `pairIntegral`. -/
theorem pairIntegral_def {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ σ : Measure (EuclideanSpace ℝ (Fin n))) :
    pairIntegral W ρ σ =
      ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), W (z.1 - z.2) ∂(ρ.prod σ) := by
  rw [pairIntegral]

/-- Symmetry of `pairIntegral` for even measurable kernels. -/
theorem pairIntegral_symm {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hWm : Measurable W) (hW : ∀ z, W (-z) = W z)
    (ρ σ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite ρ] [SFinite σ] :
    pairIntegral W ρ σ = pairIntegral W σ ρ := by
  dsimp only [pairIntegral]
  conv_lhs => rw [← Measure.prod_swap]
  rw [integral_map measurable_swap.aemeasurable (f := fun z ↦ W (z.1 - z.2))
    (hWm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [Prod.snd_swap, Prod.fst_swap]
  rw [← neg_sub z.2 z.1, hW]

private lemma pairIntegral_add_left {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ₁ ρ₂ σ : Measure (EuclideanSpace ℝ (Fin n))} [SFinite ρ₁] [SFinite ρ₂] [SFinite σ]
    (h1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) (ρ₁.prod σ))
    (h2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) (ρ₂.prod σ)) :
    pairIntegral W (ρ₁ + ρ₂) σ = pairIntegral W ρ₁ σ + pairIntegral W ρ₂ σ := by
  dsimp only [pairIntegral]; rw [Measure.add_prod, integral_add_measure h1 h2]

private lemma pairIntegral_add_right {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ σ₁ σ₂ : Measure (EuclideanSpace ℝ (Fin n))} [SFinite ρ] [SFinite σ₁] [SFinite σ₂]
    (h1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) (ρ.prod σ₁))
    (h2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) (ρ.prod σ₂)) :
    pairIntegral W ρ (σ₁ + σ₂) = pairIntegral W ρ σ₁ + pairIntegral W ρ σ₂ := by
  dsimp only [pairIntegral]; rw [Measure.prod_add, integral_add_measure h1 h2]

private lemma pairIntegral_smul_left {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) {ρ σ : Measure (EuclideanSpace ℝ (Fin n))} [SFinite σ] :
    pairIntegral W (ENNReal.ofReal c • ρ) σ = c * pairIntegral W ρ σ := by
  dsimp only [pairIntegral]
  rw [Measure.prod_smul_left, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]

private lemma pairIntegral_smul_right {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) {ρ σ : Measure (EuclideanSpace ℝ (Fin n))} [SFinite σ] :
    pairIntegral W ρ (ENNReal.ofReal c • σ) = c * pairIntegral W ρ σ := by
  dsimp only [pairIntegral]
  rw [Measure.prod_smul_right, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]

/-- Fubini identity relating `pairIntegral W ρ σ` and `∫ y, potentialConv W ρ y ∂σ`. -/
theorem pairIntegral_eq_integral_potentialConv {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hWm : Measurable W) (hW : ∀ z, W (-z) = W z)
    {ρ σ : Measure (EuclideanSpace ℝ (Fin n))} [SFinite ρ] [SFinite σ]
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) (σ.prod ρ)) :
    pairIntegral W ρ σ = ∫ y, potentialConv W ρ y ∂σ := by
  rw [pairIntegral_symm hWm hW]
  dsimp only [pairIntegral]
  rw [integral_prod _ hint]
  simp_rw [potentialConv_apply]

/-- Bridge from `interactionEnergy` inequality to `pairIntegral` inequality when both product
integrals exist. -/
theorem pairIntegral_le_of_interactionEnergy_le {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hle : interactionEnergy W μ ≤ interactionEnergy W ν)
    (hμ : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) (μ.prod μ))
    (hν : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) (ν.prod ν)) :
    pairIntegral W μ μ ≤ pairIntegral W ν ν := by
  rw [interactionEnergy_of_integrable hμ, interactionEnergy_of_integrable hν,
    EReal.coe_le_coe_iff] at hle
  dsimp only [pairIntegral]
  linarith

/-- Quadratic expansion of `pairIntegral (interactionKernel α β) ν ν` under a signed mass
transport identity `ν + s • μ₁ = μ + s • μ₂`. -/
theorem pairIntegral_eq_of_add_smul {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    {ν μ μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) μ)
    (hμ₁ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) μ₁)
    (hμ₂ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) μ₂)
    {s : ℝ} (hs : 0 ≤ s) (hadd : ν + ENNReal.ofReal s • μ₁ = μ + ENNReal.ofReal s • μ₂) :
    pairIntegral (interactionKernel α β) ν ν = pairIntegral (interactionKernel α β) μ μ +
      2 * s * (pairIntegral (interactionKernel α β) μ μ₂ -
        pairIntegral (interactionKernel α β) μ μ₁) +
      s ^ 2 * (pairIntegral (interactionKernel α β) μ₁ μ₁ +
        pairIntegral (interactionKernel α β) μ₂ μ₂ -
        2 * pairIntegral (interactionKernel α β) μ₁ μ₂) := by
  let W : EuclideanSpace ℝ (Fin n) → ℝ := interactionKernel α β
  have hWm : Measurable W := measurable_interactionKernel α β
  have hWev : ∀ z, W (-z) = W z := interactionKernel_neg α β
  have hν_le : ν ≤ μ + ENNReal.ofReal s • μ₂ :=
    Measure.le_iff.mpr fun t _ ↦ by rw [← hadd]; exact le_self_add
  have : IsFiniteMeasure (ENNReal.ofReal s • μ₁) :=
    ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₁ univ)]⟩
  have : IsFiniteMeasure (ENNReal.ofReal s • μ₂) :=
    ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₂ univ)]⟩
  have : IsFiniteMeasure (ν + ENNReal.ofReal s • μ₁) :=
    ⟨by simp [ENNReal.add_lt_top, measure_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₁ univ)]⟩
  have : IsFiniteMeasure (μ + ENNReal.ofReal s • μ₂) :=
    ⟨by simp [ENNReal.add_lt_top, measure_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₂ univ)]⟩
  have hsμ₁ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) (ENNReal.ofReal s • μ₁) :=
    hμ₁.smul_measure ENNReal.ofReal_lt_top.ne
  have hsμ₂ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) (ENNReal.ofReal s • μ₂) :=
    hμ₂.smul_measure ENNReal.ofReal_lt_top.ne
  have hν : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) ν :=
    (hμ.add_measure hsμ₂).mono_measure hν_le
  have hint : ∀ {ρ σ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ρ]
      [IsFiniteMeasure σ],
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) ρ →
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) σ →
      Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        W (z.1 - z.2)) (ρ.prod σ) := fun hρ hσ ↦
    integrable_interactionKernel_prod_of_moments hβ hβα hρ hσ
  have h1 := congrArg (fun ρ ↦ pairIntegral W ρ ρ) hadd
  rw [pairIntegral_add_left (hint hν (hν.add_measure hsμ₁)) (hint hsμ₁ (hν.add_measure hsμ₁)),
    pairIntegral_add_right (hint hν hν) (hint hν hsμ₁),
    pairIntegral_add_right (hint hsμ₁ hν) (hint hsμ₁ hsμ₁),
    pairIntegral_add_left (hint hμ (hμ.add_measure hsμ₂)) (hint hsμ₂ (hμ.add_measure hsμ₂)),
    pairIntegral_add_right (hint hμ hμ) (hint hμ hsμ₂),
    pairIntegral_add_right (hint hsμ₂ hμ) (hint hsμ₂ hsμ₂),
    pairIntegral_smul_right hs, pairIntegral_smul_left hs, pairIntegral_smul_left hs,
    pairIntegral_smul_right hs, pairIntegral_smul_right hs, pairIntegral_smul_left hs,
    pairIntegral_smul_left hs, pairIntegral_smul_right hs,
    pairIntegral_symm hWm hWev μ₁ ν, pairIntegral_symm hWm hWev μ₂ μ] at h1
  have h2 := congrArg (fun ρ ↦ pairIntegral W ρ μ₁) hadd
  rw [pairIntegral_add_left (hint hν hμ₁) (hint hsμ₁ hμ₁),
    pairIntegral_add_left (hint hμ hμ₁) (hint hsμ₂ hμ₁),
    pairIntegral_smul_left hs, pairIntegral_smul_left hs,
    pairIntegral_symm hWm hWev μ₂ μ₁] at h2
  linear_combination h1 - 2 * s * h2

/-- First-variation Euler–Lagrange inequality for a global minimizer: `potentialConv` attains its
global minimum on `Set.univ` at every point of `μ.support`. -/
theorem IsGlobalMinimizer.isMinOn_potentialConv {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ) :
    ∀ x ∈ μ.support, IsMinOn (potentialConv (interactionKernel α β) μ) Set.univ x := by
  have : IsProbabilityMeasure μ := hmin.mem
  have hμ_int := hmin.integrable_norm_rpow hβ hβα
  have hα : 0 < α := hβ.trans hβα
  let W : EuclideanSpace ℝ (Fin n) → ℝ := interactionKernel α β
  have hWm : Measurable W := measurable_interactionKernel α β
  have hWev : ∀ z, W (-z) = W z := interactionKernel_neg α β
  have hμμ := integrable_interactionKernel_prod_of_moments hβ hβα.le hμ_int hμ_int
  have hV_int : Integrable (potentialConv W μ) μ := by
    simpa only [potentialConv_def] using hμμ.integral_prod_left
  have hV_lb : ∀ y : EuclideanSpace ℝ (Fin n),
      ∫ z, potentialConv W μ z ∂μ ≤ potentialConv W μ y := fun y ↦ by
    have hδy : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ α) (Measure.dirac y) :=
      integrable_dirac (by simp)
    have hvar : ∀ t : ℝ, 0 < t → t < 1 →
        (2 - t) * pairIntegral W μ μ ≤ (1 - t) * (2 * potentialConv W μ y) := fun t ht0 ht1 ↦ by
      let μ' : Measure (EuclideanSpace ℝ (Fin n)) := ENNReal.ofReal (1 - t) • μ
      let δ' : Measure (EuclideanSpace ℝ (Fin n)) := ENNReal.ofReal t • Measure.dirac y
      have : IsFiniteMeasure μ' := ⟨by simp [μ']⟩
      have : IsFiniteMeasure δ' := ⟨by simp [δ']⟩
      let ν : Measure (EuclideanSpace ℝ (Fin n)) := μ' + δ'
      have hν_prob : IsProbabilityMeasure ν := ⟨by
        simp only [ν, μ', δ', add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1.le) ht0.le, sub_add_cancel,
          ENNReal.ofReal_one]⟩
      have hν_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ α) ν :=
        (hμ_int.smul_measure ENNReal.ofReal_lt_top.ne).add_measure
          (hδy.smul_measure ENNReal.ofReal_lt_top.ne)
      have hdiv := pairIntegral_le_of_interactionEnergy_le (hmin.le hν_prob) hμμ
        (integrable_interactionKernel_prod_of_moments hβ hβα.le hν_int hν_int)
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
      have hμδ := integrable_interactionKernel_prod_of_moments hβ hβα.le hμ_int hδy
      have hδμ := integrable_interactionKernel_prod_of_moments hβ hβα.le hδy hμ_int
      have hδδ := integrable_interactionKernel_prod_of_moments hβ hβα.le hδy hδy
      have hsm_int : ∀ {c d : ℝ} {ρ σ : Measure (EuclideanSpace ℝ (Fin n))}
          [IsFiniteMeasure ρ] [IsFiniteMeasure σ],
          Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            W (z.1 - z.2)) (ρ.prod σ) →
          Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            W (z.1 - z.2)) ((ENNReal.ofReal c • ρ).prod (ENNReal.ofReal d • σ)) := fun h ↦ by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
        exact h.smul_measure (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      have hpair_ν : pairIntegral W ν ν = (1 - t) ^ 2 * pairIntegral W μ μ +
          2 * (1 - t) * t * potentialConv W μ y := by
        have h11 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            W (z.1 - z.2)) (μ'.prod (μ' + δ')) := by
          rw [Measure.prod_add]; exact (hsm_int hμμ).add_measure (hsm_int hμδ)
        have h21 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            W (z.1 - z.2)) (δ'.prod (μ' + δ')) := by
          rw [Measure.prod_add]; exact (hsm_int hδμ).add_measure (hsm_int hδδ)
        dsimp only [ν]
        rw [pairIntegral_add_left h11 h21,
          pairIntegral_add_right (hsm_int hμμ) (hsm_int hμδ),
          pairIntegral_add_right (hsm_int hδμ) (hsm_int hδδ)]
        rw [pairIntegral_smul_left h1t, pairIntegral_smul_right h1t,
          pairIntegral_smul_left h1t, pairIntegral_smul_right ht0.le,
          pairIntegral_smul_left ht0.le, pairIntegral_smul_right h1t,
          pairIntegral_smul_left ht0.le, pairIntegral_smul_right ht0.le,
          pairIntegral_symm hWm hWev (Measure.dirac y) μ,
          pairIntegral_eq_integral_potentialConv hWm hWev hδμ, integral_dirac]
        have hδδ_val : pairIntegral W (Measure.dirac y) (Measure.dirac y) = 0 := by
          dsimp only [pairIntegral, W]
          rw [Measure.dirac_prod_dirac, integral_dirac, sub_self,
            interactionKernel_zero_arg hα hβ]
        rw [hδδ_val]; ring
      rw [hpair_ν] at hdiv
      have hfactor : 0 ≤ t * ((1 - t) * (2 * potentialConv W μ y) -
          (2 - t) * pairIntegral W μ μ) := by linarith
      linarith [nonneg_of_mul_nonneg_right hfactor ht0]
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim := le_of_tendsto_of_tendsto'
      ((tendsto_const_nhds.sub h0).mul_const (pairIntegral W μ μ))
      ((tendsto_const_nhds.sub h0).mul_const (2 * potentialConv W μ y))
      fun k ↦ hvar (1 / ((k : ℝ) + 2)) (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
    simp only [sub_zero, one_mul] at hlim
    rw [pairIntegral_eq_integral_potentialConv hWm hWev hμμ] at hlim
    linarith
  have hae_eq : ∀ᵐ z ∂μ, potentialConv W μ z - ∫ w, potentialConv W μ w ∂μ = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun z ↦ sub_nonneg.mpr (hV_lb z))
      (hV_int.sub (integrable_const _))).mp ?_
    rw [integral_sub hV_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin n) |
      potentialConv W μ z = ∫ w, potentialConv W μ w ∂μ} :=
    isClosed_eq (continuous_potentialConv_interactionKernel hβ hβα.le hμ_int) continuous_const
  have hsupp : μ.support ⊆ {z | potentialConv W μ z = ∫ w, potentialConv W μ w ∂μ} :=
    Measure.support_subset_of_isClosed hclosed
      (ae_iff.mp (hae_eq.mono fun z hz ↦ sub_eq_zero.mp hz))
  intro x hx y _
  rw [hsupp hx]
  exact hV_lb y

/-- Global Euler–Lagrange condition: `μ`-almost every point minimizes
`potentialConv (interactionKernel α β) μ` on `ℝ^n`. -/
theorem IsGlobalMinimizer.measure_isMinOn_potentialConv {n : ℕ} {α β : ℝ} (hβ : 0 < β)
    (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ) :
    μ {x | IsMinOn (potentialConv (interactionKernel α β) μ) Set.univ x} = 1 := by
  have : IsProbabilityMeasure μ := hmin.mem
  have hcompl : μ {x | IsMinOn (potentialConv (interactionKernel α β) μ) Set.univ x}ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (hmin.isMinOn_potentialConv hβ hβα))
      Measure.measure_compl_support
  have hmeas : MeasurableSet
      {x | IsMinOn (potentialConv (interactionKernel α β) μ) Set.univ x} := by
    have hcont := continuous_potentialConv_interactionKernel hβ hβα.le
      (hmin.integrable_norm_rpow hβ hβα)
    have heq : {x : EuclideanSpace ℝ (Fin n) |
        IsMinOn (potentialConv (interactionKernel α β) μ) Set.univ x} =
        ⋂ y : EuclideanSpace ℝ (Fin n), {x | potentialConv (interactionKernel α β) μ x ≤
          potentialConv (interactionKernel α β) μ y} := by ext x; simp [isMinOn_univ_iff]
    rw [heq]
    exact (isClosed_iInter fun y ↦ isClosed_le hcont continuous_const).measurableSet
  have hsub := measure_compl hmeas (measure_ne_top μ _)
  rw [hcompl, measure_univ] at hsub
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hsub.symm)

/-- Every global minimizer of `interactionKernel α β` (`0 < β < α`) over probability measures has
compact support (`HasCompactSupportMeasure μ`). -/
theorem IsGlobalMinimizer.hasCompactSupportMeasure {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ) :
    HasCompactSupportMeasure μ := by
  have : IsProbabilityMeasure μ := hmin.mem
  obtain ⟨K, hK_comp, hK⟩ := mem_cocompact.mp
    ((tendsto_potentialConv_interactionKernel_cocompact hβ hβα
      (hmin.integrable_norm_rpow hβ hβα)) (Ioi_mem_atTop _))
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
  rw [hasCompactSupportMeasure_iff]
  refine ⟨inferInstance, (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
    (r := R)).subset fun x hx ↦ hR ?_⟩
  by_contra hxK
  exact (hK hxK).not_ge (hmin.isMinOn_potentialConv hβ hβα x hx (mem_univ 0))

/-- Diameter bound for any minimizer with respect to perturbations supported in `μ.support`:
for `0 < β < α`, every `x, y ∈ μ.support` satisfies `‖x - y‖ ≤ zeroRadius α β`. -/
theorem norm_sub_le_zeroRadius_of_isGlobalMinimizer_support {n : ℕ} {α β : ℝ} (hβ : 0 < β)
    (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsGlobalMinimizer (interactionKernel α β)
      {ν | IsProbabilityMeasure ν ∧ ν μ.supportᶜ = 0} μ) :
    ∀ x ∈ μ.support, ∀ y ∈ μ.support, ‖x - y‖ ≤ zeroRadius α β := by
  have hα : 0 < α := hβ.trans hβα
  have : IsProbabilityMeasure μ := hmin.mem.1
  intro x₀ hx₀ y₀ hy₀
  by_contra hgt
  rw [not_le] at hgt
  have hlt_ener : interactionEnergy (interactionKernel α β) μ < ⊤ := by
    have hdir_mem : Measure.dirac x₀ ∈ {ν : Measure (EuclideanSpace ℝ (Fin n)) |
        IsProbabilityMeasure ν ∧ ν μ.supportᶜ = 0} := by
      refine ⟨inferInstance, ?_⟩
      rw [Measure.dirac_apply' _ Measure.isClosed_support.isOpen_compl.measurableSet,
        Set.indicator_of_notMem (notMem_compl_iff.mpr hx₀)]
    have hdir : interactionEnergy (interactionKernel α β) (Measure.dirac x₀) = 0 := by
      rw [interactionEnergy_dirac, interactionKernel_zero_arg hα hβ, zero_div, EReal.coe_zero]
    exact (hmin.le hdir_mem).trans_lt (hdir ▸ EReal.coe_lt_top 0)
  have hμ_int := integrable_norm_rpow_of_interactionEnergy_lt_top hβ hβα hlt_ener
  have hμμ := integrable_interactionKernel_prod_of_moments hβ hβα.le hμ_int hμ_int
  let rMid : ℝ := (‖x₀ - y₀‖ + zeroRadius α β) / 2
  have hz_lt_rMid : zeroRadius α β < rMid := by dsimp [rMid]; linarith
  have h1_lt_rMid : 1 < rMid := (one_lt_zeroRadius hβ hβα).trans hz_lt_rMid
  have hc_pos : 0 < radialPotential α β rMid := by
    rw [← not_le, radialPotential_nonpos_iff hβ hβα (zero_le_one.trans h1_lt_rMid.le)]
    exact hz_lt_rMid.not_ge
  have htend : Tendsto (fun δ : ℝ ↦ (2 * δ) ^ α / α) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ ↦ (2 * δ) ^ α / α) :=
      ((continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr hα.le).div_const α
    have h0 : (2 * (0 : ℝ)) ^ α / α = 0 := by simp [Real.zero_rpow hα.ne']
    simpa only [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (2 * δ) ^ α / α < radialPotential α β rMid :=
    htend (Iio_mem_nhds hc_pos)
  have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 ((‖x₀ - y₀‖ - rMid) / 2) :=
    Ioo_mem_nhdsGT (by dsimp [rMid]; linarith)
  obtain ⟨δ, hδ_small, hδ_pos, hδ_half⟩ := (hev1.and hev2).exists
  have hδ_dist : 2 * δ ≤ ‖x₀ - y₀‖ - rMid := by linarith
  let U : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ δ
  let V : Set (EuclideanSpace ℝ (Fin n)) := ball y₀ δ
  have hU_pos : 0 < μ U := (Measure.mem_support_iff_forall x₀).mp hx₀ U
    (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
  have hV_pos : 0 < μ V := (Measure.mem_support_iff_forall y₀).mp hy₀ V
    (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
  let μ₁ : Measure (EuclideanSpace ℝ (Fin n)) := (μ U)⁻¹ • μ.restrict U
  let μ₂ : Measure (EuclideanSpace ℝ (Fin n)) := (μ V)⁻¹ • μ.restrict V
  have hμ₁_prob := isProbabilityMeasure_normalizedRestrict hU_pos
  have hμ₂_prob := isProbabilityMeasure_normalizedRestrict hV_pos
  have hμ₁_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ α) μ₁ :=
    hμ_int.restrict.smul_measure (ENNReal.inv_ne_top.mpr hU_pos.ne')
  have hμ₂_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ α) μ₂ :=
    hμ_int.restrict.smul_measure (ENNReal.inv_ne_top.mpr hV_pos.ne')
  let ε : ℝ := min (μ U).toReal (μ V).toReal / 2
  have hmU_pos : 0 < (μ U).toReal := ENNReal.toReal_pos hU_pos.ne' (measure_ne_top μ U)
  have hmV_pos : 0 < (μ V).toReal := ENNReal.toReal_pos hV_pos.ne' (measure_ne_top μ V)
  have hε_pos : 0 < ε := half_pos (lt_min hmU_pos hmV_pos)
  have hεU : ε ≤ (μ U).toReal := (half_le_self (lt_min hmU_pos hmV_pos).le).trans (min_le_left _ _)
  have hεV : ε ≤ (μ V).toReal := (half_le_self (lt_min hmU_pos hmV_pos).le).trans (min_le_right _ _)
  have hmk : ∀ {A : Set (EuclideanSpace ℝ (Fin n))} (hA_open : IsOpen A) (hA_pos : 0 < μ A)
      (hεA : ε ≤ (μ A).toReal) {σ : Measure (EuclideanSpace ℝ (Fin n))},
      IsProbabilityMeasure σ → σ μ.supportᶜ = 0 →
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ α) σ →
      ∃ ν : Measure (EuclideanSpace ℝ (Fin n)), IsProbabilityMeasure ν ∧
        ν + ENNReal.ofReal ε • ((μ A)⁻¹ • μ.restrict A) = μ + ENNReal.ofReal ε • σ ∧
        pairIntegral (interactionKernel α β) μ μ ≤ pairIntegral (interactionKernel α β) ν ν := by
    intro A hA_open hA_pos hεA σ hσ_prob hσ_supp hσ_int
    have hmA_pos : 0 < (μ A).toReal := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A)
    let t : ℝ := ε / (μ A).toReal
    have ht_le : t ≤ 1 := (div_le_one hmA_pos).mpr hεA
    have ht_nonneg : 0 ≤ t := div_nonneg hε_pos.le hmA_pos.le
    let μA : Measure (EuclideanSpace ℝ (Fin n)) := (μ A)⁻¹ • μ.restrict A
    have hμA_prob := isProbabilityMeasure_normalizedRestrict hA_pos
    let ν : Measure (EuclideanSpace ℝ (Fin n)) :=
      μ.restrict Aᶜ + ENNReal.ofReal (1 - t) • μ.restrict A + ENNReal.ofReal ε • σ
    have hadd : ν + ENNReal.ofReal ε • μA = μ + ENNReal.ofReal ε • σ := by
      have hsm := ofReal_div_smul_normalizedRestrict (ε := ε) hA_pos
      have hsplit : μ.restrict Aᶜ + ENNReal.ofReal (1 - t) • μ.restrict A +
          ENNReal.ofReal t • μ.restrict A = μ := by
        rw [add_assoc, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht_le) ht_nonneg,
          sub_add_cancel, ENNReal.ofReal_one, one_smul,
          Measure.restrict_compl_add_restrict hA_open.measurableSet]
      dsimp only [ν]
      rw [add_assoc (μ.restrict Aᶜ + ENNReal.ofReal (1 - t) • μ.restrict A),
        add_comm (ENNReal.ofReal ε • σ), ← add_assoc, ← hsm, hsplit]
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      have hu := congrArg (fun ρ : Measure (EuclideanSpace ℝ (Fin n)) ↦ ρ univ) hadd
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one] at hu
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hu⟩
    have hμA_supp : μA μ.supportᶜ = 0 := by
      rw [smul_apply, smul_eq_mul,
        le_antisymm ((Measure.restrict_le_self (μ := μ) _).trans_eq Measure.measure_compl_support)
          bot_le, mul_zero]
    have hν_supp : ν μ.supportᶜ = 0 := by
      have hu := congrArg (fun ρ : Measure (EuclideanSpace ℝ (Fin n)) ↦ ρ μ.supportᶜ) hadd
      simp only [add_apply, smul_apply, Measure.measure_compl_support, hμA_supp, hσ_supp,
        smul_eq_mul, mul_zero, add_zero] at hu
      exact hu
    have hν_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ α) ν :=
      (hμ_int.add_measure (hσ_int.smul_measure ENNReal.ofReal_lt_top.ne)).mono_measure
        (Measure.le_iff.mpr fun s _ ↦ by rw [← hadd]; exact le_self_add)
    exact ⟨ν, hν_prob, hadd, pairIntegral_le_of_interactionEnergy_le (hmin.le ⟨hν_prob, hν_supp⟩)
      hμμ (integrable_interactionKernel_prod_of_moments hβ hβα.le hν_int hν_int)⟩
  have hμ₁_supp : μ₁ μ.supportᶜ = 0 := by
    rw [smul_apply, smul_eq_mul,
      le_antisymm ((Measure.restrict_le_self (μ := μ) _).trans_eq Measure.measure_compl_support)
        bot_le, mul_zero]
  have hμ₂_supp : μ₂ μ.supportᶜ = 0 := by
    rw [smul_apply, smul_eq_mul,
      le_antisymm ((Measure.restrict_le_self (μ := μ) _).trans_eq Measure.measure_compl_support)
        bot_le, mul_zero]
  obtain ⟨ν₁, hν₁_prob, hν₁_add, hle₁⟩ := hmk isOpen_ball hU_pos hεU hμ₂_prob hμ₂_supp hμ₂_int
  obtain ⟨ν₂, hν₂_prob, hν₂_add, hle₂⟩ := hmk isOpen_ball hV_pos hεV hμ₁_prob hμ₁_supp hμ₁_int
  have hexp₁ := pairIntegral_eq_of_add_smul hβ hβα.le hμ_int hμ₁_int hμ₂_int hε_pos.le hν₁_add
  have hexp₂ := pairIntegral_eq_of_add_smul hβ hβα.le hμ_int hμ₂_int hμ₁_int hε_pos.le hν₂_add
  have hsymm12 : pairIntegral (interactionKernel α β) μ₂ μ₁ =
      pairIntegral (interactionKernel α β) μ₁ μ₂ :=
    pairIntegral_symm (measurable_interactionKernel α β) (interactionKernel_neg α β) μ₂ μ₁
  have hsum : 2 * pairIntegral (interactionKernel α β) μ μ ≤
      pairIntegral (interactionKernel α β) ν₁ ν₁ +
        pairIntegral (interactionKernel α β) ν₂ ν₂ := by linarith
  rw [hexp₁, hexp₂, hsymm12] at hsum
  have hdiff_nonneg : 0 ≤ 2 * ε ^ 2 * (pairIntegral (interactionKernel α β) μ₁ μ₁ +
      pairIntegral (interactionKernel α β) μ₂ μ₂ -
      2 * pairIntegral (interactionKernel α β) μ₁ μ₂) := by linarith
  have hself_le : ∀ {p₀ : EuclideanSpace ℝ (Fin n)} {ρ : Measure (EuclideanSpace ℝ (Fin n))},
      IsProbabilityMeasure ρ → ρ (ball p₀ δ)ᶜ = 0 →
      Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        interactionKernel α β (z.1 - z.2)) (ρ.prod ρ) →
      pairIntegral (interactionKernel α β) ρ ρ ≤ (2 * δ) ^ α / α :=
        fun {p₀ ρ} _ hρ_supp hρ_prod ↦ by
    have hae1 : ∀ᵐ x ∂ρ, x ∈ ball p₀ δ := mem_ae_iff.mpr hρ_supp
    have hae_ball : ∀ᵐ z ∂(ρ.prod ρ), z.1 ∈ ball p₀ δ ∧ z.2 ∈ ball p₀ δ :=
      (Measure.ae_prod_iff_ae_ae (p := fun z : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) ↦ z.1 ∈ ball p₀ δ ∧ z.2 ∈ ball p₀ δ)
        ((isOpen_ball.measurableSet.preimage measurable_fst).inter
          (isOpen_ball.measurableSet.preimage measurable_snd))).mpr
        (hae1.mono fun x hx ↦ hae1.mono fun y hy ↦ ⟨hx, hy⟩)
    have hpt : ∀ᵐ z ∂(ρ.prod ρ), interactionKernel α β (z.1 - z.2) ≤ (2 * δ) ^ α / α :=
      hae_ball.mono fun z ⟨hz1, hz2⟩ ↦ by
        have hdist : ‖z.1 - z.2‖ ≤ 2 * δ := by
          calc ‖z.1 - z.2‖ = ‖(z.1 - p₀) - (z.2 - p₀)‖ := by abel_nf
            _ ≤ ‖z.1 - p₀‖ + ‖z.2 - p₀‖ := norm_sub_le _ _
            _ ≤ δ + δ := add_le_add (mem_ball_iff_norm.mp hz1).le (mem_ball_iff_norm.mp hz2).le
            _ = 2 * δ := by ring
        rw [interactionKernel_apply, powerKernel_apply, powerKernel_apply]
        linarith [div_le_div_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hdist hα.le) hα.le,
          div_nonneg (Real.rpow_nonneg (norm_nonneg (z.1 - z.2)) β) hβ.le]
    simpa [pairIntegral] using (integral_mono_ae hρ_prod (integrable_const ((2 * δ) ^ α / α))
      hpt).trans_eq (by simp [probReal_univ])
  have hI₁ := hself_le hμ₁_prob (normalizedRestrict_compl μ isOpen_ball.measurableSet)
    (integrable_interactionKernel_prod_of_moments hβ hβα.le hμ₁_int hμ₁_int)
  have hI₂ := hself_le hμ₂_prob (normalizedRestrict_compl μ isOpen_ball.measurableSet)
    (integrable_interactionKernel_prod_of_moments hβ hβα.le hμ₂_int hμ₂_int)
  have hI₁₂ : radialPotential α β rMid ≤ pairIntegral (interactionKernel α β) μ₁ μ₂ := by
    have hae1 : ∀ᵐ x ∂μ₁, x ∈ U := mem_ae_iff.mpr (normalizedRestrict_compl μ
      isOpen_ball.measurableSet)
    have hae2 : ∀ᵐ y ∂μ₂, y ∈ V := mem_ae_iff.mpr (normalizedRestrict_compl μ
      isOpen_ball.measurableSet)
    have hae_pair : ∀ᵐ z ∂(μ₁.prod μ₂), z.1 ∈ U ∧ z.2 ∈ V :=
      (Measure.ae_prod_iff_ae_ae (p := fun z : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) ↦ z.1 ∈ U ∧ z.2 ∈ V)
        ((isOpen_ball.measurableSet.preimage measurable_fst).inter
          (isOpen_ball.measurableSet.preimage measurable_snd))).mpr
        (hae1.mono fun x hx ↦ hae2.mono fun y hy ↦ ⟨hx, hy⟩)
    have hpt : ∀ᵐ z ∂(μ₁.prod μ₂), radialPotential α β rMid ≤ interactionKernel α β (z.1 - z.2) :=
      hae_pair.mono fun z ⟨hz1, hz2⟩ ↦ by
        have hdist : rMid ≤ ‖z.1 - z.2‖ := by
          have htri : ‖x₀ - y₀‖ ≤ ‖z.1 - z.2‖ + ‖z.1 - x₀‖ + ‖z.2 - y₀‖ := by
            calc ‖x₀ - y₀‖ = ‖(z.1 - z.2) - (z.1 - x₀) + (z.2 - y₀)‖ := by abel_nf
              _ ≤ ‖(z.1 - z.2) - (z.1 - x₀)‖ + ‖z.2 - y₀‖ := norm_add_le _ _
              _ ≤ ‖z.1 - z.2‖ + ‖z.1 - x₀‖ + ‖z.2 - y₀‖ := by
                  linarith [norm_sub_le (z.1 - z.2) (z.1 - x₀)]
          linarith [mem_ball_iff_norm.mp hz1, mem_ball_iff_norm.mp hz2]
        rw [interactionKernel_eq_radialPotential]
        exact (monotoneOn_radialPotential_one hβ hβα) h1_lt_rMid.le
          (h1_lt_rMid.le.trans hdist) hdist
    have hle_int := integral_mono_ae (integrable_const (radialPotential α β rMid))
      (integrable_interactionKernel_prod_of_moments hβ hβα.le hμ₁_int hμ₂_int) hpt
    rw [integral_const, probReal_univ, one_smul] at hle_int
    exact hle_int
  have hneg : pairIntegral (interactionKernel α β) μ₁ μ₁ +
      pairIntegral (interactionKernel α β) μ₂ μ₂ -
      2 * pairIntegral (interactionKernel α β) μ₁ μ₂ < 0 := by linarith
  linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 2 * ε ^ 2) hneg]

/-- Uniform support diameter bound by `zeroRadius α β` for any global minimizer (`0 < β < α`). -/
theorem IsGlobalMinimizer.norm_sub_le_zeroRadius {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ) :
    ∀ x ∈ μ.support, ∀ y ∈ μ.support, ‖x - y‖ ≤ zeroRadius α β :=
  have : IsProbabilityMeasure μ := hmin.mem
  norm_sub_le_zeroRadius_of_isGlobalMinimizer_support hβ hβα
    (IsGlobalMinimizer.mono (S := {ν | IsProbabilityMeasure ν})
      (S' := {ν | IsProbabilityMeasure ν ∧ ν μ.supportᶜ = 0})
      (fun _ h ↦ h.1) hmin ⟨inferInstance, Measure.measure_compl_support⟩)

/-- Uniform support diameter bound `< Real.exp (1 / β)` for any global minimizer (`0 < β < α`). -/
theorem IsGlobalMinimizer.norm_sub_lt_exp_inv {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ) :
    ∀ x ∈ μ.support, ∀ y ∈ μ.support, ‖x - y‖ < Real.exp (1 / β) :=
  fun x hx y hy ↦ (hmin.norm_sub_le_zeroRadius hβ hβα x hx y hy).trans_lt
    (zeroRadius_lt_exp_inv hβ hβα)

/-- For a centered global minimizer (`0 < β < α`), every point in `μ.support` lies in
`closedBall 0 (zeroRadius α β)`. -/
theorem IsGlobalMinimizer.norm_le_zeroRadius_of_isCentered {n : ℕ} {α β : ℝ} (hβ : 0 < β)
    (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ)
    (hc : IsCentered μ) : ∀ x ∈ μ.support, ‖x‖ ≤ zeroRadius α β := by
  have : IsProbabilityMeasure μ := hc.isProbabilityMeasure
  intro x hx
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) μ :=
    (integrable_const x).sub hc.integrable_id
  have heq : ∫ y, x - y ∂μ = x := by
    simpa [hc.integral_eq_zero, probReal_univ] using
      integral_sub (integrable_const x) hc.integrable_id
  rw [← heq]
  calc ‖∫ y, x - y ∂μ‖ ≤ ∫ y, ‖x - y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _y : EuclideanSpace ℝ (Fin n), zeroRadius α β ∂μ := by
        refine integral_mono_ae hint.norm (integrable_const _) ?_
        filter_upwards [ae_iff.mpr (Measure.measure_compl_support (μ := μ))] with y hy
        exact hmin.norm_sub_le_zeroRadius hβ hβα x hx y hy
    _ = zeroRadius α β := by simp [probReal_univ]

end GlobalMinimizerProperties

end Papers.arxiv_2107_11718
