module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Milne, Étienne Bilocq, Adrian
   Nachman, "Trust the Critics: Generatorless and Multipurpose WGANs with Initial Convergence
   Guarantees", arXiv:2111.15099 (v1), https://arxiv.org/abs/2111.15099. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2111_15099.Basic

import PaperLib.MeasureTheory.OptimalTransport.TransportRays.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Adversarial Regularization and One-Step TTC Equivalence

This module formalizes the variational adversarial regularization denoising problem from Milne,
Bilocq, and Nachman (`arXiv:2111.15099v1`) and proves its equivalence to a single step of Trust
the Critics (TTC) whenever the regularization parameter is nonnegative and strictly below the
minimal transport length, proved under standard Lean axioms:

1. **Variational denoising objective**: `advRegObjective`, together with its equational unfolding
   `advRegObjective_def`, `@[simp, grind =]` pointwise formula `advRegObjective_apply`, and
   diagonal evaluation `advRegObjective_self`.
2. **Deterministic core on a saturated segment**: global quadratic-Lipschitz lower bound
   `opt_le_advRegObjective_of_lipschitzWith_one`, convex-combination formula
   `ttcStepMap_eq_lineMap_of_sub_eq_dist`, and the pointwise domain-feasibility, global
   minimality, and uniqueness theorem `isMinOn_unique_advRegObjective_of_sub_eq_dist` along any
   saturated segment at a point of differentiability.
3. **Almost-everywhere equivalence to one TTC step**: `ae_isMinOn_unique_advRegObjective` (and its
   `ExistsUnique` form `ae_existsUnique_isMinOn_advRegObjective`), together with the compact-convex
   domain specializations `ae_isMinOn_unique_advRegObjective_of_isCompact` and
   `ae_existsUnique_isMinOn_advRegObjective_of_isCompact`.
4. **Concrete non-vacuity and sharpness witnesses on `ℝ`**: a full positive witness on `Icc 0 3`
   with `μ = volume.restrict (Icc 0 1)`, `ν = volume.restrict (Icc 2 3)`, and `η = 1 / 2 < 2`,
   paired with sharpness witnesses at `η = 3` (showing necessity of `η < minTransportLength`) and
   `η = -1` (showing necessity of `0 ≤ η`).

## Main declarations

- `Papers.arxiv_2111_15099.advRegObjective`,
  `Papers.arxiv_2111_15099.advRegObjective_def`,
  `Papers.arxiv_2111_15099.advRegObjective_apply`,
  `Papers.arxiv_2111_15099.advRegObjective_self`.
- `Papers.arxiv_2111_15099.advRegObjective_sub_opt_eq`,
  `Papers.arxiv_2111_15099.opt_le_advRegObjective_of_lipschitzWith_one`,
  `Papers.arxiv_2111_15099.ttcStepMap_eq_lineMap_of_sub_eq_dist`,
  `Papers.arxiv_2111_15099.isMinOn_unique_advRegObjective_of_sub_eq_dist`.
- `Papers.arxiv_2111_15099.ae_isMinOn_unique_advRegObjective`,
  `Papers.arxiv_2111_15099.ae_existsUnique_isMinOn_advRegObjective`,
  `Papers.arxiv_2111_15099.ae_isMinOn_unique_advRegObjective_of_isCompact`,
  `Papers.arxiv_2111_15099.ae_existsUnique_isMinOn_advRegObjective_of_isCompact`.
- `Papers.arxiv_2111_15099.lebesgue_Icc_advRegObjective_witness`,
  `Papers.arxiv_2111_15099.lebesgue_Icc_advRegObjective_sharpness_witness`.

## Source correspondence

- `TTC.tex` (`arXiv:2111.15099v1`):
  -  (`TTC.tex:443-445`): `advRegObjective`, `advRegObjective_def`,
    `advRegObjective_apply`, `advRegObjective_self`.
  -  (`TTC.tex:447-453`, proof in Appendix A, `TTC.tex:895-909`):
    `isMinOn_unique_advRegObjective_of_sub_eq_dist`, `ae_isMinOn_unique_advRegObjective`,
    `ae_existsUnique_isMinOn_advRegObjective`, `ae_isMinOn_unique_advRegObjective_of_isCompact`,
    `ae_existsUnique_isMinOn_advRegObjective_of_isCompact`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Gradient

namespace Papers.arxiv_2111_15099

/-! ### 1. Variational denoising objective -/

section Objective

variable {E : Type*} [NormedAddCommGroup E]

/-- Variational adversarial regularization objective `(1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 + η * u₀ x`,
evaluated at candidate point `x` for noisy observation `x₀`, potential `u₀`, and regularization
parameter `η`. -/
def advRegObjective (u₀ : E → ℝ) (η : ℝ) (x₀ x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 + η * u₀ x

/-- Equational unfolding of `advRegObjective`. -/
theorem advRegObjective_def (u₀ : E → ℝ) (η : ℝ) (x₀ : E) :
    advRegObjective u₀ η x₀ = fun x ↦ (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 + η * u₀ x :=
  rfl

/-- Pointwise evaluation formula for `advRegObjective`. -/
@[simp, grind =]
theorem advRegObjective_apply (u₀ : E → ℝ) (η : ℝ) (x₀ x : E) :
    advRegObjective u₀ η x₀ x = (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 + η * u₀ x :=
  rfl

/-- At `x = x₀`, the quadratic fidelity term vanishes and `advRegObjective` equals `η * u₀ x₀`.
-/
theorem advRegObjective_self (u₀ : E → ℝ) (η : ℝ) (x₀ : E) :
    advRegObjective u₀ η x₀ x₀ = η * u₀ x₀ := by
  simp

end Objective

/-! ### 2. Pointwise deterministic core on a saturated segment -/

section DeterministicLowerBound

variable {E : Type*} [NormedAddCommGroup E]

/-- Algebraic decomposition of `advRegObjective u₀ η x₀ x - (η * u₀ x₀ - (1 / 2 : ℝ) * η ^ 2)`
into a nonnegative quadratic radial mismatch term and a `1`-Lipschitz deficit term. -/
theorem advRegObjective_sub_opt_eq (u₀ : E → ℝ) (η : ℝ) (x₀ x : E) :
    advRegObjective u₀ η x₀ x - (η * u₀ x₀ - (1 / 2 : ℝ) * η ^ 2) =
      (1 / 2 : ℝ) * (‖x - x₀‖ - η) ^ 2 + η * (u₀ x - u₀ x₀ + ‖x - x₀‖) := by
  rw [advRegObjective_apply]
  ring

/-- Global lower bound on `advRegObjective`: if `u₀` is globally `1`-Lipschitz and `0 ≤ η`, then
`η * u₀ x₀ - (1 / 2 : ℝ) * η ^ 2 ≤ advRegObjective u₀ η x₀ x` for every `x : E`. -/
theorem opt_le_advRegObjective_of_lipschitzWith_one {u₀ : E → ℝ} (hu₀ : LipschitzWith 1 u₀)
    {η : ℝ} (hη₀ : 0 ≤ η) (x₀ x : E) :
    η * u₀ x₀ - (1 / 2 : ℝ) * η ^ 2 ≤ advRegObjective u₀ η x₀ x := by
  have hlip : u₀ x₀ - u₀ x ≤ ‖x - x₀‖ := by
    have hd := hu₀.dist_le_mul x₀ x
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, norm_sub_rev] at hd
    exact (le_abs_self _).trans hd
  have hterm1 : 0 ≤ (1 / 2 : ℝ) * (‖x - x₀‖ - η) ^ 2 := by positivity
  have hterm2 : 0 ≤ η * (u₀ x - u₀ x₀ + ‖x - x₀‖) := mul_nonneg hη₀ (by linarith)
  linarith [advRegObjective_sub_opt_eq u₀ η x₀ x]

private lemma norm_sub_eq_and_sub_eq_dist_of_advRegObjective_le {u₀ : E → ℝ}
    (hu₀ : LipschitzWith 1 u₀) {η : ℝ} (hη₀ : 0 ≤ η) {x₀ x : E}
    (hle : advRegObjective u₀ η x₀ x ≤ η * u₀ x₀ - (1 / 2 : ℝ) * η ^ 2) :
    ‖x - x₀‖ = η ∧ (η ≠ 0 → u₀ x₀ - u₀ x = dist x₀ x) := by
  have hlip : u₀ x₀ - u₀ x ≤ ‖x - x₀‖ := by
    have hd := hu₀.dist_le_mul x₀ x
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, norm_sub_rev] at hd
    exact (le_abs_self _).trans hd
  have hterm1 : 0 ≤ (1 / 2 : ℝ) * (‖x - x₀‖ - η) ^ 2 := by positivity
  have hterm2 : 0 ≤ η * (u₀ x - u₀ x₀ + ‖x - x₀‖) := mul_nonneg hη₀ (by linarith)
  have hid := advRegObjective_sub_opt_eq u₀ η x₀ x
  have hsq0 : (‖x - x₀‖ - η) ^ 2 = 0 := by nlinarith
  have hnorm : ‖x - x₀‖ = η := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
  refine ⟨hnorm, fun hη_ne ↦ ?_⟩
  have hmul0 : η * (u₀ x - u₀ x₀ + ‖x - x₀‖) = 0 := by linarith
  have h0 : u₀ x - u₀ x₀ + ‖x - x₀‖ = 0 := (mul_eq_zero.1 hmul0).resolve_left hη_ne
  rw [dist_eq_norm, norm_sub_rev]
  linarith

end DeterministicLowerBound

section DeterministicCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Along a saturated segment `(x₀, y₀)` of a globally `1`-Lipschitz potential `u₀`, if `u₀` is
differentiable at `x₀`, then `ttcStepMap u₀ η x₀` is the affine interpolation
`(1 - η / ‖x₀ - y₀‖) • x₀ + (η / ‖x₀ - y₀‖) • y₀`. -/
theorem ttcStepMap_eq_lineMap_of_sub_eq_dist {u₀ : E → ℝ} (hu₀ : LipschitzWith 1 u₀)
    {x₀ y₀ : E} (hne : x₀ ≠ y₀) (hsat : u₀ x₀ - u₀ y₀ = dist x₀ y₀)
    (hdiff : DifferentiableAt ℝ u₀ x₀) (η : ℝ) :
    ttcStepMap u₀ η x₀ =
      (1 - η / ‖x₀ - y₀‖) • x₀ + (η / ‖x₀ - y₀‖) • y₀ := by
  have hgrad : ∇ u₀ x₀ = (‖x₀ - y₀‖)⁻¹ • (x₀ - y₀) :=
    gradient_eq_of_mem_segment_of_differentiableAt hu₀ hne hsat
      (left_mem_segment ℝ x₀ y₀) hdiff
  rw [ttcStepMap_eq_sub, hgrad, smul_smul, ← div_eq_mul_inv]
  module

/-- **Pointwise deterministic variational characterization on a saturated segment**: if `u₀` is
globally `1`-Lipschitz and differentiable at `x₀ ∈ Ω`, `(x₀, y₀)` is a saturated segment with
endpoints in a convex set `Ω`, and `0 ≤ η ≤ dist x₀ y₀`, then `x₁ := ttcStepMap u₀ η x₀` lies
in `Ω`, attains `advRegObjective u₀ η x₀ x₁ = η * u₀ x₀ - (1 / 2 : ℝ) * η ^ 2`, globally
minimizes `advRegObjective u₀ η x₀` on `Ω` (and on all of `E`), and is the unique global
minimizer on `E` (hence on `Ω`). -/
theorem isMinOn_unique_advRegObjective_of_sub_eq_dist {u₀ : E → ℝ} {Ω : Set E} {η : ℝ}
    {x₀ y₀ : E} (hu₀ : LipschitzWith 1 u₀) (hΩ : Convex ℝ Ω) (hx₀ : x₀ ∈ Ω) (hy₀ : y₀ ∈ Ω)
    (hne : x₀ ≠ y₀) (hsat : u₀ x₀ - u₀ y₀ = dist x₀ y₀) (hη₀ : 0 ≤ η)
    (hη_le : η ≤ dist x₀ y₀) (hdiff : DifferentiableAt ℝ u₀ x₀) :
    ttcStepMap u₀ η x₀ ∈ Ω ∧
      advRegObjective u₀ η x₀ (ttcStepMap u₀ η x₀) = η * u₀ x₀ - (1 / 2 : ℝ) * η ^ 2 ∧
      IsMinOn (advRegObjective u₀ η x₀) Ω (ttcStepMap u₀ η x₀) ∧
      (∀ x : E, advRegObjective u₀ η x₀ (ttcStepMap u₀ η x₀) ≤ advRegObjective u₀ η x₀ x) ∧
      (∀ x : E, advRegObjective u₀ η x₀ x ≤ advRegObjective u₀ η x₀ (ttcStepMap u₀ η x₀) →
        x = ttcStepMap u₀ η x₀) := by
  let x₁ : E := ttcStepMap u₀ η x₀
  let d : ℝ := ‖x₀ - y₀‖
  let t : ℝ := η / d
  have hd_pos : 0 < d := norm_sub_pos_iff.2 hne
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hη₀ hd_pos.le, (div_le_one hd_pos).2 ?_⟩
    simpa [d, dist_eq_norm] using hη_le
  have hx₁_line : x₁ = (1 - t) • x₀ + t • y₀ :=
    ttcStepMap_eq_lineMap_of_sub_eq_dist hu₀ hne hsat hdiff η
  have hx₁_mem : x₁ ∈ Ω := by
    rw [hx₁_line]
    exact hΩ hx₀ hy₀ (sub_nonneg.2 ht_mem.2) ht_mem.1 (sub_add_cancel 1 t)
  have hgrad : ∇ u₀ x₀ = d⁻¹ • (x₀ - y₀) :=
    gradient_eq_of_mem_segment_of_differentiableAt hu₀ hne hsat
      (left_mem_segment ℝ x₀ y₀) hdiff
  have hgrad_norm : ‖∇ u₀ x₀‖ = 1 := by
    rw [hgrad]
    exact norm_smul_inv_norm (sub_ne_zero.2 hne)
  have hstep_norm : ‖x₁ - x₀‖ = η := by
    dsimp [x₁]
    rw [ttcStepMap_eq_sub, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη₀,
      hgrad_norm, mul_one]
  have hu₁ : u₀ x₁ = u₀ x₀ - η := by
    rw [hx₁_line, lineMap_eq_of_lipschitzWith_one_sub_eq_dist hu₀ hsat ht_mem]
    have hdrop : u₀ x₀ - u₀ y₀ = d := hsat.trans (dist_eq_norm x₀ y₀)
    have hmul : t * (u₀ x₀ - u₀ y₀) = η := by
      dsimp [t]
      rw [hdrop, div_mul_cancel₀ _ hd_pos.ne']
    linarith
  have hval : advRegObjective u₀ η x₀ x₁ = η * u₀ x₀ - (1 / 2 : ℝ) * η ^ 2 := by
    rw [advRegObjective_apply, hstep_norm, hu₁]
    ring
  have hglobal : ∀ x : E, advRegObjective u₀ η x₀ x₁ ≤ advRegObjective u₀ η x₀ x := by
    intro x
    rw [hval]
    exact opt_le_advRegObjective_of_lipschitzWith_one hu₀ hη₀ x₀ x
  have hmin : IsMinOn (advRegObjective u₀ η x₀) Ω x₁ :=
    isMinOn_iff.2 fun x _ ↦ hglobal x
  refine ⟨hx₁_mem, hval, hmin, hglobal, fun x hle ↦ ?_⟩
  rw [hval] at hle
  obtain ⟨hnorm, hsat_x⟩ := norm_sub_eq_and_sub_eq_dist_of_advRegObjective_le hu₀ hη₀ hle
  rcases eq_or_lt_of_le hη₀ with rfl | hη_pos
  · have hx0 : x = x₀ := sub_eq_zero.1 (norm_eq_zero.1 hnorm)
    rw [hx0, ttcStepMap_zero]
  · have hsat' : u₀ x₀ - u₀ x = dist x₀ x := hsat_x hη_pos.ne'
    have hnorm_pos : 0 < ‖x - x₀‖ := hnorm.symm ▸ hη_pos
    have hne' : x₀ ≠ x := (sub_ne_zero.1 (norm_pos_iff.1 hnorm_pos)).symm
    have hgrad' : ∇ u₀ x₀ = (‖x₀ - x‖)⁻¹ • (x₀ - x) := by
      have h := eq_unitVec_of_hasGradientAt_of_sub_eq_dist hu₀ hne' hsat'
        (left_mem_Icc.2 zero_le_one) (by simpa using hdiff.hasGradientAt)
      exact h
    have hdist_eq : ‖x₀ - x‖ = η := by
      rw [norm_sub_rev]
      exact hnorm
    rw [ttcStepMap_eq_sub, hgrad', hdist_eq, smul_smul, mul_inv_cancel₀ hη_pos.ne', one_smul]
    module

end DeterministicCore

/-! ### 3. Almost-everywhere equivalence to one step of TTC -/

section Equivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Equivalence of adversarial regularization and one step of TTC**: if `Ω` is measurable and
convex, `μ` and `ν` are concentrated on `Ω` with `μ` a probability measure having `μ ≪ volume`
and finite first moments, `u₀` is a `1`-Wasserstein Kantorovich potential from `μ` to `ν`, `T₀` is
an optimal transport map for `(μ, ν)`, and `0 ≤ η < minTransportLength Ω μ T₀`, then for
`μ`-almost every `x₀`, `ttcStepMap u₀ η x₀` lies in `Ω` and is the unique minimizer of
`advRegObjective u₀ η x₀` on `Ω`. -/
theorem ae_isMinOn_unique_advRegObjective {Ω : Set E} {μ ν : Measure E} [IsProbabilityMeasure μ]
    {u₀ : E → ℝ} {T₀ : E → E} {η : ℝ} (hΩ_conv : Convex ℝ Ω) (hΩ_meas : MeasurableSet Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hμ_mom : TauCeti.HasFiniteMoment 1 μ) (hν_mom : TauCeti.HasFiniteMoment 1 ν)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η) (hη : η < minTransportLength Ω μ T₀) :
    ∀ᵐ x₀ ∂μ,
      ttcStepMap u₀ η x₀ ∈ Ω ∧
        IsMinOn (advRegObjective u₀ η x₀) Ω (ttcStepMap u₀ η x₀) ∧
        ∀ x ∈ Ω, IsMinOn (advRegObjective u₀ η x₀) Ω x → x = ttcStepMap u₀ η x₀ := by
  have : IsProbabilityMeasure ν := by
    rw [← hT₀.map_eq]
    infer_instance
  have hx_mem : ∀ᵐ x₀ ∂μ, x₀ ∈ Ω := ae_iff.2 hμΩ
  have hT_mem : ∀ᵐ x₀ ∂μ, T₀ x₀ ∈ Ω := by
    rw [ae_iff]
    change μ (T₀ ⁻¹' Ωᶜ) = 0
    rw [← Measure.map_apply_of_aemeasurable hT₀.aemeasurable hΩ_meas.compl, hT₀.map_eq, hνΩ]
  have hlen : ∀ᵐ x₀ ∂μ, minTransportLength Ω μ T₀ ≤ dist x₀ (T₀ x₀) :=
    ae_minTransportLength_le_dist_of_ae_mem hμΩ
  have hsat : ∀ᵐ x₀ ∂μ, u₀ x₀ - u₀ (T₀ x₀) = dist x₀ (T₀ x₀) :=
    ae_sub_eq_dist_of_isKantorovichOptimalTransportMap hμ_mom hν_mom hu₀ hT₀
  have hdiff : ∀ᵐ x₀ ∂μ, DifferentiableAt ℝ u₀ x₀ :=
    hμ_ac.ae_le hu₀.1.ae_differentiableAt
  filter_upwards [hx_mem, hT_mem, hlen, hsat, hdiff] with x₀ hx₀ hTx₀ hx_len hx_sat hx_diff
  have hdist_gt : η < dist x₀ (T₀ x₀) := hη.trans_le hx_len
  have hdist_pos : 0 < dist x₀ (T₀ x₀) := hη₀.trans_lt hdist_gt
  have hne : x₀ ≠ T₀ x₀ := dist_pos.1 hdist_pos
  obtain ⟨hx₁_mem, _, hx₁_min, _, hx₁_uniq⟩ :=
    isMinOn_unique_advRegObjective_of_sub_eq_dist hu₀.1 hΩ_conv hx₀ hTx₀ hne hx_sat hη₀
      hdist_gt.le hx_diff
  exact ⟨hx₁_mem, hx₁_min, fun x _ hxmin ↦ hx₁_uniq x (hxmin hx₁_mem)⟩

/-- `ExistsUnique` form of `ae_isMinOn_unique_advRegObjective`: under the same hypotheses,
`μ`-almost everywhere there exists a unique minimizer of `advRegObjective u₀ η x₀` on `Ω`. -/
theorem ae_existsUnique_isMinOn_advRegObjective {Ω : Set E} {μ ν : Measure E}
    [IsProbabilityMeasure μ] {u₀ : E → ℝ} {T₀ : E → E} {η : ℝ} (hΩ_conv : Convex ℝ Ω)
    (hΩ_meas : MeasurableSet Ω) (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hμ_mom : TauCeti.HasFiniteMoment 1 μ) (hν_mom : TauCeti.HasFiniteMoment 1 ν)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η) (hη : η < minTransportLength Ω μ T₀) :
    ∀ᵐ x₀ ∂μ, ∃! x, x ∈ Ω ∧ IsMinOn (advRegObjective u₀ η x₀) Ω x := by
  filter_upwards [ae_isMinOn_unique_advRegObjective hΩ_conv hΩ_meas hμΩ hνΩ hμ_ac hμ_mom hν_mom
    hu₀ hT₀ hη₀ hη] with x₀ ⟨hx₁, hmin, huniq⟩
  exact ⟨ttcStepMap u₀ η x₀, ⟨hx₁, hmin⟩, fun x ⟨hx, hxmin⟩ ↦ huniq x hx hxmin⟩

/-- Compact-convex domain specialization of `ae_isMinOn_unique_advRegObjective`: measurability of
`Ω` and finite first moments of `μ` and `ν` follow automatically from `IsCompact Ω` and
concentration on `Ω`. -/
theorem ae_isMinOn_unique_advRegObjective_of_isCompact {Ω : Set E} {μ ν : Measure E}
    [IsProbabilityMeasure μ] {u₀ : E → ℝ} {T₀ : E → E} {η : ℝ} (hΩ_conv : Convex ℝ Ω)
    (hΩ_comp : IsCompact Ω) (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η) (hη : η < minTransportLength Ω μ T₀) :
    ∀ᵐ x₀ ∂μ,
      ttcStepMap u₀ η x₀ ∈ Ω ∧
        IsMinOn (advRegObjective u₀ η x₀) Ω (ttcStepMap u₀ η x₀) ∧
        ∀ x ∈ Ω, IsMinOn (advRegObjective u₀ η x₀) Ω x → x = ttcStepMap u₀ η x₀ := by
  have : IsProbabilityMeasure ν := by
    rw [← hT₀.map_eq]
    infer_instance
  have hΩ_meas : MeasurableSet Ω := hΩ_comp.isClosed.measurableSet
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ := hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hμΩ
  have hν_mom : TauCeti.HasFiniteMoment 1 ν := hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hνΩ
  exact ae_isMinOn_unique_advRegObjective hΩ_conv hΩ_meas hμΩ hνΩ hμ_ac hμ_mom hν_mom hu₀ hT₀ hη₀ hη

/-- Compact-convex `ExistsUnique` specialization of `ae_existsUnique_isMinOn_advRegObjective`. -/
theorem ae_existsUnique_isMinOn_advRegObjective_of_isCompact {Ω : Set E} {μ ν : Measure E}
    [IsProbabilityMeasure μ] {u₀ : E → ℝ} {T₀ : E → E} {η : ℝ} (hΩ_conv : Convex ℝ Ω)
    (hΩ_comp : IsCompact Ω) (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η) (hη : η < minTransportLength Ω μ T₀) :
    ∀ᵐ x₀ ∂μ, ∃! x, x ∈ Ω ∧ IsMinOn (advRegObjective u₀ η x₀) Ω x := by
  filter_upwards [ae_isMinOn_unique_advRegObjective_of_isCompact hΩ_conv hΩ_comp hμΩ hνΩ hμ_ac
    hu₀ hT₀ hη₀ hη] with x₀ ⟨hx₁, hmin, huniq⟩
  exact ⟨ttcStepMap u₀ η x₀, ⟨hx₁, hmin⟩, fun x ⟨hx, hxmin⟩ ↦ huniq x hx hxmin⟩

end Equivalence

/-! ### 4. Concrete non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

private lemma gradient_neg_id_real (x : ℝ) : ∇ (fun y : ℝ ↦ -y) x = -1 := by
  rw [gradient_eq_deriv']
  exact (hasDerivAt_neg x).deriv

private lemma ttcStepMap_neg_id_real (η x₀ : ℝ) :
    ttcStepMap (fun y : ℝ ↦ -y) η x₀ = x₀ + η := by
  rw [ttcStepMap_eq_sub, gradient_neg_id_real, smul_eq_mul]
  ring

private lemma lebesgue_Icc_supp_and_minTransportLength :
    let Ω : Set ℝ := Icc (0 : ℝ) 3
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Icc (2 : ℝ) 3)
    let T₀ : ℝ → ℝ := fun x ↦ x + 2
    IsProbabilityMeasure μ ∧ μ Ωᶜ = 0 ∧ ν Ωᶜ = 0 ∧ minTransportLength Ω μ T₀ = 2 := by
  intro Ω μ ν T₀
  obtain ⟨hμ_prob, _, hμ_supp01, _, _, _, _, _⟩ := lebesgue_Icc_transport_direction_witness
  have hμΩ : μ Ωᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (Icc_subset_Icc le_rfl (by norm_num))) hμ_supp01
  have hνΩ : ν Ωᶜ = 0 := by
    rw [show ν Ωᶜ = volume (Ωᶜ ∩ Icc (2 : ℝ) 3) from
      Measure.restrict_apply measurableSet_Icc.compl]
    have hempty : Ωᶜ ∩ Icc (2 : ℝ) 3 = ∅ := by
      ext x
      simp only [Ω, mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hnot hx2 hx3
      exact hnot (by linarith) hx3
    rw [hempty, measure_empty]
  have hμΩ_ne : μ Ω ≠ 0 := by
    have huniv : μ Ω + μ Ωᶜ = μ univ := measure_add_measure_compl measurableSet_Icc
    rw [hμΩ, add_zero, measure_univ] at huniv
    rw [huniv]
    exact one_ne_zero
  have hle : 2 ≤ minTransportLength Ω μ T₀ := by
    refine le_minTransportLength hμΩ_ne ?_
    have hempty : {x ∈ Ω | dist x (T₀ x) < 2} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt, T₀,
        Real.dist_eq, show x - (x + 2) = -2 by ring, abs_neg]
      intro _
      norm_num
    rw [hempty, measure_empty]
  have hge : minTransportLength Ω μ T₀ ≤ 2 := by
    obtain ⟨x, hx⟩ := (ae_minTransportLength_le_dist_of_ae_mem hμΩ).exists
    have hdist : dist x (T₀ x) = 2 := by
      simp [T₀]
    exact hx.trans_eq hdist
  exact ⟨hμ_prob, hμΩ, hνΩ, le_antisymm hge hle⟩

/-- Concrete non-vacuity witness on `ℝ`: on `Ω = Icc 0 3` with `μ = volume.restrict (Icc 0 1)`,
`ν = volume.restrict (Icc 2 3)`, `T₀ x = x + 2`, `u₀ x = -x`, and `η = 1 / 2`, every hypothesis of
`ae_isMinOn_unique_advRegObjective_of_isCompact` holds (`minTransportLength Ω μ T₀ = 2`), and for
`μ`-almost every `x₀`, `x₀ + 1 / 2` uniquely minimizes `advRegObjective u₀ (1 / 2) x₀` on `Ω`. -/
theorem lebesgue_Icc_advRegObjective_witness :
    let Ω : Set ℝ := Icc (0 : ℝ) 3
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Icc (2 : ℝ) 3)
    let T₀ : ℝ → ℝ := fun x ↦ x + 2
    let u₀ : ℝ → ℝ := fun x ↦ -x
    let η : ℝ := 1 / 2
    Convex ℝ Ω ∧ IsCompact Ω ∧ μ Ωᶜ = 0 ∧ ν Ωᶜ = 0 ∧ μ ≪ volume ∧
      IsOneWassersteinKantorovichPotential μ ν u₀ ∧
      TauCeti.IsKantorovichOptimalTransportMap (fun z : ℝ × ℝ ↦ edist z.1 z.2) μ ν T₀ ∧
      minTransportLength Ω μ T₀ = 2 ∧ η < minTransportLength Ω μ T₀ ∧
      ∀ᵐ x₀ ∂μ,
        x₀ + 1 / 2 ∈ Ω ∧
          IsMinOn (advRegObjective u₀ η x₀) Ω (x₀ + 1 / 2) ∧
          ∀ x ∈ Ω, IsMinOn (advRegObjective u₀ η x₀) Ω x → x = x₀ + 1 / 2 := by
  intro Ω μ ν T₀ u₀ η
  obtain ⟨_, hμ_ac, _, _, _, hu₀, hT₀, _⟩ := lebesgue_Icc_transport_direction_witness
  obtain ⟨hμ_prob, hμΩ, hνΩ, hlen⟩ := lebesgue_Icc_supp_and_minTransportLength
  have hΩ_conv : Convex ℝ Ω := convex_Icc 0 3
  have hΩ_comp : IsCompact Ω := isCompact_Icc
  have hη₀ : 0 ≤ η := by norm_num [η]
  have hη : η < minTransportLength Ω μ T₀ := by rw [hlen]; norm_num [η]
  have hae := ae_isMinOn_unique_advRegObjective_of_isCompact hΩ_conv hΩ_comp hμΩ hνΩ hμ_ac hu₀ hT₀
    hη₀ hη
  refine ⟨hΩ_conv, hΩ_comp, hμΩ, hνΩ, hμ_ac, hu₀, hT₀, hlen, hη, ?_⟩
  filter_upwards [hae] with x₀ hx₀
  simpa only [ttcStepMap_neg_id_real] using hx₀

private lemma ae_pos_of_restrict_Icc :
    ∀ᵐ x₀ ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)), 0 < x₀ := by
  rw [ae_iff]
  have hinter : {x : ℝ | ¬ 0 < x} ∩ Icc (0 : ℝ) 1 ⊆ {(0 : ℝ)} := by
    intro x ⟨hx_le, _, _⟩
    simp only [mem_singleton_iff]
    linarith [not_lt.1 hx_le]
  have hmeas : MeasurableSet {x : ℝ | ¬ 0 < x} :=
    (measurableSet_lt measurable_const measurable_id).compl
  rw [Measure.restrict_apply hmeas]
  exact measure_mono_null hinter (measure_singleton 0)

private lemma ae_lt_one_of_restrict_Icc :
    ∀ᵐ x₀ ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)), x₀ < 1 := by
  rw [ae_iff]
  have hinter : {x : ℝ | ¬ x < 1} ∩ Icc (0 : ℝ) 1 ⊆ {(1 : ℝ)} := by
    intro x ⟨hx_ge, _, _⟩
    simp only [mem_singleton_iff]
    linarith [not_lt.1 hx_ge]
  have hmeas : MeasurableSet {x : ℝ | ¬ x < 1} :=
    (measurableSet_lt measurable_id measurable_const).compl
  rw [Measure.restrict_apply hmeas]
  exact measure_mono_null hinter (measure_singleton 1)

private lemma not_ae_mem_of_ae_not_mem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {p : α → Prop} (h : ∀ᵐ x ∂μ, ¬ p x) :
    ¬ (∀ᵐ x ∂μ, p x) := by
  intro hp
  obtain ⟨_, h1, h2⟩ := (hp.and h).exists
  exact h2 h1

/-- Sharpness witness for `η < minTransportLength Ω μ T₀` and `0 ≤ η` on `ℝ`: on the same domain,
measures, potential `u₀ x = -x`, and optimal map `T₀ x = x + 2` as
`lebesgue_Icc_advRegObjective_witness` (where `minTransportLength Ω μ T₀ = 2`):
1. For `η = 3` (`0 ≤ η`, violating `η < 2`), `ttcStepMap u₀ 3 x₀ ∉ Ω` holds `μ`-almost
   everywhere, while `3 ∈ Ω` is the `μ`-almost-everywhere unique minimizer on `Ω`.
2. For `η = -1` (`η < 2`, violating `0 ≤ η`), `ttcStepMap u₀ (-1) x₀ ∉ Ω` holds `μ`-almost
   everywhere, and at `x₀ = 0` the unique minimizer on `Ω` is `0` while
   `ttcStepMap u₀ (-1) 0 = -1 ∉ Ω`. -/
theorem lebesgue_Icc_advRegObjective_sharpness_witness :
    let Ω : Set ℝ := Icc (0 : ℝ) 3
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Icc (2 : ℝ) 3)
    let u₀ : ℝ → ℝ := fun x ↦ -x
    let T₀ : ℝ → ℝ := fun x ↦ x + 2
    Convex ℝ Ω ∧ IsCompact Ω ∧ μ Ωᶜ = 0 ∧ ν Ωᶜ = 0 ∧ μ ≪ volume ∧
      IsOneWassersteinKantorovichPotential μ ν u₀ ∧
      TauCeti.IsKantorovichOptimalTransportMap (fun z : ℝ × ℝ ↦ edist z.1 z.2) μ ν T₀ ∧
      minTransportLength Ω μ T₀ = 2 ∧
      (0 ≤ (3 : ℝ) ∧ ¬ ((3 : ℝ) < minTransportLength Ω μ T₀) ∧
        (∀ᵐ x₀ ∂μ, ttcStepMap u₀ 3 x₀ ∉ Ω) ∧
        ¬ (∀ᵐ x₀ ∂μ, ttcStepMap u₀ 3 x₀ ∈ Ω) ∧
        ∀ᵐ x₀ ∂μ,
          3 ∈ Ω ∧ IsMinOn (advRegObjective u₀ 3 x₀) Ω 3 ∧
            ∀ x ∈ Ω, IsMinOn (advRegObjective u₀ 3 x₀) Ω x → x = 3) ∧
      ((-1 : ℝ) < minTransportLength Ω μ T₀ ∧ ¬ (0 ≤ (-1 : ℝ)) ∧
        (∀ᵐ x₀ ∂μ, ttcStepMap u₀ (-1) x₀ ∉ Ω) ∧
        ¬ (∀ᵐ x₀ ∂μ, ttcStepMap u₀ (-1) x₀ ∈ Ω) ∧
        0 ∈ Ω ∧ IsMinOn (advRegObjective u₀ (-1) 0) Ω 0 ∧
          (∀ x ∈ Ω, IsMinOn (advRegObjective u₀ (-1) 0) Ω x → x = 0) ∧
          ttcStepMap u₀ (-1) 0 = -1 ∧ ttcStepMap u₀ (-1) 0 ∉ Ω) := by
  intro Ω μ ν u₀ T₀
  obtain ⟨_, hμ_ac, _, _, _, hu₀, hT₀, _⟩ := lebesgue_Icc_transport_direction_witness
  obtain ⟨hμ_prob, hμΩ, hνΩ, hlen⟩ := lebesgue_Icc_supp_and_minTransportLength
  have hout3 : ∀ᵐ x₀ ∂μ, ttcStepMap u₀ 3 x₀ ∉ Ω := by
    filter_upwards [ae_pos_of_restrict_Icc] with x₀ hx₀
    rw [ttcStepMap_neg_id_real]
    intro hmem
    linarith [hmem.2]
  have hmin3 : ∀ᵐ x₀ ∂μ,
      3 ∈ Ω ∧ IsMinOn (advRegObjective u₀ 3 x₀) Ω 3 ∧
        ∀ x ∈ Ω, IsMinOn (advRegObjective u₀ 3 x₀) Ω x → x = 3 := by
    filter_upwards [ae_pos_of_restrict_Icc] with x₀ hx₀
    refine ⟨⟨by norm_num, le_rfl⟩, isMinOn_iff.2 fun x hx ↦ ?_, fun x hx hxmin ↦ ?_⟩
    · have hdiff : advRegObjective u₀ 3 x₀ x - advRegObjective u₀ 3 x₀ 3 =
          (3 - x) * ((3 - x) / 2 + x₀) := by
        simp only [advRegObjective_apply, u₀, Real.norm_eq_abs, sq_abs]
        ring
      have hnn : 0 ≤ (3 - x) * ((3 - x) / 2 + x₀) :=
        mul_nonneg (sub_nonneg.2 hx.2) (by linarith [hx.2])
      linarith
    · have hle : advRegObjective u₀ 3 x₀ x ≤ advRegObjective u₀ 3 x₀ 3 :=
        hxmin ⟨by norm_num, le_rfl⟩
      have hdiff : advRegObjective u₀ 3 x₀ x - advRegObjective u₀ 3 x₀ 3 =
          (3 - x) * ((3 - x) / 2 + x₀) := by
        simp only [advRegObjective_apply, u₀, Real.norm_eq_abs, sq_abs]
        ring
      have hprod_le : (3 - x) * ((3 - x) / 2 + x₀) ≤ 0 := by linarith
      have hpos_fac : 0 < (3 - x) / 2 + x₀ := by linarith [hx.2]
      have h3le : 3 - x ≤ 0 := nonpos_of_mul_nonpos_left hprod_le hpos_fac
      linarith [hx.2]
  have houtNeg : ∀ᵐ x₀ ∂μ, ttcStepMap u₀ (-1) x₀ ∉ Ω := by
    filter_upwards [ae_lt_one_of_restrict_Icc] with x₀ hx₀
    rw [ttcStepMap_neg_id_real]
    intro hmem
    linarith [hmem.1]
  have h0_mem : (0 : ℝ) ∈ Ω := ⟨le_rfl, by norm_num⟩
  have h0_min : IsMinOn (advRegObjective u₀ (-1) 0) Ω 0 := by
    refine isMinOn_iff.2 fun x hx ↦ ?_
    simp only [advRegObjective_apply, u₀, sub_zero, Real.norm_eq_abs, sq_abs, neg_zero,
      mul_zero, add_zero]
    nlinarith [hx.1]
  have h0_uniq : ∀ x ∈ Ω, IsMinOn (advRegObjective u₀ (-1) 0) Ω x → x = 0 := by
    intro x hx hxmin
    have hle : advRegObjective u₀ (-1) 0 x ≤ advRegObjective u₀ (-1) 0 0 := hxmin h0_mem
    have h0 : advRegObjective u₀ (-1) 0 0 = 0 := by simp [u₀]
    rw [h0] at hle
    simp only [advRegObjective_apply, u₀, sub_zero, Real.norm_eq_abs, sq_abs] at hle
    nlinarith [hx.1, sq_nonneg x]
  have hstep0 : ttcStepMap u₀ (-1) 0 = -1 := by
    rw [ttcStepMap_neg_id_real]
    norm_num
  have hstep0_out : ttcStepMap u₀ (-1) 0 ∉ Ω := by
    rw [hstep0]
    intro hmem
    linarith [hmem.1]
  refine ⟨convex_Icc 0 3, isCompact_Icc, hμΩ, hνΩ, hμ_ac, hu₀, hT₀, hlen,
    ⟨by norm_num, by rw [hlen]; norm_num, hout3, not_ae_mem_of_ae_not_mem hout3, hmin3⟩,
    ⟨by rw [hlen]; norm_num, by norm_num, houtNeg, not_ae_mem_of_ae_not_mem houtNeg,
      h0_mem, h0_min, h0_uniq, hstep0, hstep0_out⟩⟩

end Witnesses

end Papers.arxiv_2111_15099
