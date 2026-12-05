module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Renegar, Song Zhou, "A Different
   Perspective On The Stochastic Convex Feasibility Problem", arXiv:2108.12029,
   https://arxiv.org/abs/2108.12029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2108_12029.Growth

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Intended-Domain Witnesses and Stage-Sum Counterexample

This module provides two concrete intended-domain constructions on `EuclideanSpace ℝ (Fin 2)` for
the stochastic convex feasibility problem in Renegar and Zhou ("A Different Perspective On The
Stochastic Convex Feasibility Problem", `arXiv:2108.12029`), under standard Lean axioms:

1. `Papers.arxiv_2108_12029.intended_domain_witness_linear_and_quadratic`: a non-degenerate
   stochastic convex feasibility instance on `EuclideanSpace ℝ (Fin 2)` with a non-uniform
   probability measure on `Fin 2`, whose feasible region is the closed left unit half-disk
   `{ x | ‖x‖ ≤ 1 ∧ x 0 ≤ 0 }`, simultaneously satisfying global `2`-Lipschitzness, linear
   Hölderian growth (`d = 1`, `μ_g = 1 / 2`, `Δ = 1`), quadratic Hölderian growth (`d = 2`,
   `μ_g = 1 / 6`, `Δ = 1`), and all parameter hypotheses of the general, Hölderian-growth, and
   high-confidence Polyak feasibility theorems.
2. `Papers.arxiv_2108_12029.unaligned_dyadic_proof_step_counterexample`: an explicit convex
   feasibility instance on `EuclideanSpace ℝ (Fin 2)` over a three-atom probability space
   `Fin 3` satisfying every assumption of the Hölderian-growth and high-confidence theorems
   (`M = 1`, `dist₀ = 5`, `ε = 1`, `μ_g = 1 / 10`, `d = 2`, `Δ = 1 / 4`, `Γ = 1 / 5`, `L = 1`,
   `p = 1 / 5`), together with an explicit sample trajectory whose stage hitting times
   `k₀ = 0, k₁ = 1, k₂ = 2` for the unaligned forward dyadic schedule `dyadicLevel 1 5` yield a
   floored stage sum of `4 + 12 + 32 = 48 > 44 = p * growthIterBound 1 (1 / 10) 2 1 5 p`.

## Main declarations

* `Papers.arxiv_2108_12029.intended_domain_witness_linear_and_quadratic`: non-vacuity witness
  simultaneously satisfying linear and quadratic Hölderian growth and all theorem hypotheses.
* `Papers.arxiv_2108_12029.unaligned_dyadic_proof_step_counterexample`: genuine convex
  feasibility counterexample to the intermediate unaligned dyadic stage-sum inequality.

## Source correspondence

Read against `stochastic_convex_feasibility.tex`
(`arXiv:2108.12029v1`):

* Sections 2, 3, and 4 (``, ``, ``):
  `intended_domain_witness_linear_and_quadratic` establishes joint consistency of all hypotheses
  on a non-singleton proper feasible half-disk in `EuclideanSpace ℝ (Fin 2)`.
* Section 3 (``, unnumbered geometric-sum display following ``,
  `lines 260–266`) and Section 4 (``, ``):
  `unaligned_dyadic_proof_step_counterexample` exhibits a concrete convex feasibility trajectory
  violating the intermediate unaligned dyadic stage-sum bound (resolved by `alignedDyadicLevel`
  in `Papers.arxiv_2108_12029.Growth`).

## Formalization Notes

None on the theorem statements (``, ``, ``);
`unaligned_dyadic_proof_step_counterexample` constructs an explicit convex feasibility instance
refuting the intermediate unaligned dyadic stage-sum inequality (`lines 260–266`) of
`arXiv:2108.12029v1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Finset
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2108_12029

/-! ### Shared Euclidean plane and finite-measure helpers -/

section SharedHelpers

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private def vec2 (a b : ℝ) : E2 :=
  WithLp.toLp 2 ![a, b]

@[simp] private lemma vec2_zero (a b : ℝ) : (vec2 a b) 0 = a := rfl

@[simp] private lemma vec2_one (a b : ℝ) : (vec2 a b) 1 = b := rfl

private lemma euclidean2_norm_sq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma euclidean2_inner (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma vec2_norm_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [euclidean2_norm_sq, vec2_zero, vec2_one]

private lemma vec2_inner (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2 a₁ b₁, vec2 a₂ b₂⟫ = a₁ * a₂ + b₁ * b₂ := by
  rw [euclidean2_inner, vec2_zero, vec2_one, vec2_zero, vec2_one]

private lemma abs_coord0_le_norm (x : E2) : |x 0| ≤ ‖x‖ := by
  have hsq : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, euclidean2_norm_sq]
    linarith [sq_nonneg (x 1)]
  by_contra! hlt
  nlinarith [abs_nonneg (x 0), norm_nonneg x]

private lemma convexOn_univ_norm : ConvexOn ℝ Set.univ (norm : E2 → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc ‖a • x + b • y‖
      ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma convexOn_univ_max {f₁ f₂ : E2 → ℝ}
    (hf₁ : ConvexOn ℝ Set.univ f₁) (hf₂ : ConvexOn ℝ Set.univ f₂) :
    ConvexOn ℝ Set.univ (fun x ↦ max (f₁ x) (f₂ x)) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  exact max_le
    ((hf₁.2 hx hy ha hb hab).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
    ((hf₂.2 hx hy ha hb hab).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))

private lemma convexOn_univ_inner_left (u : E2) :
    ConvexOn ℝ Set.univ (fun x : E2 ↦ ⟪u, x⟫) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  dsimp only
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [smul_eq_mul, le_rfl]

private lemma abs_max_sub_max_le (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have ha12 : a₁ - a₂ ≤ max |a₁ - a₂| |b₁ - b₂| := (le_abs_self _).trans (le_max_left _ _)
  have hb12 : b₁ - b₂ ≤ max |a₁ - a₂| |b₁ - b₂| := (le_abs_self _).trans (le_max_right _ _)
  have ha21 : a₂ - a₁ ≤ max |a₁ - a₂| |b₁ - b₂| :=
    ((le_abs_self (a₂ - a₁)).trans_eq (abs_sub_comm a₂ a₁)).trans (le_max_left _ _)
  have hb21 : b₂ - b₁ ≤ max |a₁ - a₂| |b₁ - b₂| :=
    ((le_abs_self (b₂ - b₁)).trans_eq (abs_sub_comm b₂ b₁)).trans (le_max_right _ _)
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  refine ⟨max_le ?_ ?_, max_le ?_ ?_⟩
  · linarith [le_max_left a₂ b₂]
  · linarith [le_max_right a₂ b₂]
  · linarith [le_max_left a₁ b₁]
  · linarith [le_max_right a₁ b₁]

private lemma measurable_uncurry_fin {n : ℕ} {α : Type*} [MeasurableSpace α]
    {h : Fin n → E2 → α} (hh : ∀ ω, Measurable (h ω)) :
    Measurable (Function.uncurry h) := by
  intro s hs
  have hpre : Function.uncurry h ⁻¹' s =
      ⋃ ω : Fin n, ({ω} : Set (Fin n)) ×ˢ (h ω ⁻¹' s) := by
    ext ⟨ω, x⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun ω ↦ (measurableSet_singleton ω).prod (hh ω hs)

private lemma dirac_real_apply {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ω₀ : Ω) (s : Set Ω) [Decidable (ω₀ ∈ s)] :
    (Measure.dirac ω₀).real s = if ω₀ ∈ s then 1 else 0 := by
  by_cases h : ω₀ ∈ s
  · rw [ite_eq_left h, measureReal_def, Measure.dirac_apply_of_mem h, ENNReal.toReal_one]
  · rw [ite_eq_right h, measureReal_def, Measure.dirac_apply, Set.indicator_of_notMem h,
      ENNReal.toReal_zero]

private lemma smul_dirac_real {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (c : ℝ≥0∞) (_hc : c ≠ ⊤) (ω₀ : Ω) (s : Set Ω) [Decidable (ω₀ ∈ s)] :
    (c • Measure.dirac ω₀).real s = if ω₀ ∈ s then c.toReal else 0 := by
  rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
    dirac_real_apply]
  split_ifs
  · simp
  · simp

private lemma add_measure_real {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    (hμ : μ Set.univ ≠ ⊤) (hν : ν Set.univ ≠ ⊤) (s : Set Ω) :
    (μ + ν).real s = μ.real s + ν.real s := by
  rw [measureReal_def, add_apply, ENNReal.toReal_add
    (ne_top_of_le_ne_top hμ (measure_mono (Set.subset_univ s)))
    (ne_top_of_le_ne_top hν (measure_mono (Set.subset_univ s))),
    ← measureReal_def, ← measureReal_def]

end SharedHelpers

/-! ### Witness 1: Non-degenerate half-disk instance with linear and quadratic growth -/

section WitnessOne

private def witness1P : Measure (Fin 2) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac 1

private lemma witness1P_real (s : Set (Fin 2)) [DecidablePred (· ∈ s)] :
    witness1P.real s =
      (if (0 : Fin 2) ∈ s then 1 / 3 else 0) +
      (if (1 : Fin 2) ∈ s then 2 / 3 else 0) := by
  have hc0_ne : (1 / 3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hc1_ne : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have hμ0 : ((1 / 3 : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) Set.univ ≠ ⊤ := by
    simp [smul_apply]
  have hμ1 : ((2 / 3 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) Set.univ ≠ ⊤ := by
    rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact hc1_ne
  rw [witness1P, add_measure_real _ _ hμ0 hμ1 s,
    smul_dirac_real _ hc0_ne 0 s, smul_dirac_real _ hc1_ne 1 s]
  have hc0 : ((1 / 3 : ℝ≥0∞)).toReal = 1 / 3 := by simp
  have hc1 : ((2 / 3 : ℝ≥0∞)).toReal = 2 / 3 := by simp
  rw [hc0, hc1]

private lemma isProbabilityMeasure_witness1P : IsProbabilityMeasure witness1P := by
  refine ⟨?_⟩
  have hne : witness1P Set.univ ≠ ⊤ := by
    rw [witness1P, add_apply, smul_apply, smul_apply]
    simp [ENNReal.div_ne_top]
  rw [← ENNReal.ofReal_toReal hne, ← measureReal_def, witness1P_real]
  simp only [Set.mem_univ, ↓reduceIte]
  rw [show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, ENNReal.ofReal_one]

private def witness1F (ω : Fin 2) (x : E2) : ℝ :=
  if ω = 0 then max (‖x‖ - 1) (x 0) else max (‖x‖ - 1) (2 * x 0)

private lemma witness1F_zero (x : E2) : witness1F 0 x = max (‖x‖ - 1) (x 0) := rfl

private lemma witness1F_one (x : E2) : witness1F 1 x = max (‖x‖ - 1) (2 * x 0) := rfl

private def witness1GNorm (x : E2) : E2 :=
  if x = 0 then 0 else ‖x‖⁻¹ • x

private def witness1G (ω : Fin 2) (x : E2) : E2 :=
  if ω = 0 then
    if x 0 ≤ ‖x‖ - 1 then witness1GNorm x else vec2 1 0
  else
    if 2 * x 0 ≤ ‖x‖ - 1 then witness1GNorm x else (2 : ℝ) • vec2 1 0

private lemma witness1G_zero (x : E2) :
    witness1G 0 x = if x 0 ≤ ‖x‖ - 1 then witness1GNorm x else vec2 1 0 := rfl

private lemma witness1G_one (x : E2) :
    witness1G 1 x = if 2 * x 0 ≤ ‖x‖ - 1 then witness1GNorm x else (2 : ℝ) • vec2 1 0 := rfl

private def witness1X0 : E2 :=
  vec2 3 0

private lemma witness1F_convex (ω : Fin 2) : ConvexOn ℝ Set.univ (witness1F ω) := by
  have hnorm : ConvexOn ℝ Set.univ (fun x : E2 ↦ ‖x‖ - 1) := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hn := convexOn_univ_norm.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hn
    linarith
  have hx0 : ConvexOn ℝ Set.univ (fun x : E2 ↦ x 0) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, le_rfl]
  have h2x0 : ConvexOn ℝ Set.univ (fun x : E2 ↦ 2 * x 0) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  fin_cases ω <;> dsimp
  · rw [show witness1F 0 = fun x : E2 ↦ max (‖x‖ - 1) (x 0) from rfl]
    exact convexOn_univ_max hnorm hx0
  · rw [show witness1F 1 = fun x : E2 ↦ max (‖x‖ - 1) (2 * x 0) from rfl]
    exact convexOn_univ_max hnorm h2x0

private lemma witness1F_measurable : Measurable (Function.uncurry witness1F) := by
  refine measurable_uncurry_fin fun ω ↦ ?_
  have hcoord : Continuous (fun x : E2 ↦ x 0) := PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
  have hnorm : Continuous (fun x : E2 ↦ ‖x‖ - 1) := continuous_norm.sub continuous_const
  fin_cases ω <;> dsimp
  · rw [show witness1F 0 = fun x : E2 ↦ max (‖x‖ - 1) (x 0) from rfl]
    exact (hnorm.max hcoord).measurable
  · rw [show witness1F 1 = fun x : E2 ↦ max (‖x‖ - 1) (2 * x 0) from rfl]
    exact (hnorm.max (continuous_const.mul hcoord)).measurable

private lemma witness1GNorm_subgrad (x y : E2) :
    (‖x‖ - 1) + ⟪witness1GNorm x, y - x⟫ ≤ ‖y‖ - 1 := by
  by_cases hx : x = 0
  · subst hx
    simp only [witness1GNorm, ↓reduceIte, norm_zero, inner_zero_left, add_zero]
    linarith [norm_nonneg y]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
    simp only [witness1GNorm, ite_eq_right hx]
    rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hmul : ‖x‖⁻¹ * ⟪x, y⟫ ≤ ‖y‖ := by
      calc ‖x‖⁻¹ * ⟪x, y⟫
          ≤ ‖x‖⁻¹ * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hx_pos.le)
        _ = ‖y‖ := by field_simp
    have hsq : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp
    linarith

private lemma witness1G_mem_subdifferential (ω : Fin 2) (x : E2) :
    witness1G ω x ∈ TauCeti.subdifferential (innerₗ E2)
      (fun y ↦ (witness1F ω y : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro y
  rw [innerₗ_apply_apply, real_inner_comm]
  have he1 : ⟪vec2 1 0, y - x⟫ = y 0 - x 0 := by
    rw [euclidean2_inner, vec2_zero, vec2_one, PiLp.sub_apply, PiLp.sub_apply]
    ring
  fin_cases ω <;> dsimp
  · rw [witness1F_zero, witness1F_zero, witness1G_zero]
    split_ifs with hle
    · rw [max_eq_left hle]
      exact (witness1GNorm_subgrad x y).trans (le_max_left _ _)
    · rw [max_eq_right (lt_of_not_ge hle).le, he1]
      linarith [le_max_right (‖y‖ - 1) (y 0)]
  · rw [witness1F_one, witness1F_one, witness1G_one]
    split_ifs with hle
    · rw [max_eq_left hle]
      exact (witness1GNorm_subgrad x y).trans (le_max_left _ _)
    · rw [max_eq_right (lt_of_not_ge hle).le, real_inner_smul_left, he1]
      linarith [le_max_right (‖y‖ - 1) (2 * y 0)]

private lemma witness1G_measurable : Measurable (Function.uncurry witness1G) := by
  refine measurable_uncurry_fin fun ω ↦ ?_
  have hnorm : Measurable (fun x : E2 ↦ ‖x‖) := continuous_norm.measurable
  have hgnorm : Measurable witness1GNorm := by
    refine Measurable.ite
      (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
    exact hnorm.inv.smul measurable_id
  have hcoord : Measurable (fun x : E2 ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
  fin_cases ω <;> dsimp
  · rw [show witness1G 0 = fun x : E2 ↦
        if x 0 ≤ ‖x‖ - 1 then witness1GNorm x else vec2 1 0 from rfl]
    exact Measurable.ite (measurableSet_le hcoord (hnorm.sub measurable_const))
      hgnorm measurable_const
  · rw [show witness1G 1 = fun x : E2 ↦
        if 2 * x 0 ≤ ‖x‖ - 1 then witness1GNorm x else (2 : ℝ) • vec2 1 0 from rfl]
    exact Measurable.ite
      (measurableSet_le (measurable_const.mul hcoord) (hnorm.sub measurable_const))
      hgnorm measurable_const

private lemma mem_feasibleSet_witness1F_iff (x : E2) :
    x ∈ feasibleSet witness1F ↔ ‖x‖ ≤ 1 ∧ x 0 ≤ 0 := by
  rw [mem_feasibleSet_iff]
  constructor
  · intro h
    have h0 := h 0
    rw [witness1F_zero, max_le_iff] at h0
    exact ⟨by linarith [h0.1], h0.2⟩
  · rintro ⟨hn, hx0⟩ ω
    fin_cases ω <;> dsimp
    · rw [witness1F_zero, max_le_iff]
      exact ⟨by linarith, hx0⟩
    · rw [witness1F_one, max_le_iff]
      exact ⟨by linarith, by linarith⟩

private lemma witness1Z0_mem_nearestPts :
    (0 : E2) ∈ VariationalAnalysis.nearestPts (feasibleSet witness1F) witness1X0 := by
  rw [VariationalAnalysis.mem_nearestPts_iff]
  refine ⟨(mem_feasibleSet_witness1F_iff (0 : E2)).2 ⟨by simp, by simp⟩, fun z hz ↦ ?_⟩
  have hz0 : z 0 ≤ 0 := ((mem_feasibleSet_witness1F_iff z).1 hz).2
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖witness1X0 - 0‖ ^ 2 ≤ ‖witness1X0 - z‖ ^ 2 := by
    rw [euclidean2_norm_sq, euclidean2_norm_sq]
    simp only [PiLp.sub_apply, PiLp.zero_apply, witness1X0, vec2_zero, vec2_one]
    nlinarith [sq_nonneg (0 - z 1)]
  by_contra! hlt
  nlinarith [norm_nonneg (witness1X0 - 0), norm_nonneg (witness1X0 - z)]

private lemma witness1_infDist_x0 :
    Metric.infDist witness1X0 (feasibleSet witness1F) = 3 := by
  have hdist := (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1
    witness1Z0_mem_nearestPts).2
  rw [← hdist, dist_eq_norm, sub_zero]
  have hsq : ‖witness1X0‖ ^ 2 = 3 ^ 2 := by
    rw [witness1X0, vec2_norm_sq]
    norm_num
  have hnonneg : 0 ≤ ‖witness1X0‖ := norm_nonneg _
  nlinarith

private lemma witness1F_lipschitz (ω : Fin 2) (x y : E2) :
    |witness1F ω x - witness1F ω y| ≤ 2 * ‖x - y‖ := by
  have hnorm : |(‖x‖ - 1) - (‖y‖ - 1)| ≤ 2 * ‖x - y‖ := by
    rw [show (‖x‖ - 1) - (‖y‖ - 1) = ‖x‖ - ‖y‖ by ring]
    exact (abs_norm_sub_norm_le x y).trans (by linarith [norm_nonneg (x - y)])
  have hc0 : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using abs_coord0_le_norm (x - y)
  fin_cases ω <;> dsimp
  · rw [witness1F_zero, witness1F_zero]
    exact (abs_max_sub_max_le _ _ _ _).trans
      (max_le hnorm (hc0.trans (by linarith [norm_nonneg (x - y)])))
  · rw [witness1F_one, witness1F_one]
    have h2c0 : |2 * x 0 - 2 * y 0| ≤ 2 * ‖x - y‖ := by
      rw [show 2 * x 0 - 2 * y 0 = 2 * (x 0 - y 0) by ring, abs_mul,
        abs_of_nonneg zero_le_two]
      linarith
    exact (abs_max_sub_max_le _ _ _ _).trans (max_le hnorm h2c0)

private def witness1Proj (x : E2) : E2 :=
  let y : E2 := vec2 (min (x 0) 0) (x 1)
  if ‖y‖ ≤ 1 then y else ‖y‖⁻¹ • y

private lemma witness1Proj_mem_feasibleSet (x : E2) :
    witness1Proj x ∈ feasibleSet witness1F := by
  rw [mem_feasibleSet_witness1F_iff]
  dsimp only [witness1Proj]
  set y : E2 := vec2 (min (x 0) 0) (x 1)
  have hy0 : y 0 ≤ 0 := by simp [y]
  split_ifs with hy1
  · exact ⟨hy1, hy0⟩
  · have hy_pos : 0 < ‖y‖ := by linarith
    have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy_pos.le), inv_mul_cancel₀ hy_ne]
    · rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hy_pos.le) hy0

private lemma witness1_linear_growth_pointwise {x : E2} (hx : x ∉ feasibleSet witness1F)
    (ω : Fin 2) :
    (1 / 2 : ℝ) * Metric.infDist x (feasibleSet witness1F) ^ (1 : ℝ) ≤ witness1F ω x := by
  have hx_not : ¬ (‖x‖ ≤ 1 ∧ x 0 ≤ 0) := mt (mem_feasibleSet_witness1F_iff x).2 hx
  have hf0_pos : 0 < max (‖x‖ - 1) (x 0) := by
    by_cases hn : ‖x‖ ≤ 1
    · have hx0 : 0 < x 0 := lt_of_not_ge fun hle ↦ hx_not ⟨hn, hle⟩
      exact lt_of_lt_of_le hx0 (le_max_right _ _)
    · exact lt_of_lt_of_le (sub_pos.2 (lt_of_not_ge hn)) (le_max_left _ _)
  set y : E2 := vec2 (min (x 0) 0) (x 1)
  have hy_norm_le : ‖y‖ ≤ ‖x‖ := by
    have hsq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [vec2_norm_sq, euclidean2_norm_sq]
      have hm : min (x 0) 0 ^ 2 ≤ x 0 ^ 2 := by
        rcases le_total (x 0) 0 with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h]
          nlinarith
      linarith
    by_contra! hlt
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hxy_norm : ‖x - y‖ = max 0 (x 0) := by
    have hsq : ‖x - y‖ ^ 2 = (max 0 (x 0)) ^ 2 := by
      rw [euclidean2_norm_sq]
      simp only [PiLp.sub_apply, y, vec2_zero, vec2_one, sub_self, zero_pow two_ne_zero, add_zero]
      rcases le_total (x 0) 0 with h | h
      · rw [min_eq_left h, max_eq_left h]
        ring
      · rw [min_eq_right h, max_eq_right h]
        ring
    have h1 : 0 ≤ ‖x - y‖ := norm_nonneg _
    have h2 : 0 ≤ max 0 (x 0) := le_max_left _ _
    nlinarith
  have hyp_norm : ‖y - witness1Proj x‖ = max 0 (‖y‖ - 1) := by
    dsimp only [witness1Proj]
    split_ifs with hy1
    · rw [sub_self, norm_zero, max_eq_left (sub_nonpos.2 hy1)]
    · have hy_gt : 1 < ‖y‖ := lt_of_not_ge hy1
      have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy_gt
      have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
      have hsub : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hy_gt.le)),
        max_eq_right (sub_pos.2 hy_gt).le]
      field_simp
  have hinf_le : Metric.infDist x (feasibleSet witness1F) ≤ 2 * max (‖x‖ - 1) (x 0) := by
    calc Metric.infDist x (feasibleSet witness1F)
        ≤ dist x (witness1Proj x) :=
          Metric.infDist_le_dist_of_mem (witness1Proj_mem_feasibleSet x)
      _ = ‖x - witness1Proj x‖ := dist_eq_norm _ _
      _ ≤ ‖x - y‖ + ‖y - witness1Proj x‖ := norm_sub_le_norm_sub_add_norm_sub x y _
      _ = max 0 (x 0) + max 0 (‖y‖ - 1) := by rw [hxy_norm, hyp_norm]
      _ ≤ max (‖x‖ - 1) (x 0) + max (‖x‖ - 1) (x 0) := by
          refine add_le_add (max_le hf0_pos.le (le_max_right _ _))
            (max_le hf0_pos.le ((by linarith : ‖y‖ - 1 ≤ ‖x‖ - 1).trans (le_max_left _ _)))
      _ = 2 * max (‖x‖ - 1) (x 0) := by ring
  have hf0_le : max (‖x‖ - 1) (x 0) ≤ witness1F ω x := by
    fin_cases ω <;> dsimp
    · rw [witness1F_zero]
    · rw [witness1F_one]
      refine max_le (le_max_left _ _) ?_
      rcases le_total (x 0) 0 with hx0 | hx0
      · have hn : 1 < ‖x‖ := lt_of_not_ge fun hle ↦ hx_not ⟨hle, hx0⟩
        exact (by linarith : x 0 ≤ ‖x‖ - 1).trans (le_max_left _ _)
      · exact (by linarith : x 0 ≤ 2 * x 0).trans (le_max_right _ _)
  rw [Real.rpow_one]
  linarith

private lemma witness1_hasHolderGrowth_linear :
    HasHolderGrowth witness1P witness1F 0 witness1X0 (1 / 2) 1 1 := by
  have : IsProbabilityMeasure witness1P := isProbabilityMeasure_witness1P
  rw [hasHolderGrowth_iff]
  refine ⟨by norm_num, le_rfl, zero_lt_one, le_rfl, fun x hx ↦ ?_⟩
  have huniv : { ω : Fin 2 |
      (1 / 2 : ℝ) * Metric.infDist x (feasibleSet witness1F) ^ (1 : ℝ) ≤ witness1F ω x } =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact witness1_linear_growth_pointwise hx.2 ω
  rw [huniv, probReal_univ]

private lemma witness1_hasHolderGrowth_quad :
    HasHolderGrowth witness1P witness1F 0 witness1X0 (1 / 6) 2 1 := by
  have : IsProbabilityMeasure witness1P := isProbabilityMeasure_witness1P
  rw [hasHolderGrowth_iff]
  refine ⟨by norm_num, by norm_num, zero_lt_one, le_rfl, fun x hx ↦ ?_⟩
  have hdist_le : Metric.infDist x (feasibleSet witness1F) ≤ 3 := by
    have h0 : (0 : E2) ∈ feasibleSet witness1F :=
      (mem_feasibleSet_witness1F_iff (0 : E2)).2 ⟨by simp, by simp⟩
    have hball : dist x 0 ≤ ‖witness1X0 - 0‖ := Metric.mem_closedBall.1 hx.1
    have hnorm3 : ‖witness1X0 - 0‖ = 3 := by
      rw [sub_zero]
      have hsq : ‖witness1X0‖ ^ 2 = 3 ^ 2 := by
        rw [witness1X0, vec2_norm_sq]
        norm_num
      have hnonneg : 0 ≤ ‖witness1X0‖ := norm_nonneg _
      nlinarith
    exact (Metric.infDist_le_dist_of_mem h0).trans (hball.trans_eq hnorm3)
  have hdist_nonneg : 0 ≤ Metric.infDist x (feasibleSet witness1F) := Metric.infDist_nonneg
  have huniv : { ω : Fin 2 |
      (1 / 6 : ℝ) * Metric.infDist x (feasibleSet witness1F) ^ (2 : ℝ) ≤ witness1F ω x } =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hlin := witness1_linear_growth_pointwise hx.2 ω
    rw [Real.rpow_one] at hlin
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  rw [huniv, probReal_univ]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` over a non-uniform probability space
`Fin 2`: exhibits a probability measure `P`, convex jointly measurable constraint functions `f`,
measurable subgradient selections `g`, and initial and nearest feasible points `x₀, z₀` whose
feasible set is the non-singleton proper closed left unit half-disk, satisfying global
`2`-Lipschitzness, both linear (`d = 1`, `μ_g = 1 / 2`, `Δ = 1`) and quadratic (`d = 2`,
`μ_g = 1 / 6`, `Δ = 1`) Hölderian growth, and all parameter conditions of the general,
Hölderian-growth, and high-confidence Polyak feasibility theorems. -/
theorem intended_domain_witness_linear_and_quadratic :
    ∃ (P : Measure (Fin 2)) (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ z₀ : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      (∀ ω, ConvexOn ℝ Set.univ (f ω)) ∧
      Measurable (Function.uncurry f) ∧
      (∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ (f ω y : EReal)) x) ∧
      Measurable (Function.uncurry g) ∧
      z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀ ∧
      (∃ z₁ ∈ feasibleSet f, z₁ ≠ z₀) ∧
      x₀ ∉ feasibleSet f ∧
      Metric.infDist x₀ (feasibleSet f) = 3 ∧
      (∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
        ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ 2 * ‖x - y‖) ∧
      HasHolderGrowth P f z₀ x₀ (1 / 2) 1 1 ∧
      HasHolderGrowth P f z₀ x₀ (1 / 6) 2 1 ∧
      (∀ (L : ℕ) (_hL : 1 ≤ L) (Γ α ε : ℝ),
        0 < Γ → Γ < 1 → 0 < α → α < 1 →
        0 < ε → ε < 2 * Metric.infDist x₀ (feasibleSet f) →
        0 < (1 - (1 - Γ) ^ L) ∧ (1 - (1 - Γ) ^ L) < 1 ∧
        (∀ m, 1 ≤ confidentBatchSize Γ α m) ∧
        0 ≤ growthMinFactor 2 1 ε (Metric.infDist x₀ (feasibleSet f)) ∧
        0 ≤ growthMinFactor 2 2 ε (Metric.infDist x₀ (feasibleSet f))) := by
  refine ⟨witness1P, witness1F, witness1G, witness1X0, 0,
    isProbabilityMeasure_witness1P, witness1F_convex, witness1F_measurable,
    witness1G_mem_subdifferential, witness1G_measurable, witness1Z0_mem_nearestPts,
    ?_, ?_, witness1_infDist_x0, ?_,
    witness1_hasHolderGrowth_linear, witness1_hasHolderGrowth_quad, ?_⟩
  · refine ⟨vec2 (-1) 0, (mem_feasibleSet_witness1F_iff (vec2 (-1) 0)).2 ⟨?_, by simp⟩, ?_⟩
    · have hsq : ‖vec2 (-1) 0‖ ^ 2 ≤ 1 ^ 2 := by
        rw [vec2_norm_sq]
        norm_num
      by_contra! hlt
      nlinarith [norm_nonneg (vec2 (-1) 0)]
    · intro h0
      have hc : (vec2 (-1) 0) 0 = (0 : E2) 0 := congrArg (fun v ↦ v 0) h0
      simp only [vec2_zero, PiLp.zero_apply] at hc
      norm_num at hc
  · rw [mem_feasibleSet_witness1F_iff]
    simp [witness1X0]
  · exact fun ω ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      fun x _ y _ ↦ witness1F_lipschitz ω x y⟩
  · intro L hL Γ α ε hΓ₀ hΓ₁ hα₀ hα₁ hε₀ hε_lt
    have hq₀ : 0 < 1 - Γ := sub_pos.2 hΓ₁
    have hq₁ : 1 - Γ < 1 := sub_lt_self 1 hΓ₀
    have hp₀ : 0 < 1 - (1 - Γ) ^ L := sub_pos.2 (pow_lt_one₀ hq₀.le hq₁ (by omega))
    have hp₁ : 1 - (1 - Γ) ^ L < 1 := sub_lt_self 1 (pow_pos hq₀ L)
    exact ⟨hp₀, hp₁, confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁,
      growthMinFactor_nonneg le_rfl hε₀ hε_lt.le,
      growthMinFactor_nonneg (by norm_num) hε₀ hε_lt.le⟩

end WitnessOne

/-! ### Witness 2: Convex feasibility counterexample to unaligned dyadic stage sums -/

section WitnessTwo

private def witness2P : Measure (Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
  (1 / 4 : ℝ≥0∞) • Measure.dirac 1 +
  (1 / 4 : ℝ≥0∞) • Measure.dirac 2

private lemma witness2P_real (s : Set (Fin 3)) [DecidablePred (· ∈ s)] :
    witness2P.real s =
      (if (0 : Fin 3) ∈ s then 1 / 2 else 0) +
      (if (1 : Fin 3) ∈ s then 1 / 4 else 0) +
      (if (2 : Fin 3) ∈ s then 1 / 4 else 0) := by
  have hc0_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hc1_ne : (1 / 4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hμ0 : ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 3)) Set.univ ≠ ⊤ := by
    simp [smul_apply]
  have hμ1 : ((1 / 4 : ℝ≥0∞) • Measure.dirac (1 : Fin 3)) Set.univ ≠ ⊤ := by
    simp [smul_apply]
  have hμ01 : ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 3) +
      (1 / 4 : ℝ≥0∞) • Measure.dirac (1 : Fin 3)) Set.univ ≠ ⊤ := by
    simp [add_apply, smul_apply]
  have hμ2 : ((1 / 4 : ℝ≥0∞) • Measure.dirac (2 : Fin 3)) Set.univ ≠ ⊤ := by
    simp [smul_apply]
  rw [witness2P, add_measure_real _ _ hμ01 hμ2 s, add_measure_real _ _ hμ0 hμ1 s,
    smul_dirac_real _ hc0_ne 0 s, smul_dirac_real _ hc1_ne 1 s, smul_dirac_real _ hc1_ne 2 s]
  have hc0 : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
  have hc1 : ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 := by simp
  rw [hc0, hc1]

private lemma isProbabilityMeasure_witness2P : IsProbabilityMeasure witness2P := by
  refine ⟨?_⟩
  have hne : witness2P Set.univ ≠ ⊤ := by
    rw [witness2P, add_apply, add_apply, smul_apply, smul_apply, smul_apply]
    simp
  rw [← ENNReal.ofReal_toReal hne, ← measureReal_def, witness2P_real]
  simp only [Set.mem_univ, ↓reduceIte]
  rw [show (1 / 2 : ℝ) + 1 / 4 + 1 / 4 = 1 by norm_num, ENNReal.ofReal_one]

private def w2U1 : E2 :=
  vec2 (1 / 2) (Real.sqrt 3 / 2)

private def w2X1 : E2 :=
  vec2 (15 / 4) (-5 * Real.sqrt 3 / 4)

private def w2X1Hat : E2 :=
  vec2 (Real.sqrt 3 / 2) (-1 / 2)

private def w2U2 : E2 :=
  (1 / Real.sqrt 3) • w2X1Hat + Real.sqrt (2 / 3) • w2U1

private def w2X0 : E2 :=
  vec2 5 0

private def w2X2 : E2 :=
  w2X1 - (5 / 2 : ℝ) • w2U2

private lemma w2U1_norm_sq : ‖w2U1‖ ^ 2 = 1 := by
  rw [w2U1, vec2_norm_sq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hsq]
  norm_num

private lemma w2U1_norm : ‖w2U1‖ = 1 := by
  have hsq := w2U1_norm_sq
  have hn : 0 ≤ ‖w2U1‖ := norm_nonneg _
  nlinarith

private lemma w2X1Hat_norm_sq : ‖w2X1Hat‖ ^ 2 = 1 := by
  rw [w2X1Hat, vec2_norm_sq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hsq]
  norm_num

private lemma w2X1Hat_norm : ‖w2X1Hat‖ = 1 := by
  have hsq := w2X1Hat_norm_sq
  have hn : 0 ≤ ‖w2X1Hat‖ := norm_nonneg _
  nlinarith

private lemma w2U1_inner_w2X1Hat : ⟪w2U1, w2X1Hat⟫ = 0 := by
  rw [w2U1, w2X1Hat, vec2_inner]
  ring

private lemma w2X1_eq_smul : w2X1 = (5 * Real.sqrt 3 / 2) • w2X1Hat := by
  ext i
  fin_cases i <;> dsimp
  · simp only [w2X1, w2X1Hat, vec2, Matrix.cons_val_zero]
    calc (15 / 4 : ℝ)
        = (5 * Real.sqrt 3 ^ 2) / 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      _ = 5 * Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) := by ring
  · simp only [w2X1, w2X1Hat, vec2, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

private lemma w2X1_norm_sq : ‖w2X1‖ ^ 2 = 75 / 4 := by
  rw [w2X1, vec2_norm_sq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hsq]
  norm_num

private lemma w2U2_norm_sq : ‖w2U2‖ ^ 2 = 1 := by
  have hcomm : ⟪w2X1Hat, w2U1⟫ = 0 := (real_inner_comm _ _).trans w2U1_inner_w2X1Hat
  rw [w2U2, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    hcomm, w2X1Hat_norm, w2U1_norm]
  simp only [mul_zero, add_zero, mul_one]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, one_div, inv_pow,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

private lemma w2U2_norm : ‖w2U2‖ = 1 := by
  have hsq := w2U2_norm_sq
  have hn : 0 ≤ ‖w2U2‖ := norm_nonneg _
  nlinarith

private lemma w2U1_inner_w2X1 : ⟪w2U1, w2X1⟫ = 0 := by
  rw [w2X1_eq_smul, real_inner_smul_right, w2U1_inner_w2X1Hat, mul_zero]

private lemma w2U2_inner_w2X1 : ⟪w2U2, w2X1⟫ = 5 / 2 := by
  rw [w2U2, w2X1_eq_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    w2X1Hat_norm_sq, w2U1_inner_w2X1Hat]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp
  norm_num

private lemma w2U1_inner_w2X0 : ⟪w2U1, w2X0⟫ = 5 / 2 := by
  rw [w2U1, w2X0, vec2_inner]
  ring

private lemma w2U2_inner_w2X0 : ⟪w2U2, w2X0⟫ = 5 / 2 + (5 / 2) * Real.sqrt (2 / 3) := by
  rw [w2U2, inner_add_left, real_inner_smul_left, real_inner_smul_left, w2U1_inner_w2X0]
  have hhat : ⟪w2X1Hat, w2X0⟫ = 5 * Real.sqrt 3 / 2 := by
    rw [w2X1Hat, w2X0, vec2_inner]
    ring
  rw [hhat]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp

private lemma w2X0_step_eq_w2X1 : w2X0 - (5 / 2 : ℝ) • w2U1 = w2X1 := by
  ext i
  fin_cases i <;> dsimp
  · simp only [w2X0, w2U1, w2X1, vec2, Matrix.cons_val_zero]
    norm_num
  · simp only [w2X0, w2U1, w2X1, vec2, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

private lemma w2X2_norm_sq : ‖w2X2‖ ^ 2 = 25 / 2 := by
  have hexp := TauCeti.norm_sub_smul_sub_sq w2X1 0 w2U2 (5 / 2)
  rw [sub_zero, sub_zero, w2X1_norm_sq, w2U2_inner_w2X1, w2U2_norm_sq] at hexp
  change ‖w2X2‖ ^ 2 = _ at hexp
  linarith

private lemma w2U1_inner_w2X2 : ⟪w2U1, w2X2⟫ = -(5 / 2) * Real.sqrt (2 / 3) := by
  have hu12 : ⟪w2U1, w2U2⟫ = Real.sqrt (2 / 3) := by
    rw [w2U2, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      w2U1_inner_w2X1Hat, real_inner_self_eq_norm_sq, w2U1_norm_sq]
    ring
  rw [w2X2, inner_sub_right, real_inner_smul_right, w2U1_inner_w2X1, hu12]
  ring

private lemma w2U2_inner_w2X2 : ⟪w2U2, w2X2⟫ = 0 := by
  rw [w2X2, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    w2U2_inner_w2X1, w2U2_norm_sq]
  ring

private def witness2F (ω : Fin 3) (x : E2) : ℝ :=
  if ω = 0 then max 0 ⟪w2U1, x⟫
  else if ω = 1 then max 0 ⟪w2U2, x⟫
  else if ‖x‖ ≤ 5 then (1 / 10) * ‖x‖ ^ 2 else ‖x‖ - 5 / 2

private lemma witness2F_zero (x : E2) : witness2F 0 x = max 0 ⟪w2U1, x⟫ := rfl

private lemma witness2F_one (x : E2) : witness2F 1 x = max 0 ⟪w2U2, x⟫ := rfl

private lemma witness2F_two (x : E2) :
    witness2F 2 x = if ‖x‖ ≤ 5 then (1 / 10) * ‖x‖ ^ 2 else ‖x‖ - 5 / 2 := rfl

private def witness2G (ω : Fin 3) (x : E2) : E2 :=
  if ω = 0 then (if 0 ≤ ⟪w2U1, x⟫ then w2U1 else 0)
  else if ω = 1 then (if 0 ≤ ⟪w2U2, x⟫ then w2U2 else 0)
  else (if ‖x‖ ≤ 5 then (1 / 5 : ℝ) • x else ‖x‖⁻¹ • x)

private lemma witness2G_zero (x : E2) :
    witness2G 0 x = if 0 ≤ ⟪w2U1, x⟫ then w2U1 else 0 := rfl

private lemma witness2G_one (x : E2) :
    witness2G 1 x = if 0 ≤ ⟪w2U2, x⟫ then w2U2 else 0 := rfl

private lemma witness2G_two (x : E2) :
    witness2G 2 x = if ‖x‖ ≤ 5 then (1 / 5 : ℝ) • x else ‖x‖⁻¹ • x := rfl

private def huberAux (s : ℝ) (x : E2) : ℝ :=
  (s / 5) * ‖x‖ - s ^ 2 / 10

private lemma huberAux_convex (s : ℝ) (hs : 0 ≤ s) :
    ConvexOn ℝ Set.univ (huberAux s) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [huberAux, smul_eq_mul]
  have hn := convexOn_univ_norm.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hn
  have hs5 : 0 ≤ s / 5 := div_nonneg hs (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hn hs5
  calc (s / 5) * ‖a • x + b • y‖ - s ^ 2 / 10
      ≤ (s / 5) * (a * ‖x‖ + b * ‖y‖) - (a + b) * (s ^ 2 / 10) := by
        rw [hab, one_mul]
        linarith
    _ = a * ((s / 5) * ‖x‖ - s ^ 2 / 10) + b * ((s / 5) * ‖y‖ - s ^ 2 / 10) := by ring

private lemma huberAux_le_witness2F_two {s : ℝ} (_hs0 : 0 ≤ s) (hs5 : s ≤ 5) (x : E2) :
    huberAux s x ≤ witness2F 2 x := by
  rw [witness2F_two]
  dsimp only [huberAux]
  split_ifs with hx5
  · have hsq : 0 ≤ (1 / 10 : ℝ) * (‖x‖ - s) ^ 2 := by positivity
    linarith
  · have hx_gt : 5 < ‖x‖ := lt_of_not_ge hx5
    have h1 : 0 ≤ (5 - s) / 10 := by linarith
    have h2 : 0 ≤ 2 * ‖x‖ - (5 + s) := by linarith
    have hprod : 0 ≤ ((5 - s) / 10) * (2 * ‖x‖ - (5 + s)) := mul_nonneg h1 h2
    linarith

private lemma huberAux_eq_witness2F_two (x : E2) :
    huberAux (min ‖x‖ 5) x = witness2F 2 x := by
  rw [witness2F_two]
  dsimp only [huberAux]
  split_ifs with hx5
  · rw [min_eq_left hx5]
    ring
  · rw [min_eq_right (lt_of_not_ge hx5).le]
    ring

private lemma witness2F_convex (ω : Fin 3) : ConvexOn ℝ Set.univ (witness2F ω) := by
  fin_cases ω <;> dsimp
  · rw [show witness2F 0 = fun x : E2 ↦ max 0 ⟪w2U1, x⟫ from rfl]
    exact convexOn_univ_max (convexOn_const 0 convex_univ) (convexOn_univ_inner_left w2U1)
  · rw [show witness2F 1 = fun x : E2 ↦ max 0 ⟪w2U2, x⟫ from rfl]
    exact convexOn_univ_max (convexOn_const 0 convex_univ) (convexOn_univ_inner_left w2U2)
  · refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set z : E2 := a • x + b • y
    set s : ℝ := min ‖z‖ 5
    have hs0 : 0 ≤ s := le_min (norm_nonneg z) (by norm_num)
    have hs5 : s ≤ 5 := min_le_right _ _
    have hconv := (huberAux_convex s hs0).2 hx hy ha hb hab
    simp only [smul_eq_mul] at hconv ⊢
    calc witness2F 2 z
        = huberAux s z := (huberAux_eq_witness2F_two z).symm
      _ ≤ a * huberAux s x + b * huberAux s y := hconv
      _ ≤ a * witness2F 2 x + b * witness2F 2 y :=
          add_le_add
            (mul_le_mul_of_nonneg_left (huberAux_le_witness2F_two hs0 hs5 x) ha)
            (mul_le_mul_of_nonneg_left (huberAux_le_witness2F_two hs0 hs5 y) hb)

private lemma witness2F_measurable : Measurable (Function.uncurry witness2F) := by
  refine measurable_uncurry_fin fun ω ↦ ?_
  fin_cases ω <;> dsimp
  · rw [show witness2F 0 = fun x : E2 ↦ max 0 ⟪w2U1, x⟫ from rfl]
    exact (continuous_const.max (continuous_const.inner continuous_id)).measurable
  · rw [show witness2F 1 = fun x : E2 ↦ max 0 ⟪w2U2, x⟫ from rfl]
    exact (continuous_const.max (continuous_const.inner continuous_id)).measurable
  · rw [show witness2F 2 = fun x : E2 ↦
        if ‖x‖ ≤ 5 then (1 / 10) * ‖x‖ ^ 2 else ‖x‖ - 5 / 2 from rfl]
    have hnorm : Measurable (fun x : E2 ↦ ‖x‖) := continuous_norm.measurable
    exact Measurable.ite (measurableSet_le hnorm measurable_const)
      (measurable_const.mul (hnorm.pow_const 2)) (hnorm.sub measurable_const)

private lemma witness2G_mem_subdifferential (ω : Fin 3) (x : E2) :
    witness2G ω x ∈ TauCeti.subdifferential (innerₗ E2)
      (fun y ↦ (witness2F ω y : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro y
  rw [innerₗ_apply_apply, real_inner_comm]
  fin_cases ω <;> dsimp
  · rw [witness2F_zero, witness2F_zero, witness2G_zero]
    split_ifs with h0
    · rw [max_eq_right h0, inner_sub_right]
      linarith [le_max_right (0 : ℝ) ⟪w2U1, y⟫]
    · simp only [inner_zero_left, add_zero]
      rw [max_eq_left (not_le.1 h0).le]
      exact le_max_left _ _
  · rw [witness2F_one, witness2F_one, witness2G_one]
    split_ifs with h0
    · rw [max_eq_right h0, inner_sub_right]
      linarith [le_max_right (0 : ℝ) ⟪w2U2, y⟫]
    · simp only [inner_zero_left, add_zero]
      rw [max_eq_left (not_le.1 h0).le]
      exact le_max_left _ _
  · rw [witness2G_two]
    split_ifs with hx5
    · have hf2x : witness2F 2 x = (1 / 10) * ‖x‖ ^ 2 := by
        rw [witness2F_two, ite_eq_left hx5]
      have hsub : witness2F 2 x + ⟪(1 / 5 : ℝ) • x, y - x⟫ ≤ huberAux ‖x‖ y := by
        rw [hf2x, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, huberAux]
        have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
        linarith
      exact hsub.trans (huberAux_le_witness2F_two (norm_nonneg x) hx5 y)
    · have hx_gt : 5 < ‖x‖ := lt_of_not_ge hx5
      have hx_pos : 0 < ‖x‖ := by linarith
      have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
      have hf2x : witness2F 2 x = ‖x‖ - 5 / 2 := by
        rw [witness2F_two, ite_eq_right hx5]
      have hsub : witness2F 2 x + ⟪‖x‖⁻¹ • x, y - x⟫ ≤ huberAux 5 y := by
        rw [hf2x, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, huberAux]
        have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
        have hmul : ‖x‖⁻¹ * ⟪x, y⟫ ≤ ‖y‖ := by
          calc ‖x‖⁻¹ * ⟪x, y⟫
              ≤ ‖x‖⁻¹ * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hx_pos.le)
            _ = ‖y‖ := by field_simp
        have hsq : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp
        linarith
      exact hsub.trans (huberAux_le_witness2F_two (by norm_num) le_rfl y)

private lemma witness2G_measurable : Measurable (Function.uncurry witness2G) := by
  refine measurable_uncurry_fin fun ω ↦ ?_
  have hnorm : Measurable (fun x : E2 ↦ ‖x‖) := continuous_norm.measurable
  fin_cases ω <;> dsimp
  · rw [show witness2G 0 = fun x : E2 ↦ if 0 ≤ ⟪w2U1, x⟫ then w2U1 else 0 from rfl]
    exact Measurable.ite
      (measurableSet_le measurable_const (continuous_const.inner continuous_id).measurable)
      measurable_const measurable_const
  · rw [show witness2G 1 = fun x : E2 ↦ if 0 ≤ ⟪w2U2, x⟫ then w2U2 else 0 from rfl]
    exact Measurable.ite
      (measurableSet_le measurable_const (continuous_const.inner continuous_id).measurable)
      measurable_const measurable_const
  · rw [show witness2G 2 = fun x : E2 ↦
        if ‖x‖ ≤ 5 then (1 / 5 : ℝ) • x else ‖x‖⁻¹ • x from rfl]
    exact Measurable.ite (measurableSet_le hnorm measurable_const)
      (continuous_const_smul (1 / 5 : ℝ)).measurable (hnorm.inv.smul measurable_id)

private lemma witness2F_lipschitz (ω : Fin 3) (x y : E2) :
    |witness2F ω x - witness2F ω y| ≤ 1 * ‖x - y‖ := by
  rw [one_mul]
  fin_cases ω <;> dsimp
  · rw [witness2F_zero, witness2F_zero]
    have hcs : |⟪w2U1, x⟫ - ⟪w2U1, y⟫| ≤ ‖x - y‖ := by
      rw [← inner_sub_right]
      simpa [w2U1_norm] using abs_real_inner_le_norm w2U1 (x - y)
    exact (abs_max_sub_max_le 0 ⟪w2U1, x⟫ 0 ⟪w2U1, y⟫).trans
      (max_le (by simp [norm_nonneg]) hcs)
  · rw [witness2F_one, witness2F_one]
    have hcs : |⟪w2U2, x⟫ - ⟪w2U2, y⟫| ≤ ‖x - y‖ := by
      rw [← inner_sub_right]
      simpa [w2U2_norm] using abs_real_inner_le_norm w2U2 (x - y)
    exact (abs_max_sub_max_le 0 ⟪w2U2, x⟫ 0 ⟪w2U2, y⟫).trans
      (max_le (by simp [norm_nonneg]) hcs)
  · have hhalf : ∀ a b : E2, witness2F 2 a - witness2F 2 b ≤ ‖a - b‖ := by
      intro a b
      set s : ℝ := min ‖a‖ 5
      have hs0 : 0 ≤ s := le_min (norm_nonneg a) (by norm_num)
      have hs5 : s ≤ 5 := min_le_right _ _
      have hb := huberAux_le_witness2F_two hs0 hs5 b
      have ha := huberAux_eq_witness2F_two a
      have hdiff : huberAux s a - huberAux s b ≤ ‖a - b‖ := by
        simp only [huberAux]
        have h1 : (s / 5) * (‖a‖ - ‖b‖) ≤ 1 * |‖a‖ - ‖b‖| := by
          have hs1 : s / 5 ≤ 1 := by linarith
          have hs5_nonneg : 0 ≤ s / 5 := div_nonneg hs0 (by norm_num)
          calc (s / 5) * (‖a‖ - ‖b‖)
              ≤ (s / 5) * |‖a‖ - ‖b‖| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hs5_nonneg
            _ ≤ 1 * |‖a‖ - ‖b‖| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)
        have h2 : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
        linarith
      linarith
    exact abs_sub_le_iff.2 ⟨hhalf x y, (hhalf y x).trans_eq (norm_sub_rev y x)⟩

private lemma feasibleSet_witness2F : feasibleSet witness2F = {0} := by
  ext x
  rw [mem_feasibleSet_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h2 := h 2
    rw [witness2F_two] at h2
    split_ifs at h2 with hx5
    · have hnorm0 : ‖x‖ = 0 := by
        by_contra! hne
        have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hne)
        have hmul : 0 < (1 / 10 : ℝ) * ‖x‖ ^ 2 := by positivity
        linarith
      exact norm_eq_zero.1 hnorm0
    · exfalso
      linarith
  · rintro rfl ω
    fin_cases ω
    · simp [witness2F_zero]
    · simp [witness2F_one]
    · simp [witness2F_two]

private lemma witness2_infDist_eq_norm (x : E2) :
    Metric.infDist x (feasibleSet witness2F) = ‖x‖ := by
  rw [feasibleSet_witness2F, Metric.infDist_singleton, dist_eq_norm, sub_zero]

private lemma witness2Z0_mem_nearestPts :
    (0 : E2) ∈ VariationalAnalysis.nearestPts (feasibleSet witness2F) w2X0 := by
  rw [feasibleSet_witness2F, VariationalAnalysis.nearestPts_singleton]
  exact Set.mem_singleton 0

private lemma witness2_hasHolderGrowth :
    HasHolderGrowth witness2P witness2F 0 w2X0 (1 / 10) 2 (1 / 4) := by
  have : IsProbabilityMeasure witness2P := isProbabilityMeasure_witness2P
  rw [hasHolderGrowth_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun x hx ↦ ?_⟩
  have hx_ball : dist x 0 ≤ ‖w2X0 - 0‖ := Metric.mem_closedBall.1 hx.1
  have hx5 : ‖x‖ ≤ 5 := by
    rw [dist_eq_norm, sub_zero, sub_zero] at hx_ball
    have hsq : ‖w2X0‖ ^ 2 = 5 ^ 2 := by
      rw [w2X0, vec2_norm_sq]
      norm_num
    have hn : 0 ≤ ‖w2X0‖ := norm_nonneg _
    nlinarith
  have h2_mem : (2 : Fin 3) ∈ { ω : Fin 3 |
      (1 / 10 : ℝ) * Metric.infDist x (feasibleSet witness2F) ^ (2 : ℝ) ≤ witness2F ω x } := by
    simp only [Set.mem_ofPred_eq, witness2_infDist_eq_norm,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [witness2F_two, ite_eq_left hx5]
  have hle : witness2P.real ({2} : Set (Fin 3)) ≤ witness2P.real { ω : Fin 3 |
      (1 / 10 : ℝ) * Metric.infDist x (feasibleSet witness2F) ^ (2 : ℝ) ≤ witness2F ω x } :=
    measureReal_mono (Set.singleton_subset_iff.2 h2_mem) (measure_ne_top witness2P _)
  have hp2 : witness2P.real ({2} : Set (Fin 3)) = 1 / 4 := by
    rw [witness2P_real]
    simp
  linarith

private def witness2OmegaSeq (m : ℕ) (_ : Fin 1) : Fin 3 :=
  if m = 0 then 0 else if m = 1 then 1 else 2

private lemma witness2OmegaSeq_zero : witness2OmegaSeq 0 = fun _ ↦ 0 := rfl

private lemma witness2OmegaSeq_one : witness2OmegaSeq 1 = fun _ ↦ 1 := rfl

private lemma witness2OmegaSeq_add_two (t : ℕ) : witness2OmegaSeq (t + 2) = fun _ ↦ 2 := rfl

private lemma witness2_iter_zero :
    polyakFMIter witness2F witness2G le_rfl w2X0 witness2OmegaSeq 0 = w2X0 := rfl

private lemma witness2_iter_one :
    polyakFMIter witness2F witness2G le_rfl w2X0 witness2OmegaSeq 1 = w2X1 := by
  rw [polyakFMIter_succ, witness2_iter_zero, witness2OmegaSeq_zero]
  have hf0 : witness2F 0 w2X0 = 5 / 2 := by
    rw [witness2F_zero, w2U1_inner_w2X0]
    norm_num
  have hg0 : witness2G 0 w2X0 = w2U1 := by
    rw [witness2G_zero, ite_eq_left (by rw [w2U1_inner_w2X0]; norm_num)]
  have hval : batchMaxVal witness2F le_rfl (fun _ : Fin 1 ↦ (0 : Fin 3)) w2X0 = 5 / 2 := hf0
  have hpos : 0 < batchMaxVal witness2F le_rfl (fun _ : Fin 1 ↦ (0 : Fin 3)) w2X0 := by linarith
  rw [polyakFMStep_of_pos witness2F witness2G le_rfl (fun _ : Fin 1 ↦ (0 : Fin 3)) w2X0 hpos]
  change TauCeti.polyakStep 1 0 (witness2F 0) (witness2G 0 w2X0) w2X0 = w2X1
  rw [TauCeti.polyakStep_def, TauCeti.polyakStepsize_def, hf0, hg0, w2U1_norm_sq]
  norm_num
  exact w2X0_step_eq_w2X1

private lemma witness2_iter_two :
    polyakFMIter witness2F witness2G le_rfl w2X0 witness2OmegaSeq 2 = w2X2 := by
  rw [polyakFMIter_succ, witness2_iter_one, witness2OmegaSeq_one]
  have hf1 : witness2F 1 w2X1 = 5 / 2 := by
    rw [witness2F_one, w2U2_inner_w2X1]
    norm_num
  have hg1 : witness2G 1 w2X1 = w2U2 := by
    rw [witness2G_one, ite_eq_left (by rw [w2U2_inner_w2X1]; norm_num)]
  have hval : batchMaxVal witness2F le_rfl (fun _ : Fin 1 ↦ (1 : Fin 3)) w2X1 = 5 / 2 := hf1
  have hpos : 0 < batchMaxVal witness2F le_rfl (fun _ : Fin 1 ↦ (1 : Fin 3)) w2X1 := by linarith
  rw [polyakFMStep_of_pos witness2F witness2G le_rfl (fun _ : Fin 1 ↦ (1 : Fin 3)) w2X1 hpos]
  change TauCeti.polyakStep 1 0 (witness2F 1) (witness2G 1 w2X1) w2X1 = w2X2
  rw [TauCeti.polyakStep_def, TauCeti.polyakStepsize_def, hf1, hg1, w2U2_norm_sq]
  norm_num
  rfl

private lemma witness2_iter_add_two (t : ℕ) :
    polyakFMIter witness2F witness2G le_rfl w2X0 witness2OmegaSeq (t + 2) =
      ((1 / 2 : ℝ) ^ t) • w2X2 := by
  induction t with
  | zero =>
    rw [zero_add, pow_zero, one_smul]
    exact witness2_iter_two
  | succ t ih =>
    rw [show t + 1 + 2 = (t + 2) + 1 by omega, polyakFMIter_succ, ih, witness2OmegaSeq_add_two]
    set y : E2 := ((1 / 2 : ℝ) ^ t) • w2X2
    have hy_norm_sq : ‖y‖ ^ 2 = (1 / 4 : ℝ) ^ t * (25 / 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, w2X2_norm_sq,
        ← pow_mul, mul_comm t 2, pow_mul]
      norm_num
    have hy5 : ‖y‖ ≤ 5 := by
      have h4le : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hsq : ‖y‖ ^ 2 ≤ 5 ^ 2 := by linarith
      by_contra! hlt
      nlinarith [norm_nonneg y]
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [hy0, norm_zero, zero_pow two_ne_zero] at hy_norm_sq
      have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ t * (25 / 2) := by positivity
      linarith
    have hf2 : witness2F 2 y = (1 / 10 : ℝ) * ‖y‖ ^ 2 := by
      rw [witness2F_two, ite_eq_left hy5]
    have hg2 : witness2G 2 y = (1 / 5 : ℝ) • y := by
      rw [witness2G_two, ite_eq_left hy5]
    have hval : batchMaxVal witness2F le_rfl (fun _ : Fin 1 ↦ (2 : Fin 3)) y =
        (1 / 10 : ℝ) * ‖y‖ ^ 2 := hf2
    have hpos : 0 < batchMaxVal witness2F le_rfl (fun _ : Fin 1 ↦ (2 : Fin 3)) y := by
      rw [hval, hy_norm_sq]
      positivity
    rw [polyakFMStep_of_pos witness2F witness2G le_rfl (fun _ : Fin 1 ↦ (2 : Fin 3)) y hpos]
    change TauCeti.polyakStep 1 0 (witness2F 2) (witness2G 2 y) y = ((1 / 2 : ℝ) ^ (t + 1)) • w2X2
    rw [TauCeti.polyakStep_def, TauCeti.polyakStepsize_def, hf2, hg2, sub_zero]
    have hnorm_smul : ‖(1 / 5 : ℝ) • y‖ = (1 / 5 : ℝ) * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [hnorm_smul, mul_pow]
    have hyn : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hy_ne)
    have hstep_eq : y - (1 * ((1 / 10 : ℝ) * ‖y‖ ^ 2) /
        ((1 / 5 : ℝ) ^ 2 * ‖y‖ ^ 2)) • ((1 / 5 : ℝ) • y) = (1 / 2 : ℝ) • y := by
      rw [smul_smul]
      have hcoef : 1 * ((1 / 10 : ℝ) * ‖y‖ ^ 2) / ((1 / 5 : ℝ) ^ 2 * ‖y‖ ^ 2) * (1 / 5 : ℝ) =
          1 / 2 := by
        field_simp
        norm_num
      rw [hcoef]
      module
    rw [hstep_eq, show y = ((1 / 2 : ℝ) ^ t) • w2X2 from rfl, smul_smul, pow_succ']

private lemma witness2_sublevel_x0_stage1 :
    witness2P.real (sublevelSet witness2F w2X0 (dyadicLevel 1 5 1)) = 3 / 4 := by
  classical
  have he1 : dyadicLevel 1 5 1 = 5 / 2 := by
    rw [dyadicLevel_def]
    norm_num
  rw [he1, witness2P_real]
  have h0 : (0 : Fin 3) ∈ sublevelSet witness2F w2X0 (5 / 2) := by
    rw [mem_sublevelSet_iff, witness2F_zero, w2U1_inner_w2X0]
    norm_num
  have h1 : (1 : Fin 3) ∉ sublevelSet witness2F w2X0 (5 / 2) := by
    rw [mem_sublevelSet_iff, witness2F_one, w2U2_inner_w2X0, not_le]
    have hs : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.2 (by norm_num)
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have h2 : (2 : Fin 3) ∈ sublevelSet witness2F w2X0 (5 / 2) := by
    have hsq : ‖w2X0‖ ^ 2 = 25 := by
      rw [w2X0, vec2_norm_sq]
      norm_num
    have hx0_5 : ‖w2X0‖ ≤ 5 := by
      have hn : 0 ≤ ‖w2X0‖ := norm_nonneg _
      nlinarith
    rw [mem_sublevelSet_iff, witness2F_two, ite_eq_left hx0_5, hsq]
    norm_num
  rw [ite_eq_left h0, ite_eq_right h1, ite_eq_left h2]
  norm_num

private lemma witness2_sublevel_x1_stage1 :
    witness2P.real (sublevelSet witness2F w2X1 (dyadicLevel 1 5 1)) = 1 := by
  have he1 : dyadicLevel 1 5 1 = 5 / 2 := by
    rw [dyadicLevel_def]
    norm_num
  have huniv : sublevelSet witness2F w2X1 (dyadicLevel 1 5 1) = Set.univ := by
    ext ω
    simp only [mem_sublevelSet_iff, he1, Set.mem_univ, iff_true]
    fin_cases ω <;> dsimp
    · rw [witness2F_zero, w2U1_inner_w2X1]
      norm_num
    · rw [witness2F_one, w2U2_inner_w2X1]
      norm_num
    · have hx1_5 : ‖w2X1‖ ≤ 5 := by
        have hsq : ‖w2X1‖ ^ 2 ≤ 5 ^ 2 := by linarith [w2X1_norm_sq]
        by_contra! hlt
        nlinarith [norm_nonneg w2X1]
      rw [witness2F_two, ite_eq_left hx1_5]
      linarith [w2X1_norm_sq]
  rw [huniv, witness2P_real]
  simp only [Set.mem_univ, ↓reduceIte]
  norm_num

private lemma witness2_sublevel_x1_stage2 :
    witness2P.real (sublevelSet witness2F w2X1 (dyadicLevel 1 5 2)) = 1 / 2 := by
  classical
  have he2 : dyadicLevel 1 5 2 = 5 / 4 := by
    rw [dyadicLevel_def]
    norm_num
  rw [he2, witness2P_real]
  have h0 : (0 : Fin 3) ∈ sublevelSet witness2F w2X1 (5 / 4) := by
    rw [mem_sublevelSet_iff, witness2F_zero, w2U1_inner_w2X1]
    norm_num
  have h1 : (1 : Fin 3) ∉ sublevelSet witness2F w2X1 (5 / 4) := by
    rw [mem_sublevelSet_iff, witness2F_one, w2U2_inner_w2X1, not_le]
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h2 : (2 : Fin 3) ∉ sublevelSet witness2F w2X1 (5 / 4) := by
    have hx1_5 : ‖w2X1‖ ≤ 5 := by
      have hsq : ‖w2X1‖ ^ 2 ≤ 5 ^ 2 := by linarith [w2X1_norm_sq]
      by_contra! hlt
      nlinarith [norm_nonneg w2X1]
    rw [mem_sublevelSet_iff, witness2F_two, ite_eq_left hx1_5, not_le]
    linarith [w2X1_norm_sq]
  rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right h2]
  norm_num

private lemma witness2_sublevel_x2_stage2 :
    witness2P.real (sublevelSet witness2F w2X2 (dyadicLevel 1 5 2)) = 1 := by
  have he2 : dyadicLevel 1 5 2 = 5 / 4 := by
    rw [dyadicLevel_def]
    norm_num
  have huniv : sublevelSet witness2F w2X2 (dyadicLevel 1 5 2) = Set.univ := by
    ext ω
    simp only [mem_sublevelSet_iff, he2, Set.mem_univ, iff_true]
    fin_cases ω <;> dsimp
    · rw [witness2F_zero, w2U1_inner_w2X2, max_le_iff]
      have hs : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.2 (by norm_num)
      exact ⟨by norm_num, by linarith⟩
    · rw [witness2F_one, w2U2_inner_w2X2]
      norm_num
    · have hx2_5 : ‖w2X2‖ ≤ 5 := by
        have hsq : ‖w2X2‖ ^ 2 ≤ 5 ^ 2 := by linarith [w2X2_norm_sq]
        by_contra! hlt
        nlinarith [norm_nonneg w2X2]
      rw [witness2F_two, ite_eq_left hx2_5]
      linarith [w2X2_norm_sq]
  rw [huniv, witness2P_real]
  simp only [Set.mem_univ, ↓reduceIte]
  norm_num

private lemma witness2_sublevel_x0_stage0 :
    witness2P.real (sublevelSet witness2F w2X0 (dyadicLevel 1 5 0)) = 1 := by
  have huniv : sublevelSet witness2F w2X0 (dyadicLevel 1 5 0) = Set.univ := by
    ext ω
    simp only [mem_sublevelSet_iff, dyadicLevel_zero, one_mul, Set.mem_univ, iff_true]
    have hle := apply_le_mul_infDist witness2F_convex witness2Z0_mem_nearestPts
      (fun ω' ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _,
        fun x _ y _ ↦ witness2F_lipschitz ω' x y⟩)
      (Metric.mem_closedBall.2 (by rw [dist_eq_norm])) ω
    rw [witness2_infDist_eq_norm, one_mul] at hle
    have hsq : ‖w2X0‖ ^ 2 = 5 ^ 2 := by
      rw [w2X0, vec2_norm_sq]
      norm_num
    have hn : 0 ≤ ‖w2X0‖ := norm_nonneg _
    nlinarith
  rw [huniv, witness2P_real]
  simp only [Set.mem_univ, ↓reduceIte]
  norm_num

private lemma witness2_sublevel_tail (i : ℕ) (hi : 2 ≤ i) :
    witness2P.real (sublevelSet witness2F
      (polyakFMIter witness2F witness2G le_rfl w2X0 witness2OmegaSeq i)
      (dyadicLevel 1 5 i)) = 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 2 := ⟨i - 2, by omega⟩
  rw [witness2_iter_add_two t]
  set y : E2 := ((1 / 2 : ℝ) ^ t) • w2X2
  have hy5 : ‖y‖ ≤ 5 := by
    have h4le : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsq : ‖y‖ ^ 2 ≤ 5 ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, w2X2_norm_sq,
        ← pow_mul, mul_comm t 2, pow_mul]
      norm_num
      linarith
    by_contra! hlt
    nlinarith [norm_nonneg y]
  have huniv : sublevelSet witness2F y (dyadicLevel 1 5 (t + 2)) = Set.univ := by
    ext ω
    simp only [mem_sublevelSet_iff, Set.mem_univ, iff_true]
    have he_pos : 0 ≤ dyadicLevel 1 5 (t + 2) :=
      (dyadicLevel_pos zero_lt_one (by norm_num) (t + 2)).le
    fin_cases ω <;> dsimp
    · rw [witness2F_zero, real_inner_smul_right, w2U1_inner_w2X2, max_le_iff]
      have hs : 0 ≤ Real.sqrt (2 / 3) := Real.sqrt_nonneg _
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
      exact ⟨he_pos, by nlinarith⟩
    · rw [witness2F_one, real_inner_smul_right, w2U2_inner_w2X2, mul_zero, max_self]
      exact he_pos
    · rw [witness2F_two, ite_eq_left hy5, norm_smul, Real.norm_of_nonneg (by positivity),
        mul_pow, w2X2_norm_sq, dyadicLevel_def, pow_add]
      have hpow : ((1 / 2 : ℝ) ^ t) ^ 2 ≤ (1 / 2 : ℝ) ^ t := by
        rw [sq]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      norm_num
      linarith
  rw [huniv, witness2P_real]
  simp only [Set.mem_univ, ↓reduceIte]
  norm_num

/-- Genuine convex feasibility counterexample to the intermediate unaligned dyadic stage-sum
inequality: exhibits a three-atom probability measure `P` on `Fin 3`, convex globally
`1`-Lipschitz constraint functions `f` on `EuclideanSpace ℝ (Fin 2)` with feasible set `{0}`,
measurable subgradient selections `g`, initial point `x₀ = (5, 0)`, and quadratic Hölderian
growth `HasHolderGrowth P f 0 x₀ (1 / 10) 2 (1 / 4)` together with an explicit trajectory `ωSeq`
whose first hitting times `k₀ = 0, k₁ = 1, k₂ = 2` for the unaligned forward schedule
`dyadicLevel 1 5` at target accuracy `ε = 1` and threshold `1 - Γ = 4 / 5` (`Γ = 1 / 5 < 1 / 4`,
`L = 1`, `p = 1 / 5`) yield a floored stage sum of `4 + 12 + 32 = 48 > 44 = p * growthIterBound`.
-/
theorem unaligned_dyadic_proof_step_counterexample :
    ∃ (P : Measure (Fin 3)) (f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ z₀ : EuclideanSpace ℝ (Fin 2)) (ωSeq : ℕ → Fin 1 → Fin 3) (k : ℕ → ℕ),
      IsProbabilityMeasure P ∧
      (∀ ω, ConvexOn ℝ Set.univ (f ω)) ∧
      Measurable (Function.uncurry f) ∧
      (∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ (f ω y : EReal)) x) ∧
      Measurable (Function.uncurry g) ∧
      feasibleSet f = {0} ∧
      z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀ ∧
      Metric.infDist x₀ (feasibleSet f) = 5 ∧
      (∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
        ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ 1 * ‖x - y‖) ∧
      HasHolderGrowth P f z₀ x₀ (1 / 10) 2 (1 / 4) ∧
      (1 / 5 : ℝ) < 1 / 4 ∧
      (1 : ℝ) < 1 * Metric.infDist x₀ (feasibleSet f) ∧
      polyakFMIter f g le_rfl x₀ ωSeq 0 = x₀ ∧
      P.real (sublevelSet f x₀ (dyadicLevel 1 5 1)) = 3 / 4 ∧
      P.real (sublevelSet f (polyakFMIter f g le_rfl x₀ ωSeq 1) (dyadicLevel 1 5 1)) = 1 ∧
      P.real (sublevelSet f (polyakFMIter f g le_rfl x₀ ωSeq 1) (dyadicLevel 1 5 2)) = 1 / 2 ∧
      P.real (sublevelSet f (polyakFMIter f g le_rfl x₀ ωSeq 2) (dyadicLevel 1 5 2)) = 1 ∧
      (∀ i, (1 - (1 / 5 : ℝ) ≤
          P.real (sublevelSet f (polyakFMIter f g le_rfl x₀ ωSeq (k i)) (dyadicLevel 1 5 i))) ∧
        ∀ m < k i, ¬ (1 - (1 / 5 : ℝ) ≤
          P.real (sublevelSet f (polyakFMIter f g le_rfl x₀ ωSeq m) (dyadicLevel 1 5 i)))) ∧
      k 0 = 0 ∧ k 1 = 1 ∧ k 2 = 2 ∧
      dyadicNumStages 1 5 1 = 3 ∧
      (∑ i ∈ Finset.Icc 1 (dyadicNumStages 1 5 1),
        Nat.floor ((1 * Metric.infDist (polyakFMIter f g le_rfl x₀ ωSeq (k (i - 1)))
          (feasibleSet f) / dyadicLevel 1 5 i) ^ 2)) = 48 ∧
      (let p : ℝ := 1 - (1 - (1 / 5 : ℝ)) ^ 1
       p = 1 / 5 ∧
       p * growthIterBound 1 (1 / 10) 2 1 5 p = 44 ∧
       44 < ((∑ i ∈ Finset.Icc 1 (dyadicNumStages 1 5 1),
         Nat.floor ((1 * Metric.infDist (polyakFMIter f g le_rfl x₀ ωSeq (k (i - 1)))
           (feasibleSet f) / dyadicLevel 1 5 i) ^ 2) : ℕ) : ℝ)) := by
  classical
  have hex : ∀ i : ℕ, ∃ m : ℕ, (1 - (1 / 5 : ℝ)) ≤ witness2P.real (sublevelSet witness2F
      (polyakFMIter witness2F witness2G le_rfl w2X0 witness2OmegaSeq m)
      (dyadicLevel 1 5 i)) := by
    intro i
    rcases i with _ | _ | i
    · refine ⟨0, ?_⟩
      rw [witness2_iter_zero, witness2_sublevel_x0_stage0]
      norm_num
    · refine ⟨1, ?_⟩
      rw [witness2_iter_one, witness2_sublevel_x1_stage1]
      norm_num
    · refine ⟨i + 2, ?_⟩
      rw [witness2_sublevel_tail (i + 2) (by omega)]
      norm_num
  let k : ℕ → ℕ := fun i ↦ Nat.find (hex i)
  have hk0 : k 0 = 0 := by
    refine (Nat.find_eq_zero (hex 0)).2 ?_
    rw [witness2_iter_zero, witness2_sublevel_x0_stage0]
    norm_num
  have hk1 : k 1 = 1 := by
    refine (Nat.find_eq_iff (hex 1)).2 ⟨?_, fun m hm ↦ ?_⟩
    · rw [witness2_iter_one, witness2_sublevel_x1_stage1]
      norm_num
    · obtain rfl : m = 0 := by omega
      rw [witness2_iter_zero, witness2_sublevel_x0_stage1]
      norm_num
  have hk2 : k 2 = 2 := by
    refine (Nat.find_eq_iff (hex 2)).2 ⟨?_, fun m hm ↦ ?_⟩
    · rw [witness2_iter_two, witness2_sublevel_x2_stage2]
      norm_num
    · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · have : IsProbabilityMeasure witness2P := isProbabilityMeasure_witness2P
        have hle_mono : witness2P.real (sublevelSet witness2F w2X0 (dyadicLevel 1 5 2)) ≤
            witness2P.real (sublevelSet witness2F w2X0 (dyadicLevel 1 5 1)) := by
          refine measureReal_mono (sublevelSet_mono witness2F w2X0 ?_)
            (measure_ne_top witness2P _)
          exact dyadicLevel_antitone zero_le_one (by norm_num) (by norm_num)
        rw [witness2_iter_zero]
        linarith [witness2_sublevel_x0_stage1]
      · rw [witness2_iter_one, witness2_sublevel_x1_stage2]
        norm_num
  have hI : dyadicNumStages 1 5 1 = 3 := by
    have hlog_gt : 2 < Real.logb 2 (1 * 5 / 1) := by
      rw [show (1 * 5 / 1 : ℝ) = 5 by norm_num,
        Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]
      norm_num
    have hlog_lt : Real.logb 2 (1 * 5 / 1) < 3 := by
      rw [show (1 * 5 / 1 : ℝ) = 5 by norm_num,
        Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
      norm_num
    rw [dyadicNumStages_def, Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by exact_mod_cast hlog_gt, by exact_mod_cast hlog_lt.le⟩
  have hsum : (∑ i ∈ Finset.Icc 1 (dyadicNumStages 1 5 1),
      Nat.floor ((1 * Metric.infDist
        (polyakFMIter witness2F witness2G le_rfl w2X0 witness2OmegaSeq (k (i - 1)))
        (feasibleSet witness2F) / dyadicLevel 1 5 i) ^ 2)) = 48 := by
    rw [hI, show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have ht1 : Nat.floor ((1 * Metric.infDist
        (polyakFMIter witness2F witness2G le_rfl w2X0 witness2OmegaSeq (k (1 - 1)))
        (feasibleSet witness2F) / dyadicLevel 1 5 1) ^ 2) = 4 := by
      simp only [Nat.sub_self, hk0, witness2_iter_zero, witness2_infDist_eq_norm,
        dyadicLevel_def, pow_one]
      rw [div_pow, mul_pow, show ‖w2X0‖ ^ 2 = 25 by rw [w2X0, vec2_norm_sq]; norm_num]
      norm_num
    have ht2 : Nat.floor ((1 * Metric.infDist
        (polyakFMIter witness2F witness2G le_rfl w2X0 witness2OmegaSeq (k (2 - 1)))
        (feasibleSet witness2F) / dyadicLevel 1 5 2) ^ 2) = 12 := by
      simp only [show 2 - 1 = 1 by rfl, hk1, witness2_iter_one, witness2_infDist_eq_norm,
        dyadicLevel_def]
      rw [div_pow, mul_pow, w2X1_norm_sq]
      norm_num
    have ht3 : Nat.floor ((1 * Metric.infDist
        (polyakFMIter witness2F witness2G le_rfl w2X0 witness2OmegaSeq (k (3 - 1)))
        (feasibleSet witness2F) / dyadicLevel 1 5 3) ^ 2) = 32 := by
      simp only [show 3 - 1 = 2 by rfl, hk2, witness2_iter_two, witness2_infDist_eq_norm,
        dyadicLevel_def]
      rw [div_pow, mul_pow, w2X2_norm_sq]
      norm_num
    rw [ht1, ht2, ht3]
    norm_num
  refine ⟨witness2P, witness2F, witness2G, w2X0, 0, witness2OmegaSeq, k,
    isProbabilityMeasure_witness2P, witness2F_convex, witness2F_measurable,
    witness2G_mem_subdifferential, witness2G_measurable, feasibleSet_witness2F,
    witness2Z0_mem_nearestPts, ?_, ?_, witness2_hasHolderGrowth, by norm_num, ?_,
    witness2_iter_zero, witness2_sublevel_x0_stage1, ?_, ?_, ?_, ?_,
    hk0, hk1, hk2, hI, hsum, ?_⟩
  · rw [witness2_infDist_eq_norm]
    have hsq : ‖w2X0‖ ^ 2 = 5 ^ 2 := by
      rw [w2X0, vec2_norm_sq]
      norm_num
    have hn : 0 ≤ ‖w2X0‖ := norm_nonneg _
    nlinarith
  · exact fun ω ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      fun x _ y _ ↦ witness2F_lipschitz ω x y⟩
  · rw [witness2_infDist_eq_norm]
    have hsq : ‖w2X0‖ ^ 2 = 5 ^ 2 := by
      rw [w2X0, vec2_norm_sq]
      norm_num
    have hn : 0 ≤ ‖w2X0‖ := norm_nonneg _
    nlinarith
  · rw [witness2_iter_one, witness2_sublevel_x1_stage1]
  · rw [witness2_iter_one, witness2_sublevel_x1_stage2]
  · rw [witness2_iter_two, witness2_sublevel_x2_stage2]
  · exact fun i ↦ ⟨Nat.find_spec (hex i), fun m hm ↦ Nat.find_min (hex i) hm⟩
  · intro p
    have hp : p = 1 / 5 := by
      dsimp [p]
      norm_num
    have hrhs : p * growthIterBound 1 (1 / 10) 2 1 5 p = 44 := by
      rw [hp, growthIterBound_def, growthMinFactor_def, ite_eq_right (by norm_num)]
      have h4 : (4 : ℝ) ^ (1 - 1 / (2 : ℝ)) = 2 := by
        rw [show (1 - 1 / (2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
        norm_num
      have hlog : 2 < Real.logb 2 (1 * 5 / 1) := by
        rw [show (1 * 5 / 1 : ℝ) = 5 by norm_num,
          Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]
        norm_num
      have hmin : min (1 / ((4 : ℝ) ^ (1 - 1 / (2 : ℝ)) - 1))
          (Real.logb 2 (1 * 5 / 1)) = 1 := by
        rw [h4]
        norm_num
        linarith
      rw [hmin]
      simp only [Real.one_rpow, mul_one, one_div, inv_pow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    refine ⟨hp, hrhs, ?_⟩
    rw [hsum]
    norm_num

end WitnessTwo

end Papers.arxiv_2108_12029
