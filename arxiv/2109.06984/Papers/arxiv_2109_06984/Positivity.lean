module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ben-Naim, P. L. Krapivsky, "Monotonicity
   in the averaging process", arXiv:2109.06984 (v1), https://arxiv.org/abs/2109.06984, DOI:
   https://doi.org/10.1088/1751-8121/ac354f. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06984.AveragingProcess
public import Papers.arxiv_2109_06984.DispersionExtrema
public import Papers.arxiv_2109_06984.Monotonicity
public import Papers.arxiv_2109_06984.SelfSimilarProfile
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Strictly Positive Agents in the Averaging Process

This module formalizes Section 4 (``) of E. Ben-Naim and P. L. Krapivsky,
*Monotonicity in the averaging process* (`arXiv:2109.06984v1`), analyzing agents whose opinion
remains strictly above the average (`v > 0`).

## Main declarations

- `Papers.arxiv_2109_06984.positivityGain` and
  `Papers.arxiv_2109_06984.positivityOp`: linear evolution operator governing the density
  `P(v, t)` of strictly positive agents (`\eqref{Pvt-eq}`).
- `Papers.arxiv_2109_06984.positivityOp_reflect`: dual evolution law for strictly negative
  agents (`v < 0`) under an even background distribution `F`.
- `Papers.arxiv_2109_06984.integral_Ioi_positivityOp_eq`: exact rate equation
  `dP(t)/dt = -∫_0^∞ du P(u, t) ∫_u^∞ dv F(v, t)` for the total fraction of positive agents
  (`\eqref{Pt-eq}`).
- `Papers.arxiv_2109_06984.selfSimilarPositive`,
  `Papers.arxiv_2109_06984.integral_Ioi_selfSimilarPositive_eq`, and
  `Papers.arxiv_2109_06984.positivityScalingOp`: self-similar scaling form
  `P(v, t) = e^{-β t} e^{t/4} Pscr(v e^{t/4})` (`\eqref{Pvt-scaling}`), integrated decay
  `∫_0^∞ dv P(v, t) = B e^{-β t}` (`\eqref{Pt}`), and the linear integro-differential eigenvalue
  operator (`\eqref{PV-eq}`).
- `Papers.arxiv_2109_06984.selfSimilarPositive_solves_iff`: exact equivalence between solving
  `\eqref{Pvt-eq}` and solving the scaling eigenvalue problem `\eqref{PV-eq}`.
- `Papers.arxiv_2109_06984.tendsto_rpow_mul_positivityGain_right`,
  `Papers.arxiv_2109_06984.tendsto_rpow_mul_positivityGain_rpow_right`,
  `Papers.arxiv_2109_06984.positivityTailScalingOp`, and
  `Papers.arxiv_2109_06984.rpow_neg_solves_positivityTail_iff`: rigorous large-`V` asymptotic
  reduction `2 ∫_0^∞ dU Pscr(U) Fscr(2V - U) ~ 2 Pscr(2V)` (`\eqref{PV-asymp}`) and power-law
  dispersion relation `β = (5 - μ)/4 - 2^{1 - μ}` (`\eqref{beta-mu}`).
- `Papers.arxiv_2109_06984.scalingProfile_lt_rpow_of_lt_four`: whenever `μ < 4` and `V ≥ 1`,
  the background scaling profile `scalingProfile V` is strictly smaller than the algebraic tail
  `V^{-μ}` (`monotonicity.tex:520-523`).

## Source correspondence

- `\eqref{Pvt-eq}` (`monotonicity.tex:445`): `positivityOp`.
- `\eqref{Pt-eq}` (`monotonicity.tex:453`): `integral_Ioi_positivityOp_eq`.
- `\eqref{Pvt-scaling}` (`monotonicity.tex:462`): `selfSimilarPositive`.
- `\eqref{PV-eq}` (`monotonicity.tex:480`): `positivityScalingOp`, `selfSimilarPositive_solves_iff`.
- `\eqref{PV-asymp}` (`monotonicity.tex:502`): `tendsto_rpow_mul_positivityGain_right`,
  `tendsto_rpow_mul_positivityGain_rpow_right`, `positivityTailScalingOp`.
- `\eqref{beta-mu}` (`monotonicity.tex:509`): `rpow_neg_solves_positivityTail_iff`,
  `scalingProfile_lt_rpow_of_lt_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06984

open MeasureTheory Set Topology

/-! ### Linear Evolution Operator for Strictly Positive Agents -/

/-- Gain term `2 ∫_0^∞ du P(u) F(2v - u)` in the evolution equation for strictly positive
agents (`\eqref{Pvt-eq}`). -/
noncomputable def positivityGain (P F : ℝ → ℝ) (v : ℝ) : ℝ :=
  2 * ∫ u in Ioi (0 : ℝ), P u * F (2 * v - u)

/-- Right-hand side `2 ∫_0^∞ du P(u) F(2v - u) - P(v)` of the linear evolution equation for
the density `P(v, t)` of strictly positive agents (`\eqref{Pvt-eq}`). -/
noncomputable def positivityOp (P F : ℝ → ℝ) (v : ℝ) : ℝ :=
  positivityGain P F v - P v

theorem positivityGain_def (P F : ℝ → ℝ) (v : ℝ) :
    positivityGain P F v = 2 * ∫ u in Ioi (0 : ℝ), P u * F (2 * v - u) := by
  rfl

theorem positivityOp_def (P F : ℝ → ℝ) (v : ℝ) :
    positivityOp P F v = positivityGain P F v - P v := by
  rfl

/-- Dual symmetry for strictly negative agents: when `F` is even (`F(-w) = F(w)`), the
reflected density `P_neg(v) = P(-v)` satisfies the complementary half-line equation over
`Iio 0`. -/
theorem positivityOp_reflect {P F : ℝ → ℝ} (heven : ∀ w : ℝ, F (-w) = F w) (v : ℝ) :
    positivityOp P F (-v) =
      (2 * ∫ u in Iio (0 : ℝ), P (-u) * F (2 * v - u)) - P (-v) := by
  simp only [positivityOp_def, positivityGain_def]
  congr 1
  congr 1
  have hcomp := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun x ↦ P x * F (2 * (-v) - x)) u) (-1 : ℝ)
  have hnorm : |(-1 : ℝ)⁻¹| = 1 := by norm_num
  rw [hnorm, one_smul] at hcomp
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio, ← hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hmem : (-1 : ℝ) * u ∈ Ioi (0 : ℝ) ↔ u ∈ Iio (0 : ℝ) := by
    simp only [mem_Ioi, mem_Iio]
    constructor <;> intro h <;> linarith
  by_cases hu : u ∈ Iio (0 : ℝ)
  · have hu' : (-1 : ℝ) * u ∈ Ioi (0 : ℝ) := hmem.mpr hu
    rw [indicator_of_mem hu', indicator_of_mem hu]
    have harg : 2 * (-v) - (-1 : ℝ) * u = -(2 * v - u) := by ring
    rw [harg, heven]
    ring_nf
  · have hu' : (-1 : ℝ) * u ∉ Ioi (0 : ℝ) := fun h ↦ hu (hmem.mp h)
    rw [indicator_of_notMem hu', indicator_of_notMem hu]

/-! ### Rate Equation for the Total Fraction of Positive Agents -/

private lemma integral_Ioi_zero_shift_mul_two (F : ℝ → ℝ) (u : ℝ) :
    2 * (∫ v in Ioi (0 : ℝ), F (2 * v - u)) = ∫ w in Ioi (-u), F w := by
  have hscale :
      2 * (∫ v in Ioi (0 : ℝ), F (2 * v - u)) = ∫ y in Ioi (0 : ℝ), F (y - u) := by
    have hcomp := integral_comp_mul_left_Ioi (fun y : ℝ ↦ F (y - u)) (0 : ℝ) two_pos
    rw [hcomp]
    simp [smul_eq_mul]
  rw [hscale, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hsub := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ ↦ (Ioi (-u)).indicator F y) u
  rw [← hsub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hmem : y - u ∈ Ioi (-u) ↔ y ∈ Ioi (0 : ℝ) := by
    simp only [mem_Ioi]
    constructor <;> intro h <;> linarith
  by_cases hy : y ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hy, indicator_of_mem (hmem.mpr hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (fun h ↦ hy (hmem.mp h))]

private lemma integral_Ioi_neg_eq_Iio {F : ℝ → ℝ} (heven : ∀ w : ℝ, F (-w) = F w) (u : ℝ) :
    (∫ w in Ioi (-u), F w) = ∫ w in Iio u, F w := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio]
  have hcomp := Measure.integral_comp_mul_left
    (fun w : ℝ ↦ (Ioi (-u)).indicator F w) (-1 : ℝ)
  have hnorm : |(-1 : ℝ)⁻¹| = 1 := by norm_num
  rw [hnorm, one_smul] at hcomp
  rw [← hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  have hmem : (-1 : ℝ) * w ∈ Ioi (-u) ↔ w ∈ Iio u := by
    simp only [mem_Ioi, mem_Iio]
    constructor <;> intro h <;> linarith
  by_cases hw : w ∈ Iio u
  · rw [indicator_of_mem (hmem.mpr hw), indicator_of_mem hw]
    have hw_neg : (-1 : ℝ) * w = -w := by ring
    rw [hw_neg, heven]
  · rw [indicator_of_notMem (fun h ↦ hw (hmem.mp h)), indicator_of_notMem hw]

private lemma integral_Iio_add_integral_Ioi {F : ℝ → ℝ} (hF : Integrable F) (u : ℝ) :
    (∫ w in Iio u, F w) + (∫ w in Ioi u, F w) = ∫ w : ℝ, F w := by
  have hunion : Iio u ∪ Ioi u = {u}ᶜ := Iio_union_Ioi
  have hdisj : Disjoint (Iio u) (Ioi u) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  rw [← setIntegral_union hdisj measurableSet_Ioi hF.integrableOn hF.integrableOn, hunion,
    ← integral_indicator (measurableSet_singleton u).compl]
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {w : ℝ | ({u}ᶜ : Set ℝ).indicator F w ≠ F w} ⊆ ({u} : Set ℝ) := by
    intro w hw
    by_contra hwu
    exact hw (indicator_of_mem hwu F)
  exact measure_mono_null hsub (measure_singleton u)

private lemma integrable_positivity_prod_uv {P F : ℝ → ℝ} (hP : IntegrableOn P (Ioi (0 : ℝ)))
    (hF : Integrable F) :
    Integrable
      (Function.uncurry fun u v : ℝ ↦
        (Ioi (0 : ℝ)).indicator P u * (Ioi (0 : ℝ)).indicator (fun y ↦ F (2 * y - u)) v)
      (volume.prod volume) := by
  have hP_ind : Integrable ((Ioi (0 : ℝ)).indicator P) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hP
  have hqmp :
      QuasiMeasurePreserving (fun a : ℝ × ℝ ↦ 2 * a.2 - a.1) (volume.prod volume) volume := by
    have h1 : QuasiMeasurePreserving (fun a : ℝ × ℝ ↦ (2 * a.2, a.1))
        (volume.prod volume) (volume.prod volume) := by
      let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
        { toFun := fun a ↦ (a.1, (2 : ℝ) * a.2)
          invFun := fun a ↦ (a.1, (2 : ℝ)⁻¹ * a.2)
          left_inv := fun a ↦ Prod.ext rfl (inv_mul_cancel_left₀ two_ne_zero a.2)
          right_inv := fun a ↦ Prod.ext rfl (mul_inv_cancel_left₀ two_ne_zero a.2)
          map_add' := fun a b ↦ Prod.ext rfl (mul_add (2 : ℝ) a.2 b.2)
          map_smul' := fun r a ↦ Prod.ext rfl (by simp [mul_left_comm]) }
      have hdet : LinearMap.det e.toLinearMap ≠ 0 := by
        rw [← LinearEquiv.coe_det]
        exact Units.ne_zero _
      have hmap : (fun a : ℝ × ℝ ↦ (2 * a.2, a.1)) = Prod.swap ∘ e := by
        ext a <;> simp [e]
      rw [hmap]
      exact (Measure.measurePreserving_swap).quasiMeasurePreserving.comp
        (Measure.LinearMap.quasiMeasurePreserving (volume.prod volume) e.toLinearMap hdet)
    have h2 : QuasiMeasurePreserving (fun b : ℝ × ℝ ↦ b.1 - b.2)
        (volume.prod volume) volume :=
      quasiMeasurePreserving_sub volume volume
    have hcomp :
        (fun a : ℝ × ℝ ↦ 2 * a.2 - a.1) =
          (fun b : ℝ × ℝ ↦ b.1 - b.2) ∘ (fun a : ℝ × ℝ ↦ (2 * a.2, a.1)) := by
      ext a
      simp
    rw [hcomp]
    exact h2.comp h1
  have hF_asm :
      AEStronglyMeasurable
        (Function.uncurry fun u v : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun y ↦ F (2 * y - u)) v)
        (volume.prod volume) := by
    have hset : MeasurableSet {a : ℝ × ℝ | a.2 ∈ Ioi (0 : ℝ)} :=
      measurableSet_Ioi.preimage measurable_snd
    have h_ind_eq :
        (Function.uncurry fun u v : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun y ↦ F (2 * y - u)) v) =
          {a : ℝ × ℝ | a.2 ∈ Ioi (0 : ℝ)}.indicator (fun a : ℝ × ℝ ↦ F (2 * a.2 - a.1)) := by
      ext ⟨u, v⟩
      by_cases hv : 0 < v <;> simp [Function.uncurry, hv]
    rw [h_ind_eq]
    exact (hF.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).indicator hset
  have hasm :
      AEStronglyMeasurable
        (Function.uncurry fun u v : ℝ ↦
          (Ioi (0 : ℝ)).indicator P u * (Ioi (0 : ℝ)).indicator (fun y ↦ F (2 * y - u)) v)
        (volume.prod volume) :=
    (hP_ind.aestronglyMeasurable.comp_fst).mul hF_asm
  rw [integrable_prod_iff hasm]
  refine ⟨Filter.Eventually.of_forall fun u ↦ ?_, ?_⟩
  · have hinner : Integrable (fun v : ℝ ↦ F (2 * v - u)) := by
      have h1 : Integrable (fun y : ℝ ↦ F ((2 : ℝ) * y)) := hF.comp_mul_left' two_ne_zero
      have h2 : Integrable (fun v : ℝ ↦ F ((2 : ℝ) * (v - u / 2))) := h1.comp_sub_right (u / 2)
      refine h2.congr (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only
      congr 1
      ring
    have hinner_ind : Integrable ((Ioi (0 : ℝ)).indicator (fun v : ℝ ↦ F (2 * v - u))) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hinner.integrableOn
    simpa [Function.uncurry] using hinner_ind.const_mul ((Ioi (0 : ℝ)).indicator P u)
  · refine (hP_ind.norm.const_mul ((1 / 2 : ℝ) * ∫ w : ℝ, ‖F w‖)).mono'
      (hasm.norm.integral_prod_right') (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [Function.uncurry, norm_mul, integral_const_mul, norm_norm]
    have hpos_int :
        (∫ v : ℝ, ‖(Ioi (0 : ℝ)).indicator (fun y ↦ F (2 * y - u)) v‖) =
          ∫ v in Ioi (0 : ℝ), ‖F (2 * v - u)‖ := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      by_cases hv : v ∈ Ioi (0 : ℝ) <;> simp [hv]
    have hsub_le :
        (∫ v in Ioi (0 : ℝ), ‖F (2 * v - u)‖) ≤ ∫ v : ℝ, ‖F (2 * v - u)‖ := by
      refine setIntegral_le_integral ?_ (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      have h1 : Integrable (fun y : ℝ ↦ ‖F ((2 : ℝ) * y)‖) :=
        hF.norm.comp_mul_left' two_ne_zero
      have h2 : Integrable (fun v : ℝ ↦ ‖F ((2 : ℝ) * (v - u / 2))‖) :=
        h1.comp_sub_right (u / 2)
      refine h2.congr (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only
      congr 2
      ring
    have hfull : (∫ v : ℝ, ‖F (2 * v - u)‖) = (1 / 2 : ℝ) * ∫ w : ℝ, ‖F w‖ := by
      have hshift : (∫ v : ℝ, ‖F (2 * v - u)‖) = ∫ y : ℝ, ‖F ((2 : ℝ) * y)‖ := by
        have := integral_sub_right_eq_self (μ := volume)
          (fun y : ℝ ↦ ‖F ((2 : ℝ) * y)‖) (u / 2)
        refine Eq.trans ?_ this
        refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
        dsimp only
        congr 2
        ring
      rw [hshift]
      have hcomp := Measure.integral_comp_mul_left (fun w : ℝ ↦ ‖F w‖) (2 : ℝ)
      have hnorm2 : |(2 : ℝ)⁻¹| = 1 / 2 := by norm_num
      rw [hnorm2, smul_eq_mul] at hcomp
      exact hcomp
    have hbound :
        (∫ v : ℝ, ‖(Ioi (0 : ℝ)).indicator (fun y ↦ F (2 * y - u)) v‖) ≤
          (1 / 2 : ℝ) * ∫ w : ℝ, ‖F w‖ := by
      linarith
    have hnorm_rhs :
        ‖∫ v : ℝ, ‖(Ioi (0 : ℝ)).indicator (fun y ↦ F (2 * y - u)) v‖‖ =
          ∫ v : ℝ, ‖(Ioi (0 : ℝ)).indicator (fun y ↦ F (2 * y - u)) v‖ :=
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    rw [hnorm_rhs]
    calc
      ‖(Ioi (0 : ℝ)).indicator P u‖ *
          ∫ v : ℝ, ‖(Ioi (0 : ℝ)).indicator (fun y ↦ F (2 * y - u)) v‖ ≤
          ‖(Ioi (0 : ℝ)).indicator P u‖ * ((1 / 2 : ℝ) * ∫ w : ℝ, ‖F w‖) :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ = ((1 / 2 : ℝ) * ∫ w : ℝ, ‖F w‖) * ‖(Ioi (0 : ℝ)).indicator P u‖ :=
        mul_comm _ _

/-- Total positive fraction rate equation (`\eqref{Pt-eq}`): for a normalized symmetric
distribution `F` (`F(-w) = F(w)`, `∫ F = 1`), integrating the evolution equation `\eqref{Pvt-eq}`
over `v ∈ (0, ∞)` yields `dP/dt = -∫_0^∞ du P(u) ∫_u^∞ dv F(v)`. -/
theorem integral_Ioi_positivityOp_eq {P F : ℝ → ℝ} (hP : IntegrableOn P (Ioi (0 : ℝ)))
    (hF : Integrable F) (heven : ∀ w : ℝ, F (-w) = F w) (hmass : (∫ w : ℝ, F w) = 1) :
    (∫ v in Ioi (0 : ℝ), positivityOp P F v) =
      -∫ u in Ioi (0 : ℝ), P u * ∫ w in Ioi u, F w := by
  have hprod_vu :
      Integrable
        (Function.uncurry fun v u : ℝ ↦
          (Ioi (0 : ℝ)).indicator P u * (Ioi (0 : ℝ)).indicator (fun y ↦ F (2 * y - u)) v)
        (volume.prod volume) :=
    (integrable_positivity_prod_uv hP hF).swap
  have hgain_int : IntegrableOn (positivityGain P F) (Ioi (0 : ℝ)) := by
    have hint := hprod_vu.integral_prod_left.const_mul (2 : ℝ)
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hint.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [Function.uncurry]
    by_cases hv : v ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hv, positivityGain_def, ← integral_indicator measurableSet_Ioi]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [hu, hv]
    · rw [indicator_of_notMem hv]
      have hzero :
          (∫ u : ℝ,
            (Ioi (0 : ℝ)).indicator P u * (Ioi (0 : ℝ)).indicator (fun y ↦ F (2 * y - u)) v) =
            0 := by
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        simp [hv]
      rw [hzero, mul_zero]
  have hswap :
      (∫ v in Ioi (0 : ℝ), positivityGain P F v) =
        ∫ u in Ioi (0 : ℝ), P u * (2 * ∫ v in Ioi (0 : ℝ), F (2 * v - u)) := by
    have h1 :
        (∫ v in Ioi (0 : ℝ), positivityGain P F v) =
          2 * ∫ v : ℝ, ∫ u : ℝ,
            (Ioi (0 : ℝ)).indicator P u * (Ioi (0 : ℝ)).indicator (fun y ↦ F (2 * y - u)) v := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      by_cases hv : v ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hv, positivityGain_def, ← integral_indicator measurableSet_Ioi]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [hu, hv]
      · rw [indicator_of_notMem hv]
        dsimp only
        have hzero :
            (∫ u : ℝ,
              (Ioi (0 : ℝ)).indicator P u * (Ioi (0 : ℝ)).indicator (fun y ↦ F (2 * y - u)) v) =
              0 := by
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u ↦ ?_)
          simp [hv]
        rw [hzero, mul_zero]
    rw [h1, integral_integral_swap hprod_vu, ← integral_const_mul,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.uncurry]
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hu, indicator_of_mem hu, integral_const_mul,
        ← integral_indicator measurableSet_Ioi]
      ring
    · rw [indicator_of_notMem hu, indicator_of_notMem hu]
      simp
  have hsub_int : IntegrableOn (fun u : ℝ ↦ P u * ∫ w in Ioi u, F w) (Ioi (0 : ℝ)) := by
    have hP_ind : Integrable ((Ioi (0 : ℝ)).indicator P) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hP
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (hP_ind.norm.const_mul (∫ w : ℝ, ‖F w‖)).mono' ?_
      (Filter.Eventually.of_forall fun u ↦ ?_)
    · have hmeas :
          AEStronglyMeasurable (fun u : ℝ ↦ ∫ w : ℝ, (Ioi u).indicator F w) volume := by
        have hset : MeasurableSet {a : ℝ × ℝ | a.1 < a.2} :=
          measurableSet_lt measurable_fst measurable_snd
        have hasm_prod :
            AEStronglyMeasurable
              (Function.uncurry fun u w : ℝ ↦ (Ioi u).indicator F w)
              (volume.prod volume) := by
          have heq :
              (Function.uncurry fun u w : ℝ ↦ (Ioi u).indicator F w) =
                {a : ℝ × ℝ | a.1 < a.2}.indicator (fun a : ℝ × ℝ ↦ F a.2) := by
            ext ⟨u, w⟩
            by_cases huw : u < w <;> simp [Function.uncurry, huw]
          rw [heq]
          exact (hF.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).indicator hset
        exact hasm_prod.integral_prod_right'
      have heq_ind :
          (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ P u * ∫ w in Ioi u, F w) =
            fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator P u * ∫ w : ℝ, (Ioi u).indicator F w := by
        ext u
        by_cases hu : u ∈ Ioi (0 : ℝ)
        · simp [hu, integral_indicator measurableSet_Ioi]
        · simp [hu]
      rw [heq_ind]
      exact hP_ind.aestronglyMeasurable.mul hmeas
    · by_cases hu : u ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hu, indicator_of_mem hu, norm_mul]
        have htail_le : ‖∫ w in Ioi u, F w‖ ≤ ∫ w : ℝ, ‖F w‖ := by
          calc
            ‖∫ w in Ioi u, F w‖ ≤ ∫ w in Ioi u, ‖F w‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ w : ℝ, ‖F w‖ :=
              setIntegral_le_integral hF.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        calc
          ‖P u‖ * ‖∫ w in Ioi u, F w‖ ≤ ‖P u‖ * ∫ w : ℝ, ‖F w‖ :=
            mul_le_mul_of_nonneg_left htail_le (norm_nonneg _)
          _ = (∫ w : ℝ, ‖F w‖) * ‖P u‖ := mul_comm _ _
      · simp [hu]
  have hterm :
      (∫ u in Ioi (0 : ℝ), P u * (2 * ∫ v in Ioi (0 : ℝ), F (2 * v - u))) =
        (∫ u in Ioi (0 : ℝ), P u) - ∫ u in Ioi (0 : ℝ), P u * ∫ w in Ioi u, F w := by
    rw [← integral_sub hP hsub_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [integral_Ioi_zero_shift_mul_two F u, integral_Ioi_neg_eq_Iio heven u]
    have hsplit := integral_Iio_add_integral_Ioi hF u
    rw [hmass] at hsplit
    calc
      P u * (∫ w in Iio u, F w) = P u * (1 - ∫ w in Ioi u, F w) := by
        congr 1
        linarith
      _ = P u - P u * ∫ w in Ioi u, F w := by ring
  have hfn : (fun v : ℝ ↦ positivityOp P F v) = fun v : ℝ ↦ positivityGain P F v - P v := by
    ext v
    rfl
  rw [hfn, integral_sub hgain_int hP, hswap, hterm]
  ring

/-! ### Self-Similar Scaling Form, Eigenvalue Problem, and Asymptotic Dispersion -/

/-- Self-similar scaling form `P(v, t) = e^{-β t} e^{t/4} Pscr(v e^{t/4})` for the density of
strictly positive agents (`\eqref{Pvt-scaling}`). -/
noncomputable def selfSimilarPositive (β : ℝ) (Pscr : ℝ → ℝ) (v t : ℝ) : ℝ :=
  Real.exp (-β * t) * Real.exp (t / 4) * Pscr (v * Real.exp (t / 4))

/-- Linear integro-differential eigenvalue operator
`2 ∫_0^∞ dU Pscr(U) Fscr(2V - U) - ((V/4) Pscr'(V) + (5/4 - β) Pscr(V))` governing the scaling
function `Pscr(V)` (`\eqref{PV-eq}`). -/
noncomputable def positivityScalingOp (β : ℝ) (Pscr Fscr : ℝ → ℝ) (V : ℝ) : ℝ :=
  (2 * ∫ U in Ioi (0 : ℝ), Pscr U * Fscr (2 * V - U)) -
    ((V / 4) * deriv Pscr V + (5 / 4 - β) * Pscr V)

/-- Large-`V` asymptotic difference-differential operator
`2 Pscr(2V) - ((V/4) Pscr'(V) + (5/4 - β) Pscr(V))` (`\eqref{PV-asymp}`). -/
noncomputable def positivityTailScalingOp (β : ℝ) (Pscr : ℝ → ℝ) (V : ℝ) : ℝ :=
  2 * Pscr (2 * V) - ((V / 4) * deriv Pscr V + (5 / 4 - β) * Pscr V)

@[simp]
theorem selfSimilarPositive_apply (β : ℝ) (Pscr : ℝ → ℝ) (v t : ℝ) :
    selfSimilarPositive β Pscr v t =
      Real.exp (-β * t) * Real.exp (t / 4) * Pscr (v * Real.exp (t / 4)) := by
  rfl

@[simp]
theorem positivityScalingOp_apply (β : ℝ) (Pscr Fscr : ℝ → ℝ) (V : ℝ) :
    positivityScalingOp β Pscr Fscr V =
      (2 * ∫ U in Ioi (0 : ℝ), Pscr U * Fscr (2 * V - U)) -
        ((V / 4) * deriv Pscr V + (5 / 4 - β) * Pscr V) := by
  rfl

@[simp]
theorem positivityTailScalingOp_apply (β : ℝ) (Pscr : ℝ → ℝ) (V : ℝ) :
    positivityTailScalingOp β Pscr V =
      2 * Pscr (2 * V) - ((V / 4) * deriv Pscr V + (5 / 4 - β) * Pscr V) := by
  rfl

/-- Integrating the self-similar positive agent density
`P(v, t) = e^{-β t} e^{t / 4} Pscr(v e^{t / 4})` over `v ∈ (0, ∞)` yields
`∫_0^∞ dv P(v, t) = (∫_0^∞ dV Pscr(V)) e^{-β t}` (`\eqref{Pt}`, `\eqref{Pvt-scaling}`). -/
theorem integral_Ioi_selfSimilarPositive_eq (β : ℝ) (Pscr : ℝ → ℝ) (t : ℝ) :
    (∫ v in Ioi (0 : ℝ), selfSimilarPositive β Pscr v t) =
      (∫ V in Ioi (0 : ℝ), Pscr V) * Real.exp (-β * t) := by
  set s : ℝ := Real.exp (t / 4)
  have hs : 0 < s := Real.exp_pos (t / 4)
  have hcomp := integral_comp_mul_left_Ioi Pscr (0 : ℝ) hs
  rw [mul_zero, smul_eq_mul] at hcomp
  have hrew :
      (∫ v in Ioi (0 : ℝ), selfSimilarPositive β Pscr v t) =
        (Real.exp (-β * t) * s) * ∫ v in Ioi (0 : ℝ), Pscr (s * v) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    simp only [selfSimilarPositive_apply, s]
    have hv : v * Real.exp (t / 4) = Real.exp (t / 4) * v := mul_comm v _
    rw [hv]
  rw [hrew, hcomp]
  calc
    (Real.exp (-β * t) * s) * (s⁻¹ * ∫ V in Ioi (0 : ℝ), Pscr V) =
        (s * s⁻¹) * ((∫ V in Ioi (0 : ℝ), Pscr V) * Real.exp (-β * t)) := by
      ring
    _ = (∫ V in Ioi (0 : ℝ), Pscr V) * Real.exp (-β * t) := by
      rw [mul_inv_cancel₀ hs.ne', one_mul]

/-- Time derivative of the self-similar positive agent density `P(v, t)`. -/
theorem hasDerivAt_selfSimilarPositive_t {β : ℝ} {Pscr : ℝ → ℝ} {v t : ℝ}
    (hPscr : DifferentiableAt ℝ Pscr (v * Real.exp (t / 4))) :
    HasDerivAt (fun s : ℝ ↦ selfSimilarPositive β Pscr v s)
      (Real.exp (-β * t) * Real.exp (t / 4) *
        ((1 / 4 - β) * Pscr (v * Real.exp (t / 4)) +
          ((v * Real.exp (t / 4)) / 4) * deriv Pscr (v * Real.exp (t / 4)))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-β * s)) (Real.exp (-β * t) * (-β)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-β)).exp
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 4)) (Real.exp (t / 4) * (1 / 4)) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ s / 4) (1 / 4) t := by
      simpa using (hasDerivAt_id t).div_const (4 : ℝ)
    simpa using hd.exp
  have harg : HasDerivAt (fun s : ℝ ↦ v * Real.exp (s / 4))
      (v * (Real.exp (t / 4) * (1 / 4))) t :=
    h2.const_mul v
  have h3 : HasDerivAt (fun s : ℝ ↦ Pscr (v * Real.exp (s / 4)))
      (deriv Pscr (v * Real.exp (t / 4)) * (v * (Real.exp (t / 4) * (1 / 4)))) t :=
    hPscr.hasDerivAt.comp t harg
  have hprod := (h1.mul h2).mul h3
  have hfun :
      (fun s : ℝ ↦ selfSimilarPositive β Pscr v s) =
        (((fun s : ℝ ↦ Real.exp (-β * s)) * fun s : ℝ ↦ Real.exp (s / 4)) *
          fun s : ℝ ↦ Pscr (v * Real.exp (s / 4))) := by
    ext s
    simp [selfSimilarPositive_apply]
  have hval :
      ((Real.exp (-β * t) * -β * Real.exp (t / 4) +
          Real.exp (-β * t) * (Real.exp (t / 4) * (1 / 4))) * Pscr (v * Real.exp (t / 4)) +
        ((fun s : ℝ ↦ Real.exp (-β * s)) * fun s : ℝ ↦ Real.exp (s / 4)) t *
          (deriv Pscr (v * Real.exp (t / 4)) * (v * (Real.exp (t / 4) * (1 / 4))))) =
        Real.exp (-β * t) * Real.exp (t / 4) *
          ((1 / 4 - β) * Pscr (v * Real.exp (t / 4)) +
            ((v * Real.exp (t / 4)) / 4) * deriv Pscr (v * Real.exp (t / 4))) := by
    simp only [Pi.mul_apply]
    ring
  rw [hfun, ← hval]
  exact hprod

/-- Exact scaling reduction for positive agents: `P(v, t) = e^{-β t} e^{t/4} Pscr(v e^{t/4})`
solves the evolution equation `\eqref{Pvt-eq}` against `F(v, t) = e^{t/4} Fscr(v e^{t/4})` if
and only if `Pscr` solves the linear integro-differential eigenvalue equation `\eqref{PV-eq}`. -/
theorem selfSimilarPositive_solves_iff {β : ℝ} {Pscr Fscr : ℝ → ℝ} {v t : ℝ}
    (hPscr : DifferentiableAt ℝ Pscr (v * Real.exp (t / 4))) :
    deriv (fun s : ℝ ↦ selfSimilarPositive β Pscr v s) t =
        positivityOp (fun u : ℝ ↦ selfSimilarPositive β Pscr u t)
          (fun w : ℝ ↦ Real.exp (t / 4) * Fscr (w * Real.exp (t / 4))) v ↔
      positivityScalingOp β Pscr Fscr (v * Real.exp (t / 4)) = 0 := by
  set s : ℝ := Real.exp (t / 4)
  set V : ℝ := v * s
  have hs : 0 < s := Real.exp_pos (t / 4)
  have hpre : Real.exp (-β * t) * s ≠ 0 :=
    mul_ne_zero (Real.exp_ne_zero _) hs.ne'
  have hgain :
      positivityGain (fun u : ℝ ↦ selfSimilarPositive β Pscr u t)
          (fun w : ℝ ↦ s * Fscr (w * s)) v =
        Real.exp (-β * t) * s * (2 * ∫ U in Ioi (0 : ℝ), Pscr U * Fscr (2 * V - U)) := by
    simp only [positivityGain_def, selfSimilarPositive_apply]
    have hcomp := integral_comp_mul_left_Ioi
      (fun U : ℝ ↦ Pscr U * Fscr (2 * V - U)) (0 : ℝ) hs
    rw [mul_zero, smul_eq_mul] at hcomp
    have hrewrite :
        (∫ u in Ioi (0 : ℝ),
          Real.exp (-β * t) * Real.exp (t / 4) * Pscr (u * Real.exp (t / 4)) *
            (s * Fscr ((2 * v - u) * s))) =
          (Real.exp (-β * t) * s * s) *
            ∫ u in Ioi (0 : ℝ), Pscr (s * u) * Fscr (2 * V - s * u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      change Real.exp (-β * t) * s * Pscr (u * s) * (s * Fscr ((2 * v - u) * s)) =
        (Real.exp (-β * t) * s * s) * (Pscr (s * u) * Fscr (2 * V - s * u))
      have hu_comm : u * s = s * u := mul_comm u s
      have harg : (2 * v - u) * s = 2 * V - s * u := by
        dsimp only [V]
        ring
      rw [hu_comm, harg]
      ring
    rw [hrewrite, hcomp]
    calc
      2 * ((Real.exp (-β * t) * s * s) *
          (s⁻¹ * ∫ U in Ioi (0 : ℝ), Pscr U * Fscr (2 * V - U))) =
          (s * s⁻¹) *
            (Real.exp (-β * t) * s * (2 * ∫ U in Ioi (0 : ℝ), Pscr U * Fscr (2 * V - U))) := by
        ring
      _ = Real.exp (-β * t) * s * (2 * ∫ U in Ioi (0 : ℝ), Pscr U * Fscr (2 * V - U)) := by
        rw [mul_inv_cancel₀ hs.ne', one_mul]
  have hop :
      positivityOp (fun u : ℝ ↦ selfSimilarPositive β Pscr u t)
          (fun w : ℝ ↦ s * Fscr (w * s)) v =
        Real.exp (-β * t) * s *
          ((2 * ∫ U in Ioi (0 : ℝ), Pscr U * Fscr (2 * V - U)) - Pscr V) := by
    rw [positivityOp_def, hgain, selfSimilarPositive_apply]
    dsimp only [s, V]
    ring
  rw [(hasDerivAt_selfSimilarPositive_t hPscr).deriv, hop, positivityScalingOp_apply]
  dsimp only [s, V] at hpre ⊢
  constructor
  · intro h
    have hcancel :
        (1 / 4 - β) * Pscr (v * Real.exp (t / 4)) +
            ((v * Real.exp (t / 4)) / 4) * deriv Pscr (v * Real.exp (t / 4)) =
          (2 * ∫ U in Ioi (0 : ℝ), Pscr U * Fscr (2 * (v * Real.exp (t / 4)) - U)) -
            Pscr (v * Real.exp (t / 4)) :=
      mul_left_cancel₀ hpre h
    linarith
  · intro h
    have hcancel :
        (1 / 4 - β) * Pscr (v * Real.exp (t / 4)) +
            ((v * Real.exp (t / 4)) / 4) * deriv Pscr (v * Real.exp (t / 4)) =
          (2 * ∫ U in Ioi (0 : ℝ), Pscr U * Fscr (2 * (v * Real.exp (t / 4)) - U)) -
            Pscr (v * Real.exp (t / 4)) := by
      linarith
    exact congrArg (fun z : ℝ ↦ Real.exp (-β * t) * Real.exp (t / 4) * z) hcancel

/-- Algebraic tail dispersion relation (`\eqref{PV-asymp}`, `\eqref{beta-mu}`): for `V > 0`,
the power-law profile `Pscr(V) = V^{-μ}` solves the large-`V` asymptotic equation
`\eqref{PV-asymp}` if and only if `β = (5 - μ)/4 - 2^{1 - μ} = dispersionAlpha μ`. -/
theorem rpow_neg_solves_positivityTail_iff {β μ V : ℝ} (hV : 0 < V) :
    positivityTailScalingOp β (fun x : ℝ ↦ x ^ (-μ)) V = 0 ↔ β = dispersionAlpha μ := by
  have hderiv : deriv (fun x : ℝ ↦ x ^ (-μ)) V = -μ * V ^ (-μ - 1) := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hV.ne') (p := -μ)).deriv
  have hV_mul : V * V ^ (-μ - 1) = V ^ (-μ) := by
    have h1 : V = V ^ (1 : ℝ) := (Real.rpow_one V).symm
    conv_lhs =>
      enter [1]
      rw [h1]
    rw [← Real.rpow_add hV]
    ring_nf
  have h2V : (2 * V) ^ (-μ) = (2 : ℝ) ^ (-μ) * V ^ (-μ) :=
    Real.mul_rpow two_pos.le hV.le
  have h2_pow : 2 * (2 : ℝ) ^ (-μ) = (2 : ℝ) ^ (1 - μ) := by
    have h2_one : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    conv_lhs =>
      enter [1]
      rw [h2_one]
    rw [← Real.rpow_add two_pos]
    ring_nf
  have hV_ne : V ^ (-μ) ≠ 0 := (Real.rpow_pos_of_pos hV (-μ)).ne'
  simp only [positivityTailScalingOp_apply, dispersionAlpha_apply, hderiv, h2V]
  have hfactor :
      2 * ((2 : ℝ) ^ (-μ) * V ^ (-μ)) -
          ((V / 4) * (-μ * V ^ (-μ - 1)) + (5 / 4 - β) * V ^ (-μ)) =
        (((2 : ℝ) ^ (1 - μ) - (5 - μ) / 4) + β) * V ^ (-μ) := by
    calc
      2 * ((2 : ℝ) ^ (-μ) * V ^ (-μ)) -
          ((V / 4) * (-μ * V ^ (-μ - 1)) + (5 / 4 - β) * V ^ (-μ)) =
          (2 * (2 : ℝ) ^ (-μ)) * V ^ (-μ) + (μ / 4) * (V * V ^ (-μ - 1)) -
            (5 / 4 - β) * V ^ (-μ) := by
        ring
      _ = (2 : ℝ) ^ (1 - μ) * V ^ (-μ) + (μ / 4) * V ^ (-μ) - (5 / 4 - β) * V ^ (-μ) := by
        rw [h2_pow, hV_mul]
      _ = (((2 : ℝ) ^ (1 - μ) - (5 - μ) / 4) + β) * V ^ (-μ) := by
        ring
  rw [hfactor, mul_eq_zero]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hV_ne
  · intro h
    left
    linarith

/-- Whenever `μ < 4`, the algebraic tail `V^{-μ}` of `Pscr(V)` is strictly shallower than the
quartic tail of the universal background profile `scalingProfile V` (`monotonicity.tex:520-523`). -/
theorem scalingProfile_lt_rpow_of_lt_four {μ V : ℝ} (hμ : μ < 4) (hV : 1 ≤ V) :
    scalingProfile V < V ^ (-μ) := by
  have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have h2pi_lt : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hpi
  have hdenom_pos : 0 < (1 + V ^ 2) ^ 2 := sq_pos_of_pos (by positivity)
  have hV4_pos : 0 < V ^ 4 := pow_pos hV_pos 4
  have hV4_le : V ^ 4 ≤ (1 + V ^ 2) ^ 2 := by
    nlinarith [sq_nonneg V]
  have hprof_lt : scalingProfile V < V ^ (-4 : ℝ) := by
    rw [scalingProfile_apply]
    have h1 : (2 / Real.pi) / (1 + V ^ 2) ^ 2 < 1 / (1 + V ^ 2) ^ 2 :=
      div_lt_div_of_pos_right h2pi_lt hdenom_pos
    have h2 : 1 / (1 + V ^ 2) ^ 2 ≤ 1 / V ^ 4 :=
      one_div_le_one_div_of_le hV4_pos hV4_le
    have h3 : (1 : ℝ) / V ^ 4 = V ^ (-4 : ℝ) := by
      rw [one_div, ← Real.rpow_natCast V 4, ← Real.rpow_neg hV_pos.le]
      norm_num
    linarith
  have hrpow_le : V ^ (-4 : ℝ) ≤ V ^ (-μ) :=
    Real.rpow_le_rpow_of_exponent_le hV (by linarith)
  exact lt_of_lt_of_le hprof_lt hrpow_le

/-- Large-`V` asymptotic reduction for the positive-agent gain integral
(`monotonicity.tex:494-503`, `\eqref{PV-asymp}`): for `0 ≤ μ < 4`, if `Pscr` is integrable on
`(0, ∞)` with `X^μ Pscr(X) → C` as `X → +∞` and `Fscr` is normalized (`∫ Fscr = 1`) with right tail
`‖Fscr(W)‖ ≤ C_F W^{-4}` for `W ≥ R_F > 0`, then
`(2 V)^μ (2 ∫_0^∞ dU Pscr(U) Fscr(2 V - U)) → 2 C` as `V → +∞`, matching `2 Pscr(2 V)`. -/
theorem tendsto_rpow_mul_positivityGain_right {μ C : ℝ} (hμ0 : 0 ≤ μ) (hμ4 : μ < 4)
    {Pscr Fscr : ℝ → ℝ} (hPscr_meas : AEStronglyMeasurable Pscr volume)
    (hPscr_int : IntegrableOn Pscr (Ioi (0 : ℝ)))
    (hPscr_tail : Filter.Tendsto (fun X : ℝ ↦ X ^ μ * Pscr X) Filter.atTop (𝓝 C))
    (hFscr : Integrable Fscr) (hmass : (∫ W : ℝ, Fscr W) = 1)
    (hFscr_bound : ∃ R_F > 0, ∃ C_F ≥ 0, ∀ W ≥ R_F, ‖Fscr W‖ ≤ C_F * W ^ (-4 : ℝ)) :
    Filter.Tendsto (fun V : ℝ ↦ (2 * V) ^ μ * positivityGain Pscr Fscr V)
      Filter.atTop (𝓝 (2 * C)) := by
  obtain ⟨R_F, hRF_pos, C_F, hCF_nonneg, hF_le⟩ := hFscr_bound
  let R₀ : ℝ := max R_F 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hright :
      Filter.Tendsto
        (fun V : ℝ ↦ 2 * ((2 * V) ^ μ * ∫ U in Ioi V, Pscr U * Fscr (2 * V - U)))
        Filter.atTop (𝓝 (2 * C)) :=
    (tendsto_rpow_mul_integral_Ioi_right hμ0 hPscr_meas hPscr_tail hFscr hmass).const_mul 2
  have hleft :
      Filter.Tendsto
        (fun V : ℝ ↦ 2 * ((2 * V) ^ μ * ∫ U in Ioc 0 V, Pscr U * Fscr (2 * V - U)))
        Filter.atTop (𝓝 0) := by
    let K : ℝ := 2 * (2 ^ μ * (C_F * ∫ U in Ioi (0 : ℝ), ‖Pscr U‖))
    have hK_lim : Filter.Tendsto (fun V : ℝ ↦ K * V ^ (-(4 - μ))) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 4 - μ)).const_mul K
    refine squeeze_zero_norm' ?_ hK_lim
    filter_upwards [Filter.eventually_ge_atTop R₀] with V hV
    have hV_pos : 0 < V := lt_of_lt_of_le hR₀_pos hV
    have hV_ge_RF : R_F ≤ V := le_trans (le_max_left _ _) hV
    have hasm_prod : AEStronglyMeasurable (fun U : ℝ ↦ Pscr U * Fscr (2 * V - U)) volume := by
      have hqmp : QuasiMeasurePreserving (fun U : ℝ ↦ 2 * V - U) volume volume :=
        (Measure.measurePreserving_sub_left volume (2 * V)).quasiMeasurePreserving
      exact hPscr_meas.mul (hFscr.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
    have hint_Ioc : IntegrableOn (fun U : ℝ ↦ Pscr U * Fscr (2 * V - U)) (Ioc 0 V) := by
      refine (IntegrableOn.mono_set (hPscr_int.norm.const_mul (C_F * V ^ (-4 : ℝ)))
        Ioc_subset_Ioi_self).mono' hasm_prod.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with U hU
      obtain ⟨_, hUV⟩ := mem_Ioc.mp hU
      have hW_ge_V : V ≤ 2 * V - U := by linarith
      have hW_ge_RF : R_F ≤ 2 * V - U := le_trans hV_ge_RF hW_ge_V
      have hrpow_W : (2 * V - U) ^ (-4 : ℝ) ≤ V ^ (-4 : ℝ) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg hV_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hV_pos 4)
          (Real.rpow_le_rpow hV_pos.le hW_ge_V (by norm_num))
      rw [norm_mul, mul_comm (C_F * V ^ (-4 : ℝ))]
      exact mul_le_mul_of_nonneg_left
        (le_trans (hF_le (2 * V - U) hW_ge_RF) (mul_le_mul_of_nonneg_left hrpow_W hCF_nonneg))
        (norm_nonneg _)
    have hbnd_Ioc :
        ‖∫ U in Ioc 0 V, Pscr U * Fscr (2 * V - U)‖ ≤
          (C_F * V ^ (-4 : ℝ)) * ∫ U in Ioi (0 : ℝ), ‖Pscr U‖ := by
      calc
        ‖∫ U in Ioc 0 V, Pscr U * Fscr (2 * V - U)‖ ≤
            ∫ U in Ioc 0 V, ‖Pscr U * Fscr (2 * V - U)‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ U in Ioc 0 V, (C_F * V ^ (-4 : ℝ)) * ‖Pscr U‖ := by
          refine setIntegral_mono_on hint_Ioc.norm
            (IntegrableOn.mono_set (hPscr_int.norm.const_mul _) Ioc_subset_Ioi_self)
            measurableSet_Ioc fun U hU ↦ ?_
          obtain ⟨_, hUV⟩ := mem_Ioc.mp hU
          have hW_ge_V : V ≤ 2 * V - U := by linarith
          have hW_ge_RF : R_F ≤ 2 * V - U := le_trans hV_ge_RF hW_ge_V
          have hrpow_W : (2 * V - U) ^ (-4 : ℝ) ≤ V ^ (-4 : ℝ) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg hV_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hV_pos 4)
              (Real.rpow_le_rpow hV_pos.le hW_ge_V (by norm_num))
          rw [norm_mul, mul_comm (C_F * V ^ (-4 : ℝ))]
          exact mul_le_mul_of_nonneg_left
            (le_trans (hF_le (2 * V - U) hW_ge_RF) (mul_le_mul_of_nonneg_left hrpow_W hCF_nonneg))
            (norm_nonneg _)
        _ ≤ ∫ U in Ioi (0 : ℝ), (C_F * V ^ (-4 : ℝ)) * ‖Pscr U‖ :=
          setIntegral_mono_set (hPscr_int.norm.const_mul _)
            (Filter.Eventually.of_forall fun _ ↦ mul_nonneg
              (mul_nonneg hCF_nonneg (Real.rpow_nonneg hV_pos.le (-4 : ℝ))) (norm_nonneg _))
            (Filter.Eventually.of_forall fun _ hU ↦ Ioc_subset_Ioi_self hU)
        _ = (C_F * V ^ (-4 : ℝ)) * ∫ U in Ioi (0 : ℝ), ‖Pscr U‖ :=
          integral_const_mul _ _
    have hpre_nonneg : 0 ≤ 2 * (2 * V) ^ μ :=
      mul_nonneg zero_le_two (Real.rpow_nonneg (by positivity) μ)
    have hnorm_eq :
        ‖2 * ((2 * V) ^ μ * ∫ U in Ioc 0 V, Pscr U * Fscr (2 * V - U))‖ =
          (2 * (2 * V) ^ μ) * ‖∫ U in Ioc 0 V, Pscr U * Fscr (2 * V - U)‖ := by
      rw [← mul_assoc, norm_mul, Real.norm_of_nonneg hpre_nonneg]
    rw [hnorm_eq]
    calc
      (2 * (2 * V) ^ μ) * ‖∫ U in Ioc 0 V, Pscr U * Fscr (2 * V - U)‖ ≤
          (2 * (2 * V) ^ μ) * ((C_F * V ^ (-4 : ℝ)) * ∫ U in Ioi (0 : ℝ), ‖Pscr U‖) :=
        mul_le_mul_of_nonneg_left hbnd_Ioc hpre_nonneg
      _ = K * V ^ (-(4 - μ)) := by
        dsimp only [K]
        rw [Real.mul_rpow two_pos.le hV_pos.le]
        have hrpow_comb : V ^ μ * V ^ (-4 : ℝ) = V ^ (-(4 - μ)) := by
          rw [← Real.rpow_add hV_pos]
          congr 1
          ring
        calc
          2 * (2 ^ μ * V ^ μ) * (C_F * V ^ (-4 : ℝ) * ∫ U in Ioi (0 : ℝ), ‖Pscr U‖) =
              2 * (2 ^ μ * (C_F * ∫ U in Ioi (0 : ℝ), ‖Pscr U‖)) * (V ^ μ * V ^ (-4 : ℝ)) := by
            ring
          _ = 2 * (2 ^ μ * (C_F * ∫ U in Ioi (0 : ℝ), ‖Pscr U‖)) * V ^ (-(4 - μ)) := by
            rw [hrpow_comb]
  have hev_tail_P : ∀ᶠ X : ℝ in Filter.atTop, ‖X ^ μ * Pscr X‖ ≤ |C| + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hPscr_tail 1 zero_lt_one] with X hX
    have htri := norm_sub_norm_le (X ^ μ * Pscr X) C
    rw [Real.dist_eq] at hX
    simp only [Real.norm_eq_abs] at htri ⊢
    linarith
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hev_tail_P
  let R₂ : ℝ := max R₀ R₁
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le hR₀_pos (le_max_left _ _)
  have hev_split :
      ∀ᶠ V : ℝ in Filter.atTop,
        (2 * V) ^ μ * positivityGain Pscr Fscr V =
          2 * ((2 * V) ^ μ * ∫ U in Ioc 0 V, Pscr U * Fscr (2 * V - U)) +
            2 * ((2 * V) ^ μ * ∫ U in Ioi V, Pscr U * Fscr (2 * V - U)) := by
    filter_upwards [Filter.eventually_ge_atTop R₂] with V hV
    have hV_ge_R₀ : R₀ ≤ V := le_trans (le_max_left _ _) hV
    have hV_ge_R₁ : R₁ ≤ V := le_trans (le_max_right _ _) hV
    have hV_pos : 0 < V := lt_of_lt_of_le hR₂_pos hV
    have hV_ge_one : 1 ≤ V := le_trans (le_max_right _ _) hV_ge_R₀
    have hV_ge_RF : R_F ≤ V := le_trans (le_max_left _ _) hV_ge_R₀
    have hunion : Ioc 0 V ∪ Ioi V = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hV_pos.le
    have hdisj : Disjoint (Ioc 0 V) (Ioi V) := Ioc_disjoint_Ioi_same
    have hasm_prod : AEStronglyMeasurable (fun U : ℝ ↦ Pscr U * Fscr (2 * V - U)) volume := by
      have hqmp : QuasiMeasurePreserving (fun U : ℝ ↦ 2 * V - U) volume volume :=
        (Measure.measurePreserving_sub_left volume (2 * V)).quasiMeasurePreserving
      exact hPscr_meas.mul (hFscr.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
    have hint_Ioc : IntegrableOn (fun U : ℝ ↦ Pscr U * Fscr (2 * V - U)) (Ioc 0 V) := by
      refine (IntegrableOn.mono_set (hPscr_int.norm.const_mul (C_F * V ^ (-4 : ℝ)))
        Ioc_subset_Ioi_self).mono' hasm_prod.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with U hU
      obtain ⟨_, hUV⟩ := mem_Ioc.mp hU
      have hW_ge_V : V ≤ 2 * V - U := by linarith
      have hW_ge_RF : R_F ≤ 2 * V - U := le_trans hV_ge_RF hW_ge_V
      have hrpow_W : (2 * V - U) ^ (-4 : ℝ) ≤ V ^ (-4 : ℝ) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg hV_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hV_pos 4)
          (Real.rpow_le_rpow hV_pos.le hW_ge_V (by norm_num))
      rw [norm_mul, mul_comm (C_F * V ^ (-4 : ℝ))]
      exact mul_le_mul_of_nonneg_left
        (le_trans (hF_le (2 * V - U) hW_ge_RF) (mul_le_mul_of_nonneg_left hrpow_W hCF_nonneg))
        (norm_nonneg _)
    have hint_F_shift : Integrable (fun U : ℝ ↦ Fscr (2 * V - U)) := by
      have h1 : Integrable (fun x : ℝ ↦ Fscr (-x)) := hFscr.comp_neg
      have h2 : Integrable (fun U : ℝ ↦ Fscr (-(U - 2 * V))) := h1.comp_sub_right (2 * V)
      refine h2.congr (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      congr 1
      ring
    have hint_Ioi : IntegrableOn (fun U : ℝ ↦ Pscr U * Fscr (2 * V - U)) (Ioi V) := by
      refine (hint_F_shift.norm.const_mul (|C| + 1)).integrableOn.mono' hasm_prod.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with U hU
      have hVU : V < U := mem_Ioi.mp hU
      have hU_ge_one : 1 ≤ U := le_trans hV_ge_one hVU.le
      have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge_one
      have hU_ge_R₁ : R₁ ≤ U := le_trans hV_ge_R₁ hVU.le
      have hU_rpow_ge : 1 ≤ U ^ μ := Real.one_le_rpow hU_ge_one hμ0
      have hU_rpow_pos : 0 < U ^ μ := Real.rpow_pos_of_pos hU_pos μ
      have hP_le : ‖Pscr U‖ ≤ |C| + 1 := by
        have h1 : U ^ μ * ‖Pscr U‖ ≤ |C| + 1 := by
          have := hR₁ U hU_ge_R₁
          rwa [norm_mul, Real.norm_of_nonneg hU_rpow_pos.le] at this
        nlinarith [norm_nonneg (Pscr U)]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hP_le (norm_nonneg _)
    have hsplit_int :
        (∫ U in Ioi (0 : ℝ), Pscr U * Fscr (2 * V - U)) =
          (∫ U in Ioc 0 V, Pscr U * Fscr (2 * V - U)) +
            ∫ U in Ioi V, Pscr U * Fscr (2 * V - U) := by
      rw [← hunion]
      exact setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi
    simp only [positivityGain_def]
    rw [hsplit_int]
    ring
  rw [Filter.tendsto_congr' hev_split]
  simpa using hleft.add hright

/-- Power-law specialization of the large-`V` positive-agent gain asymptotic
(`monotonicity.tex:494-503`, `\eqref{PV-asymp}`): for `0 ≤ μ < 4`, if `Pscr` is integrable on
`(0, ∞)` and agrees with `C X^{-μ}` for `X ≥ R_P > 0`, and `Fscr` is normalized (`∫ Fscr = 1`)
with quartic right tail `‖Fscr(W)‖ ≤ C_F W^{-4}` for `W ≥ R_F > 0` (such as `scalingProfile`),
then `(2 V)^μ positivityGain Pscr Fscr V → 2 C` as `V → +∞`. -/
theorem tendsto_rpow_mul_positivityGain_rpow_right {μ C R_P : ℝ} (hμ0 : 0 ≤ μ) (hμ4 : μ < 4)
    (hRP : 0 < R_P) {Pscr Fscr : ℝ → ℝ} (hPscr_meas : AEStronglyMeasurable Pscr volume)
    (hPscr_int : IntegrableOn Pscr (Ioi (0 : ℝ)))
    (hPscr_rpow : ∀ X ≥ R_P, Pscr X = C * X ^ (-μ))
    (hFscr : Integrable Fscr) (hmass : (∫ W : ℝ, Fscr W) = 1)
    (hFscr_bound : ∃ R_F > 0, ∃ C_F ≥ 0, ∀ W ≥ R_F, ‖Fscr W‖ ≤ C_F * W ^ (-4 : ℝ)) :
    Filter.Tendsto (fun V : ℝ ↦ (2 * V) ^ μ * positivityGain Pscr Fscr V)
      Filter.atTop (𝓝 (2 * C)) := by
  have hPscr_tail : Filter.Tendsto (fun X : ℝ ↦ X ^ μ * Pscr X) Filter.atTop (𝓝 C) := by
    have hev : ∀ᶠ X : ℝ in Filter.atTop, X ^ μ * Pscr X = C := by
      filter_upwards [Filter.eventually_ge_atTop R_P] with X hX
      have hX_pos : 0 < X := lt_of_lt_of_le hRP hX
      rw [hPscr_rpow X hX, mul_left_comm, ← Real.rpow_add hX_pos, add_neg_cancel,
        Real.rpow_zero, mul_one]
    exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hev)
  exact tendsto_rpow_mul_positivityGain_right hμ0 hμ4 hPscr_meas hPscr_int hPscr_tail hFscr hmass
    hFscr_bound

end Papers.arxiv_2109_06984
