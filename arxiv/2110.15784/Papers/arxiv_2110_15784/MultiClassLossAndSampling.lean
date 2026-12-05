module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Raj, Francis Bach, "Convergence of
   Uncertainty Sampling for Active Learning", arXiv:2110.15784 (v1),
   https://arxiv.org/abs/2110.15784. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15784.MultiClassFeatures
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Multi-Class Hinge Loss, Misclassification Surrogates, and Uncertainty Sampling

This module formalizes the Crammer–Singer structured multi-class hinge loss (and its equivalence
with the $\Delta$-formulation of Section 2.2), squared hinge loss and its gradient on smooth
regions, misclassification surrogate bounds, and the multi-class margin-based uncertainty
sampling function and bounds (`Lemma 2` / `lem:sampling_multi`) from Raj and Bach (2021),
*Convergence of Uncertainty Sampling for Active Learning* (`arXiv:2110.15784v1`), Section 2.2,
Section 3.2, and Appendix B.

## Main declarations

- `Papers.arxiv_2110_15784.multiClassTaskLoss`, `Papers.arxiv_2110_15784.multiClassHingeLoss`,
  `Papers.arxiv_2110_15784.multiClassSqHingeLoss`: multi-class 0-1 task loss, Crammer–Singer
  hinge loss (`Eq. (1)`), and squared hinge loss.
- `Papers.arxiv_2110_15784.multiClassHingeLoss_eq_sup'_delta`: equivalence between `Eq. (1)`
  and the general structured SVM $\Delta$-formulation of Section 2.2.
- `Papers.arxiv_2110_15784.convexOn_multiClassHingeLoss`,
  `Papers.arxiv_2110_15784.measurable_multiClassHingeLoss`,
  `Papers.arxiv_2110_15784.hasGradientAt_multiClassSqHingeLoss_of_strict`: convexity,
  measurability, and gradient formula on strict-competitor / zero-loss regions.
- `Papers.arxiv_2110_15784.measureReal_multiClassMisclassify_le_integral_hinge`,
  `Papers.arxiv_2110_15784.measureReal_multiClassCompetitorMisclassify_le_integral_hinge`:
  corrected Section 2.2 multi-class misclassification bounds.
- `Papers.arxiv_2110_15784.multiClassSamplingProb`,
  `Papers.arxiv_2110_15784.multiClassSamplingProb_le_div_hinge`,
  `Papers.arxiv_2110_15784.div_le_multiClassSamplingProb`: sampling probability and `Lemma 2`
  (`lem:sampling_multi`).
- `Papers.arxiv_2110_15784.multiClassSamplingProb_clean_drift_le`,
  `Papers.arxiv_2110_15784.multiClassSamplingProb_noisy_drift_le`: separable and noisy
  multi-class drift inequalities.
-/

public section

namespace Papers.arxiv_2110_15784

open MeasureTheory
open scoped InnerProductSpace Topology

section MultiClassLoss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Multi-class 0-1 task loss `Δ(y', y) = 1` if `y' ≠ y` and `0` if `y' = y`. -/
def multiClassTaskLoss {k : ℕ} (y' y : Fin k) : ℝ :=
  if y' = y then 0 else 1

/-- Definitional formula for `multiClassTaskLoss`. -/
theorem multiClassTaskLoss_def {k : ℕ} (y' y : Fin k) :
    multiClassTaskLoss y' y = if y' = y then 0 else 1 := by
  unfold multiClassTaskLoss
  rfl

/-- Multi-class Crammer–Singer hinge loss `max 0 (1 - ⟪θ, multiClassDelta x y y*⟫_ℝ)`. -/
noncomputable def multiClassHingeLoss {k : ℕ} (hk : 2 ≤ k) (x : E) (y : Fin k)
    (θ : MultiClassWeight k E) : ℝ :=
  max 0 (1 - ⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ)

/-- Definitional formula for `multiClassHingeLoss`. -/
theorem multiClassHingeLoss_def {k : ℕ} (hk : 2 ≤ k) (x : E) (y : Fin k)
    (θ : MultiClassWeight k E) :
    multiClassHingeLoss hk x y θ =
      max 0 (1 - ⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ) := by
  unfold multiClassHingeLoss
  rfl

/-- Multi-class squared hinge loss `(1 / 2) * (multiClassHingeLoss hk x y θ) ^ 2`. -/
noncomputable def multiClassSqHingeLoss {k : ℕ} (hk : 2 ≤ k) (x : E) (y : Fin k)
    (θ : MultiClassWeight k E) : ℝ :=
  (1 / 2) * (multiClassHingeLoss hk x y θ) ^ 2

/-- Definitional formula for `multiClassSqHingeLoss`. -/
theorem multiClassSqHingeLoss_def {k : ℕ} (hk : 2 ≤ k) (x : E) (y : Fin k)
    (θ : MultiClassWeight k E) :
    multiClassSqHingeLoss hk x y θ = (1 / 2) * (multiClassHingeLoss hk x y θ) ^ 2 := by
  unfold multiClassSqHingeLoss
  rfl

/-- The multi-class hinge loss is nonnegative. -/
@[simp]
theorem multiClassHingeLoss_nonneg {k : ℕ} (hk : 2 ≤ k) (x : E) (y : Fin k)
    (θ : MultiClassWeight k E) : 0 ≤ multiClassHingeLoss hk x y θ := by
  rw [multiClassHingeLoss_def]
  exact le_max_left _ _

/-- The multi-class squared hinge loss is nonnegative. -/
@[simp]
theorem multiClassSqHingeLoss_nonneg {k : ℕ} (hk : 2 ≤ k) (x : E) (y : Fin k)
    (θ : MultiClassWeight k E) : 0 ≤ multiClassSqHingeLoss hk x y θ := by
  rw [multiClassSqHingeLoss_def]
  positivity

/-- When the multi-class margin is at least `1`, the multi-class hinge loss vanishes. -/
theorem multiClassHingeLoss_eq_zero_of_le {k : ℕ} (hk : 2 ≤ k) {x : E} {y : Fin k}
    {θ : MultiClassWeight k E}
    (h : 1 ≤ ⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ) :
    multiClassHingeLoss hk x y θ = 0 := by
  rw [multiClassHingeLoss_def]
  exact max_eq_left (sub_nonpos.mpr h)

/-- When the multi-class margin is at most `1`, `multiClassHingeLoss` equals `1 - margin`. -/
theorem multiClassHingeLoss_eq_of_le {k : ℕ} (hk : 2 ≤ k) {x : E} {y : Fin k}
    {θ : MultiClassWeight k E}
    (h : ⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ ≤ 1) :
    multiClassHingeLoss hk x y θ =
      1 - ⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ := by
  rw [multiClassHingeLoss_def]
  exact max_eq_right (sub_nonneg.mpr h)

/-- Equivalence between `multiClassHingeLoss` and the supremum over `Fin k` of the structured
task-loss minus score difference. -/
theorem multiClassHingeLoss_eq_sup'_delta {k : ℕ} (hk : 2 ≤ k) (x : E) (y : Fin k)
    (θ : MultiClassWeight k E) :
    multiClassHingeLoss hk x y θ =
      Finset.univ.sup' (by
        have : NeZero k := ⟨by omega⟩
        exact Finset.univ_nonempty) fun z =>
        multiClassTaskLoss z y - ⟪θ, multiClassFeature x y - multiClassFeature x z⟫_ℝ := by
  have : NeZero k := ⟨by omega⟩
  set f : Fin k → ℝ := fun z =>
    multiClassTaskLoss z y - ⟪θ, multiClassFeature x y - multiClassFeature x z⟫_ℝ
  refine le_antisymm ?_ ?_
  · rw [multiClassHingeLoss_def]
    refine max_le ?_ ?_
    · have hy_val : f y = 0 := by
        simp [f, multiClassTaskLoss_def]
      exact hy_val ▸ Finset.le_sup' f (Finset.mem_univ y)
    · set y' := multiClassCompetitor hk θ x y
      have hne : y' ≠ y := multiClassCompetitor_ne hk θ x y
      have hy'_val : f y' = 1 - ⟪θ, multiClassDelta x y y'⟫_ℝ := by
        simp [f, multiClassTaskLoss_def, hne, multiClassDelta_def]
      exact hy'_val ▸ Finset.le_sup' f (Finset.mem_univ y')
  · refine Finset.sup'_le _ f fun z _ => ?_
    by_cases hz : z = y
    · subst hz
      have hfz : f z = 0 := by simp [f, multiClassTaskLoss_def]
      rw [hfz]
      exact multiClassHingeLoss_nonneg hk x z θ
    · have hfz : f z = 1 - (⟪θ y, x⟫_ℝ - ⟪θ z, x⟫_ℝ) := by
        simp [f, multiClassTaskLoss_def, hz, inner_sub_right]
      have hcomp := le_inner_multiClassCompetitor hk θ x hz
      rw [hfz, multiClassHingeLoss_def, inner_multiClassDelta]
      exact le_trans (by linarith) (le_max_right 0 _)

/-- Cauchy-Schwarz upper bound `1 + B * R` on `multiClassHingeLoss` when `‖θ‖ ≤ B`. -/
theorem multiClassHingeLoss_le_one_add_mul {k : ℕ} (hk : 2 ≤ k) {x : E} (y : Fin k)
    {θ : MultiClassWeight k E} {B R : ℝ} (hθ : ‖θ‖ ≤ B)
    (hδ : ∀ i j : Fin k, i ≠ j → ‖multiClassDelta x i j‖ ≤ R) :
    multiClassHingeLoss hk x y θ ≤ 1 + B * R := by
  set y' := multiClassCompetitor hk θ x y
  have hne : y ≠ y' := (multiClassCompetitor_ne hk θ x y).symm
  have hR : ‖multiClassDelta x y y'‖ ≤ R := hδ y y' hne
  have hBnonneg : 0 ≤ B := le_trans (norm_nonneg θ) hθ
  have hRnonneg : 0 ≤ R := le_trans (norm_nonneg _) hR
  have h0 : 0 ≤ 1 + B * R := by positivity
  rw [multiClassHingeLoss_def]
  refine max_le h0 ?_
  have habs : -⟪θ, multiClassDelta x y y'⟫_ℝ ≤ B * R :=
    calc -⟪θ, multiClassDelta x y y'⟫_ℝ
        ≤ |⟪θ, multiClassDelta x y y'⟫_ℝ| := neg_le_abs _
      _ ≤ ‖θ‖ * ‖multiClassDelta x y y'‖ := abs_real_inner_le_norm θ _
      _ ≤ B * R := mul_le_mul hθ hR (norm_nonneg _) hBnonneg
  linarith

/-- Convexity of `θ ↦ multiClassHingeLoss hk x y θ` on `MultiClassWeight k E`. -/
theorem convexOn_multiClassHingeLoss {k : ℕ} (hk : 2 ≤ k) (x : E) (y : Fin k) :
    ConvexOn ℝ Set.univ (fun θ : MultiClassWeight k E => multiClassHingeLoss hk x y θ) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab => ?_⟩
  have hnonneg :
      0 ≤ a * multiClassHingeLoss hk x y θ₁ + b * multiClassHingeLoss hk x y θ₂ :=
    add_nonneg (mul_nonneg ha (multiClassHingeLoss_nonneg hk _ _ _))
      (mul_nonneg hb (multiClassHingeLoss_nonneg hk _ _ _))
  dsimp only
  rw [multiClassHingeLoss_def]
  refine max_le hnonneg ?_
  set θ := a • θ₁ + b • θ₂
  set y' := multiClassCompetitor hk θ x y
  have hy' : y' ≠ y := multiClassCompetitor_ne hk θ x y
  have h1 : 1 - ⟪θ₁, multiClassDelta x y y'⟫_ℝ ≤ multiClassHingeLoss hk x y θ₁ := by
    have hcomp := le_inner_multiClassCompetitor hk θ₁ x hy'
    have hle : 1 - ⟪θ₁, multiClassDelta x y y'⟫_ℝ ≤
        1 - ⟪θ₁, multiClassDelta x y (multiClassCompetitor hk θ₁ x y)⟫_ℝ := by
      simp only [inner_multiClassDelta]
      linarith
    rw [multiClassHingeLoss_def]
    exact le_trans hle (le_max_right 0 _)
  have h2 : 1 - ⟪θ₂, multiClassDelta x y y'⟫_ℝ ≤ multiClassHingeLoss hk x y θ₂ := by
    have hcomp := le_inner_multiClassCompetitor hk θ₂ x hy'
    have hle : 1 - ⟪θ₂, multiClassDelta x y y'⟫_ℝ ≤
        1 - ⟪θ₂, multiClassDelta x y (multiClassCompetitor hk θ₂ x y)⟫_ℝ := by
      simp only [inner_multiClassDelta]
      linarith
    rw [multiClassHingeLoss_def]
    exact le_trans hle (le_max_right 0 _)
  have hlin : 1 - ⟪θ, multiClassDelta x y y'⟫_ℝ =
      a * (1 - ⟪θ₁, multiClassDelta x y y'⟫_ℝ) + b * (1 - ⟪θ₂, multiClassDelta x y y'⟫_ℝ) := by
    dsimp [θ]
    rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    linear_combination -hab
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

private lemma erase_univ_nonempty {k : ℕ} (hk : 2 ≤ k) (y : Fin k) :
    (Finset.univ.erase y).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
    Fintype.card_fin]
  omega

/-- Continuity of `(x, θ) ↦ multiClassHingeLoss hk x y θ` for each fixed label `y`. -/
theorem continuous_multiClassHingeLoss_of_y {k : ℕ} (hk : 2 ≤ k)
    (y : Fin k) :
    Continuous (fun p : E × MultiClassWeight k E => multiClassHingeLoss hk p.1 y p.2) := by
  have hsup : (fun p : E × MultiClassWeight k E => multiClassHingeLoss hk p.1 y p.2) =
      fun p => (Finset.univ.erase y).sup' (erase_univ_nonempty hk y)
        (fun z => max 0 (1 - (⟪p.2 y, p.1⟫_ℝ - ⟪p.2 z, p.1⟫_ℝ))) := by
    ext p
    rw [multiClassHingeLoss_def, inner_multiClassDelta]
    refine le_antisymm ?_ ?_
    · exact Finset.le_sup'
        (fun z => max 0 (1 - (⟪p.2 y, p.1⟫_ℝ - ⟪p.2 z, p.1⟫_ℝ)))
        (Finset.mem_erase_of_ne_of_mem (multiClassCompetitor_ne hk p.2 p.1 y)
          (Finset.mem_univ _))
    · refine Finset.sup'_le _ _ fun z hz => ?_
      have hcomp := le_inner_multiClassCompetitor hk p.2 p.1 (Finset.ne_of_mem_erase hz)
      exact max_le_max_left 0 (by linarith)
  rw [hsup]
  refine Continuous.finset_sup'_apply (erase_univ_nonempty hk y) fun z _ => ?_
  have hy_cont : Continuous (fun p : E × MultiClassWeight k E => ⟪p.2 y, p.1⟫_ℝ) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin k => E) y).comp continuous_snd).inner continuous_fst
  have hz_cont : Continuous (fun p : E × MultiClassWeight k E => ⟪p.2 z, p.1⟫_ℝ) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin k => E) z).comp continuous_snd).inner continuous_fst
  exact continuous_const.max (continuous_const.sub (hy_cont.sub hz_cont))

/-- Joint Borel measurability of `(x, y, θ) ↦ multiClassHingeLoss hk x y θ`. -/
theorem measurable_multiClassHingeLoss [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 2 ≤ k) :
    Measurable (fun p : E × Fin k × MultiClassWeight k E =>
      multiClassHingeLoss hk p.1 p.2.1 p.2.2) := by
  have hsum : (fun p : E × Fin k × MultiClassWeight k E =>
      multiClassHingeLoss hk p.1 p.2.1 p.2.2) =
      fun p => ∑ y₀ : Fin k,
        if p.2.1 = y₀ then multiClassHingeLoss hk p.1 y₀ p.2.2 else 0 := by
    ext p
    simp
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun y₀ _ => ?_
  have hmeas_eq : MeasurableSet {p : E × Fin k × MultiClassWeight k E | p.2.1 = y₀} :=
    (measurableSet_singleton y₀).preimage (measurable_fst.comp measurable_snd)
  have hmeas_loss : Measurable (fun p : E × Fin k × MultiClassWeight k E =>
      multiClassHingeLoss hk p.1 y₀ p.2.2) :=
    (continuous_multiClassHingeLoss_of_y hk y₀).measurable.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact Measurable.ite hmeas_eq hmeas_loss measurable_const

end MultiClassLoss

section MultiClassGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasDerivAt_half_posPart_sq_mc (u : ℝ) :
    HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (max 0 (1 - t)) ^ 2) (-max 0 (1 - u)) u := by
  rcases lt_trichotomy u 1 with hu | rfl | hu
  · have hlin : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (1 - t) ^ 2) (-(1 - u)) u := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have hbig : (fun h : ℝ => (1 / 2 : ℝ) * (1 - (u + h)) ^ 2 -
          (1 / 2 : ℝ) * (1 - u) ^ 2 - h • (-(1 - u))) = fun h : ℝ => (1 / 2 : ℝ) * h ^ 2 := by
        ext h
        rw [smul_eq_mul]
        ring
      rw [hbig, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 2 * c)] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      calc (1 / 2 : ℝ) * h ^ 2 = ((1 / 2 : ℝ) * |h|) * |h| := by
            rw [← sq_abs h]
            ring
        _ ≤ ((1 / 2 : ℝ) * (2 * c)) * |h| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hh.le (by positivity)) (abs_nonneg h)
        _ = c * |h| := by ring
    rw [max_eq_right (sub_nonneg.mpr hu.le)]
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hu] with t ht
    rw [max_eq_right (sub_nonneg.mpr ht.le)]
  · rw [sub_self, max_self, neg_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have hbig : (fun h : ℝ => (1 / 2 : ℝ) * (max 0 (1 - (1 + h))) ^ 2 -
        (1 / 2 : ℝ) * (max 0 (1 - 1)) ^ 2 - h • (0 : ℝ)) =
        fun h : ℝ => (1 / 2 : ℝ) * (max 0 (-h)) ^ 2 := by
      ext h
      simp
    rw [hbig, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 2 * c)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hmax : max 0 (-h) ≤ |h| := max_le (abs_nonneg h) (neg_le_abs h)
    have h1 : ‖(1 / 2 : ℝ) * (max 0 (-h)) ^ 2‖ ≤ (1 / 2 : ℝ) * |h| ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [le_max_left (0 : ℝ) (-h), abs_nonneg h]) hmax) (by positivity)
    have h2 : (1 / 2 : ℝ) * |h| ^ 2 ≤ c * |h| := by
      calc (1 / 2 : ℝ) * |h| ^ 2 = ((1 / 2 : ℝ) * |h|) * |h| := by ring
        _ ≤ ((1 / 2 : ℝ) * (2 * c)) * |h| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hh.le (by positivity)) (abs_nonneg h)
        _ = c * |h| := by ring
    simpa [Real.norm_eq_abs] using h1.trans h2
  · rw [max_eq_left (sub_nonpos.mpr hu.le), neg_zero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hu] with t ht
    rw [max_eq_left (sub_nonpos.mpr ht.le), sq_eq_zero_iff.mpr rfl, mul_zero]

/-- Gradient of `multiClassSqHingeLoss` when the active competitor `y*` is strictly unique,
matching `-multiClassHingeLoss * multiClassDelta x y y*`. -/
theorem hasGradientAt_multiClassSqHingeLoss_of_strict {k : ℕ} (hk : 2 ≤ k) (x : E) (y : Fin k)
    (θ : MultiClassWeight k E)
    (hstrict : ∀ z : Fin k, z ≠ y → z ≠ multiClassCompetitor hk θ x y →
      ⟪θ z, x⟫_ℝ < ⟪θ (multiClassCompetitor hk θ x y), x⟫_ℝ) :
    HasGradientAt (multiClassSqHingeLoss hk x y)
      (-(multiClassHingeLoss hk x y θ) •
        multiClassDelta x y (multiClassCompetitor hk θ x y)) θ := by
  set yStar := multiClassCompetitor hk θ x y
  set δ := multiClassDelta x y yStar
  have hyStar_ne : yStar ≠ y := multiClassCompetitor_ne hk θ x y
  have hcomp_ev : ∀ᶠ θ' in 𝓝 θ, multiClassCompetitor hk θ' x y = yStar := by
    have hset : ∀ z ∈ Finset.univ.erase y,
        z ≠ yStar → ∀ᶠ θ' : MultiClassWeight k E in 𝓝 θ, ⟪θ' z, x⟫_ℝ < ⟪θ' yStar, x⟫_ℝ := by
      intro z hz hzne
      have hcont_z : Continuous (fun θ' : MultiClassWeight k E => ⟪θ' z, x⟫_ℝ) :=
        (PiLp.continuous_apply 2 (fun _ : Fin k => E) z).inner continuous_const
      have hcont_y : Continuous (fun θ' : MultiClassWeight k E => ⟪θ' yStar, x⟫_ℝ) :=
        (PiLp.continuous_apply 2 (fun _ : Fin k => E) yStar).inner continuous_const
      exact (isOpen_lt hcont_z hcont_y).mem_nhds (hstrict z (Finset.ne_of_mem_erase hz) hzne)
    have hall : ∀ᶠ θ' in 𝓝 θ,
        ∀ z ∈ Finset.univ.erase y, z ≠ yStar → ⟪θ' z, x⟫_ℝ < ⟪θ' yStar, x⟫_ℝ := by
      refine (Filter.eventually_all_finset (Finset.univ.erase y)).mpr fun z hz => ?_
      by_cases hzne : z = yStar
      · exact Filter.Eventually.of_forall fun _ h => absurd hzne h
      · exact (hset z hz hzne).mono fun _ h _ => h
    filter_upwards [hall] with θ' hθ'
    rw [multiClassCompetitor_def, argmaxFin_eq_iff]
    refine ⟨Finset.mem_erase_of_ne_of_mem hyStar_ne (Finset.mem_univ _), ?_, ?_⟩
    · refine Finset.sup'_le _ _ fun z hz => ?_
      by_cases hzne : z = yStar
      · subst hzne; exact le_rfl
      · exact (hθ' z hz hzne).le
    · intro z hz hlt
      exact hθ' z hz (ne_of_lt hlt)
  have hg : HasGradientAt (fun θ' : MultiClassWeight k E => ⟪θ', δ⟫_ℝ) δ θ := by
    rw [hasGradientAt_iff_isLittleO]
    have hzero : (fun θ' : MultiClassWeight k E => ⟪θ', δ⟫_ℝ - ⟪θ, δ⟫_ℝ - ⟪δ, θ' - θ⟫_ℝ) =
        fun _ => (0 : ℝ) := by
      ext θ'
      rw [inner_sub_right, real_inner_comm δ θ', real_inner_comm δ θ]
      ring
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  have hbase := (hasDerivAt_half_posPart_sq_mc ⟪θ, δ⟫_ℝ).comp_hasGradientAt
    (g := fun θ' : MultiClassWeight k E => ⟪θ', δ⟫_ℝ) hg
  have hev : (fun θ' => ((fun t : ℝ => (1 / 2 : ℝ) * (max 0 (1 - t)) ^ 2) ∘
      fun θ' => ⟪θ', δ⟫_ℝ) θ') =ᶠ[𝓝 θ] multiClassSqHingeLoss hk x y := by
    filter_upwards [hcomp_ev] with θ' hcomp'
    simp [multiClassSqHingeLoss_def, multiClassHingeLoss_def, hcomp', δ]
  have hfinal := hbase.congr_of_eventuallyEq hev.symm
  have hvec : -max 0 (1 - ⟪θ, δ⟫_ℝ) • δ =
      -(multiClassHingeLoss hk x y θ) • multiClassDelta x y (multiClassCompetitor hk θ x y) := by
    rw [multiClassHingeLoss_def]
  rwa [hvec] at hfinal

end MultiClassGradient

section SurrogatesAndSampling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise indicator of multi-class margin violation against `multiClassCompetitor`. -/
theorem indicator_multiClassCompetitorMisclassify_le_hinge {Ω : Type*} {k : ℕ} (hk : 2 ≤ k)
    (x : Ω → E) (y : Ω → Fin k) (θ : MultiClassWeight k E) (ω : Ω) :
    Set.indicator
        {ω' | ⟪θ, multiClassDelta (x ω') (y ω') (multiClassCompetitor hk θ (x ω') (y ω'))⟫_ℝ ≤ 0}
        (fun _ => (1 : ℝ)) ω ≤
      multiClassHingeLoss hk (x ω) (y ω) θ := by
  rw [multiClassHingeLoss_def]
  by_cases h :
      ⟪θ, multiClassDelta (x ω) (y ω) (multiClassCompetitor hk θ (x ω) (y ω))⟫_ℝ ≤ 0
  · rw [Set.indicator_of_mem h]
    exact le_trans (by linarith) (le_max_right 0 _)
  · rw [Set.indicator_of_notMem h]
    exact le_max_left _ _

/-- Pointwise indicator of multi-class margin violation against `multiClassCompetitor` (sq). -/
theorem indicator_multiClassCompetitorMisclassify_le_hinge_sq {Ω : Type*} {k : ℕ} (hk : 2 ≤ k)
    (x : Ω → E) (y : Ω → Fin k) (θ : MultiClassWeight k E) (ω : Ω) :
    Set.indicator
        {ω' | ⟪θ, multiClassDelta (x ω') (y ω') (multiClassCompetitor hk θ (x ω') (y ω'))⟫_ℝ ≤ 0}
        (fun _ => (1 : ℝ)) ω ≤
      (multiClassHingeLoss hk (x ω) (y ω) θ) ^ 2 := by
  by_cases h :
      ⟪θ, multiClassDelta (x ω) (y ω) (multiClassCompetitor hk θ (x ω) (y ω))⟫_ℝ ≤ 0
  · rw [Set.indicator_of_mem h]
    have h1 : (1 : ℝ) ≤ multiClassHingeLoss hk (x ω) (y ω) θ := by
      rw [multiClassHingeLoss_def]
      exact le_trans (by linarith) (le_max_right 0 _)
    nlinarith
  · rw [Set.indicator_of_notMem h]
    exact sq_nonneg _

/-- Pointwise indicator of strict multi-class suboptimality against `multiClassTopClass`. -/
theorem indicator_multiClassMisclassify_le_hinge {Ω : Type*} {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    (x : Ω → E) (y : Ω → Fin k) (θ : MultiClassWeight k E) (ω : Ω) :
    Set.indicator
        {ω' | ⟪θ (y ω'), x ω'⟫_ℝ - ⟪θ (multiClassTopClass θ (x ω')), x ω'⟫_ℝ < 0}
        (fun _ => (1 : ℝ)) ω ≤
      multiClassHingeLoss hk (x ω) (y ω) θ := by
  by_cases h : ⟪θ (y ω), x ω⟫_ℝ - ⟪θ (multiClassTopClass θ (x ω)), x ω⟫_ℝ < 0
  · rw [Set.indicator_of_mem h]
    have hne : multiClassTopClass θ (x ω) ≠ y ω := by
      intro heq
      rw [heq, sub_self] at h
      exact lt_irrefl 0 h
    have hcomp := le_inner_multiClassCompetitor hk θ (x ω) hne
    rw [multiClassHingeLoss_def, inner_multiClassDelta]
    exact le_trans (by linarith) (le_max_right 0 _)
  · rw [Set.indicator_of_notMem h]
    exact multiClassHingeLoss_nonneg hk _ _ _

/-- Pointwise indicator of strict multi-class suboptimality against `multiClassTopClass` (sq). -/
theorem indicator_multiClassMisclassify_le_hinge_sq {Ω : Type*} {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    (x : Ω → E) (y : Ω → Fin k) (θ : MultiClassWeight k E) (ω : Ω) :
    Set.indicator
        {ω' | ⟪θ (y ω'), x ω'⟫_ℝ - ⟪θ (multiClassTopClass θ (x ω')), x ω'⟫_ℝ < 0}
        (fun _ => (1 : ℝ)) ω ≤
      (multiClassHingeLoss hk (x ω) (y ω) θ) ^ 2 := by
  by_cases h : ⟪θ (y ω), x ω⟫_ℝ - ⟪θ (multiClassTopClass θ (x ω)), x ω⟫_ℝ < 0
  · have h1 := indicator_multiClassMisclassify_le_hinge hk x y θ ω
    rw [Set.indicator_of_mem h] at h1 ⊢
    nlinarith
  · rw [Set.indicator_of_notMem h]
    exact sq_nonneg _

/-- Multi-class misclassification measure bound via expected multi-class hinge loss. -/
theorem measureReal_multiClassMisclassify_le_integral_hinge {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k] (P : Measure Ω) [IsFiniteMeasure P]
    (x : Ω → E) (y : Ω → Fin k) (θ : MultiClassWeight k E)
    (hMeas : MeasurableSet
      {ω | ⟪θ (y ω), x ω⟫_ℝ - ⟪θ (multiClassTopClass θ (x ω)), x ω⟫_ℝ < 0})
    (hInt : Integrable (fun ω => multiClassHingeLoss hk (x ω) (y ω) θ) P) :
    P.real {ω | ⟪θ (y ω), x ω⟫_ℝ - ⟪θ (multiClassTopClass θ (x ω)), x ω⟫_ℝ < 0} ≤
      ∫ ω, multiClassHingeLoss hk (x ω) (y ω) θ ∂P := by
  have hind : ∫ ω, Set.indicator
      {ω' | ⟪θ (y ω'), x ω'⟫_ℝ - ⟪θ (multiClassTopClass θ (x ω')), x ω'⟫_ℝ < 0}
      (fun _ => (1 : ℝ)) ω ∂P =
      P.real {ω | ⟪θ (y ω), x ω⟫_ℝ - ⟪θ (multiClassTopClass θ (x ω)), x ω⟫_ℝ < 0} :=
    integral_indicator_one hMeas
  rw [← hind]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hMeas) hInt
    (indicator_multiClassMisclassify_le_hinge hk x y θ)

/-- Multi-class misclassification measure bound via expected squared multi-class hinge loss. -/
theorem measureReal_multiClassMisclassify_le_integral_hinge_sq {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} (hk : 2 ≤ k) [NeZero k] (P : Measure Ω) [IsFiniteMeasure P]
    (x : Ω → E) (y : Ω → Fin k) (θ : MultiClassWeight k E)
    (hMeas : MeasurableSet
      {ω | ⟪θ (y ω), x ω⟫_ℝ - ⟪θ (multiClassTopClass θ (x ω)), x ω⟫_ℝ < 0})
    (hInt : Integrable (fun ω => (multiClassHingeLoss hk (x ω) (y ω) θ) ^ 2) P) :
    P.real {ω | ⟪θ (y ω), x ω⟫_ℝ - ⟪θ (multiClassTopClass θ (x ω)), x ω⟫_ℝ < 0} ≤
      ∫ ω, (multiClassHingeLoss hk (x ω) (y ω) θ) ^ 2 ∂P := by
  have hind : ∫ ω, Set.indicator
      {ω' | ⟪θ (y ω'), x ω'⟫_ℝ - ⟪θ (multiClassTopClass θ (x ω')), x ω'⟫_ℝ < 0}
      (fun _ => (1 : ℝ)) ω ∂P =
      P.real {ω | ⟪θ (y ω), x ω⟫_ℝ - ⟪θ (multiClassTopClass θ (x ω)), x ω⟫_ℝ < 0} :=
    integral_indicator_one hMeas
  rw [← hind]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hMeas) hInt
    (indicator_multiClassMisclassify_le_hinge_sq hk x y θ)

/-- Multi-class competitor-margin violation measure bound via expected multi-class hinge loss. -/
theorem measureReal_multiClassCompetitorMisclassify_le_integral_hinge {Ω : Type*}
    [MeasurableSpace Ω] {k : ℕ} (hk : 2 ≤ k) (P : Measure Ω) [IsFiniteMeasure P]
    (x : Ω → E) (y : Ω → Fin k) (θ : MultiClassWeight k E)
    (hMeas : MeasurableSet
      {ω | ⟪θ, multiClassDelta (x ω) (y ω) (multiClassCompetitor hk θ (x ω) (y ω))⟫_ℝ ≤ 0})
    (hInt : Integrable (fun ω => multiClassHingeLoss hk (x ω) (y ω) θ) P) :
    P.real {ω | ⟪θ, multiClassDelta (x ω) (y ω) (multiClassCompetitor hk θ (x ω) (y ω))⟫_ℝ ≤ 0} ≤
      ∫ ω, multiClassHingeLoss hk (x ω) (y ω) θ ∂P := by
  have hind : ∫ ω, Set.indicator
      {ω' | ⟪θ, multiClassDelta (x ω') (y ω') (multiClassCompetitor hk θ (x ω') (y ω'))⟫_ℝ ≤ 0}
      (fun _ => (1 : ℝ)) ω ∂P =
      P.real {ω |
        ⟪θ, multiClassDelta (x ω) (y ω) (multiClassCompetitor hk θ (x ω) (y ω))⟫_ℝ ≤ 0} :=
    integral_indicator_one hMeas
  rw [← hind]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hMeas) hInt
    (indicator_multiClassCompetitorMisclassify_le_hinge hk x y θ)

/-- Multi-class competitor-margin violation measure bound via expected squared hinge loss. -/
theorem measureReal_multiClassCompetitorMisclassify_le_integral_hinge_sq {Ω : Type*}
    [MeasurableSpace Ω] {k : ℕ} (hk : 2 ≤ k) (P : Measure Ω) [IsFiniteMeasure P]
    (x : Ω → E) (y : Ω → Fin k) (θ : MultiClassWeight k E)
    (hMeas : MeasurableSet
      {ω | ⟪θ, multiClassDelta (x ω) (y ω) (multiClassCompetitor hk θ (x ω) (y ω))⟫_ℝ ≤ 0})
    (hInt : Integrable (fun ω => (multiClassHingeLoss hk (x ω) (y ω) θ) ^ 2) P) :
    P.real {ω | ⟪θ, multiClassDelta (x ω) (y ω) (multiClassCompetitor hk θ (x ω) (y ω))⟫_ℝ ≤ 0} ≤
      ∫ ω, (multiClassHingeLoss hk (x ω) (y ω) θ) ^ 2 ∂P := by
  have hind : ∫ ω, Set.indicator
      {ω' | ⟪θ, multiClassDelta (x ω') (y ω') (multiClassCompetitor hk θ (x ω') (y ω'))⟫_ℝ ≤ 0}
      (fun _ => (1 : ℝ)) ω ∂P =
      P.real {ω |
        ⟪θ, multiClassDelta (x ω) (y ω) (multiClassCompetitor hk θ (x ω) (y ω))⟫_ℝ ≤ 0} :=
    integral_indicator_one hMeas
  rw [← hind]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hMeas) hInt
    (indicator_multiClassCompetitorMisclassify_le_hinge_sq hk x y θ)

/-- Multi-class margin-based uncertainty sampling probability `1 / (1 + μ * |top - second|)`. -/
noncomputable def multiClassSamplingProb {k : ℕ} (hk : 2 ≤ k) [NeZero k] (μ : ℝ)
    (θ : MultiClassWeight k E) (x : E) : ℝ :=
  1 / (1 + μ * |⟪θ (multiClassTopClass θ x), x⟫_ℝ - ⟪θ (multiClassSecondClass hk θ x), x⟫_ℝ|)

/-- Definitional formula for `multiClassSamplingProb`. -/
theorem multiClassSamplingProb_def {k : ℕ} (hk : 2 ≤ k) [NeZero k] (μ : ℝ)
    (θ : MultiClassWeight k E) (x : E) :
    multiClassSamplingProb hk μ θ x =
      1 / (1 + μ *
        |⟪θ (multiClassTopClass θ x), x⟫_ℝ - ⟪θ (multiClassSecondClass hk θ x), x⟫_ℝ|) := by
  unfold multiClassSamplingProb
  rfl

/-- For `0 ≤ μ`, `multiClassSamplingProb hk μ θ x` is strictly positive. -/
theorem multiClassSamplingProb_pos {k : ℕ} (hk : 2 ≤ k) [NeZero k] {μ : ℝ} (hμ : 0 ≤ μ)
    (θ : MultiClassWeight k E) (x : E) : 0 < multiClassSamplingProb hk μ θ x := by
  rw [multiClassSamplingProb_def]
  positivity

/-- For `0 ≤ μ`, `multiClassSamplingProb hk μ θ x` is at most `1`. -/
theorem multiClassSamplingProb_le_one {k : ℕ} (hk : 2 ≤ k) [NeZero k] {μ : ℝ} (hμ : 0 ≤ μ)
    (θ : MultiClassWeight k E) (x : E) : multiClassSamplingProb hk μ θ x ≤ 1 := by
  rw [multiClassSamplingProb_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)

private lemma offDiagFin_nonempty {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2)).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [Fin.ext_iff]

/-- Continuity of `(x, θ) ↦ multiClassSamplingProb hk μ θ x` for `0 ≤ μ`. -/
theorem continuous_multiClassSamplingProb {k : ℕ} (hk : 2 ≤ k)
    [NeZero k] {μ : ℝ} (hμ : 0 ≤ μ) :
    Continuous (fun p : E × MultiClassWeight k E => multiClassSamplingProb hk μ p.2 p.1) := by
  have htop : (fun p : E × MultiClassWeight k E => ⟪p.2 (multiClassTopClass p.2 p.1), p.1⟫_ℝ) =
      fun p => Finset.univ.sup' Finset.univ_nonempty (fun z => ⟪p.2 z, p.1⟫_ℝ) := by
    ext p
    exact le_antisymm (Finset.le_sup' (fun z => ⟪p.2 z, p.1⟫_ℝ) (Finset.mem_univ _))
      (Finset.sup'_le _ _ fun z _ => le_inner_multiClassTopClass p.2 p.1 z)
  have hsec :
      (fun p : E × MultiClassWeight k E => ⟪p.2 (multiClassSecondClass hk p.2 p.1), p.1⟫_ℝ) =
      fun p => (Finset.univ.filter (fun q : Fin k × Fin k => q.1 ≠ q.2)).sup'
        (offDiagFin_nonempty hk) (fun q => min ⟪p.2 q.1, p.1⟫_ℝ ⟪p.2 q.2, p.1⟫_ℝ) := by
    ext p
    set y₁ := multiClassTopClass p.2 p.1
    set y₂ := multiClassSecondClass hk p.2 p.1
    refine le_antisymm ?_ ?_
    · have hmem : (y₁, y₂) ∈ Finset.univ.filter (fun q : Fin k × Fin k => q.1 ≠ q.2) := by
        simp [y₁, y₂, (multiClassSecondClass_ne hk p.2 p.1).symm]
      have hmin : min ⟪p.2 y₁, p.1⟫_ℝ ⟪p.2 y₂, p.1⟫_ℝ = ⟪p.2 y₂, p.1⟫_ℝ :=
        min_eq_right (le_inner_multiClassTopClass p.2 p.1 y₂)
      exact hmin ▸ Finset.le_sup'
        (fun q : Fin k × Fin k => min ⟪p.2 q.1, p.1⟫_ℝ ⟪p.2 q.2, p.1⟫_ℝ) hmem
    · refine Finset.sup'_le _ _ fun q hq => ?_
      have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      by_cases h1 : q.1 = y₁
      · have h2 : q.2 ≠ y₁ := h1 ▸ hne.symm
        exact le_trans (min_le_right _ _) (le_inner_multiClassSecondClass hk p.2 p.1 h2)
      · exact le_trans (min_le_left _ _) (le_inner_multiClassSecondClass hk p.2 p.1 h1)
  have hscore_cont :
      ∀ z : Fin k, Continuous (fun p : E × MultiClassWeight k E => ⟪p.2 z, p.1⟫_ℝ) :=
    fun z =>
      ((PiLp.continuous_apply 2 (fun _ : Fin k => E) z).comp continuous_snd).inner continuous_fst
  have htop_cont : Continuous
      (fun p : E × MultiClassWeight k E => ⟪p.2 (multiClassTopClass p.2 p.1), p.1⟫_ℝ) := by
    rw [htop]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun z _ => hscore_cont z
  have hsec_cont : Continuous
      (fun p : E × MultiClassWeight k E => ⟪p.2 (multiClassSecondClass hk p.2 p.1), p.1⟫_ℝ) := by
    rw [hsec]
    exact Continuous.finset_sup'_apply (offDiagFin_nonempty hk) fun q _ =>
      (hscore_cont q.1).min (hscore_cont q.2)
  simp_rw [multiClassSamplingProb_def]
  refine continuous_const.div
    (continuous_const.add (continuous_const.mul (continuous_abs.comp (htop_cont.sub hsec_cont)))) ?_
  intro p
  positivity

/-- Borel measurability of `(x, θ) ↦ multiClassSamplingProb hk μ θ x` for `0 ≤ μ`. -/
theorem measurable_multiClassSamplingProb [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 2 ≤ k) [NeZero k] {μ : ℝ} (hμ : 0 ≤ μ) :
    Measurable (fun p : E × MultiClassWeight k E => multiClassSamplingProb hk μ p.2 p.1) :=
  (continuous_multiClassSamplingProb hk hμ).measurable

/-- Continuity of `(θ, x) ↦ multiClassSamplingProb hk μ θ x` for `0 ≤ μ`. -/
theorem continuous_multiClassSamplingProb_prod {k : ℕ} (hk : 2 ≤ k)
    [NeZero k] {μ : ℝ} (hμ : 0 ≤ μ) :
    Continuous (fun p : MultiClassWeight k E × E => multiClassSamplingProb hk μ p.1 p.2) :=
  (continuous_multiClassSamplingProb hk hμ).comp continuous_swap

/-- Borel measurability of `(θ, x) ↦ multiClassSamplingProb hk μ θ x` for `0 ≤ μ`. -/
theorem measurable_multiClassSamplingProb_prod [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 2 ≤ k) [NeZero k] {μ : ℝ} (hμ : 0 ≤ μ) :
    Measurable (fun p : MultiClassWeight k E × E => multiClassSamplingProb hk μ p.1 p.2) :=
  (continuous_multiClassSamplingProb_prod hk hμ).measurable

private lemma min_div_le_one_div_abs_mc {μ ρStar u : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    (hu : u ≤ 1) :
    min (1 / μ) ((ρStar - 1) / (1 + μ)) / (ρStar - u) ≤ 1 / (1 + μ * |u|) := by
  set c : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
  have hden1 : 0 < ρStar - u := by linarith
  have hden2 : 0 < 1 + μ * |u| := by positivity
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  have hc_nonneg : 0 ≤ c := le_min (by positivity) (div_nonneg (by linarith) (by positivity))
  by_cases hu0 : u ≤ 0
  · rw [abs_of_nonpos hu0]
    have hc_le_inv : c ≤ 1 / μ := min_le_left _ _
    have hc_mul : c * μ ≤ 1 := (le_div_iff₀ hμ).mp hc_le_inv
    have hc_le_rho : c ≤ ρStar := by
      have h1 : c ≤ (ρStar - 1) / (1 + μ) := min_le_right _ _
      have h2 : (ρStar - 1) / (1 + μ) ≤ ρStar - 1 :=
        div_le_self (by linarith) (by linarith)
      linarith
    nlinarith
  · have hu_pos : 0 < u := lt_of_not_ge hu0
    rw [abs_of_pos hu_pos]
    have hc_le_right : c ≤ (ρStar - 1) / (1 + μ) := min_le_right _ _
    have h1mu : 0 < 1 + μ := by positivity
    have hmul_le : c * (1 + μ) ≤ ρStar - 1 := (le_div_iff₀ h1mu).mp hc_le_right
    have hle1 : c * (1 + μ * u) ≤ c * (1 + μ) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hc_nonneg
    exact le_trans hle1 (by linarith)

/-- Product of multi-class sampling probability and hinge loss is bounded by `1 + B * R`. -/
theorem multiClassSamplingProb_mul_hinge_le {k : ℕ} (hk : 2 ≤ k) [NeZero k] {μ B R : ℝ}
    (hμ : 0 ≤ μ) {x : E} (y : Fin k) {θ : MultiClassWeight k E} (hθ : ‖θ‖ ≤ B)
    (hδ : ∀ i j : Fin k, i ≠ j → ‖multiClassDelta x i j‖ ≤ R) :
    multiClassSamplingProb hk μ θ x * multiClassHingeLoss hk x y θ ≤ 1 + B * R := by
  calc multiClassSamplingProb hk μ θ x * multiClassHingeLoss hk x y θ
      ≤ 1 * multiClassHingeLoss hk x y θ :=
        mul_le_mul_of_nonneg_right (multiClassSamplingProb_le_one hk hμ θ x)
          (multiClassHingeLoss_nonneg hk x y θ)
    _ = multiClassHingeLoss hk x y θ := one_mul _
    _ ≤ 1 + B * R := multiClassHingeLoss_le_one_add_mul hk y hθ hδ

/-- Upper bound on `multiClassSamplingProb` in terms of `(1 + B * R) / multiClassHingeLoss`
on the positive-loss region `⟪θ, multiClassDelta x y y*⟫_ℝ < 1`. -/
theorem multiClassSamplingProb_le_div_hinge {k : ℕ} (hk : 2 ≤ k) [NeZero k] {μ B R : ℝ}
    (hμ : 0 ≤ μ) {x : E} (y : Fin k) {θ : MultiClassWeight k E} (hθ : ‖θ‖ ≤ B)
    (hδ : ∀ i j : Fin k, i ≠ j → ‖multiClassDelta x i j‖ ≤ R)
    (hlt : ⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ < 1) :
    multiClassSamplingProb hk μ θ x ≤ (1 + B * R) / multiClassHingeLoss hk x y θ := by
  have hpos : 0 < multiClassHingeLoss hk x y θ := by
    rw [multiClassHingeLoss_eq_of_le hk hlt.le]
    linarith
  exact (le_div_iff₀ hpos).mpr (multiClassSamplingProb_mul_hinge_le hk hμ y hθ hδ)

/-- Lower bound on `multiClassSamplingProb` on the active multi-class region
`⟪θ, multiClassDelta x y y*⟫_ℝ ≤ 1`. -/
theorem div_le_multiClassSamplingProb {k : ℕ} (hk : 2 ≤ k) [NeZero k] {μ ρStar : ℝ}
    (hμ : 0 < μ) (hρ : 1 < ρStar) {x : E} (y : Fin k) (θ : MultiClassWeight k E)
    (hle : ⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ ≤ 1) :
    min (1 / μ) ((ρStar - 1) / (1 + μ)) /
        (ρStar - ⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ) ≤
      multiClassSamplingProb hk μ θ x := by
  have h1 := min_div_le_one_div_abs_mc hμ hρ hle
  have habs := abs_top_sub_second_le_abs_delta hk θ x y
  have hden_le :
      1 + μ * |⟪θ (multiClassTopClass θ x), x⟫_ℝ - ⟪θ (multiClassSecondClass hk θ x), x⟫_ℝ| ≤
      1 + μ * |⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ| := by
    gcongr
  have hden_pos :
      0 < 1 + μ * |⟪θ (multiClassTopClass θ x), x⟫_ℝ - ⟪θ (multiClassSecondClass hk θ x), x⟫_ℝ| :=
    by positivity
  rw [multiClassSamplingProb_def]
  exact le_trans h1 (one_div_le_one_div_of_le hden_pos hden_le)

/-- Multi-class drift inequality in the separable (`ρStar`-margin) regime. -/
theorem multiClassSamplingProb_clean_drift_le {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ ρStar : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar) {x : E} {y : Fin k}
    (θ θStar : MultiClassWeight k E)
    (hStar : ρStar ≤ ⟪θStar, multiClassDelta x y (multiClassCompetitor hk θStar x y)⟫_ℝ) :
    multiClassSamplingProb hk μ θ x * multiClassHingeLoss hk x y θ *
        (⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ -
         ⟪θStar, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ) ≤
      -min (1 / μ) ((ρStar - 1) / (1 + μ)) * multiClassHingeLoss hk x y θ := by
  set y' := multiClassCompetitor hk θ x y
  by_cases hu : 1 ≤ ⟪θ, multiClassDelta x y y'⟫_ℝ
  · have hzero : multiClassHingeLoss hk x y θ = 0 := multiClassHingeLoss_eq_zero_of_le hk hu
    simp [y', hzero]
  · have hlt : ⟪θ, multiClassDelta x y y'⟫_ℝ < 1 := lt_of_not_ge hu
    have hcompStar :
        ⟪θStar, multiClassDelta x y (multiClassCompetitor hk θStar x y)⟫_ℝ ≤
        ⟪θStar, multiClassDelta x y y'⟫_ℝ := by
      simp only [inner_multiClassDelta]
      linarith [le_inner_multiClassCompetitor hk θStar x (multiClassCompetitor_ne hk θ x y)]
    have hlow := div_le_multiClassSamplingProb hk hμ hρ y θ hlt.le
    have hgap : 0 < ρStar - ⟪θ, multiClassDelta x y y'⟫_ℝ := by linarith
    have hprod : min (1 / μ) ((ρStar - 1) / (1 + μ)) ≤
        multiClassSamplingProb hk μ θ x * (ρStar - ⟪θ, multiClassDelta x y y'⟫_ℝ) :=
      (div_le_iff₀ hgap).mp hlow
    have hdrift :
        ⟪θ, multiClassDelta x y y'⟫_ℝ - ⟪θStar, multiClassDelta x y y'⟫_ℝ ≤
        -(ρStar - ⟪θ, multiClassDelta x y y'⟫_ℝ) := by
      linarith
    have hnonneg : 0 ≤ multiClassSamplingProb hk μ θ x * multiClassHingeLoss hk x y θ :=
      mul_nonneg (multiClassSamplingProb_pos hk hμ.le θ x).le
        (multiClassHingeLoss_nonneg hk x y θ)
    have hstep1 : multiClassSamplingProb hk μ θ x * multiClassHingeLoss hk x y θ *
        (⟪θ, multiClassDelta x y y'⟫_ℝ - ⟪θStar, multiClassDelta x y y'⟫_ℝ) ≤
        multiClassSamplingProb hk μ θ x * multiClassHingeLoss hk x y θ *
        -(ρStar - ⟪θ, multiClassDelta x y y'⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hdrift hnonneg
    have hstep2 : -(multiClassSamplingProb hk μ θ x * (ρStar - ⟪θ, multiClassDelta x y y'⟫_ℝ)) *
        multiClassHingeLoss hk x y θ ≤
        -min (1 / μ) ((ρStar - 1) / (1 + μ)) * multiClassHingeLoss hk x y θ :=
      mul_le_mul_of_nonneg_right (neg_le_neg hprod) (multiClassHingeLoss_nonneg hk x y θ)
    have heq : multiClassSamplingProb hk μ θ x * multiClassHingeLoss hk x y θ *
        -(ρStar - ⟪θ, multiClassDelta x y y'⟫_ℝ) =
        -(multiClassSamplingProb hk μ θ x * (ρStar - ⟪θ, multiClassDelta x y y'⟫_ℝ)) *
        multiClassHingeLoss hk x y θ := by
      ring
    linarith

/-- Multi-class drift inequality in the noisy regime when `‖multiClassDelta x i j‖ ≤ R`. -/
theorem multiClassSamplingProb_noisy_drift_le {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {μ R : ℝ} (hμ : 0 < μ) {x : E} {y : Fin k}
    (hδ : ∀ i j : Fin k, i ≠ j → ‖multiClassDelta x i j‖ ≤ R)
    (θ θStar : MultiClassWeight k E) :
    multiClassSamplingProb hk μ θ x * multiClassHingeLoss hk x y θ *
        (⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ -
         ⟪θStar, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ) ≤
      (1 + R * ‖θStar‖) * multiClassHingeLoss hk x y θ := by
  set y' := multiClassCompetitor hk θ x y
  by_cases hu : 1 ≤ ⟪θ, multiClassDelta x y y'⟫_ℝ
  · have hzero : multiClassHingeLoss hk x y θ = 0 := multiClassHingeLoss_eq_zero_of_le hk hu
    simp [y', hzero]
  · have hlt : ⟪θ, multiClassDelta x y y'⟫_ℝ < 1 := lt_of_not_ge hu
    have hne : y ≠ y' := (multiClassCompetitor_ne hk θ x y).symm
    have hR : ‖multiClassDelta x y y'‖ ≤ R := hδ y y' hne
    have hRnonneg : 0 ≤ R := le_trans (norm_nonneg _) hR
    have hstar : -⟪θStar, multiClassDelta x y y'⟫_ℝ ≤ R * ‖θStar‖ :=
      calc -⟪θStar, multiClassDelta x y y'⟫_ℝ
          ≤ |⟪θStar, multiClassDelta x y y'⟫_ℝ| := neg_le_abs _
        _ ≤ ‖θStar‖ * ‖multiClassDelta x y y'‖ := abs_real_inner_le_norm θStar _
        _ ≤ ‖θStar‖ * R := mul_le_mul_of_nonneg_left hR (norm_nonneg θStar)
        _ = R * ‖θStar‖ := mul_comm _ _
    have hdiff :
        ⟪θ, multiClassDelta x y y'⟫_ℝ - ⟪θStar, multiClassDelta x y y'⟫_ℝ ≤ 1 + R * ‖θStar‖ := by
      linarith
    have h1R : 0 ≤ 1 + R * ‖θStar‖ := by positivity
    have hprob :
        multiClassSamplingProb hk μ θ x *
          (⟪θ, multiClassDelta x y y'⟫_ℝ - ⟪θStar, multiClassDelta x y y'⟫_ℝ) ≤
        1 + R * ‖θStar‖ :=
      calc multiClassSamplingProb hk μ θ x *
            (⟪θ, multiClassDelta x y y'⟫_ℝ - ⟪θStar, multiClassDelta x y y'⟫_ℝ)
          ≤ multiClassSamplingProb hk μ θ x * (1 + R * ‖θStar‖) :=
            mul_le_mul_of_nonneg_left hdiff (multiClassSamplingProb_pos hk hμ.le θ x).le
        _ ≤ 1 * (1 + R * ‖θStar‖) :=
            mul_le_mul_of_nonneg_right (multiClassSamplingProb_le_one hk hμ.le θ x) h1R
        _ = 1 + R * ‖θStar‖ := one_mul _
    calc multiClassSamplingProb hk μ θ x * multiClassHingeLoss hk x y θ *
          (⟪θ, multiClassDelta x y y'⟫_ℝ - ⟪θStar, multiClassDelta x y y'⟫_ℝ)
        = (multiClassSamplingProb hk μ θ x *
            (⟪θ, multiClassDelta x y y'⟫_ℝ - ⟪θStar, multiClassDelta x y y'⟫_ℝ)) *
          multiClassHingeLoss hk x y θ := by ring
      _ ≤ (1 + R * ‖θStar‖) * multiClassHingeLoss hk x y θ :=
          mul_le_mul_of_nonneg_right hprob (multiClassHingeLoss_nonneg hk x y θ)

end SurrogatesAndSampling

end Papers.arxiv_2110_15784
