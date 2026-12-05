module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Decision.Admissibility.Basic
public import Papers.arxiv_2102_13083.Defs
public import Papers.arxiv_2102_13083.Minimax

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Uniform.Ball.Basic

/-!
# Anderson Ball Concentration and Kiefer (1957) Minimaxity

This module formalizes Anderson's ball concentration, best translation equivariance for unimodal
spherically symmetric densities, Kiefer's (1957) uniform-ball limiting-Bayes minimaxity theorem
for $\delta_0(X) = X$ under both unbalanced concave loss and additive balanced loss, and a
four-dimensional spherical-shell counterexample demonstrating that unimodality / best translation
equivariance cannot be omitted.

## Main declarations

- `Papers.arxiv_2102_13083.sphericalLocationKernel`: Markov kernel `θ ↦ sphericalLocationMeasure f
  θ`.
- `Papers.arxiv_2102_13083.sphericalLocationMeasure_zero_closedBall_sub_le_of_antitoneOn_Ioi`,
  `Papers.arxiv_2102_13083.sphericalLocationMeasure_zero_closedBall_sub_le`,
  `Papers.arxiv_2102_13083.sphericalLocationMeasure_zero_ball_sub_le_of_antitoneOn_Ioi`,
  `Papers.arxiv_2102_13083.sphericalLocationMeasure_zero_ball_sub_le`: Anderson's
  ball-concentration inequalities for `AntitoneOn f (Set.Ioi 0)` and `AntitoneOn f (Set.Ici 0)`.
- `lintegral_comp_norm_sq_sphericalLocationMeasure_le_sub_of_antitoneOn_Ioi`,
  `lintegral_comp_norm_sq_sphericalLocationMeasure_le_sub`,
  `integral_comp_norm_sq_sphericalLocationMeasure_le_sub_of_antitoneOn_Ioi`,
  `integral_comp_norm_sq_sphericalLocationMeasure_le_sub`: best translation equivariance of
  $\delta_0(X) = X$.
- `Papers.arxiv_2102_13083.isMinimaxEstimator_id_unbalanced_of_bestEquivariant`,
  `Papers.arxiv_2102_13083.isMinimaxEstimator_id_unbalanced_of_antitoneOn_Ioi`,
  `Papers.arxiv_2102_13083.isMinimaxEstimator_id_unbalanced_of_antitone`: Kiefer (1957) minimaxity
  of $\delta_0(X) = X$ across all Markov kernels.
- `Papers.arxiv_2102_13083.isMinimaxDetEstimator_id_additiveBalanced_of_antitoneOn_Ioi`,
  `Papers.arxiv_2102_13083.isMinimaxDetEstimator_id_additiveBalanced_of_antitone`,
  `isMinimaxDetEstimator_additiveBalanced_of_weaklyDominates_id_of_antitoneOn_Ioi`,
  `isMinimaxDetEstimator_additiveBalanced_of_weaklyDominates_id_of_antitone`:
  deterministic balanced-loss minimaxity for $\delta_0$ and weakly dominating estimators.
- `Papers.arxiv_2102_13083.shellSphericalDensity`,
  `Papers.arxiv_2102_13083.isSphericalLocationDensity_shellSphericalDensity_four`,
  `Papers.arxiv_2102_13083.isAdditiveLossFn_one_sub_exp_one`,
  `Papers.arxiv_2102_13083.integrable_shell_counterexample`,
  `Papers.arxiv_2102_13083.not_isMinimaxEstimator_id_unbalanced_shell`,
  `Papers.arxiv_2102_13083.not_isMinimaxDetEstimator_id_unbalanced_shell`: four-dimensional
  spherical-shell counterexample showing $\delta_0(X) = X$ need not be minimax without
  unimodality.

## Source correspondence

- `manuscrit.tex`: Section 2.1 lines 133–134 (`\cite{kiefer1957}`,
  `\cite{jjmp2012}`).

## Formalization notes

- Section 2.1 line 133 of `manuscrit.tex` states that $\delta_0(X) = X$ is minimax for any
  spherically symmetric density $f(\|x - \theta\|^2)$ with $\rho(0) = 0$ and $\rho'(t) > 0$,
  omitting unimodality (`AntitoneOn f (Set.Ici 0)`) or best equivariance. Here minimaxity is
  established under explicit best translation equivariance and under unimodality, and refuted
  without unimodality by `not_isMinimaxEstimator_id_unbalanced_shell` and
  `not_isMinimaxDetEstimator_id_unbalanced_shell` for a uniform shell density on
  `EuclideanSpace ℝ (Fin 4)` with radii `10` and `11` and loss $\rho(t) = 1 - e^{-t}$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

section KieferMinimaxity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Markov kernel `θ ↦ sphericalLocationMeasure f θ` associated with a spherical location density
`f : ℝ → ℝ`. -/
def sphericalLocationKernel (f : ℝ → ℝ) (hf : IsSphericalLocationDensity f E) : Kernel E E where
  toFun := sphericalLocationMeasure f
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun θ : E ↦ sphericalLocationMeasure f θ s) =
        fun θ : E ↦ ∫⁻ x, s.indicator 1 (x + θ) ∂sphericalLocationMeasure f (0 : E) := by
      ext θ
      rw [← sphericalLocationMeasure_map_add f θ,
        Measure.map_apply (measurable_add_const θ) hs,
        ← lintegral_indicator_one (measurable_add_const θ hs)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x + θ ∈ s <;> simp [hx]
    rw [heq]
    have : IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) := hf.isProbabilityMeasure_zero
    exact Measurable.lintegral_prod_right'
      (measurable_const.indicator hs |>.comp (measurable_snd.add measurable_fst))

@[simp] theorem sphericalLocationKernel_apply (f : ℝ → ℝ) (hf : IsSphericalLocationDensity f E)
    (θ : E) : sphericalLocationKernel f hf θ = sphericalLocationMeasure f θ := rfl

instance instIsMarkovKernel_sphericalLocationKernel (f : ℝ → ℝ)
    (hf : IsSphericalLocationDensity f E) : IsMarkovKernel (sphericalLocationKernel f hf) :=
  ⟨fun θ ↦ isProbabilityMeasure_sphericalLocationMeasure hf θ⟩

private lemma measure_le_of_withDensity_antitoneOn_Ioi {f : ℝ → ℝ}
    (_hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ioi 0)) {B₀ Bₐ : Set E}
    (hB₀ : MeasurableSet B₀) (hBₐ : MeasurableSet Bₐ) (hvol : volume Bₐ = volume B₀)
    (hfin : volume B₀ ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) (hle : ∀ x ∈ B₀ \ Bₐ, ‖x‖ ≤ r)
    (hge : ∀ x ∈ Bₐ \ B₀, r ≤ ‖x‖) :
    sphericalLocationMeasure f (0 : E) Bₐ ≤ sphericalLocationMeasure f (0 : E) B₀ := by
  let μ₀ : Measure E := sphericalLocationMeasure f (0 : E)
  have hdiff_le : μ₀ (Bₐ \ B₀) ≤ μ₀ (B₀ \ Bₐ) := by
    rcases subsingleton_or_nontrivial E with (_ : Subsingleton E) | _
    · have hpos : 0 < (volume : Measure E) {0} := by
        rw [show ({0} : Set E) = ball (0 : E) 1 from by ext y; rw [Subsingleton.elim y 0]; simp]
        exact measure_ball_pos volume (0 : E) zero_lt_one
      have hB : Bₐ = B₀ := by
        ext x; rw [Subsingleton.elim x 0]
        by_cases hA : (0 : E) ∈ Bₐ <;> by_cases h0 : (0 : E) ∈ B₀ <;> simp only [hA, h0]
        · rw [eq_singleton_iff_unique_mem.mpr ⟨hA, fun y _ ↦ Subsingleton.elim y 0⟩,
            eq_empty_of_forall_notMem fun (y : E) hy ↦ h0 (Subsingleton.elim y 0 ▸ hy),
            measure_empty] at hvol
          exact False.elim (hpos.ne' hvol)
        · rw [eq_singleton_iff_unique_mem.mpr ⟨h0, fun y _ ↦ Subsingleton.elim y 0⟩,
            eq_empty_of_forall_notMem fun (y : E) hy ↦ hA (Subsingleton.elim y 0 ▸ hy),
            measure_empty] at hvol
          exact False.elim (hpos.ne' hvol.symm)
      rw [hB]
    · have h0_vol : (volume : Measure E) {0} = 0 := by
        rw [← Submodule.bot_coe (R := ℝ) (M := E)]
        exact Measure.addHaar_submodule (volume : Measure E) ⊥ bot_ne_top
      have hv_inter_fin : volume (B₀ ∩ Bₐ) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
      have hvol_diff : volume (Bₐ \ B₀) = volume (B₀ \ Bₐ) := by
        have h1 : volume Bₐ = volume (Bₐ \ B₀) + volume (B₀ ∩ Bₐ) := by
          rw [Set.inter_comm B₀ Bₐ, ← measure_union disjoint_sdiff_inter (hBₐ.inter hB₀),
            Set.sdiff_union_inter]
        have h2 : volume B₀ = volume (B₀ \ Bₐ) + volume (B₀ ∩ Bₐ) := by
          rw [← measure_union disjoint_sdiff_inter (hB₀.inter hBₐ), Set.sdiff_union_inter]
        rw [hvol, h2] at h1
        exact ((ENNReal.add_left_inj hv_inter_fin).mp h1).symm
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · have hvA : volume (Bₐ \ B₀) = 0 :=
          hvol_diff.trans (measure_mono_null (fun x hx ↦ norm_le_zero_iff.mp (hle x hx)) h0_vol)
        rw [show μ₀ (Bₐ \ B₀) = 0 from withDensity_absolutelyContinuous _ _ hvA]; exact bot_le
      · let w : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f (‖x‖ ^ 2))
        have hμ_eq : μ₀ = volume.withDensity w := by
          rw [show μ₀ = sphericalLocationMeasure f (0 : E) from rfl, sphericalLocationMeasure_def]
          congr 1; ext x; simp [w]
        let c : ℝ≥0∞ := ENNReal.ofReal (f (r ^ 2))
        have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
        have hae_ne0 : ∀ᵐ x : E ∂volume, x ≠ 0 := ae_iff.mpr (by simp [Classical.not_not, h0_vol])
        have hleft : μ₀ (Bₐ \ B₀) ≤ c * volume (Bₐ \ B₀) := by
          rw [hμ_eq, withDensity_apply _ (hBₐ.diff hB₀), ← setLIntegral_const (s := Bₐ \ B₀) c]
          refine setLIntegral_mono' (hBₐ.diff hB₀) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          exact hf_anti hr2_pos (sq_pos_of_pos (hr_pos.trans_le (hge x hx)))
            (pow_le_pow_left₀ hr (hge x hx) 2)
        have hright : c * volume (B₀ \ Bₐ) ≤ μ₀ (B₀ \ Bₐ) := by
          rw [hμ_eq, withDensity_apply _ (hB₀.diff hBₐ), ← setLIntegral_const (s := B₀ \ Bₐ) c]
          refine setLIntegral_mono_ae' (hB₀.diff hBₐ) ?_
          filter_upwards [hae_ne0] with x hx0 hx
          exact ENNReal.ofReal_le_ofReal (hf_anti (sq_pos_of_pos (norm_pos_iff.mpr hx0))
            hr2_pos (pow_le_pow_left₀ (norm_nonneg x) (hle x hx) 2))
        exact hleft.trans (by rw [hvol_diff]; exact hright)
  have hsumA : μ₀ Bₐ = μ₀ (Bₐ \ B₀) + μ₀ (B₀ ∩ Bₐ) := by
    rw [Set.inter_comm B₀ Bₐ, ← measure_union disjoint_sdiff_inter (hBₐ.inter hB₀),
      Set.sdiff_union_inter]
  have hsum0 : μ₀ B₀ = μ₀ (B₀ \ Bₐ) + μ₀ (B₀ ∩ Bₐ) := by
    rw [← measure_union disjoint_sdiff_inter (hB₀.inter hBₐ), Set.sdiff_union_inter]
  rw [show sphericalLocationMeasure f (0 : E) = μ₀ from rfl, hsumA, hsum0]
  exact add_le_add hdiff_le le_rfl

private lemma measure_le_of_withDensity_antitone {f : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hf_anti : AntitoneOn f (Set.Ici 0)) {B₀ Bₐ : Set E} (hB₀ : MeasurableSet B₀)
    (hBₐ : MeasurableSet Bₐ) (hvol : volume Bₐ = volume B₀) (hfin : volume B₀ ≠ ⊤) {r : ℝ}
    (hr : 0 ≤ r) (hle : ∀ x ∈ B₀ \ Bₐ, ‖x‖ ≤ r) (hge : ∀ x ∈ Bₐ \ B₀, r ≤ ‖x‖) :
    sphericalLocationMeasure f (0 : E) Bₐ ≤ sphericalLocationMeasure f (0 : E) B₀ :=
  measure_le_of_withDensity_antitoneOn_Ioi hf (hf_anti.mono Set.Ioi_subset_Ici_self)
    hB₀ hBₐ hvol hfin hr hle hge

/-- **Anderson ball concentration (closed balls, `(0, ∞)` unimodality)**: for a spherical
location density `AntitoneOn f (Set.Ioi 0)`, the centered measure `sphericalLocationMeasure f 0`
assigns at least as much mass to `closedBall 0 r` as to any translate `closedBall a r`. -/
theorem sphericalLocationMeasure_zero_closedBall_sub_le_of_antitoneOn_Ioi {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ioi 0)) (a : E) (r : ℝ) :
    sphericalLocationMeasure f (0 : E) (closedBall a r) ≤
      sphericalLocationMeasure f (0 : E) (closedBall (0 : E) r) := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [closedBall_eq_empty.mpr hr]
  · exact measure_le_of_withDensity_antitoneOn_Ioi hf hf_anti measurableSet_closedBall
      measurableSet_closedBall (Measure.addHaar_closedBall_center volume a r)
      measure_closedBall_lt_top.ne hr
      (fun x hx ↦ mem_closedBall_zero_iff.mp hx.1)
      (fun x hx ↦ not_lt.mp fun hlt ↦ hx.2 (mem_closedBall_zero_iff.mpr hlt.le))

/-- **Anderson ball concentration (closed balls)**: for a unimodal spherical location density
`AntitoneOn f (Set.Ici 0)`, the centered measure `sphericalLocationMeasure f 0` assigns at least
as much mass to `closedBall 0 r` as to any translate `closedBall a r`. -/
theorem sphericalLocationMeasure_zero_closedBall_sub_le {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ici 0)) (a : E) (r : ℝ) :
    sphericalLocationMeasure f (0 : E) (closedBall a r) ≤
      sphericalLocationMeasure f (0 : E) (closedBall (0 : E) r) :=
  sphericalLocationMeasure_zero_closedBall_sub_le_of_antitoneOn_Ioi hf
    (hf_anti.mono Set.Ioi_subset_Ici_self) a r

/-- **Anderson ball concentration (open balls, `(0, ∞)` unimodality)**: for a spherical location
density `AntitoneOn f (Set.Ioi 0)`, the centered measure `sphericalLocationMeasure f 0` assigns at
least as much mass to `ball 0 r` as to any translate `ball a r`. -/
theorem sphericalLocationMeasure_zero_ball_sub_le_of_antitoneOn_Ioi {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ioi 0)) (a : E) (r : ℝ) :
    sphericalLocationMeasure f (0 : E) (ball a r) ≤
      sphericalLocationMeasure f (0 : E) (ball (0 : E) r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.mpr hr]
  · exact measure_le_of_withDensity_antitoneOn_Ioi hf hf_anti measurableSet_ball measurableSet_ball
      (Measure.addHaar_ball_center volume a r) measure_ball_lt_top.ne hr.le
      (fun x hx ↦ (mem_ball_zero_iff.mp hx.1).le)
      (fun x hx ↦ not_lt.mp fun hlt ↦ hx.2 (mem_ball_zero_iff.mpr hlt))

/-- **Anderson ball concentration (open balls)**: for a unimodal spherical location density
`AntitoneOn f (Set.Ici 0)`, the centered measure `sphericalLocationMeasure f 0` assigns at least as
much mass to `ball 0 r` as to any translate `ball a r`. -/
theorem sphericalLocationMeasure_zero_ball_sub_le {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ici 0)) (a : E) (r : ℝ) :
    sphericalLocationMeasure f (0 : E) (ball a r) ≤
      sphericalLocationMeasure f (0 : E) (ball (0 : E) r) :=
  sphericalLocationMeasure_zero_ball_sub_le_of_antitoneOn_Ioi hf
    (hf_anti.mono Set.Ioi_subset_Ici_self) a r

private lemma measurable_prod_sq_norm_sub_of_monotoneOn {ρ : ℝ → ℝ}
    (hρ_mono : MonotoneOn ρ (Set.Ici 0)) :
    Measurable (fun q : E × E ↦ ρ (‖q.1 - q.2‖ ^ 2)) := by
  let ρm : ℝ → ℝ := fun t ↦ if 0 ≤ t then ρ t else ρ 0
  have hρm_mono : Monotone ρm := fun x y hxy ↦ by
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · simp only [ρm, ite_eq_left hx, ite_eq_left hy]; exact hρ_mono hx hy hxy
    · linarith
    · simp only [ρm, ite_eq_right hx, ite_eq_left hy]; exact hρ_mono (le_refl 0) hy hy
    · simp only [ρm, ite_eq_right hx, ite_eq_right hy, le_refl]
  have heq : (fun q : E × E ↦ ρ (‖q.1 - q.2‖ ^ 2)) = fun q ↦ ρm (‖q.1 - q.2‖ ^ 2) := by
    ext q; simp [ρm]
  exact heq ▸ hρm_mono.measurable.comp
    ((continuous_fst.sub continuous_snd).measurable.norm.pow_const 2)

private lemma measurable_comp_sq_norm_sub_of_monotoneOn {ρ : ℝ → ℝ}
    (hρ_mono : MonotoneOn ρ (Set.Ici 0)) (a : E) :
    Measurable (fun x : E ↦ ρ (‖x - a‖ ^ 2)) :=
  (measurable_prod_sq_norm_sub_of_monotoneOn hρ_mono).comp (measurable_id.prodMk measurable_const)

private lemma concave_le_add_of_nonneg {ρ : ℝ → ℝ} (hρ0 : ρ 0 = 0)
    (hρ_conc : ConcaveOn ℝ (Set.Ici 0) ρ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    ρ (t₁ + t₂) ≤ ρ t₁ + ρ t₂ := by
  rcases eq_or_lt_of_le (add_nonneg ht₁ ht₂) with h0 | hpos
  · have ht₁0 : t₁ = 0 := by linarith
    have ht₂0 : t₂ = 0 := by linarith
    simp [ht₁0, ht₂0, hρ0]
  · have h1 := hρ_conc.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (add_nonneg ht₁ ht₂)
      (div_nonneg ht₂ hpos.le) (div_nonneg ht₁ hpos.le) (by field_simp [hpos.ne']; ring)
    have h2 := hρ_conc.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (add_nonneg ht₁ ht₂)
      (div_nonneg ht₁ hpos.le) (div_nonneg ht₂ hpos.le) (by field_simp [hpos.ne'])
    simp only [smul_eq_mul, mul_zero, zero_add, hρ0] at h1 h2
    have h1' : (t₁ / (t₁ + t₂)) * ρ (t₁ + t₂) ≤ ρ t₁ := by
      convert h1 using 2; exact (div_mul_cancel₀ _ hpos.ne').symm
    have h2' : (t₂ / (t₁ + t₂)) * ρ (t₁ + t₂) ≤ ρ t₂ := by
      convert h2 using 2; exact (div_mul_cancel₀ _ hpos.ne').symm
    have hadd : (t₁ / (t₁ + t₂)) * ρ (t₁ + t₂) + (t₂ / (t₁ + t₂)) * ρ (t₁ + t₂) = ρ (t₁ + t₂) := by
      field_simp [hpos.ne']
    linarith

private lemma concave_two_mul_le {ρ : ℝ → ℝ} (hρ0 : ρ 0 = 0)
    (hρ_conc : ConcaveOn ℝ (Set.Ici 0) ρ) {t : ℝ} (ht : 0 ≤ t) : ρ (2 * t) ≤ 2 * ρ t := by
  simpa only [two_mul] using concave_le_add_of_nonneg hρ0 hρ_conc ht ht

/-- **Best translation equivariance (extended-real form, `(0, ∞)` unimodality)**: for any
spherical location density `AntitoneOn f (Set.Ioi 0)` and nonnegative nondecreasing `ρ` on
`[0, ∞)`, shifting by `a` never lowers
`∫⁻ x, ENNReal.ofReal (ρ (‖x - a‖ ^ 2)) ∂sphericalLocationMeasure f 0`. -/
theorem lintegral_comp_norm_sq_sphericalLocationMeasure_le_sub_of_antitoneOn_Ioi {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hρ_nn : ∀ t ≥ 0, 0 ≤ ρ t) (hρ_mono : MonotoneOn ρ (Set.Ici 0)) (a : E) :
    (∫⁻ x : E, ENNReal.ofReal (ρ (‖x‖ ^ 2)) ∂sphericalLocationMeasure f (0 : E)) ≤
      ∫⁻ x : E, ENNReal.ofReal (ρ (‖x - a‖ ^ 2)) ∂sphericalLocationMeasure f (0 : E) := by
  let P₀ : Measure E := sphericalLocationMeasure f (0 : E)
  have : IsProbabilityMeasure P₀ := hf.isProbabilityMeasure_zero
  have hm0 : Measurable (fun x : E ↦ ρ (‖x‖ ^ 2)) := by
    simpa only [sub_zero] using measurable_comp_sq_norm_sub_of_monotoneOn hρ_mono (0 : E)
  have hma : Measurable (fun x : E ↦ ρ (‖x - a‖ ^ 2)) :=
    measurable_comp_sq_norm_sub_of_monotoneOn hρ_mono a
  rw [lintegral_eq_lintegral_meas_lt P₀
      (ae_of_all _ fun x ↦ hρ_nn _ (sq_nonneg _)) hm0.aemeasurable,
    lintegral_eq_lintegral_meas_lt P₀
      (ae_of_all _ fun x ↦ hρ_nn _ (sq_nonneg _)) hma.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ t < ρ s}
  by_cases hS : S.Nonempty
  · let s₀ : ℝ := sInf S
    have hs₀_nn : 0 ≤ s₀ := le_csInf hS fun _ hs ↦ hs.1
    by_cases hs₀_mem : s₀ ∈ S
    · have hiff : ∀ s ≥ 0, t < ρ s ↔ s₀ ≤ s := fun s hs ↦
        ⟨fun hlt ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hs, hlt⟩,
          fun hle ↦ lt_of_lt_of_le hs₀_mem.2 (hρ_mono hs₀_nn hs hle)⟩
      have hset0 : {x : E | t < ρ (‖x‖ ^ 2)} = (ball (0 : E) (√s₀))ᶜ := by
        ext x; simp only [mem_ofPred_eq, mem_compl_iff, mem_ball_zero_iff, not_lt]
        rw [hiff _ (sq_nonneg _), Real.sqrt_le_iff]
        exact ⟨fun h ↦ ⟨norm_nonneg x, h⟩, (·.2)⟩
      have hseta : {x : E | t < ρ (‖x - a‖ ^ 2)} = (ball a (√s₀))ᶜ := by
        ext x; simp only [mem_ofPred_eq, mem_compl_iff, mem_ball, dist_eq_norm, not_lt]
        rw [hiff _ (sq_nonneg _), Real.sqrt_le_iff]
        exact ⟨fun h ↦ ⟨norm_nonneg _, h⟩, (·.2)⟩
      rw [hset0, hseta, measure_compl measurableSet_ball (measure_ne_top P₀ _),
        measure_compl measurableSet_ball (measure_ne_top P₀ _), measure_univ]
      exact tsub_le_tsub_left
        (sphericalLocationMeasure_zero_ball_sub_le_of_antitoneOn_Ioi hf hf_anti a (√s₀)) 1
    · have hiff : ∀ s ≥ 0, t < ρ s ↔ s₀ < s := fun s hs ↦ by
        constructor
        · intro hlt
          have hle : s₀ ≤ s := csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hs, hlt⟩
          exact lt_of_le_of_ne hle fun heq ↦ hs₀_mem (heq ▸ ⟨hs, hlt⟩)
        · intro hlt
          obtain ⟨s₁, hs₁, hs₁_lt⟩ := exists_lt_of_csInf_lt hS hlt
          exact lt_of_lt_of_le hs₁.2 (hρ_mono hs₁.1 hs hs₁_lt.le)
      have hsqrt_lt : ∀ {b : ℝ}, 0 ≤ b → (√s₀ < b ↔ s₀ < b ^ 2) := fun hb ↦ by
        rcases eq_or_lt_of_le hb with rfl | hbpos
        · simp [hs₀_nn.not_gt, (Real.sqrt_nonneg s₀).not_gt]
        · exact Real.sqrt_lt' hbpos
      have hset0 : {x : E | t < ρ (‖x‖ ^ 2)} = (closedBall (0 : E) (√s₀))ᶜ := by
        ext x; simp only [mem_ofPred_eq, mem_compl_iff, mem_closedBall_zero_iff, not_le]
        rw [hiff _ (sq_nonneg _), ← hsqrt_lt (norm_nonneg x)]
      have hseta : {x : E | t < ρ (‖x - a‖ ^ 2)} = (closedBall a (√s₀))ᶜ := by
        ext x; simp only [mem_ofPred_eq, mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
        rw [hiff _ (sq_nonneg _), ← hsqrt_lt (norm_nonneg _)]
      rw [hset0, hseta, measure_compl measurableSet_closedBall (measure_ne_top P₀ _),
        measure_compl measurableSet_closedBall (measure_ne_top P₀ _), measure_univ]
      exact tsub_le_tsub_left
        (sphericalLocationMeasure_zero_closedBall_sub_le_of_antitoneOn_Ioi hf hf_anti a (√s₀)) 1
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    have h0 : {x : E | t < ρ (‖x‖ ^ 2)} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hlt; have : ‖x‖ ^ 2 ∈ S := ⟨sq_nonneg _, hlt⟩; rw [hS] at this; exact this
    have ha : {x : E | t < ρ (‖x - a‖ ^ 2)} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hlt; have : ‖x - a‖ ^ 2 ∈ S := ⟨sq_nonneg _, hlt⟩; rw [hS] at this; exact this
    rw [h0, ha]

/-- **Best translation equivariance (extended-real form)**: for any unimodal spherical location
density `AntitoneOn f (Set.Ici 0)` and nonnegative nondecreasing `ρ` on `[0, ∞)`, shifting by `a`
never lowers `∫⁻ x, ENNReal.ofReal (ρ (‖x - a‖ ^ 2)) ∂sphericalLocationMeasure f 0`. -/
theorem lintegral_comp_norm_sq_sphericalLocationMeasure_le_sub {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ici 0))
    (hρ_nn : ∀ t ≥ 0, 0 ≤ ρ t) (hρ_mono : MonotoneOn ρ (Set.Ici 0)) (a : E) :
    (∫⁻ x : E, ENNReal.ofReal (ρ (‖x‖ ^ 2)) ∂sphericalLocationMeasure f (0 : E)) ≤
      ∫⁻ x : E, ENNReal.ofReal (ρ (‖x - a‖ ^ 2)) ∂sphericalLocationMeasure f (0 : E) :=
  lintegral_comp_norm_sq_sphericalLocationMeasure_le_sub_of_antitoneOn_Ioi hf
    (hf_anti.mono Set.Ioi_subset_Ici_self) hρ_nn hρ_mono a

private lemma integrable_comp_norm_sub_sq_of_concave {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ0 : ρ 0 = 0)
    (hρ_nn : ∀ t ≥ 0, 0 ≤ ρ t) (hρ_mono : MonotoneOn ρ (Set.Ici 0))
    (hρ_conc : ConcaveOn ℝ (Set.Ici 0) ρ)
    (hint : Integrable (fun x : E ↦ ρ (‖x‖ ^ 2)) (sphericalLocationMeasure f (0 : E))) (a : E) :
    Integrable (fun x : E ↦ ρ (‖x - a‖ ^ 2)) (sphericalLocationMeasure f (0 : E)) := by
  have : IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) := hf.isProbabilityMeasure_zero
  refine ((hint.const_mul 2).add (integrable_const (2 * ρ (‖a‖ ^ 2)))).mono'
    (measurable_comp_sq_norm_sub_of_monotoneOn hρ_mono a).aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hρ_nn _ (sq_nonneg _))]
  have hsq : ‖x - a‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
    have htri : ‖x - a‖ ≤ ‖x‖ + ‖a‖ := norm_sub_le x a
    have hsq1 : ‖x - a‖ ^ 2 ≤ (‖x‖ + ‖a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖x‖ - ‖a‖)]
  calc ρ (‖x - a‖ ^ 2)
      ≤ ρ (2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2) :=
        hρ_mono (sq_nonneg _)
          (add_nonneg (mul_nonneg two_pos.le (sq_nonneg _)) (mul_nonneg two_pos.le (sq_nonneg _)))
          hsq
    _ ≤ ρ (2 * ‖x‖ ^ 2) + ρ (2 * ‖a‖ ^ 2) :=
        concave_le_add_of_nonneg hρ0 hρ_conc
          (mul_nonneg two_pos.le (sq_nonneg _)) (mul_nonneg two_pos.le (sq_nonneg _))
    _ ≤ 2 * ρ (‖x‖ ^ 2) + 2 * ρ (‖a‖ ^ 2) :=
        add_le_add (concave_two_mul_le hρ0 hρ_conc (sq_nonneg _))
          (concave_two_mul_le hρ0 hρ_conc (sq_nonneg _))

/-- **Best translation equivariance (Bochner integral form, `(0, ∞)` unimodality)**: for a
spherical location density `AntitoneOn f (Set.Ioi 0)` and `IsAdditiveLossFn ρ` with finite centered
risk, shifting `X` by `a` never decreases
`∫ x, ρ (‖x - a‖ ^ 2) ∂sphericalLocationMeasure f 0`. -/
theorem integral_comp_norm_sq_sphericalLocationMeasure_le_sub_of_antitoneOn_Ioi {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hρ : IsAdditiveLossFn ρ)
    (hint : Integrable (fun x : E ↦ ρ (‖x‖ ^ 2)) (sphericalLocationMeasure f (0 : E))) (a : E) :
    (∫ x : E, ρ (‖x‖ ^ 2) ∂sphericalLocationMeasure f (0 : E)) ≤
      ∫ x : E, ρ (‖x - a‖ ^ 2) ∂sphericalLocationMeasure f (0 : E) := by
  have hint_a := integrable_comp_norm_sub_sq_of_concave hf hρ.zero
    (fun _ ht ↦ hρ.nonneg ht) hρ.monotoneOn hρ.concaveOn hint a
  have hlint := lintegral_comp_norm_sq_sphericalLocationMeasure_le_sub_of_antitoneOn_Ioi hf hf_anti
    (fun _ ht ↦ hρ.nonneg ht) hρ.monotoneOn a
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ hρ.nonneg (sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hint_a (ae_of_all _ fun _ ↦ hρ.nonneg (sq_nonneg _))]
    at hlint
  have hnn : 0 ≤ ∫ x : E, ρ (‖x - a‖ ^ 2) ∂sphericalLocationMeasure f (0 : E) :=
    integral_nonneg fun _ ↦ hρ.nonneg (sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hlint

/-- **Best translation equivariance (Bochner integral form)**: for a unimodal spherical location
density `AntitoneOn f (Set.Ici 0)` and `IsAdditiveLossFn ρ` with finite centered risk, shifting
`X` by `a` never decreases `∫ x, ρ (‖x - a‖ ^ 2) ∂sphericalLocationMeasure f 0`. -/
theorem integral_comp_norm_sq_sphericalLocationMeasure_le_sub {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ici 0))
    (hρ : IsAdditiveLossFn ρ)
    (hint : Integrable (fun x : E ↦ ρ (‖x‖ ^ 2)) (sphericalLocationMeasure f (0 : E))) (a : E) :
    (∫ x : E, ρ (‖x‖ ^ 2) ∂sphericalLocationMeasure f (0 : E)) ≤
      ∫ x : E, ρ (‖x - a‖ ^ 2) ∂sphericalLocationMeasure f (0 : E) :=
  integral_comp_norm_sq_sphericalLocationMeasure_le_sub_of_antitoneOn_Ioi hf
    (hf_anti.mono Set.Ioi_subset_Ici_self) hρ hint a

private lemma tendsto_sphericalLocationMeasure_closedBall {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) :
    Tendsto (fun m : ℕ ↦ sphericalLocationMeasure f (0 : E) (closedBall (0 : E) (m : ℝ)))
      atTop (𝓝 1) := by
  have : IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) := hf.isProbabilityMeasure_zero
  have hU : (⋃ m : ℕ, closedBall (0 : E) (m : ℝ)) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (let ⟨m, hm⟩ := exists_nat_ge ‖x‖
      ⟨m, mem_closedBall_zero_iff.mpr hm⟩)
  have hmono : Monotone (fun m : ℕ ↦ closedBall (0 : E) (m : ℝ)) := fun _ _ h ↦
    closedBall_subset_closedBall (Nat.cast_le.mpr h)
  simpa [Function.comp_def, hU, measure_univ] using
    tendsto_measure_iUnion_atTop (μ := sphericalLocationMeasure f (0 : E)) hmono

private lemma tendsto_setIntegral_compl_closedBall {f ρ : ℝ → ℝ}
    (_hf : IsSphericalLocationDensity f E) (hρ_nn : ∀ t ≥ 0, 0 ≤ ρ t)
    (hρ_mono : MonotoneOn ρ (Set.Ici 0))
    (hint : Integrable (fun x : E ↦ ρ (‖x‖ ^ 2)) (sphericalLocationMeasure f (0 : E))) :
    Tendsto (fun m : ℕ ↦
      ∫ x in (closedBall (0 : E) (m : ℝ))ᶜ, ρ (‖x‖ ^ 2) ∂sphericalLocationMeasure f (0 : E))
      atTop (𝓝 0) := by
  let P₀ : Measure E := sphericalLocationMeasure f (0 : E)
  simp_rw [← integral_indicator measurableSet_closedBall.compl]
  rw [show (0 : ℝ) = ∫ _ : E, (0 : ℝ) ∂P₀ by simp]
  refine tendsto_integral_of_dominated_convergence (fun x : E ↦ ρ (‖x‖ ^ 2)) ?_ hint ?_ ?_
  · intro m
    have hm0 : Measurable (fun x : E ↦ ρ (‖x‖ ^ 2)) := by
      simpa only [sub_zero] using measurable_comp_sq_norm_sub_of_monotoneOn hρ_mono (0 : E)
    exact (hm0.indicator measurableSet_closedBall.compl).aestronglyMeasurable
  · refine fun m ↦ ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hρ_nn _ (sq_nonneg _)) x)]
    by_cases hx : x ∈ (closedBall (0 : E) (m : ℝ))ᶜ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact hρ_nn _ (sq_nonneg _)
  · refine ae_of_all _ fun x ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    rw [Set.indicator_of_notMem (notMem_compl_iff.mpr
      (mem_closedBall_zero_iff.mpr (hN.trans (Nat.cast_le.mpr hm))))]

private lemma setLIntegral_mul_f_eq_setLIntegral {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ_mono : MonotoneOn ρ (Set.Ici 0))
    (M₁ : ℝ) (a : E) :
    ∫⁻ u in closedBall (0 : E) M₁,
        ENNReal.ofReal (ρ (‖u - a‖ ^ 2)) * ENNReal.ofReal (f (‖u‖ ^ 2)) ∂volume =
      ∫⁻ u in closedBall (0 : E) M₁, ENNReal.ofReal (ρ (‖u - a‖ ^ 2))
        ∂sphericalLocationMeasure f (0 : E) := by
  have hP₀_eq : sphericalLocationMeasure f (0 : E) =
      volume.withDensity (fun u : E ↦ ENNReal.ofReal (f (‖u‖ ^ 2))) := by
    rw [sphericalLocationMeasure_def]; congr 1; ext u; simp
  have hfw : Measurable (fun u : E ↦ ENNReal.ofReal (f (‖u‖ ^ 2))) :=
    (hf.measurable.comp (by fun_prop : Measurable fun u : E ↦ ‖u‖ ^ 2)).ennreal_ofReal
  rw [hP₀_eq, setLIntegral_withDensity_eq_setLIntegral_mul volume hfw
    ((measurable_comp_sq_norm_sub_of_monotoneOn hρ_mono a).ennreal_ofReal) measurableSet_closedBall]
  exact setLIntegral_congr_fun measurableSet_closedBall fun u _ ↦ by rw [Pi.mul_apply, mul_comm]

private lemma isMinimaxEstimator_id_unbalanced_of_ball_lb {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ_nn : ∀ t ≥ 0, 0 ≤ ρ t)
    (hρ_mono : MonotoneOn ρ (Set.Ici 0))
    (hint : Integrable (fun x : E ↦ ρ (‖x‖ ^ 2)) (sphericalLocationMeasure f (0 : E)))
    (hball_lb : ∀ η < ∫ x : E, ρ (‖x‖ ^ 2) ∂sphericalLocationMeasure f (0 : E),
      ∃ M₁ > 0, ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ L : ℝ, η ≤ (1 - ε) * L ∧
        ∀ a : E, ENNReal.ofReal L ≤ ∫⁻ u in closedBall (0 : E) M₁,
          ENNReal.ofReal (ρ (‖u - a‖ ^ 2)) * ENNReal.ofReal (f (‖u‖ ^ 2)) ∂volume) :
    IsMinimaxEstimator (fun θ d : E ↦ ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)))
      (sphericalLocationKernel f hf) (Kernel.deterministic id measurable_id) := by
  let P := sphericalLocationKernel f hf
  let P₀ : Measure E := sphericalLocationMeasure f (0 : E)
  let ℓu : E → E → ℝ≥0∞ := fun θ d ↦ ENNReal.ofReal (ρ (‖d - θ‖ ^ 2))
  have : IsProbabilityMeasure P₀ := hf.isProbabilityMeasure_zero
  let c : ℝ := ∫ x : E, ρ (‖x‖ ^ 2) ∂P₀
  have hc_nn : 0 ≤ c := integral_nonneg fun x ↦ hρ_nn _ (sq_nonneg _)
  have hℓum : ∀ θ, Measurable (ℓu θ) := fun θ ↦
    (measurable_comp_sq_norm_sub_of_monotoneOn hρ_mono θ).ennreal_ofReal
  have hrisk_id : ∀ θ : E,
      estimatorRisk ℓu P (Kernel.deterministic id measurable_id) θ = ENNReal.ofReal c := fun θ ↦ by
    rw [estimatorRisk_eq_lintegral_lintegral ℓu hℓum]
    simp_rw [Kernel.deterministic_apply, lintegral_dirac' _ (hℓum θ), id_eq]
    rw [sphericalLocationKernel_apply, ← sphericalLocationMeasure_map_add f θ,
      lintegral_map (hℓum θ) (measurable_add_const θ),
      show (fun x : E ↦ ℓu θ (x + θ)) =
        fun x : E ↦ ENNReal.ofReal (ρ (‖x‖ ^ 2)) by ext x; simp [ℓu]]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ hρ_nn _ (sq_nonneg _))).symm
  let π : ℕ → Measure E := fun n ↦ TauCeti.Probability.uniformBallMeasure (0 : E) ((n : ℝ) + 1)
  have hπ_prob : ∀ n : ℕ, IsProbabilityMeasure (π n) := fun n ↦
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure (by positivity)
  refine isMinimaxEstimator_of_iSup_estimatorRisk_le_iSup_bayesRisk hπ_prob ?_
  rw [show (⨆ θ : E, estimatorRisk ℓu P (Kernel.deterministic id measurable_id) θ) =
    ENNReal.ofReal c
    from by simp_rw [hrisk_id]; exact ciSup_const]
  rcases eq_or_lt_of_le hc_nn with hc0 | _hc_pos
  · rw [← hc0, ENNReal.ofReal_zero]; exact bot_le
  have happrox : ∀ η < c, ∃ n : ℕ, ENNReal.ofReal η ≤ bayesRisk ℓu P (π n) := by
    intro η hη
    rcases le_or_gt η 0 with hη0 | hη_pos
    · exact ⟨0, by rw [ENNReal.ofReal_of_nonpos hη0]; exact bot_le⟩
    obtain ⟨M₁, hM₁_pos, ε, ⟨hε_pos, hε_lt1⟩, L, hη_le, hinner_lb⟩ := hball_lb η hη
    have hn_ex : ∃ n : ℕ, M₁ < (n : ℝ) + 1 ∧
        1 - ε ≤ (((n : ℝ) + 1 - M₁) / ((n : ℝ) + 1)) ^ (Module.finrank ℝ E) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - M₁ / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have hdiv : Tendsto (fun n : ℕ ↦ M₁ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hdiv
      have htend_inv : Tendsto (fun n : ℕ ↦ (1 - M₁ / ((n : ℝ) + 1)) ^ Module.finrank ℝ E)
          atTop (𝓝 1) := by
        simpa using h1.pow (Module.finrank ℝ E)
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
        (htend_inv.eventually (Ici_mem_nhds (by linarith : 1 - ε < 1)))
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt M₁
      let n := max k₀ k₁
      refine ⟨n, hk₁.trans_le (by exact_mod_cast (le_max_right k₀ k₁).trans (Nat.le_succ _)), ?_⟩
      have hval := hk₀ n (le_max_left _ _)
      rwa [show 1 - M₁ / ((n : ℝ) + 1) = ((n : ℝ) + 1 - M₁) / ((n : ℝ) + 1) by
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]] at hval
    obtain ⟨n, hM₁_lt_R, hvol_ratio⟩ := hn_ex
    refine ⟨n, ?_⟩
    let R : ℝ := (n : ℝ) + 1
    have hR_pos : 0 < R := hM₁_pos.trans hM₁_lt_R
    have hRmM₁_pos : 0 < R - M₁ := sub_pos.mpr hM₁_lt_R
    simp only [bayesRisk, le_iInf_iff]
    intro κ hκ
    rw [avgRisk_eq_lintegral_estimatorRisk]
    have hm_ρ2 : Measurable (fun q : E × E ↦ ENNReal.ofReal (ρ (‖q.1 - q.2‖ ^ 2))) :=
      (measurable_prod_sq_norm_sub_of_monotoneOn hρ_mono).ennreal_ofReal
    have hest_eq : ∀ θ : E, estimatorRisk ℓu P κ θ =
        ∫⁻ x, (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) *
          ENNReal.ofReal (f (‖x - θ‖ ^ 2)) ∂volume := fun θ ↦ by
      rw [estimatorRisk_eq_lintegral_lintegral ℓu hℓum, sphericalLocationKernel_apply,
        sphericalLocationMeasure_def, lintegral_withDensity_eq_lintegral_mul₀']
      · exact lintegral_congr fun x ↦ by rw [Pi.mul_apply, mul_comm]
      · exact (hf.measurable.comp (by fun_prop)).ennreal_ofReal.aemeasurable
      · exact (Measurable.lintegral_kernel_prod_right' (κ := κ)
          (hm_ρ2.comp (measurable_snd.prodMk measurable_const))).aemeasurable
    simp_rw [hest_eq]
    have hπ_dens : π n = (volume (ball (0 : E) R))⁻¹ • volume.restrict (ball (0 : E) R) := by
      dsimp [π]; rw [TauCeti.Probability.uniformBallMeasure_of_ne_zero hR_pos.ne',
        ProbabilityTheory.cond]
    rw [hπ_dens, lintegral_smul_measure, ← lintegral_indicator measurableSet_ball]
    have hswap :
        (∫⁻ θ, (ball (0 : E) R).indicator (fun θ ↦ ∫⁻ x,
          (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) *
            ENNReal.ofReal (f (‖x - θ‖ ^ 2)) ∂volume) θ ∂volume) =
        ∫⁻ x, ∫⁻ θ in ball (0 : E) R,
          (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) *
            ENNReal.ofReal (f (‖x - θ‖ ^ 2)) ∂volume ∂volume := by
      have hmove : (fun θ : E ↦ (ball (0 : E) R).indicator (fun θ ↦ ∫⁻ x,
            (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) *
              ENNReal.ofReal (f (‖x - θ‖ ^ 2)) ∂volume) θ) =
          fun θ ↦ ∫⁻ x, (ball (0 : E) R).indicator (fun θ ↦
            (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) *
              ENNReal.ofReal (f (‖x - θ‖ ^ 2))) θ ∂volume := by
        ext θ; by_cases hθ : θ ∈ ball (0 : E) R <;> simp [hθ]
      rw [hmove]
      have hm_pair : Measurable (fun p : E × E ↦ (ball (0 : E) R).indicator (fun θ ↦
          (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ p.2)) *
            ENNReal.ofReal (f (‖p.2 - θ‖ ^ 2))) p.1) := by
        let κ' : Kernel (E × E) E := κ.comap Prod.snd measurable_snd
        have hm_inner : Measurable (fun p : E × E ↦
            ∫⁻ d, ENNReal.ofReal (ρ (‖d - p.1‖ ^ 2)) ∂(κ' p)) :=
          Measurable.lintegral_kernel_prod_right' (κ := κ')
            (hm_ρ2.comp (measurable_snd.prodMk measurable_fst.fst))
        have hm_f : Measurable (fun p : E × E ↦ ENNReal.ofReal (f (‖p.2 - p.1‖ ^ 2))) :=
          (hf.measurable.comp ((measurable_snd.sub measurable_fst).norm.pow_const 2)).ennreal_ofReal
        have hm_prod := hm_inner.mul hm_f
        have hrew : (fun p : E × E ↦ (ball (0 : E) R).indicator (fun θ ↦
              (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ p.2)) *
                ENNReal.ofReal (f (‖p.2 - θ‖ ^ 2))) p.1) =
            (ball (0 : E) R ×ˢ univ).indicator (fun p : E × E ↦
              (∫⁻ d, ENNReal.ofReal (ρ (‖d - p.1‖ ^ 2)) ∂(κ' p)) *
                ENNReal.ofReal (f (‖p.2 - p.1‖ ^ 2))) := by
          ext p; by_cases hp : p.1 ∈ ball (0 : E) R <;> simp [hp, κ']
        exact hrew ▸ hm_prod.indicator (measurableSet_ball.prod MeasurableSet.univ)
      rw [lintegral_lintegral_swap hm_pair.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_indicator measurableSet_ball]
    rw [hswap]
    have hx_lb : ∀ x ∈ ball (0 : E) (R - M₁), ENNReal.ofReal L ≤ ∫⁻ θ in ball (0 : E) R,
        (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) *
          ENNReal.ofReal (f (‖x - θ‖ ^ 2)) ∂volume := by
      intro x hx
      have hsub_ball : closedBall (0 : E) M₁ ⊆ (fun u : E ↦ x - u) ⁻¹' ball (0 : E) R := by
        intro u hu
        rw [mem_preimage, mem_ball_zero_iff]
        exact (norm_sub_le x u).trans_lt
          (by linarith [mem_ball_zero_iff.mp hx, mem_closedBall_zero_iff.mp hu])
      have hpres : MeasurePreserving (fun u : E ↦ x - u) volume volume := by
        rw [show (fun u : E ↦ x - u) = (fun v : E ↦ x + v) ∘ (fun u : E ↦ -u) by
          ext u; simp [sub_eq_add_neg]]
        exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
      have hm1 : Measurable (fun θ : E ↦ ∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) :=
        Measurable.lintegral_kernel_prod_right' (κ := Kernel.const E (κ x))
          (hm_ρ2.comp (measurable_snd.prodMk measurable_fst))
      have hmeas_g : Measurable (fun θ : E ↦
          (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) *
            ENNReal.ofReal (f (‖x - θ‖ ^ 2))) :=
        hm1.mul ((hf.measurable.comp ((measurable_const.sub measurable_id).norm.pow_const
          2)).ennreal_ofReal)
      have hsubst' :
          (∫⁻ θ in ball (0 : E) R, (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) *
            ENNReal.ofReal (f (‖x - θ‖ ^ 2)) ∂volume) =
          ∫⁻ u in (fun u : E ↦ x - u) ⁻¹' ball (0 : E) R,
            (∫⁻ d, ENNReal.ofReal (ρ (‖u - (x - d)‖ ^ 2)) ∂(κ x)) *
              ENNReal.ofReal (f (‖u‖ ^ 2)) ∂volume := by
        have hm_ind : Measurable (fun a : E ↦ (ball (0 : E) R).indicator (fun θ ↦
            (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) *
              ENNReal.ofReal (f (‖x - θ‖ ^ 2))) a) := hmeas_g.indicator measurableSet_ball
        rw [← lintegral_indicator measurableSet_ball]
        conv_lhs => rw [← hpres.map_eq]
        rw [lintegral_map hm_ind hpres.measurable,
          ← lintegral_indicator (hpres.measurable measurableSet_ball)]
        refine lintegral_congr fun u ↦ ?_
        by_cases hxu : x - u ∈ ball (0 : E) R
        · rw [Set.indicator_of_mem hxu, Set.indicator_of_mem (mem_preimage.mpr hxu),
            show ‖x - (x - u)‖ ^ 2 = ‖u‖ ^ 2 by simp [sub_sub_cancel]]
          congr 1; exact lintegral_congr fun d ↦ by rw [show d - (x - u) = u - (x - d) by abel]
        · rw [Set.indicator_of_notMem hxu, Set.indicator_of_notMem (mt mem_preimage.mp hxu)]
      rw [hsubst']
      refine le_trans ?_ (lintegral_mono_set hsub_ball)
      have hswap_ud :
          (∫⁻ u in closedBall (0 : E) M₁,
            (∫⁻ d, ENNReal.ofReal (ρ (‖u - (x - d)‖ ^ 2)) ∂(κ x)) *
              ENNReal.ofReal (f (‖u‖ ^ 2)) ∂volume) =
          ∫⁻ d, (∫⁻ u in closedBall (0 : E) M₁,
            ENNReal.ofReal (ρ (‖u - (x - d)‖ ^ 2)) *
              ENNReal.ofReal (f (‖u‖ ^ 2)) ∂volume) ∂(κ x) := by
        have hpull : ∀ u : E, (∫⁻ d, ENNReal.ofReal (ρ (‖u - (x - d)‖ ^ 2)) ∂(κ x)) *
            ENNReal.ofReal (f (‖u‖ ^ 2)) =
            ∫⁻ d, ENNReal.ofReal (ρ (‖u - (x - d)‖ ^ 2)) *
              ENNReal.ofReal (f (‖u‖ ^ 2)) ∂(κ x) := fun u ↦
          (lintegral_mul_const _ (hm_ρ2.comp (measurable_const.prodMk
            (measurable_const.sub measurable_id)))).symm
        rw [setLIntegral_congr_fun measurableSet_closedBall fun u _ ↦ hpull u]
        exact lintegral_lintegral_swap ((hm_ρ2.comp (measurable_fst.prodMk
          (measurable_const.sub measurable_snd))).mul
          ((hf.measurable.comp (measurable_fst.norm.pow_const 2)).ennreal_ofReal)).aemeasurable
      rw [hswap_ud, show ENNReal.ofReal L = ∫⁻ _ : E, ENNReal.ofReal L ∂(κ x) by
        rw [lintegral_const, measure_univ, mul_one]]
      exact lintegral_mono fun d ↦ hinner_lb (x - d)
    have hvol_eq : (volume (ball (0 : E) R))⁻¹ * volume (ball (0 : E) (R - M₁)) =
        ENNReal.ofReal (((R - M₁) / R) ^ (Module.finrank ℝ E)) := by
      have hv1_pos : volume (ball (0 : E) 1) ≠ 0 :=
        (measure_ball_pos volume (0 : E) zero_lt_one).ne'
      have hv1_top : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
      rw [Measure.addHaar_ball_of_pos volume (0 : E) hR_pos,
        Measure.addHaar_ball_of_pos volume (0 : E) hRmM₁_pos,
        ENNReal.mul_inv (Or.inr hv1_top) (Or.inl ENNReal.ofReal_ne_top)]
      calc ((ENNReal.ofReal (R ^ Module.finrank ℝ E))⁻¹ * (volume (ball (0 : E) 1))⁻¹) *
            (ENNReal.ofReal ((R - M₁) ^ Module.finrank ℝ E) * volume (ball (0 : E) 1))
          = (ENNReal.ofReal ((R - M₁) ^ Module.finrank ℝ E) *
              (ENNReal.ofReal (R ^ Module.finrank ℝ E))⁻¹) *
            ((volume (ball (0 : E) 1))⁻¹ * volume (ball (0 : E) 1)) := by ring
        _ = ENNReal.ofReal (((R - M₁) / R) ^ Module.finrank ℝ E) := by
          rw [ENNReal.inv_mul_cancel hv1_pos hv1_top, mul_one,
            ← ENNReal.ofReal_inv_of_pos (pow_pos hR_pos _),
            ← ENNReal.ofReal_mul (pow_nonneg hRmM₁_pos.le _), ← div_eq_mul_inv, div_pow]
    have h1 : ENNReal.ofReal η ≤ ENNReal.ofReal (1 - ε) * ENNReal.ofReal L := by
      rw [← ENNReal.ofReal_mul (by linarith)]; exact ENNReal.ofReal_le_ofReal hη_le
    have hmono_x : (∫⁻ x in ball (0 : E) (R - M₁), ∫⁻ θ in ball (0 : E) R,
          (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) *
            ENNReal.ofReal (f (‖x - θ‖ ^ 2)) ∂volume ∂volume) ≤
        ∫⁻ x, ∫⁻ θ in ball (0 : E) R,
          (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) *
            ENNReal.ofReal (f (‖x - θ‖ ^ 2)) ∂volume ∂volume :=
      setLIntegral_le_lintegral _ _
    calc ENNReal.ofReal η
        ≤ ENNReal.ofReal (1 - ε) * ENNReal.ofReal L := h1
      _ ≤ ENNReal.ofReal (((R - M₁) / R) ^ (Module.finrank ℝ E)) * ENNReal.ofReal L := by gcongr
      _ = (volume (ball (0 : E) R))⁻¹ *
            (ENNReal.ofReal L * volume (ball (0 : E) (R - M₁))) := by rw [← hvol_eq]; ring
      _ ≤ (volume (ball (0 : E) R))⁻¹ *
            ∫⁻ x in ball (0 : E) (R - M₁), ∫⁻ θ in ball (0 : E) R,
              (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) *
                ENNReal.ofReal (f (‖x - θ‖ ^ 2)) ∂volume ∂volume := by
            gcongr; rw [← setLIntegral_const (s := ball (0 : E) (R - M₁))]
            exact setLIntegral_mono' measurableSet_ball hx_lb
      _ ≤ (volume (ball (0 : E) R))⁻¹ *
            ∫⁻ x, ∫⁻ θ in ball (0 : E) R,
              (∫⁻ d, ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)) ∂(κ x)) *
                ENNReal.ofReal (f (‖x - θ‖ ^ 2)) ∂volume ∂volume := by gcongr
  have hsub : Tendsto (fun k : ℕ ↦ c - 1 / ((k : ℝ) + 1)) atTop (𝓝 c) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub) ?_
  filter_upwards with k
  obtain ⟨n, hn⟩ := happrox (c - 1 / ((k : ℝ) + 1))
    (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
  exact hn.trans (le_iSup (fun n ↦ bayesRisk ℓu P (π n)) n)

/-- **Kiefer (1957) minimaxity theorem (best-equivariant form)**: if `X ~ f(‖x - θ‖²)` is a
spherically symmetric location model, `ρ` is nondecreasing, nonnegative, and concave on `[0, ∞)`
with `ρ 0 = 0`, `δ₀(X) = X` has finite risk, and `δ₀` is best translation-equivariant
(`∀ a, E₀[ρ(‖X‖²)] ≤ E₀[ρ(‖X - a‖²)]`), then `δ₀(X) = X` is minimax (`IsMinimaxEstimator`)
among all Markov kernels under unbalanced loss `ENNReal.ofReal (ρ (‖d - θ‖ ^ 2))`. -/
theorem isMinimaxEstimator_id_unbalanced_of_bestEquivariant {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ0 : ρ 0 = 0) (hρ_nn : ∀ t ≥ 0, 0 ≤ ρ t)
    (hρ_mono : MonotoneOn ρ (Set.Ici 0)) (hρ_conc : ConcaveOn ℝ (Set.Ici 0) ρ)
    (hint : Integrable (fun x : E ↦ ρ (‖x‖ ^ 2)) (sphericalLocationMeasure f (0 : E)))
    (hbest : ∀ a : E, (∫ x : E, ρ (‖x‖ ^ 2) ∂sphericalLocationMeasure f (0 : E)) ≤
      ∫ x : E, ρ (‖x - a‖ ^ 2) ∂sphericalLocationMeasure f (0 : E)) :
    IsMinimaxEstimator (fun θ d : E ↦ ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)))
      (sphericalLocationKernel f hf) (Kernel.deterministic id measurable_id) := by
  let P₀ : Measure E := sphericalLocationMeasure f (0 : E)
  have : IsProbabilityMeasure P₀ := hf.isProbabilityMeasure_zero
  let c : ℝ := ∫ x : E, ρ (‖x‖ ^ 2) ∂P₀
  refine isMinimaxEstimator_id_unbalanced_of_ball_lb hf hρ_nn hρ_mono hint fun η hη ↦ ?_
  rcases le_or_gt η 0 with _ | hη_pos
  · exact ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, 0, by linarith, fun _ ↦ by simp⟩
  have hc_pos : 0 < c := hη_pos.trans hη
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < c ∧
      η ≤ (1 - ε) * (c - 3 * ε) ∧ η ≤ (1 - ε) * ((c - ε) * (1 - ε)) := by
    have ht1 : Tendsto (fun ε : ℝ ↦ (1 - ε) * (c - 3 * ε)) (𝓝 (0 : ℝ)) (𝓝 c) := by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ (1 - ε) * (c - 3 * ε)).tendsto 0)
    have ht2 : Tendsto (fun ε : ℝ ↦ (1 - ε) * ((c - ε) * (1 - ε))) (𝓝 (0 : ℝ)) (𝓝 c) := by
      simpa using ((by fun_prop :
        Continuous fun ε : ℝ ↦ (1 - ε) * ((c - ε) * (1 - ε))).tendsto 0)
    have h_ev := ((ht1.eventually (Ioi_mem_nhds hη)).and (ht2.eventually (Ioi_mem_nhds hη))).and
      ((eventually_lt_nhds zero_lt_one).and (eventually_lt_nhds hc_pos))
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhds_basis_Ioo_pos (0 : ℝ)).mem_iff.mp h_ev
    have hmem := hδ (show δ / 2 ∈ Ioo (0 - δ) (0 + δ) from ⟨by linarith, by linarith⟩)
    exact ⟨δ / 2, half_pos hδ_pos, hmem.2.1, hmem.2.2, hmem.1.1.le, hmem.1.2.le⟩
  obtain ⟨ε, hε_pos, hε_lt1, _hε_ltc, hη1, hη2⟩ := hε_ex
  have hT_ex : ∃ T : ℝ, 0 < T ∧ c - ε ≤ ρ (T ^ 2) := by
    by_contra hno; push Not at hno
    have hle_all : ∀ x : E, ρ (‖x‖ ^ 2) ≤ c - ε := fun x ↦ by
      let k : ℕ := max 1 ⌈‖x‖⌉₊
      have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      have hx_le : ‖x‖ ≤ (k : ℝ) := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr (le_max_right _ _))
      exact (hρ_mono (sq_nonneg _) (sq_nonneg _)
        (pow_le_pow_left₀ (norm_nonneg x) hx_le 2)).trans (hno (k : ℝ) hk).le
    have hc_le : c ≤ c - ε :=
      (integral_mono hint (integrable_const _) hle_all).trans_eq (by simp [probReal_univ])
    linarith
  obtain ⟨T, hT_pos, hρT⟩ := hT_ex
  have hM₀_ex : ∃ M₀ : ℝ, 0 < M₀ ∧ 1 - ε ≤ P₀.real (closedBall (0 : E) M₀) := by
    obtain ⟨m, hm⟩ :=
      eventually_atTop.mp ((tendsto_sphericalLocationMeasure_closedBall hf).eventually
      (Ici_mem_nhds (ENNReal.ofReal_lt_one.mpr (by linarith) : ENNReal.ofReal (1 - ε) < 1)))
    let m' := max 1 m
    refine ⟨(m' : ℝ), Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), ?_⟩
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P₀ _)).mp (hm m' (le_max_right _ _))
  obtain ⟨M₀, hM₀_pos, hP₀_M₀⟩ := hM₀_ex
  let A : ℝ := M₀ + T
  let B : ℝ := 2 * ρ (A ^ 2) + 1
  have hB_pos : 0 < B := by linarith [hρ_nn (A ^ 2) (sq_nonneg A)]
  have hcompl_tend : Tendsto (fun m : ℕ ↦ P₀ (closedBall (0 : E) (m : ℝ))ᶜ) atTop (𝓝 0) := by
    have hU : (⋂ m : ℕ, (closedBall (0 : E) (m : ℝ))ᶜ) = ∅ := by
      rw [← Set.compl_iUnion, eq_univ_of_forall fun x ↦ mem_iUnion.mpr
        (let ⟨m, hm⟩ := exists_nat_ge ‖x‖; ⟨m, mem_closedBall_zero_iff.mpr hm⟩), Set.compl_univ]
    have h := tendsto_measure_iInter_atTop (μ := P₀) (s :=
      fun m : ℕ ↦ (closedBall (0 : E) (m : ℝ))ᶜ)
      (fun m ↦ measurableSet_closedBall.compl.nullMeasurableSet)
      (fun _ _ h ↦ compl_subset_compl.mpr (closedBall_subset_closedBall (Nat.cast_le.mpr h)))
      ⟨0, measure_ne_top P₀ _⟩
    simpa [Function.comp_def, hU] using h
  have hM₁_ex : ∃ M₁ : ℝ, M₀ ≤ M₁ ∧ 0 < M₁ ∧
      (∫ x in (closedBall (0 : E) M₁)ᶜ, ρ (‖x‖ ^ 2) ∂P₀) ≤ ε / 2 ∧
      2 * ρ (A ^ 2) * P₀.real (closedBall (0 : E) M₁)ᶜ ≤ ε / 2 := by
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge M₀
    obtain ⟨m1, hm1⟩ := eventually_atTop.mp ((tendsto_setIntegral_compl_closedBall hf hρ_nn
      hρ_mono hint).eventually (Iic_mem_nhds (half_pos hε_pos)))
    obtain ⟨m2, hm2⟩ := eventually_atTop.mp (hcompl_tend.eventually (Iic_mem_nhds
      (ENNReal.ofReal_pos.mpr (div_pos (half_pos hε_pos) hB_pos))))
    let m := max m₀ (max m1 m2)
    refine ⟨(m : ℝ), hm₀.trans (Nat.cast_le.mpr (le_max_left _ _)),
      hM₀_pos.trans_le (hm₀.trans (Nat.cast_le.mpr (le_max_left _ _))),
      hm1 m (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
    have hreal : P₀.real (closedBall (0 : E) (m : ℝ))ᶜ ≤ (ε / 2) / B :=
      ENNReal.toReal_le_of_le_ofReal (div_pos (half_pos hε_pos) hB_pos).le
        (hm2 m (le_trans (le_max_right _ _) (le_max_right _ _)))
    calc 2 * ρ (A ^ 2) * P₀.real (closedBall (0 : E) (m : ℝ))ᶜ
        ≤ B * P₀.real (closedBall (0 : E) (m : ℝ))ᶜ := by gcongr; linarith
      _ ≤ B * ((ε / 2) / B) := by gcongr
      _ = ε / 2 := mul_div_cancel₀ _ hB_pos.ne'
  obtain ⟨M₁, hM₀_le_M₁, hM₁_pos, htail_le, hcompl_le⟩ := hM₁_ex
  refine ⟨M₁, hM₁_pos, ε, ⟨hε_pos, hε_lt1⟩, min (c - 3 * ε) ((c - ε) * (1 - ε)), ?_, ?_⟩
  · exact (le_min hη1 hη2).trans_eq
      (mul_min_of_nonneg (c - 3 * ε) ((c - ε) * (1 - ε)) (by linarith)).symm
  · intro a
    rw [setLIntegral_mul_f_eq_setLIntegral hf hρ_mono M₁ a]
    by_cases ha : A ≤ ‖a‖
    · have hpt : ∀ u ∈ closedBall (0 : E) M₀,
          ENNReal.ofReal (c - ε) ≤ ENNReal.ofReal (ρ (‖u - a‖ ^ 2)) := fun u hu ↦ by
        have h1 : ‖a‖ ≤ ‖a - u‖ + ‖u‖ := by simpa [sub_add_cancel] using norm_add_le (a - u) u
        have hT_le : T ≤ ‖u - a‖ := by linarith [mem_closedBall_zero_iff.mp hu, norm_sub_rev u a]
        exact ENNReal.ofReal_le_ofReal
          (hρT.trans (hρ_mono (sq_nonneg _) (sq_nonneg _) (pow_le_pow_left₀ hT_pos.le hT_le 2)))
      calc ENNReal.ofReal (min (c - 3 * ε) ((c - ε) * (1 - ε)))
          ≤ ENNReal.ofReal ((c - ε) * (1 - ε)) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ ≤ ENNReal.ofReal (c - ε) * P₀ (closedBall (0 : E) M₀) := by
            rw [ENNReal.ofReal_mul (by linarith)]
            refine mul_le_mul_of_nonneg_left ?_ bot_le
            rw [← ENNReal.ofReal_toReal (measure_ne_top P₀ _)]
            exact ENNReal.ofReal_le_ofReal hP₀_M₀
        _ = ∫⁻ _ in closedBall (0 : E) M₀, ENNReal.ofReal (c - ε) ∂P₀ :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ u in closedBall (0 : E) M₀, ENNReal.ofReal (ρ (‖u - a‖ ^ 2)) ∂P₀ :=
            setLIntegral_mono' measurableSet_closedBall hpt
        _ ≤ ∫⁻ u in closedBall (0 : E) M₁, ENNReal.ofReal (ρ (‖u - a‖ ^ 2)) ∂P₀ :=
            lintegral_mono_set (closedBall_subset_closedBall hM₀_le_M₁)
    · push Not at ha
      have hint_a := integrable_comp_norm_sub_sq_of_concave hf hρ0 hρ_nn hρ_mono hρ_conc hint a
      have hfull : ENNReal.ofReal c ≤ ∫⁻ u, ENNReal.ofReal (ρ (‖u - a‖ ^ 2)) ∂P₀ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_a
          (ae_of_all _ fun _ ↦ hρ_nn _ (sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (hbest a)
      have hsplit : (∫⁻ u, ENNReal.ofReal (ρ (‖u - a‖ ^ 2)) ∂P₀) =
          (∫⁻ u in closedBall (0 : E) M₁, ENNReal.ofReal (ρ (‖u - a‖ ^ 2)) ∂P₀) +
            ∫⁻ u in (closedBall (0 : E) M₁)ᶜ, ENNReal.ofReal (ρ (‖u - a‖ ^ 2)) ∂P₀ :=
        (lintegral_add_compl _ measurableSet_closedBall).symm
      have htail_a : (∫⁻ u in (closedBall (0 : E) M₁)ᶜ,
          ENNReal.ofReal (ρ (‖u - a‖ ^ 2)) ∂P₀) ≤ ENNReal.ofReal (3 * ε) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_a.integrableOn
          (ae_of_all _ fun _ ↦ hρ_nn _ (sq_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbound : ∀ u : E, ρ (‖u - a‖ ^ 2) ≤ 2 * ρ (‖u‖ ^ 2) + 2 * ρ (A ^ 2) := fun u ↦ by
          have hsq : ‖u - a‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
            have h1 : ‖u - a‖ ^ 2 ≤ (‖u‖ + ‖a‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u a) 2
            nlinarith [sq_nonneg (‖u‖ - ‖a‖)]
          calc ρ (‖u - a‖ ^ 2)
              ≤ ρ (2 * ‖u‖ ^ 2 + 2 * ‖a‖ ^ 2) := hρ_mono (sq_nonneg _)
                  (add_nonneg (mul_nonneg two_pos.le (sq_nonneg _))
                    (mul_nonneg two_pos.le (sq_nonneg _))) hsq
            _ ≤ ρ (2 * ‖u‖ ^ 2) + ρ (2 * ‖a‖ ^ 2) := concave_le_add_of_nonneg hρ0 hρ_conc
                (mul_nonneg two_pos.le (sq_nonneg _)) (mul_nonneg two_pos.le (sq_nonneg _))
            _ ≤ 2 * ρ (‖u‖ ^ 2) + 2 * ρ (‖a‖ ^ 2) := add_le_add
                (concave_two_mul_le hρ0 hρ_conc (sq_nonneg _))
                (concave_two_mul_le hρ0 hρ_conc (sq_nonneg _))
            _ ≤ 2 * ρ (‖u‖ ^ 2) + 2 * ρ (A ^ 2) := by
                gcongr; exact hρ_mono (sq_nonneg _) (sq_nonneg _)
                  (pow_le_pow_left₀ (norm_nonneg _) ha.le 2)
        calc ∫ u in (closedBall (0 : E) M₁)ᶜ, ρ (‖u - a‖ ^ 2) ∂P₀
            ≤ ∫ u in (closedBall (0 : E) M₁)ᶜ, (2 * ρ (‖u‖ ^ 2) + 2 * ρ (A ^ 2)) ∂P₀ :=
              setIntegral_mono hint_a.integrableOn
                ((hint.const_mul 2).add (integrable_const _)).integrableOn hbound
          _ = 2 * (∫ u in (closedBall (0 : E) M₁)ᶜ, ρ (‖u‖ ^ 2) ∂P₀) +
                2 * ρ (A ^ 2) * P₀.real (closedBall (0 : E) M₁)ᶜ := by
              rw [integral_add (hint.const_mul 2).integrableOn (integrable_const _).integrableOn,
                integral_const_mul, setIntegral_const, smul_eq_mul]; ring
          _ ≤ 3 * ε := by linarith [htail_le, hcompl_le]
      calc ENNReal.ofReal (min (c - 3 * ε) ((c - ε) * (1 - ε)))
          ≤ ENNReal.ofReal (c - 3 * ε) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ ≤ ∫⁻ u in closedBall (0 : E) M₁, ENNReal.ofReal (ρ (‖u - a‖ ^ 2)) ∂P₀ := by
            rw [ENNReal.ofReal_sub _ (by linarith), tsub_le_iff_right]
            exact hfull.trans (hsplit ▸ add_le_add le_rfl htail_a)

/-- **Kiefer (1957) minimaxity theorem for `(0, ∞)`-unimodal spherical densities**: if
`X ~ f(‖x - θ‖²)` has non-increasing `f` on `(0, ∞)` (`AntitoneOn f (Set.Ioi 0)`), and `ρ` is
nondecreasing and nonnegative on `[0, ∞)` with `ρ 0 = 0` and finite centered risk, then
`δ₀(X) = X` is minimax under `ENNReal.ofReal (ρ (‖d - θ‖ ^ 2))` across all Markov kernels. -/
theorem isMinimaxEstimator_id_unbalanced_of_antitoneOn_Ioi {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ioi 0))
    (_hρ0 : ρ 0 = 0) (hρ_nn : ∀ t ≥ 0, 0 ≤ ρ t) (hρ_mono : MonotoneOn ρ (Set.Ici 0))
    (hint : Integrable (fun x : E ↦ ρ (‖x‖ ^ 2)) (sphericalLocationMeasure f (0 : E))) :
    IsMinimaxEstimator (fun θ d : E ↦ ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)))
      (sphericalLocationKernel f hf) (Kernel.deterministic id measurable_id) := by
  let P₀ : Measure E := sphericalLocationMeasure f (0 : E)
  have : IsProbabilityMeasure P₀ := hf.isProbabilityMeasure_zero
  let c : ℝ := ∫ x : E, ρ (‖x‖ ^ 2) ∂P₀
  refine isMinimaxEstimator_id_unbalanced_of_ball_lb hf hρ_nn hρ_mono hint fun η hη ↦ ?_
  rcases le_or_gt η 0 with _ | hη_pos
  · exact ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, 0, by linarith, fun _ ↦ by simp⟩
  have hc_pos : 0 < c := hη_pos.trans hη
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < c ∧ η ≤ (1 - ε) * (c - ε) := by
    have ht : Tendsto (fun ε : ℝ ↦ (1 - ε) * (c - ε)) (𝓝 (0 : ℝ)) (𝓝 c) := by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ (1 - ε) * (c - ε)).tendsto 0)
    have h_ev := (ht.eventually (Ioi_mem_nhds hη)).and
      ((eventually_lt_nhds zero_lt_one).and (eventually_lt_nhds hc_pos))
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhds_basis_Ioo_pos (0 : ℝ)).mem_iff.mp h_ev
    have hmem := hδ (show δ / 2 ∈ Ioo (0 - δ) (0 + δ) from ⟨by linarith, by linarith⟩)
    exact ⟨δ / 2, half_pos hδ_pos, hmem.2.1, hmem.2.2, hmem.1.le⟩
  obtain ⟨ε, hε_pos, hε_lt1, hε_ltc, hη_le⟩ := hε_ex
  have hM₁_ex : ∃ M₁ : ℝ, 0 < M₁ ∧
      (∫ x in (closedBall (0 : E) M₁)ᶜ, ρ (‖x‖ ^ 2) ∂P₀) ≤ ε ∧
      0 < P₀.real (closedBall (0 : E) M₁) := by
    obtain ⟨m1, hm1⟩ := eventually_atTop.mp ((tendsto_setIntegral_compl_closedBall hf hρ_nn
      hρ_mono hint).eventually (Iic_mem_nhds hε_pos))
    obtain ⟨m2, hm2⟩ :=
      eventually_atTop.mp ((tendsto_sphericalLocationMeasure_closedBall hf).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1)))
    let m := max 1 (max m1 m2)
    refine ⟨(m : ℝ), Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
      hm1 m (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
    have hm_ball : (1 / 2 : ℝ≥0∞) ≤ P₀ (closedBall (0 : E) (m : ℝ)) :=
      hm2 m (le_trans (le_max_right _ _) (le_max_right _ _))
    have hhalf : (1 / 2 : ℝ) ≤ P₀.real (closedBall (0 : E) (m : ℝ)) := by
      rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P₀ _)]
      simpa [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one] using hm_ball
    linarith
  obtain ⟨M₁, hM₁_pos, htail_le, hpM_pos⟩ := hM₁_ex
  let pM : ℝ := P₀.real (closedBall (0 : E) M₁)
  let fM : ℝ → ℝ := fun t ↦ if t ≤ M₁ ^ 2 then f t / pM else 0
  have hpM_ofReal : ENNReal.ofReal pM = P₀ (closedBall (0 : E) M₁) :=
    ENNReal.ofReal_toReal (measure_ne_top P₀ _)
  have hpM_ne0 : ENNReal.ofReal pM ≠ 0 := (ENNReal.ofReal_pos.mpr hpM_pos).ne'
  have hpM_ne_top : ENNReal.ofReal pM ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfu : Measurable (fun y : E ↦ ENNReal.ofReal (f (‖y‖ ^ 2))) :=
    (hf.measurable.comp (measurable_norm.pow_const 2)).ennreal_ofReal
  have hfM_eq : ∀ x : E, ENNReal.ofReal (fM (‖x‖ ^ 2)) =
      (closedBall (0 : E) M₁).indicator
        (fun y ↦ ENNReal.ofReal (f (‖y‖ ^ 2)) * (ENNReal.ofReal pM)⁻¹) x := fun x ↦ by
    have hle_iff : ‖x‖ ^ 2 ≤ M₁ ^ 2 ↔ x ∈ closedBall (0 : E) M₁ := by
      rw [mem_closedBall_zero_iff, sq_le_sq₀ (norm_nonneg x) hM₁_pos.le]
    by_cases hx : x ∈ closedBall (0 : E) M₁
    · rw [Set.indicator_of_mem hx, show fM (‖x‖ ^ 2) = f (‖x‖ ^ 2) * pM⁻¹ from
        ite_eq_left_iff.mpr fun h ↦ absurd (hle_iff.mpr hx) h,
        ENNReal.ofReal_mul (hf.nonneg _ (sq_nonneg _)), ENNReal.ofReal_inv_of_pos hpM_pos]
    · rw [Set.indicator_of_notMem hx, show fM (‖x‖ ^ 2) = 0 from
        ite_eq_right_iff.mpr fun h ↦ absurd (hle_iff.mp h) hx, ENNReal.ofReal_zero]
  have hfM : IsSphericalLocationDensity fM E := by
    refine ⟨(hf.measurable.div_const pM).ite measurableSet_Iic measurable_const, fun t ht ↦ ?_,
      ⟨?_⟩⟩
    · dsimp only [fM]; split_ifs
      · exact div_nonneg (hf.nonneg t ht) hpM_pos.le
      · exact le_rfl
    · rw [sphericalLocationMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      have hP₀_ball_eq : ∫⁻ y in closedBall (0 : E) M₁, ENNReal.ofReal (f (‖y‖ ^ 2)) ∂volume =
          P₀ (closedBall (0 : E) M₁) := by
        dsimp [P₀]; rw [sphericalLocationMeasure_def, withDensity_apply _ measurableSet_closedBall]
        exact setLIntegral_congr_fun measurableSet_closedBall fun y _ ↦ by simp
      rw [show (fun x : E ↦ ENNReal.ofReal (fM (‖x - 0‖ ^ 2))) = (closedBall (0 : E) M₁).indicator
          (fun y ↦ ENNReal.ofReal (f (‖y‖ ^ 2)) * (ENNReal.ofReal pM)⁻¹) from
          funext fun x ↦ by simp only [sub_zero]; exact hfM_eq x,
        lintegral_indicator measurableSet_closedBall, lintegral_mul_const _ hfu,
        hP₀_ball_eq, ← hpM_ofReal, ENNReal.mul_inv_cancel hpM_ne0 hpM_ne_top]
  have hfM_anti : AntitoneOn fM (Set.Ioi 0) := fun t₁ ht₁ t₂ ht₂ hle ↦ by
    dsimp only [fM]
    by_cases h2 : t₂ ≤ M₁ ^ 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hle.trans h2) h,
      ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      exact div_le_div_of_nonneg_right (hf_anti ht₁ ht₂ hle) hpM_pos.le
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      split_ifs
      · exact div_nonneg (hf.nonneg t₁ ht₁.le) hpM_pos.le
      · exact le_rfl
  have hlint_fM : ∀ b : E,
      (∫⁻ u : E, ENNReal.ofReal (ρ (‖u - b‖ ^ 2)) ∂sphericalLocationMeasure fM (0 : E)) =
        (ENNReal.ofReal pM)⁻¹ * ∫⁻ u in closedBall (0 : E) M₁,
          ENNReal.ofReal (ρ (‖u - b‖ ^ 2)) * ENNReal.ofReal (f (‖u‖ ^ 2)) ∂volume := fun b ↦ by
    have hfMm : Measurable (fun u : E ↦ ENNReal.ofReal (fM (‖u‖ ^ 2))) :=
      (hfM.measurable.comp (measurable_norm.pow_const 2)).ennreal_ofReal
    have hm_b : Measurable (fun u : E ↦ ENNReal.ofReal (ρ (‖u - b‖ ^ 2))) :=
      (measurable_comp_sq_norm_sub_of_monotoneOn hρ_mono b).ennreal_ofReal
    rw [show sphericalLocationMeasure fM (0 : E) =
        volume.withDensity (fun u : E ↦ ENNReal.ofReal (fM (‖u‖ ^ 2))) from by
        rw [sphericalLocationMeasure_def]; congr 1; ext u; simp,
      lintegral_withDensity_eq_lintegral_mul₀' hfMm.aemeasurable hm_b.aemeasurable]
    calc ∫⁻ u : E, (ENNReal.ofReal (fM (‖u‖ ^ 2)) * ENNReal.ofReal (ρ (‖u - b‖ ^ 2))) ∂volume
        = ∫⁻ u : E, (closedBall (0 : E) M₁).indicator (fun u ↦ (ENNReal.ofReal pM)⁻¹ *
            (ENNReal.ofReal (ρ (‖u - b‖ ^ 2)) * ENNReal.ofReal (f (‖u‖ ^ 2)))) u ∂volume := by
          refine lintegral_congr fun u ↦ ?_
          rw [hfM_eq u]
          by_cases hu : u ∈ closedBall (0 : E) M₁
          · simp only [Set.indicator_of_mem hu]; ring
          · simp only [Set.indicator_of_notMem hu, zero_mul]
      _ = (ENNReal.ofReal pM)⁻¹ * ∫⁻ u in closedBall (0 : E) M₁,
            ENNReal.ofReal (ρ (‖u - b‖ ^ 2)) * ENNReal.ofReal (f (‖u‖ ^ 2)) ∂volume := by
          have hbf : Measurable (fun u : E ↦
              ENNReal.ofReal (ρ (‖u - b‖ ^ 2)) * ENNReal.ofReal (f (‖u‖ ^ 2))) := hm_b.mul hfu
          rw [lintegral_indicator measurableSet_closedBall, lintegral_const_mul _ hbf]
  have hfull0 : ENNReal.ofReal c = ∫⁻ u : E, ENNReal.ofReal (ρ (‖u‖ ^ 2)) ∂P₀ :=
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ hρ_nn _ (sq_nonneg _))
  have htail0 : (∫⁻ u in (closedBall (0 : E) M₁)ᶜ, ENNReal.ofReal (ρ (‖u‖ ^ 2)) ∂P₀) ≤
      ENNReal.ofReal ε := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun _ ↦ hρ_nn _ (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal htail_le
  have hball0_lb : ENNReal.ofReal (c - ε) ≤
      ∫⁻ u in closedBall (0 : E) M₁, ENNReal.ofReal (ρ (‖u‖ ^ 2)) ∂P₀ := by
    have hsum : ENNReal.ofReal (c - ε) + ENNReal.ofReal ε = ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε_ltc.le) hε_pos.le, sub_add_cancel]
    have hle_sum : ENNReal.ofReal (c - ε) + ENNReal.ofReal ε ≤
        (∫⁻ u in closedBall (0 : E) M₁, ENNReal.ofReal (ρ (‖u‖ ^ 2)) ∂P₀) + ENNReal.ofReal ε := by
      rw [hsum, hfull0, ← lintegral_add_compl _ measurableSet_closedBall]
      exact add_le_add le_rfl htail0
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle_sum
  refine ⟨M₁, hM₁_pos, ε, ⟨hε_pos, hε_lt1⟩, c - ε, hη_le, fun a ↦ ?_⟩
  have hle := lintegral_comp_norm_sq_sphericalLocationMeasure_le_sub_of_antitoneOn_Ioi
    hfM hfM_anti hρ_nn hρ_mono a
  have h0_eq : (∫⁻ x : E, ENNReal.ofReal (ρ (‖x‖ ^ 2)) ∂sphericalLocationMeasure fM (0 : E)) =
      ∫⁻ x : E, ENNReal.ofReal (ρ (‖x - (0 : E)‖ ^ 2)) ∂sphericalLocationMeasure fM (0 : E) :=
    lintegral_congr fun x ↦ by simp
  rw [h0_eq, hlint_fM 0, hlint_fM a] at hle
  have hle' := mul_le_mul_of_nonneg_left hle (bot_le : 0 ≤ ENNReal.ofReal pM)
  rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hpM_ne0 hpM_ne_top, one_mul, one_mul] at hle'
  have hP₀_ball : ∫⁻ u in closedBall (0 : E) M₁,
      ENNReal.ofReal (ρ (‖u - (0 : E)‖ ^ 2)) * ENNReal.ofReal (f (‖u‖ ^ 2)) ∂volume =
      ∫⁻ u in closedBall (0 : E) M₁, ENNReal.ofReal (ρ (‖u‖ ^ 2)) ∂P₀ := by
    simpa only [sub_zero] using setLIntegral_mul_f_eq_setLIntegral hf hρ_mono M₁ 0
  rw [hP₀_ball] at hle'
  exact hball0_lb.trans hle'

/-- **Kiefer (1957) minimaxity theorem for unimodal spherical densities**: if `X ~ f(‖x - θ‖²)`
has non-increasing `f` (`AntitoneOn f (Set.Ici 0)`), and `ρ` is nondecreasing and nonnegative on
`[0, ∞)` with `ρ 0 = 0` and finite centered risk, then `δ₀(X) = X` is minimax under
`ENNReal.ofReal (ρ (‖d - θ‖ ^ 2))` across all Markov kernels. -/
theorem isMinimaxEstimator_id_unbalanced_of_antitone {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ici 0))
    (hρ0 : ρ 0 = 0) (hρ_nn : ∀ t ≥ 0, 0 ≤ ρ t) (hρ_mono : MonotoneOn ρ (Set.Ici 0))
    (hint : Integrable (fun x : E ↦ ρ (‖x‖ ^ 2)) (sphericalLocationMeasure f (0 : E))) :
    IsMinimaxEstimator (fun θ d : E ↦ ENNReal.ofReal (ρ (‖d - θ‖ ^ 2)))
      (sphericalLocationKernel f hf) (Kernel.deterministic id measurable_id) :=
  isMinimaxEstimator_id_unbalanced_of_antitoneOn_Ioi hf (hf_anti.mono Set.Ioi_subset_Ici_self)
    hρ0 hρ_nn hρ_mono hint

/-- **Deterministic balanced-loss minimaxity of `δ₀(X) = X` (`(0, ∞)` unimodality)**: for a
spherical location density `AntitoneOn f (Set.Ioi 0)` and additive loss `ρ` satisfying **C1** with
finite centered risk, `id` is minimax among `AdditiveBalancedIntegrable` estimators under
`additiveBalancedRisk`. -/
theorem isMinimaxDetEstimator_id_additiveBalanced_of_antitoneOn_Ioi {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hf_anti : AntitoneOn f (Set.Ioi 0)) (hρ : IsAdditiveLossFn ρ)
    (hint : Integrable (fun x : E ↦ ρ (‖x‖ ^ 2)) (sphericalLocationMeasure f (0 : E))) :
    IsMinimaxDetEstimator (additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f))
      (AdditiveBalancedIntegrable ω ρ id id (sphericalLocationMeasure (E := E) f)) id := by
  have hmin := isMinimaxEstimator_id_unbalanced_of_antitoneOn_Ioi hf hf_anti hρ.zero
    (fun _ ht ↦ hρ.nonneg ht) hρ.monotoneOn hint
  let ρm : ℝ → ℝ := fun t ↦ if 0 ≤ t then ρ t else ρ 0
  have hint_all : ∀ θ : E, Integrable (fun x : E ↦ ρ (‖id x - θ‖ ^ 2))
      (sphericalLocationMeasure f θ) := fun θ ↦ by
    rw [show (fun x : E ↦ ρ (‖id x - θ‖ ^ 2)) = fun x : E ↦ ρm (‖id x - θ‖ ^ 2) from
        funext fun x ↦ by simp [ρm],
      ← sphericalLocationMeasure_map_add f θ]
    refine (integrable_map_measure
      (hρ.measurable.comp
        (by fun_prop : Measurable fun x : E ↦ ‖id x - θ‖ ^ 2)).aestronglyMeasurable
      (measurable_add_const θ).aemeasurable).mpr ?_
    simpa only [Function.comp_def, ρm, id_eq, add_sub_cancel_right, sq_nonneg, ite_true] using hint
  have hbdd :
      BddAbove (Set.range (unbalancedRisk ρ id (sphericalLocationMeasure (E := E) f) id)) := by
    refine ⟨∫ x : E, ρ (‖x‖ ^ 2) ∂sphericalLocationMeasure f (0 : E),
      Set.forall_mem_range.mpr fun θ ↦ ?_⟩
    rw [unbalancedRisk_def, integral_sphericalLocationMeasure_eq_integral_zero]
    simp only [id_eq, add_sub_cancel_right, le_rfl]
  exact isMinimax_additiveBalanced_of_unbalanced hω hρ.measurable hρ.zero
    (fun _ ht ↦ hρ.nonneg ht) measurable_id (sphericalLocationKernel f hf) hmin hint_all hbdd

/-- **Deterministic balanced-loss minimaxity of `δ₀(X) = X`**: for a unimodal spherical location
density `AntitoneOn f (Set.Ici 0)` and additive loss `ρ` satisfying **C1** with finite centered
risk, `id` is minimax among `AdditiveBalancedIntegrable` estimators under `additiveBalancedRisk`. -/
theorem isMinimaxDetEstimator_id_additiveBalanced_of_antitone {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hf_anti : AntitoneOn f (Set.Ici 0)) (hρ : IsAdditiveLossFn ρ)
    (hint : Integrable (fun x : E ↦ ρ (‖x‖ ^ 2)) (sphericalLocationMeasure f (0 : E))) :
    IsMinimaxDetEstimator (additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f))
      (AdditiveBalancedIntegrable ω ρ id id (sphericalLocationMeasure (E := E) f)) id :=
  isMinimaxDetEstimator_id_additiveBalanced_of_antitoneOn_Ioi hω hf
    (hf_anti.mono Set.Ioi_subset_Ici_self) hρ hint

/-- **Minimaxity transfer to dominating shrinkage estimators (`(0, ∞)` unimodality)**: any
`AdditiveBalancedIntegrable` estimator weakly dominating `id` under `additiveBalancedRisk` in a
`(0, ∞)`-unimodal spherical location model is minimax (`IsMinimaxDetEstimator`). -/
theorem isMinimaxDetEstimator_additiveBalanced_of_weaklyDominates_id_of_antitoneOn_Ioi {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hf_anti : AntitoneOn f (Set.Ioi 0)) (hρ : IsAdditiveLossFn ρ)
    (hint : Integrable (fun x : E ↦ ρ (‖x‖ ^ 2)) (sphericalLocationMeasure f (0 : E)))
    {δ : E → E}
    (hδ : δ ∈ AdditiveBalancedIntegrable ω ρ id id (sphericalLocationMeasure (E := E) f))
    (hdom : WeaklyDominatesUnder
      (additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f)) δ id) :
    IsMinimaxDetEstimator (additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f))
      (AdditiveBalancedIntegrable ω ρ id id (sphericalLocationMeasure (E := E) f)) δ :=
  isMinimaxDetEstimator_of_weaklyDominates hδ hdom
    (isMinimaxDetEstimator_id_additiveBalanced_of_antitoneOn_Ioi hω hf hf_anti hρ hint)

/-- **Minimaxity transfer to dominating shrinkage estimators**: any `AdditiveBalancedIntegrable`
estimator weakly dominating `id` under `additiveBalancedRisk` in a unimodal spherical location
model is minimax (`IsMinimaxDetEstimator`). -/
theorem isMinimaxDetEstimator_additiveBalanced_of_weaklyDominates_id_of_antitone {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hf_anti : AntitoneOn f (Set.Ici 0)) (hρ : IsAdditiveLossFn ρ)
    (hint : Integrable (fun x : E ↦ ρ (‖x‖ ^ 2)) (sphericalLocationMeasure f (0 : E)))
    {δ : E → E}
    (hδ : δ ∈ AdditiveBalancedIntegrable ω ρ id id (sphericalLocationMeasure (E := E) f))
    (hdom : WeaklyDominatesUnder
      (additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f)) δ id) :
    IsMinimaxDetEstimator (additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f))
      (AdditiveBalancedIntegrable ω ρ id id (sphericalLocationMeasure (E := E) f)) δ :=
  isMinimaxDetEstimator_additiveBalanced_of_weaklyDominates_id_of_antitoneOn_Ioi hω hf
    (hf_anti.mono Set.Ioi_subset_Ici_self) hρ hint hδ hdom

end KieferMinimaxity

/-! ### Counterexample to Kiefer Minimaxity Without Unimodality (`manuscrit.tex` line 133) -/

section ShellCounterexample

/-- Radial density profile of the uniform distribution on the spherical shell
$\{x \in \mathbb{R}^d : r_1 < \|x\| < r_2\}$ (`0 ≤ r₁ < r₂`), constant on `(r₁ ^ 2, r₂ ^ 2)`
with value $\Gamma(d/2 + 1) / ((r_2^d - r_1^d) \pi^{d/2})$ and `0` elsewhere. -/
def shellSphericalDensity (d : ℕ) (r₁ r₂ t : ℝ) : ℝ :=
  if r₁ ^ 2 < t ∧ t < r₂ ^ 2 then
    Real.Gamma ((d : ℝ) / 2 + 1) / ((r₂ ^ d - r₁ ^ d) * Real.pi ^ ((d : ℝ) / 2))
  else 0

/-- Definitional unfolding of `Papers.arxiv_2102_13083.shellSphericalDensity`. -/
lemma shellSphericalDensity_def (d : ℕ) (r₁ r₂ t : ℝ) :
    shellSphericalDensity d r₁ r₂ t =
      if r₁ ^ 2 < t ∧ t < r₂ ^ 2 then
        Real.Gamma ((d : ℝ) / 2 + 1) / ((r₂ ^ d - r₁ ^ d) * Real.pi ^ ((d : ℝ) / 2))
      else 0 := rfl

private lemma shellSphericalDensity_four_eq (t : ℝ) :
    shellSphericalDensity 4 10 11 t =
      if 100 < t ∧ t < 121 then 2 / (4641 * Real.pi ^ 2) else 0 := by
  rw [shellSphericalDensity_def,
    show (((4 : ℕ) : ℝ) / 2 + 1 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial 2,
    show (((4 : ℕ) : ℝ) / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

private lemma volume_ball_fin_four (x : EuclideanSpace ℝ (Fin 4)) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 4))) (ball x r) =
      ENNReal.ofReal (r ^ 4 * (Real.pi ^ 2 / 2)) := by
  rw [InnerProductSpace.volume_ball x r, finrank_euclideanSpace_fin,
    show (((4 : ℕ) : ℝ) / 2 + 1 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial 2,
    show √Real.pi ^ 4 = Real.pi ^ 2 by
      calc √Real.pi ^ 4 = (√Real.pi ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le],
    ← ENNReal.ofReal_pow hr 4, ← ENNReal.ofReal_mul (pow_nonneg hr 4)]
  norm_num

private lemma volume_closedBall_fin_four (x : EuclideanSpace ℝ (Fin 4)) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 4))) (closedBall x r) =
      ENNReal.ofReal (r ^ 4 * (Real.pi ^ 2 / 2)) := by
  rw [InnerProductSpace.volume_closedBall x r, finrank_euclideanSpace_fin,
    show (((4 : ℕ) : ℝ) / 2 + 1 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial 2,
    show √Real.pi ^ 4 = Real.pi ^ 2 by
      calc √Real.pi ^ 4 = (√Real.pi ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le],
    ← ENNReal.ofReal_pow hr 4, ← ENNReal.ofReal_mul (pow_nonneg hr 4)]
  norm_num

private lemma mem_shell_four_iff (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 11 \ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 10 ↔
      100 < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 < 121 := by
  simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
  have h10 : 10 < ‖x‖ ↔ 100 < ‖x‖ ^ 2 := by
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg x)]; norm_num
  have h11 : ‖x‖ < 11 ↔ ‖x‖ ^ 2 < 121 := by
    rw [← sq_lt_sq₀ (norm_nonneg x) (by norm_num)]; norm_num
  rw [← h10, ← h11, and_comm]

private lemma sphericalLocationMeasure_shell_four_apply
    {A : Set (EuclideanSpace ℝ (Fin 4))} (hA : MeasurableSet A) :
    sphericalLocationMeasure (shellSphericalDensity 4 10 11) 0 A =
      ENNReal.ofReal (2 / (4641 * Real.pi ^ 2)) *
        volume (A ∩ (ball (0 : EuclideanSpace ℝ (Fin 4)) 11 \
          closedBall (0 : EuclideanSpace ℝ (Fin 4)) 10)) := by
  let S : Set (EuclideanSpace ℝ (Fin 4)) :=
    ball (0 : EuclideanSpace ℝ (Fin 4)) 11 \ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 10
  have hS : MeasurableSet S := measurableSet_ball.diff measurableSet_closedBall
  rw [sphericalLocationMeasure_def, withDensity_apply _ hA, ← lintegral_indicator hA]
  have heq : A.indicator (fun x : EuclideanSpace ℝ (Fin 4) ↦
        ENNReal.ofReal (shellSphericalDensity 4 10 11 (‖x - 0‖ ^ 2))) =
      (A ∩ S).indicator (fun _ ↦ ENNReal.ofReal (2 / (4641 * Real.pi ^ 2))) := by
    ext x
    simp only [sub_zero, shellSphericalDensity_four_eq]
    by_cases hx : x ∈ A ∩ S
    · rw [Set.indicator_of_mem hx.1, Set.indicator_of_mem hx,
        ite_eq_left_iff.mpr fun h ↦ absurd ((mem_shell_four_iff x).mp hx.2) h]
    · rw [Set.indicator_of_notMem hx]
      by_cases hxA : x ∈ A
      · have hxS : x ∉ S := fun h ↦ hx ⟨hxA, h⟩
        rw [Set.indicator_of_mem hxA,
          ite_eq_right_iff.mpr fun h ↦ absurd ((mem_shell_four_iff x).mpr h) hxS,
          ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem hxA]
  rw [heq, lintegral_indicator (hA.inter hS), setLIntegral_const]

/-- The spherical-shell density `shellSphericalDensity 4 10 11` defines a valid spherical location
probability density on `EuclideanSpace ℝ (Fin 4)`. -/
theorem isSphericalLocationDensity_shellSphericalDensity_four :
    IsSphericalLocationDensity (shellSphericalDensity 4 10 11) (EuclideanSpace ℝ (Fin 4)) := by
  refine ⟨?_, ?_, ⟨?_⟩⟩
  · rw [show shellSphericalDensity 4 10 11 =
        fun t ↦ if 100 < t ∧ t < 121 then 2 / (4641 * Real.pi ^ 2) else 0 from
      funext shellSphericalDensity_four_eq]
    exact Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio)
      measurable_const measurable_const
  · intro t _
    rw [shellSphericalDensity_four_eq]
    split_ifs <;> positivity
  · let S : Set (EuclideanSpace ℝ (Fin 4)) :=
      ball (0 : EuclideanSpace ℝ (Fin 4)) 11 \ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 10
    have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 10 ⊆
        ball (0 : EuclideanSpace ℝ (Fin 4)) 11 := closedBall_subset_ball (by norm_num)
    have hfin : (volume : Measure (EuclideanSpace ℝ (Fin 4)))
        (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 10) ≠ ⊤ := by
      rw [volume_closedBall_fin_four 0 (by norm_num)]
      exact ENNReal.ofReal_ne_top
    have hvol_S : (volume : Measure (EuclideanSpace ℝ (Fin 4))) S =
        ENNReal.ofReal (4641 * Real.pi ^ 2 / 2) := by
      rw [measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet hfin,
        volume_ball_fin_four 0 (by norm_num), volume_closedBall_fin_four 0 (by norm_num),
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; ring
    rw [sphericalLocationMeasure_shell_four_apply MeasurableSet.univ, Set.univ_inter, hvol_S,
      ← ENNReal.ofReal_mul (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [show (2 / (4641 * Real.pi ^ 2)) * (4641 * Real.pi ^ 2 / 2) = 1 by field_simp,
      ENNReal.ofReal_one]

/-- The loss profile $\rho(t) = 1 - e^{-t}$ satisfies Condition **C1** (`IsAdditiveLossFn`). -/
theorem isAdditiveLossFn_one_sub_exp_one :
    IsAdditiveLossFn (fun t : ℝ ↦ 1 - Real.exp (-t)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t := h1.exp
    exact ((hasDerivAt_const t (1 : ℝ)).sub h2).congr_deriv (by ring)
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ 1 - Real.exp (-t)) := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ici]
      exact fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x _ y _ hxy
      rw [(hderiv x).deriv, (hderiv y).deriv]
      exact Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hhd0 : HasDerivWithinAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-0)) (Set.Ici 0) 0 :=
    (hderiv 0).hasDerivWithinAt
  have hdv : derivWithin (fun x : ℝ ↦ 1 - Real.exp (-x)) (Set.Ici 0) 0 = Real.exp (-0) :=
    hhd0.derivWithin (uniqueDiffWithinAt_Ici 0)
  refine ⟨by simp, hconc, fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt,
    hdv ▸ hhd0, ?_, fun t _ ↦ ?_⟩
  · rw [hdv]; positivity
  · rw [(hderiv t).deriv]; positivity

private lemma integrable_shell_four_shift (a : EuclideanSpace ℝ (Fin 4)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 - Real.exp (-‖x - a‖ ^ 2))
      (sphericalLocationMeasure (shellSphericalDensity 4 10 11) 0) := by
  have : IsProbabilityMeasure
      (sphericalLocationMeasure (shellSphericalDensity 4 10 11) (0 : EuclideanSpace ℝ (Fin 4))) :=
    isSphericalLocationDensity_shellSphericalDensity_four.isProbabilityMeasure_zero
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have h1 : 0 < Real.exp (-‖x - a‖ ^ 2) := Real.exp_pos _
  have h2 : Real.exp (-‖x - a‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  rw [Real.norm_of_nonneg (by linarith)]
  linarith

/-- The estimator `id` has finite risk under
`sphericalLocationMeasure (shellSphericalDensity 4 10 11)` and loss $\rho(t) = 1 - e^{-t}$. -/
theorem integrable_shell_counterexample :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 - Real.exp (-‖x‖ ^ 2))
      (sphericalLocationMeasure (shellSphericalDensity 4 10 11) 0) := by
  simpa only [sub_zero] using integrable_shell_four_shift 0

private lemma ae_mem_shell_four :
    ∀ᵐ x ∂sphericalLocationMeasure (shellSphericalDensity 4 10 11)
        (0 : EuclideanSpace ℝ (Fin 4)),
      100 < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 < 121 := by
  let S : Set (EuclideanSpace ℝ (Fin 4)) :=
    ball (0 : EuclideanSpace ℝ (Fin 4)) 11 \ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 10
  have hS : MeasurableSet S := measurableSet_ball.diff measurableSet_closedBall
  rw [ae_iff]
  have hset : {x : EuclideanSpace ℝ (Fin 4) | ¬ (100 < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 < 121)} = Sᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff]
    exact not_congr (mem_shell_four_iff x).symm
  rw [hset, sphericalLocationMeasure_shell_four_apply hS.compl, Set.compl_inter_self,
    measure_empty, mul_zero]

private lemma shell_four_risk_shift_lt :
    (∫ x : EuclideanSpace ℝ (Fin 4),
        (1 - Real.exp (-‖x - EuclideanSpace.single (0 : Fin 4) (21 / 2 : ℝ)‖ ^ 2))
        ∂sphericalLocationMeasure (shellSphericalDensity 4 10 11) 0) <
      ∫ x : EuclideanSpace ℝ (Fin 4), (1 - Real.exp (-‖x‖ ^ 2))
        ∂sphericalLocationMeasure (shellSphericalDensity 4 10 11) 0 := by
  let E4 := EuclideanSpace ℝ (Fin 4)
  let P₀ : Measure E4 := sphericalLocationMeasure (shellSphericalDensity 4 10 11) 0
  have : IsProbabilityMeasure P₀ :=
    isSphericalLocationDensity_shellSphericalDensity_four.isProbabilityMeasure_zero
  let a : E4 := EuclideanSpace.single (0 : Fin 4) (21 / 2 : ℝ)
  have ha_norm : ‖a‖ = 21 / 2 := by
    rw [PiLp.norm_single]
    norm_num
  have hid_lb : 1 - Real.exp (-100) ≤ ∫ x : E4, (1 - Real.exp (-‖x‖ ^ 2)) ∂P₀ := by
    have h1 : (1 - Real.exp (-100) : ℝ) = ∫ _ : E4, (1 - Real.exp (-100)) ∂P₀ := by
      rw [integral_const, probReal_univ, one_smul]
    rw [h1]
    refine integral_mono_ae (integrable_const _) integrable_shell_counterexample ?_
    filter_upwards [ae_mem_shell_four] with x ⟨hx100, _⟩
    linarith [Real.exp_le_exp.mpr (show -‖x‖ ^ 2 ≤ -100 by linarith)]
  have hball_sub : ball a (1 / 2) ⊆
      ball (0 : E4) 11 \ closedBall (0 : E4) 10 := by
    intro x hx
    have hxa : ‖x - a‖ < 1 / 2 := mem_ball_iff_norm.mp hx
    refine ⟨mem_ball_zero_iff.mpr ?_, fun hle ↦ ?_⟩
    · calc ‖x‖ = ‖(x - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
        _ < 11 := by linarith
    · have hxle : ‖x‖ ≤ 10 := mem_closedBall_zero_iff.mp hle
      have hale : ‖a‖ ≤ ‖a - x‖ + ‖x‖ := by
        simpa [sub_add_cancel] using norm_add_le (a - x) x
      rw [norm_sub_rev] at hale
      linarith
  have hP₀_ball : P₀.real (ball a (1 / 2)) = 1 / 74256 := by
    rw [Measure.real, sphericalLocationMeasure_shell_four_apply measurableSet_ball,
      Set.inter_eq_self_of_subset_left hball_sub, volume_ball_fin_four a (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hval : (2 / (4641 * Real.pi ^ 2)) * ((1 / 2 : ℝ) ^ 4 * (Real.pi ^ 2 / 2)) =
        1 / 74256 := by
      field_simp; ring
    rw [hval, ENNReal.toReal_ofReal (by norm_num)]
  let g : E4 → ℝ := fun x ↦ 1 - (ball a (1 / 2)).indicator (fun _ ↦ Real.exp (-1 / 4)) x
  have hg_int : Integrable g P₀ :=
    (integrable_const (1 : ℝ)).sub
      ((integrable_const (Real.exp (-1 / 4))).indicator measurableSet_ball)
  have hpt : ∀ x : E4, 1 - Real.exp (-‖x - a‖ ^ 2) ≤ g x := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ ball a (1 / 2)
    · rw [Set.indicator_of_mem hx]
      have hx_norm : ‖x - a‖ < 1 / 2 := mem_ball_iff_norm.mp hx
      have hx_sq : ‖x - a‖ ^ 2 < (1 / 2 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hx_norm (norm_nonneg _) two_ne_zero
      linarith [Real.exp_le_exp.mpr (show -1 / 4 ≤ -‖x - a‖ ^ 2 by linarith)]
    · rw [Set.indicator_of_notMem hx, sub_zero]
      linarith [Real.exp_pos (-‖x - a‖ ^ 2)]
  have hg_eq : ∫ x : E4, g x ∂P₀ = 1 - Real.exp (-1 / 4) / 74256 := by
    rw [integral_sub (integrable_const 1)
        ((integrable_const (Real.exp (-1 / 4))).indicator measurableSet_ball),
      integral_const, probReal_univ, one_smul,
      integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, hP₀_ball]
    ring
  have ha_ub : ∫ x : E4, (1 - Real.exp (-‖x - a‖ ^ 2)) ∂P₀ ≤ 1 - Real.exp (-1 / 4) / 74256 :=
    (integral_mono (integrable_shell_four_shift a) hg_int hpt).trans_eq hg_eq
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hexp20 : (74256 : ℝ) < Real.exp 20 := by
    calc (74256 : ℝ) < (2 : ℝ) ^ 20 := by norm_num
      _ < (Real.exp 1) ^ 20 := pow_lt_pow_left₀ hexp1 (by positivity) (by norm_num)
      _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp99 : (74256 : ℝ) < Real.exp (399 / 4) :=
    hexp20.trans (Real.exp_lt_exp.mpr (by norm_num))
  have hmul : 74256 * Real.exp (-100) < Real.exp (-1 / 4) := by
    calc 74256 * Real.exp (-100)
        < Real.exp (399 / 4) * Real.exp (-100) := by gcongr
      _ = Real.exp (-1 / 4) := by rw [← Real.exp_add]; norm_num
  have hdiv : Real.exp (-100) < Real.exp (-1 / 4) / 74256 := by linarith
  linarith

/-- **Section 2.1 Counterexample (Markov-kernel minimaxity, `manuscrit.tex` line 133)**:
without unimodality / best translation equivariance, `δ₀(X) = X` fails to be minimax under
unbalanced loss $\rho(t) = 1 - e^{-t}$ for the four-dimensional uniform spherical-shell density
`shellSphericalDensity 4 10 11`. -/
theorem not_isMinimaxEstimator_id_unbalanced_shell :
    ¬ IsMinimaxEstimator
        (fun θ d : EuclideanSpace ℝ (Fin 4) ↦ ENNReal.ofReal (1 - Real.exp (-‖d - θ‖ ^ 2)))
        (sphericalLocationKernel (shellSphericalDensity 4 10 11)
          isSphericalLocationDensity_shellSphericalDensity_four)
        (Kernel.deterministic id measurable_id) := by
  intro hmin
  let E4 := EuclideanSpace ℝ (Fin 4)
  let f := shellSphericalDensity 4 10 11
  let hf := isSphericalLocationDensity_shellSphericalDensity_four
  let P := sphericalLocationKernel f hf
  let P₀ : Measure E4 := sphericalLocationMeasure f 0
  let ℓu : E4 → E4 → ℝ≥0∞ := fun θ d ↦ ENNReal.ofReal (1 - Real.exp (-‖d - θ‖ ^ 2))
  let a : E4 := EuclideanSpace.single (0 : Fin 4) (21 / 2 : ℝ)
  let δa : E4 → E4 := fun x ↦ x - a
  let κa : Kernel E4 E4 := Kernel.deterministic δa (measurable_id.sub_const a)
  have hℓum : ∀ θ : E4, Measurable (ℓu θ) := fun θ ↦ by fun_prop
  have hnn : ∀ u : E4, 0 ≤ 1 - Real.exp (-‖u‖ ^ 2) := fun u ↦ by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg ‖u‖))]
  have hrisk_id : ∀ θ : E4,
      estimatorRisk ℓu P (Kernel.deterministic id measurable_id) θ =
        ENNReal.ofReal (∫ x : E4, (1 - Real.exp (-‖x‖ ^ 2)) ∂P₀) := fun θ ↦ by
    rw [estimatorRisk_eq_lintegral_lintegral ℓu hℓum]
    simp_rw [Kernel.deterministic_apply, lintegral_dirac' _ (hℓum θ), id_eq]
    rw [sphericalLocationKernel_apply, ← sphericalLocationMeasure_map_add f θ,
      lintegral_map (hℓum θ) (measurable_add_const θ)]
    have hsub : (fun x : E4 ↦ ℓu θ (x + θ)) =
        fun x : E4 ↦ ENNReal.ofReal (1 - Real.exp (-‖x‖ ^ 2)) := by
      ext x; simp [ℓu]
    rw [hsub]
    exact (ofReal_integral_eq_lintegral_ofReal integrable_shell_counterexample
      (ae_of_all _ hnn)).symm
  have hrisk_a : ∀ θ : E4,
      estimatorRisk ℓu P κa θ =
        ENNReal.ofReal (∫ x : E4, (1 - Real.exp (-‖x - a‖ ^ 2)) ∂P₀) := fun θ ↦ by
    rw [estimatorRisk_eq_lintegral_lintegral ℓu hℓum]
    simp_rw [κa, Kernel.deterministic_apply, lintegral_dirac' _ (hℓum θ), δa]
    rw [sphericalLocationKernel_apply, ← sphericalLocationMeasure_map_add f θ,
      lintegral_map (by fun_prop : Measurable fun x : E4 ↦ ℓu θ (x - a))
        (measurable_add_const θ)]
    have hsub : (fun x : E4 ↦ ℓu θ (x + θ - a)) =
        fun x : E4 ↦ ENNReal.ofReal (1 - Real.exp (-‖x - a‖ ^ 2)) := by
      ext x; simp [ℓu, add_sub_right_comm]
    rw [hsub]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_shell_four_shift a)
      (ae_of_all _ fun x ↦ hnn (x - a))).symm
  have hle : (⨆ θ : E4, estimatorRisk ℓu P (Kernel.deterministic id measurable_id) θ) ≤
      ⨆ θ : E4, estimatorRisk ℓu P κa θ := by
    rw [hmin.iSup_estimatorRisk_eq]
    exact minimaxRisk_le_iSup_estimatorRisk ℓu P κa
  simp_rw [hrisk_id, hrisk_a, ciSup_const] at hle
  have hle_real : (∫ x : E4, (1 - Real.exp (-‖x‖ ^ 2)) ∂P₀) ≤
      ∫ x : E4, (1 - Real.exp (-‖x - a‖ ^ 2)) ∂P₀ :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ hnn (x - a))).mp hle
  exact shell_four_risk_shift_lt.not_ge hle_real

/-- **Section 2.1 Counterexample (deterministic minimaxity, `manuscrit.tex` line 133)**:
without unimodality / best translation equivariance, `id` fails to be minimax in
`UnbalancedIntegrable` under $\rho(t) = 1 - e^{-t}$ for `shellSphericalDensity 4 10 11`. -/
theorem not_isMinimaxDetEstimator_id_unbalanced_shell :
    ¬ IsMinimaxDetEstimator
        (unbalancedRisk (fun t : ℝ ↦ 1 - Real.exp (-t)) id
          (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 4))
            (shellSphericalDensity 4 10 11)))
        (UnbalancedIntegrable (fun t : ℝ ↦ 1 - Real.exp (-t)) id
          (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 4))
            (shellSphericalDensity 4 10 11)))
        id := by
  intro hmin
  let E4 := EuclideanSpace ℝ (Fin 4)
  let f := shellSphericalDensity 4 10 11
  let hf := isSphericalLocationDensity_shellSphericalDensity_four
  let P₀ : Measure E4 := sphericalLocationMeasure f 0
  let ρ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  let R := unbalancedRisk ρ id (sphericalLocationMeasure (E := E4) f)
  let 𝒜 := UnbalancedIntegrable ρ id (sphericalLocationMeasure (E := E4) f)
  let a : E4 := EuclideanSpace.single (0 : Fin 4) (21 / 2 : ℝ)
  let δa : E4 → E4 := fun x ↦ x - a
  have hrisk_id : ∀ θ : E4, R id θ = ∫ x : E4, (1 - Real.exp (-‖x‖ ^ 2)) ∂P₀ := fun θ ↦ by
    dsimp only [R]
    rw [unbalancedRisk_def, integral_sphericalLocationMeasure_eq_integral_zero]
    simp [ρ, P₀]
  have hrisk_a : ∀ θ : E4, R δa θ = ∫ x : E4, (1 - Real.exp (-‖x - a‖ ^ 2)) ∂P₀ := fun θ ↦ by
    dsimp only [R]
    rw [unbalancedRisk_def, integral_sphericalLocationMeasure_eq_integral_zero]
    simp [ρ, δa, P₀, add_sub_right_comm]
  have hδa_mem : δa ∈ 𝒜 := by
    refine ⟨measurable_id.sub_const a, fun θ ↦ ?_⟩
    have : IsProbabilityMeasure (sphericalLocationMeasure f θ) :=
      isProbabilityMeasure_sphericalLocationMeasure hf θ
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    have h1 : 0 < Real.exp (-‖δa x - id θ‖ ^ 2) := Real.exp_pos _
    have h2 : Real.exp (-‖δa x - id θ‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    rw [Real.norm_of_nonneg (by linarith)]
    linarith
  have hbdd_a : BddAbove (Set.range (R δa)) := by
    refine ⟨∫ x : E4, (1 - Real.exp (-‖x - a‖ ^ 2)) ∂P₀, ?_⟩
    refine Set.forall_mem_range.mpr fun θ ↦ ?_
    rw [hrisk_a θ]
  have hle : (⨆ θ : E4, R id θ) ≤ ⨆ θ : E4, R δa θ := hmin.2.2 δa hδa_mem hbdd_a
  simp_rw [hrisk_id, hrisk_a, ciSup_const] at hle
  exact shell_four_risk_shift_lt.not_ge hle

end ShellCounterexample

end Papers.arxiv_2102_13083
