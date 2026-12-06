module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Lanconelli, Ramiro Scorolli, "A
   small time approximation for the solution to the Zakai Equation", arXiv:2105.12416,
   https://arxiv.org/abs/2105.12416, DOI: https://doi.org/10.1007/s11118-021-09950-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12416.ConditionalProjection

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts

/-!
# Small-Time Kolmogorov PDE Approximation for the Zakai Equation (`Theorem 1.3`)

Proves the main small-time `L^q(ℙ₁)` approximation theorem (Theorem 1.3,
Eq. (1.8), Eq. (1.9)) of Lanconelli and Scorolli (`arXiv:2105.12416v1`) together
with an explicit closed-form degenerate Kolmogorov Cauchy solution and a joint non-degenerate
intended-domain witness in every spatial dimension `d ≥ 1`.

## Main declarations

* `Papers.arxiv_2105_12416.zakai_smallTime_kolmogorov_approx_pointwise`,
  `Papers.arxiv_2105_12416.zakai_smallTime_kolmogorov_approx`,
  `Papers.arxiv_2105_12416.zakai_smallTime_kolmogorov_approx_paperConst_of_le_one`.
* `Papers.arxiv_2105_12416.gaussianTransportKolmogorov`,
  `Papers.arxiv_2105_12416.isKolmogorovCauchySolution_gaussianTransport`,
  `Papers.arxiv_2105_12416.exists_main_theorem_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.12416v1`):
* **Theorem 1.3** (`main.tex:168-189`) and Section 2 (`main.tex:280-396`):
  `zakai_smallTime_kolmogorov_approx_pointwise`, `zakai_smallTime_kolmogorov_approx`,
  `zakai_smallTime_kolmogorov_approx_paperConst_of_le_one`.

## Formalization notes

* `main.tex:384` and Eq. (1.9) (`main.tex:186`): Mao (2008), Ch. 2, Theorem 4.3 carries a
  leading factor `M` under the squared-drift/dispersion condition `IsAdjointGrowthConst b σ M`,
  producing `approxConstant` (`√M * paperApproxConstant`); when `M ≤ 1`, `paperApproxConstant`
  holds directly (`zakai_smallTime_kolmogorov_approx_paperConst_of_le_one`).
-/

public section

namespace Papers.arxiv_2105_12416

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Real Filter Finset TauCeti
  TauCeti.Probability
open scoped Matrix ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Section 2 Proof of Theorem 1.3 (`zakai_smallTime_kolmogorov_approx`) -/

section SmallTimeZakaiApproximation

private lemma continuous_nnreal_tsub_left (T : ℝ≥0) : Continuous (fun s : ℝ≥0 ↦ T - s) := by
  have heq : (fun s : ℝ≥0 ↦ T - s) = fun s : ℝ≥0 ↦ ((T : ℝ) - (s : ℝ)).toNNReal := by
    funext s; ext; by_cases hs : s ≤ T
    · rw [NNReal.coe_sub hs, Real.coe_toNNReal _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs))]
    · have hlt : (T : ℝ) < (s : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_not_ge hs)
      rw [tsub_eq_zero_iff_le.mpr (le_of_not_ge hs), Real.toNNReal_of_nonpos (by linarith)]
  rw [heq]
  exact continuous_real_toNNReal.comp (continuous_const.sub NNReal.continuous_coe)

private lemma continuous_lp_const_timeMeasure (T : ℝ≥0) :
    Continuous (Lp.const 2 (timeMeasure T) : ℝ → Lp ℝ 2 (timeMeasure T)) := by
  refine (LipschitzWith.of_dist_le' (K := √(T : ℝ)) fun c₁ c₂ ↦ ?_).continuous
  rw [dist_eq_norm, Real.dist_eq]
  refine norm_lp_le_sqrt_time_mul_of_ae_le T _ ?_
  filter_upwards [Lp.coeFn_sub (Lp.const 2 (timeMeasure T) c₁) (Lp.const 2 (timeMeasure T) c₂),
    Lp.coeFn_const 2 (timeMeasure T) c₁, Lp.coeFn_const 2 (timeMeasure T) c₂] with s hsub h₁ h₂
  rw [hsub, Pi.sub_apply, h₁, h₂]; simp only [Function.const_apply]; exact le_rfl

private lemma integral_timeMeasure_eq_interval' (T : ℝ≥0) (g : ℝ → ℝ) :
    ∫ s, g (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..(T : ℝ), g u := by
  have hsub : Ioc (0 : ℝ) T ⊆ Ici (0 : ℝ) := fun _ hu ↦ mem_Ici.mpr hu.1.le
  have hmap : (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub]
  by_cases hint : IntegrableOn g (Ioc (0 : ℝ) T) volume
  · rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hmap,
      integral_map NNReal.continuous_coe.measurable.aemeasurable
        (by rw [hmap]; exact hint.aestronglyMeasurable)]
  · have hnot_dom : ¬ Integrable (fun s : ℝ≥0 ↦ g (s : ℝ)) (timeMeasure T) := fun h ↦ hint
      (by rw [IntegrableOn, ← hmap]
          exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr h)
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_undef hnot_dom,
      integral_undef hint]

private lemma stronglyMeasurable_interval_sde' {κ : Type*} [Fintype κ] {d : ℕ} {Ω₀ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀} {B₀ : κ → ℝ≥0 → Ω₀ → ℝ}
    {P₀ : Measure Ω₀} {hB₀ : ∀ k : κ, IsFilteredPreBrownianReal ℱ₀ (B₀ k) P₀}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) κ ℝ}
    {ξ₀ : Ω₀ → EuclideanSpace ℝ (Fin d)} {ξ : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hξ : IsMultiItoSDESolution ℱ₀ B₀ P₀ hB₀ b σ ξ₀ ξ) (T : ℝ≥0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) :
    StronglyMeasurable (fun ω₀ ↦ ∫ s in (0 : ℝ)..(T : ℝ), φ (ξ s.toNNReal ω₀)) := by
  simp_rw [intervalIntegral.integral_of_le T.coe_nonneg]
  exact (hφ.comp_stronglyMeasurable
    ((hξ.isStronglyPredictable.mono ℱ₀.predictable_le_prod).comp_measurable
      ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst))
    ).integral_prod_right

private lemma sq_avg_intervalIntegral_le {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) :
    ((1 / T) * ∫ r in (0 : ℝ)..T, ψ r) ^ 2 ≤ (1 / T) * ∫ r in (0 : ℝ)..T, (ψ r) ^ 2 := by
  let m : ℝ := (1 / T) * ∫ r in (0 : ℝ)..T, ψ r
  have hnn : 0 ≤ ∫ r in (0 : ℝ)..T, (ψ r - m) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hexp : (fun r : ℝ ↦ (ψ r - m) ^ 2) = fun r ↦ ((ψ r) ^ 2 - 2 * m * ψ r) + m ^ 2 := by
    ext; ring
  have hint1 : IntervalIntegrable ψ volume 0 T := hψ.intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun r ↦ (ψ r) ^ 2) volume 0 T :=
    (hψ.pow 2).intervalIntegrable 0 T
  rw [hexp, intervalIntegral.integral_add (hint2.sub (hint1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hint2 (hint1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hnn
  have hm_def : ∫ r in (0 : ℝ)..T, ψ r = T * m := by dsimp [m]; field_simp [hT.ne']
  rw [hm_def] at hnn
  have hmul : T * m ^ 2 ≤ ∫ r in (0 : ℝ)..T, (ψ r) ^ 2 := by nlinarith
  calc m ^ 2 = (1 / T) * (T * m ^ 2) := by field_simp [hT.ne']
    _ ≤ (1 / T) * ∫ r in (0 : ℝ)..T, (ψ r) ^ 2 :=
        mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma adjoint_sde_timeAvg_error_le {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₀ h : EuclideanSpace ℝ (Fin d) → ℝ} (hA : Assumption1 d b σ u₀ h)
    {hB₀ : IsFilteredIndepPreBrownian (multiWienerFiltration (Fin d))
      (multiWienerCoord (κ := Fin d)) (multiWienerMeasure (Fin d))}
    (hB₀_cont : ∀ k : Fin d, ∀ᵐ ω₀ ∂(multiWienerMeasure (Fin d)),
      Continuous (fun t ↦ multiWienerCoord k t ω₀))
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hξx : IsMultiItoSDESolution (multiWienerFiltration (Fin d))
      (multiWienerCoord (κ := Fin d)) (multiWienerMeasure (Fin d))
      (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k) (adjointDrift b σ) σ (fun _ ↦ x) (ξ x))
    {T : ℝ≥0} (hT_real : 0 < (T : ℝ)) {L M K : ℝ}
    (hL : IsObservationLipschitzConst h L) (hM : IsAdjointGrowthConst b σ M)
    (hx : ‖x‖ ≤ K) (q₁ q₂ : ℝ)
    (hint_sq : Integrable (fun ω₀ ↦ ‖zakaiTimeRevIntegrand h ξ T x ω₀ -
      Lp.const 2 (timeMeasure T)
        ((∫ s in (0 : ℝ)..(T : ℝ), h (ξ x s.toNNReal ω₀)) / (T : ℝ))‖ ^ 2)
      (multiWienerMeasure (Fin d))) :
    (2 * linfNorm u₀ *
        Real.exp ((T : ℝ) * (linfNorm (adjointPotential b σ) + (q₁ - 1) / 2 * linfNorm h ^ 2)) *
        (gaussianLpMomentConst q₂ + √(T : ℝ) * linfNorm h)) *
      √(∫ ω₀, ‖zakaiTimeRevIntegrand h ξ T x ω₀ -
          Lp.const 2 (timeMeasure T)
            ((∫ s in (0 : ℝ)..(T : ℝ), h (ξ x s.toNNReal ω₀)) / (T : ℝ))‖ ^ 2
        ∂(multiWienerMeasure (Fin d))) ≤
      approxConstant (linfNorm u₀) (linfNorm (adjointPotential b σ)) (linfNorm h)
        M L K (T : ℝ) q₁ q₂ * (T : ℝ) := by
  obtain ⟨hL_pos, hL_lip⟩ := (isObservationLipschitzConst_iff h L).mp hL
  obtain ⟨hM_pos, hM_growth⟩ := (isAdjointGrowthConst_iff b σ M).mp hM
  have hh_cont : Continuous h := hA.continuous_h
  let P₀ := multiWienerMeasure (Fin d)
  let hSup := linfNorm h
  have hξ_meas : ∀ t : ℝ≥0, AEStronglyMeasurable (ξ x t) P₀ :=
    fun t ↦ (hξx.memLp t).aestronglyMeasurable
  let K_err : ℝ → ℝ → ℝ := fun s r ↦
    ∫ ω₀, (h (ξ x (T - s.toNNReal) ω₀) - h (ξ x r.toNNReal ω₀)) ^ 2 ∂P₀
  have hB_orth : IsCrossOrthogonalBrownian (multiWienerFiltration (Fin d))
      (multiWienerCoord (κ := Fin d)) P₀
      (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k) := by
    have hhc : (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k) =
        fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hhc]; exact isCrossOrthogonalBrownian_multiWienerCoord
  have hK_le : ∀ s ∈ Icc 0 (T : ℝ), ∀ r ∈ Icc 0 (T : ℝ),
      K_err s r ≤ 2 * M * L ^ 2 * (1 + ‖x‖ ^ 2) * (1 + (T : ℝ)) *
        Real.exp (2 * (√M + M / 2) * (T : ℝ)) * |(T : ℝ) - s - r| := by
    intro s hs r hr
    have hs_le : T - s.toNNReal ≤ T := tsub_le_self
    have hr_le : r.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]; exact hr.2
    have hts_coe : ((T - s.toNNReal : ℝ≥0) : ℝ) = (T : ℝ) - s := by
      have hsT : s.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2
      rw [NNReal.coe_sub hsT, Real.coe_toNNReal s hs.1]
    have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1
    have hpt_lip : ∀ ω₀, (h (ξ x (T - s.toNNReal) ω₀) - h (ξ x r.toNNReal ω₀)) ^ 2 ≤
        L ^ 2 * ‖ξ x (T - s.toNNReal) ω₀ - ξ x r.toNNReal ω₀‖ ^ 2 := fun ω₀ ↦ by
      rw [← sq_abs (h _ - h _), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hL_lip _ _) 2
    have hint_lhs : Integrable
        (fun ω₀ ↦ (h (ξ x (T - s.toNNReal) ω₀) - h (ξ x r.toNNReal ω₀)) ^ 2) P₀ := by
      refine Integrable.of_bound
        (((hh_cont.comp_aestronglyMeasurable (hξ_meas _)).sub
          (hh_cont.comp_aestronglyMeasurable (hξ_meas _))).pow 2)
        ((2 * hSup) ^ 2) (.of_forall fun ω₀ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      linarith [abs_sub (h (ξ x (T - s.toNNReal) ω₀)) (h (ξ x r.toNNReal ω₀)),
        hA.abs_h_le_linfNorm (ξ x (T - s.toNNReal) ω₀),
        hA.abs_h_le_linfNorm (ξ x r.toNNReal ω₀)]
    have hmao := hξx.integral_norm_sub_sq_le_const hB₀_cont hB_orth hM_pos.le
      (fun y ↦ (hM_growth y).2.2.1) (fun y ↦ (hM_growth y).2.2.2) hs_le hr_le
    rw [hts_coe, hr_coe] at hmao
    calc K_err s r
      _ ≤ ∫ ω₀, L ^ 2 * ‖ξ x (T - s.toNNReal) ω₀ - ξ x r.toNNReal ω₀‖ ^ 2 ∂P₀ :=
          integral_mono hint_lhs ((hξx.integrable_norm_sub_sq _ _).const_mul (L ^ 2)) hpt_lip
      _ = L ^ 2 * ∫ ω₀, ‖ξ x (T - s.toNNReal) ω₀ - ξ x r.toNNReal ω₀‖ ^ 2 ∂P₀ :=
          integral_const_mul _ _
      _ ≤ L ^ 2 * (2 * M * (1 + ‖x‖ ^ 2) * (1 + (T : ℝ)) *
            Real.exp (2 * (√M + M / 2) * (T : ℝ)) * |(T : ℝ) - s - r|) :=
          mul_le_mul_of_nonneg_left hmao (sq_nonneg L)
      _ = 2 * M * L ^ 2 * (1 + ‖x‖ ^ 2) * (1 + (T : ℝ)) *
            Real.exp (2 * (√M + M / 2) * (T : ℝ)) * |(T : ℝ) - s - r| := by ring
  have hξ_joint : StronglyMeasurable (Function.uncurry (ξ x)) :=
    hξx.isStronglyPredictable.mono (multiWienerFiltration (Fin d)).predictable_le_prod
  let μT := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let _ : IsFiniteMeasure μT :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let G_real : (ℝ × ℝ) → MultiWienerSpace (Fin d) → ℝ := fun p ω₀ ↦
    (h (ξ x (T - p.1.toNNReal) ω₀) - h (ξ x p.2.toNNReal ω₀)) ^ 2
  have hK_inner_int : ∀ s ∈ Icc 0 (T : ℝ), IntervalIntegrable (K_err s) volume 0 (T : ℝ) := by
    intro s _
    let Gs : ℝ × MultiWienerSpace (Fin d) → ℝ := fun p ↦ G_real (s, p.1) p.2
    have hGs_sm : StronglyMeasurable Gs := by
      have hc1 : StronglyMeasurable (fun p : ℝ × MultiWienerSpace (Fin d) ↦
          h (ξ x (T - s.toNNReal) p.2)) :=
        hh_cont.comp_stronglyMeasurable
          (hξ_joint.comp_measurable (measurable_const.prodMk measurable_snd))
      have hc2 : StronglyMeasurable (fun p : ℝ × MultiWienerSpace (Fin d) ↦
          h (ξ x p.1.toNNReal p.2)) :=
        hh_cont.comp_stronglyMeasurable (hξ_joint.comp_measurable
          ((continuous_real_toNNReal.comp continuous_fst).measurable.prodMk measurable_snd))
      exact (hc1.sub hc2).pow 2
    have hGs_int : Integrable Gs (μT.prod P₀) :=
      Integrable.of_bound hGs_sm.aestronglyMeasurable ((2 * hSup) ^ 2) (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Gs, G_real]; rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by linarith [abs_sub (h (ξ x (T - s.toNNReal) p.2)) (h (ξ x p.1.toNNReal p.2)),
            hA.abs_h_le_linfNorm (ξ x (T - s.toNNReal) p.2),
            hA.abs_h_le_linfNorm (ξ x p.1.toNNReal p.2)]) 2)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr
      hGs_int.integral_prod_left
  have hK_int : IntervalIntegrable
      (fun s ↦ (1 / (T : ℝ)) * ∫ r in (0 : ℝ)..(T : ℝ), K_err s r) volume 0 (T : ℝ) := by
    have hG_sm : StronglyMeasurable (Function.uncurry G_real) := by
      have hc1 : StronglyMeasurable (fun q : (ℝ × ℝ) × MultiWienerSpace (Fin d) ↦
          h (ξ x (T - q.1.1.toNNReal) q.2)) :=
        hh_cont.comp_stronglyMeasurable (hξ_joint.comp_measurable
          (((continuous_nnreal_tsub_left T).comp (continuous_real_toNNReal.comp
            (continuous_fst.comp continuous_fst))).measurable.prodMk measurable_snd))
      have hc2 : StronglyMeasurable (fun q : (ℝ × ℝ) × MultiWienerSpace (Fin d) ↦
          h (ξ x q.1.2.toNNReal q.2)) :=
        hh_cont.comp_stronglyMeasurable (hξ_joint.comp_measurable
          ((continuous_real_toNNReal.comp
            (continuous_snd.comp continuous_fst)).measurable.prodMk measurable_snd))
      exact (hc1.sub hc2).pow 2
    have hG_int : Integrable (Function.uncurry G_real) ((μT.prod μT).prod P₀) :=
      Integrable.of_bound hG_sm.aestronglyMeasurable ((2 * hSup) ^ 2) (.of_forall fun q ↦ by
        dsimp only [Function.uncurry, G_real]
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by linarith [abs_sub (h (ξ x (T - q.1.1.toNNReal) q.2)) (h (ξ x q.1.2.toNNReal q.2)),
            hA.abs_h_le_linfNorm (ξ x (T - q.1.1.toNNReal) q.2),
            hA.abs_h_le_linfNorm (ξ x q.1.2.toNNReal q.2)]) 2)
    have hK_prod : Integrable (Function.uncurry K_err) (μT.prod μT) := hG_int.integral_prod_left
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg]
    simp_rw [intervalIntegral.integral_of_le T.coe_nonneg]
    exact hK_prod.integral_prod_left.const_mul (1 / (T : ℝ))
  let f_lp := zakaiTimeRevIntegrand h ξ T x
  let I := fun ω₀ : MultiWienerSpace (Fin d) ↦ ∫ s in (0 : ℝ)..(T : ℝ), h (ξ x s.toNNReal ω₀)
  let g_lp := fun ω₀ : MultiWienerSpace (Fin d) ↦ Lp.const 2 (timeMeasure T) (I ω₀ / (T : ℝ))
  have htonelli : ∫ ω₀, ‖f_lp ω₀ - g_lp ω₀‖ ^ 2 ∂P₀ ≤
      ∫ s in (0 : ℝ)..(T : ℝ), (1 / (T : ℝ)) * ∫ r in (0 : ℝ)..(T : ℝ), K_err s r := by
    let _ : IsFiniteMeasure (timeMeasure T) := ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
    let Q := fun (p : ℝ≥0 × ℝ≥0) (ω₀ : MultiWienerSpace (Fin d)) ↦
      (h (ξ x (T - p.1) ω₀) - h (ξ x p.2 ω₀)) ^ 2
    have hQ_sm : StronglyMeasurable (Function.uncurry Q) := by
      have hc1 : StronglyMeasurable (fun q : (ℝ≥0 × ℝ≥0) × MultiWienerSpace (Fin d) ↦
          h (ξ x (T - q.1.1) q.2)) :=
        hh_cont.comp_stronglyMeasurable (hξ_joint.comp_measurable
          (((continuous_nnreal_tsub_left T).comp
            (continuous_fst.comp continuous_fst)).measurable.prodMk measurable_snd))
      have hc2 : StronglyMeasurable (fun q : (ℝ≥0 × ℝ≥0) × MultiWienerSpace (Fin d) ↦
          h (ξ x q.1.2 q.2)) :=
        hh_cont.comp_stronglyMeasurable (hξ_joint.comp_measurable
          ((continuous_snd.comp continuous_fst).measurable.prodMk measurable_snd))
      exact (hc1.sub hc2).pow 2
    have hQ_int : Integrable (Function.uncurry Q)
        (((timeMeasure T).prod (timeMeasure T)).prod P₀) :=
      Integrable.of_bound hQ_sm.aestronglyMeasurable ((2 * hSup) ^ 2) (.of_forall fun q ↦ by
        dsimp only [Function.uncurry, Q]
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by linarith [abs_sub (h (ξ x (T - q.1.1) q.2)) (h (ξ x q.1.2 q.2)),
            hA.abs_h_le_linfNorm (ξ x (T - q.1.1) q.2),
            hA.abs_h_le_linfNorm (ξ x q.1.2 q.2)]) 2)
    have hpt_ω₀ : ∀ᵐ ω₀ ∂P₀, ‖f_lp ω₀ - g_lp ω₀‖ ^ 2 ≤
        (1 / (T : ℝ)) * ∫ p, Q p ω₀ ∂((timeMeasure T).prod (timeMeasure T)) := by
      filter_upwards [hξx.ae_continuous, hQ_int.prod_left_ae] with ω₀ hω₀_cont hQ_ω₀
      have hts_cont : Continuous (fun s : ℝ≥0 ↦ T - s) := continuous_nnreal_tsub_left T
      let φ₀ : ℝ≥0 → ℝ := fun s ↦ h (ξ x (T - s) ω₀) - I ω₀ / (T : ℝ)
      have hlp_f : MemLp (fun s : ℝ≥0 ↦ h (ξ x (T - s) ω₀)) 2 (timeMeasure T) :=
        IsPreBrownianReal.memLp_continuous_timeMeasure T (hh_cont.comp (hω₀_cont.comp hts_cont))
      have hlp_φ : MemLp φ₀ 2 (timeMeasure T) :=
        IsPreBrownianReal.memLp_continuous_timeMeasure T
          ((hh_cont.comp (hω₀_cont.comp hts_cont)).sub continuous_const)
      have hfg_eq : f_lp ω₀ - g_lp ω₀ = hlp_φ.toLp φ₀ := by
        rw [Lp.ext_iff]
        rw [show f_lp ω₀ = hlp_f.toLp (fun s ↦ h (ξ x (T - s) ω₀)) from
          (zakaiTimeRevIntegrand_apply h ξ T x ω₀).trans (toLpTimeMeasure_of_memLp hlp_f)]
        filter_upwards [Lp.coeFn_sub (hlp_f.toLp (fun s ↦ h (ξ x (T - s) ω₀))) (g_lp ω₀),
          hlp_f.coeFn_toLp, Lp.coeFn_const 2 (timeMeasure T) (I ω₀ / (T : ℝ)),
          hlp_φ.coeFn_toLp] with s hsub hf_s hg_s hφ_s
        rw [hsub, Pi.sub_apply, hf_s, hg_s, hφ_s]; rfl
      rw [hfg_eq, ← real_inner_self_eq_norm_sq, L2.inner_def]
      have hnorm_φ : ∫ s, ⟪(hlp_φ.toLp φ₀) s, (hlp_φ.toLp φ₀) s⟫_ℝ ∂timeMeasure T =
          ∫ s, (φ₀ s) ^ 2 ∂timeMeasure T :=
        integral_congr_ae (hlp_φ.coeFn_toLp.mono fun s hs ↦ by
          simp only [RCLike.inner_apply, conj_trivial]; rw [hs, sq])
      rw [hnorm_φ, integral_prod (fun p ↦ Q p ω₀) hQ_ω₀, ← integral_const_mul]
      refine integral_mono hlp_φ.integrable_sq
        (hQ_ω₀.integral_prod_left.const_mul (1 / (T : ℝ))) fun s ↦ ?_
      dsimp only [φ₀, Q]
      have hr_cont : Continuous (fun r : ℝ ↦ h (ξ x r.toNNReal ω₀)) :=
        hh_cont.comp (hω₀_cont.comp continuous_real_toNNReal)
      have havg : h (ξ x (T - s) ω₀) - I ω₀ / (T : ℝ) =
          (1 / (T : ℝ)) * ∫ r in (0 : ℝ)..(T : ℝ),
            (h (ξ x (T - s) ω₀) - h (ξ x r.toNNReal ω₀)) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
            (hr_cont.intervalIntegrable 0 _),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        dsimp only [I]; field_simp [hT_real.ne']
      rw [havg]
      refine (sq_avg_intervalIntegral_le hT_real
        (ψ := fun r ↦ h (ξ x (T - s) ω₀) - h (ξ x r.toNNReal ω₀))
        (continuous_const.sub hr_cont)).trans_eq ?_
      rw [← integral_timeMeasure_eq_interval' T
        (fun r ↦ (h (ξ x (T - s) ω₀) - h (ξ x r.toNNReal ω₀)) ^ 2)]
      simp only [Real.toNNReal_coe]
    refine (integral_mono_ae hint_sq
      (hQ_int.integral_prod_right.const_mul (1 / (T : ℝ))) hpt_ω₀).trans_eq ?_
    dsimp only [Function.uncurry]
    rw [integral_const_mul, ← integral_integral_swap hQ_int]
    have hprod_int : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ ∫ ω₀, Q p ω₀ ∂P₀)
        ((timeMeasure T).prod (timeMeasure T)) := hQ_int.integral_prod_left
    rw [integral_prod (fun p ↦ ∫ ω₀, Q p ω₀ ∂P₀) hprod_int, ← integral_const_mul]
    have hae_s : ∀ᵐ s ∂timeMeasure T, s ≤ T := by
      rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2
    have hcongr_s : ∫ s, (1 / (T : ℝ)) * (∫ r, (∫ ω₀, Q (s, r) ω₀ ∂P₀) ∂timeMeasure T)
          ∂timeMeasure T =
        ∫ s, (1 / (T : ℝ)) * (∫ r in (0 : ℝ)..(T : ℝ), K_err (s : ℝ) r) ∂timeMeasure T := by
      refine integral_congr_ae (hae_s.mono fun s _ ↦ ?_)
      dsimp only
      rw [← integral_timeMeasure_eq_interval' T (fun r ↦ K_err (s : ℝ) r)]
      congr 1; refine integral_congr_ae (.of_forall fun r ↦ ?_)
      dsimp only [K_err, Q]; simp [Real.toNNReal_coe]
    rw [hcongr_s, integral_timeMeasure_eq_interval' T
      (fun s ↦ (1 / (T : ℝ)) * ∫ r in (0 : ℝ)..(T : ℝ), K_err s r)]
  have hPref_nn : 0 ≤ 2 * linfNorm u₀ *
      Real.exp ((T : ℝ) * (linfNorm (adjointPotential b σ) + (q₁ - 1) / 2 * linfNorm h ^ 2)) *
      (gaussianLpMomentConst q₂ + √(T : ℝ) * linfNorm h) := by
    rw [gaussianLpMomentConst_def]
    have := stdGaussianLpConst_nonneg q₂
    have := linfNorm_nonneg u₀; have := linfNorm_nonneg h; positivity
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htonelli) hPref_nn).trans
    (explicit_smallTime_constant_assembly (linfNorm_nonneg u₀) (linfNorm_nonneg h)
      hM_pos.le hL_pos.le hT_real hx hK_int hK_inner_int hK_le)

/-- Pointwise form of **Theorem 1.3** (Eq. (1.8), `main.tex:180-188`): for every spatial
point `x ∈ ℝ^d` with `‖x‖ ≤ K`, the small-time approximation error
`u(T, x) - exp((Y_T - y₀)² / (2T)) v(T, x, Y_T - y₀)` belongs to `L^q(ℙ₁)` and its `L^q(ℙ₁)` norm
is bounded by `approxConstant (|u₀|_∞) (|c|_∞) (|h|_∞) M L K T q₁ q₂ * T`. -/
theorem zakai_smallTime_kolmogorov_approx_pointwise {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₀ h : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : ℝ}
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) {ℱY : Filtration ℝ≥0 mΩ}
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY sys.obsCentered sys.girsanovProb)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hu : IsMeasurableZakaiSPDESolution ℱY sys.obsCentered sys.girsanovProb hY₁ b σ u₀ h u)
    {T : ℝ≥0} (hT0 : 0 < T) (hT1 : (T : ℝ) < 1)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : IsKolmogorovCauchySolution b σ u₀ h (T : ℝ) v)
    {L M : ℝ} (hL : IsObservationLipschitzConst h L) (hM : IsAdjointGrowthConst b σ M)
    {q q₁ q₂ K : ℝ} (hq : 1 ≤ q) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hholder : 1 / q₁ + 1 / q₂ = 1 / q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ K) :
    MemLp (fun ω ↦ u T x ω - Real.exp ((sys.observationProcess T ω - y₀) ^ 2 / (2 * (T : ℝ))) *
          v (T : ℝ) x (sys.observationProcess T ω - y₀))
        (ENNReal.ofReal q) sys.girsanovProb ∧
      Integrable (fun ω ↦ |u T x ω -
          Real.exp ((sys.observationProcess T ω - y₀) ^ 2 / (2 * (T : ℝ))) *
            v (T : ℝ) x (sys.observationProcess T ω - y₀)| ^ q) sys.girsanovProb ∧
      (∫ ω, |u T x ω - Real.exp ((sys.observationProcess T ω - y₀) ^ 2 / (2 * (T : ℝ))) *
            v (T : ℝ) x (sys.observationProcess T ω - y₀)| ^ q ∂sys.girsanovProb) ^ (1 / q) ≤
        approxConstant (linfNorm u₀) (linfNorm (adjointPotential b σ)) (linfNorm h)
          M L K (T : ℝ) q₁ q₂ * (T : ℝ) := by
  let _ : MeasurableSpace Ω := mΩ
  let P₁ := sys.girsanovProb
  have : IsProbabilityMeasure P₁ := (sys.girsanov_decoupling.{_, 0}).1
  let hY := hY₁.toIsPreBrownianReal
  have hT_real : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT0
  have hT_le_one : T ≤ 1 := NNReal.coe_le_coe.mp hT1.le
  obtain ⟨hB₀, ξ, hB₀_cont, hξ⟩ := exists_adjoint_sde_family sys.assumption
  let P₀ := multiWienerMeasure (Fin d)
  have hξ_zakai : ∀ z : EuclideanSpace ℝ (Fin d),
      IsMultiItoSDESolution (multiWienerFiltration (Fin d)) (multiWienerCoord (κ := Fin d)) P₀
        (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k) (zakaiAdjointDrift b σ) σ
        (fun _ ↦ z) (ξ z) := by
    simpa only [← adjointDrift_eq_zakaiAdjointDrift] using hξ
  have hu_fk : u T x =ᵐ[P₁]
      zakaiFeynmanKac P₀ hY (adjointPotential b σ) u₀ h ξ T x := by
    rw [adjointPotential_eq_zakaiAdjointPotential]
    exact benth_kunita_zakai_feynman_kac hB₀ hB₀_cont hY₁ sys.ae_continuous_obsCentered
      sys.assumption.isRegularZakaiData hu hξ_zakai ⟨hT0, hT_le_one⟩ x
  have hh_cont : Continuous h := sys.assumption.continuous_h
  have hc_cont : Continuous (adjointPotential b σ) := sys.assumption.continuous_adjointPotential
  let u₀Sup := linfNorm u₀
  let cSup := linfNorm (adjointPotential b σ)
  let hSup := linfNorm h
  let A := fun ω₀ : MultiWienerSpace (Fin d) ↦ u₀ (ξ x T ω₀) *
    Real.exp (∫ s in (0 : ℝ)..(T : ℝ), adjointPotential b σ (ξ x s.toNNReal ω₀))
  let I := fun ω₀ : MultiWienerSpace (Fin d) ↦
    ∫ s in (0 : ℝ)..(T : ℝ), h (ξ x s.toNNReal ω₀)
  let f_lp := zakaiTimeRevIntegrand h ξ T x
  let g_lp := fun ω₀ : MultiWienerSpace (Fin d) ↦ Lp.const 2 (timeMeasure T) (I ω₀ / (T : ℝ))
  let F₁ := fun (ω₀ : MultiWienerSpace (Fin d)) (ω : Ω) ↦
    A ω₀ * Real.exp (hY.parametricWienerIntegral P₀ T f_lp ω₀ ω - ‖f_lp ω₀‖ ^ 2 / 2)
  let F₂ := fun (ω₀ : MultiWienerSpace (Fin d)) (ω : Ω) ↦
    A ω₀ * Real.exp ((I ω₀ / (T : ℝ)) * sys.obsCentered T ω - (I ω₀) ^ 2 / (2 * (T : ℝ)))
  let F := fun ω₀ ω ↦ F₁ ω₀ ω - F₂ ω₀ ω
  have hξ_meas : ∀ t : ℝ≥0, AEStronglyMeasurable (ξ x t) P₀ :=
    fun t ↦ ((hξ x).memLp t).aestronglyMeasurable
  have hf_memLp : MemLp f_lp 2 P₀ := memLp_zakaiTimeRevIntegrand T x hh_cont
    ⟨hSup, sys.assumption.abs_h_le_linfNorm⟩ hξ_meas (hξ x).ae_continuous
  have hI_sm : StronglyMeasurable I := stronglyMeasurable_interval_sde' (hξ x) T hh_cont
  have hA_meas : AEStronglyMeasurable A P₀ :=
    (sys.assumption.u₀_meas.comp_aemeasurable (hξ_meas T).aemeasurable).aestronglyMeasurable.mul
      (Real.continuous_exp.comp_stronglyMeasurable
        (stronglyMeasurable_interval_sde' (hξ x) T hc_cont)).aestronglyMeasurable
  have hF₁_meas : AEStronglyMeasurable (Function.uncurry F₁) (P₀.prod P₁) :=
    hA_meas.comp_fst.mul (Real.continuous_exp.comp_aestronglyMeasurable
      ((aestronglyMeasurable_parametricWienerIntegral hY hf_memLp).sub
        ((((continuous_norm.pow 2).div_const 2).comp_aestronglyMeasurable
          hf_memLp.aestronglyMeasurable).comp_fst)))
  have hF₂_meas : AEStronglyMeasurable (Function.uncurry F₂) (P₀.prod P₁) :=
    hA_meas.comp_fst.mul (Real.continuous_exp.comp_aestronglyMeasurable
      (((((continuous_id.div_const (T : ℝ)).comp_stronglyMeasurable
          hI_sm).aestronglyMeasurable.comp_fst).mul
        ((sys.stronglyMeasurable_obsCentered T).aestronglyMeasurable.comp_snd)).sub
        (((((continuous_id.pow 2).div_const (2 * (T : ℝ))).comp_stronglyMeasurable
          hI_sm).aestronglyMeasurable).comp_fst)))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (P₀.prod P₁) := hF₁_meas.sub hF₂_meas
  have hI1_ae : ⇑(hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) 1)) =ᵐ[P₁]
      sys.obsCentered T := by
    have h1 := wienerIntegral_const_avg_eq hY T (T : ℝ)
    rw [div_self hT_real.ne', one_smul] at h1
    rw [h1]; exact hY.coeFn_toL2 T
  let Pref : ℝ := 2 * u₀Sup * Real.exp ((T : ℝ) * (cSup + (q₁ - 1) / 2 * hSup ^ 2)) *
    (gaussianLpMomentConst q₂ + √(T : ℝ) * hSup)
  have hPref_nn : 0 ≤ Pref := by
    dsimp only [Pref]; rw [gaussianLpMomentConst_def]
    have := stdGaussianLpConst_nonneg q₂
    have := linfNorm_nonneg u₀; have := linfNorm_nonneg h; positivity
  have hI_abs : ∀ ω₀, |I ω₀| ≤ (T : ℝ) * hSup := fun ω₀ ↦ by
    dsimp only [I]; rw [intervalIntegral.integral_of_le T.coe_nonneg, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (.of_forall fun _ ↦
      (Real.norm_eq_abs _).trans_le (sys.assumption.abs_h_le_linfNorm _))).trans_eq ?_
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal T.coe_nonneg]
    dsimp only [hSup]; ring
  have hslice : ∀ᵐ ω₀ ∂P₀, MemLp (F ω₀) (ENNReal.ofReal q) P₁ ∧
      (eLpNorm (F ω₀) (ENNReal.ofReal q) P₁).toReal ≤ Pref * ‖f_lp ω₀ - g_lp ω₀‖ ∧
      ‖f_lp ω₀ - g_lp ω₀‖ ≤ 2 * √(T : ℝ) * hSup := by
    filter_upwards [(hξ x).ae_continuous, parametricWienerIntegral_ae_eq hY hf_memLp]
      with ω₀ hω₀_cont hW_eq
    have hg_wiener : ⇑(hY.wienerIntegralL2 T (g_lp ω₀)) =ᵐ[P₁]
        fun ω ↦ (I ω₀ / (T : ℝ)) * sys.obsCentered T ω := by
      have h1 := wienerIntegral_const_avg_eq hY T (I ω₀)
      have h2 := wienerIntegral_const_avg_eq hY T (T : ℝ)
      rw [div_self hT_real.ne', one_smul] at h2
      change ⇑(hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) (I ω₀ / (T : ℝ)))) =ᵐ[P₁] _
      rw [h1, ← h2]
      exact (Lp.coeFn_smul (I ω₀ / (T : ℝ))
        (hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) 1))).trans
        (hI1_ae.mono fun ω hω ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hω])
    have hg_norm : ‖g_lp ω₀‖ ^ 2 = (I ω₀) ^ 2 / (T : ℝ) := norm_sq_const_avg_eq hT_real (I ω₀)
    have hF_ae : F ω₀ =ᵐ[P₁] fun ω ↦ A ω₀ *
        (Real.exp (hY.wienerIntegralL2 T (f_lp ω₀) ω - ‖f_lp ω₀‖ ^ 2 / 2) -
          Real.exp (hY.wienerIntegralL2 T (g_lp ω₀) ω - ‖g_lp ω₀‖ ^ 2 / 2)) := by
      filter_upwards [hW_eq, hg_wiener] with ω hω₁ hω₂
      dsimp only [F, F₁, F₂]; rw [hω₁, hω₂, hg_norm, ← mul_sub]; congr 3; ring
    have hlp_f : MemLp (fun s : ℝ≥0 ↦ h (ξ x (T - s) ω₀)) 2 (timeMeasure T) :=
      IsPreBrownianReal.memLp_continuous_timeMeasure T
        (hh_cont.comp (hω₀_cont.comp (continuous_nnreal_tsub_left T)))
    have hf_bdd : ∀ᵐ s ∂timeMeasure T, |f_lp ω₀ s| ≤ hSup := by
      rw [show f_lp ω₀ = hlp_f.toLp (fun s ↦ h (ξ x (T - s) ω₀)) from
        (zakaiTimeRevIntegrand_apply h ξ T x ω₀).trans (toLpTimeMeasure_of_memLp hlp_f)]
      exact hlp_f.coeFn_toLp.mono fun s hs ↦ hs ▸ sys.assumption.abs_h_le_linfNorm _
    have hg_bdd : ∀ᵐ s ∂timeMeasure T, |g_lp ω₀ s| ≤ hSup := by
      refine (Lp.coeFn_const 2 (timeMeasure T) (I ω₀ / (T : ℝ))).mono fun s hs ↦ ?_
      rw [hs]; simp only [Function.const_apply]
      rw [abs_div, abs_of_pos hT_real, div_le_iff₀ hT_real, mul_comm]; exact hI_abs ω₀
    have hmem_F : MemLp (F ω₀) (ENNReal.ofReal q) P₁ :=
      ((wienerIntegral_sub_exp_memLp hY T (f_lp ω₀) (g_lp ω₀) q).const_mul (A ω₀)).ae_eq
        hF_ae.symm
    have hA_le : |A ω₀| ≤ u₀Sup * Real.exp ((T : ℝ) * cSup) := by
      dsimp only [A]; rw [abs_mul, Real.abs_exp]
      refine mul_le_mul (hv.abs_u₀_le_linfNorm sys.assumption hT_real _) (Real.exp_le_exp.mpr ?_)
        (Real.exp_nonneg _) (linfNorm_nonneg u₀)
      exact (intervalIntegral.integral_mono_on T.coe_nonneg
        ((hc_cont.comp (hω₀_cont.comp continuous_real_toNNReal)).intervalIntegrable _ _)
        intervalIntegrable_const fun _ _ ↦
        (le_abs_self _).trans (sys.assumption.abs_adjointPotential_le_linfNorm _)).trans_eq
        (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
    have hexp_est := wienerIntegral_sub_exp_eLpNorm_le hY T (f_lp ω₀) (g_lp ω₀)
      hf_bdd hg_bdd hq hq₁ hq₂ hholder
    have hnorm_F : (eLpNorm (F ω₀) (ENNReal.ofReal q) P₁).toReal ≤
        Pref * ‖f_lp ω₀ - g_lp ω₀‖ := by
      rw [eLpNorm_congr_ae hF_ae]
      change (eLpNorm (A ω₀ • _) (ENNReal.ofReal q) P₁).toReal ≤ _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]
      refine (mul_le_mul hA_le hexp_est ENNReal.toReal_nonneg
        (mul_nonneg (linfNorm_nonneg u₀) (Real.exp_nonneg _))).trans_eq ?_
      dsimp only [Pref]
      have hexp_add : Real.exp ((T : ℝ) * (cSup + (q₁ - 1) / 2 * hSup ^ 2)) =
          Real.exp ((T : ℝ) * cSup) * Real.exp ((q₁ - 1) / 2 * (T : ℝ) * hSup ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_add]; ring
    have hfg_bdd : ‖f_lp ω₀ - g_lp ω₀‖ ≤ 2 * √(T : ℝ) * hSup := by
      have hf_n := norm_lp_le_sqrt_time_mul_of_ae_le T (f_lp ω₀) hf_bdd
      have hg_n := norm_lp_le_sqrt_time_mul_of_ae_le T (g_lp ω₀) hg_bdd
      linarith [norm_sub_le (f_lp ω₀) (g_lp ω₀)]
    exact ⟨hmem_F, hnorm_F, hfg_bdd⟩
  have hnorm_int : Integrable (fun ω₀ ↦ (eLpNorm (F ω₀) (ENNReal.ofReal q) P₁).toReal) P₀ :=
    Integrable.of_bound (ENNReal.measurable_toReal.comp_aemeasurable
      hF_meas.eLpNorm_prod_right.aemeasurable).aestronglyMeasurable
      (Pref * (2 * √(T : ℝ) * hSup))
      (hslice.mono fun ω₀ hω₀ ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact hω₀.2.1.trans (mul_le_mul_of_nonneg_left hω₀.2.2 hPref_nn))
  obtain ⟨hmem_int, hmink⟩ := MeasureTheory.eLpNorm_toReal_integral_le hq hF_meas
    (hslice.mono fun _ h ↦ h.1) hnorm_int
  have hdiff_ae : (fun ω ↦ u T x ω -
        Real.exp ((sys.observationProcess T ω - y₀) ^ 2 / (2 * (T : ℝ))) *
          v (T : ℝ) x (sys.observationProcess T ω - y₀)) =ᵐ[P₁]
      fun ω ↦ ∫ ω₀, F ω₀ ω ∂P₀ := by
    have hF_l1 : Integrable (Function.uncurry F) (P₀.prod P₁) := by
      refine ⟨hF_meas, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hF_meas.eNorm]
      have hslice1 : ∀ᵐ ω₀ ∂P₀, ∫⁻ ω, ‖F ω₀ ω‖ₑ ∂P₁ ≤
          ENNReal.ofReal (Pref * (2 * √(T : ℝ) * hSup)) := by
        filter_upwards [hslice] with ω₀ hω₀
        have hle_q : eLpNorm (F ω₀) 1 P₁ ≤ eLpNorm (F ω₀) (ENNReal.ofReal q) P₁ := by
          simpa using eLpNorm_le_eLpNorm_of_exponent_le (μ := P₁) (f := F ω₀)
            (by simpa using ENNReal.one_le_ofReal.mpr hq)
        exact lintegral_eNorm_le_eLpNorm_one.trans (hle_q.trans
          ((ENNReal.ofReal_toReal hω₀.1.eLpNorm_lt_top.ne).symm.trans_le
            (ENNReal.ofReal_le_ofReal (hω₀.2.1.trans
              (mul_le_mul_of_nonneg_left hω₀.2.2 hPref_nn)))))
      refine (lintegral_mono_ae hslice1).trans_lt ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    have hF₂_int_all : ∀ ω : Ω, Integrable (fun ω₀ ↦ F₂ ω₀ ω) P₀ := fun ω ↦
      ((kolmogorov_rescaled_feynmanKac_eq hB₀ hB₀_cont sys.assumption hT_real hv
        (hξ x) (sys.obsCentered T ω)).1).congr (.of_forall fun ω₀ ↦ by
          dsimp only [F₂, A, I]; congr 2; ring)
    filter_upwards [hu_fk, hF_l1.prod_left_ae] with ω hω_fk hF_ω
    have hF₁_int : Integrable (fun ω₀ ↦ F₁ ω₀ ω) P₀ :=
      (hF_ω.add (hF₂_int_all ω)).congr (.of_forall fun ω₀ ↦ by
        dsimp only [Function.uncurry, Pi.add_apply, F]; ring)
    have hfk_eq : zakaiFeynmanKac P₀ hY (adjointPotential b σ) u₀ h ξ T x ω =
        ∫ ω₀, F₁ ω₀ ω ∂P₀ := by
      rw [zakaiFeynmanKac_apply]
      dsimp only [F₁, A, f_lp]
      simp_rw [zakaiTimeRevIntegrand_def]
    have hkv_eq : Real.exp ((sys.obsCentered T ω) ^ 2 / (2 * (T : ℝ))) *
          v (T : ℝ) x (sys.obsCentered T ω) =
        ∫ ω₀, F₂ ω₀ ω ∂P₀ := by
      rw [(kolmogorov_rescaled_feynmanKac_eq hB₀ hB₀_cont sys.assumption hT_real hv
        (hξ x) (sys.obsCentered T ω)).2]
      refine integral_congr_ae (.of_forall fun ω₀ ↦ ?_)
      dsimp only [F₂, A, I]; congr 2; ring
    rw [hω_fk, hfk_eq, ← FilteringSystem.obsCentered_apply, hkv_eq,
      ← integral_sub hF₁_int (hF₂_int_all ω)]
  have hg_memLp : MemLp g_lp 2 P₀ := by
    refine MemLp.of_bound ((continuous_lp_const_timeMeasure T).comp_aestronglyMeasurable
      ((continuous_id.div_const (T : ℝ)).comp_stronglyMeasurable
        hI_sm).aestronglyMeasurable) (√(T : ℝ) * hSup) ?_
    exact .of_forall fun ω₀ ↦ norm_lp_le_sqrt_time_mul_of_ae_le T (g_lp ω₀)
      ((Lp.coeFn_const 2 (timeMeasure T) (I ω₀ / (T : ℝ))).mono fun s hs ↦ by
        rw [hs]; simp only [Function.const_apply]
        rw [abs_div, abs_of_pos hT_real, div_le_iff₀ hT_real, mul_comm]; exact hI_abs ω₀)
  have hdiff_lp : MemLp (fun ω₀ ↦ f_lp ω₀ - g_lp ω₀) 2 P₀ := hf_memLp.sub hg_memLp
  have hint_norm_diff : Integrable (fun ω₀ ↦ ‖f_lp ω₀ - g_lp ω₀‖) P₀ :=
    (hdiff_lp.integrable one_le_two).norm
  have hint_norm_sq_diff : Integrable (fun ω₀ ↦ ‖f_lp ω₀ - g_lp ω₀‖ ^ 2) P₀ :=
    hdiff_lp.integrable_norm_pow two_ne_zero
  have hstep1 : (eLpNorm (fun ω ↦ ∫ ω₀, F ω₀ ω ∂P₀) (ENNReal.ofReal q) P₁).toReal ≤
      Pref * ∫ ω₀, ‖f_lp ω₀ - g_lp ω₀‖ ∂P₀ :=
    hmink.trans ((integral_mono_ae hnorm_int (hint_norm_diff.const_mul Pref)
      (hslice.mono fun _ h ↦ h.2.1)).trans_eq (integral_const_mul _ _))
  have hjensen_P₀ : ∫ ω₀, ‖f_lp ω₀ - g_lp ω₀‖ ∂P₀ ≤
      √(∫ ω₀, ‖f_lp ω₀ - g_lp ω₀‖ ^ 2 ∂P₀) := by
    have hnn : 0 ≤ ∫ ω₀, ‖f_lp ω₀ - g_lp ω₀‖ ∂P₀ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [← Real.sqrt_sq hnn]; refine Real.sqrt_le_sqrt ?_
    let c₀ := ∫ ω₀, ‖f_lp ω₀ - g_lp ω₀‖ ∂P₀
    have hsq_nonneg : 0 ≤ ∫ ω₀, (‖f_lp ω₀ - g_lp ω₀‖ - c₀) ^ 2 ∂P₀ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : ∀ ω₀, (‖f_lp ω₀ - g_lp ω₀‖ - c₀) ^ 2 =
        (‖f_lp ω₀ - g_lp ω₀‖ ^ 2 - 2 * c₀ * ‖f_lp ω₀ - g_lp ω₀‖) + c₀ ^ 2 := fun _ ↦ by ring
    simp_rw [hexpand] at hsq_nonneg
    have hmul_int : Integrable (fun ω₀ ↦ 2 * c₀ * ‖f_lp ω₀ - g_lp ω₀‖) P₀ :=
      hint_norm_diff.const_mul (2 * c₀)
    have hsub_int : Integrable (fun ω₀ ↦ ‖f_lp ω₀ - g_lp ω₀‖ ^ 2 - 2 * c₀ * ‖f_lp ω₀ - g_lp ω₀‖)
        P₀ := hint_norm_sq_diff.sub hmul_int
    rw [integral_add hsub_int (integrable_const _), integral_sub hint_norm_sq_diff hmul_int,
      integral_const_mul, integral_const, probReal_univ, one_smul] at hsq_nonneg
    dsimp only [c₀] at hsq_nonneg; nlinarith
  have hasm := adjoint_sde_timeAvg_error_le sys.assumption (hB₀ := hB₀) hB₀_cont (hξ x) hT_real
    hL hM hx q₁ q₂ hint_norm_sq_diff
  have hfinal_eLp : (eLpNorm (fun ω ↦ ∫ ω₀, F ω₀ ω ∂P₀) (ENNReal.ofReal q) P₁).toReal ≤
      approxConstant u₀Sup cSup hSup M L K (T : ℝ) q₁ q₂ * (T : ℝ) :=
    hstep1.trans ((mul_le_mul_of_nonneg_left hjensen_P₀ hPref_nn).trans hasm)
  let D : Ω → ℝ := fun ω ↦ u T x ω -
    Real.exp ((sys.observationProcess T ω - y₀) ^ 2 / (2 * (T : ℝ))) *
      v (T : ℝ) x (sys.observationProcess T ω - y₀)
  have hmem_D : MemLp D (ENNReal.ofReal q) P₁ := hmem_int.ae_eq hdiff_ae.symm
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq_pos
  have hint_D : Integrable (fun ω ↦ |D ω| ^ q) P₁ := by
    simpa only [ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs] using
      hmem_D.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  have hint_nn : 0 ≤ ∫ ω, |D ω| ^ q ∂P₁ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  have hlint := ofReal_integral_eq_lintegral_ofReal hint_D
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
  have hcongr : (∫⁻ ω, ‖D ω‖ₑ ^ q ∂P₁) = ENNReal.ofReal (∫ ω, |D ω| ^ q ∂P₁) := by
    rw [hlint]; refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
  have hrpow_eq : (∫ ω, |D ω| ^ q ∂P₁) ^ (1 / q) = (eLpNorm D (ENNReal.ofReal q) P₁).toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
      hmem_D.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le, hcongr,
      ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]
  refine ⟨hmem_D, hint_D, ?_⟩
  change (∫ ω, |D ω| ^ q ∂P₁) ^ (1 / q) ≤ _
  rw [hrpow_eq, eLpNorm_congr_ae hdiff_ae]
  exact hfinal_eLp

/-- **Theorem 1.3 (Eq. (1.8), Eq. (1.9), `main.tex:168-189`)**: small-time degenerate Kolmogorov
PDE approximation for the solution to the Zakai equation on `{x ∈ ℝ^d : ‖x‖ ≤ K}` (`0 < T < 1`,
`q ≥ 1`, `K > 0`). -/
theorem zakai_smallTime_kolmogorov_approx {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₀ h : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : ℝ}
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) {ℱY : Filtration ℝ≥0 mΩ}
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY sys.obsCentered sys.girsanovProb)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hu : IsMeasurableZakaiSPDESolution ℱY sys.obsCentered sys.girsanovProb hY₁ b σ u₀ h u)
    {T : ℝ≥0} (hT0 : 0 < T) (hT1 : (T : ℝ) < 1)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : IsKolmogorovCauchySolution b σ u₀ h (T : ℝ) v)
    {L M : ℝ} (hL : IsObservationLipschitzConst h L) (hM : IsAdjointGrowthConst b σ M)
    {q q₁ q₂ K : ℝ} (hq : 1 ≤ q) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hholder : 1 / q₁ + 1 / q₂ = 1 / q) (hK : 0 < K) :
    BddAbove ((fun x : EuclideanSpace ℝ (Fin d) ↦
        (∫ ω, |u T x ω - Real.exp ((sys.observationProcess T ω - y₀) ^ 2 / (2 * (T : ℝ))) *
            v (T : ℝ) x (sys.observationProcess T ω - y₀)| ^ q ∂sys.girsanovProb) ^ (1 / q)) ''
        {x | ‖x‖ ≤ K}) ∧
      sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦
        (∫ ω, |u T x ω - Real.exp ((sys.observationProcess T ω - y₀) ^ 2 / (2 * (T : ℝ))) *
            v (T : ℝ) x (sys.observationProcess T ω - y₀)| ^ q ∂sys.girsanovProb) ^ (1 / q)) ''
        {x | ‖x‖ ≤ K}) ≤
        approxConstant (linfNorm u₀) (linfNorm (adjointPotential b σ)) (linfNorm h)
          M L K (T : ℝ) q₁ q₂ * (T : ℝ) := by
  let B := approxConstant (linfNorm u₀) (linfNorm (adjointPotential b σ)) (linfNorm h)
    M L K (T : ℝ) q₁ q₂ * (T : ℝ)
  have hpt : ∀ y ∈ (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∫ ω, |u T x ω - Real.exp ((sys.observationProcess T ω - y₀) ^ 2 / (2 * (T : ℝ))) *
          v (T : ℝ) x (sys.observationProcess T ω - y₀)| ^ q ∂sys.girsanovProb) ^ (1 / q)) ''
      {x | ‖x‖ ≤ K}, y ≤ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact (zakai_smallTime_kolmogorov_approx_pointwise sys hY₁ hu hT0 hT1 hv hL hM
      hq hq₁ hq₂ hholder hx).2.2
  have hne : ((fun x : EuclideanSpace ℝ (Fin d) ↦
      (∫ ω, |u T x ω - Real.exp ((sys.observationProcess T ω - y₀) ^ 2 / (2 * (T : ℝ))) *
          v (T : ℝ) x (sys.observationProcess T ω - y₀)| ^ q ∂sys.girsanovProb) ^ (1 / q)) ''
      {x | ‖x‖ ≤ K}).Nonempty :=
    ⟨_, ⟨0, by simp [hK.le], rfl⟩⟩
  exact ⟨⟨B, hpt⟩, csSup_le hne hpt⟩

/-- Specialization of **Theorem 1.3** to growth constants `M ≤ 1`: when `IsAdjointGrowthConst b σ M`
holds with `M ≤ 1`, `approxConstant ≤ paperApproxConstant`, so the literal display
`paperApproxConstant (...) * T` from Eq. (1.9) (`main.tex:186`) holds directly. -/
theorem zakai_smallTime_kolmogorov_approx_paperConst_of_le_one {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₀ h : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : ℝ}
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) {ℱY : Filtration ℝ≥0 mΩ}
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY sys.obsCentered sys.girsanovProb)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hu : IsMeasurableZakaiSPDESolution ℱY sys.obsCentered sys.girsanovProb hY₁ b σ u₀ h u)
    {T : ℝ≥0} (hT0 : 0 < T) (hT1 : (T : ℝ) < 1)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : IsKolmogorovCauchySolution b σ u₀ h (T : ℝ) v)
    {L M : ℝ} (hL : IsObservationLipschitzConst h L) (hM : IsAdjointGrowthConst b σ M)
    (hM_le : M ≤ 1) {q q₁ q₂ K : ℝ} (hq : 1 ≤ q) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hholder : 1 / q₁ + 1 / q₂ = 1 / q) (hK : 0 < K) :
    sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦
        (∫ ω, |u T x ω - Real.exp ((sys.observationProcess T ω - y₀) ^ 2 / (2 * (T : ℝ))) *
            v (T : ℝ) x (sys.observationProcess T ω - y₀)| ^ q ∂sys.girsanovProb) ^ (1 / q)) ''
        {x | ‖x‖ ≤ K}) ≤
      paperApproxConstant (linfNorm u₀) (linfNorm (adjointPotential b σ)) (linfNorm h)
        M L K (T : ℝ) q₁ q₂ * (T : ℝ) := by
  obtain ⟨hL_pos, _⟩ := (isObservationLipschitzConst_iff h L).mp hL
  obtain ⟨hM_pos, _⟩ := (isAdjointGrowthConst_iff b σ M).mp hM
  refine (zakai_smallTime_kolmogorov_approx sys hY₁ hu hT0 hT1 hv hL hM
    hq hq₁ hq₂ hholder hK).2.trans ?_
  rw [approxConstant_eq_sqrt_mul_paperApproxConstant hM_pos.le]
  have hsqrt_le : √M ≤ 1 := by simpa using Real.sqrt_le_sqrt hM_le
  have hp_nn : 0 ≤ paperApproxConstant (linfNorm u₀) (linfNorm (adjointPotential b σ))
      (linfNorm h) M L K (T : ℝ) q₁ q₂ := by
    rw [paperApproxConstant_def, gaussianLpMomentConst_def]
    have := stdGaussianLpConst_nonneg q₂
    have := linfNorm_nonneg u₀; have := linfNorm_nonneg h; positivity
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp_nn hsqrt_le) T.coe_nonneg

end SmallTimeZakaiApproximation

/-! ### 2. Joint Non-Degenerate Intended-Domain Witness in Every Dimension `d ≥ 1` -/

section IntendedDomainWitness

/-- Closed-form classical solution of `∂_t v = (1/2) Δ_x v - ∂_y v` with initial profile
`v(0, x, y) = (2π)^{-d/2} exp(-‖x‖² / 2) exp(-y² / (2T))` for `b ≡ 0`, `σ ≡ I_d`, and `h ≡ 1`. -/
noncomputable def gaussianTransportKolmogorov (d : ℕ) (T t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) *
    Real.exp (-(d : ℝ) / 2 * Real.log (1 + max t (-1 / 2)) -
      ‖x‖ ^ 2 / (2 * (1 + max t (-1 / 2))) - (y - t) ^ 2 / (2 * T))

private noncomputable def eucProj {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma one_add_max_pos (t : ℝ) : 0 < 1 + max t (-1 / 2) := by
  have : (-1 / 2 : ℝ) ≤ max t (-1 / 2) := le_max_right _ _; linarith

private lemma norm_sq_eq_sum_proj {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (eucProj i x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]; rfl

private lemma hasFDerivAt_norm_sq_euc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (∑ i : Fin d, ((2 : ℝ) * x.ofLp i) • eucProj i) x := by
  have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) =
      fun z ↦ ∑ i : Fin d, (eucProj i z) ^ 2 := funext norm_sq_eq_sum_proj
  rw [heq]
  have hterm : ∀ i : Fin d, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (eucProj i z) ^ 2)
      (((2 : ℝ) * x.ofLp i) • eucProj i) x := fun i ↦ by
    have hd := (hasDerivAt_pow 2 (eucProj i x)).comp_hasFDerivAt x (eucProj i).hasFDerivAt
    exact (hd.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_fderiv
      (by ext v; simp [eucProj])
  exact HasFDerivAt.fun_sum fun i _ ↦ hterm i

private lemma hasFDerivAt_gaussianTransport {d : ℕ} (T t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    HasFDerivAt (fun z ↦ gaussianTransportKolmogorov d T t z y)
      ((gaussianTransportKolmogorov d T t x y) •
        (-((1 / (2 * (1 + max t (-1 / 2)))) •
          ∑ k : Fin d, ((2 : ℝ) * x.ofLp k) • eucProj k))) x := by
  let s := 1 + max t (-1 / 2)
  let c₀ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let A := -(d : ℝ) / 2 * Real.log s
  let B := (y - t) ^ 2 / (2 * T)
  have hdiv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 / (2 * s))
      ((1 / (2 * s)) • ∑ k : Fin d, ((2 : ℝ) * x.ofLp k) • eucProj k) x := by
    have h1 := (hasFDerivAt_norm_sq_euc x).const_mul ((2 * s)⁻¹)
    refine (h1.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · dsimp only; ring
    · ext v; simp [one_div]
  have hinner : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ A - ‖z‖ ^ 2 / (2 * s) - B)
      (-((1 / (2 * s)) • ∑ k : Fin d, ((2 : ℝ) * x.ofLp k) • eucProj k)) x := by
    have h1 := ((hasFDerivAt_const A x).sub hdiv).sub (hasFDerivAt_const B x)
    refine (h1.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v; simp
  have htot := (hinner.exp).const_mul c₀
  refine (htot.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v; dsimp only [gaussianTransportKolmogorov, c₀, A, B, s]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma coordPartial_gaussianTransport {d : ℕ} (T t : ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    coordPartial i (fun z ↦ gaussianTransportKolmogorov d T t z y) x =
      -(x.ofLp i / (1 + max t (-1 / 2))) * gaussianTransportKolmogorov d T t x y := by
  have hs : 0 < 1 + max t (-1 / 2) := one_add_max_pos t
  rw [coordPartial_apply, (hasFDerivAt_gaussianTransport T t x y).fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_neg, FunLike.coe_sum, Pi.smul_apply, Pi.neg_apply,
    Finset.sum_apply, smul_eq_mul]
  have hsum : (∑ k : Fin d, 2 * x.ofLp k * eucProj k (EuclideanSpace.single i 1)) =
      2 * x.ofLp i := by
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by
        simp [eucProj, EuclideanSpace.single, hki.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [eucProj, EuclideanSpace.single]
  rw [hsum]; field_simp [hs.ne']

/-- `gaussianTransportKolmogorov d T` solves `IsKolmogorovCauchySolution` on `[0, T]` (`0 < T`)
for `b ≡ 0`, `σ ≡ I_d`, standard Gaussian density `u₀`, and `h ≡ 1`. -/
theorem isKolmogorovCauchySolution_gaussianTransport (d : ℕ) {T : ℝ} (hT : 0 < T) :
    IsKolmogorovCauchySolution (fun _ : EuclideanSpace ℝ (Fin d) ↦ 0)
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) T (gaussianTransportKolmogorov d T) := by
  let b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  let σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ 1
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  let v := gaussianTransportKolmogorov d T
  have hv_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ v p.1 p.2.1 p.2.2) := by
    dsimp only [v, gaussianTransportKolmogorov]
    have hτ_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
        1 + max p.1 (-1 / 2)) :=
      continuous_const.add (continuous_fst.max continuous_const)
    have hlog : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
        -(d : ℝ) / 2 * Real.log (1 + max p.1 (-1 / 2))) :=
      continuous_const.mul (Continuous.log hτ_cont fun p ↦ (one_add_max_pos p.1).ne')
    have hq1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
        ‖p.2.1‖ ^ 2 / (2 * (1 + max p.1 (-1 / 2)))) :=
      ((continuous_norm.pow 2).comp (continuous_fst.comp continuous_snd)).div
        (continuous_const.mul hτ_cont) fun p ↦ by positivity [one_add_max_pos p.1]
    have hq2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
        (p.2.2 - p.1) ^ 2 / (2 * T)) :=
      (((continuous_snd.comp continuous_snd).sub continuous_fst).pow 2).div_const (2 * T)
    exact continuous_const.mul (Real.continuous_exp.comp ((hlog.sub hq1).sub hq2))
  have hobs_d1 : ∀ t x y, HasDerivAt (fun r ↦ v t x r) (-((y - t) / T) * v t x y) y := by
    intro t x y
    let s := 1 + max t (-1 / 2)
    let c₁ := (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      Real.exp (-(d : ℝ) / 2 * Real.log s - ‖x‖ ^ 2 / (2 * s))
    have hrew : (fun r ↦ v t x r) = fun r ↦ c₁ * Real.exp (-((r - t) ^ 2 / (2 * T))) := by
      ext r; dsimp only [v, gaussianTransportKolmogorov, c₁, s]
      rw [sub_eq_add_neg (_ - _), Real.exp_add]; ring
    rw [hrew]
    have hq : HasDerivAt (fun r : ℝ ↦ -((r - t) ^ 2 / (2 * T))) (-((y - t) / T)) y := by
      have hp := ((((hasDerivAt_id y).sub_const t).pow 2).div_const (2 * T)).neg
      refine (hp.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)).congr_deriv ?_
      · simp only [id_eq, Pi.neg_apply, Pi.pow_apply]
      · simp only [id_eq, div_eq_mul_inv, mul_inv]; ring
    refine ((hq.exp).const_mul c₁).congr_deriv ?_
    dsimp only [v, gaussianTransportKolmogorov, c₁, s]
    rw [sub_eq_add_neg (_ - _), Real.exp_add]; ring
  have hobs_deriv : ∀ t x y, deriv (fun r ↦ v t x r) y = -((y - t) / T) * v t x y :=
    fun t x y ↦ (hobs_d1 t x y).deriv
  have hobs_deriv2 : ∀ t x y,
      deriv (deriv (fun r ↦ v t x r)) y = (((y - t) / T) ^ 2 - 1 / T) * v t x y := by
    intro t x y
    rw [show deriv (fun r ↦ v t x r) = fun r ↦ -((r - t) / T) * v t x r from
      funext (hobs_deriv t x)]
    have hd_lin : HasDerivAt (fun r : ℝ ↦ -((r - t) / T)) (-(1 / T)) y :=
      (((((hasDerivAt_id y).sub_const t).div_const T).neg).congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hmul : HasDerivAt (fun r ↦ -((r - t) / T) * v t x r) _ y :=
      (hd_lin.mul (hobs_d1 t x y)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    rw [hmul.deriv]; ring
  have hcoord2 : ∀ t (i j : Fin d) x y,
      coordPartial i (coordPartial j (fun z ↦ v t z y)) x =
        (x.ofLp i * x.ofLp j / (1 + max t (-1 / 2)) ^ 2 -
          (if i = j then 1 / (1 + max t (-1 / 2)) else 0)) * v t x y := by
    intro t i j x y
    let s := 1 + max t (-1 / 2)
    rw [show coordPartial j (fun z ↦ v t z y) = fun z ↦ -(z.ofLp j / s) * v t z y from
      funext fun z ↦ coordPartial_gaussianTransport T t j z y]
    have hf1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ -(z.ofLp j / s))
        (-((1 / s) • eucProj j)) x := by
      have h0 := ((eucProj j).hasFDerivAt (x := x)).const_mul (-(s⁻¹))
      refine (h0.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)).congr_fderiv ?_
      · change -(z.ofLp j / s) = -s⁻¹ * z.ofLp j; ring
      · ext w; simp [one_div]
    have hf_prod : HasFDerivAt (fun z ↦ -(z.ofLp j / s) * v t z y) _ x :=
      (hf1.mul (hasFDerivAt_gaussianTransport T t x y)).congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl)
    rw [coordPartial_apply, hf_prod.fderiv]
    simp only [add_apply, FunLike.coe_smul, FunLike.coe_neg, FunLike.coe_sum,
      Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul]
    have hsum : (∑ k : Fin d, 2 * x.ofLp k * eucProj k (EuclideanSpace.single i 1)) =
        2 * x.ofLp i := by
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by
          simp [eucProj, EuclideanSpace.single, hki.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [eucProj, EuclideanSpace.single]
    have heuc : eucProj j (EuclideanSpace.single i 1) = if i = j then 1 else 0 := by
      by_cases hij : i = j <;> simp [eucProj, EuclideanSpace.single, hij]
    rw [hsum, heuc]
    dsimp only [v, s]
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte, div_eq_mul_inv, mul_inv, ← inv_pow] <;>
      ring
  have hmixed : ∀ t (i : Fin d) x y,
      coordPartial i (fun z ↦ deriv (fun r ↦ v t z r) y) x =
        ((x.ofLp i / (1 + max t (-1 / 2))) * ((y - t) / T)) * v t x y := by
    intro t i x y
    have hrew : (fun z ↦ deriv (fun r ↦ v t z r) y) =
        fun z ↦ (-((y - t) / T)) * v t z y := funext fun z ↦ hobs_deriv t z y
    have hfd := ((hasFDerivAt_gaussianTransport T t x y).const_mul (-((y - t) / T)))
      |>.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    rw [hrew, coordPartial_apply, hfd.fderiv, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, ← (hasFDerivAt_gaussianTransport T t x y).fderiv, ← coordPartial_apply,
      coordPartial_gaussianTransport]; ring
  have htime_deriv : ∀ t ∈ Ioc 0 T, ∀ x y, HasDerivAt (fun r ↦ v r x y)
      ((‖x‖ ^ 2 / (2 * (1 + t) ^ 2) - (d : ℝ) / (2 * (1 + t)) + (y - t) / T) * v t x y) t := by
    intro t ht x y
    have ht_pos : -1 / 2 < t := by linarith [ht.1]
    have hs_pos : 0 < 1 + t := by linarith [ht.1]
    let c₀ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
    have hev : (fun r ↦ v r x y) =ᶠ[𝓝 t] fun r ↦
        c₀ * Real.exp (-(d : ℝ) / 2 * Real.log (1 + r) -
          ‖x‖ ^ 2 / (2 * (1 + r)) - (y - r) ^ 2 / (2 * T)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with r hr
      dsimp only [v, gaussianTransportKolmogorov, c₀]
      rw [max_eq_left hr.le]
    have hd1 : HasDerivAt (fun r : ℝ ↦ -(d : ℝ) / 2 * Real.log (1 + r))
        (-(d : ℝ) / (2 * (1 + t))) t := by
      have hl : HasDerivAt (fun r : ℝ ↦ Real.log (1 + r)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log hs_pos.ne'
      refine (hl.const_mul (-(d : ℝ) / 2)).congr_deriv ?_
      field_simp [hs_pos.ne']
    have hd2 : HasDerivAt (fun r : ℝ ↦ ‖x‖ ^ 2 / (2 * (1 + r)))
        (-(‖x‖ ^ 2 / (2 * (1 + t) ^ 2))) t := by
      have hlin : HasDerivAt (fun r : ℝ ↦ 2 * (1 + r)) 2 t :=
        ((((hasDerivAt_id t).const_add 1).const_mul 2).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      have hinv := (hlin.inv (by positivity : (2 * (1 + t)) ≠ 0)).const_mul (‖x‖ ^ 2)
      refine (hinv.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)).congr_deriv ?_
      · simp only [Pi.inv_apply, div_eq_mul_inv]
      · field_simp [hs_pos.ne']
    have hd3 : HasDerivAt (fun r : ℝ ↦ (y - r) ^ 2 / (2 * T)) (-((y - t) / T)) t := by
      have hp := ((((hasDerivAt_const t y).sub (hasDerivAt_id t)).pow 2).div_const (2 * T))
      refine (hp.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [Pi.sub_apply, id_eq, div_eq_mul_inv, mul_inv]; ring
    have hexp_d := ((((hd1.sub hd2).sub hd3).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)).exp).const_mul c₀
    refine (hexp_d.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [v, gaussianTransportKolmogorov, c₀]
    simp only [Pi.sub_apply]
    rw [max_eq_left ht_pos.le]; ring
  refine
    { continuousOn_v := hv_cont.continuousOn
      contDiff_space := fun t _ ↦ by
        dsimp only [v, gaussianTransportKolmogorov]
        have hns : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖q.1‖ ^ 2) := by
          have hl : ∀ i : Fin d,
              ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ eucProj i q.1) :=
            fun i ↦ (eucProj i).contDiff.comp contDiff_fst
          rw [show (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖q.1‖ ^ 2) =
            fun q ↦ ∑ i : Fin d, eucProj i q.1 * eucProj i q.1 from
              funext fun q ↦ by rw [norm_sq_eq_sum_proj]; simp_rw [sq]]
          exact ContDiff.sum fun i _ ↦ (hl i).mul (hl i)
        exact contDiff_const.mul (ContDiff.exp (((contDiff_const.sub
          (hns.div_const _)).sub (((contDiff_snd.sub contDiff_const).pow 2).div_const _))))
      differentiableAt_time := fun t ht x y ↦ (htime_deriv t ht x y).differentiableAt
      continuousOn_deriv_time := by
        refine ContinuousOn.congr ?_ fun p hp ↦ (htime_deriv p.1 hp.1 p.2.1 p.2.2).deriv
        refine ContinuousOn.mul ?_ hv_cont.continuousOn
        refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
        · exact ((continuous_norm.pow 2).comp (continuous_fst.comp continuous_snd)
            ).continuousOn.div ((continuous_const.mul ((continuous_const.add
              continuous_fst).pow 2)).continuousOn) fun p hp ↦ by positivity [hp.1.1]
        · exact continuousOn_const.div ((continuous_const.mul
            (continuous_const.add continuous_fst)).continuousOn) fun p hp ↦ by
              positivity [hp.1.1]
        · exact (((continuous_snd.comp continuous_snd).sub continuous_fst).div_const T
            ).continuousOn
      continuousOn_deriv_obs := by
        refine ContinuousOn.congr ?_ fun p _ ↦ hobs_deriv p.1 p.2.1 p.2.2
        exact ((((continuous_snd.comp continuous_snd).sub continuous_fst).div_const T).neg.mul
          hv_cont).continuousOn
      continuousOn_deriv2_obs := by
        refine ContinuousOn.congr ?_ fun p _ ↦ hobs_deriv2 p.1 p.2.1 p.2.2
        exact ((((((continuous_snd.comp continuous_snd).sub continuous_fst).div_const T).pow 2
          ).sub continuous_const).mul hv_cont).continuousOn
      continuousOn_coordPartial := fun i ↦ by
        refine ContinuousOn.congr ?_ fun p _ ↦
          coordPartial_gaussianTransport T p.1 i p.2.1 p.2.2
        have hden : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
            1 + max p.1 (-1 / 2)) := continuous_const.add (continuous_fst.max continuous_const)
        exact (((((eucProj i).continuous.comp
          (continuous_fst.comp continuous_snd)).div hden fun p ↦ (one_add_max_pos p.1).ne'
          ).neg).mul hv_cont).continuousOn
      continuousOn_coordPartial2 := fun i j ↦ by
        refine ContinuousOn.congr ?_ fun p _ ↦ hcoord2 p.1 i j p.2.1 p.2.2
        have hden : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
            1 + max p.1 (-1 / 2)) := continuous_const.add (continuous_fst.max continuous_const)
        have hnum : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
            p.2.1.ofLp i * p.2.1.ofLp j) :=
          (((eucProj i).continuous.comp (continuous_fst.comp continuous_snd)).mul
            ((eucProj j).continuous.comp (continuous_fst.comp continuous_snd)))
        have hsub_term : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
            if i = j then 1 / (1 + max p.1 (-1 / 2)) else 0) := by
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte]
            exact continuous_const.div hden fun p ↦ (one_add_max_pos p.1).ne'
          · simp only [hij, ↓reduceIte]; exact continuous_const
        exact (((hnum.div (hden.pow 2) fun p ↦ pow_ne_zero 2 (one_add_max_pos p.1).ne').sub
          hsub_term).mul hv_cont).continuousOn
      continuousOn_mixed_partial := fun i ↦ by
        refine ContinuousOn.congr ?_ fun p _ ↦ hmixed p.1 i p.2.1 p.2.2
        have hden : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
            1 + max p.1 (-1 / 2)) := continuous_const.add (continuous_fst.max continuous_const)
        exact (((((eucProj i).continuous.comp
          (continuous_fst.comp continuous_snd)).div hden fun p ↦ (one_add_max_pos p.1).ne').mul
          (((continuous_snd.comp continuous_snd).sub continuous_fst).div_const T)).mul
          hv_cont).continuousOn
      quad_growth := ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2), by positivity, fun t ht x y ↦ by
        have ht_max : max t (-1 / 2) = t := max_eq_left (by linarith [ht.1])
        have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith [ht.1])
        have hexp_arg : -(d : ℝ) / 2 * Real.log (1 + max t (-1 / 2)) -
            ‖x‖ ^ 2 / (2 * (1 + max t (-1 / 2))) - (y - t) ^ 2 / (2 * T) ≤ 0 := by
          rw [ht_max]
          have h1 : 0 ≤ (d : ℝ) / 2 * Real.log (1 + t) := by positivity
          have h2 : 0 ≤ ‖x‖ ^ 2 / (2 * (1 + t)) :=
            div_nonneg (sq_nonneg _) (by linarith [ht.1])
          have h3 : 0 ≤ (y - t) ^ 2 / (2 * T) := div_nonneg (sq_nonneg _) (by positivity)
          linarith
        dsimp only [v, gaussianTransportKolmogorov]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), Real.abs_exp]
        exact (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr hexp_arg)).trans
          (le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg ‖x‖, sq_nonneg y]))⟩
      pde := fun t ht x y ↦ by
        rw [(htime_deriv t ht x y).deriv, hobs_deriv]
        have ht_max : max t (-1 / 2) = t := max_eq_left (by linarith [ht.1])
        have hs_pos : 0 < 1 + t := by linarith [ht.1]
        have ha_one : ∀ z, diffusionMatrix σ z = 1 := fun _ ↦ by rw [diffusionMatrix_def]; simp [σ]
        have haij : ∀ i j, (fun z ↦ diffusionMatrix σ z i j) =
            fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i j := fun _ _ ↦ funext fun z ↦ by rw [ha_one z]
        have hadj_b : adjointDrift b σ x = 0 := by
          ext i; rw [adjointDrift_apply]
          simp_rw [haij i]
          simp [b]
        have hadj_c : adjointPotential b σ x = 0 := by
          rw [adjointPotential_apply]
          simp_rw [haij]
          simp [b]
        rw [formalAdjoint_eq_principalAdjoint_add, principalAdjoint_apply, hadj_b, hadj_c, ha_one]
        have hlap : (∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
            coordPartial i (coordPartial j (fun z ↦ v t z y)) x) =
            (‖x‖ ^ 2 / (1 + t) ^ 2 - (d : ℝ) / (1 + t)) * v t x y := by
          have hdiag : ∀ i : Fin d, (∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
              coordPartial i (coordPartial j (fun z ↦ v t z y)) x) =
              (x.ofLp i ^ 2 / (1 + t) ^ 2 - 1 / (1 + t)) * v t x y := fun i ↦ by
            rw [Finset.sum_eq_single i
                (fun j _ hji ↦ by simp [hji.symm])
                (fun hi ↦ absurd (Finset.mem_univ i) hi),
              Matrix.one_apply_eq, one_mul, hcoord2, ht_max, ← sq]
            simp only [↓reduceIte]
          simp_rw [hdiag, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hns : ∑ i : Fin d, x.ofLp i ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
          rw [hns, mul_one]
        have hzero_sum : (∑ i : Fin d,
            (0 : EuclideanSpace ℝ (Fin d)).ofLp i * coordPartial i (fun z ↦ v t z y) x) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp
        rw [hlap, hzero_sum]
        field_simp [hs_pos.ne', hT.ne']; ring
      init := fun x y ↦ by
        dsimp only [v, gaussianTransportKolmogorov, u₀]
        rw [max_eq_left (by norm_num : (-1 / 2 : ℝ) ≤ 0), add_zero, Real.log_one, mul_zero,
          zero_sub, mul_one, sub_zero, sub_eq_add_neg, Real.exp_add, ← mul_assoc]
        simp only [neg_div] }

/-- **Joint non-degenerate intended-domain witness for Theorem 1.3 and Remark 1.4** in every
dimension `d ≥ 1`: exhibits coefficients `(b, σ, u₀, h)` with `u₀ > 0`, `∫ u₀ = 1`, and `h ≠ 0`, a
canonical `FilteringSystem`, a jointly measurable weak Zakai SPDE solution `u`, and an explicit
smooth Kolmogorov Cauchy solution `v` jointly satisfying every hypothesis and the conclusions of
both `zakai_condExp_given_obsIncrement` and `zakai_smallTime_kolmogorov_approx`. -/
theorem exists_main_theorem_witness {d : ℕ} (hd : 0 < d) (y₀ : ℝ) {T : ℝ≥0}
    (hT0 : 0 < T) (hT1 : (T : ℝ) < 1) {K q : ℝ} (hK : 0 < K) (hq : 1 ≤ q) :
    ∃ (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (u₀ h : EuclideanSpace ℝ (Fin d) → ℝ)
      (sys : FilteringSystem d
        (MultiWienerSpace (Fin (d + 1)) × EuclideanSpace ℝ (Fin d))
        (canonicalFilteringMeasure u₀) b σ u₀ h y₀)
      (u : ℝ≥0 → EuclideanSpace ℝ (Fin d) →
        (MultiWienerSpace (Fin (d + 1)) × EuclideanSpace ℝ (Fin d)) → ℝ)
      (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (L M q₁ q₂ : ℝ),
      (∀ x, 0 < u₀ x) ∧ ∫ x, u₀ x = 1 ∧ h ≠ 0 ∧
      IsMeasurableZakaiSPDESolution sys.obsFiltration sys.obsCentered sys.girsanovProb
        sys.hY_obsFiltration b σ u₀ h u ∧
      IsKolmogorovCauchySolution b σ u₀ h (T : ℝ) v ∧
      IsObservationLipschitzConst h L ∧ IsAdjointGrowthConst b σ M ∧
      1 ≤ q₁ ∧ 1 ≤ q₂ ∧ 1 / q₁ + 1 / q₂ = 1 / q ∧
      (∀ x, sys.girsanovProb[u T x |
          MeasurableSpace.comap (fun ω ↦ sys.observationProcess T ω - y₀) inferInstance]
        =ᵐ[sys.girsanovProb]
        fun ω ↦ Real.exp ((sys.observationProcess T ω - y₀) ^ 2 / (2 * (T : ℝ))) *
          v (T : ℝ) x (sys.observationProcess T ω - y₀)) ∧
      sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦
        (∫ ω, |u T x ω - Real.exp ((sys.observationProcess T ω - y₀) ^ 2 / (2 * (T : ℝ))) *
            v (T : ℝ) x (sys.observationProcess T ω - y₀)| ^ q ∂sys.girsanovProb) ^ (1 / q)) ''
        {x | ‖x‖ ≤ K}) ≤
        approxConstant (linfNorm u₀) (linfNorm (adjointPotential b σ)) (linfNorm h)
          M L K (T : ℝ) q₁ q₂ * (T : ℝ) := by
  let _ := hd
  let b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  let σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ 1
  let u₀_g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  have hc_pos : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hu₀_g_pos : ∀ x, 0 < u₀_g x := fun x ↦ mul_pos hc_pos (Real.exp_pos _)
  let g₁ : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hexp_pt : ∀ x : EuclideanSpace ℝ (Fin d),
      Real.exp (-‖x‖ ^ 2 / 2) = ∏ i : Fin d, g₁ (e x i) := fun x ↦ by
    simp only [e, MeasurableEquiv.coe_toLp_symm, g₁, ← Real.exp_sum]; congr 1
    rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs, neg_div, div_eq_mul_inv,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hu₀_g_int : Integrable u₀_g volume ∧ ∫ x, u₀_g x = 1 := by
    refine ⟨(((hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by norm_num))).congr
      (.of_forall fun x ↦ (hexp_pt x).symm)).const_mul _, ?_⟩
    change ∫ x, (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) = 1
    simp_rw [integral_const_mul, hexp_pt]
    rw [hmp.integral_comp' (fun y : Fin d → ℝ ↦ ∏ i, g₁ (y i)),
      integral_fintype_prod_volume_eq_pow g₁, Fintype.card_fin,
      show ∫ t : ℝ, g₁ t = (2 * Real.pi) ^ (1 / 2 : ℝ) by
        dsimp only [g₁]; rw [integral_gaussian (1 / 2),
          show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sqrt_eq_rpow],
      ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) d, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity), show -(d : ℝ) / 2 + 1 / 2 * (d : ℝ) = 0 by ring,
      Real.rpow_zero]
  have h_t2_g1 : Integrable (fun t : ℝ ↦ t ^ 2 * g₁ t) volume := by
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 4).mono'
      (by fun_prop) (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (t ^ 2 / 4)] :
        t ^ 2 ≤ 4 * Real.exp (t ^ 2 / 4)) (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have h_l2 : Integrable (fun x ↦ ‖x‖ ^ 2 * u₀_g x) volume := by
    have hterm (i : Fin d) : Integrable (fun x ↦ (x.ofLp i) ^ 2 * u₀_g x) volume := by
      let fac (j : Fin d) (t : ℝ) : ℝ := if j = i then t ^ 2 * g₁ t else g₁ t
      have heq : (fun x ↦ (x.ofLp i) ^ 2 * u₀_g x) =
          fun x ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∏ j, fac j (e x j) := by
        ext x; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [fac, ↓reduceIte, mul_assoc]
        rw [Finset.prod_congr rfl fun j hj ↦
            ite_eq_right_iff.mpr fun hji ↦ False.elim ((Finset.mem_erase.mp hj).1 hji),
          Finset.mul_prod_erase Finset.univ (fun j ↦ g₁ (e x j)) (Finset.mem_univ i),
          ← hexp_pt x]
        dsimp [u₀_g, e]; ring
      rw [heq]; refine Integrable.const_mul ((hmp.integrable_comp_emb e.measurableEmbedding).mpr
        (Integrable.fintype_prod fun j ↦ ?_)) _
      by_cases hij : j = i
      · subst hij; simpa [fac] using h_t2_g1
      · simpa [fac, hij, g₁] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (fun x ↦ ‖x‖ ^ 2 * u₀_g x) = fun x ↦ ∑ i, (x.ofLp i) ^ 2 * u₀_g x by
      ext x; rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs, Finset.sum_mul]]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hterm i
  have ha_const : ∀ x, diffusionMatrix σ x = 1 := fun _ ↦ by rw [diffusionMatrix_def]; simp [σ]
  have haij : ∀ i j, (fun y ↦ diffusionMatrix σ y i j) =
      fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i j := fun _ _ ↦ funext fun _ ↦ by rw [ha_const]
  have hA : Assumption1 d b σ u₀_g h :=
    { elliptic := ⟨1 / 2, 2, (isUniformlyElliptic_iff _ _ _).mpr ⟨by norm_num, by norm_num,
        fun x z ↦ by
          rw [show (∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * z.ofLp i * z.ofLp j) =
              ∑ i : Fin d, z.ofLp i ^ 2 by
            rw [ha_const x]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.one_apply, sq]]
          have hsq_nn : 0 ≤ ∑ i : Fin d, z.ofLp i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          exact ⟨by linarith, by linarith⟩⟩⟩
      b_contDiff := fun _ ↦ contDiff_const
      a_contDiff := fun i j ↦ by rw [haij i j]; exact contDiff_const
      coeff_bdd := ⟨1, zero_le_one, fun x ↦ ⟨fun _ ↦ by simp [b],
        fun i j ↦ ⟨by rw [ha_const x]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij],
          by rw [haij i j]; simp⟩⟩⟩
      σ_lipschitz := ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [σ]⟩
      u₀_meas := by dsimp [u₀_g]; fun_prop
      u₀_nonneg := fun x ↦ (hu₀_g_pos x).le
      u₀_bdd := ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2), hc_pos.le, fun x ↦ by
        rw [abs_of_pos (hu₀_g_pos x)]
        exact (mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])) hc_pos.le).trans_eq (mul_one _)⟩
      u₀_integral_one := hu₀_g_int
      h_bdd := ⟨1, zero_le_one, fun _ ↦ by simp [h]⟩
      h_lipschitz := ⟨0, le_rfl, fun _ _ ↦ by simp [h]⟩ }
  let sys := canonicalFilteringSystem hA h_l2 y₀
  obtain ⟨u, hu⟩ := sys.exists_obsFiltration_zakai_solution
  obtain ⟨L, hL⟩ := exists_lipschitz_const hA
  obtain ⟨M, hM⟩ := exists_growth_const hA
  have hT_real : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT0
  let v := gaussianTransportKolmogorov d (T : ℝ)
  have hv := isKolmogorovCauchySolution_gaussianTransport d hT_real
  let q₁ := 2 * q
  let q₂ := 2 * q
  have hq₁ : 1 ≤ q₁ := by dsimp [q₁]; linarith
  have hq₂ : 1 ≤ q₂ := by dsimp [q₂]; linarith
  have hholder : 1 / q₁ + 1 / q₂ = 1 / q := by
    dsimp [q₁, q₂]; field_simp [(zero_lt_one.trans_le hq).ne']; ring
  have hh_ne : h ≠ 0 := fun hh0 ↦ by simpa [h] using congrFun hh0 0
  refine ⟨b, σ, u₀_g, h, sys, u, v, L, M, q₁, q₂, hu₀_g_pos, hu₀_g_int.2, hh_ne, hu, hv, hL, hM,
    hq₁, hq₂, hholder, fun x ↦ zakai_condExp_given_obsIncrement sys sys.hY_obsFiltration hu
      hT0 (NNReal.coe_le_coe.mp hT1.le) hv x,
    (zakai_smallTime_kolmogorov_approx sys sys.hY_obsFiltration hu hT0 hT1 hv hL hM
      hq hq₁ hq₂ hholder hK).2⟩

end IntendedDomainWitness

end Papers.arxiv_2105_12416
