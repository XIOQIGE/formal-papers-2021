module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Sibisi, "A Cluster Model for Growth
   of Random Trees", arXiv:2106.06779, https://arxiv.org/abs/2106.06779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06779.LaplaceConvolution
public import TauCeti.Probability.Distributions.Dirichlet.Density
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Normalized Proportions on the Simplex and Main Theorem

This module formalizes Section 3 (`sec:maintheorem`) of Nomvelo Karabo Sibisi,
*"A Cluster Model for Growth of Random Trees"* (`arXiv:2106.06779`).

## Main declarations

- `Papers.arxiv_2106_06779.normalizedJointLaw`: the multivariate distribution
  `\mathscr{P}(f_1,\dots,f_n)` on the standard simplex in `EuclideanSpace ℝ ι`, obtained by
  normalizing independent coordinates `X_i \sim f_i` by their sum.
- `Papers.arxiv_2106_06779.normalizedChartDensityReal` and `normalizedChartPDF`: the density
  of `\mathscr{P}(f_1,\dots,f_n)` in the chart dropping coordinate `i_0` (`thm:jointprob`).
- `Papers.arxiv_2106_06779.normalizedJointLaw_eq_map_withDensity_chart`: proof of Theorem 3
  (`thm:jointprob`) identifying `normalizedJointLaw f` with the chart pushforward of Lebesgue
  measure weighted by `normalizedChartDensityReal f i₀`.
- `Papers.arxiv_2106_06779.normalizedMarginalDensityReal` and `normalizedMarginalPDF`: the
  one-dimensional marginal density `p_i \mapsto \int_0^\infty z f_i(zp_i) f_{(i)}(z(1-p_i))\,dz`
  (`cor:marginal`).
- `Papers.arxiv_2106_06779.map_eval_normalizedJointLaw` and
  `marginalize_normalizedChartDensityReal_eq`: proofs of Corollary 3.1 (`cor:marginal`).
- `Papers.arxiv_2106_06779.hasLaw_dirichletNormalize_of_iIndepFun`: verification of the
  normalization sampling algorithm (`Cluster_Final.tex:792-809`).

## Source correspondence

- `Cluster_Final.tex:676-687`, `790`: `normalizedJointLaw`, `ae_pos_normalizedJointLaw`,
  `ae_mem_stdSimplex_normalizedJointLaw`, `ae_sum_eq_one_normalizedJointLaw`.
- `Cluster_Final.tex:693-704`, `723-752` (`thm:jointprob`, `eq:jointprob`):
  `normalizedChartDensityReal`, `normalizedChartPDF`,
  `normalizedChart_integrand_eq_inv_mul_prod`, `normalizedJointLaw_eq_map_withDensity_chart`.
- `Cluster_Final.tex:706-719`, `754-775` (`cor:marginal`, `eq:marginal`):
  `normalizedMarginalDensityReal`, `normalizedMarginalPDF`, `map_eval_normalizedJointLaw`,
  `marginalize_normalizedChartDensityReal_eq`.
- `Cluster_Final.tex:792-809` (Sampling box): `hasLaw_dirichletNormalize_of_iIndepFun`.

## Formalization Notes

None for Section 3.
-/

public section

namespace Papers.arxiv_2106_06779

open Convexity MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Normalized joint law on the simplex -/

section JointLaw

variable {ι : Type*} [Fintype ι]

/-- The joint distribution `\mathscr{P}(f_1, \dots, f_n)` on `EuclideanSpace ℝ ι`, defined by
drawing independent coordinates `X_i \sim \mathrm{supportPosDensity}(f_i)` and normalizing
`p_i = X_i / \sum_j X_j` (`Cluster_Final.tex:676-687`, `790`). -/
noncomputable def normalizedJointLaw (f : ι → ℝ → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (Measure.pi fun i ↦ supportPosDensity (f i)).map dirichletNormalize

/-- Definitional unfolding lemma for `normalizedJointLaw`. -/
theorem normalizedJointLaw_def (f : ι → ℝ → ℝ) :
    normalizedJointLaw f = (Measure.pi fun i ↦ supportPosDensity (f i)).map dirichletNormalize := by
  rfl

/-- Almost every point drawn from a finite product of `supportPosDensity` measures has strictly
positive coordinates. -/
theorem ae_pos_pi_supportPosDensity {f : ι → ℝ → ℝ}
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ))) :
    ∀ᵐ x ∂Measure.pi (fun i ↦ supportPosDensity (f i)), ∀ i, 0 < x i := by
  let _ (i : ι) : IsFiniteMeasure (supportPosDensity (f i)) :=
    isFiniteMeasure_supportPosDensity (hf_nn i) (hf_int i)
  exact ae_all_iff.mpr fun i ↦
    Measure.tendsto_eval_ae_ae.eventually (ae_pos_supportPosDensity (f i))

/-- Almost every point drawn from a nonempty finite product of `supportPosDensity` measures has
strictly positive coordinate sum. -/
theorem ae_pos_sum_pi_supportPosDensity [Nonempty ι] {f : ι → ℝ → ℝ}
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ))) :
    ∀ᵐ x ∂Measure.pi (fun i ↦ supportPosDensity (f i)), 0 < ∑ i, x i := by
  filter_upwards [ae_pos_pi_supportPosDensity hf_nn hf_int] with x hx
  exact Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty

/-- `normalizedJointLaw f` is a probability measure whenever each `f i` is a nonnegative
normalized density on `(0, \infty)`. -/
theorem isProbabilityMeasure_normalizedJointLaw {f : ι → ℝ → ℝ}
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hf_tot : ∀ i, ∫ x in Ioi (0 : ℝ), f i x = 1) :
    IsProbabilityMeasure (normalizedJointLaw f) := by
  let _ (i : ι) : IsProbabilityMeasure (supportPosDensity (f i)) :=
    isProbabilityMeasure_supportPosDensity (hf_nn i) (hf_tot i) (hf_int i)
  rw [normalizedJointLaw_def]
  infer_instance

/-- Every coordinate of `normalizedJointLaw f` is almost surely strictly positive when
`[Nonempty ι]`. -/
theorem ae_pos_normalizedJointLaw [Nonempty ι] {f : ι → ℝ → ℝ}
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hf_tot : ∀ i, ∫ x in Ioi (0 : ℝ), f i x = 1) :
    ∀ᵐ p ∂normalizedJointLaw f, ∀ i, 0 < p i := by
  let _ (i : ι) : IsProbabilityMeasure (supportPosDensity (f i)) :=
    isProbabilityMeasure_supportPosDensity (hf_nn i) (hf_tot i) (hf_int i)
  rw [normalizedJointLaw_def, ae_map_iff measurable_dirichletNormalize.aemeasurable]
  · filter_upwards [ae_pos_pi_supportPosDensity hf_nn hf_int,
      ae_pos_sum_pi_supportPosDensity hf_nn hf_int] with x hx hsum i
    rw [dirichletNormalize_apply]
    exact div_pos (hx i) hsum
  · have hset : {p : EuclideanSpace ℝ ι | ∀ i, 0 < p i} =
        ⋂ i : ι, {p : EuclideanSpace ℝ ι | 0 < p i} := by
      ext p; simp
    rw [hset]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable

/-- `normalizedJointLaw f` is concentrated on the standard simplex. -/
theorem ae_mem_stdSimplex_normalizedJointLaw [Nonempty ι] {f : ι → ℝ → ℝ}
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hf_tot : ∀ i, ∫ x in Ioi (0 : ℝ), f i x = 1) :
    ∀ᵐ p ∂normalizedJointLaw f,
      (EuclideanSpace.equiv ι ℝ) p ∈
        Set.range (fun q : StdSimplex ℝ ι ↦ (q.weights : ι → ℝ)) := by
  let _ (i : ι) : IsProbabilityMeasure (supportPosDensity (f i)) :=
    isProbabilityMeasure_supportPosDensity (hf_nn i) (hf_tot i) (hf_int i)
  rw [normalizedJointLaw_def, ae_map_iff measurable_dirichletNormalize.aemeasurable]
  · filter_upwards [ae_pos_pi_supportPosDensity hf_nn hf_int,
      ae_pos_sum_pi_supportPosDensity hf_nn hf_int] with x hx hsum
    exact dirichletNormalize_mem_stdSimplex (fun i ↦ (hx i).le) hsum.ne'
  · have hcl : IsClosed (Set.range (fun q : StdSimplex ℝ ι ↦ (q.weights : ι → ℝ))) :=
      (StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ ι).isClosed_range
    exact hcl.measurableSet.preimage (EuclideanSpace.equiv ι ℝ).continuous.measurable

/-- The coordinates of a draw from `normalizedJointLaw f` sum to `1` almost surely. -/
theorem ae_sum_eq_one_normalizedJointLaw [Nonempty ι] {f : ι → ℝ → ℝ}
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hf_tot : ∀ i, ∫ x in Ioi (0 : ℝ), f i x = 1) :
    ∀ᵐ p ∂normalizedJointLaw f, ∑ i, p i = 1 := by
  filter_upwards [ae_mem_stdSimplex_normalizedJointLaw hf_nn hf_int hf_tot] with p ⟨q, hq⟩
  have hqp : ∀ i, p i = q.weights i := fun i ↦ (congrFun hq i).symm
  simp [hqp]

/-- **Sampling algorithm (`Cluster_Final.tex:792-809`)**: independent random variables `X i` with
laws `supportPosDensity (f i)`, normalized by their sum, follow `normalizedJointLaw f`. -/
theorem hasLaw_dirichletNormalize_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {f : ι → ℝ → ℝ}
    (hindep : iIndepFun X P)
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hf_tot : ∀ i, ∫ x in Ioi (0 : ℝ), f i x = 1)
    (hlaw : ∀ i, HasLaw (X i) (supportPosDensity (f i)) P) :
    HasLaw (fun ω ↦ dirichletNormalize (fun i ↦ X i ω)) (normalizedJointLaw f) P := by
  let _ (i : ι) : IsProbabilityMeasure (supportPosDensity (f i)) :=
    isProbabilityMeasure_supportPosDensity (hf_nn i) (hf_tot i) (hf_int i)
  exact (hasLaw_map measurable_dirichletNormalize.aemeasurable).comp (hindep.hasLaw_pi hlaw)

end JointLaw

/-! ### Theorem 3 (`thm:jointprob`): Joint density on the simplex chart -/

section Theorem3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-valued density of `normalizedJointLaw f` in the chart dropping coordinate `i₀`
(`thm:jointprob`, `eq:jointprob`):
`y ↦ \int_0^\infty z^{n-1} \prod_{i \in \iota} f_i(z p_i)\,dz` for `y ∈ dirichletChartRegion i₀`,
and `0` outside. -/
noncomputable def normalizedChartDensityReal (f : ι → ℝ → ℝ) (i₀ : ι)
    (y : {i // i ≠ i₀} → ℝ) : ℝ :=
  (dirichletChartRegion i₀).indicator (fun y ↦ ∫ z in Ioi (0 : ℝ),
    z ^ Fintype.card {i // i ≠ i₀} * ∏ i : ι, f i (z * dirichletChart i₀ y i)) y

/-- Definitional unfolding lemma for `normalizedChartDensityReal`. -/
theorem normalizedChartDensityReal_def (f : ι → ℝ → ℝ) (i₀ : ι) (y : {i // i ≠ i₀} → ℝ) :
    normalizedChartDensityReal f i₀ y =
      (dirichletChartRegion i₀).indicator (fun y ↦ ∫ z in Ioi (0 : ℝ),
        z ^ Fintype.card {i // i ≠ i₀} * ∏ i : ι, f i (z * dirichletChart i₀ y i)) y := by
  rfl

/-- Outside `dirichletChartRegion i₀`, `normalizedChartDensityReal f i₀ y = 0`. -/
@[simp]
theorem normalizedChartDensityReal_of_notMem (f : ι → ℝ → ℝ) (i₀ : ι)
    {y : {i // i ≠ i₀} → ℝ} (hy : y ∉ dirichletChartRegion i₀) :
    normalizedChartDensityReal f i₀ y = 0 := by
  rw [normalizedChartDensityReal_def, indicator_of_notMem hy]

/-- On `dirichletChartRegion i₀`, `normalizedChartDensityReal f i₀ y` is the half-line integral. -/
theorem normalizedChartDensityReal_of_mem (f : ι → ℝ → ℝ) (i₀ : ι)
    {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ dirichletChartRegion i₀) :
    normalizedChartDensityReal f i₀ y =
      ∫ z in Ioi (0 : ℝ),
        z ^ Fintype.card {i // i ≠ i₀} * ∏ i : ι, f i (z * dirichletChart i₀ y i) := by
  rw [normalizedChartDensityReal_def, indicator_of_mem hy]

/-- Extended-real density of `normalizedJointLaw f` in the chart dropping coordinate `i₀`. -/
noncomputable def normalizedChartPDF (f : ι → ℝ → ℝ) (i₀ : ι)
    (y : {i // i ≠ i₀} → ℝ) : ℝ≥0∞ :=
  (dirichletChartRegion i₀).indicator (fun y ↦ ∫⁻ z in Ioi (0 : ℝ),
    ENNReal.ofReal (z ^ Fintype.card {i // i ≠ i₀} * ∏ i : ι, f i (z * dirichletChart i₀ y i))) y

/-- Definitional unfolding lemma for `normalizedChartPDF`. -/
theorem normalizedChartPDF_def (f : ι → ℝ → ℝ) (i₀ : ι) (y : {i // i ≠ i₀} → ℝ) :
    normalizedChartPDF f i₀ y =
      (dirichletChartRegion i₀).indicator (fun y ↦ ∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal (z ^ Fintype.card {i // i ≠ i₀} *
          ∏ i : ι, f i (z * dirichletChart i₀ y i))) y := by
  rfl

/-- Outside `dirichletChartRegion i₀`, `normalizedChartPDF f i₀ y = 0`. -/
@[simp]
theorem normalizedChartPDF_of_notMem (f : ι → ℝ → ℝ) (i₀ : ι)
    {y : {i // i ≠ i₀} → ℝ} (hy : y ∉ dirichletChartRegion i₀) :
    normalizedChartPDF f i₀ y = 0 := by
  rw [normalizedChartPDF_def, indicator_of_notMem hy]

/-- On `dirichletChartRegion i₀`, `normalizedChartPDF f i₀ y` equals `ENNReal.ofReal` of the real
chart density whenever the radial integral is finite. -/
theorem normalizedChartPDF_of_mem_eq_ofReal {f : ι → ℝ → ℝ} (i₀ : ι)
    {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ dirichletChartRegion i₀)
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hint : IntegrableOn
      (fun z : ℝ ↦ z ^ Fintype.card {i // i ≠ i₀} * ∏ i : ι, f i (z * dirichletChart i₀ y i))
      (Ioi (0 : ℝ))) :
    normalizedChartPDF f i₀ y = ENNReal.ofReal (normalizedChartDensityReal f i₀ y) := by
  rw [normalizedChartPDF_def, indicator_of_mem hy, normalizedChartDensityReal_of_mem f i₀ hy]
  refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  refine mul_nonneg (pow_nonneg hz.le _) (Finset.prod_nonneg fun i _ ↦ ?_)
  exact hf_nn i _ (mul_pos hz (dirichletChart_pos hy i))

/-- Algebraic equivalence between the two forms of the integrand in Theorem 3
(`Cluster_Final.tex:698-699`):
`z^{n-1} \prod_i f_i(z p_i) = z^{-1} \prod_i (z f_i(z p_i))` for `z ≠ 0`. -/
theorem normalizedChart_integrand_eq_inv_mul_prod (f : ι → ℝ → ℝ) (i₀ : ι)
    (p : EuclideanSpace ℝ ι) {z : ℝ} (hz : z ≠ 0) :
    z ^ Fintype.card {i // i ≠ i₀} * ∏ i : ι, f i (z * p i) =
      z⁻¹ * ∏ i : ι, z * f i (z * p i) := by
  have h1 : Fintype.card {i : ι // i = i₀} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨i₀, rfl⟩, fun ⟨j, hj⟩ ↦ Subtype.ext hj⟩
  have hsub : Fintype.card {i // i ≠ i₀} = Fintype.card ι - 1 := by
    simp [Fintype.card_subtype_compl]
  have _ : Nonempty ι := ⟨i₀⟩
  have hcard : Fintype.card ι = Fintype.card {i // i ≠ i₀} + 1 := by
    rw [hsub, Nat.sub_add_cancel (Fintype.card_pos (α := ι))]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard, pow_succ',
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

private noncomputable def splitPosPDF (f : ι → ℝ → ℝ) (i₀ : ι)
    (z : ℝ × ({i // i ≠ i₀} → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < z.1 then f i₀ z.1 else 0) *
    ∏ j : {i // i ≠ i₀}, ENNReal.ofReal (if 0 < z.2 j then f j.1 (z.2 j) else 0)

private noncomputable def chartSourcePDF (f : ι → ℝ → ℝ) (i₀ : ι)
    (z : ℝ × ({i // i ≠ i₀} → ℝ)) : ℝ≥0∞ :=
  (dirichletUnchartSource i₀).indicator (fun z ↦
    ENNReal.ofReal (z.1 ^ Fintype.card {i // i ≠ i₀} *
      ∏ i : ι, f i (z.1 * dirichletChart i₀ z.2 i))) z

private lemma measurable_chartSourcePDF {f : ι → ℝ → ℝ} (hf_meas : ∀ i, Measurable (f i))
    (i₀ : ι) : Measurable (chartSourcePDF f i₀) := by
  refine Measurable.indicator ?_ (measurableSet_dirichletUnchartSource i₀)
  refine ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const _).mul ?_)
  refine Finset.measurable_prod _ fun i _ ↦ (hf_meas i).comp (measurable_fst.mul ?_)
  exact (continuous_apply i).measurable.comp
    ((EuclideanSpace.equiv ι ℝ).continuous.measurable.comp
      (measurable_dirichletChart.comp measurable_snd))

/-- Measurability of `normalizedChartPDF f i₀`. -/
theorem measurable_normalizedChartPDF {f : ι → ℝ → ℝ} (hf_meas : ∀ i, Measurable (f i))
    (i₀ : ι) : Measurable (normalizedChartPDF f i₀) := by
  have hprod_meas : Measurable (fun z : ℝ × ({i // i ≠ i₀} → ℝ) ↦
      (Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ Fintype.card {i // i ≠ i₀} *
        ∏ i : ι, f i (r * dirichletChart i₀ z.2 i))) z.1) := by
    refine Measurable.indicator ?_ (measurableSet_Ioi.preimage measurable_fst)
    refine ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const _).mul ?_)
    refine Finset.measurable_prod _ fun i _ ↦ (hf_meas i).comp (measurable_fst.mul ?_)
    exact (continuous_apply i).measurable.comp
      ((EuclideanSpace.equiv ι ℝ).continuous.measurable.comp
        (measurable_dirichletChart.comp measurable_snd))
  have hint_meas : Measurable (fun y : {i // i ≠ i₀} → ℝ ↦
      ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z ^ Fintype.card {i // i ≠ i₀} *
        ∏ i : ι, f i (z * dirichletChart i₀ y i))) := by
    have h_eq : (fun y : {i // i ≠ i₀} → ℝ ↦ ∫⁻ z in Ioi (0 : ℝ),
          ENNReal.ofReal (z ^ Fintype.card {i // i ≠ i₀} *
            ∏ i : ι, f i (z * dirichletChart i₀ y i))) =
        fun y ↦ ∫⁻ z : ℝ, (Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal
          (r ^ Fintype.card {i // i ≠ i₀} * ∏ i : ι, f i (r * dirichletChart i₀ y i))) z := by
      ext y
      rw [← lintegral_indicator measurableSet_Ioi]
    rw [h_eq]
    exact hprod_meas.lintegral_prod_left'
  exact hint_meas.indicator (measurableSet_dirichletChartRegion i₀)

private lemma prod_supportPosDensity_eq_withDensity {f : ι → ℝ → ℝ}
    (hf_meas : ∀ i, Measurable (f i)) (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ))) (i₀ : ι) :
    (supportPosDensity (f i₀)).prod
        (Measure.pi fun j : {i // i ≠ i₀} ↦ supportPosDensity (f j.1)) =
      volume.withDensity (splitPosPDF f i₀) := by
  let _ (i : ι) : IsFiniteMeasure (supportPosDensity (f i)) :=
    isFiniteMeasure_supportPosDensity (hf_nn i) (hf_int i)
  let _ : SigmaFinite (supportPosDensity (f i₀)) := inferInstance
  let _ (j : {i // i ≠ i₀}) : SigmaFinite (supportPosDensity (f j.1)) := inferInstance
  let g (i : ι) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (if 0 < x then f i x else 0)
  have hg_meas (i : ι) : Measurable (g i) :=
    ENNReal.measurable_ofReal.comp ((hf_meas i).ite measurableSet_Ioi measurable_const)
  have hpi : (Measure.pi fun j : {i // i ≠ i₀} ↦ supportPosDensity (f j.1)) =
      (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
        fun x ↦ ∏ j : {i // i ≠ i₀}, g j.1 (x j) := by
    have hfac : (fun j : {i // i ≠ i₀} ↦ supportPosDensity (f j.1)) =
        fun j : {i // i ≠ i₀} ↦ (volume : Measure ℝ).withDensity (g j.1) := by
      ext1 j
      exact supportPosDensity_eq_withDensity_ite (f j.1)
    rw [hfac, volume_pi]
    have _ (j : {i // i ≠ i₀}) : SigmaFinite ((volume : Measure ℝ).withDensity (g j.1)) := by
      rw [← supportPosDensity_eq_withDensity_ite]
      infer_instance
    exact TauCeti.pi_withDensity (fun _ ↦ (volume : Measure ℝ)) fun j ↦ hg_meas j.1
  rw [supportPosDensity_eq_withDensity_ite (f i₀), hpi,
    prod_withDensity (hg_meas i₀)
      (Finset.measurable_prod _ fun j _ ↦ (hg_meas j.1).comp (measurable_pi_apply j)),
    ← Measure.volume_eq_prod]
  rfl

private lemma dirichletUnchart_chartSource_density {f : ι → ℝ → ℝ}
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x) (i₀ : ι)
    {z : ℝ × ({i // i ≠ i₀} → ℝ)} (hz : z ∈ dirichletUnchartSource i₀) :
    ENNReal.ofReal (z.1 ^ Fintype.card {i // i ≠ i₀}) *
        splitPosPDF f i₀ (dirichletUnchart i₀ z) = chartSourcePDF f i₀ z := by
  have hz' := hz
  rw [mem_dirichletUnchartSource_iff] at hz'
  have hz1 : 0 < z.1 := hz'.1
  have hy : z.2 ∈ dirichletChartRegion i₀ := (mem_dirichletChartRegion_iff).mpr ⟨hz'.2.1, hz'.2.2⟩
  have hi0 : 0 < z.1 * dirichletChart i₀ z.2 i₀ :=
    mul_pos hz1 (dirichletChart_pos hy i₀)
  have hjpos : ∀ j : {i // i ≠ i₀}, 0 < z.1 * z.2 j := fun j ↦
    mul_pos hz1 (hz'.2.1 j)
  have hfi0_nn : 0 ≤ f i₀ (z.1 * dirichletChart i₀ z.2 i₀) := hf_nn i₀ _ hi0
  have hfj_nn : ∀ j : {i // i ≠ i₀}, 0 ≤ f j.1 (z.1 * dirichletChart i₀ z.2 j) := fun j ↦
    hf_nn j.1 _ (mul_pos hz1 (dirichletChart_pos hy j.1))
  have hprod_eq : (∏ j : {i // i ≠ i₀}, ENNReal.ofReal (if 0 < z.1 * z.2 j then
        f j.1 (z.1 * z.2 j) else 0)) =
      ∏ j : {i // i ≠ i₀}, ENNReal.ofReal (f j.1 (z.1 * dirichletChart i₀ z.2 j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ite_eq_left (hjpos j), dirichletChart_apply_coe]
  simp only [splitPosPDF, chartSourcePDF, indicator_of_mem hz, dirichletUnchart_fst,
    dirichletUnchart_snd_apply, ← dirichletChart_apply_self i₀ z.2, ite_eq_left hi0]
  rw [hprod_eq, ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hfj_nn j),
    ← ENNReal.ofReal_mul hfi0_nn, ← ENNReal.ofReal_mul (pow_nonneg hz1.le _)]
  congr 1
  have hsplit : (∏ i : ι, f i (z.1 * dirichletChart i₀ z.2 i)) =
      f i₀ (z.1 * dirichletChart i₀ z.2 i₀) *
        ∏ j : {i // i ≠ i₀}, f j.1 (z.1 * dirichletChart i₀ z.2 j.1) :=
    Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ f i (z.1 * dirichletChart i₀ z.2 i)) i₀
  rw [hsplit]

private lemma map_dirichletChartCoords_prod_supportPosDensity {f : ι → ℝ → ℝ}
    (hf_meas : ∀ i, Measurable (f i)) (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ))) (i₀ : ι) :
    ((supportPosDensity (f i₀)).prod
        (Measure.pi fun j : {i // i ≠ i₀} ↦ supportPosDensity (f j.1))).map
        (dirichletChartCoords i₀) =
      (volume.restrict (dirichletUnchartSource i₀)).withDensity (chartSourcePDF f i₀) := by
  let _ (i : ι) : IsFiniteMeasure (supportPosDensity (f i)) :=
    isFiniteMeasure_supportPosDensity (hf_nn i) (hf_int i)
  let _ : SigmaFinite (supportPosDensity (f i₀)) := inferInstance
  let _ (j : {i // i ≠ i₀}) : SigmaFinite (supportPosDensity (f j.1)) := inferInstance
  have hae_target : ∀ᵐ z ∂(supportPosDensity (f i₀)).prod
      (Measure.pi fun j : {i // i ≠ i₀} ↦ supportPosDensity (f j.1)),
      z ∈ dirichletUnchartTarget i₀ := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_dirichletUnchartTarget i₀)]
    filter_upwards [ae_pos_supportPosDensity (f i₀)] with s hs
    filter_upwards [ae_pos_pi_supportPosDensity (f := fun j : {i // i ≠ i₀} ↦ f j.1)
      (fun j ↦ hf_nn j.1) (fun j ↦ hf_int j.1)] with y hy
    exact (mem_dirichletUnchartTarget_iff).mpr ⟨hs, hy⟩
  have hsplitPDF_meas : Measurable (splitPosPDF f i₀) := by
    refine (ENNReal.measurable_ofReal.comp
      (((hf_meas i₀).ite measurableSet_Ioi measurable_const).comp measurable_fst)).mul ?_
    exact Finset.measurable_prod _ fun j _ ↦ ENNReal.measurable_ofReal.comp
      (((hf_meas j.1).ite measurableSet_Ioi measurable_const).comp
        ((measurable_pi_apply j).comp measurable_snd))
  have h_unchart : Measure.map (dirichletUnchart i₀)
      ((volume.restrict (dirichletUnchartSource i₀)).withDensity (chartSourcePDF f i₀)) =
      (supportPosDensity (f i₀)).prod
        (Measure.pi fun j : {i // i ≠ i₀} ↦ supportPosDensity (f j.1)) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae_target,
      prod_supportPosDensity_eq_withDensity hf_meas hf_nn hf_int i₀,
      restrict_withDensity (measurableSet_dirichletUnchartTarget i₀)]
    refine Measure.map_withDensity_eq_withDensity (measurable_dirichletUnchart i₀) (by fun_prop)
      hsplitPDF_meas (map_dirichletUnchart_withDensity i₀) ?_
    filter_upwards [ae_restrict_mem (measurableSet_dirichletUnchartSource i₀)] with z hz
    exact dirichletUnchart_chartSource_density hf_nn i₀ hz
  rw [← h_unchart,
    Measure.map_map (measurable_dirichletChartCoords i₀) (measurable_dirichletUnchart i₀)]
  calc
    Measure.map (dirichletChartCoords i₀ ∘ dirichletUnchart i₀)
        ((volume.restrict (dirichletUnchartSource i₀)).withDensity (chartSourcePDF f i₀))
      = Measure.map id
          ((volume.restrict (dirichletUnchartSource i₀)).withDensity (chartSourcePDF f i₀)) := by
        refine Measure.map_congr ?_
        filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
          (ae_restrict_mem (measurableSet_dirichletUnchartSource i₀))] with z hz
        exact dirichletChartCoords_dirichletUnchart hz
    _ = _ := Measure.map_id

/-- **Theorem 3 (`thm:jointprob`, `eq:jointprob`)**: for independent nonnegative coordinates with
densities `f : ι → ℝ → ℝ`, the normalized distribution `normalizedJointLaw f` on the simplex
is the image under `dirichletChart i₀` of Lebesgue measure weighted by `normalizedChartPDF f i₀`,
and equivalently by `ENNReal.ofReal (normalizedChartDensityReal f i₀ y)`. -/
theorem normalizedJointLaw_eq_map_withDensity_chart {f : ι → ℝ → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hf_tot : ∀ i, ∫ x in Ioi (0 : ℝ), f i x = 1) (i₀ : ι) :
    normalizedJointLaw f =
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (normalizedChartDensityReal f i₀ y))).map
        (dirichletChart i₀) := by
  let _ : Nonempty ι := ⟨i₀⟩
  let _ (i : ι) : IsProbabilityMeasure (supportPosDensity (f i)) :=
    isProbabilityMeasure_supportPosDensity (hf_nn i) (hf_tot i) (hf_int i)
  let _ : IsProbabilityMeasure (normalizedJointLaw f) :=
    isProbabilityMeasure_normalizedJointLaw hf_nn hf_int hf_tot
  have hae_norm : dirichletNormalize =ᵐ[Measure.pi fun i ↦ supportPosDensity (f i)]
      ((dirichletChart i₀ ∘ Prod.snd) ∘ dirichletChartCoords i₀) ∘
        ⇑(Equiv.piSplitAt i₀ fun _ : ι ↦ ℝ) := by
    filter_upwards [ae_pos_sum_pi_supportPosDensity hf_nn hf_int] with x hsum
    exact dirichletNormalize_eq_dirichletChart i₀ hsum.ne'
  have hsplit := TauCeti.measurePreserving_piSplitAt (fun i ↦ supportPosDensity (f i)) i₀
  have hchart : Measurable (dirichletChart i₀ ∘
      (Prod.snd : ℝ × ({i // i ≠ i₀} → ℝ) → _)) :=
    measurable_dirichletChart.comp measurable_snd
  have h_pdf_eq :
      ((volume.restrict (dirichletUnchartSource i₀)).withDensity (chartSourcePDF f i₀)).map
          Prod.snd =
        (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (normalizedChartPDF f i₀) := by
    ext A hA
    rw [Measure.map_apply measurable_snd hA, withDensity_apply _ (measurable_snd hA),
      withDensity_apply _ hA, Measure.restrict_restrict (measurable_snd hA),
      ← lintegral_indicator ((measurable_snd hA).inter (measurableSet_dirichletUnchartSource i₀)),
      ← lintegral_indicator hA]
    have h_ind_eq : (Prod.snd ⁻¹' A ∩ dirichletUnchartSource i₀).indicator (chartSourcePDF f i₀) =
        (Prod.snd ⁻¹' A).indicator (chartSourcePDF f i₀) := by
      ext z
      by_cases hzA : z.2 ∈ A <;> by_cases hzS : z ∈ dirichletUnchartSource i₀ <;>
        simp [hzA, hzS, chartSourcePDF]
    rw [h_ind_eq, Measure.volume_eq_prod, lintegral_prod_symm _
      ((measurable_chartSourcePDF hf_meas i₀).indicator (measurable_snd hA)).aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    by_cases hyA : y ∈ A
    · rw [indicator_of_mem hyA]
      simp_rw [show ∀ z : ℝ, (Prod.snd ⁻¹' A).indicator (chartSourcePDF f i₀) (z, y) =
          chartSourcePDF f i₀ (z, y) from fun z ↦ indicator_of_mem (mem_preimage.mpr hyA) _]
      by_cases hyR : y ∈ dirichletChartRegion i₀
      · rw [normalizedChartPDF_def, indicator_of_mem hyR, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz0 : z ∈ Ioi (0 : ℝ)
        · have hzS : (z, y) ∈ dirichletUnchartSource i₀ :=
            (mem_dirichletUnchartSource_iff).mpr ⟨hz0, (mem_dirichletChartRegion_iff).mp hyR⟩
          simp [chartSourcePDF, hz0, hzS]
        · have hzS : (z, y) ∉ dirichletUnchartSource i₀ := fun hm ↦
            hz0 ((mem_dirichletUnchartSource_iff).mp hm).1
          simp [chartSourcePDF, hz0, hzS]
      · rw [normalizedChartPDF_of_notMem f i₀ hyR]
        have hz0 : (fun z : ℝ ↦ chartSourcePDF f i₀ (z, y)) = 0 := by
          ext z
          have hzS : (z, y) ∉ dirichletUnchartSource i₀ := fun hm ↦
            hyR ((mem_dirichletChartRegion_iff).mpr ((mem_dirichletUnchartSource_iff).mp hm).2)
          simp [chartSourcePDF, hzS]
        rw [hz0]
        exact lintegral_zero
    · rw [indicator_of_notMem hyA]
      simp_rw [show ∀ z : ℝ, (Prod.snd ⁻¹' A).indicator (chartSourcePDF f i₀) (z, y) = 0 from
        fun z ↦ indicator_of_notMem (show (z, y) ∉ Prod.snd ⁻¹' A from hyA) _]
      simp
  have h_law_pdf : normalizedJointLaw f =
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (normalizedChartPDF f i₀)).map
        (dirichletChart i₀) := by
    calc normalizedJointLaw f
        = (Measure.pi fun i ↦ supportPosDensity (f i)).map
            (((dirichletChart i₀ ∘ Prod.snd) ∘ dirichletChartCoords i₀) ∘
              ⇑(Equiv.piSplitAt i₀ fun _ : ι ↦ ℝ)) := by
          rw [normalizedJointLaw_def]
          exact Measure.map_congr hae_norm
      _ = ((supportPosDensity (f i₀)).prod
            (Measure.pi fun j : {i // i ≠ i₀} ↦ supportPosDensity (f j.1))).map
            ((dirichletChart i₀ ∘ Prod.snd) ∘ dirichletChartCoords i₀) := by
          rw [← Measure.map_map (hchart.comp (measurable_dirichletChartCoords i₀))
            hsplit.measurable, hsplit.map_eq]
      _ = ((volume.restrict (dirichletUnchartSource i₀)).withDensity (chartSourcePDF f i₀)).map
            (dirichletChart i₀ ∘ Prod.snd) := by
          rw [← Measure.map_map hchart (measurable_dirichletChartCoords i₀),
            map_dirichletChartCoords_prod_supportPosDensity hf_meas hf_nn hf_int i₀]
      _ = ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (normalizedChartPDF f i₀)).map
            (dirichletChart i₀) := by
          rw [← Measure.map_map measurable_dirichletChart measurable_snd, h_pdf_eq]
  have h_tot_one : ∫⁻ y, normalizedChartPDF f i₀ y = 1 := by
    have h1 : normalizedJointLaw f univ = 1 := measure_univ
    rwa [h_law_pdf, Measure.map_apply measurable_dirichletChart MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have h_ae_fin : ∀ᵐ y ∂(volume : Measure ({i // i ≠ i₀} → ℝ)),
      normalizedChartPDF f i₀ y < ⊤ :=
    ae_lt_top (measurable_normalizedChartPDF hf_meas i₀)
      (by rw [h_tot_one]; exact ENNReal.one_ne_top)
  have h_ae_ofReal : normalizedChartPDF f i₀ =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (normalizedChartDensityReal f i₀ y) := by
    filter_upwards [h_ae_fin] with y hy_fin
    by_cases hyR : y ∈ dirichletChartRegion i₀
    · have hint_y : IntegrableOn
          (fun z : ℝ ↦ z ^ Fintype.card {i // i ≠ i₀} * ∏ i : ι, f i (z * dirichletChart i₀ y i))
          (Ioi (0 : ℝ)) := by
        refine ⟨((measurable_id.pow_const _).mul
          (Finset.measurable_prod _ fun i _ ↦ (hf_meas i).comp
            (measurable_id.mul measurable_const))).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal]
        · rwa [normalizedChartPDF_def, indicator_of_mem hyR] at hy_fin
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
          exact mul_nonneg (pow_nonneg hz.le _)
            (Finset.prod_nonneg fun i _ ↦ hf_nn i _ (mul_pos hz (dirichletChart_pos hyR i)))
      exact normalizedChartPDF_of_mem_eq_ofReal i₀ hyR hf_nn hint_y
    · simp [hyR]
  rw [h_law_pdf, withDensity_congr_ae h_ae_ofReal]

/-- The real chart density `normalizedChartDensityReal f i₀` is integrable and integrates to `1`. -/
theorem integrable_and_integral_normalizedChartDensityReal {f : ι → ℝ → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hf_tot : ∀ i, ∫ x in Ioi (0 : ℝ), f i x = 1) (i₀ : ι) :
    Integrable (normalizedChartDensityReal f i₀) ∧
      ∫ y, normalizedChartDensityReal f i₀ y = 1 := by
  let _ : Nonempty ι := ⟨i₀⟩
  let _ : IsProbabilityMeasure (normalizedJointLaw f) :=
    isProbabilityMeasure_normalizedJointLaw hf_nn hf_int hf_tot
  have hlaw := normalizedJointLaw_eq_map_withDensity_chart hf_meas hf_nn hf_int hf_tot i₀
  have h1 : ∫⁻ y, ENNReal.ofReal (normalizedChartDensityReal f i₀ y) = 1 := by
    have hmu : normalizedJointLaw f univ = 1 := measure_univ
    rwa [hlaw, Measure.map_apply measurable_dirichletChart MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmu
  have hmeas_real : Measurable (normalizedChartDensityReal f i₀) := by
    have hsm : StronglyMeasurable (fun z : ℝ × ({i // i ≠ i₀} → ℝ) ↦
        (Ioi (0 : ℝ)).indicator (fun r ↦ r ^ Fintype.card {i // i ≠ i₀} *
          ∏ i : ι, f i (r * dirichletChart i₀ z.2 i)) z.1) := by
      refine StronglyMeasurable.indicator ?_ (measurableSet_Ioi.preimage measurable_fst)
      refine ((measurable_fst.pow_const _).mul (Finset.measurable_prod _ fun i _ ↦
        (hf_meas i).comp (measurable_fst.mul ((continuous_apply i).measurable.comp
          ((EuclideanSpace.equiv ι ℝ).continuous.measurable.comp
            (measurable_dirichletChart.comp measurable_snd)))))).stronglyMeasurable
    refine Measurable.indicator ?_ (measurableSet_dirichletChartRegion i₀)
    have hint_m : Measurable (fun y : {i // i ≠ i₀} → ℝ ↦ ∫ z in Ioi (0 : ℝ),
        z ^ Fintype.card {i // i ≠ i₀} * ∏ i : ι, f i (z * dirichletChart i₀ y i)) := by
      have heq : (fun y : {i // i ≠ i₀} → ℝ ↦ ∫ z in Ioi (0 : ℝ),
            z ^ Fintype.card {i // i ≠ i₀} * ∏ i : ι, f i (z * dirichletChart i₀ y i)) =
          fun y ↦ ∫ z : ℝ, (Ioi (0 : ℝ)).indicator (fun r ↦ r ^ Fintype.card {i // i ≠ i₀} *
            ∏ i : ι, f i (r * dirichletChart i₀ y i)) z := by
        ext y; rw [← integral_indicator measurableSet_Ioi]
      rw [heq]
      exact (hsm.integral_prod_left' (μ := (volume : Measure ℝ))).measurable
    exact hint_m
  have h_nn : ∀ y, 0 ≤ normalizedChartDensityReal f i₀ y := fun y ↦ by
    by_cases hyR : y ∈ dirichletChartRegion i₀
    · rw [normalizedChartDensityReal_of_mem f i₀ hyR]
      refine setIntegral_nonneg measurableSet_Ioi fun z hz ↦ ?_
      exact mul_nonneg (pow_nonneg hz.le _)
        (Finset.prod_nonneg fun i _ ↦ hf_nn i _ (mul_pos hz (dirichletChart_pos hyR i)))
    · rw [normalizedChartDensityReal_of_notMem f i₀ hyR]
  have hint : Integrable (normalizedChartDensityReal f i₀) := by
    refine ⟨hmeas_real.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h_nn), h1]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ y, normalizedChartDensityReal f i₀ y) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h_nn), h1, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg h_nn) zero_le_one).mp hof

end Theorem3

/-! ### Corollary 3.1 (`cor:marginal`): One-dimensional marginal densities -/

section RatioTransform

private abbrev ratioSumSource : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

private abbrev ratioSumTarget : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioi 0

private noncomputable def ratioSumMap (z : ℝ × ℝ) : ℝ × ℝ := (z.1 / (z.1 + z.2), z.1 + z.2)

private def prodRatioMap (z : ℝ × ℝ) : ℝ × ℝ := (z.1 * z.2, (1 - z.1) * z.2)

private lemma measurable_ratioSumMap : Measurable ratioSumMap := by
  unfold ratioSumMap; fun_prop

private lemma measurable_prodRatioMap : Measurable prodRatioMap := by
  unfold prodRatioMap; fun_prop

private lemma prodRatioMap_mem_source {z : ℝ × ℝ} (hz : z ∈ ratioSumTarget) :
    prodRatioMap z ∈ ratioSumSource := by
  rcases z with ⟨p, r⟩
  exact ⟨mul_pos hz.1.1 hz.2, mul_pos (sub_pos.mpr hz.1.2) hz.2⟩

private lemma ratioSumMap_mem_target {z : ℝ × ℝ} (hz : z ∈ ratioSumSource) :
    ratioSumMap z ∈ ratioSumTarget := by
  rcases z with ⟨x, y⟩
  have hx : 0 < x := hz.1
  have hy : 0 < y := hz.2
  have hsum : 0 < x + y := add_pos hx hy
  exact ⟨⟨div_pos hx hsum, (div_lt_one hsum).2 (by linarith)⟩, hsum⟩

private lemma ratioSumMap_prodRatioMap {z : ℝ × ℝ} (hz : z ∈ ratioSumTarget) :
    ratioSumMap (prodRatioMap z) = z := by
  rcases z with ⟨p, r⟩
  have hr : r ≠ 0 := hz.2.ne'
  apply Prod.ext <;> simp only [ratioSumMap, prodRatioMap]
  · field_simp; ring
  · ring

private lemma prodRatioMap_ratioSumMap {z : ℝ × ℝ} (hz : z ∈ ratioSumSource) :
    prodRatioMap (ratioSumMap z) = z := by
  rcases z with ⟨x, y⟩
  have hsum : x + y ≠ 0 := (add_pos hz.1 hz.2).ne'
  apply Prod.ext <;> simp only [ratioSumMap, prodRatioMap]
  · field_simp
  · field_simp; ring

private lemma prodRatioMap_image_target :
    prodRatioMap '' ratioSumTarget = ratioSumSource := by
  refine Subset.antisymm ?_ fun z hz ↦
    ⟨ratioSumMap z, ratioSumMap_mem_target hz, prodRatioMap_ratioSumMap hz⟩
  rintro _ ⟨z, hz, rfl⟩
  exact prodRatioMap_mem_source hz

private lemma prodRatioMap_injOn : InjOn prodRatioMap ratioSumTarget := by
  intro z hz w hw hzw
  rw [← ratioSumMap_prodRatioMap hz, ← ratioSumMap_prodRatioMap hw, hzw]

private noncomputable def fderivProdRatioMap (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-z.2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 - z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_prodRatioMap (z : ℝ × ℝ) :
    HasFDerivAt prodRatioMap (fderivProdRatioMap z) z := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hone : HasFDerivAt (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) z :=
    hasFDerivAt_const (𝕜 := ℝ) 1 z
  change HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 * q.2, (1 - q.1) * q.2)) (fderivProdRatioMap z) z
  refine (HasFDerivAt.prodMk (𝕜 := ℝ) (hfst.mul hsnd) ((hone.sub hfst).mul hsnd)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w ↦ Prod.ext ?_ ?_
  all_goals simp [fderivProdRatioMap]; ring

private lemma det_fderivProdRatioMap (z : ℝ × ℝ) : (fderivProdRatioMap z).det = z.2 := by
  change LinearMap.det (fderivProdRatioMap z : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = z.2
  rw [LinearMap.det_finTwoProd]
  simp [fderivProdRatioMap]
  ring

private lemma map_prodRatioMap_withDensity :
    Measure.map prodRatioMap
        ((volume.restrict ratioSumTarget).withDensity fun z ↦ ENNReal.ofReal z.2) =
      volume.restrict ratioSumSource := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have heq : (fun z : ℝ × ℝ ↦ ENNReal.ofReal z.2) =ᵐ[volume.restrict ratioSumTarget]
      fun z ↦ ENNReal.ofReal |(fderivProdRatioMap z).det| := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with z hz
    rw [det_fderivProdRatioMap, abs_of_pos hz.2]
  rw [withDensity_congr_ae heq, ← prodRatioMap_image_target]
  exact map_withDensity_abs_det_fderiv_eq_addHaar volume
    (measurableSet_Ioo.prod measurableSet_Ioi).nullMeasurableSet
    (fun z _ ↦ (hasFDerivAt_prodRatioMap z).hasFDerivWithinAt) prodRatioMap_injOn

private noncomputable abbrev splitPairPDF (f₀ g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < z.1 then f₀ z.1 else 0) * ENNReal.ofReal (if 0 < z.2 then g z.2 else 0)

private noncomputable def ratioSourcePDF (f₀ g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ratioSumTarget.indicator (fun z ↦ ENNReal.ofReal (z.2 * f₀ (z.2 * z.1) * g (z.2 * (1 - z.1)))) z

private lemma measurable_ratioSourcePDF {f₀ g : ℝ → ℝ} (hf₀ : Measurable f₀) (hg : Measurable g) :
    Measurable (ratioSourcePDF f₀ g) := by
  refine Measurable.indicator ?_ (measurableSet_Ioo.prod measurableSet_Ioi)
  refine ENNReal.measurable_ofReal.comp ((measurable_snd.mul
    (hf₀.comp (measurable_snd.mul measurable_fst))).mul
    (hg.comp (measurable_snd.mul (measurable_const.sub measurable_fst))))

private lemma map_ratio_of_prod_supportPosDensity {f₀ g : ℝ → ℝ}
    (hf₀_meas : Measurable f₀) (hg_meas : Measurable g)
    (hf₀_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f₀ x) (hg_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x)
    (hf₀_int : IntegrableOn f₀ (Ioi (0 : ℝ))) (hg_int : IntegrableOn g (Ioi (0 : ℝ))) :
    ((supportPosDensity f₀).prod (supportPosDensity g)).map (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) =
      volume.withDensity fun p ↦ (Ioo (0 : ℝ) 1).indicator
        (fun p ↦ ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z * f₀ (z * p) * g (z * (1 - p)))) p := by
  let _ : IsFiniteMeasure (supportPosDensity f₀) :=
    isFiniteMeasure_supportPosDensity hf₀_nn hf₀_int
  let _ : IsFiniteMeasure (supportPosDensity g) :=
    isFiniteMeasure_supportPosDensity hg_nn hg_int
  have hae_src : ∀ᵐ z ∂(supportPosDensity f₀).prod (supportPosDensity g), z ∈ ratioSumSource := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
    filter_upwards [ae_pos_supportPosDensity f₀] with u hu
    filter_upwards [ae_pos_supportPosDensity g] with v hv
    exact ⟨hu, hv⟩
  let g₁ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (if 0 < x then f₀ x else 0)
  let g₂ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (if 0 < x then g x else 0)
  have hg₁ : Measurable g₁ :=
    ENNReal.measurable_ofReal.comp (hf₀_meas.ite measurableSet_Ioi measurable_const)
  have hg₂ : Measurable g₂ :=
    ENNReal.measurable_ofReal.comp (hg_meas.ite measurableSet_Ioi measurable_const)
  have hprod_wd : (supportPosDensity f₀).prod (supportPosDensity g) =
      volume.withDensity (splitPairPDF f₀ g) := by
    rw [supportPosDensity_eq_withDensity_ite f₀, supportPosDensity_eq_withDensity_ite g,
      prod_withDensity hg₁ hg₂, ← Measure.volume_eq_prod]
  have hsplit_meas : Measurable (splitPairPDF f₀ g) :=
    (hg₁.comp measurable_fst).mul (hg₂.comp measurable_snd)
  have h_prod_inv : Measure.map prodRatioMap
      ((volume.restrict ratioSumTarget).withDensity (ratioSourcePDF f₀ g)) =
      (supportPosDensity f₀).prod (supportPosDensity g) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae_src, hprod_wd,
      restrict_withDensity (measurableSet_Ioi.prod measurableSet_Ioi)]
    refine Measure.map_withDensity_eq_withDensity measurable_prodRatioMap (by fun_prop)
      hsplit_meas map_prodRatioMap_withDensity ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with ⟨p, z⟩ hz
    have h1' : 0 < p * z := mul_pos hz.1.1 hz.2
    have h2' : 0 < (1 - p) * z := mul_pos (sub_pos.mpr hz.1.2) hz.2
    have hf₀p : 0 ≤ f₀ (p * z) := hf₀_nn _ h1'
    change ENNReal.ofReal z *
        (ENNReal.ofReal (if 0 < p * z then f₀ (p * z) else 0) *
          ENNReal.ofReal (if 0 < (1 - p) * z then g ((1 - p) * z) else 0)) =
      ratioSourcePDF f₀ g (p, z)
    rw [ite_eq_left h1', ite_eq_left h2', ratioSourcePDF, indicator_of_mem hz,
      ← ENNReal.ofReal_mul hf₀p, ← ENNReal.ofReal_mul hz.2.le]
    congr 1; simp only [mul_assoc, mul_comm p z, mul_comm (1 - p) z]
  have h_fwd : ((supportPosDensity f₀).prod (supportPosDensity g)).map ratioSumMap =
      (volume.restrict ratioSumTarget).withDensity (ratioSourcePDF f₀ g) := by
    rw [← h_prod_inv, Measure.map_map measurable_ratioSumMap measurable_prodRatioMap]
    calc Measure.map (ratioSumMap ∘ prodRatioMap)
          ((volume.restrict ratioSumTarget).withDensity (ratioSourcePDF f₀ g))
        = Measure.map id ((volume.restrict ratioSumTarget).withDensity (ratioSourcePDF f₀ g)) := by
          refine Measure.map_congr ?_
          filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
            (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi))] with z hz
          exact ratioSumMap_prodRatioMap hz
      _ = _ := Measure.map_id
  change ((supportPosDensity f₀).prod (supportPosDensity g)).map (Prod.fst ∘ ratioSumMap) = _
  rw [← Measure.map_map measurable_fst measurable_ratioSumMap, h_fwd]
  ext A hA
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA, Measure.restrict_restrict (measurable_fst hA),
    ← lintegral_indicator ((measurable_fst hA).inter (measurableSet_Ioo.prod measurableSet_Ioi)),
    ← lintegral_indicator hA]
  have h_ind_eq : (Prod.fst ⁻¹' A ∩ ratioSumTarget).indicator (ratioSourcePDF f₀ g) =
      (Prod.fst ⁻¹' A).indicator (ratioSourcePDF f₀ g) := by
    ext z
    by_cases hzA : z.1 ∈ A <;> by_cases hzT : z ∈ ratioSumTarget <;>
      simp [hzA, hzT, ratioSourcePDF]
  rw [h_ind_eq, Measure.volume_eq_prod, lintegral_prod _
    ((measurable_ratioSourcePDF hf₀_meas hg_meas).indicator (measurable_fst hA)).aemeasurable]
  refine lintegral_congr fun p ↦ ?_
  by_cases hpA : p ∈ A
  · rw [indicator_of_mem hpA]
    simp_rw [show ∀ z : ℝ, (Prod.fst ⁻¹' A).indicator (ratioSourcePDF f₀ g) (p, z) =
        ratioSourcePDF f₀ g (p, z) from fun z ↦ indicator_of_mem (mem_preimage.mpr hpA) _]
    by_cases hpI : p ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hpI, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz0 : z ∈ Ioi (0 : ℝ)
      · have hzT : (p, z) ∈ ratioSumTarget := ⟨hpI, hz0⟩
        simp [ratioSourcePDF, hz0, hzT]
      · have hzT : (p, z) ∉ ratioSumTarget := fun hm ↦ hz0 hm.2
        simp [ratioSourcePDF, hz0, hzT]
    · rw [indicator_of_notMem hpI]
      have hz0 : (fun z : ℝ ↦ ratioSourcePDF f₀ g (p, z)) = 0 := by
        ext z
        have hzT : (p, z) ∉ ratioSumTarget := fun hm ↦ hpI hm.1
        simp [ratioSourcePDF, hzT]
      rw [hz0]
      exact lintegral_zero
  · rw [indicator_of_notMem hpA]
    simp_rw [show ∀ z : ℝ, (Prod.fst ⁻¹' A).indicator (ratioSourcePDF f₀ g) (p, z) = 0 from
      fun z ↦ indicator_of_notMem (show (p, z) ∉ Prod.fst ⁻¹' A from hpA) _]
    simp

end RatioTransform

section Corollary3_1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- Real-valued marginal density of coordinate `p_{i₀}` under `normalizedJointLaw f`
(`cor:marginal`, `eq:marginal`):
`p \mapsto \int_0^\infty z f_{i₀}(zp) f_{(i₀)}(z(1-p))\,dz` for `p ∈ (0, 1)`, and `0` elsewhere. -/
noncomputable def normalizedMarginalDensityReal (f : ι → ℝ → ℝ) (i₀ : ι) (p : ℝ) : ℝ :=
  (Ioo (0 : ℝ) 1).indicator (fun p ↦
    ∫ z in Ioi (0 : ℝ), z * f i₀ (z * p) * omitLaplaceConv f i₀ (z * (1 - p))) p

/-- Definitional unfolding lemma for `normalizedMarginalDensityReal`. -/
theorem normalizedMarginalDensityReal_def (f : ι → ℝ → ℝ) (i₀ : ι) (p : ℝ) :
    normalizedMarginalDensityReal f i₀ p =
      (Ioo (0 : ℝ) 1).indicator (fun p ↦
        ∫ z in Ioi (0 : ℝ), z * f i₀ (z * p) * omitLaplaceConv f i₀ (z * (1 - p))) p := by
  rfl

/-- Outside `(0, 1)`, `normalizedMarginalDensityReal f i₀ p = 0`. -/
@[simp]
theorem normalizedMarginalDensityReal_of_notMem (f : ι → ℝ → ℝ) (i₀ : ι) {p : ℝ}
    (hp : p ∉ Ioo (0 : ℝ) 1) :
    normalizedMarginalDensityReal f i₀ p = 0 := by
  rw [normalizedMarginalDensityReal_def, indicator_of_notMem hp]

/-- On `(0, 1)`, `normalizedMarginalDensityReal f i₀ p` is the half-line integral. -/
theorem normalizedMarginalDensityReal_of_mem (f : ι → ℝ → ℝ) (i₀ : ι) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    normalizedMarginalDensityReal f i₀ p =
      ∫ z in Ioi (0 : ℝ), z * f i₀ (z * p) * omitLaplaceConv f i₀ (z * (1 - p)) := by
  rw [normalizedMarginalDensityReal_def, indicator_of_mem hp]

/-- Extended-real marginal density of coordinate `p_{i₀}` under `normalizedJointLaw f`. -/
noncomputable def normalizedMarginalPDF (f : ι → ℝ → ℝ) (i₀ : ι) (p : ℝ) : ℝ≥0∞ :=
  (Ioo (0 : ℝ) 1).indicator (fun p ↦
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z * f i₀ (z * p) * omitLaplaceConv f i₀ (z * (1 - p)))) p

/-- Definitional unfolding lemma for `normalizedMarginalPDF`. -/
theorem normalizedMarginalPDF_def (f : ι → ℝ → ℝ) (i₀ : ι) (p : ℝ) :
    normalizedMarginalPDF f i₀ p =
      (Ioo (0 : ℝ) 1).indicator (fun p ↦ ∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal (z * f i₀ (z * p) * omitLaplaceConv f i₀ (z * (1 - p)))) p := by
  rfl

/-- Outside `(0, 1)`, `normalizedMarginalPDF f i₀ p = 0`. -/
@[simp]
theorem normalizedMarginalPDF_of_notMem (f : ι → ℝ → ℝ) (i₀ : ι) {p : ℝ}
    (hp : p ∉ Ioo (0 : ℝ) 1) :
    normalizedMarginalPDF f i₀ p = 0 := by
  rw [normalizedMarginalPDF_def, indicator_of_notMem hp]

/-- On `(0, 1)`, `normalizedMarginalPDF f i₀ p` equals `ENNReal.ofReal` of the real marginal
density whenever the radial integral is finite. -/
theorem normalizedMarginalPDF_of_mem_eq_ofReal {f : ι → ℝ → ℝ} (i₀ : ι) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1)
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hint : IntegrableOn
      (fun z : ℝ ↦ z * f i₀ (z * p) * omitLaplaceConv f i₀ (z * (1 - p))) (Ioi (0 : ℝ))) :
    normalizedMarginalPDF f i₀ p = ENNReal.ofReal (normalizedMarginalDensityReal f i₀ p) := by
  rw [normalizedMarginalPDF_def, indicator_of_mem hp, normalizedMarginalDensityReal_of_mem f i₀ hp]
  refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact mul_nonneg (mul_nonneg hz.le (hf_nn i₀ _ (mul_pos hz hp.1)))
    (omitLaplaceConv_nonneg (fun i x hx ↦ hf_nn i x hx) i₀ (mul_pos hz (sub_pos.mpr hp.2)))

/-- Measurability of `normalizedMarginalPDF f i₀`. -/
theorem measurable_normalizedMarginalPDF {f : ι → ℝ → ℝ} (hf_meas : ∀ i, Measurable (f i))
    (i₀ : ι) : Measurable (normalizedMarginalPDF f i₀) := by
  have hprod_meas : Measurable (fun z : ℝ × ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal
        (r * f i₀ (r * z.2) * omitLaplaceConv f i₀ (r * (1 - z.2)))) z.1) := by
    refine Measurable.indicator ?_ (measurableSet_Ioi.preimage measurable_fst)
    refine ENNReal.measurable_ofReal.comp ((measurable_fst.mul
      ((hf_meas i₀).comp (measurable_fst.mul measurable_snd))).mul
      ((measurable_omitLaplaceConv hf_meas i₀).comp
        (measurable_fst.mul (measurable_const.sub measurable_snd))))
  have hint_meas : Measurable (fun p : ℝ ↦ ∫⁻ z in Ioi (0 : ℝ),
      ENNReal.ofReal (z * f i₀ (z * p) * omitLaplaceConv f i₀ (z * (1 - p)))) := by
    have h_eq : (fun p : ℝ ↦ ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal
          (z * f i₀ (z * p) * omitLaplaceConv f i₀ (z * (1 - p)))) =
        fun p ↦ ∫⁻ z : ℝ, (Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal
          (r * f i₀ (r * p) * omitLaplaceConv f i₀ (r * (1 - p)))) z := by
      ext p
      rw [← lintegral_indicator measurableSet_Ioi]
    rw [h_eq]
    exact hprod_meas.lintegral_prod_left'
  exact hint_meas.indicator measurableSet_Ioo

/-- **Corollary 3.1 (`cor:marginal`, `eq:marginal`)**: for any coordinate `i₀ : ι`, the marginal
law `(normalizedJointLaw f).map (fun p ↦ p i₀)` equals Lebesgue measure weighted by
`ENNReal.ofReal (normalizedMarginalDensityReal f i₀ p)`. -/
theorem map_eval_normalizedJointLaw {f : ι → ℝ → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hf_tot : ∀ i, ∫ x in Ioi (0 : ℝ), f i x = 1) (i₀ : ι) :
    (normalizedJointLaw f).map (fun p : EuclideanSpace ℝ ι ↦ p i₀) =
      volume.withDensity fun p ↦ ENNReal.ofReal (normalizedMarginalDensityReal f i₀ p) := by
  let _ (i : ι) : IsProbabilityMeasure (supportPosDensity (f i)) :=
    isProbabilityMeasure_supportPosDensity (hf_nn i) (hf_tot i) (hf_int i)
  let _ : IsProbabilityMeasure (normalizedJointLaw f) :=
    isProbabilityMeasure_normalizedJointLaw hf_nn hf_int hf_tot
  have h_int_omit : IntegrableOn (omitLaplaceConv f i₀) (Ioi (0 : ℝ)) := by
    have h0 := integrableOn_exp_mul_omitLaplaceConv (s := 0)
      (fun i ↦ by simpa using hf_int i) i₀
    simpa using h0
  have hsplit_law := map_split_sum_pi_supportPosDensity hf_meas
    (fun i x hx ↦ hf_nn i x hx) hf_int hf_tot i₀
  have h_eval_split :
      (normalizedJointLaw f).map (fun p : EuclideanSpace ℝ ι ↦ p i₀) =
        ((supportPosDensity (f i₀)).prod (supportPosDensity (omitLaplaceConv f i₀))).map
          (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) := by
    have hpeval : Measurable (fun p : EuclideanSpace ℝ ι ↦ p i₀) :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i₀).measurable
    rw [normalizedJointLaw_def, Measure.map_map hpeval measurable_dirichletNormalize,
      ← hsplit_law, Measure.map_map (by fun_prop) (by fun_prop)]
    refine Measure.map_congr (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply, dirichletNormalize_apply]
    congr 1
    exact Fintype.sum_eq_add_sum_subtype_ne x i₀
  have h_law_pdf : (normalizedJointLaw f).map (fun p : EuclideanSpace ℝ ι ↦ p i₀) =
      volume.withDensity (normalizedMarginalPDF f i₀) := by
    rw [h_eval_split, map_ratio_of_prod_supportPosDensity (hf_meas i₀)
      (measurable_omitLaplaceConv hf_meas i₀) (hf_nn i₀)
      (fun x hx ↦ omitLaplaceConv_nonneg (fun i y hy ↦ hf_nn i y hy) i₀ hx)
      (hf_int i₀) h_int_omit]
    rfl
  have h_tot_one : ∫⁻ p, normalizedMarginalPDF f i₀ p = 1 := by
    have hpeval : Measurable (fun p : EuclideanSpace ℝ ι ↦ p i₀) :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i₀).measurable
    have h1 : (normalizedJointLaw f).map (fun p : EuclideanSpace ℝ ι ↦ p i₀) univ = 1 := by
      rw [Measure.map_apply hpeval MeasurableSet.univ, preimage_univ, measure_univ]
    rwa [h_law_pdf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have h_ae_fin : ∀ᵐ p : ℝ ∂volume, normalizedMarginalPDF f i₀ p < ⊤ :=
    ae_lt_top (measurable_normalizedMarginalPDF hf_meas i₀)
      (by rw [h_tot_one]; exact ENNReal.one_ne_top)
  have h_ae_ofReal : normalizedMarginalPDF f i₀ =ᵐ[volume]
      fun p ↦ ENNReal.ofReal (normalizedMarginalDensityReal f i₀ p) := by
    filter_upwards [h_ae_fin] with p hp_fin
    by_cases hpI : p ∈ Ioo (0 : ℝ) 1
    · have hint_p : IntegrableOn
          (fun z : ℝ ↦ z * f i₀ (z * p) * omitLaplaceConv f i₀ (z * (1 - p)))
          (Ioi (0 : ℝ)) := by
        refine ⟨((measurable_id.mul ((hf_meas i₀).comp (measurable_id.mul measurable_const))).mul
          ((measurable_omitLaplaceConv hf_meas i₀).comp
            (measurable_id.mul measurable_const))).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal]
        · rwa [normalizedMarginalPDF_def, indicator_of_mem hpI] at hp_fin
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
          exact mul_nonneg (mul_nonneg hz.le (hf_nn i₀ _ (mul_pos hz hpI.1)))
            (omitLaplaceConv_nonneg (fun i x hx ↦ hf_nn i x hx) i₀ (mul_pos hz (sub_pos.mpr hpI.2)))
      exact normalizedMarginalPDF_of_mem_eq_ofReal i₀ hpI hf_nn hint_p
    · simp [hpI]
  rw [h_law_pdf, withDensity_congr_ae h_ae_ofReal]

/-- The real marginal density `normalizedMarginalDensityReal f i₀` is integrable and integrates
to `1`. -/
theorem integrable_and_integral_normalizedMarginalDensityReal {f : ι → ℝ → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hf_tot : ∀ i, ∫ x in Ioi (0 : ℝ), f i x = 1) (i₀ : ι) :
    Integrable (normalizedMarginalDensityReal f i₀) ∧
      ∫ p, normalizedMarginalDensityReal f i₀ p = 1 := by
  let _ : IsProbabilityMeasure (normalizedJointLaw f) :=
    isProbabilityMeasure_normalizedJointLaw hf_nn hf_int hf_tot
  have hmarg := map_eval_normalizedJointLaw hf_meas hf_nn hf_int hf_tot i₀
  have h1 : ∫⁻ p, ENNReal.ofReal (normalizedMarginalDensityReal f i₀ p) = 1 := by
    have hpeval : Measurable (fun p : EuclideanSpace ℝ ι ↦ p i₀) :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i₀).measurable
    have hmu : (normalizedJointLaw f).map (fun p : EuclideanSpace ℝ ι ↦ p i₀) univ = 1 := by
      rw [Measure.map_apply hpeval MeasurableSet.univ, preimage_univ, measure_univ]
    rwa [hmarg, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmu
  have hmeas_m : Measurable (normalizedMarginalDensityReal f i₀) := by
    have hsm : StronglyMeasurable (fun z : ℝ × ℝ ↦
        (Ioi (0 : ℝ)).indicator (fun r ↦ r * f i₀ (r * z.2) *
          omitLaplaceConv f i₀ (r * (1 - z.2))) z.1) := by
      refine StronglyMeasurable.indicator ?_ (measurableSet_Ioi.preimage measurable_fst)
      exact ((measurable_fst.mul ((hf_meas i₀).comp (measurable_fst.mul measurable_snd))).mul
        ((measurable_omitLaplaceConv hf_meas i₀).comp
          (measurable_fst.mul (measurable_const.sub measurable_snd)))).stronglyMeasurable
    refine Measurable.indicator ?_ measurableSet_Ioo
    have hint_m : Measurable (fun p : ℝ ↦ ∫ z in Ioi (0 : ℝ),
        z * f i₀ (z * p) * omitLaplaceConv f i₀ (z * (1 - p))) := by
      have heq : (fun p : ℝ ↦ ∫ z in Ioi (0 : ℝ),
            z * f i₀ (z * p) * omitLaplaceConv f i₀ (z * (1 - p))) =
          fun p ↦ ∫ z : ℝ, (Ioi (0 : ℝ)).indicator (fun r ↦ r * f i₀ (r * p) *
            omitLaplaceConv f i₀ (r * (1 - p))) z := by
        ext p; rw [← integral_indicator measurableSet_Ioi]
      rw [heq]
      exact (hsm.integral_prod_left' (μ := (volume : Measure ℝ))).measurable
    exact hint_m
  have h_nn : ∀ p, 0 ≤ normalizedMarginalDensityReal f i₀ p := fun p ↦ by
    by_cases hpI : p ∈ Ioo (0 : ℝ) 1
    · rw [normalizedMarginalDensityReal_of_mem f i₀ hpI]
      refine setIntegral_nonneg measurableSet_Ioi fun z hz ↦ ?_
      exact mul_nonneg (mul_nonneg hz.le (hf_nn i₀ _ (mul_pos hz hpI.1)))
        (omitLaplaceConv_nonneg (fun i x hx ↦ hf_nn i x hx) i₀ (mul_pos hz (sub_pos.mpr hpI.2)))
    · rw [normalizedMarginalDensityReal_of_notMem f i₀ hpI]
  have hint : Integrable (normalizedMarginalDensityReal f i₀) := by
    refine ⟨hmeas_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h_nn), h1]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ p, normalizedMarginalDensityReal f i₀ p) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h_nn), h1, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg h_nn) zero_le_one).mp hof

/-- **Corollary 3.1 (`cor:marginal`, marginalization equivalence)**: integrating the joint chart
density `normalizedChartDensityReal f i₀` over the simplex slice where `1 - ∑ j, y j ∈ A` equals
integrating `normalizedMarginalDensityReal f i₀` over `A`. -/
theorem marginalize_normalizedChartDensityReal_eq {f : ι → ℝ → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hf_tot : ∀ i, ∫ x in Ioi (0 : ℝ), f i x = 1) (i₀ : ι) {A : Set ℝ}
    (hA : MeasurableSet A) :
    ∫ y in {y : {i // i ≠ i₀} → ℝ | 1 - ∑ j, y j ∈ A},
        normalizedChartDensityReal f i₀ y =
      ∫ p in A, normalizedMarginalDensityReal f i₀ p := by
  have hchart := normalizedJointLaw_eq_map_withDensity_chart hf_meas hf_nn hf_int hf_tot i₀
  have hmarg := map_eval_normalizedJointLaw hf_meas hf_nn hf_int hf_tot i₀
  have hpeval : Measurable (fun p : EuclideanSpace ℝ ι ↦ p i₀) :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i₀).measurable
  have hset_chart :
      (normalizedJointLaw f).map (fun p : EuclideanSpace ℝ ι ↦ p i₀) A =
        ∫⁻ y in {y : {i // i ≠ i₀} → ℝ | 1 - ∑ j, y j ∈ A},
          ENNReal.ofReal (normalizedChartDensityReal f i₀ y) := by
    have hpre : (fun y : {i // i ≠ i₀} → ℝ ↦ dirichletChart i₀ y i₀) ⁻¹' A =
        {y : {i // i ≠ i₀} → ℝ | 1 - ∑ j, y j ∈ A} := by
      ext y
      simp [dirichletChart_apply_self]
    have hmeas_c0 : Measurable fun y : {i // i ≠ i₀} → ℝ ↦ dirichletChart i₀ y i₀ :=
      hpeval.comp measurable_dirichletChart
    rw [Measure.map_apply hpeval hA, hchart,
      Measure.map_apply measurable_dirichletChart (hA.preimage hpeval),
      ← preimage_comp, Function.comp_def, hpre, withDensity_apply _ (by
        rw [← hpre]; exact hA.preimage hmeas_c0)]
  have hset_marg :
      (normalizedJointLaw f).map (fun p : EuclideanSpace ℝ ι ↦ p i₀) A =
        ∫⁻ p in A, ENNReal.ofReal (normalizedMarginalDensityReal f i₀ p) := by
    rw [hmarg, withDensity_apply _ hA]
  have h_eq_lint :
      ∫⁻ y in {y : {i // i ≠ i₀} → ℝ | 1 - ∑ j, y j ∈ A},
          ENNReal.ofReal (normalizedChartDensityReal f i₀ y) =
        ∫⁻ p in A, ENNReal.ofReal (normalizedMarginalDensityReal f i₀ p) :=
    hset_chart.symm.trans hset_marg
  have ⟨hint_chart, _⟩ :=
    integrable_and_integral_normalizedChartDensityReal hf_meas hf_nn hf_int hf_tot i₀
  have ⟨h_marg_int, _⟩ :=
    integrable_and_integral_normalizedMarginalDensityReal hf_meas hf_nn hf_int hf_tot i₀
  have h_chart_nn : ∀ y, 0 ≤ normalizedChartDensityReal f i₀ y := fun y ↦ by
    by_cases hyR : y ∈ dirichletChartRegion i₀
    · rw [normalizedChartDensityReal_of_mem f i₀ hyR]
      refine setIntegral_nonneg measurableSet_Ioi fun z hz ↦ ?_
      exact mul_nonneg (pow_nonneg hz.le _)
        (Finset.prod_nonneg fun i _ ↦ hf_nn i _ (mul_pos hz (dirichletChart_pos hyR i)))
    · rw [normalizedChartDensityReal_of_notMem f i₀ hyR]
  have h_marg_nn : ∀ p, 0 ≤ normalizedMarginalDensityReal f i₀ p := fun p ↦ by
    by_cases hpI : p ∈ Ioo (0 : ℝ) 1
    · rw [normalizedMarginalDensityReal_of_mem f i₀ hpI]
      refine setIntegral_nonneg measurableSet_Ioi fun z hz ↦ ?_
      exact mul_nonneg (mul_nonneg hz.le (hf_nn i₀ _ (mul_pos hz hpI.1)))
        (omitLaplaceConv_nonneg (fun i x hx ↦ hf_nn i x hx) i₀ (mul_pos hz (sub_pos.mpr hpI.2)))
    · rw [normalizedMarginalDensityReal_of_notMem f i₀ hpI]
  have hS_meas : MeasurableSet {y : {i // i ≠ i₀} → ℝ | 1 - ∑ j, y j ∈ A} :=
    hA.preimage (measurable_const.sub (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j))
  have h1 := ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict {y | 1 - ∑ j, y j ∈ A})
    hint_chart.integrableOn (ae_of_all _ h_chart_nn)
  have h2 := ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict A)
    h_marg_int.integrableOn (ae_of_all _ h_marg_nn)
  rw [← h1, ← h2] at h_eq_lint
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg hS_meas fun y _ ↦ h_chart_nn y)
    (setIntegral_nonneg hA fun p _ ↦ h_marg_nn p)).mp h_eq_lint

end Corollary3_1

end Papers.arxiv_2106_06779

end
