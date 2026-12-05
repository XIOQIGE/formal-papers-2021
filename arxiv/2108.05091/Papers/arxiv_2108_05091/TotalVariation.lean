module

public import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.Coupling.MaximalCoupling

/-!
# Total Variation Distance, Common Area, and Moment Overlap Bounds

Total variation distance representations, density overlap (common area), Gaussian maximum
likelihood sample moments, and closed-form first- and second-moment upper bounds on the pairwise
common area of probability measures on $\mathbb{R}$, formalizing Section II.B and the probabilistic
foundations of Section III.A of Ioannis Tzortzis and Marios M. Polycarpou, *Active Fault Diagnosis
for a Class of Nonlinear Uncertain Systems: A Distributionally Robust Approach*
(`arXiv:2108.05091v1`).

## Main declarations (`Papers.arxiv_2108_05091.*`)

- `densityCommonArea`, `densityCommonArea_def`, `densityCommonArea_self`,
  `densityCommonArea_comm`, `densityCommonArea_nonneg`, `densityCommonArea_le_one`,
  `one_sub_probTvDist_withDensity_eq_densityCommonArea`,
  `probTvDist_withDensity_eq_one_sub_iff_densityCommonArea_eq`:
  common area $\int \min(f, g)\,\mathrm{d}\rho$ between nonnegative densities and its exact
  complementarity with normalized total variation distance `probTvDist`.
- `probTvDist_eq_half_iSup_finPartition_abs`,
  `half_iSup_finPartition_abs_withDensity_eq_half_integral`,
  `unnormalized_partition_tv_ne_half_l1_gaussian`, `tvDist_disjoint_uniform_eq_two`:
  normalized finite-partition representation of `probTvDist`, bridge to the half-$L^1$ density
  formula on $\mathbb{R}$, and counterexamples witnessing the missing $\frac{1}{2}$ factor in the
  unnormalized finite-partition supremum.
- `gaussianStdMeasure`, `gaussianStdMeasure_def`,
  `instIsProbabilityMeasureGaussianStdMeasure`, `integral_id_gaussianStdMeasure`,
  `variance_id_gaussianStdMeasure`, `memLp_id_gaussianStdMeasure`, `gaussianStdMeasure_ext_iff`,
  `gaussianPDFReal_sq_eq`, `gaussianSampleLogLikelihood`, `gaussianSampleLogLikelihood_def`,
  `gaussianSampleLogLikelihood_eq`, `gaussianSampleLogLikelihood_le_at_sampleMoments`,
  `gaussianSampleLogLikelihood_eq_iff_sampleMoments`:
  standard-deviation-parametrized Gaussian law $\mathcal{N}(\mu, \sigma^2)$, explicit density
  formula, and finite-sample log-likelihood maximization at `(sampleMean y, sampleStdDev y)`.
- `pairwiseCommonArea`, `pairwiseCommonArea_def`, `pairwiseCommonArea_eq_sum_range_Ico`,
  `pairwiseCommonArea_nonneg`, `pairwiseCommonArea_le_choose_two`,
  `pairwiseCommonArea_eq_zero_iff`, `pairwiseCommonArea_eq_choose_two_iff`:
  total pairwise common area $\sum_{i < j} (1 - d_{\mathrm{TV}}(P_i, P_j))$ across $(n_f + 1)$
  models and its sharp extremal characterizations.
- `momentOverlapPair`, `momentOverlapPair_def`, `momentOverlapPair_comm`,
  `momentOverlapPair_eq_one_sub`, `momentOverlapPair_nonneg`, `half_le_momentOverlapPair`,
  `half_le_momentOverlapPair_of_nonneg`, `momentOverlapPair_le_one`,
  `momentOverlapPair_eq_one_iff`, `momentOverlapBound`, `momentOverlapBound_def`,
  `momentOverlapBound_eq_sum_range_Ico`:
  closed-form pairwise and aggregate first/second-moment overlap bounds.
- `sq_integral_sub_le_two_mul_secondMoment_mul_probTvDist`,
  `one_sub_probTvDist_le_momentOverlapPair`, `pairwiseCommonArea_le_momentOverlapBound`,
  `pairwiseCommonArea_gaussianStdMeasure_le_momentOverlapBound`,
  `sum_one_sub_probTvDist_gaussianPDFReal_le`:
  Cauchy–Schwarz second-moment total-variation inequality and pairwise common-area upper bounds for
  general $L^2$ probability laws and Gaussian output distributions.

## Source correspondence

In `Robust_AFD_onecolumn.tex` (`arXiv:2108.05091v1`):
- Section II.B, `` (lines 136–141) and `` (lines 143–148):
  `densityCommonArea`, `one_sub_probTvDist_withDensity_eq_densityCommonArea`,
  `probTvDist_withDensity_eq_one_sub_iff_densityCommonArea_eq`,
  `probTvDist_eq_half_iSup_finPartition_abs`,
  `half_iSup_finPartition_abs_withDensity_eq_half_integral`,
  `unnormalized_partition_tv_ne_half_l1_gaussian`, `tvDist_disjoint_uniform_eq_two`.
- Section III.A, maximum likelihood normal parameter formulas (lines 179–191):
  `gaussianStdMeasure`, `gaussianPDFReal_sq_eq`, `gaussianSampleLogLikelihood`,
  `gaussianSampleLogLikelihood_le_at_sampleMoments`,
  `gaussianSampleLogLikelihood_eq_iff_sampleMoments`.
- Section III.A, ``, ``, `` (lines 207–236):
  `pairwiseCommonArea`, `momentOverlapPair`, `momentOverlapBound`,
  `sq_integral_sub_le_two_mul_secondMoment_mul_probTvDist`,
  `one_sub_probTvDist_le_momentOverlapPair`, `pairwiseCommonArea_le_momentOverlapBound`,
  `pairwiseCommonArea_gaussianStdMeasure_le_momentOverlapBound`,
  `sum_one_sub_probTvDist_gaussianPDFReal_le`.

## Formalization Notes

- **Normalization discrepancy between `` and `` (Section II.B,
  lines 138–147)**: In `arXiv:2108.05091v1`, `` defines $d_{\mathrm{TV}}(p, q)$ as the
  unnormalized supremum $\sup_{P \in \mathcal{P}(\mathcal{X})} \sum_{F_i \in P} |p(F_i) - q(F_i)|$,
  whereas `` states $d_{\mathrm{TV}}(p, q) = \frac{1}{2} \int |f_p - f_q|\,\mathrm{d}x$
  for Lebesgue-absolutely-continuous laws and line 147 identifies $1 - d_{\mathrm{TV}}(p, q)$ with
  the shared area between $f_p$ and $f_q$ (with ambiguity radii $R^{[j]} \in [0, 1]$ throughout).
  For probability measures, the unnormalized partition supremum equals
  $\int |f_p - f_q|\,\mathrm{d}x = 2\,d_{\mathrm{TV}}(p, q)$ rather than
  $\frac{1}{2} \int |f_p - f_q|\,\mathrm{d}x$, as witnessed on smooth positive Gaussian densities
  by `unnormalized_partition_tv_ne_half_l1_gaussian` and on disjoint uniform densities (where the
  unnormalized supremum reaches $2 > 1$) by `tvDist_disjoint_uniform_eq_two`. Multiplying the
  partition supremum by $\frac{1}{2}$ restores exact agreement
  (`probTvDist_eq_half_iSup_finPartition_abs`,
  `half_iSup_finPartition_abs_withDensity_eq_half_integral`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2108_05091

/-! ### Section II.B: Common area, finite-partition total variation, and normalization witnesses -/

section DensityCommonArea

variable {α : Type*} [MeasurableSpace α]

/-- Common area $\int \min(f(x), g(x))\,\mathrm{d}\rho(x)$ shared by two real-valued functions
with respect to a reference measure $\rho$. -/
noncomputable def densityCommonArea (ρ : Measure α) (f g : α → ℝ) : ℝ :=
  ∫ x, min (f x) (g x) ∂ρ

/-- Definitional unfolding of `densityCommonArea`. -/
theorem densityCommonArea_def (ρ : Measure α) (f g : α → ℝ) :
    densityCommonArea ρ f g = ∫ x, min (f x) (g x) ∂ρ := by rfl

@[simp, grind =]
theorem densityCommonArea_self (ρ : Measure α) (f : α → ℝ) :
    densityCommonArea ρ f f = ∫ x, f x ∂ρ := by
  simp [densityCommonArea_def]

/-- Symmetry of `densityCommonArea` in its two density arguments. -/
theorem densityCommonArea_comm (ρ : Measure α) (f g : α → ℝ) :
    densityCommonArea ρ f g = densityCommonArea ρ g f := by
  simp only [densityCommonArea_def, min_comm]

/-- Nonnegativity of `densityCommonArea` for pointwise nonnegative functions. -/
theorem densityCommonArea_nonneg (ρ : Measure α) {f g : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ densityCommonArea ρ f g :=
  integral_nonneg fun x ↦ le_min (hf x) (hg x)

/-- Upper bound `densityCommonArea ρ f g ≤ 1` when $f$ and $g$ are $\rho$-integrable and
$\int f\,\mathrm{d}\rho = 1$. -/
theorem densityCommonArea_le_one (ρ : Measure α) {f g : α → ℝ}
    (hf_int : Integrable f ρ) (hg_int : Integrable g ρ) (hf1 : ∫ x, f x ∂ρ = 1) :
    densityCommonArea ρ f g ≤ 1 := by
  rw [densityCommonArea_def, ← hf1]
  exact integral_mono (hf_int.inf hg_int) hf_int fun x ↦ min_le_left (f x) (g x)

/-- Complementarity between normalized total variation distance and `densityCommonArea` for
nonnegative unit-integral densities with respect to $\rho$:
$1 - d_{\mathrm{TV}}(f\rho, g\rho) = \int \min(f, g)\,\mathrm{d}\rho$. -/
theorem one_sub_probTvDist_withDensity_eq_densityCommonArea (ρ : Measure α) {f g : α → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f ρ) (hg_int : Integrable g ρ)
    (hf1 : ∫ x, f x ∂ρ = 1) (hg1 : ∫ x, g x ∂ρ = 1) :
    1 - probTvDist (ρ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
          (ρ.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      densityCommonArea ρ f g := by
  rw [probTvDist_withDensity_eq_one_sub_integral_min ρ hf_meas hg_meas hf_nn hg_nn hf_int hg_int
    hf1 hg1, densityCommonArea_def, sub_sub_cancel]

/-- Two probability densities $f, g$ with respect to $\rho$ have normalized total variation
distance $1 - a$ if and only if their `densityCommonArea` equals $a$. -/
theorem probTvDist_withDensity_eq_one_sub_iff_densityCommonArea_eq (ρ : Measure α) {f g : α → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f ρ) (hg_int : Integrable g ρ)
    (hf1 : ∫ x, f x ∂ρ = 1) (hg1 : ∫ x, g x ∂ρ = 1) (a : ℝ) :
    probTvDist (ρ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
        (ρ.withDensity (fun x ↦ ENNReal.ofReal (g x))) = 1 - a ↔
      densityCommonArea ρ f g = a := by
  rw [← one_sub_probTvDist_withDensity_eq_densityCommonArea ρ hf_meas hg_meas hf_nn hg_nn
    hf_int hg_int hf1 hg1]
  constructor <;> intro h <;> linarith

/-- Normalized finite-partition representation of `probTvDist` for finite measures $p, q$:
`probTvDist p q` equals one half of the supremum of $\sum_{F \in P} |p(F) - q(F)|$ over all
finite measurable partitions $P$ of `Set.univ`. -/
theorem probTvDist_eq_half_iSup_finPartition_abs (p q : Measure α)
    [IsFiniteMeasure p] [IsFiniteMeasure q] :
    probTvDist p q =
      (1 / 2 : ℝ) *
        ⨆ (P : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := α)))),
          ∑ F ∈ P.parts, |p.real F - q.real F| := by
  rw [probTvDist_def, tvDist_eq_iSup_finPartition_abs]

end DensityCommonArea

section PartitionDensityBridgeAndWitnesses

/-- For measurable nonnegative unit-integral densities $f_p, f_q : \mathbb{R} \to \mathbb{R}$ with
respect to Lebesgue measure, both `probTvDist` and half the finite-partition supremum coincide with
$\frac{1}{2} \int |f_p(x) - f_q(x)|\,\mathrm{d}x$. -/
theorem half_iSup_finPartition_abs_withDensity_eq_half_integral {f_p f_q : ℝ → ℝ}
    (hfp_meas : Measurable f_p) (hfq_meas : Measurable f_q)
    (hfp_nn : ∀ x, 0 ≤ f_p x) (hfq_nn : ∀ x, 0 ≤ f_q x)
    (hfp_int : Integrable f_p volume) (hfq_int : Integrable f_q volume)
    (hfp1 : ∫ x, f_p x = 1) (hfq1 : ∫ x, f_q x = 1) :
    probTvDist (volume.withDensity (ENNReal.ofReal ∘ f_p))
        (volume.withDensity (ENNReal.ofReal ∘ f_q)) =
      (1 / 2 : ℝ) * ∫ x, |f_p x - f_q x| ∧
    (1 / 2 : ℝ) *
        (⨆ (P : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := ℝ)))),
          ∑ F ∈ P.parts,
            |(volume.withDensity (ENNReal.ofReal ∘ f_p)).real F -
              (volume.withDensity (ENNReal.ofReal ∘ f_q)).real F|) =
      (1 / 2 : ℝ) * ∫ x, |f_p x - f_q x| := by
  have hp_fin : IsFiniteMeasure (volume.withDensity (ENNReal.ofReal ∘ f_p)) := by
    refine isFiniteMeasure_withDensity ?_
    change (∫⁻ x, ENNReal.ofReal (f_p x)) ≠ ∞
    rw [← ofReal_integral_eq_lintegral_ofReal hfp_int (Eventually.of_forall hfp_nn), hfp1]
    simp
  have hq_fin : IsFiniteMeasure (volume.withDensity (ENNReal.ofReal ∘ f_q)) := by
    refine isFiniteMeasure_withDensity ?_
    change (∫⁻ x, ENNReal.ofReal (f_q x)) ≠ ∞
    rw [← ofReal_integral_eq_lintegral_ofReal hfq_int (Eventually.of_forall hfq_nn), hfq1]
    simp
  have htv : probTvDist (volume.withDensity (ENNReal.ofReal ∘ f_p))
      (volume.withDensity (ENNReal.ofReal ∘ f_q)) =
        (1 / 2 : ℝ) * ∫ x, |f_p x - f_q x| :=
    probTvDist_withDensity_eq_half_integral_abs_sub volume hfp_meas hfq_meas hfp_nn hfq_nn
      hfp_int hfq_int hfp1 hfq1
  exact ⟨htv, (probTvDist_eq_half_iSup_finPartition_abs _ _).symm.trans htv⟩

/-- On the smooth positive Gaussian laws $\mathcal{N}(0, 1)$ and $\mathcal{N}(1, 1)$, the
unnormalized finite-partition supremum equals the full $L^1$ distance
$\int |\phi_{0, 1}(x) - \phi_{1, 1}(x)|\,\mathrm{d}x > 0$, and therefore strictly differs from
$\frac{1}{2} \int |\phi_{0, 1}(x) - \phi_{1, 1}(x)|\,\mathrm{d}x$. -/
theorem unnormalized_partition_tv_ne_half_l1_gaussian :
    (⨆ (P : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := ℝ)))),
        ∑ F ∈ P.parts, |(gaussianReal 0 1).real F - (gaussianReal 1 1).real F|) =
      ∫ x, |gaussianPDFReal 0 1 x - gaussianPDFReal 1 1 x| ∧
    0 < ∫ x, |gaussianPDFReal 0 1 x - gaussianPDFReal 1 1 x| ∧
    (⨆ (P : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := ℝ)))),
        ∑ F ∈ P.parts, |(gaussianReal 0 1).real F - (gaussianReal 1 1).real F|) ≠
      (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal 0 1 x - gaussianPDFReal 1 1 x| := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hprob : probTvDist (gaussianReal 0 1) (gaussianReal 1 1) =
      (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal 0 1 x - gaussianPDFReal 1 1 x| := by
    rw [gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero 1 hv,
      gaussianPDF_def, gaussianPDF_def]
    exact probTvDist_withDensity_eq_half_integral_abs_sub volume
      (measurable_gaussianPDFReal 0 1) (measurable_gaussianPDFReal 1 1)
      (gaussianPDFReal_nonneg 0 1) (gaussianPDFReal_nonneg 1 1)
      (integrable_gaussianPDFReal 0 1) (integrable_gaussianPDFReal 1 1)
      (integral_gaussianPDFReal_eq_one 0 hv) (integral_gaussianPDFReal_eq_one 1 hv)
  have htv_eq : tvDist (gaussianReal 0 1) (gaussianReal 1 1) =
      ∫ x, |gaussianPDFReal 0 1 x - gaussianPDFReal 1 1 x| := by
    rw [probTvDist_def] at hprob
    linarith
  have hsup_eq :
      (⨆ (P : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := ℝ)))),
          ∑ F ∈ P.parts, |(gaussianReal 0 1).real F - (gaussianReal 1 1).real F|) =
        ∫ x, |gaussianPDFReal 0 1 x - gaussianPDFReal 1 1 x| :=
    tvDist_eq_iSup_finPartition_abs.symm.trans htv_eq
  have hne : gaussianReal 0 1 ≠ gaussianReal 1 1 := by
    rw [ne_eq, gaussianReal_ext_iff]
    norm_num
  have htv_pos : 0 < tvDist (gaussianReal 0 1) (gaussianReal 1 1) :=
    lt_of_le_of_ne tvDist_nonneg (Ne.symm (tvDist_eq_zero_iff.not.mpr hne))
  have hint_pos : 0 < ∫ x, |gaussianPDFReal 0 1 x - gaussianPDFReal 1 1 x| :=
    htv_eq ▸ htv_pos
  exact ⟨hsup_eq, hint_pos, by rw [hsup_eq]; linarith⟩

/-- On the uniform probability densities $\mathbf{1}_{[0, 1]}$ and $\mathbf{1}_{[1, 2]}$ on
$\mathbb{R}$, both `tvDist` and the unnormalized finite-partition supremum equal $2 > 1$. -/
theorem tvDist_disjoint_uniform_eq_two :
    let f₁ : ℝ → ℝ := Set.indicator (Set.Icc 0 1) 1
    let f₂ : ℝ → ℝ := Set.indicator (Set.Icc 1 2) 1
    let p : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))
    let q : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x))
    IsProbabilityMeasure p ∧ IsProbabilityMeasure q ∧
      tvDist p q = 2 ∧
      (⨆ (P : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := ℝ)))),
          ∑ F ∈ P.parts, |p.real F - q.real F|) = 2 := by
  intro f₁ f₂ p q
  have hf₁_meas : Measurable f₁ := measurable_const.indicator measurableSet_Icc
  have hf₂_meas : Measurable f₂ := measurable_const.indicator measurableSet_Icc
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [f₁, hx]
  have hf₂_nn : ∀ x, 0 ≤ f₂ x := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (1 : ℝ) 2 <;> simp [f₂, hx]
  have hvol₁ : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hvol₂ : volume (Set.Icc (1 : ℝ) 2) = 1 := by
    rw [Real.volume_Icc]; norm_num
  have hf₁_int : Integrable f₁ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [hvol₁]; exact ENNReal.one_ne_top))
  have hf₂_int : Integrable f₂ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [hvol₂]; exact ENNReal.one_ne_top))
  have hf₁_one : ∫ x, f₁ x = 1 := by
    rw [integral_indicator_one measurableSet_Icc, measureReal_def, hvol₁, ENNReal.toReal_one]
  have hf₂_one : ∫ x, f₂ x = 1 := by
    rw [integral_indicator_one measurableSet_Icc, measureReal_def, hvol₂, ENNReal.toReal_one]
  have hp_prob : IsProbabilityMeasure p := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf₁_int (Eventually.of_forall hf₁_nn), hf₁_one,
      ENNReal.ofReal_one]⟩
  have hq_prob : IsProbabilityMeasure q := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf₂_int (Eventually.of_forall hf₂_nn), hf₂_one,
      ENNReal.ofReal_one]⟩
  have hmin_ae : (fun x ↦ min (f₁ x) (f₂ x)) =ᵐ[volume] 0 := by
    have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by simp [ae_iff]
    filter_upwards [h1] with x hx
    by_cases hx1 : x ∈ Set.Icc (0 : ℝ) 1
    · have hx2 : x ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ hx (le_antisymm hx1.2 h.1)
      simp [f₁, f₂, hx1, hx2]
    · simp [f₁, f₂, hx1, hf₂_nn x]
  have hmin_int : ∫ x, min (f₁ x) (f₂ x) = 0 := by
    rw [integral_congr_ae hmin_ae]; simp
  have hptv : probTvDist p q = 1 := by
    rw [probTvDist_withDensity_eq_one_sub_integral_min volume hf₁_meas hf₂_meas hf₁_nn hf₂_nn
      hf₁_int hf₂_int hf₁_one hf₂_one, hmin_int, sub_zero]
  have htv : tvDist p q = 2 := by
    rw [probTvDist_def] at hptv
    linarith
  exact ⟨hp_prob, hq_prob, htv, tvDist_eq_iSup_finPartition_abs.symm.trans htv⟩

end PartitionDensityBridgeAndWitnesses

/-! ### Section III.A: Gaussian density parametrization and maximum likelihood sample moments -/

section GaussianAndMLE

/-- Real Gaussian probability measure $\mathcal{N}(\mu, \sigma^2)$ parametrized by mean $\mu$ and
standard deviation parameter $\sigma \in \mathbb{R}$. -/
noncomputable def gaussianStdMeasure (μ σ : ℝ) : Measure ℝ :=
  gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))

/-- Definitional unfolding of `gaussianStdMeasure`. -/
theorem gaussianStdMeasure_def (μ σ : ℝ) :
    gaussianStdMeasure μ σ = gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by rfl

/-- `gaussianStdMeasure μ σ` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureGaussianStdMeasure (μ σ : ℝ) :
    IsProbabilityMeasure (gaussianStdMeasure μ σ) := by
  rw [gaussianStdMeasure_def]
  infer_instance

@[simp, grind =]
theorem integral_id_gaussianStdMeasure (μ σ : ℝ) :
    ∫ x, x ∂gaussianStdMeasure μ σ = μ := by
  rw [gaussianStdMeasure_def, integral_id_gaussianReal]

@[simp, grind =]
theorem variance_id_gaussianStdMeasure (μ σ : ℝ) :
    variance id (gaussianStdMeasure μ σ) = σ ^ 2 := by
  rw [gaussianStdMeasure_def, variance_id_gaussianReal]
  rfl

/-- All finite-$p$ moments of `gaussianStdMeasure μ σ` are finite (`MemLp id p`). -/
theorem memLp_id_gaussianStdMeasure (μ σ : ℝ) (p : ℝ≥0) :
    MemLp id p (gaussianStdMeasure μ σ) := by
  rw [gaussianStdMeasure_def]
  exact memLp_id_gaussianReal p

/-- Two `gaussianStdMeasure` laws with nonnegative standard deviation parameters agree if and only
if their means and standard deviations agree. -/
theorem gaussianStdMeasure_ext_iff {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) :
    gaussianStdMeasure μ₁ σ₁ = gaussianStdMeasure μ₂ σ₂ ↔ μ₁ = μ₂ ∧ σ₁ = σ₂ := by
  rw [gaussianStdMeasure_def, gaussianStdMeasure_def, gaussianReal_ext_iff, ← NNReal.coe_inj]
  simp only [NNReal.coe_mk]
  exact and_congr_right' (sq_eq_sq₀ hσ₁ hσ₂)

/-- For $\sigma > 0$, `gaussianStdMeasure μ σ` has Lebesgue density
`gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))`. -/
theorem gaussianStdMeasure_eq_withDensity (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianStdMeasure μ σ =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal (gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) y)) := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mk]
    exact pow_ne_zero 2 hσ.ne'
  rw [gaussianStdMeasure_def, gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def]

/-- Explicit Gaussian probability density formula in terms of standard deviation $\sigma > 0$:
$\phi_{\mu, \sigma^2}(y) = \frac{1}{\sigma \sqrt{2\pi}} \exp(-(y - \mu)^2 / (2\sigma^2))$. -/
theorem gaussianPDFReal_sq_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) y =
      1 / (σ * √(2 * Real.pi)) * Real.exp (-(y - μ) ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_mk]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm √(2 * Real.pi) σ, one_div]

/-- Finite-sample Gaussian log-likelihood $\sum_{i \in \iota} \log \phi_{\mu, \sigma^2}(y_i)$ for a
sample $y : \iota \to \mathbb{R}$. -/
noncomputable def gaussianSampleLogLikelihood {ι : Type*} [Fintype ι] (y : ι → ℝ)
    (μ σ : ℝ) : ℝ :=
  ∑ i : ι, Real.log (gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y i))

/-- Definitional unfolding of `gaussianSampleLogLikelihood`. -/
theorem gaussianSampleLogLikelihood_def {ι : Type*} [Fintype ι] (y : ι → ℝ) (μ σ : ℝ) :
    gaussianSampleLogLikelihood y μ σ =
      ∑ i : ι, Real.log (gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y i)) := by rfl

private lemma sum_sq_sub_eq_card_mul_sampleVariance_add_sq {ι : Type*} [Fintype ι]
    (y : ι → ℝ) (μ : ℝ) :
    ∑ i : ι, (y i - μ) ^ 2 =
      (Fintype.card ι : ℝ) * (sampleVariance y + (μ - sampleMean y) ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsplit : ∀ i : ι,
        (y i - μ) ^ 2 = centerVec y i ^ 2 + 2 * (sampleMean y - μ) * centerVec y i +
          (μ - sampleMean y) ^ 2 := fun i ↦ by
      rw [centerVec_apply]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, sum_centerVec, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hvar : ∑ i : ι, centerVec y i ^ 2 = (Fintype.card ι : ℝ) * sampleVariance y := by
      rw [sampleVariance_def, sampleCentralMoment_def]
      simp_rw [← centerVec_apply]
      exact (mul_div_cancel₀ _ hcard).symm
    rw [hvar]; ring

/-- Closed-form expansion of `gaussianSampleLogLikelihood` for $\sigma > 0$ in terms of
`sampleMean` and `sampleVariance`. -/
theorem gaussianSampleLogLikelihood_eq {ι : Type*} [Fintype ι] (y : ι → ℝ) (μ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    gaussianSampleLogLikelihood y μ σ =
      -(Fintype.card ι : ℝ) * Real.log (σ * √(2 * Real.pi)) -
        (Fintype.card ι : ℝ) * (sampleVariance y + (μ - sampleMean y) ^ 2) / (2 * σ ^ 2) := by
  have hden : 0 < σ * √(2 * Real.pi) := mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
  have hterm : ∀ i : ι,
      Real.log (gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y i)) =
        -Real.log (σ * √(2 * Real.pi)) - (y i - μ) ^ 2 / (2 * σ ^ 2) := fun i ↦ by
    rw [gaussianPDFReal_sq_eq μ hσ (y i),
      Real.log_mul (one_div_pos.mpr hden).ne' (Real.exp_pos _).ne',
      one_div, Real.log_inv, Real.log_exp]
    ring
  rw [gaussianSampleLogLikelihood_def]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.sum_div, sum_sq_sub_eq_card_mul_sampleVariance_add_sq]
  ring

private lemma gaussianSampleLogLikelihood_diff_eq {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hy : 0 < sampleVariance y) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianSampleLogLikelihood y (sampleMean y) (sampleStdDev y) -
        gaussianSampleLogLikelihood y μ σ =
      (Fintype.card ι : ℝ) / 2 *
          ((sampleVariance y / σ ^ 2 - 1) - Real.log (sampleVariance y / σ ^ 2)) +
        (Fintype.card ι : ℝ) * (μ - sampleMean y) ^ 2 / (2 * σ ^ 2) := by
  have hσ_hat : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy
  have hrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [gaussianSampleLogLikelihood_eq y (sampleMean y) hσ_hat,
    gaussianSampleLogLikelihood_eq y μ hσ, sub_self, zero_pow two_ne_zero, add_zero,
    sampleStdDev_sq, mul_div_mul_right (Fintype.card ι : ℝ) (2 : ℝ) hy.ne',
    Real.log_mul hσ_hat.ne' hrt.ne', Real.log_mul hσ.ne' hrt.ne',
    Real.log_div hy.ne' (pow_ne_zero 2 hσ.ne'), ← sampleStdDev_sq y,
    sq (sampleStdDev y), sq σ,
    Real.log_mul hσ_hat.ne' hσ_hat.ne', Real.log_mul hσ.ne' hσ.ne']
  ring

/-- Maximum likelihood inequality for finite-sample Gaussian estimation: for any sample $y$ with
`0 < sampleVariance y` and any parameters $\mu \in \mathbb{R}$, $\sigma > 0$, the sample
log-likelihood is maximized at `(sampleMean y, sampleStdDev y)`. -/
theorem gaussianSampleLogLikelihood_le_at_sampleMoments {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hy : 0 < sampleVariance y) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianSampleLogLikelihood y μ σ ≤
      gaussianSampleLogLikelihood y (sampleMean y) (sampleStdDev y) := by
  have hq : 0 < sampleVariance y / σ ^ 2 := div_pos hy (pow_pos hσ 2)
  have hlog : 0 ≤ (sampleVariance y / σ ^ 2 - 1) - Real.log (sampleVariance y / σ ^ 2) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos hq)
  have h1 : 0 ≤ (Fintype.card ι : ℝ) / 2 *
      ((sampleVariance y / σ ^ 2 - 1) - Real.log (sampleVariance y / σ ^ 2)) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hlog
  have h2 : 0 ≤ (Fintype.card ι : ℝ) * (μ - sampleMean y) ^ 2 / (2 * σ ^ 2) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by positivity)
  linarith [gaussianSampleLogLikelihood_diff_eq hy μ hσ]

/-- Strict uniqueness of the Gaussian maximum likelihood estimator: for any sample $y$ with
`0 < sampleVariance y` and any $\mu \in \mathbb{R}$, $\sigma > 0$, the log-likelihood attains its
maximum value if and only if $\mu = \mathrm{sampleMean}(y)$ and $\sigma = \mathrm{sampleStdDev}(y)$.
-/
theorem gaussianSampleLogLikelihood_eq_iff_sampleMoments {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hy : 0 < sampleVariance y) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianSampleLogLikelihood y μ σ =
        gaussianSampleLogLikelihood y (sampleMean y) (sampleStdDev y) ↔
      μ = sampleMean y ∧ σ = sampleStdDev y := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have : Nonempty ι := nonempty_of_sampleVariance_pos hy
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 < sampleVariance y / σ ^ 2 := div_pos hy (pow_pos hσ 2)
  have hlog_nn : 0 ≤ (sampleVariance y / σ ^ 2 - 1) - Real.log (sampleVariance y / σ ^ 2) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos hq)
  have h1_nn : 0 ≤ (Fintype.card ι : ℝ) / 2 *
      ((sampleVariance y / σ ^ 2 - 1) - Real.log (sampleVariance y / σ ^ 2)) :=
    mul_nonneg (by positivity) hlog_nn
  have h2_nn : 0 ≤ (Fintype.card ι : ℝ) * (μ - sampleMean y) ^ 2 / (2 * σ ^ 2) :=
    div_nonneg (mul_nonneg hcard_pos.le (sq_nonneg _)) (by positivity)
  have hdiff := gaussianSampleLogLikelihood_diff_eq hy μ hσ
  rw [heq, sub_self] at hdiff
  have h2_zero : (Fintype.card ι : ℝ) * (μ - sampleMean y) ^ 2 / (2 * σ ^ 2) = 0 := by linarith
  have h1_zero : (Fintype.card ι : ℝ) / 2 *
      ((sampleVariance y / σ ^ 2 - 1) - Real.log (sampleVariance y / σ ^ 2)) = 0 := by linarith
  have hμ : μ = sampleMean y := by
    have hsq : (μ - sampleMean y) ^ 2 = 0 := by
      rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h2_zero).resolve_right (by positivity)) with h | h
      · exact absurd h hcard_pos.ne'
      · exact h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hσ_eq : σ = sampleStdDev y := by
    have hlog_eq : Real.log (sampleVariance y / σ ^ 2) = sampleVariance y / σ ^ 2 - 1 := by
      have hsub := (mul_eq_zero.mp h1_zero).resolve_left (by positivity)
      linarith
    have hq1 : sampleVariance y / σ ^ 2 = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos hq hne).ne hlog_eq
    have hv_eq : σ ^ 2 = sampleStdDev y ^ 2 := by
      rw [sampleStdDev_sq]
      exact ((div_eq_one_iff_eq (pow_ne_zero 2 hσ.ne')).mp hq1).symm
    exact (sq_eq_sq₀ hσ.le (sampleStdDev_nonneg y)).mp hv_eq
  exact ⟨hμ, hσ_eq⟩

end GaussianAndMLE

/-! ### Section III.A: Pairwise common area, moment overlap bound, and second-moment TV bound -/

section PairwiseCommonAreaAndMomentOverlap

private lemma sum_fin_Ioi_eq_sum_range_Ico {n_f : ℕ} (F : ℕ → ℕ → ℝ) :
    (∑ i : Fin (n_f + 1), ∑ j ∈ Finset.Ioi i, F i.1 j.1) =
      ∑ i ∈ Finset.range n_f, ∑ j ∈ Finset.Ico (i + 1) (n_f + 1), F i j := by
  have hinner : ∀ i : Fin (n_f + 1),
      (∑ j ∈ Finset.Ioi i, F i.1 j.1) = ∑ j ∈ Finset.Ico (i.1 + 1) (n_f + 1), F i.1 j := by
    intro i
    refine Finset.sum_bij (fun (j : Fin (n_f + 1)) _ ↦ j.1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ioi, Fin.lt_def] at hj
      exact Finset.mem_Ico.mpr ⟨hj, j.2⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨⟨k, hk.2⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr hk.1), rfl⟩
    · intros; rfl
  simp_rw [hinner]
  rw [Fin.sum_univ_castSucc]
  have hlast : ∑ j ∈ Finset.Ico (n_f + 1) (n_f + 1), F n_f j = 0 := by simp
  simp only [Fin.val_castSucc, Fin.val_last, hlast, add_zero]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j ∈ Finset.Ico (i + 1) (n_f + 1), F i j) n_f

private lemma sum_fin_Ioi_one_eq_choose_two (n_f : ℕ) :
    (∑ i : Fin (n_f + 1), ∑ _j ∈ Finset.Ioi i, (1 : ℝ)) = ((n_f + 1).choose 2 : ℝ) := by
  rw [sum_fin_Ioi_eq_sum_range_Ico (fun _ _ ↦ (1 : ℝ))]
  induction n_f with
  | zero => simp
  | succ m ih =>
    have hsplit : ∀ i ∈ Finset.range (m + 1),
        (∑ _j ∈ Finset.Ico (i + 1) (m + 2), (1 : ℝ)) =
          (∑ _j ∈ Finset.Ico (i + 1) (m + 1), (1 : ℝ)) + 1 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hsub : i + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp hi)
      rw [show m + 2 = (m + 1) + 1 from rfl, Finset.sum_Ico_succ_top hsub]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero, ih]
    have hch : (m + 1 + 1).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch]
    push_cast
    ring

/-- Pairwise total common area $\sum_{0 \le i < j \le n_f} (1 - d_{\mathrm{TV}}(P_i, P_j))$ across
an $(n_f + 1)$-indexed family of real measures. -/
noncomputable def pairwiseCommonArea {n_f : ℕ} (P : Fin (n_f + 1) → Measure ℝ) : ℝ :=
  ∑ i : Fin (n_f + 1), ∑ j ∈ Finset.Ioi i, (1 - probTvDist (P i) (P j))

/-- Definitional unfolding of `pairwiseCommonArea`. -/
theorem pairwiseCommonArea_def {n_f : ℕ} (P : Fin (n_f + 1) → Measure ℝ) :
    pairwiseCommonArea P =
      ∑ i : Fin (n_f + 1), ∑ j ∈ Finset.Ioi i, (1 - probTvDist (P i) (P j)) := by rfl

/-- Explicit index-range representation of `pairwiseCommonArea` as
$\sum_{i = 0}^{n_f - 1} \sum_{j = i + 1}^{n_f} (1 - d_{\mathrm{TV}}(P_i, P_j))$. -/
theorem pairwiseCommonArea_eq_sum_range_Ico {n_f : ℕ} (P : ℕ → Measure ℝ) :
    pairwiseCommonArea (fun i : Fin (n_f + 1) ↦ P i) =
      ∑ i ∈ Finset.range n_f, ∑ j ∈ Finset.Ico (i + 1) (n_f + 1),
        (1 - probTvDist (P i) (P j)) :=
  sum_fin_Ioi_eq_sum_range_Ico fun i j ↦ 1 - probTvDist (P i) (P j)

/-- Nonnegativity of `pairwiseCommonArea` for any family of probability measures. -/
theorem pairwiseCommonArea_nonneg {n_f : ℕ} (P : Fin (n_f + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] :
    0 ≤ pairwiseCommonArea P := by
  rw [pairwiseCommonArea_def]
  exact Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (probTvDist_le_one (P i) (P j))

/-- Universal upper bound `pairwiseCommonArea P ≤ (n_f + 1).choose 2`. -/
theorem pairwiseCommonArea_le_choose_two {n_f : ℕ} (P : Fin (n_f + 1) → Measure ℝ) :
    pairwiseCommonArea P ≤ ((n_f + 1).choose 2 : ℝ) := by
  rw [pairwiseCommonArea_def, ← sum_fin_Ioi_one_eq_choose_two n_f]
  exact Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ sub_le_self 1 (probTvDist_nonneg (P i) (P j))

/-- For probability measures $P_0, \dots, P_{n_f}$, `pairwiseCommonArea P = 0` holds if and only if
every distinct pair has maximal total variation distance `probTvDist (P i) (P j) = 1`. -/
theorem pairwiseCommonArea_eq_zero_iff {n_f : ℕ} (P : Fin (n_f + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] :
    pairwiseCommonArea P = 0 ↔ ∀ i j : Fin (n_f + 1), i < j → probTvDist (P i) (P j) = 1 := by
  rw [pairwiseCommonArea_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (probTvDist_le_one (P i) (P j))]
  refine ⟨fun h i j hij ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.mpr (probTvDist_le_one (P i) (P k))).mp (h i (Finset.mem_univ i))
    linarith [hi j (Finset.mem_Ioi.mpr hij)]
  · exact Finset.sum_eq_zero fun j hj ↦ by rw [h i j (Finset.mem_Ioi.mp hj), sub_self]

/-- For finite measures $P_0, \dots, P_{n_f}$, `pairwiseCommonArea P = (n_f + 1).choose 2` holds
if and only if all measures in the family are pairwise equal. -/
theorem pairwiseCommonArea_eq_choose_two_iff {n_f : ℕ} (P : Fin (n_f + 1) → Measure ℝ)
    [∀ i, IsFiniteMeasure (P i)] :
    pairwiseCommonArea P = ((n_f + 1).choose 2 : ℝ) ↔ ∀ i j : Fin (n_f + 1), P i = P j := by
  have hdiff : ((n_f + 1).choose 2 : ℝ) - pairwiseCommonArea P =
      ∑ i : Fin (n_f + 1), ∑ j ∈ Finset.Ioi i, probTvDist (P i) (P j) := by
    rw [← sum_fin_Ioi_one_eq_choose_two n_f, pairwiseCommonArea_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hzero_iff : pairwiseCommonArea P = ((n_f + 1).choose 2 : ℝ) ↔
      (∑ i : Fin (n_f + 1), ∑ j ∈ Finset.Ioi i, probTvDist (P i) (P j)) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hzero_iff, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ probTvDist_nonneg (P i) (P j)]
  refine ⟨fun h i j ↦ ?_, fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [h i j, probTvDist_self]⟩
  have hlt_eq : ∀ a b : Fin (n_f + 1), a < b → P a = P b := fun a b hab ↦ by
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ probTvDist_nonneg (P a) (P k)).mp
      (h a (Finset.mem_univ a)) b (Finset.mem_Ioi.mpr hab)
    rw [probTvDist_def] at ha
    have htv0 : tvDist (P a) (P b) = 0 := by linarith
    exact tvDist_eq_zero_iff.mp htv0
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt_eq i j hij
  · rfl
  · exact (hlt_eq j i hji).symm

/-- Closed-form pairwise first/second-moment overlap expression
$1 / 2 + (2\mu_1\mu_2 + \sigma_1^2 + \sigma_2^2) /
(2(\mu_1^2 + \mu_2^2 + \sigma_1^2 + \sigma_2^2))$. -/
noncomputable def momentOverlapPair (μ₁ σ₁ μ₂ σ₂ : ℝ) : ℝ :=
  1 / 2 + (2 * μ₁ * μ₂ + σ₁ ^ 2 + σ₂ ^ 2) / (2 * (μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2))

/-- Definitional unfolding of `momentOverlapPair`. -/
theorem momentOverlapPair_def (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    momentOverlapPair μ₁ σ₁ μ₂ σ₂ =
      1 / 2 + (2 * μ₁ * μ₂ + σ₁ ^ 2 + σ₂ ^ 2) / (2 * (μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2)) := by
  rfl

/-- Aggregate moment overlap upper bound $\sum_{0 \le i < j \le n_f}
\mathrm{momentOverlapPair}(\mu_i, \sigma_i, \mu_j, \sigma_j)$ across $(n_f + 1)$ models. -/
noncomputable def momentOverlapBound {n_f : ℕ} (μ σ : Fin (n_f + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n_f + 1), ∑ j ∈ Finset.Ioi i, momentOverlapPair (μ i) (σ i) (μ j) (σ j)

/-- Definitional unfolding of `momentOverlapBound`. -/
theorem momentOverlapBound_def {n_f : ℕ} (μ σ : Fin (n_f + 1) → ℝ) :
    momentOverlapBound μ σ =
      ∑ i : Fin (n_f + 1), ∑ j ∈ Finset.Ioi i, momentOverlapPair (μ i) (σ i) (μ j) (σ j) := by
  rfl

/-- Explicit index-range representation of `momentOverlapBound` over `Finset.range` and
`Finset.Ico`. -/
theorem momentOverlapBound_eq_sum_range_Ico {n_f : ℕ} (μ σ : ℕ → ℝ) :
    momentOverlapBound (fun i : Fin (n_f + 1) ↦ μ i) (fun i : Fin (n_f + 1) ↦ σ i) =
      ∑ i ∈ Finset.range n_f, ∑ j ∈ Finset.Ico (i + 1) (n_f + 1),
        momentOverlapPair (μ i) (σ i) (μ j) (σ j) :=
  sum_fin_Ioi_eq_sum_range_Ico fun i j ↦ momentOverlapPair (μ i) (σ i) (μ j) (σ j)

/-- Symmetry of `momentOverlapPair` under exchanging $(\mu_1, \sigma_1)$ and $(\mu_2, \sigma_2)$. -/
theorem momentOverlapPair_comm (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    momentOverlapPair μ₁ σ₁ μ₂ σ₂ = momentOverlapPair μ₂ σ₂ μ₁ σ₁ := by
  rw [momentOverlapPair_def, momentOverlapPair_def]
  congr 1
  congr 1 <;> ring

/-- Equivalent $1 - \Delta$ representation of `momentOverlapPair` when the combined second-moment
denominator $\mu_1^2 + \mu_2^2 + \sigma_1^2 + \sigma_2^2$ is nonzero. -/
theorem momentOverlapPair_eq_one_sub {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (h : μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2 ≠ 0) :
    momentOverlapPair μ₁ σ₁ μ₂ σ₂ =
      1 - (μ₁ - μ₂) ^ 2 / (2 * (μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2)) := by
  rw [momentOverlapPair_def]
  field_simp
  ring

/-- Nonnegativity `0 ≤ momentOverlapPair μ₁ σ₁ μ₂ σ₂` for all real arguments. -/
theorem momentOverlapPair_nonneg (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    0 ≤ momentOverlapPair μ₁ σ₁ μ₂ σ₂ := by
  rw [momentOverlapPair_def]
  set D : ℝ := μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2
  have hD_nn : 0 ≤ D := by positivity
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · rw [← hD0]; norm_num
  · have hident : 1 / 2 + (2 * μ₁ * μ₂ + σ₁ ^ 2 + σ₂ ^ 2) / (2 * D) =
        ((μ₁ + μ₂) ^ 2 + 2 * σ₁ ^ 2 + 2 * σ₂ ^ 2) / (2 * D) := by
      have hne : D ≠ 0 := hD_pos.ne'
      field_simp
      dsimp [D]
      ring
    rw [hident]
    positivity

/-- Lower bound `1 / 2 ≤ momentOverlapPair μ₁ σ₁ μ₂ σ₂` whenever
`0 ≤ 2 * μ₁ * μ₂ + σ₁ ^ 2 + σ₂ ^ 2`. -/
theorem half_le_momentOverlapPair {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (h : 0 ≤ 2 * μ₁ * μ₂ + σ₁ ^ 2 + σ₂ ^ 2) :
    1 / 2 ≤ momentOverlapPair μ₁ σ₁ μ₂ σ₂ := by
  rw [momentOverlapPair_def]
  have hden : 0 ≤ 2 * (μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2) := by positivity
  linarith [div_nonneg h hden]

/-- Lower bound `1 / 2 ≤ momentOverlapPair μ₁ σ₁ μ₂ σ₂` when both means are nonnegative
(`0 ≤ μ₁` and `0 ≤ μ₂`). -/
theorem half_le_momentOverlapPair_of_nonneg {μ₁ σ₁ μ₂ σ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) :
    1 / 2 ≤ momentOverlapPair μ₁ σ₁ μ₂ σ₂ :=
  half_le_momentOverlapPair (by positivity)

/-- Universal upper bound `momentOverlapPair μ₁ σ₁ μ₂ σ₂ ≤ 1` for all real arguments. -/
theorem momentOverlapPair_le_one (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    momentOverlapPair μ₁ σ₁ μ₂ σ₂ ≤ 1 := by
  by_cases hD : μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2 = 0
  · rw [momentOverlapPair_def, hD]; norm_num
  · rw [momentOverlapPair_eq_one_sub hD]
    have hq : 0 ≤ (μ₁ - μ₂) ^ 2 / (2 * (μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2)) := by positivity
    linarith

/-- When $\mu_1^2 + \mu_2^2 + \sigma_1^2 + \sigma_2^2 \ne 0$, `momentOverlapPair μ₁ σ₁ μ₂ σ₂ = 1`
holds if and only if $\mu_1 = \mu_2$. -/
theorem momentOverlapPair_eq_one_iff {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (h : μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2 ≠ 0) :
    momentOverlapPair μ₁ σ₁ μ₂ σ₂ = 1 ↔ μ₁ = μ₂ := by
  rw [momentOverlapPair_eq_one_sub h]
  have h2 : 2 * (μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2) ≠ 0 := mul_ne_zero two_ne_zero h
  refine ⟨fun heq ↦ ?_, fun hμ ↦ by rw [hμ, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]⟩
  have hdiv : (μ₁ - μ₂) ^ 2 / (2 * (μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2)) = 0 := by linarith
  have hsq : (μ₁ - μ₂) ^ 2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right h2
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma sq_integral_abs_le_integral_sq_mul_univ (ν : Measure ℝ) [IsFiniteMeasure ν]
    (h1 : Integrable (fun y : ℝ ↦ |y|) ν) (h2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) :
    (∫ y, |y| ∂ν) ^ 2 ≤ (∫ y, y ^ 2 ∂ν) * ν.real Set.univ := by
  set M : ℝ := ν.real Set.univ
  have hM_nn : 0 ≤ M := measureReal_nonneg
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hν_univ : ν Set.univ = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top ν Set.univ)).mp hM0.symm
    have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp hν_univ
    simp [hν0, M]
  · set A : ℝ := ∫ y, |y| ∂ν
    set B : ℝ := ∫ y, y ^ 2 ∂ν
    let c : ℝ := A / M
    have h_nonneg : 0 ≤ ∫ y, (|y| - c) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun y : ℝ ↦ (|y| - c) ^ 2) =
        fun y : ℝ ↦ (y ^ 2 - 2 * c * |y|) + c ^ 2 := by
      ext y; rw [sub_sq, sq_abs]; ring
    have hc_int : Integrable (fun _ : ℝ ↦ c ^ 2) ν := integrable_const (c ^ 2)
    have hm_int : Integrable (fun y : ℝ ↦ 2 * c * |y|) ν := h1.const_mul (2 * c)
    have hsub_int : Integrable (fun y : ℝ ↦ y ^ 2 - 2 * c * |y|) ν := h2.sub hm_int
    rw [hexp, integral_add hsub_int hc_int, integral_sub h2 hm_int,
      integral_const_mul, integral_const, smul_eq_mul] at h_nonneg
    have hcalc : B - 2 * c * A + M * c ^ 2 = B - A ^ 2 / M := by
      dsimp [c]
      field_simp [hM_pos.ne']
      ring
    have hsub : 0 ≤ B - A ^ 2 / M := by linarith
    have hdiv : A ^ 2 / M ≤ B := sub_nonneg.mp hsub
    exact (div_le_iff₀ hM_pos).mp hdiv

/-- **Second-moment Cauchy–Schwarz total-variation inequality**: for any two probability measures
$P_1, P_2$ on $\mathbb{R}$ with finite second moments (`MemLp id 2`),
$\left(\int y\,\mathrm{d}P_1 - \int y\,\mathrm{d}P_2\right)^2 \le
2 \left(\mu_1^2 + \mu_2^2 + \mathrm{Var}(P_1) + \mathrm{Var}(P_2)\right) d_{\mathrm{TV}}(P_1, P_2)$.
-/
theorem sq_integral_sub_le_two_mul_secondMoment_mul_probTvDist
    (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : MemLp id 2 P₁) (h₂ : MemLp id 2 P₂) :
    (∫ y, y ∂P₁ - ∫ y, y ∂P₂) ^ 2 ≤
      2 * ((∫ y, y ∂P₁) ^ 2 + (∫ y, y ∂P₂) ^ 2 + variance id P₁ + variance id P₂) *
        probTvDist P₁ P₂ := by
  set s := P₁.toSignedMeasure - P₂.toSignedMeasure with hs
  set j := s.toJordanDecomposition with hj
  have hpos_le : j.posPart ≤ P₁ := (Measure.le_add_left le_rfl).trans_eq
    (inf_add_toJordanDecomposition_posPart (μ := P₁) (ν := P₂))
  have hneg_le : j.negPart ≤ P₂ := (Measure.le_add_left le_rfl).trans_eq
    (inf_add_toJordanDecomposition_negPart (μ := P₁) (ν := P₂))
  have hmeas_eq : P₁ + j.negPart = P₂ + j.posPart :=
    add_toJordanDecomposition_negPart_eq (μ := P₁) (ν := P₂)
  have hint₁ : Integrable (fun y : ℝ ↦ y) P₁ := h₁.integrable one_le_two
  have hint₂ : Integrable (fun y : ℝ ↦ y) P₂ := h₂.integrable one_le_two
  have hsq₁ : Integrable (fun y : ℝ ↦ y ^ 2) P₁ := h₁.integrable_sq
  have hsq₂ : Integrable (fun y : ℝ ↦ y ^ 2) P₂ := h₂.integrable_sq
  have heq : ∫ y, y ∂P₁ + ∫ y, y ∂j.negPart = ∫ y, y ∂P₂ + ∫ y, y ∂j.posPart := by
    rw [← integral_add_measure hint₁ (hint₂.mono_measure hneg_le), hmeas_eq,
      integral_add_measure hint₂ (hint₁.mono_measure hpos_le)]
  let ν : Measure ℝ := j.posPart + j.negPart
  have habs_ν : Integrable (fun y : ℝ ↦ |y|) ν :=
    (hint₁.abs.mono_measure hpos_le).add_measure (hint₂.abs.mono_measure hneg_le)
  have hsq_ν : Integrable (fun y : ℝ ↦ y ^ 2) ν :=
    (hsq₁.mono_measure hpos_le).add_measure (hsq₂.mono_measure hneg_le)
  have hdiff_le : |∫ y, y ∂P₁ - ∫ y, y ∂P₂| ≤ ∫ y, |y| ∂ν := by
    calc |∫ y, y ∂P₁ - ∫ y, y ∂P₂|
      _ = |∫ y, y ∂j.posPart - ∫ y, y ∂j.negPart| := by congr 1; linarith
      _ ≤ |∫ y, y ∂j.posPart| + |∫ y, y ∂j.negPart| := abs_sub _ _
      _ ≤ (∫ y, |y| ∂j.posPart) + ∫ y, |y| ∂j.negPart :=
          add_le_add (abs_integral_le_integral_abs) (abs_integral_le_integral_abs)
      _ = ∫ y, |y| ∂ν := (integral_add_measure
          (hint₁.abs.mono_measure hpos_le) (hint₂.abs.mono_measure hneg_le)).symm
  have hsq_diff : (∫ y, y ∂P₁ - ∫ y, y ∂P₂) ^ 2 ≤ (∫ y, |y| ∂ν) ^ 2 := by
    rw [← sq_abs (∫ y, y ∂P₁ - ∫ y, y ∂P₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
  have hcs := sq_integral_abs_le_integral_sq_mul_univ ν habs_ν hsq_ν
  have hB_le : ∫ y, y ^ 2 ∂ν ≤ (∫ y, y ^ 2 ∂P₁) + ∫ y, y ^ 2 ∂P₂ := by
    rw [integral_add_measure (hsq₁.mono_measure hpos_le) (hsq₂.mono_measure hneg_le)]
    exact add_le_add
      (integral_mono_measure hpos_le (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq₁)
      (integral_mono_measure hneg_le (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq₂)
  have hm₂_1 : ∫ y, y ^ 2 ∂P₁ = (∫ y, y ∂P₁) ^ 2 + variance id P₁ := by
    have hv := variance_eq_sub h₁
    dsimp at hv
    linarith
  have hm₂_2 : ∫ y, y ^ 2 ∂P₂ = (∫ y, y ∂P₂) ^ 2 + variance id P₂ := by
    have hv := variance_eq_sub h₂
    dsimp at hv
    linarith
  have hν_univ : ν.real Set.univ = 2 * probTvDist P₁ P₂ := by
    have htv : j.posPart.real Set.univ + j.negPart.real Set.univ = tvDist P₁ P₂ := by
      rw [tvDist, etvDist_eq_posPart_univ_add_negPart_univ, ← hs, ← hj,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measureReal_def, measureReal_def]
    rw [show ν.real Set.univ = j.posPart.real Set.univ + j.negPart.real Set.univ from
      measureReal_add_apply, htv, probTvDist_def]
    ring
  calc (∫ y, y ∂P₁ - ∫ y, y ∂P₂) ^ 2
    _ ≤ (∫ y, |y| ∂ν) ^ 2 := hsq_diff
    _ ≤ (∫ y, y ^ 2 ∂ν) * ν.real Set.univ := hcs
    _ ≤ ((∫ y, y ^ 2 ∂P₁) + ∫ y, y ^ 2 ∂P₂) * ν.real Set.univ :=
        mul_le_mul_of_nonneg_right hB_le measureReal_nonneg
    _ = 2 * ((∫ y, y ∂P₁) ^ 2 + (∫ y, y ∂P₂) ^ 2 + variance id P₁ + variance id P₂) *
          probTvDist P₁ P₂ := by
        rw [hm₂_1, hm₂_2, hν_univ]
        ring

/-- Pairwise overlap upper bound for any two probability measures $P_1, P_2$ on $\mathbb{R}$ with
finite second moments (`MemLp id 2`), means $\mu_1, \mu_2$, variances $\sigma_1^2, \sigma_2^2$, and
positive combined second moment $\mu_1^2 + \mu_2^2 + \sigma_1^2 + \sigma_2^2 > 0$:
$1 - d_{\mathrm{TV}}(P_1, P_2) \le \mathrm{momentOverlapPair}(\mu_1, \sigma_1, \mu_2, \sigma_2)$. -/
theorem one_sub_probTvDist_le_momentOverlapPair {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : MemLp id 2 P₁) (h₂ : MemLp id 2 P₂)
    {μ₁ σ₁ μ₂ σ₂ : ℝ} (hμ₁ : ∫ y, y ∂P₁ = μ₁) (hμ₂ : ∫ y, y ∂P₂ = μ₂)
    (hσ₁ : variance id P₁ = σ₁ ^ 2) (hσ₂ : variance id P₂ = σ₂ ^ 2)
    (hpos : 0 < μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2) :
    1 - probTvDist P₁ P₂ ≤ momentOverlapPair μ₁ σ₁ μ₂ σ₂ := by
  have hcs := sq_integral_sub_le_two_mul_secondMoment_mul_probTvDist P₁ P₂ h₁ h₂
  rw [hμ₁, hμ₂, hσ₁, hσ₂] at hcs
  have h2pos : 0 < 2 * (μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2) := mul_pos two_pos hpos
  have hdiv : (μ₁ - μ₂) ^ 2 / (2 * (μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2)) ≤ probTvDist P₁ P₂ :=
    (div_le_iff₀ h2pos).mpr (by linarith)
  rw [momentOverlapPair_eq_one_sub hpos.ne']
  linarith

/-- Distribution-free pairwise common-area upper bound: for any $(n_f + 1)$-family of $L^2$
probability measures $P_0, \dots, P_{n_f}$ on $\mathbb{R}$ with means $\mu_i$, variances
$\sigma_i^2$, and positive pairwise second-moment sums,
`pairwiseCommonArea P ≤ momentOverlapBound μ σ`. -/
theorem pairwiseCommonArea_le_momentOverlapBound {n_f : ℕ}
    (P : Fin (n_f + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    (hL2 : ∀ i, MemLp id 2 (P i)) {μ σ : Fin (n_f + 1) → ℝ}
    (hμ : ∀ i, ∫ y, y ∂P i = μ i) (hσ : ∀ i, variance id (P i) = σ i ^ 2)
    (hpos : ∀ i j : Fin (n_f + 1), i < j → 0 < μ i ^ 2 + μ j ^ 2 + σ i ^ 2 + σ j ^ 2) :
    pairwiseCommonArea P ≤ momentOverlapBound μ σ := by
  rw [pairwiseCommonArea_def, momentOverlapBound_def]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
    one_sub_probTvDist_le_momentOverlapPair (hL2 i) (hL2 j) (hμ i) (hμ j) (hσ i) (hσ j)
      (hpos i j (Finset.mem_Ioi.mp hj))

/-- Closed-form first/second-moment upper bound on the pairwise common area of $(n_f + 1)$
Gaussian output laws $\mathcal{N}(\mu_i, \sigma_i^2)$ with positive standard deviations
$\sigma_i > 0$. -/
theorem pairwiseCommonArea_gaussianStdMeasure_le_momentOverlapBound {n_f : ℕ}
    (μ σ : Fin (n_f + 1) → ℝ) (hσ : ∀ i, 0 < σ i) :
    pairwiseCommonArea (fun i ↦ gaussianStdMeasure (μ i) (σ i)) ≤
      momentOverlapBound μ σ :=
  pairwiseCommonArea_le_momentOverlapBound
    (fun i ↦ gaussianStdMeasure (μ i) (σ i))
    (fun i ↦ memLp_id_gaussianStdMeasure (μ i) (σ i) 2)
    (fun i ↦ integral_id_gaussianStdMeasure (μ i) (σ i))
    (fun i ↦ variance_id_gaussianStdMeasure (μ i) (σ i))
    (fun i _ _ ↦ by have := hσ i; positivity)

/-- Explicit index-range and density formulation of the Gaussian pairwise common-area bound over
$0 \le i < j \le n_f$. -/
theorem sum_one_sub_probTvDist_gaussianPDFReal_le {n_f : ℕ} (μ σ : ℕ → ℝ)
    (hσ : ∀ i < n_f + 1, 0 < σ i) :
    (∑ i ∈ Finset.range n_f, ∑ j ∈ Finset.Ico (i + 1) (n_f + 1),
        (1 - probTvDist
          (volume.withDensity (fun y ↦
            ENNReal.ofReal (gaussianPDFReal (μ i) (NNReal.mk (σ i ^ 2) (sq_nonneg (σ i))) y)))
          (volume.withDensity (fun y ↦
            ENNReal.ofReal (gaussianPDFReal (μ j) (NNReal.mk (σ j ^ 2) (sq_nonneg (σ j))) y))))) ≤
      ∑ i ∈ Finset.range n_f, ∑ j ∈ Finset.Ico (i + 1) (n_f + 1),
        (1 / 2 + (2 * μ i * μ j + σ i ^ 2 + σ j ^ 2) /
          (2 * (μ i ^ 2 + μ j ^ 2 + σ i ^ 2 + σ j ^ 2))) := by
  have hlhs :
      (∑ i ∈ Finset.range n_f, ∑ j ∈ Finset.Ico (i + 1) (n_f + 1),
          (1 - probTvDist
            (volume.withDensity (fun y ↦
              ENNReal.ofReal (gaussianPDFReal (μ i) (NNReal.mk (σ i ^ 2) (sq_nonneg (σ i))) y)))
            (volume.withDensity (fun y ↦
              ENNReal.ofReal (gaussianPDFReal (μ j) (NNReal.mk (σ j ^ 2) (sq_nonneg (σ j))) y))))) =
        pairwiseCommonArea (fun i : Fin (n_f + 1) ↦ gaussianStdMeasure (μ i) (σ i)) := by
    rw [pairwiseCommonArea_eq_sum_range_Ico (fun k ↦ gaussianStdMeasure (μ k) (σ k))]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hi_lt : i < n_f + 1 := (Finset.mem_range.mp hi).trans (Nat.lt_succ_self n_f)
    have hj_lt : j < n_f + 1 := (Finset.mem_Ico.mp hj).2
    rw [gaussianStdMeasure_eq_withDensity (μ i) (hσ i hi_lt),
      gaussianStdMeasure_eq_withDensity (μ j) (hσ j hj_lt)]
  simp_rw [← momentOverlapPair_def]
  rw [hlhs, ← momentOverlapBound_eq_sum_range_Ico μ σ]
  exact pairwiseCommonArea_gaussianStdMeasure_le_momentOverlapBound
    (fun i ↦ μ i) (fun i ↦ σ i) (fun i ↦ hσ i i.2)

end PairwiseCommonAreaAndMomentOverlap

end Papers.arxiv_2108_05091
