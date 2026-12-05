module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Aimar, Ivana Gómez, "Approximating the
   identity of convolution with random mean and random variance", arXiv:2101.07867v1 (2021),
   https://arxiv.org/abs/2101.07867 (published 2022, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125701). Original preprint copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07867.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Baire.Lemmas
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

/-!
# Maximal Convolution Operators with Random Mean and Random Variance

Formalization of Section 3 (Proposition 3.1 and Zó's 1976 Theorem 2 via Calderón–Zygmund
decomposition) of `arXiv:2101.07867v1`.

## Main declarations

- `meanOperatorENNReal_eq_lintegral_averagedKernel`, `meanOperator_eq_integral_averagedKernel`:
  Proposition 3.1(a), expressing `m_j(f)(x)` as convolution against `K_j`.
- `averagedKernelENNReal_eq_radial_of_mean_zero`, `averagedKernel_eq_radial_of_mean_zero`:
  Proposition 3.1(b), radial reduction of `K_j` when `y_j = 0`.
- `meanOperatorENNReal_eq_lintegral_meanLaw_of_scale_zero`,
  `meanOperator_eq_integral_meanLaw_of_scale_zero`: Proposition 3.1(c), translation law reduction
  when `ε_j = 0`.
- `averagedKernelENNReal_selfSimilar`, `averagedKernel_selfSimilar`: Proposition 3.1(d),
  self-similar scaling `K_j(x) = j^n K(jx)` of averaged kernels.
- `zo_maximalConvolution_weakTypeOneOne`: Zó's 1976 weak type `(1, 1)` maximal theorem for
  nonnegative translation-invariant kernel families satisfying uniform `L¹` and Hörmander bounds.

## Source correspondence

- `main.tex`, Section 3 (lines 276–305).
-/

public section

namespace Papers.arxiv_2101_07867

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section Proposition31

/-- Extended-nonnegative convolution representation of `m_j(f)(x)` against the averaged kernel
`K_j` associated with the joint law `Π_j` of `(ε, y)`. -/
theorem meanOperatorENNReal_eq_lintegral_averagedKernel {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ε : Ω → ℝ} (hε : Measurable ε)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy : Measurable y)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin n)) :
    meanOperatorENNReal φ ε y ℙ f x =
      ∫⁻ z, averagedKernelENNReal φ (jointLaw ℙ ε y hε hy) (x - z) * f z := by
  have hmeas_prod : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (dilateRadialKernel n φ (ε p.1) (x - y p.1 - p.2)) * f p.2) := by
    simp only [dilateRadialKernel_apply]
    refine (ENNReal.measurable_ofReal.comp ?_).mul (hf.comp measurable_snd)
    have h1 : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦ (ε p.1)⁻¹ ^ n) :=
      (hε.comp measurable_fst).inv.pow_const n
    have h2 : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦
        φ (‖x - y p.1 - p.2‖ / ε p.1)) :=
      hφ.comp ((((measurable_const.sub (hy.comp measurable_fst)).sub
        measurable_snd).norm).div (hε.comp measurable_fst))
    exact h1.mul h2
  rw [meanOperatorENNReal_def, lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  have hmeas_inner : Measurable (fun ω : Ω ↦
      ENNReal.ofReal (dilateRadialKernel n φ (ε ω) (x - y ω - z))) := by
    simp only [dilateRadialKernel_apply]
    refine ENNReal.measurable_ofReal.comp ?_
    exact (hε.inv.pow_const n).mul
      (hφ.comp (((measurable_const.sub hy).sub_const z).norm.div hε))
  rw [lintegral_mul_const _ hmeas_inner]
  congr 1
  have hmeas_ker : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (dilateRadialKernel n φ p.1 (x - z - p.2))) := by
    simp only [dilateRadialKernel_apply]
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_fst.inv.pow_const n).mul
      (hφ.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst))
  rw [averagedKernelENNReal_def, jointLaw_coe, lintegral_map hmeas_ker (hε.prodMk hy)]
  refine lintegral_congr fun ω ↦ ?_
  rw [sub_right_comm]

/-- Bochner-integral convolution representation `m_j(f)(x) = ∫ z, K_j(x - z) * f(z)` against the
averaged kernel of the joint law `Π_j`, assuming product integrability. -/
theorem meanOperator_eq_integral_averagedKernel {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ε : Ω → ℝ} (hε : Measurable ε)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy : Measurable y)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n))
    (hint : Integrable (Function.uncurry fun (ω : Ω) (z : EuclideanSpace ℝ (Fin n)) ↦
      dilateRadialKernel n φ (ε ω) (x - y ω - z) * f z) (ℙ.prod volume)) :
    meanOperator φ ε y ℙ f x =
      ∫ z, averagedKernel φ (jointLaw ℙ ε y hε hy) (x - z) * f z := by
  rw [meanOperator_def, integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [integral_mul_const]
  congr 1
  have hmeas_ker : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      dilateRadialKernel n φ p.1 (x - z - p.2)) := by
    simp only [dilateRadialKernel_apply]
    exact (measurable_fst.inv.pow_const n).mul
      (hφ.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst))
  rw [averagedKernel_def, jointLaw_coe,
    integral_map (hε.prodMk hy).aemeasurable hmeas_ker.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [sub_right_comm]

/-- Extended-nonnegative radial reduction of the averaged kernel: when `y = 0`,
`averagedKernelENNReal` reduces to the radial scale mixture against `scaleLaw ℙ ε hε`. -/
theorem averagedKernelENNReal_eq_radial_of_mean_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ε : Ω → ℝ} (hε : Measurable ε)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy : Measurable y) (hy_zero : y = 0)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] (x : EuclideanSpace ℝ (Fin n)) :
    averagedKernelENNReal φ (jointLaw ℙ ε y hε hy) x =
      ∫⁻ s, ENNReal.ofReal ((s⁻¹) ^ n * φ (‖x‖ / s)) ∂(scaleLaw ℙ ε hε) := by
  have hmeas_ker : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (dilateRadialKernel n φ p.1 (x - p.2))) := by
    simp only [dilateRadialKernel_apply]
    exact ENNReal.measurable_ofReal.comp ((measurable_fst.inv.pow_const n).mul
      (hφ.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst)))
  have hmeas_s : Measurable (fun s : ℝ ↦ ENNReal.ofReal ((s⁻¹) ^ n * φ (‖x‖ / s))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_inv.pow_const n).mul (hφ.comp (measurable_const.div measurable_id)))
  rw [averagedKernelENNReal_def, jointLaw_coe, lintegral_map hmeas_ker (hε.prodMk hy),
    scaleLaw_coe, lintegral_map hmeas_s hε]
  refine lintegral_congr fun ω ↦ ?_
  simp [hy_zero]

/-- Real-valued radial reduction of the averaged kernel: when `y = 0`,
`K_j(x) = ∫ s, s⁻ⁿ φ(‖x‖ / s) dν_j(s)`. -/
theorem averagedKernel_eq_radial_of_mean_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ε : Ω → ℝ} (hε : Measurable ε)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy : Measurable y) (hy_zero : y = 0)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] (x : EuclideanSpace ℝ (Fin n)) :
    averagedKernel φ (jointLaw ℙ ε y hε hy) x =
      ∫ s, (s⁻¹) ^ n * φ (‖x‖ / s) ∂(scaleLaw ℙ ε hε) := by
  have hmeas_ker : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      dilateRadialKernel n φ p.1 (x - p.2)) := by
    simp only [dilateRadialKernel_apply]
    exact (measurable_fst.inv.pow_const n).mul
      (hφ.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst))
  have hmeas_s : Measurable (fun s : ℝ ↦ (s⁻¹) ^ n * φ (‖x‖ / s)) :=
    (measurable_inv.pow_const n).mul (hφ.comp (measurable_const.div measurable_id))
  rw [averagedKernel_def, jointLaw_coe,
    integral_map (hε.prodMk hy).aemeasurable hmeas_ker.aestronglyMeasurable,
    scaleLaw_coe, integral_map hε.aemeasurable hmeas_s.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [hy_zero]

/-- Extended-nonnegative random-mean reduction (zero-scale limit):
`∫⁻ ω, f (x - y ω) dℙ = ∫⁻ u, f (x - u) dμ(u)` where `μ = meanLaw ℙ y hy`. -/
theorem meanOperatorENNReal_eq_lintegral_meanLaw_of_scale_zero {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {y : Ω → EuclideanSpace ℝ (Fin n)} (hy : Measurable y)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ ω, f (x - y ω) ∂ℙ = ∫⁻ u, f (x - u) ∂(meanLaw ℙ y hy) := by
  rw [meanLaw_coe]
  exact (lintegral_map (hf.comp (measurable_const.sub measurable_id)) hy).symm

/-- Bochner-integral random-mean reduction (zero-scale limit):
`∫ ω, f (x - y ω) dℙ = ∫ u, f (x - u) dμ(u)` where `μ = meanLaw ℙ y hy`. -/
theorem meanOperator_eq_integral_meanLaw_of_scale_zero {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {y : Ω → EuclideanSpace ℝ (Fin n)} (hy : Measurable y)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, f (x - y ω) ∂ℙ = ∫ u, f (x - u) ∂(meanLaw ℙ y hy) := by
  rw [meanLaw_coe]
  exact (integral_map hy.aemeasurable
    (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).symm

private theorem dilateRadialKernel_inv_scale {n : ℕ} (φ : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (s : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    dilateRadialKernel n φ (r⁻¹ * s) (x - r⁻¹ • y) =
      r ^ n * dilateRadialKernel n φ s (r • x - y) := by
  rw [dilateRadialKernel_def, dilateRadialKernel_def, mul_inv, inv_inv, mul_pow,
    show x - r⁻¹ • y = r⁻¹ • (r • x - y) by rw [smul_sub, inv_smul_smul₀ hr.ne'],
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    mul_div_mul_left _ _ (inv_ne_zero hr.ne')]
  ring

/-- Extended-nonnegative self-similarity scaling for averaged kernels: if `π_j` is the pushforward
of `π` under `(s, y) ↦ (j⁻¹ s, j⁻¹ y)` for `1 ≤ j`, then `K_j(x) = j^n K(jx)`. -/
theorem averagedKernelENNReal_selfSimilar {n : ℕ} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (π π_j : Measure (ℝ × EuclideanSpace ℝ (Fin n))) {j : ℕ} (hj : 1 ≤ j)
    (hsim : π_j = π.map (fun p ↦ (((j : ℝ))⁻¹ * p.1, ((j : ℝ))⁻¹ • p.2)))
    (x : EuclideanSpace ℝ (Fin n)) :
    averagedKernelENNReal φ π_j x =
      ENNReal.ofReal ((j : ℝ) ^ n) * averagedKernelENNReal φ π ((j : ℝ) • x) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hmap_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (((j : ℝ))⁻¹ * p.1, ((j : ℝ))⁻¹ • p.2)) :=
    (measurable_const.mul measurable_fst).prodMk (measurable_snd.const_smul (((j : ℝ))⁻¹))
  have hker_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (dilateRadialKernel n φ p.1 (x - p.2))) := by
    simp only [dilateRadialKernel_apply]
    exact ENNReal.measurable_ofReal.comp ((measurable_fst.inv.pow_const n).mul
      (hφ.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst)))
  have hker_j_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (dilateRadialKernel n φ p.1 ((j : ℝ) • x - p.2))) := by
    simp only [dilateRadialKernel_apply]
    exact ENNReal.measurable_ofReal.comp ((measurable_fst.inv.pow_const n).mul
      (hφ.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst)))
  rw [averagedKernelENNReal_def, hsim, lintegral_map hker_meas hmap_meas,
    averagedKernelENNReal_def, ← lintegral_const_mul _ hker_j_meas]
  refine lintegral_congr fun p ↦ ?_
  dsimp only
  rw [dilateRadialKernel_inv_scale φ hj_pos, ENNReal.ofReal_mul (pow_nonneg hj_pos.le n)]

/-- Real-valued self-similarity scaling for averaged kernels: if `π_j` is the pushforward of `π`
under `(s, y) ↦ (j⁻¹ s, j⁻¹ y)` for `1 ≤ j`, then `K_j(x) = j^n K(jx)`. -/
theorem averagedKernel_selfSimilar {n : ℕ} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (π π_j : Measure (ℝ × EuclideanSpace ℝ (Fin n))) {j : ℕ} (hj : 1 ≤ j)
    (hsim : π_j = π.map (fun p ↦ (((j : ℝ))⁻¹ * p.1, ((j : ℝ))⁻¹ • p.2)))
    (x : EuclideanSpace ℝ (Fin n)) :
    averagedKernel φ π_j x =
      (j : ℝ) ^ n * averagedKernel φ π ((j : ℝ) • x) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hmap_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (((j : ℝ))⁻¹ * p.1, ((j : ℝ))⁻¹ • p.2)) :=
    (measurable_const.mul measurable_fst).prodMk (measurable_snd.const_smul (((j : ℝ))⁻¹))
  have hker_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      dilateRadialKernel n φ p.1 (x - p.2)) := by
    simp only [dilateRadialKernel_apply]
    exact (measurable_fst.inv.pow_const n).mul
      (hφ.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst))
  rw [averagedKernel_def, hsim,
    integral_map hmap_meas.aemeasurable hker_meas.aestronglyMeasurable,
    averagedKernel_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  exact dilateRadialKernel_inv_scale φ hj_pos p.1 x p.2

end Proposition31

section ZoWeakType

private theorem lintegral_mul_eq_of_measurable_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w g h : α → ℝ≥0∞} (hw : Measurable w) (hw_top : ∀ z, w z ≠ ∞)
    (hg_meas : Measurable g) (hgh : g ≤ h) (hint : ∫⁻ z, h z ∂μ ≠ ∞)
    (heq : ∫⁻ z, g z ∂μ = ∫⁻ z, h z ∂μ) :
    ∫⁻ z, w z * h z ∂μ = ∫⁻ z, w z * g z ∂μ := by
  refine le_antisymm ?_ (lintegral_mono fun z ↦ mul_le_mul_right (hgh z) _)
  rw [lintegral_def]
  refine iSup₂_le fun φ hφ_le ↦ ?_
  let g' : α → ℝ≥0∞ := fun z ↦ max (g z) (φ z / w z)
  have hg'_meas : Measurable g' := hg_meas.max (φ.measurable.div hw)
  have hg'_le : g' ≤ h := fun z ↦ by
    refine max_le (hgh z) ?_
    rcases eq_or_ne (w z) 0 with hw0 | hw0
    · have hφ0 : φ z ≤ 0 := by simpa [hw0] using hφ_le z
      rw [nonpos_iff_eq_zero.mp hφ0, ENNReal.zero_div]
      exact zero_le
    · exact (ENNReal.div_le_iff_le_mul (Or.inl hw0) (Or.inl (hw_top z))).mpr
        (by simpa [mul_comm] using hφ_le z)
  have hg'_int : ∫⁻ z, g' z ∂μ = ∫⁻ z, g z ∂μ := by
    refine le_antisymm ?_ (lintegral_mono fun z ↦ le_max_left _ _)
    exact (lintegral_mono hg'_le).trans heq.symm.le
  have hae : g =ᵐ[μ] g' :=
    ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall fun z ↦ le_max_left _ _)
      (heq ▸ hint) hg'_meas.aemeasurable hg'_int.le
  calc φ.lintegral μ = ∫⁻ z, φ z ∂μ := (SimpleFunc.lintegral_eq_lintegral φ μ).symm
    _ ≤ ∫⁻ z, w z * g' z ∂μ := by
        refine lintegral_mono fun z ↦ ?_
        rcases eq_or_ne (w z) 0 with hw0 | hw0
        · have hφ0 : φ z ≤ 0 := by simpa [hw0] using hφ_le z
          simp [nonpos_iff_eq_zero.mp hφ0]
        · have hdiv := (ENNReal.div_le_iff_le_mul (Or.inl hw0) (Or.inl (hw_top z))).mp
            (le_max_right (g z) (φ z / w z))
          simpa [mul_comm] using hdiv
    _ = ∫⁻ z, w z * g z ∂μ :=
        lintegral_congr_ae (hae.symm.mono fun z hz ↦ by dsimp only; rw [hz])

private theorem exists_integrable_nonneg_of_lintegral_lt_top {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∫⁻ z, ‖f z‖ₑ ≠ ∞) :
    ∃ f₁ : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable f₁ ∧ (∀ z, 0 ≤ f₁ z) ∧ Integrable f₁ ∧
      (∫⁻ z, ‖f₁ z‖ₑ = ∫⁻ z, ‖f z‖ₑ) ∧
      ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}, Measurable w → (∀ z, w z ≠ ∞) →
        ∫⁻ z, w z * ‖f z‖ₑ = ∫⁻ z, w z * ‖f₁ z‖ₑ := by
  obtain ⟨g, hg_meas, hg_le, hg_eq⟩ := exists_measurable_le_lintegral_eq volume (fun z ↦ ‖f z‖ₑ)
  have hg_lt : ∫⁻ z, g z < ∞ := hg_eq.symm.trans_lt hf.lt_top
  have hg_ae_lt : ∀ᵐ z, g z < ∞ := ae_lt_top hg_meas hg_lt.ne
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (g z).toReal
  have hf₁_meas : Measurable f₁ := hg_meas.ennreal_toReal
  have hf₁_nonneg : ∀ z, 0 ≤ f₁ z := fun _ ↦ ENNReal.toReal_nonneg
  have hf₁_ae_eq : (fun z ↦ ‖f₁ z‖ₑ) =ᵐ[volume] g := by
    filter_upwards [hg_ae_lt] with z hz
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf₁_nonneg z), ENNReal.ofReal_toReal hz.ne]
  have hf₁_lint : ∫⁻ z, ‖f₁ z‖ₑ = ∫⁻ z, ‖f z‖ₑ := by
    rw [lintegral_congr_ae hf₁_ae_eq, ← hg_eq]
  have hf₁_int : Integrable f₁ :=
    ⟨hf₁_meas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr (hf₁_lint ▸ hf.lt_top)⟩
  refine ⟨f₁, hf₁_meas, hf₁_nonneg, hf₁_int, hf₁_lint, fun {w} hw hw_top ↦ ?_⟩
  rw [lintegral_mul_eq_of_measurable_le hw hw_top hg_meas hg_le hf hg_eq.symm]
  exact lintegral_congr_ae (hf₁_ae_eq.symm.mono fun z hz ↦ by dsimp only; rw [hz])

private theorem zo_maximalConvolution_of_isEmpty {n : ℕ} [IsEmpty (Fin n)]
    {K : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK_nonneg : ∀ j x, 0 ≤ K j x)
    (hK_integrable : ∀ j, Integrable (K j))
    {C₁ : ℝ} (hK_int : ∀ j, ∫ x, K j x ≤ C₁)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    volume {x | ENNReal.ofReal lam <
        ⨆ j : ℕ, ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f z‖ₑ} ≤
      ENNReal.ofReal (C₁ / lam) * ∫⁻ x, ‖f x‖ₑ := by
  have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin n))) = Measure.dirac 0 := by
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
    have hpi : (volume : Measure (Fin n → ℝ)) = Measure.dirac 0 := by
      rw [volume_pi, Measure.pi_of_empty]
      exact congrArg Measure.dirac (Subsingleton.elim _ _)
    rw [← hmp.map_eq, hpi, Measure.map_dirac' (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable]
    exact congrArg Measure.dirac (Subsingleton.elim _ _)
  have hdom : ∀ x, (⨆ j : ℕ, ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f z‖ₑ) ≤
      ENNReal.ofReal C₁ * ∫⁻ z, ‖f z‖ₑ := fun x ↦ by
    refine iSup_le fun j ↦ ?_
    have hsub0 : x - 0 = 0 := Subsingleton.elim _ _
    have hlint_K : ∫⁻ z, ENNReal.ofReal (K j z) ≤ ENNReal.ofReal C₁ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hK_integrable j)
        (Filter.Eventually.of_forall (hK_nonneg j))]
      exact ENNReal.ofReal_le_ofReal (hK_int j)
    simp only [hvol_eq, lintegral_dirac, hsub0] at hlint_K ⊢
    exact mul_le_mul_left hlint_K _
  by_cases hempty : {x | ENNReal.ofReal lam <
      ⨆ j : ℕ, ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f z‖ₑ} = ∅
  · simp [hempty]
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have hlt := hx₀.trans_le (hdom x₀)
    have hlam_pos : (0 : ℝ≥0∞) < ENNReal.ofReal lam := ENNReal.ofReal_pos.mpr hlam
    have hlam_top : ENNReal.ofReal lam ≠ ∞ := ENNReal.ofReal_ne_top
    have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C₁ / lam) * ∫⁻ z, ‖f z‖ₑ := by
      calc (1 : ℝ≥0∞) = (ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal lam :=
            (ENNReal.inv_mul_cancel hlam_pos.ne' hlam_top).symm
        _ ≤ (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal C₁ * ∫⁻ z, ‖f z‖ₑ) :=
            mul_le_mul_right hlt.le _
        _ = ENNReal.ofReal (C₁ / lam) * ∫⁻ z, ‖f z‖ₑ := by
            rw [ENNReal.ofReal_div_of_pos hlam, ENNReal.div_eq_inv_mul,
              mul_comm (ENNReal.ofReal C₁), mul_assoc, mul_comm (∫⁻ z, ‖f z‖ₑ)]
    calc volume {x | ENNReal.ofReal lam <
          ⨆ j : ℕ, ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f z‖ₑ}
        ≤ volume Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by rw [hvol_eq, Measure.dirac_apply_of_mem (Set.mem_univ 0)]
      _ ≤ ENNReal.ofReal (C₁ / lam) * ∫⁻ z, ‖f z‖ₑ := hone

private noncomputable def czBadEuc {n : ℕ} (f₀ : (Fin n → ℝ) → ℝ) (q : ℤ × (Fin n → ℤ))
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.calderonZygmundBad f₀ q (WithLp.ofLp z)

private noncomputable def czGoodEuc {n : ℕ} (f₀ : (Fin n → ℝ) → ℝ) (t : ℝ≥0∞)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.calderonZygmundGood f₀ t (WithLp.ofLp z)

private noncomputable def czCubeCenter {n : ℕ} (q : ℤ × (Fin n → ℤ)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1)

private noncomputable def czDilatedRad (n : ℕ) (q : ℤ × (Fin n → ℤ)) : ℝ :=
  2 * (2 ^ q.1 * √(n : ℝ))

private noncomputable def czBadDominant {n : ℕ} (K : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f₀ : (Fin n → ℝ) → ℝ) (t : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∑' q : TauCeti.calderonZygmundCubes (fun u ↦ ‖f₀ u‖ₑ) t, ⨆ j : ℕ,
    ∫⁻ z, ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)| * ‖czBadEuc f₀ q.1 z‖ₑ

private theorem czBadDominant_setLIntegral_le {n : ℕ} [NeZero n]
    {K : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hK_meas : ∀ j, Measurable (K j))
    {C₂ : ℝ} (hK_C₂ : ∀ z ≠ 0,
      ∫⁻ x in {x | 2 * ‖z‖ ≤ ‖x‖}, ⨆ j : ℕ, ENNReal.ofReal |K j (x - z) - K j x| ≤
        ENNReal.ofReal C₂)
    {f₀ : (Fin n → ℝ) → ℝ} (hf₀_int : Integrable f₀ volume) (t : ℝ≥0∞) :
    ∫⁻ x in (⋃ q : TauCeti.calderonZygmundCubes (fun u ↦ ‖f₀ u‖ₑ) t,
      Metric.closedBall (czCubeCenter q.1) (czDilatedRad n q.1))ᶜ,
      czBadDominant K f₀ t x ≤ 2 * ENNReal.ofReal C₂ * ∫⁻ u, ‖f₀ u‖ₑ := by
  let 𝒬 := TauCeti.calderonZygmundCubes (fun u ↦ ‖f₀ u‖ₑ) t
  let Ω := ⋃ q : 𝒬, Metric.closedBall (czCubeCenter q.1) (czDilatedRad n q.1)
  have hmp_symm : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
      volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hb_int : ∀ q : 𝒬, Integrable (czBadEuc f₀ q.1) volume := fun q ↦
    hmp_symm.integrable_comp_of_integrable (TauCeti.integrable_calderonZygmundBad hf₀_int q.1)
  have hmeas_sup : ∀ (q : 𝒬) (z : EuclideanSpace ℝ (Fin n)),
      Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ⨆ j : ℕ, ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)|) := fun q z ↦
    Measurable.iSup fun j ↦ ENNReal.measurable_ofReal.comp
      (((hK_meas j).comp (measurable_id.sub_const z)).sub
        ((hK_meas j).comp (measurable_id.sub_const (czCubeCenter q.1)))).norm
  have hmeas_prod : ∀ q : 𝒬, AEMeasurable (Function.uncurry
      fun (x z : EuclideanSpace ℝ (Fin n)) ↦
        (⨆ j : ℕ, ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)|) *
          ‖czBadEuc f₀ q.1 z‖ₑ) ((volume.restrict Ωᶜ).prod volume) := fun q ↦ by
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ⨆ j : ℕ, ENNReal.ofReal |K j (p.1 - p.2) - K j (p.1 - czCubeCenter q.1)|) :=
      Measurable.iSup fun j ↦ ENNReal.measurable_ofReal.comp
        (((hK_meas j).comp (measurable_fst.sub measurable_snd)).sub
          ((hK_meas j).comp (measurable_fst.sub_const (czCubeCenter q.1)))).norm
    exact hm1.aemeasurable.mul (hb_int q).aestronglyMeasurable.eNorm.comp_snd
  have hmeas_q : ∀ q : 𝒬, AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ⨆ j : ℕ, ∫⁻ z, ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)| *
        ‖czBadEuc f₀ q.1 z‖ₑ) (volume.restrict Ωᶜ) := fun q ↦ by
    refine AEMeasurable.iSup fun j ↦ ?_
    have hm_pair : AEMeasurable (Function.uncurry fun (x z : EuclideanSpace ℝ (Fin n)) ↦
        ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)| * ‖czBadEuc f₀ q.1 z‖ₑ)
        ((volume.restrict Ωᶜ).prod volume) :=
      (ENNReal.measurable_ofReal.comp
        (((hK_meas j).comp (measurable_fst.sub measurable_snd)).sub
          ((hK_meas j).comp (measurable_fst.sub_const (czCubeCenter q.1)))).norm).aemeasurable.mul
        (hb_int q).aestronglyMeasurable.eNorm.comp_snd
    exact hm_pair.lintegral_prod_right'
  dsimp only [czBadDominant]
  rw [lintegral_tsum hmeas_q]
  calc (∑' q : 𝒬, ∫⁻ x in Ωᶜ, ⨆ j : ℕ,
        ∫⁻ z, ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)| * ‖czBadEuc f₀ q.1 z‖ₑ)
      ≤ ∑' q : 𝒬, ∫⁻ x in Ωᶜ, ∫⁻ z,
          (⨆ j : ℕ, ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)|) *
            ‖czBadEuc f₀ q.1 z‖ₑ := by
        refine tsum_le_tsum fun q ↦ lintegral_mono fun x ↦ ?_
        refine (iSup_lintegral_le _).trans (lintegral_mono fun z ↦ ?_)
        rw [ENNReal.iSup_mul]
    _ = ∑' q : 𝒬, ∫⁻ z, ‖czBadEuc f₀ q.1 z‖ₑ *
          ∫⁻ x in Ωᶜ, ⨆ j : ℕ, ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)| := by
        refine tsum_congr fun q ↦ ?_
        rw [lintegral_lintegral_swap (hmeas_prod q)]
        refine lintegral_congr fun z ↦ ?_
        rw [lintegral_mul_const _ (hmeas_sup q z), mul_comm]
    _ ≤ ∑' q : 𝒬, ∫⁻ z, ‖czBadEuc f₀ q.1 z‖ₑ * ENNReal.ofReal C₂ := by
        refine tsum_le_tsum fun q ↦ lintegral_mono fun z ↦ ?_
        by_cases hz_mem : WithLp.ofLp z ∈ TauCeti.dyadicCube q.1.1 q.1.2
        · refine mul_le_mul_right ?_ _
          have hz_dist : ‖z - czCubeCenter q.1‖ < 2 ^ q.1.1 * √(n : ℝ) := by
            have hd := TauCeti.dist_toLp_lt_of_mem_dyadicCube hz_mem
              (TauCeti.centre_mem_dyadicCube q.1.1 q.1.2)
            simpa [dist_eq_norm, czCubeCenter] using hd
          have hsub_compl : Ωᶜ ⊆ {x | 2 * ‖z - czCubeCenter q.1‖ ≤ ‖x - czCubeCenter q.1‖} :=
            fun x hx ↦ by
              have hx_ball : x ∉ Metric.closedBall (czCubeCenter q.1) (czDilatedRad n q.1) :=
                fun hmem ↦ hx (Set.mem_iUnion.mpr ⟨q, hmem⟩)
              simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hx_ball
              dsimp only [czDilatedRad] at hx_ball
              exact (mul_lt_mul_of_pos_left hz_dist zero_lt_two).le.trans hx_ball.le
          calc ∫⁻ x in Ωᶜ,
                ⨆ j : ℕ, ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)|
              ≤ ∫⁻ x in {x | 2 * ‖z - czCubeCenter q.1‖ ≤ ‖x - czCubeCenter q.1‖},
                  ⨆ j : ℕ, ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)| :=
                lintegral_mono_set hsub_compl
            _ = ∫⁻ x' in {x' | 2 * ‖z - czCubeCenter q.1‖ ≤ ‖x'‖},
                  ⨆ j : ℕ, ENNReal.ofReal |K j (x' - (z - czCubeCenter q.1)) - K j x'| := by
                have hmeas_set : MeasurableSet {x' : EuclideanSpace ℝ (Fin n) |
                    2 * ‖z - czCubeCenter q.1‖ ≤ ‖x'‖} :=
                  (isClosed_le continuous_const continuous_norm).measurableSet
                have htrans := lintegral_sub_right_eq_self (μ := volume)
                  (fun x' ↦ ({x' | 2 * ‖z - czCubeCenter q.1‖ ≤ ‖x'‖}).indicator
                    (fun w ↦ ⨆ j : ℕ,
                      ENNReal.ofReal |K j (w - (z - czCubeCenter q.1)) - K j w|) x')
                  (czCubeCenter q.1)
                rw [← lintegral_indicator hmeas_set]
                have hset_eq : ∀ x,
                    ({x | 2 * ‖z - czCubeCenter q.1‖ ≤ ‖x - czCubeCenter q.1‖}).indicator
                      (fun x ↦ ⨆ j : ℕ,
                        ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)|) x =
                    ({x' | 2 * ‖z - czCubeCenter q.1‖ ≤ ‖x'‖}).indicator
                      (fun w ↦ ⨆ j : ℕ,
                        ENNReal.ofReal |K j (w - (z - czCubeCenter q.1)) - K j w|)
                      (x - czCubeCenter q.1) := fun x ↦ by
                  by_cases hx : 2 * ‖z - czCubeCenter q.1‖ ≤ ‖x - czCubeCenter q.1‖
                  · have hx1 : x ∈ {x | 2 * ‖z - czCubeCenter q.1‖ ≤ ‖x - czCubeCenter q.1‖} := hx
                    have hx2 : x - czCubeCenter q.1 ∈
                        {x' | 2 * ‖z - czCubeCenter q.1‖ ≤ ‖x'‖} := hx
                    rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2,
                      sub_sub_sub_cancel_right]
                  · have hx1 : x ∉ {x | 2 * ‖z - czCubeCenter q.1‖ ≤ ‖x - czCubeCenter q.1‖} := hx
                    have hx2 : x - czCubeCenter q.1 ∉
                        {x' | 2 * ‖z - czCubeCenter q.1‖ ≤ ‖x'‖} := hx
                    rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2]
                have hmeas_set' : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
                    2 * ‖z - czCubeCenter q.1‖ ≤ ‖x - czCubeCenter q.1‖} :=
                  (isClosed_le continuous_const
                    (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
                rw [← lintegral_indicator hmeas_set', funext hset_eq, htrans,
                  lintegral_indicator hmeas_set]
            _ ≤ ENNReal.ofReal C₂ := by
                by_cases hzc : z - czCubeCenter q.1 = 0
                · simp [hzc]
                · exact hK_C₂ (z - czCubeCenter q.1) hzc
        · have hb0 : czBadEuc f₀ q.1 z = 0 :=
            TauCeti.calderonZygmundBad_of_notMem hz_mem
          simp [hb0]
    _ = ENNReal.ofReal C₂ * ∑' q : 𝒬, ∫⁻ z, ‖czBadEuc f₀ q.1 z‖ₑ := by
        simp_rw [mul_comm _ (ENNReal.ofReal C₂),
          lintegral_const_mul'' _ (hb_int _).aestronglyMeasurable.eNorm]
        rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal C₂ * (2 * ∫⁻ u, ‖f₀ u‖ₑ) := by
        refine mul_le_mul_right ?_ _
        calc (∑' q : 𝒬, ∫⁻ z, ‖czBadEuc f₀ q.1 z‖ₑ)
            ≤ ∑' q : 𝒬, 2 * ∫⁻ u in TauCeti.dyadicCube q.1.1 q.1.2, ‖f₀ u‖ₑ := by
              refine tsum_le_tsum fun q ↦ ?_
              have h1 : ∫⁻ z, ‖czBadEuc f₀ q.1 z‖ₑ =
                  ∫⁻ u, ‖TauCeti.calderonZygmundBad f₀ q.1 u‖ₑ :=
                hmp_symm.lintegral_comp_emb
                  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
                  (fun u ↦ ‖TauCeti.calderonZygmundBad f₀ q.1 u‖ₑ)
              rw [h1]
              exact TauCeti.lintegral_enorm_calderonZygmundBad_le f₀ q.1
          _ = 2 * ∫⁻ u in ⋃ q ∈ 𝒬, TauCeti.dyadicCube q.1 q.2, ‖f₀ u‖ₑ := by
              rw [lintegral_biUnion (Set.to_countable _)
                (fun q _ ↦ TauCeti.measurableSet_dyadicCube q.1 q.2)
                TauCeti.pairwiseDisjoint_calderonZygmundCubes, ← ENNReal.tsum_mul_left]
          _ ≤ 2 * ∫⁻ u, ‖f₀ u‖ₑ := mul_le_mul_right (setLIntegral_le_lintegral _ _) 2
    _ = 2 * ENNReal.ofReal C₂ * ∫⁻ u, ‖f₀ u‖ₑ := by ring

private theorem czPointwise_le_good_add_bad {n : ℕ}
    {K : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hK_meas : ∀ j, Measurable (K j))
    (hK_nonneg : ∀ j x, 0 ≤ K j x)
    {C₁ : ℝ} (hK_lint : ∀ j, ∫⁻ z, ENNReal.ofReal (K j z) ≤ ENNReal.ofReal C₁)
    {f₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₁_meas : Measurable f₁)
    (hf₁_nonneg : ∀ z, 0 ≤ f₁ z) (hf₁_int : Integrable f₁ volume)
    {lam : ℝ} (_hlam : 0 < lam) (t : ℝ≥0∞)
    (hTg_le : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖czGoodEuc (fun u ↦ f₁ (WithLp.toLp 2 u)) t z‖ₑ ≤
        ENNReal.ofReal (lam / 2)) :
    let f₀ : (Fin n → ℝ) → ℝ := fun u ↦ f₁ (WithLp.toLp 2 u)
    ∀ᵐ x, (⨆ j : ℕ, ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f₁ z‖ₑ) ≤
      ENNReal.ofReal (lam / 2) + czBadDominant K f₀ t x := by
  intro f₀
  let 𝒬 := TauCeti.calderonZygmundCubes (fun u ↦ ‖f₀ u‖ₑ) t
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hmp_symm : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
      volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hf₀_int : Integrable f₀ volume := hmp.integrable_comp_of_integrable hf₁_int
  have hf₀_lint : ∫⁻ u, ‖f₀ u‖ₑ = ∫⁻ z, ‖f₁ z‖ₑ :=
    hmp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
      (fun z ↦ ‖f₁ z‖ₑ)
  have hg_lint : ∫⁻ z, ‖czGoodEuc f₀ t z‖ₑ ≤ ∫⁻ z, ‖f₁ z‖ₑ := by
    have h1 : ∫⁻ z, ‖czGoodEuc f₀ t z‖ₑ = ∫⁻ u, ‖TauCeti.calderonZygmundGood f₀ t u‖ₑ :=
      hmp_symm.lintegral_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
        (fun u ↦ ‖TauCeti.calderonZygmundGood f₀ t u‖ₑ)
    rw [h1, ← hf₀_lint]
    exact TauCeti.lintegral_enorm_calderonZygmundGood_le f₀ t
  have hf₁_conv_ae : ∀ᵐ x, ∀ j : ℕ,
      ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f₁ z‖ₑ < ∞ := by
    rw [ae_all_iff]
    intro j
    have hm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (K j (p.1 - p.2)) * ‖f₁ p.2‖ₑ) :=
      (ENNReal.measurable_ofReal.comp ((hK_meas j).comp (measurable_fst.sub measurable_snd))).mul
        (hf₁_meas.eNorm.comp measurable_snd)
    refine ae_lt_top' hm.aemeasurable.lintegral_prod_right' (ne_of_lt ?_)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc (∫⁻ z, ∫⁻ x, ENNReal.ofReal (K j (x - z)) * ‖f₁ z‖ₑ)
        = ∫⁻ z, ‖f₁ z‖ₑ * ∫⁻ x, ENNReal.ofReal (K j (x - z)) := by
          refine lintegral_congr fun z ↦ ?_
          have hmeas_Kx : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
              ENNReal.ofReal (K j (x - z))) :=
            ENNReal.measurable_ofReal.comp ((hK_meas j).comp (measurable_id.sub_const z))
          rw [lintegral_mul_const _ hmeas_Kx, mul_comm]
      _ = ∫⁻ z, ‖f₁ z‖ₑ * ∫⁻ w, ENNReal.ofReal (K j w) := by
          refine lintegral_congr fun z ↦ ?_
          rw [lintegral_sub_right_eq_self (μ := volume) (fun w ↦ ENNReal.ofReal (K j w)) z]
      _ ≤ ∫⁻ z, ‖f₁ z‖ₑ * ENNReal.ofReal C₁ :=
          lintegral_mono fun z ↦ mul_le_mul_right (hK_lint j) _
      _ = ENNReal.ofReal C₁ * ∫⁻ z, ‖f₁ z‖ₑ := by
          rw [lintegral_mul_const _ hf₁_meas.eNorm, mul_comm]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₁_int.2
  have hg_conv_ae : ∀ᵐ x, ∀ j : ℕ,
      ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖czGoodEuc f₀ t z‖ₑ < ∞ := by
    rw [ae_all_iff]
    intro j
    have hg_meas : AEMeasurable (czGoodEuc f₀ t) volume :=
      (TauCeti.aestronglyMeasurable_calderonZygmundGood
        hf₀_int.aestronglyMeasurable t).comp_measurePreserving hmp_symm |>.aemeasurable
    have hm : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (K j (p.1 - p.2)) * ‖czGoodEuc f₀ t p.2‖ₑ) (volume.prod volume) :=
      (ENNReal.measurable_ofReal.comp
        ((hK_meas j).comp (measurable_fst.sub measurable_snd))).aemeasurable.mul
        hg_meas.eNorm.comp_snd
    refine ae_lt_top' hm.lintegral_prod_right' (ne_of_lt ?_)
    rw [lintegral_lintegral_swap hm]
    calc (∫⁻ z, ∫⁻ x, ENNReal.ofReal (K j (x - z)) * ‖czGoodEuc f₀ t z‖ₑ)
        = ∫⁻ z, ‖czGoodEuc f₀ t z‖ₑ * ∫⁻ x, ENNReal.ofReal (K j (x - z)) := by
          refine lintegral_congr fun z ↦ ?_
          have hmeas_Kx : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
              ENNReal.ofReal (K j (x - z))) :=
            ENNReal.measurable_ofReal.comp ((hK_meas j).comp (measurable_id.sub_const z))
          rw [lintegral_mul_const _ hmeas_Kx, mul_comm]
      _ = ∫⁻ z, ‖czGoodEuc f₀ t z‖ₑ * ∫⁻ w, ENNReal.ofReal (K j w) := by
          refine lintegral_congr fun z ↦ ?_
          rw [lintegral_sub_right_eq_self (μ := volume) (fun w ↦ ENNReal.ofReal (K j w)) z]
      _ ≤ ∫⁻ z, ‖czGoodEuc f₀ t z‖ₑ * ENNReal.ofReal C₁ :=
          lintegral_mono fun z ↦ mul_le_mul_right (hK_lint j) _
      _ = ENNReal.ofReal C₁ * ∫⁻ z, ‖czGoodEuc f₀ t z‖ₑ := by
          rw [lintegral_mul_const'' _ hg_meas.eNorm, mul_comm]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hg_lint.trans_lt hf₁_int.2)
  have hb_int : ∀ q : 𝒬, Integrable (czBadEuc f₀ q.1) volume := fun q ↦
    hmp_symm.integrable_comp_of_integrable (TauCeti.integrable_calderonZygmundBad hf₀_int q.1)
  have hb_mean : ∀ q : 𝒬, ∫ z, czBadEuc f₀ q.1 z = 0 := fun q ↦ by
    have he_symm : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm volume volume :=
      hmp_symm
    change ∫ z, TauCeti.calderonZygmundBad f₀ q.1 ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm z) = 0
    rw [he_symm.integral_comp' (TauCeti.calderonZygmundBad f₀ q.1)]
    exact TauCeti.integral_calderonZygmundBad f₀ q.1
  filter_upwards [hf₁_conv_ae, hg_conv_ae] with x hxf₁ hxg
  refine iSup_le fun j ↦ ?_
  have hint_f₁ : Integrable (fun z ↦ K j (x - z) * f₁ z) volume := by
    refine ⟨(((hK_meas j).comp (measurable_const.sub measurable_id)).mul
      hf₁_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun z ↦ ‖K j (x - z) * f₁ z‖ₑ) =
        fun z ↦ ENNReal.ofReal (K j (x - z)) * ‖f₁ z‖ₑ := by
      ext z
      rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hK_nonneg j _)]
    rw [heq]
    exact hxf₁ j
  have hint_g : Integrable (fun z ↦ K j (x - z) * czGoodEuc f₀ t z) volume := by
    have hg_asm : AEStronglyMeasurable (czGoodEuc f₀ t) volume :=
      (TauCeti.aestronglyMeasurable_calderonZygmundGood
        hf₀_int.aestronglyMeasurable t).comp_measurePreserving hmp_symm
    refine ⟨(((hK_meas j).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      hg_asm), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun z ↦ ‖K j (x - z) * czGoodEuc f₀ t z‖ₑ) =
        fun z ↦ ENNReal.ofReal (K j (x - z)) * ‖czGoodEuc f₀ t z‖ₑ := by
      ext z
      rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hK_nonneg j _)]
    rw [heq]
    exact hxg j
  have hdecomp : ∀ z, K j (x - z) * f₁ z =
      K j (x - z) * czGoodEuc f₀ t z + ∑' q : 𝒬, K j (x - z) * czBadEuc f₀ q.1 z := fun z ↦ by
    have hcz := TauCeti.calderonZygmundGood_add_tsum_calderonZygmundBad f₀ t (WithLp.ofLp z)
    have hf₁z : f₁ z = czGoodEuc f₀ t z + ∑' q : 𝒬, czBadEuc f₀ q.1 z := by
      simpa [f₀, czGoodEuc, czBadEuc] using hcz.symm
    rw [hf₁z, mul_add]
    congr 1
    have hsub_supp := TauCeti.subsingleton_support_calderonZygmundBad f₀ t (WithLp.ofLp z)
    by_cases hex : ∃ q₀ : 𝒬, czBadEuc f₀ q₀.1 z ≠ 0
    · obtain ⟨q₀, hq₀⟩ := hex
      have huniq : ∀ q : 𝒬, q ≠ q₀ → czBadEuc f₀ q.1 z = 0 := fun q hne ↦ by
        by_contra hb0
        exact hne (hsub_supp hb0 hq₀)
      rw [tsum_eq_single q₀ (fun q hne ↦ huniq q hne)]
      exact (tsum_eq_single (f := fun q : 𝒬 ↦ K j (x - z) * czBadEuc f₀ q.1 z) q₀
        (fun q hne ↦ by rw [huniq q hne, mul_zero])).symm
    · push Not at hex
      simp [hex]
  have hsum_int : Integrable (fun z ↦ ∑' q : 𝒬, K j (x - z) * czBadEuc f₀ q.1 z) volume := by
    have heq : (fun z ↦ ∑' q : 𝒬, K j (x - z) * czBadEuc f₀ q.1 z) =
        fun z ↦ K j (x - z) * f₁ z - K j (x - z) * czGoodEuc f₀ t z := by
      ext z; linarith [hdecomp z]
    rw [heq]
    exact hint_f₁.sub hint_g
  have hterm_meas : ∀ q : 𝒬, AEStronglyMeasurable (fun z ↦ K j (x - z) * czBadEuc f₀ q.1 z)
      volume := fun q ↦
    ((hK_meas j).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      (hb_int q).aestronglyMeasurable
  have hterm_enorm_eq : ∀ z, (∑' q : 𝒬, ‖K j (x - z) * czBadEuc f₀ q.1 z‖ₑ) =
      ‖∑' q : 𝒬, K j (x - z) * czBadEuc f₀ q.1 z‖ₑ := fun z ↦ by
    have hsub_supp := TauCeti.subsingleton_support_calderonZygmundBad f₀ t (WithLp.ofLp z)
    by_cases hex : ∃ q₀ : 𝒬, czBadEuc f₀ q₀.1 z ≠ 0
    · obtain ⟨q₀, hq₀⟩ := hex
      have huniq : ∀ q : 𝒬, q ≠ q₀ → czBadEuc f₀ q.1 z = 0 := fun q hne ↦ by
        by_contra hb0
        exact hne (hsub_supp hb0 hq₀)
      rw [tsum_eq_single q₀ (fun q hne ↦ by simp [huniq q hne]),
        tsum_eq_single q₀ (fun q hne ↦ by simp [huniq q hne])]
    · push Not at hex
      simp [hex]
  have hterm_lint_ne_top : (∑' q : 𝒬, ∫⁻ z, ‖K j (x - z) * czBadEuc f₀ q.1 z‖ₑ) ≠ ∞ := by
    rw [← lintegral_tsum fun q ↦ (hterm_meas q).eNorm]
    simp_rw [hterm_enorm_eq]
    exact hsum_int.2.ne
  have hterm_int : ∀ q : 𝒬, Integrable (fun z ↦ K j (x - z) * czBadEuc f₀ q.1 z) volume :=
    fun q ↦ by
      refine ⟨hterm_meas q, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      exact (le_tsum _ q).trans_lt hterm_lint_ne_top.lt_top
  have hq_bound : ∀ q : 𝒬, ENNReal.ofReal |∫ z, K j (x - z) * czBadEuc f₀ q.1 z| ≤
      ∫⁻ z, ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)| *
        ‖czBadEuc f₀ q.1 z‖ₑ := fun q ↦ by
    have h0 : ∫ z, K j (x - czCubeCenter q.1) * czBadEuc f₀ q.1 z = 0 := by
      rw [integral_const_mul, hb_mean q, mul_zero]
    have hsub_int : ∫ z, K j (x - z) * czBadEuc f₀ q.1 z =
        ∫ z, (K j (x - z) - K j (x - czCubeCenter q.1)) * czBadEuc f₀ q.1 z := by
      rw [← sub_zero (∫ z, K j (x - z) * czBadEuc f₀ q.1 z), ← h0,
        ← integral_sub (hterm_int q) ((hb_int q).const_mul _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      ring
    rw [hsub_int, ← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs]
  have hg_nonneg : ∀ z, 0 ≤ czGoodEuc f₀ t z := fun z ↦ by
    dsimp only [czGoodEuc]
    by_cases hex : ∃ q ∈ 𝒬, WithLp.ofLp z ∈ TauCeti.dyadicCube q.1 q.2
    · obtain ⟨q, hq, hz⟩ := hex
      rw [TauCeti.calderonZygmundGood_of_mem hq hz, setAverage_eq]
      exact smul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (setIntegral_nonneg (TauCeti.measurableSet_dyadicCube q.1 q.2) fun u _ ↦ hf₁_nonneg _)
    · push Not at hex
      rw [TauCeti.calderonZygmundGood_of_forall_notMem hex]
      exact hf₁_nonneg _
  have hlint_eq_int : ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f₁ z‖ₑ =
      ENNReal.ofReal (∫ z, K j (x - z) * f₁ z) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_f₁
      (Filter.Eventually.of_forall fun z ↦ mul_nonneg (hK_nonneg j _) (hf₁_nonneg z))]
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf₁_nonneg z),
      ENNReal.ofReal_mul (hK_nonneg j _)]
  have hg_lint_eq_int : ENNReal.ofReal (∫ z, K j (x - z) * czGoodEuc f₀ t z) =
      ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖czGoodEuc f₀ t z‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_g
      (Filter.Eventually.of_forall fun z ↦ mul_nonneg (hK_nonneg j _) (hg_nonneg z))]
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg z),
      ENNReal.ofReal_mul (hK_nonneg j _)]
  have hsumm : Summable (fun q : TauCeti.calderonZygmundCubes (fun u ↦ ‖f₀ u‖ₑ) t ↦
      |∫ z, K j (x - z) * czBadEuc f₀ q.1 z|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun q ↦ ?_)
      (ENNReal.summable_toReal hterm_lint_ne_top)
    rw [← ENNReal.toReal_ofReal (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    exact ENNReal.toReal_mono (ne_top_of_lt ((le_tsum _ q).trans_lt
      hterm_lint_ne_top.lt_top)) (eNorm_integral_le_lintegral_eNorm _)
  have habs_le : (∑' q : TauCeti.calderonZygmundCubes (fun u ↦ ‖f₀ u‖ₑ) t,
      ∫ z, K j (x - z) * czBadEuc f₀ q.1 z) ≤
      ∑' q : TauCeti.calderonZygmundCubes (fun u ↦ ‖f₀ u‖ₑ) t,
        |∫ z, K j (x - z) * czBadEuc f₀ q.1 z| := by
    refine Summable.tsum_le_tsum (fun q ↦ le_abs_self _) ?_ hsumm
    exact hsumm.of_abs
  calc ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f₁ z‖ₑ
      = ENNReal.ofReal ((∫ z, K j (x - z) * czGoodEuc f₀ t z) +
          ∑' q : 𝒬, ∫ z, K j (x - z) * czBadEuc f₀ q.1 z) := by
        rw [hlint_eq_int]
        congr 1
        rw [← integral_tsum hterm_meas hterm_lint_ne_top, ← integral_add hint_g hsum_int]
        exact integral_congr_ae (Filter.Eventually.of_forall hdecomp)
    _ ≤ ENNReal.ofReal (∫ z, K j (x - z) * czGoodEuc f₀ t z) +
          ENNReal.ofReal (∑' q : 𝒬, ∫ z, K j (x - z) * czBadEuc f₀ q.1 z) := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal (lam / 2) +
          ENNReal.ofReal (∑' q : 𝒬, |∫ z, K j (x - z) * czBadEuc f₀ q.1 z|) :=
        add_le_add (hg_lint_eq_int.trans_le (hTg_le j x)) (ENNReal.ofReal_le_ofReal habs_le)
    _ ≤ ENNReal.ofReal (lam / 2) + czBadDominant K f₀ t x := by
        refine add_le_add_right ?_ _
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsumm, czBadDominant]
        refine tsum_le_tsum fun q ↦ (hq_bound q).trans ?_
        exact le_iSup (fun j : ℕ ↦
          ∫⁻ z, ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)| *
            ‖czBadEuc f₀ q.1 z‖ₑ) j

/-- Maximal convolution weak type `(1, 1)` inequality (Zó): if `(K_j)_{j ∈ ℕ}` is a sequence of
nonnegative measurable kernels on `ℝⁿ` with uniformly bounded `L¹` norms `∫ K_j ≤ C₁` (`C₁ > 0`)
and uniform Hörmander integral condition `∫_{|x| ≥ 2|z|} sup_j |K_j(x - z) - K_j(x)| dx ≤ C₂`
(`C₂ > 0`), then the maximal convolution operator `M_K f(x) = sup_j (K_j * |f|)(x)` is of weak
type `(1, 1)`. -/
theorem zo_maximalConvolution_weakTypeOneOne {n : ℕ}
    {K : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK_meas : ∀ j, Measurable (K j))
    (hK_nonneg : ∀ j x, 0 ≤ K j x)
    (hK_integrable : ∀ j, Integrable (K j))
    (hK_int : ∃ C₁ > 0, ∀ j, ∫ x, K j x ≤ C₁)
    (hK_hormander : ∃ C₂ > 0, ∀ z ≠ 0,
      ∫⁻ x in {x | 2 * ‖z‖ ≤ ‖x‖}, ⨆ j : ℕ, ENNReal.ofReal |K j (x - z) - K j x| ≤
        ENNReal.ofReal C₂) :
    IsWeakTypeOneOne (fun f x ↦ ⨆ j : ℕ, ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f z‖ₑ) := by
  obtain ⟨C₁, hC₁, hK_C₁⟩ := hK_int
  obtain ⟨C₂, hC₂, hK_C₂⟩ := hK_hormander
  by_cases hn : n = 0
  · subst hn
    rw [isWeakTypeOneOne_iff]
    refine ⟨⟨C₁, hC₁.le⟩, hC₁, fun f _hf lam hlam ↦ ?_⟩
    exact zo_maximalConvolution_of_isEmpty hK_nonneg hK_integrable hK_C₁ f hlam
  have : NeZero n := ⟨hn⟩
  let c_ball : ℝ := (2 * √(n : ℝ)) ^ n * unitBallVolume n
  have hc_ball_pos : 0 < c_ball := by
    refine mul_pos (pow_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr ?_)) n) (unitBallVolume_pos n)
    exact Nat.cast_pos.mpr (NeZero.pos n)
  let A_real : ℝ := 2 * (2 ^ n : ℝ) * C₁ * c_ball + 4 * C₂
  have hA_pos : 0 < A_real := by positivity
  let A : ℝ≥0 := ⟨A_real, hA_pos.le⟩
  rw [isWeakTypeOneOne_iff]
  refine ⟨A, hA_pos, fun f _hf lam hlam ↦ ?_⟩
  rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ) ∞ with hf_top | hf_fin
  · have hcoeff_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((A : ℝ) / lam) :=
      ENNReal.ofReal_pos.mpr (div_pos hA_pos hlam)
    rw [hf_top, ENNReal.mul_top hcoeff_pos.ne']
    exact le_top
  obtain ⟨f₁, hf₁_meas, hf₁_nonneg, hf₁_int, hf₁_lint, hf₁_mul⟩ :=
    exists_integrable_nonneg_of_lintegral_lt_top hf_fin
  have hT_eq : ∀ x, (⨆ j : ℕ, ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f z‖ₑ) =
      ⨆ j : ℕ, ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f₁ z‖ₑ := fun x ↦ by
    refine iSup_congr fun j ↦ ?_
    exact hf₁_mul (ENNReal.measurable_ofReal.comp
      ((hK_meas j).comp (measurable_const.sub measurable_id))) (fun _ ↦ ENNReal.ofReal_ne_top)
  rw [← hf₁_lint]
  simp_rw [hT_eq]
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hmp_symm : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
      volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  let f₀ : (Fin n → ℝ) → ℝ := fun u ↦ f₁ (WithLp.toLp 2 u)
  have hf₀_int : Integrable f₀ volume := hmp.integrable_comp_of_integrable hf₁_int
  have hf₀_lint : ∫⁻ u, ‖f₀ u‖ₑ = ∫⁻ z, ‖f₁ z‖ₑ :=
    hmp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
      (fun z ↦ ‖f₁ z‖ₑ)
  let α : ℝ := lam / (2 * (2 ^ n : ℝ) * C₁)
  have hα_pos : 0 < α := by positivity
  let t : ℝ≥0∞ := ENNReal.ofReal α
  have ht0 : t ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
  have httop : t ≠ ∞ := ENNReal.ofReal_ne_top
  have hK_lint : ∀ j, ∫⁻ z, ENNReal.ofReal (K j z) ≤ ENNReal.ofReal C₁ := fun j ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hK_integrable j)
      (Filter.Eventually.of_forall (hK_nonneg j))]
    exact ENNReal.ofReal_le_ofReal (hK_C₁ j)
  have hg_ae : ∀ᵐ z, ‖czGoodEuc f₀ t z‖ₑ ≤ 2 ^ n * t := by
    have h0 := TauCeti.ae_enorm_calderonZygmundGood_le hf₀_int ht0
    rw [Fintype.card_fin] at h0
    exact hmp_symm.quasiMeasurePreserving.ae h0
  have hTg_le : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖czGoodEuc f₀ t z‖ₑ ≤ ENNReal.ofReal (lam / 2) :=
    fun j x ↦ by
      have hmeas_Kx : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (K j (x - z))) :=
        ENNReal.measurable_ofReal.comp ((hK_meas j).comp (measurable_const.sub measurable_id))
      calc ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖czGoodEuc f₀ t z‖ₑ
          ≤ ∫⁻ z, ENNReal.ofReal (K j (x - z)) * (2 ^ n * t) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hg_ae] with z hz
            exact mul_le_mul_right hz _
        _ = (2 ^ n * t) * ∫⁻ z, ENNReal.ofReal (K j (x - z)) := by
            rw [lintegral_mul_const _ hmeas_Kx, mul_comm]
        _ = (2 ^ n * t) * ∫⁻ w, ENNReal.ofReal (K j w) := by
            rw [lintegral_sub_left_eq_self (μ := volume) (fun w ↦ ENNReal.ofReal (K j w)) x]
        _ ≤ (2 ^ n * t) * ENNReal.ofReal C₁ := mul_le_mul_right (hK_lint j) _
        _ = ENNReal.ofReal (lam / 2) := by
            dsimp only [t, α]
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
              ← ENNReal.ofReal_mul (pow_nonneg zero_le_two n),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp
  let 𝒬 := TauCeti.calderonZygmundCubes (fun u ↦ ‖f₀ u‖ₑ) t
  let Ω : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ q : 𝒬, Metric.closedBall (czCubeCenter q.1) (czDilatedRad n q.1)
  have hΩ_meas : MeasurableSet Ω :=
    .iUnion fun q ↦ Metric.isClosed_closedBall.measurableSet
  have hΩ_vol : volume Ω * t ≤ ENNReal.ofReal c_ball * ∫⁻ z, ‖f₁ z‖ₑ := by
    have hball : ∀ q : 𝒬, volume (Metric.closedBall (czCubeCenter q.1) (czDilatedRad n q.1)) =
        ENNReal.ofReal c_ball * volume (TauCeti.dyadicCube q.1.1 q.1.2) := fun q ↦ by
      rw [InnerProductSpace.volume_closedBall, finrank_euclideanSpace_fin,
        TauCeti.volume_dyadicCube, Fintype.card_fin]
      have hrad_nonneg : 0 ≤ czDilatedRad n q.1 := by
        dsimp only [czDilatedRad]; positivity
      have hvol1 : ENNReal.ofReal (√Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) =
          ENNReal.ofReal (unitBallVolume n) := by
        rw [unitBallVolume_def, Measure.real, InnerProductSpace.volume_ball,
          finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
          ENNReal.toReal_ofReal (by positivity)]
      rw [hvol1, ← ENNReal.ofReal_pow hrad_nonneg,
        ← ENNReal.ofReal_mul (pow_nonneg hrad_nonneg n),
        ← ENNReal.ofReal_mul hc_ball_pos.le]
      congr 1
      dsimp only [czDilatedRad, c_ball]
      rw [mul_pow, mul_pow]
      ring
    calc volume Ω * t = t * volume Ω := mul_comm _ _
      _ ≤ t * ∑' q : 𝒬, volume (Metric.closedBall (czCubeCenter q.1) (czDilatedRad n q.1)) :=
          mul_le_mul_right (measure_iUnion_le _) _
      _ = ENNReal.ofReal c_ball *
            (t * volume (⋃ q ∈ 𝒬, TauCeti.dyadicCube q.1 q.2)) := by
          simp_rw [hball]
          rw [ENNReal.tsum_mul_left, measure_biUnion (Set.to_countable _)
            TauCeti.pairwiseDisjoint_calderonZygmundCubes
            (fun q _ ↦ TauCeti.measurableSet_dyadicCube q.1 q.2)]
          ring
      _ ≤ ENNReal.ofReal c_ball * ∫⁻ u, ‖f₀ u‖ₑ :=
          mul_le_mul_right (TauCeti.mul_volume_biUnion_calderonZygmundCubes_le.trans
            (setLIntegral_le_lintegral _ _)) _
      _ = ENNReal.ofReal c_ball * ∫⁻ z, ‖f₁ z‖ₑ := by rw [hf₀_lint]
  have hbad_int : ∫⁻ x in Ωᶜ, czBadDominant K f₀ t x ≤
      2 * ENNReal.ofReal C₂ * ∫⁻ z, ‖f₁ z‖ₑ := by
    rw [← hf₀_lint]
    exact czBadDominant_setLIntegral_le hK_meas hK_C₂ hf₀_int t
  have hpt_ae := czPointwise_le_good_add_bad hK_meas hK_nonneg hK_lint hf₁_meas hf₁_nonneg
    hf₁_int hlam t hTg_le
  have hsub_ae : {x | ENNReal.ofReal lam <
      ⨆ j : ℕ, ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f₁ z‖ₑ} ≤ᵐ[volume]
      Ω ∪ ({x | ENNReal.ofReal (lam / 2) < czBadDominant K f₀ t x} ∩ Ωᶜ) := by
    filter_upwards [hpt_ae] with x hx hxt
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl hxΩ
    · refine Or.inr ⟨?_, hxΩ⟩
      by_contra hle
      simp only [Set.mem_ofPred_eq, not_lt] at hle hxt
      have hhalf : ENNReal.ofReal (lam / 2) + ENNReal.ofReal (lam / 2) = ENNReal.ofReal lam := by
        rw [← ENNReal.ofReal_add (half_pos hlam).le (half_pos hlam).le, add_halves]
      exact not_lt.mpr ((hx.trans (add_le_add_right hle _)).trans_eq hhalf) hxt
  have hvol1 : volume Ω ≤ ENNReal.ofReal (2 * (2 ^ n : ℝ) * C₁ * c_ball / lam) * ∫⁻ z, ‖f₁ z‖ₑ := by
    have h1 := (ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl httop)).mpr hΩ_vol
    refine h1.trans_eq ?_
    rw [ENNReal.div_eq_inv_mul, ← mul_assoc]
    congr 1
    dsimp only [t, α]
    rw [ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
        (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne'),
      ENNReal.ofReal_div_of_pos hlam, ENNReal.div_eq_inv_mul, mul_assoc,
      mul_comm (ENNReal.ofReal lam)⁻¹]
    congr 1
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hb_int : ∀ q : 𝒬, Integrable (czBadEuc f₀ q.1) volume := fun q ↦
    hmp_symm.integrable_comp_of_integrable (TauCeti.integrable_calderonZygmundBad hf₀_int q.1)
  have hbad_aemeas : AEMeasurable (czBadDominant K f₀ t) (volume.restrict Ωᶜ) := by
    refine AEMeasurable.tsum fun q ↦ AEMeasurable.iSup fun j ↦ ?_
    have hm_pair : AEMeasurable (Function.uncurry fun (x z : EuclideanSpace ℝ (Fin n)) ↦
        ENNReal.ofReal |K j (x - z) - K j (x - czCubeCenter q.1)| * ‖czBadEuc f₀ q.1 z‖ₑ)
        ((volume.restrict Ωᶜ).prod volume) :=
      (ENNReal.measurable_ofReal.comp
        (((hK_meas j).comp (measurable_fst.sub measurable_snd)).sub
          ((hK_meas j).comp (measurable_fst.sub_const (czCubeCenter q.1)))).norm).aemeasurable.mul
        (hb_int q).aestronglyMeasurable.eNorm.comp_snd
    exact hm_pair.lintegral_prod_right'
  have hvol2 : volume ({x | ENNReal.ofReal (lam / 2) < czBadDominant K f₀ t x} ∩ Ωᶜ) ≤
      ENNReal.ofReal (4 * C₂ / lam) * ∫⁻ z, ‖f₁ z‖ₑ := by
    have hlam2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (lam / 2) :=
      ENNReal.ofReal_pos.mpr (half_pos hlam)
    have hlam2_top : ENNReal.ofReal (lam / 2) ≠ ∞ := ENNReal.ofReal_ne_top
    have hmarkov : ENNReal.ofReal (lam / 2) *
        volume ({x | ENNReal.ofReal (lam / 2) < czBadDominant K f₀ t x} ∩ Ωᶜ) ≤
        ∫⁻ x in Ωᶜ, czBadDominant K f₀ t x := by
      rw [← Measure.restrict_apply' hΩ_meas.compl]
      calc ENNReal.ofReal (lam / 2) *
            volume.restrict Ωᶜ {x | ENNReal.ofReal (lam / 2) < czBadDominant K f₀ t x}
          ≤ ENNReal.ofReal (lam / 2) *
              volume.restrict Ωᶜ {x | ENNReal.ofReal (lam / 2) ≤ czBadDominant K f₀ t x} :=
            mul_le_mul_right
              (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ hx ↦ le_of_lt hx)) _
        _ ≤ ∫⁻ x in Ωᶜ, czBadDominant K f₀ t x :=
            mul_meas_ge_le_lintegral₀ hbad_aemeas _
    have hmarkov' : volume ({x | ENNReal.ofReal (lam / 2) < czBadDominant K f₀ t x} ∩ Ωᶜ) *
        ENNReal.ofReal (lam / 2) ≤ 2 * ENNReal.ofReal C₂ * ∫⁻ z, ‖f₁ z‖ₑ := by
      rw [mul_comm]
      exact hmarkov.trans hbad_int
    have h2 := (ENNReal.le_div_iff_mul_le (Or.inl hlam2_pos.ne') (Or.inl hlam2_top)).mpr hmarkov'
    refine h2.trans_eq ?_
    rw [ENNReal.div_eq_inv_mul, ← mul_assoc]
    congr 1
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat,
      ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl (by norm_num)),
      ENNReal.ofReal_div_of_pos hlam, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    simp only [ENNReal.div_eq_inv_mul]
    ring
  calc volume {x | ENNReal.ofReal lam <
        ⨆ j : ℕ, ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f₁ z‖ₑ}
      ≤ volume (Ω ∪ ({x | ENNReal.ofReal (lam / 2) < czBadDominant K f₀ t x} ∩ Ωᶜ)) :=
        measure_mono_ae hsub_ae
    _ ≤ volume Ω + volume ({x | ENNReal.ofReal (lam / 2) < czBadDominant K f₀ t x} ∩ Ωᶜ) :=
        measure_union_le _ _
    _ ≤ (ENNReal.ofReal (2 * (2 ^ n : ℝ) * C₁ * c_ball / lam) * ∫⁻ z, ‖f₁ z‖ₑ) +
          (ENNReal.ofReal (4 * C₂ / lam) * ∫⁻ z, ‖f₁ z‖ₑ) := add_le_add hvol1 hvol2
    _ = ENNReal.ofReal ((A : ℝ) / lam) * ∫⁻ z, ‖f₁ z‖ₑ := by
        rw [← add_mul]
        congr 1
        dsimp only [A, A_real]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        exact (add_div _ _ _).symm

end ZoWeakType

end Papers.arxiv_2101_07867
