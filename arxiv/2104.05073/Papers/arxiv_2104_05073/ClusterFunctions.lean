module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.LowDimension

/-!
# Multivariate Gaussian Cluster Functions and Asymptotic Limits

This module formalizes centered multivariate Gaussian cumulative distribution functions, marginal
block functions, `n`-body cluster polynomials, sign-indicator integral representations, and
asymptotic clustering limits as one coordinate tends to `±∞`.

## Main definitions

* `Papers.arxiv_2104_05073.gaussianOrthantSet` — the coordinatewise orthant `{u | ∀ i, u i ≤ z i}`
  in `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2104_05073.gaussianCDF` — the centered multivariate Gaussian cumulative
  distribution function `Φ_n(z ∣ S)`.
* `Papers.arxiv_2104_05073.subsetEmbed` and `Papers.arxiv_2104_05073.gaussianCDFSubset` —
  principal-submatrix marginal cumulative distribution functions on index subsets.
* `Papers.arxiv_2104_05073.blockFun` — the `(p, n)` block function summing `p`-variable marginal
  Gaussian cumulative distribution functions.
* `Papers.arxiv_2104_05073.clusterPoly` and `Papers.arxiv_2104_05073.residualPoly` — the
  `n`-body cluster polynomial and its lower-order residual polynomial.
* `Papers.arxiv_2104_05073.removeIdx` — coordinate deletion embedding `Fin n ↪ Fin (n + 1)`.

## Main results

* `Papers.arxiv_2104_05073.gaussianCDF_submatrix` and
  `Papers.arxiv_2104_05073.gaussianCDF_equiv` — marginalization and index-equivalence invariance
  of multivariate Gaussian cumulative distribution functions.
* `Papers.arxiv_2104_05073.integral_sign_indicator_eq_sum` and
  `Papers.arxiv_2104_05073.clusterPoly_eq_integral_sign` — representation of `clusterPoly` as the
  expectation of the product of sign indicators.
* `Papers.arxiv_2104_05073.tendsto_blockFun_atBot`,
  `Papers.arxiv_2104_05073.tendsto_blockFun_self_atBot`,
  `Papers.arxiv_2104_05073.tendsto_blockFun_one_atTop`,
  `Papers.arxiv_2104_05073.tendsto_blockFun_atTop_of_one_le`,
  `Papers.arxiv_2104_05073.tendsto_clusterPoly_atBot`, and
  `Papers.arxiv_2104_05073.tendsto_clusterPoly_atTop` — sharp asymptotic limits of block
  functions and cluster polynomials as one coordinate tends to `±∞`.

## Source correspondence

Formalizes the Gaussian CDF, block function, cluster polynomial, and clustering limits of Alessio
Squarcini, *Multipoint correlation functions at phase separation. Exact results from field theory*,
arXiv:2104.05073v1 (Sec. 2.2: Definition `def_block_functions`, Theorem `thm_cluster_functions`,
Corollary, Lemma `lemma`, and Theorem `thm_clustering`).

## Formalization Notes

* Lemma `lemma` in Sec. 2.2 (`arXiv:2104.05073v1`) states that `lim_{x_n → -∞} ℬ_{p, n} = 0` for
  general `p`, whereas for `0 ≤ p < n` the limit is `ℬ_{p, n - 1}` on the remaining coordinates
  (only `p = n` vanishes); `tendsto_blockFun_atBot` and `tendsto_blockFun_self_atBot` formalize
  the sharp limits needed for `tendsto_clusterPoly_atBot`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Real
open scoped Topology NNReal MatrixOrder

namespace Papers.arxiv_2104_05073

/-! ### Multivariate Gaussian CDF and Marginalization -/

/-- The coordinatewise orthant `{u | ∀ i, u i ≤ z i}` in `EuclideanSpace ℝ ι`. -/
def gaussianOrthantSet {ι : Type*} (z : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {u | ∀ i, u i ≤ z i}

/-- Definitional equation for `gaussianOrthantSet`. -/
theorem gaussianOrthantSet_def {ι : Type*} (z : ι → ℝ) :
    gaussianOrthantSet z = {u | ∀ i, u i ≤ z i} :=
  rfl

/-- Membership characterization for `gaussianOrthantSet`. -/
@[simp, grind =]
theorem mem_gaussianOrthantSet {ι : Type*} (z : ι → ℝ) (u : EuclideanSpace ℝ ι) :
    u ∈ gaussianOrthantSet z ↔ ∀ i, u i ≤ z i :=
  Iff.rfl

private theorem measurableSet_gaussianOrthantSet {ι : Type*} [Finite ι] (z : ι → ℝ) :
    MeasurableSet (gaussianOrthantSet z) := by
  rw [gaussianOrthantSet_def]
  have heq : {u : EuclideanSpace ℝ ι | ∀ i, u i ≤ z i} =
      ⋂ i : ι, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Iic (z i) := by
    ext u
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Iic.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

/-- The centered multivariate Gaussian cumulative distribution function `Φ(z ∣ S)`. -/
def gaussianCDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  ((ProbabilityTheory.multivariateGaussian 0 S) (gaussianOrthantSet z)).toReal

/-- Definitional equation for `gaussianCDF`. -/
theorem gaussianCDF_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (z : ι → ℝ) :
    gaussianCDF S z =
      ((ProbabilityTheory.multivariateGaussian 0 S) (gaussianOrthantSet z)).toReal :=
  rfl

/-- The multivariate Gaussian cumulative distribution function is nonnegative. -/
theorem gaussianCDF_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (z : ι → ℝ) :
    0 ≤ gaussianCDF S z := by
  rw [gaussianCDF_def]
  exact ENNReal.toReal_nonneg

/-- The multivariate Gaussian cumulative distribution function is at most `1`. -/
theorem gaussianCDF_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (z : ι → ℝ) :
    gaussianCDF S z ≤ 1 := by
  rw [gaussianCDF_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)

/-- Over `Fin 0`, the multivariate Gaussian cumulative distribution function equals `1`. -/
theorem gaussianCDF_finZero (S : Matrix (Fin 0) (Fin 0) ℝ) (z : Fin 0 → ℝ) :
    gaussianCDF S z = 1 := by
  have huniv : gaussianOrthantSet z = Set.univ := by
    ext u
    simp
  rw [gaussianCDF_def, huniv, measure_univ, ENNReal.toReal_one]

/-- Over `Fin 1` with unit variance, the multivariate Gaussian cumulative distribution function is
`(1 + erf (z 0 / √2)) / 2`. -/
theorem gaussianCDF_finOne (S : Matrix (Fin 1) (Fin 1) ℝ) (hS : S 0 0 = 1) (z : Fin 1 → ℝ) :
    gaussianCDF S z = (1 + TauCeti.Real.erf (z 0 / √2)) / 2 := by
  have hS_psd : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      fin_cases i
      fin_cases j
      rfl
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue, star_trivial, hS,
        one_mul]
      exact mul_self_nonneg (x 0)
  have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin 1) => u 0)
      (ProbabilityTheory.multivariateGaussian 0 S) (gaussianReal 0 1) := by
    simpa [hS] using measurePreserving_eval_multivariateGaussian (μ := 0) hS_psd (i := 0)
  have hpre : gaussianOrthantSet z =
      (fun u : EuclideanSpace ℝ (Fin 1) => u 0) ⁻¹' Set.Iic (z 0) := by
    ext u
    simp [Fin.forall_fin_one]
  rw [gaussianCDF_def, hpre, hmp.measure_preimage measurableSet_Iic.nullMeasurableSet,
    ← measureReal_def, ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_zero_one]

/-- For a positive-definite covariance matrix, `gaussianCDF` equals the Lebesgue set integral of
`multivariateGaussianPDFReal` over `gaussianOrthantSet z`. -/
theorem gaussianCDF_eq_setIntegral_pdf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (z : ι → ℝ) :
    gaussianCDF S z =
      ∫ u in gaussianOrthantSet z, TauCeti.Probability.multivariateGaussianPDFReal 0 S u := by
  have hm := measurableSet_gaussianOrthantSet z
  rw [gaussianCDF_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    withDensity_apply _ hm]
  have hlt : (∫⁻ u in gaussianOrthantSet z,
      TauCeti.Probability.multivariateGaussianPDF 0 S u ∂volume) < ⊤ := by
    rw [← withDensity_apply _ hm, ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0]
    exact measure_lt_top _ _
  have hint : IntegrableOn (TauCeti.Probability.multivariateGaussianPDFReal 0 S)
      (gaussianOrthantSet z) volume := by
    have hmPdf := TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S
    refine ⟨hmPdf.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, TauCeti.Probability.multivariateGaussianPDF_def,
      Real.eNorm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S _)] using hlt
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun u => TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S u)
    hint.aestronglyMeasurable]
  congr 1
  refine setLIntegral_congr_fun hm fun u _ => ?_
  rw [TauCeti.Probability.multivariateGaussianPDF_def]

private theorem gaussianCDF_map_proj {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : κ → ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (z : ι → ℝ) :
    gaussianCDF (S.submatrix f f) (z ∘ f) =
      ((ProbabilityTheory.multivariateGaussian 0 S)
        {u : EuclideanSpace ℝ ι | ∀ j, u (f j) ≤ z (f j)}).toReal := by
  have hmap := TauCeti.Probability.map_comp_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS f
  have hzero : (WithLp.toLp 2 fun k : κ => (0 : EuclideanSpace ℝ ι) (f k)) = 0 := by
    ext k
    rfl
  rw [hzero] at hmap
  have hpre : (fun x : EuclideanSpace ℝ ι => WithLp.toLp 2 fun k : κ => x (f k)) ⁻¹'
      gaussianOrthantSet (z ∘ f) =
      {u : EuclideanSpace ℝ ι | ∀ j, u (f j) ≤ z (f j)} := by
    ext u
    simp
  rw [gaussianCDF_def, ← hmap, Measure.map_apply (by fun_prop) (measurableSet_gaussianOrthantSet _),
    hpre]

/-- Marginalization of a multivariate Gaussian cumulative distribution function along an
embedding of coordinate index types. -/
theorem gaussianCDF_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ↪ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (z : ι → ℝ) :
    gaussianCDF (S.submatrix e e) (z ∘ e) =
      ((ProbabilityTheory.multivariateGaussian 0 S)
        {u : EuclideanSpace ℝ ι | ∀ j, u (e j) ≤ z (e j)}).toReal :=
  gaussianCDF_map_proj e hS z

/-- Invariance of the multivariate Gaussian cumulative distribution function under an equivalence
of coordinate index types. -/
theorem gaussianCDF_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (S : Matrix ι ι ℝ) (z : ι → ℝ) :
    gaussianCDF (S.submatrix e e) (z ∘ e) = gaussianCDF S z := by
  by_cases hS : S.PosSemidef
  · rw [gaussianCDF_map_proj e hS z, gaussianCDF_def]
    congr 2
    ext u
    simpa [mem_gaussianOrthantSet] using e.forall_congr_right (q := fun i => u i ≤ z i)
  · have hS' : ¬ (S.submatrix e e).PosSemidef := fun h => hS <| by
      have heq : S = (S.submatrix e e).submatrix e.symm e.symm := by
        ext i j
        simp
      rw [heq]
      exact h.submatrix e.symm
    rw [gaussianCDF_def, gaussianCDF_def,
      multivariateGaussian_of_not_posSemidef 0 hS',
      multivariateGaussian_of_not_posSemidef 0 hS,
      Measure.dirac_apply' _ (measurableSet_gaussianOrthantSet _),
      Measure.dirac_apply' _ (measurableSet_gaussianOrthantSet _)]
    have hmem : (0 : EuclideanSpace ℝ κ) ∈ gaussianOrthantSet (z ∘ e) ↔
        (0 : EuclideanSpace ℝ ι) ∈ gaussianOrthantSet z := by
      simp only [mem_gaussianOrthantSet, PiLp.zero_apply, Function.comp_apply]
      exact e.forall_congr_right (q := fun i => (0 : ℝ) ≤ z i)
    by_cases h0 : (0 : EuclideanSpace ℝ ι) ∈ gaussianOrthantSet z
    · have h0' : (0 : EuclideanSpace ℝ κ) ∈ gaussianOrthantSet (z ∘ e) := hmem.mpr h0
      simp [h0, h0']
    · have h0' : (0 : EuclideanSpace ℝ κ) ∉ gaussianOrthantSet (z ∘ e) := fun h => h0 (hmem.mp h)
      simp [h0, h0']

/-! ### Block Functions and Cluster Polynomials -/

/-- The order-preserving embedding `Fin K.card ↪ Fin n` enumerating a subset
`K : Finset (Fin n)`. -/
def subsetEmbed {n : ℕ} (K : Finset (Fin n)) : Fin K.card ↪ Fin n :=
  (K.orderEmbOfFin rfl).toEmbedding

/-- Definitional equation for `subsetEmbed`. -/
theorem subsetEmbed_def {n : ℕ} (K : Finset (Fin n)) :
    subsetEmbed K = (K.orderEmbOfFin rfl).toEmbedding :=
  rfl

/-- The marginal multivariate Gaussian cumulative distribution function restricted to the index
subset `K : Finset (Fin n)`. -/
def gaussianCDFSubset {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (K : Finset (Fin n)) : ℝ :=
  gaussianCDF (S.submatrix (subsetEmbed K) (subsetEmbed K)) (z ∘ subsetEmbed K)

/-- Definitional equation for `gaussianCDFSubset`. -/
theorem gaussianCDFSubset_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (K : Finset (Fin n)) :
    gaussianCDFSubset S z K =
      gaussianCDF (S.submatrix (subsetEmbed K) (subsetEmbed K)) (z ∘ subsetEmbed K) :=
  rfl

/-- On the empty subset, `gaussianCDFSubset` equals `1`. -/
theorem gaussianCDFSubset_empty {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    gaussianCDFSubset S z ∅ = 1 := by
  rw [gaussianCDFSubset_def]
  exact gaussianCDF_finZero _ _

/-- On the full set `Finset.univ`, `gaussianCDFSubset` equals `gaussianCDF`. -/
theorem gaussianCDFSubset_univ {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    gaussianCDFSubset S z Finset.univ = gaussianCDF S z := by
  let e : Fin (Finset.univ : Finset (Fin n)).card ≃ Fin n :=
    (Fin.castOrderIso (Finset.card_fin n)).toEquiv
  have he : ⇑(subsetEmbed (Finset.univ : Finset (Fin n))) = ⇑e := by
    rw [subsetEmbed_def]
    exact (Finset.orderEmbOfFin_unique rfl (fun _ => Finset.mem_univ _)
      (Fin.castOrderIso (Finset.card_fin n)).strictMono).symm
  rw [gaussianCDFSubset_def]
  have hsub : S.submatrix (subsetEmbed (Finset.univ : Finset (Fin n)))
      (subsetEmbed (Finset.univ : Finset (Fin n))) = S.submatrix e e := by
    rw [he]
  have hz : z ∘ subsetEmbed (Finset.univ : Finset (Fin n)) = z ∘ e := by
    rw [he]
  rw [hsub, hz]
  exact gaussianCDF_equiv e S z

private theorem gaussianCDFSubset_eq_measure {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (z : Fin n → ℝ) (K : Finset (Fin n)) :
    gaussianCDFSubset S z K =
      ((ProbabilityTheory.multivariateGaussian 0 S)
        {u : EuclideanSpace ℝ (Fin n) | ∀ i ∈ K, u i ≤ z i}).toReal := by
  rw [gaussianCDFSubset_def, gaussianCDF_submatrix (subsetEmbed K) hS z]
  congr 2
  ext u
  simp only [Set.mem_ofPred_eq, subsetEmbed_def, RelEmbedding.coe_toEmbedding]
  constructor
  · intro h i hi
    have hmem : i ∈ Set.range (K.orderEmbOfFin rfl) := by
      simpa [Finset.range_orderEmbOfFin] using hi
    rcases hmem with ⟨j, rfl⟩
    exact h j
  · intro h j
    exact h _ (Finset.orderEmbOfFin_mem K rfl j)

/-- Expectation of the product of coordinate sign indicators `∏ i, (2 * 1_{u_i ≤ z_i} - 1)`
under `multivariateGaussian 0 S`, expanded over subsets `K : Finset (Fin n)`. -/
theorem integral_sign_indicator_eq_sum {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (z : Fin n → ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin n),
        (∏ i : Fin n, (2 * Set.indicator (Set.Iic (z i)) (fun _ => (1 : ℝ)) (u i) - 1))
        ∂(ProbabilityTheory.multivariateGaussian 0 S) =
      ∑ K : Finset (Fin n),
        (-1 : ℝ) ^ (n - K.card) * (2 : ℝ) ^ K.card * gaussianCDFSubset S z K := by
  let μ := ProbabilityTheory.multivariateGaussian 0 S
  let A : Finset (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun K => {u | ∀ i ∈ K, u i ≤ z i}
  have hAmeas : ∀ K, MeasurableSet (A K) := fun K => by
    have heq : A K = ⋂ i ∈ K, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Iic (z i) := by
      ext u
      simp [A]
    rw [heq]
    exact MeasurableSet.biInter K.countable_toSet fun i _ =>
      measurableSet_Iic.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hexpand : ∀ u : EuclideanSpace ℝ (Fin n),
      (∏ i : Fin n, (2 * Set.indicator (Set.Iic (z i)) (fun _ => (1 : ℝ)) (u i) - 1)) =
        ∑ K ∈ (Finset.univ : Finset (Fin n)).powerset,
          (-1 : ℝ) ^ (n - K.card) * (2 : ℝ) ^ K.card *
            (A K).indicator (fun _ => (1 : ℝ)) u := by
    intro u
    have hprod := Finset.prod_add (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => 2 * Set.indicator (Set.Iic (z i)) (fun _ => (1 : ℝ)) (u i))
      (g := fun _ => (-1 : ℝ))
    simp only [sub_eq_add_neg]
    rw [hprod]
    refine Finset.sum_congr rfl fun K hK => ?_
    have hKsub : K ⊆ Finset.univ := Finset.mem_powerset.mp hK
    have hcard : (Finset.univ \ K).card = n - K.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin]
    have hind : (∏ i ∈ K, Set.indicator (Set.Iic (z i)) (fun _ => (1 : ℝ)) (u i)) =
        (A K).indicator (fun _ => (1 : ℝ)) u := by
      by_cases hu : u ∈ A K
      · rw [Set.indicator_of_mem hu]
        exact Finset.prod_eq_one fun i hi => Set.indicator_of_mem (hu i hi) _
      · rw [Set.indicator_of_notMem hu]
        simp only [A, Set.mem_ofPred_eq, not_forall] at hu
        rcases hu with ⟨i, hi, hui⟩
        exact Finset.prod_eq_zero hi (Set.indicator_of_notMem hui _)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, hcard, hind]
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum]
  · rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hind_one : ∫ u : EuclideanSpace ℝ (Fin n), (A K).indicator (fun _ => (1 : ℝ)) u ∂μ =
        μ.real (A K) :=
      integral_indicator_one (hAmeas K)
    rw [integral_const_mul, hind_one, measureReal_def, gaussianCDFSubset_eq_measure hS z K]
  · intro K _
    exact ((integrable_const (1 : ℝ)).indicator (hAmeas K)).const_mul _

/-- The `(p, n)` block function `ℬ_{p, n}(z ∣ S)` summing `p`-variable marginal Gaussian
cumulative distribution functions. -/
def blockFun (p n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard p, gaussianCDFSubset S z K

/-- Definitional equation for `blockFun`. -/
theorem blockFun_def (p n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    blockFun p n S z =
      ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard p, gaussianCDFSubset S z K :=
  rfl

/-- The `(0, n)` block function equals `1`. -/
theorem blockFun_zero (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    blockFun 0 n S z = 1 := by
  rw [blockFun_def, Finset.powersetCard_zero, Finset.sum_singleton]
  exact gaussianCDFSubset_empty S z

/-- The `(n, n)` block function equals `gaussianCDF S z`. -/
theorem blockFun_self (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    blockFun n n S z = gaussianCDF S z := by
  have hpc : (Finset.univ : Finset (Fin n)).powersetCard
      (Finset.univ : Finset (Fin n)).card = {Finset.univ} :=
    Finset.powersetCard_self _
  rw [Finset.card_fin] at hpc
  rw [blockFun_def, hpc, Finset.sum_singleton]
  exact gaussianCDFSubset_univ S z

/-- For `n < p`, the `(p, n)` block function vanishes. -/
theorem blockFun_eq_zero_of_lt {p n : ℕ} (h : n < p)
    (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    blockFun p n S z = 0 := by
  have hcard : (Finset.univ : Finset (Fin n)).card < p := by simpa using h
  rw [blockFun_def, Finset.powersetCard_eq_empty.mpr hcard, Finset.sum_empty]

/-- The `n`-body cluster polynomial `𝒢_n(z ∣ S)`. -/
def clusterPoly (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ p ∈ Finset.range (n + 1), (-1 : ℝ) ^ p * (2 : ℝ) ^ (n - p) * blockFun (n - p) n S z

/-- Definitional equation for `clusterPoly`. -/
theorem clusterPoly_def (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    clusterPoly n S z =
      ∑ p ∈ Finset.range (n + 1), (-1 : ℝ) ^ p * (2 : ℝ) ^ (n - p) * blockFun (n - p) n S z :=
  rfl

/-- The residual polynomial `ℛ_n(z ∣ S)` comprising terms `p = 1, ..., n` of `clusterPoly`. -/
def residualPoly (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ p ∈ Finset.Ico 1 (n + 1), (-1 : ℝ) ^ p * (2 : ℝ) ^ (n - p) * blockFun (n - p) n S z

/-- Definitional equation for `residualPoly`. -/
theorem residualPoly_def (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    residualPoly n S z =
      ∑ p ∈ Finset.Ico 1 (n + 1), (-1 : ℝ) ^ p * (2 : ℝ) ^ (n - p) * blockFun (n - p) n S z :=
  rfl

/-- Decomposition `clusterPoly n S z = 2 ^ n * gaussianCDF S z + residualPoly n S z`. -/
theorem clusterPoly_eq_add_residualPoly (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    clusterPoly n S z = (2 : ℝ) ^ n * gaussianCDF S z + residualPoly n S z := by
  rw [clusterPoly_def, residualPoly_def, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  simp [blockFun_self]

/-- Representation of `clusterPoly` as the Gaussian expectation of the product of coordinate
sign functions. -/
theorem clusterPoly_eq_integral_sign {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (z : Fin n → ℝ) :
    clusterPoly n S z =
      ∫ u : EuclideanSpace ℝ (Fin n),
        (∏ i : Fin n, if u i ≤ z i then (1 : ℝ) else -1)
        ∂(ProbabilityTheory.multivariateGaussian 0 S) := by
  have hsign : ∀ u : EuclideanSpace ℝ (Fin n),
      (∏ i : Fin n, if u i ≤ z i then (1 : ℝ) else -1) =
        ∏ i : Fin n, (2 * Set.indicator (Set.Iic (z i)) (fun _ => (1 : ℝ)) (u i) - 1) := by
    intro u
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : u i ≤ z i
    · simp [hi]
      norm_num
    · simp [hi]
  simp_rw [hsign]
  rw [integral_sign_indicator_eq_sum hS z]
  have hfib : (∑ K : Finset (Fin n),
      (-1 : ℝ) ^ (n - K.card) * (2 : ℝ) ^ K.card * gaussianCDFSubset S z K) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * (2 : ℝ) ^ k * blockFun k n S z := by
    have hmap : ∀ K ∈ (Finset.univ : Finset (Finset (Fin n))),
        K.card ∈ Finset.range (n + 1) := fun K _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using K.card_le_univ))
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : (Finset.univ.filter fun K : Finset (Fin n) => K.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext K
      simp
    rw [hfilt, blockFun_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [(Finset.mem_powersetCard.mp hK).2]
  rw [hfib, ← Finset.sum_range_reflect (fun k => (-1 : ℝ) ^ (n - k) * (2 : ℝ) ^ k *
    blockFun k n S z) (n + 1), clusterPoly_def]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hidx : n + 1 - 1 - p = n - p := by omega
  rw [hidx, Nat.sub_sub_self hpn]

/-- Explicit evaluation of `clusterPoly` for `n = 0`. -/
theorem clusterPoly_zero (S : Matrix (Fin 0) (Fin 0) ℝ) (z : Fin 0 → ℝ) :
    clusterPoly 0 S z = 1 := by
  simp [clusterPoly_def, blockFun_zero]

/-- Explicit evaluation of `clusterPoly` for `n = 1`. -/
theorem clusterPoly_one (S : Matrix (Fin 1) (Fin 1) ℝ) (z : Fin 1 → ℝ) :
    clusterPoly 1 S z = 2 * gaussianCDF S z - 1 := by
  rw [clusterPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, one_mul, mul_one,
    blockFun_self, blockFun_zero]
  ring

/-- Explicit evaluation of `clusterPoly` for `n = 2`. -/
theorem clusterPoly_two (S : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ) :
    clusterPoly 2 S z =
      4 * gaussianCDF S z - 2 * gaussianCDFSubset S z {0} -
        2 * gaussianCDFSubset S z {1} + 1 := by
  have hp1 : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  rw [clusterPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one,
    blockFun_self, blockFun_zero]
  rw [blockFun_def, hp1, Finset.sum_pair (by decide)]
  ring

/-- Explicit evaluation of `clusterPoly` for `n = 3`. -/
theorem clusterPoly_three (S : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℝ) :
    clusterPoly 3 S z =
      8 * gaussianCDF S z
        - 4 * gaussianCDFSubset S z {0, 1}
        - 4 * gaussianCDFSubset S z {0, 2}
        - 4 * gaussianCDFSubset S z {1, 2}
        + 2 * gaussianCDFSubset S z {0}
        + 2 * gaussianCDFSubset S z {1}
        + 2 * gaussianCDFSubset S z {2}
        - 1 := by
  have hp2 : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
      {{0, 1}, {0, 2}, {1, 2}} := by decide
  have hp1 : (Finset.univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  rw [clusterPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one,
    blockFun_self, blockFun_zero]
  rw [blockFun_def, hp2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [blockFun_def, hp1, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

/-- Explicit evaluation of `clusterPoly` for `n = 4`. -/
theorem clusterPoly_four (S : Matrix (Fin 4) (Fin 4) ℝ) (z : Fin 4 → ℝ) :
    clusterPoly 4 S z =
      16 * gaussianCDF S z
        - 8 * gaussianCDFSubset S z {0, 1, 2}
        - 8 * gaussianCDFSubset S z {0, 1, 3}
        - 8 * gaussianCDFSubset S z {0, 2, 3}
        - 8 * gaussianCDFSubset S z {1, 2, 3}
        + 4 * gaussianCDFSubset S z {0, 1}
        + 4 * gaussianCDFSubset S z {0, 2}
        + 4 * gaussianCDFSubset S z {0, 3}
        + 4 * gaussianCDFSubset S z {1, 2}
        + 4 * gaussianCDFSubset S z {1, 3}
        + 4 * gaussianCDFSubset S z {2, 3}
        - 2 * gaussianCDFSubset S z {0}
        - 2 * gaussianCDFSubset S z {1}
        - 2 * gaussianCDFSubset S z {2}
        - 2 * gaussianCDFSubset S z {3}
        + 1 := by
  have hp3 : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
  have hp2 : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  have hp1 : (Finset.univ : Finset (Fin 4)).powersetCard 1 =
      {{0}, {1}, {2}, {3}} := by decide
  rw [clusterPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one,
    blockFun_self, blockFun_zero]
  rw [blockFun_def, hp3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  rw [blockFun_def, hp2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [blockFun_def, hp1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  ring

/-! ### Asymptotic Clustering Limits -/

/-- Coordinate deletion embedding `Fin n ↪ Fin (n + 1)` omitting index `j`. -/
def removeIdx {n : ℕ} (j : Fin (n + 1)) : Fin n ↪ Fin (n + 1) :=
  ⟨j.succAbove, Fin.succAbove_right_injective⟩

/-- Definitional equation for `removeIdx`. -/
theorem removeIdx_def {n : ℕ} (j : Fin (n + 1)) :
    removeIdx j = ⟨j.succAbove, Fin.succAbove_right_injective⟩ :=
  rfl

private theorem tendsto_gaussianCDF_update_atBot {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (z : ι → ℝ) :
    Tendsto (fun t => gaussianCDF S (Function.update z j t)) atBot (𝓝 0) := by
  let μ := ProbabilityTheory.multivariateGaussian 0 S
  let ν := gaussianReal (0 : ℝ) (S j j).toNNReal
  have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ ι => u j) μ ν := by
    simpa [μ, ν] using measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := j)
  have hle : ∀ t : ℝ, gaussianCDF S (Function.update z j t) ≤ cdf ν t := fun t => by
    rw [gaussianCDF_def, cdf_eq_real, measureReal_def,
      ← hmp.measure_preimage measurableSet_Iic.nullMeasurableSet]
    refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun u hu => ?_)
    simpa using hu j
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_cdf_atBot ν)
    (fun t => gaussianCDF_nonneg S _) hle

private theorem tendsto_gaussianCDF_update_atTop {n : ℕ} (j : Fin (n + 1))
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef) (z : Fin (n + 1) → ℝ) :
    Tendsto (fun t => gaussianCDF S (Function.update z j t)) atTop
      (𝓝 (gaussianCDF (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j))) := by
  let μ := ProbabilityTheory.multivariateGaussian 0 S
  let ν := gaussianReal (0 : ℝ) (S j j).toNNReal
  have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin (n + 1)) => u j) μ ν := by
    simpa [μ, ν] using measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := j)
  let B : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {u | ∀ k : Fin n, u (removeIdx j k) ≤ z (removeIdx j k)}
  have hBmeas : MeasurableSet B := by
    have heq : B = ⋂ k : Fin n,
        (EuclideanSpace.proj (𝕜 := ℝ) (removeIdx j k : Fin (n + 1))) ⁻¹'
          Set.Iic (z (removeIdx j k)) := by
      ext u
      simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun k =>
      measurableSet_Iic.preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (removeIdx j k : Fin (n + 1))).continuous.measurable
  have hBlim : gaussianCDF (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j) =
      (μ B).toReal :=
    gaussianCDF_submatrix (removeIdx j) hS z
  have hsub : ∀ t : ℝ, gaussianOrthantSet (Function.update z j t) ⊆ B := fun t u hu k => by
    have hne : removeIdx j k ≠ j := Fin.succAbove_ne j k
    simpa [B, Function.update, hne] using hu (removeIdx j k)
  have hdiff : ∀ t : ℝ, (μ B).toReal - gaussianCDF S (Function.update z j t) ≤
      1 - cdf ν t := fun t => by
    rw [gaussianCDF_def, ← ENNReal.toReal_sub_of_le (measure_mono (hsub t)) (measure_ne_top μ _),
      ← measure_sdiff (hsub t) (measurableSet_gaussianOrthantSet _).nullMeasurableSet
        (measure_ne_top μ _)]
    have hdiff_sub : B \ gaussianOrthantSet (Function.update z j t) ⊆
        (fun u : EuclideanSpace ℝ (Fin (n + 1)) => u j) ⁻¹' Set.Ioi t := by
      intro u ⟨huB, huE⟩
      simp only [mem_gaussianOrthantSet, not_forall, not_le] at huE
      rcases huE with ⟨i, hi⟩
      by_cases hij : i = j
      · subst hij
        simpa using hi
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        exfalso
        have hBk : u (removeIdx j k) ≤ z (removeIdx j k) := huB k
        have hi' : z (removeIdx j k) < u (removeIdx j k) := by
          simpa [Function.update, hij, removeIdx] using hi
        exact hi'.not_ge hBk
    have hle1 : (μ (B \ gaussianOrthantSet (Function.update z j t))).toReal ≤
        (ν (Set.Ioi t)).toReal := by
      rw [← hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet]
      exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hdiff_sub)
    have hcompl : (ν (Set.Ioi t)).toReal = 1 - cdf ν t := by
      rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top ν _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one, cdf_eq_real,
        measureReal_def]
    exact hle1.trans_eq hcompl
  have hdiff_nonneg : ∀ t : ℝ, 0 ≤ (μ B).toReal - gaussianCDF S (Function.update z j t) :=
    fun t => sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hsub t)))
  have hzero : Tendsto (fun t => (μ B).toReal - gaussianCDF S (Function.update z j t))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => 1 - cdf ν t) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub (tendsto_cdf_atTop ν)
    rw [sub_self] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 hdiff_nonneg hdiff
  rw [hBlim]
  have hgoal : (fun t => gaussianCDF S (Function.update z j t)) =
      fun t => (μ B).toReal - ((μ B).toReal - gaussianCDF S (Function.update z j t)) := by
    ext t
    ring
  rw [hgoal]
  simpa using (tendsto_const_nhds (x := (μ B).toReal)).sub hzero

private theorem gaussianCDFSubset_map_removeIdx {n : ℕ} (j : Fin (n + 1))
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (z : Fin (n + 1) → ℝ) (L : Finset (Fin n)) :
    gaussianCDFSubset S z (L.map (removeIdx j)) =
      gaussianCDFSubset (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j) L := by
  let K := L.map (removeIdx j)
  let eCard : Fin K.card ≃o Fin L.card := Fin.castOrderIso (Finset.card_map _)
  let f : Fin K.card → Fin (n + 1) := fun k => removeIdx j (subsetEmbed L (eCard k))
  have hf_mem : ∀ k, f k ∈ K := fun k =>
    Finset.mem_map_of_mem (removeIdx j) (Finset.orderEmbOfFin_mem L rfl (eCard k))
  have hf_mono : StrictMono f :=
    (Fin.strictMono_succAbove j).comp ((L.orderEmbOfFin rfl).strictMono.comp eCard.strictMono)
  have heq : ⇑(subsetEmbed K) = f := by
    rw [subsetEmbed_def]
    exact (Finset.orderEmbOfFin_unique rfl hf_mem hf_mono).symm
  rw [gaussianCDFSubset_def, gaussianCDFSubset_def]
  have hsub : S.submatrix (subsetEmbed K) (subsetEmbed K) =
      ((S.submatrix (removeIdx j) (removeIdx j)).submatrix
        (subsetEmbed L) (subsetEmbed L)).submatrix eCard.toEquiv eCard.toEquiv := by
    ext a b
    simp [heq, f]
  have hz : z ∘ subsetEmbed K = ((z ∘ removeIdx j) ∘ subsetEmbed L) ∘ eCard.toEquiv := by
    ext a
    simp [heq, f]
  rw [hsub, hz]
  exact gaussianCDF_equiv eCard.toEquiv _ _

private lemma update_comp_subsetEmbed {n : ℕ} (j : Fin (n + 1)) (z : Fin (n + 1) → ℝ)
    {K : Finset (Fin (n + 1))} (k₀ : Fin K.card) (hk₀ : K.orderEmbOfFin rfl k₀ = j) (t : ℝ) :
    (Function.update z j t) ∘ subsetEmbed K = Function.update (z ∘ subsetEmbed K) k₀ t := by
  ext k
  simp only [Function.comp_apply, subsetEmbed_def, RelEmbedding.coe_toEmbedding]
  by_cases hk : k = k₀
  · subst hk
    simp [hk₀]
  · have hne : K.orderEmbOfFin rfl k ≠ j := by
      rw [← hk₀]
      exact (K.orderEmbOfFin rfl).injective.ne hk
    simp [Function.update, hk, hne]

private theorem tendsto_gaussianCDFSubset_insert_atBot {n : ℕ} (j : Fin (n + 1))
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef)
    (z : Fin (n + 1) → ℝ) {K : Finset (Fin (n + 1))} (hj : j ∈ K) :
    Tendsto (fun t => gaussianCDFSubset S (Function.update z j t) K) atBot (𝓝 0) := by
  have hjrange : j ∈ Set.range (K.orderEmbOfFin rfl) := by
    simpa [Finset.range_orderEmbOfFin] using hj
  rcases hjrange with ⟨k₀, hk₀⟩
  have hfun : (fun t => gaussianCDFSubset S (Function.update z j t) K) =
      fun t => gaussianCDF (S.submatrix (subsetEmbed K) (subsetEmbed K))
        (Function.update (z ∘ subsetEmbed K) k₀ t) := funext fun t => by
    rw [gaussianCDFSubset_def, update_comp_subsetEmbed j z k₀ hk₀ t]
  rw [hfun]
  exact tendsto_gaussianCDF_update_atBot k₀ (hS.submatrix (subsetEmbed K)) (z ∘ subsetEmbed K)

private theorem tendsto_gaussianCDFSubset_insert_atTop {n : ℕ} (j : Fin (n + 1))
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef)
    (z : Fin (n + 1) → ℝ) {L : Finset (Fin n)} :
    Tendsto (fun t => gaussianCDFSubset S (Function.update z j t)
        (insert j (L.map (removeIdx j)))) atTop
      (𝓝 (gaussianCDFSubset (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j) L)) := by
  let M := L.map (removeIdx j)
  let K := insert j M
  have hjM : j ∉ M := by
    simp only [M, Finset.mem_map, not_exists, not_and]
    intro k _ hk
    exact Fin.succAbove_ne j k hk
  have hcard : K.card = L.card + 1 := by
    rw [Finset.card_insert_of_notMem hjM, Finset.card_map]
  let eSucc : Fin (L.card + 1) ≃o Fin K.card := Fin.castOrderIso hcard.symm
  have hjK : j ∈ K := Finset.mem_insert_self j M
  have hjrange : j ∈ Set.range (K.orderEmbOfFin rfl) := by
    simpa [Finset.range_orderEmbOfFin] using hjK
  rcases hjrange with ⟨k₀, hk₀⟩
  let k₀' : Fin (L.card + 1) := eSucc.symm k₀
  have hk₀' : K.orderEmbOfFin rfl (eSucc k₀') = j := by
    simpa [k₀'] using hk₀
  have hcardM : M.card = L.card := Finset.card_map _
  let eCardM : Fin M.card ≃o Fin L.card := Fin.castOrderIso hcardM
  let f : Fin M.card → Fin (n + 1) :=
    fun m => K.orderEmbOfFin rfl (eSucc (removeIdx k₀' (eCardM m)))
  have hf_mem : ∀ m, f m ∈ M := fun m => by
    have hmK : f m ∈ K := Finset.orderEmbOfFin_mem K rfl _
    rcases Finset.mem_insert.mp hmK with hm | hm
    · exfalso
      have hinj : eSucc (removeIdx k₀' (eCardM m)) = eSucc k₀' :=
        (K.orderEmbOfFin rfl).injective (hm.trans hk₀'.symm)
      exact Fin.succAbove_ne k₀' (eCardM m) (eSucc.injective hinj)
    · exact hm
  have hf_mono : StrictMono f :=
    (K.orderEmbOfFin rfl).strictMono.comp
      (eSucc.strictMono.comp ((Fin.strictMono_succAbove k₀').comp eCardM.strictMono))
  have heqM : ⇑(subsetEmbed M) = f := by
    rw [subsetEmbed_def]
    exact (Finset.orderEmbOfFin_unique rfl hf_mem hf_mono).symm
  let e : Fin (L.card + 1) ↪ Fin (n + 1) := eSucc.toEmbedding.trans (subsetEmbed K)
  have he_k₀' : e k₀' = j := hk₀'
  have he_rem : ∀ m : Fin L.card, e (removeIdx k₀' m) = subsetEmbed M (eCardM.symm m) := fun m => by
    rw [heqM]
    simp [f, e, subsetEmbed_def]
  have heq_equiv : ∀ t : ℝ, gaussianCDFSubset S (Function.update z j t) K =
      gaussianCDF (S.submatrix e e) (Function.update (z ∘ e) k₀' t) := fun t => by
    rw [gaussianCDFSubset_def]
    have hsub : S.submatrix (subsetEmbed K) (subsetEmbed K) =
        (S.submatrix e e).submatrix eSucc.symm.toEquiv eSucc.symm.toEquiv := by
      ext a b
      simp [e]
    have hz : (Function.update z j t) ∘ subsetEmbed K =
        (Function.update (z ∘ e) k₀' t) ∘ eSucc.symm.toEquiv := by
      ext a
      simp only [Function.comp_apply, OrderIso.coe_toEquiv]
      by_cases ha : a = k₀
      · subst ha
        simp [k₀', e, subsetEmbed_def, hk₀]
      · have hne1 : eSucc.symm a ≠ k₀' := fun h => ha (eSucc.symm.injective h)
        have hne2 : (subsetEmbed K) a ≠ j := by
          rw [subsetEmbed_def, RelEmbedding.coe_toEmbedding, ← hk₀]
          exact (K.orderEmbOfFin rfl).injective.ne ha
        simp [Function.update, hne1, hne2, e]
    rw [hsub, hz]
    exact gaussianCDF_equiv eSucc.symm.toEquiv _ _
  have hfun : (fun t => gaussianCDFSubset S (Function.update z j t) K) =
      fun t => gaussianCDF (S.submatrix e e) (Function.update (z ∘ e) k₀' t) :=
    funext heq_equiv
  rw [hfun]
  have hlim := tendsto_gaussianCDF_update_atTop k₀' (hS.submatrix e) (z ∘ e)
  have hlim_eq : gaussianCDF ((S.submatrix e e).submatrix (removeIdx k₀') (removeIdx k₀'))
      ((z ∘ e) ∘ removeIdx k₀') =
      gaussianCDFSubset (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j) L := by
    rw [← gaussianCDFSubset_map_removeIdx j S z L, gaussianCDFSubset_def]
    have hsub : (S.submatrix e e).submatrix (removeIdx k₀') (removeIdx k₀') =
        (S.submatrix (subsetEmbed M) (subsetEmbed M)).submatrix
          eCardM.symm.toEquiv eCardM.symm.toEquiv := by
      ext a b
      simp only [Matrix.submatrix_apply, OrderIso.coe_toEquiv]
      rw [he_rem a, he_rem b]
    have hz : (z ∘ e) ∘ removeIdx k₀' = (z ∘ subsetEmbed M) ∘ eCardM.symm.toEquiv := by
      ext a
      simp only [Function.comp_apply, OrderIso.coe_toEquiv]
      rw [he_rem a]
    rw [hsub, hz]
    exact gaussianCDF_equiv eCardM.symm.toEquiv _ _
  rwa [hlim_eq] at hlim

private theorem blockFun_succ_split {n : ℕ} (p : ℕ) (j : Fin (n + 1))
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (z' : Fin (n + 1) → ℝ) :
    blockFun p (n + 1) S z' =
      blockFun p n (S.submatrix (removeIdx j) (removeIdx j)) (z' ∘ removeIdx j) +
        ∑ K ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard p with j ∈ K,
          gaussianCDFSubset S z' K := by
  rw [blockFun_def, ← Finset.sum_filter_not_add_sum_filter
    ((Finset.univ : Finset (Fin (n + 1))).powersetCard p) (fun K => j ∈ K)]
  congr 1
  rw [blockFun_def]
  symm
  refine Finset.sum_bij (fun L _ => L.map (removeIdx j)) ?_ ?_ ?_ ?_
  · intro L hL
    rw [Finset.mem_powersetCard] at hL
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hL.2]⟩, ?_⟩
    simp only [Finset.mem_map, not_exists, not_and]
    intro k _ hk
    exact Fin.succAbove_ne j k hk
  · intro L₁ _ L₂ _ h
    exact Finset.map_injective (removeIdx j) h
  · intro K hK
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hK
    let L : Finset (Fin n) := Finset.univ.filter fun k : Fin n => removeIdx j k ∈ K
    refine ⟨L, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · have hmap : L.map (removeIdx j) = K := by
        ext i
        simp only [L, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact hk
        · intro hiK
          have hij : i ≠ j := fun h => hK.2 (h ▸ hiK)
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          exact ⟨k, hiK, rfl⟩
      rw [← Finset.card_map (f := removeIdx j) (s := L), hmap, hK.1.2]
    · ext i
      simp only [L, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact hk
      · intro hiK
        have hij : i ≠ j := fun h => hK.2 (h ▸ hiK)
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        exact ⟨k, hiK, rfl⟩
  · intro L _
    exact (gaussianCDFSubset_map_removeIdx j S z' L).symm

private theorem update_comp_removeIdx {n : ℕ} (j : Fin (n + 1))
    (z : Fin (n + 1) → ℝ) (t : ℝ) :
    (Function.update z j t) ∘ removeIdx j = z ∘ removeIdx j := by
  ext k
  have hne : removeIdx j k ≠ j := Fin.succAbove_ne j k
  simp [Function.update, hne]

private theorem tendsto_blockFun_atBot_aux {n : ℕ} (p : ℕ) (j : Fin (n + 1))
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef) (z : Fin (n + 1) → ℝ) :
    Tendsto (fun t => blockFun p (n + 1) S (Function.update z j t)) atBot
      (𝓝 (blockFun p n (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j))) := by
  simp_rw [blockFun_succ_split p j S (Function.update z j _), update_comp_removeIdx]
  have hsum : Tendsto (fun t =>
      ∑ K ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard p with j ∈ K,
        gaussianCDFSubset S (Function.update z j t) K) atBot (𝓝 0) := by
    simpa using tendsto_finsetSum _ fun K hK =>
      tendsto_gaussianCDFSubset_insert_atBot j hS z (Finset.mem_filter.mp hK).2
  simpa using tendsto_const_nhds.add hsum

private theorem tendsto_blockFun_atTop_aux {n : ℕ} (p : ℕ) (j : Fin (n + 1))
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef) (z : Fin (n + 1) → ℝ) :
    Tendsto (fun t => blockFun (p + 1) (n + 1) S (Function.update z j t)) atTop
      (𝓝 (blockFun (p + 1) n (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j) +
        blockFun p n (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j))) := by
  simp_rw [blockFun_succ_split (p + 1) j S (Function.update z j _), update_comp_removeIdx]
  refine tendsto_const_nhds.add ?_
  have hbij : ∀ t : ℝ,
      (∑ K ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (p + 1) with j ∈ K,
        gaussianCDFSubset S (Function.update z j t) K) =
      ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard p,
        gaussianCDFSubset S (Function.update z j t) (insert j (L.map (removeIdx j))) := by
    intro t
    symm
    refine Finset.sum_bij (fun L _ => insert j (L.map (removeIdx j))) ?_ ?_ ?_ ?_
    · intro L hL
      rw [Finset.mem_powersetCard] at hL
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      have hjL : j ∉ L.map (removeIdx j) := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro k _ hk
        exact Fin.succAbove_ne j k hk
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self j _⟩
      rw [Finset.card_insert_of_notMem hjL, Finset.card_map, hL.2]
    · intro L₁ _ L₂ _ h
      have hj1 : j ∉ L₁.map (removeIdx j) := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro k _ hk
        exact Fin.succAbove_ne j k hk
      have hj2 : j ∉ L₂.map (removeIdx j) := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro k _ hk
        exact Fin.succAbove_ne j k hk
      have hmap : L₁.map (removeIdx j) = L₂.map (removeIdx j) := by
        have h1 := congrArg (fun s => Finset.erase s j) h
        simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using h1
      exact Finset.map_injective (removeIdx j) hmap
    · intro K hK
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hK
      let L : Finset (Fin n) := Finset.univ.filter fun k : Fin n => removeIdx j k ∈ K
      have hmap : insert j (L.map (removeIdx j)) = K := by
        ext i
        simp only [L, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact hK.2
          · exact hk
        · intro hiK
          by_cases hij : i = j
          · exact Or.inl hij
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
            exact Or.inr ⟨k, hiK, rfl⟩
      have hjL : j ∉ L.map (removeIdx j) := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro k _ hk
        exact Fin.succAbove_ne j k hk
      refine ⟨L, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmap⟩
      have hcard := congrArg Finset.card hmap
      rw [Finset.card_insert_of_notMem hjL, Finset.card_map, hK.1.2] at hcard
      exact Nat.succ.inj hcard
    · intro _ _
      rfl
  simp_rw [hbij]
  rw [blockFun_def]
  exact tendsto_finsetSum _ fun L _ => tendsto_gaussianCDFSubset_insert_atTop j hS z

/-- As one argument tends to `-∞`, the `(n + 1, n + 1)` block function tends to `0`. -/
theorem tendsto_blockFun_self_atBot {n : ℕ} (j : Fin (n + 1))
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef) (z : Fin (n + 1) → ℝ) :
    Tendsto (fun t => blockFun (n + 1) (n + 1) S (Function.update z j t)) atBot (𝓝 0) := by
  have h := tendsto_blockFun_atBot_aux (n + 1) j hS z
  rwa [blockFun_eq_zero_of_lt (Nat.lt_succ_self n)] at h

/-- Asymptotic limit of `blockFun p (n + 1)` as one coordinate tends to `-∞`: it converges to
`blockFun p n` on the principal submatrix omitting that index. -/
theorem tendsto_blockFun_atBot (p : ℕ) {n : ℕ} (j : Fin (n + 1))
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef) (z : Fin (n + 1) → ℝ) :
    Tendsto (fun t => blockFun p (n + 1) S (Function.update z j t)) atBot
      (𝓝 (blockFun p n (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j))) :=
  tendsto_blockFun_atBot_aux p j hS z

/-- As one argument tends to `+∞`, `blockFun 1 (n + 1)` converges to
`1 + blockFun 1 n` on the principal submatrix omitting that index. -/
theorem tendsto_blockFun_one_atTop {n : ℕ} (j : Fin (n + 1))
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef) (z : Fin (n + 1) → ℝ) :
    Tendsto (fun t => blockFun 1 (n + 1) S (Function.update z j t)) atTop
      (𝓝 (1 + blockFun 1 n (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j))) := by
  have h := tendsto_blockFun_atTop_aux 0 j hS z
  have h01 : (0 : ℕ) + 1 = 1 := rfl
  rw [h01, blockFun_zero] at h
  simpa only [add_comm _ (1 : ℝ)] using h

/-- For `1 ≤ p`, as one argument tends to `+∞`, `blockFun p (n + 1)` converges to
`blockFun p n + blockFun (p - 1) n` on the principal submatrix omitting that index. -/
theorem tendsto_blockFun_atTop_of_one_le {p n : ℕ} (hp : 1 ≤ p)
    (j : Fin (n + 1)) {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef)
    (z : Fin (n + 1) → ℝ) :
    Tendsto (fun t => blockFun p (n + 1) S (Function.update z j t)) atTop
      (𝓝 (blockFun p n (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j) +
        blockFun (p - 1) n (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j))) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  exact tendsto_blockFun_atTop_aux q j hS z

/-- As one argument tends to `+∞`, `blockFun (n + 1) (n + 1)` converges to `blockFun n n` on the
principal submatrix omitting that index. -/
theorem tendsto_blockFun_self_atTop {n : ℕ} (j : Fin (n + 1))
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef) (z : Fin (n + 1) → ℝ) :
    Tendsto (fun t => blockFun (n + 1) (n + 1) S (Function.update z j t)) atTop
      (𝓝 (blockFun n n (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j))) := by
  have h := tendsto_blockFun_atTop_aux n j hS z
  rwa [blockFun_eq_zero_of_lt (Nat.lt_succ_self n), zero_add] at h

/-- Clustering of the `(n + 1)`-body cluster polynomial as one argument tends to `-∞`. -/
theorem tendsto_clusterPoly_atBot {n : ℕ} (j : Fin (n + 1))
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef) (z : Fin (n + 1) → ℝ) :
    Tendsto (fun t => clusterPoly (n + 1) S (Function.update z j t)) atBot
      (𝓝 (- clusterPoly n (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j))) := by
  let S' := S.submatrix (removeIdx j) (removeIdx j)
  let z' := z ∘ removeIdx j
  simp_rw [clusterPoly_def]
  have hsum : Tendsto (fun t => ∑ p ∈ Finset.range (n + 2),
      (-1 : ℝ) ^ p * (2 : ℝ) ^ (n + 1 - p) * blockFun (n + 1 - p) (n + 1) S (Function.update z j t))
      atBot (𝓝 (∑ p ∈ Finset.range (n + 2),
        (-1 : ℝ) ^ p * (2 : ℝ) ^ (n + 1 - p) * blockFun (n + 1 - p) n S' z')) :=
    tendsto_finsetSum _ fun p _ =>
      tendsto_const_nhds.mul (tendsto_blockFun_atBot_aux (n + 1 - p) j hS z)
  have hlim_eq : (∑ p ∈ Finset.range (n + 2),
      (-1 : ℝ) ^ p * (2 : ℝ) ^ (n + 1 - p) * blockFun (n + 1 - p) n S' z') =
      - clusterPoly n S' z' := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul,
      blockFun_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, add_zero]
    rw [clusterPoly_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsub : n + 1 - (p + 1) = n - p := by omega
    rw [hsub, pow_succ]
    ring
  rwa [hlim_eq] at hsum

/-- Clustering of the `(n + 1)`-body cluster polynomial as one argument tends to `+∞`. -/
theorem tendsto_clusterPoly_atTop {n : ℕ} (j : Fin (n + 1))
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef) (z : Fin (n + 1) → ℝ) :
    Tendsto (fun t => clusterPoly (n + 1) S (Function.update z j t)) atTop
      (𝓝 (clusterPoly n (S.submatrix (removeIdx j) (removeIdx j)) (z ∘ removeIdx j))) := by
  let S' := S.submatrix (removeIdx j) (removeIdx j)
  let z' := z ∘ removeIdx j
  have hsplit : ∀ t : ℝ, clusterPoly (n + 1) S (Function.update z j t) =
      (∑ p ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ p * (2 : ℝ) ^ (n + 1 - p) *
          blockFun ((n - p) + 1) (n + 1) S (Function.update z j t)) +
        (-1 : ℝ) ^ (n + 1) := fun t => by
    rw [clusterPoly_def, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, blockFun_zero]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hsub : n + 1 - p = (n - p) + 1 := by omega
    rw [hsub]
  simp_rw [hsplit]
  have hsum : Tendsto (fun t => ∑ p ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ p * (2 : ℝ) ^ (n + 1 - p) *
        blockFun ((n - p) + 1) (n + 1) S (Function.update z j t)) atTop
      (𝓝 (∑ p ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ p * (2 : ℝ) ^ (n + 1 - p) *
          (blockFun ((n - p) + 1) n S' z' + blockFun (n - p) n S' z'))) :=
    tendsto_finsetSum _ fun p _ =>
      tendsto_const_nhds.mul (tendsto_blockFun_atTop_aux (n - p) j hS z)
  have hlim_eq : (∑ p ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ p * (2 : ℝ) ^ (n + 1 - p) *
        (blockFun ((n - p) + 1) n S' z' + blockFun (n - p) n S' z')) +
      (-1 : ℝ) ^ (n + 1) = clusterPoly n S' z' := by
    have hdistrib : (∑ p ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ p * (2 : ℝ) ^ (n + 1 - p) *
          (blockFun ((n - p) + 1) n S' z' + blockFun (n - p) n S' z')) =
        (∑ p ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ p * (2 : ℝ) ^ (n + 1 - p) * blockFun ((n - p) + 1) n S' z') +
        (∑ p ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ p * (2 : ℝ) ^ (n + 1 - p) * blockFun (n - p) n S' z') := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have hshift : (∑ p ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ p * (2 : ℝ) ^ (n + 1 - p) * blockFun ((n - p) + 1) n S' z') =
        ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (n - k) * blockFun (n - k) n S' z' := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, one_mul,
        blockFun_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have h1 : n + 1 - (k + 1) = n - k := by omega
      have h2 : n - (k + 1) + 1 = n - k := by omega
      rw [h1, h2]
    have hterm1 : (∑ p ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ p * (2 : ℝ) ^ (n + 1 - p) * blockFun ((n - p) + 1) n S' z') +
        (-1 : ℝ) ^ (n + 1) = - clusterPoly n S' z' := by
      rw [hshift, clusterPoly_def, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, blockFun_zero]
      rw [neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]
        ring
      · rw [pow_succ]
        ring
    have hterm2 : (∑ p ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ p * (2 : ℝ) ^ (n + 1 - p) * blockFun (n - p) n S' z') =
        2 * clusterPoly n S' z' := by
      rw [clusterPoly_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hsub : n + 1 - p = (n - p) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hdistrib]
    linear_combination hterm1 + hterm2
  simpa [hlim_eq] using hsum.add (tendsto_const_nhds (x := (-1 : ℝ) ^ (n + 1)))

end Papers.arxiv_2104_05073
