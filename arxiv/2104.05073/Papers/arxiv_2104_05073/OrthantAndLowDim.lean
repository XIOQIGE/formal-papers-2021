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

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2104_05073.ClusterFunctions
public import TauCeti.Analysis.SpecialFunctions.OwensT

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.OwensT

/-!
# All-Ones Orthant Continuity and Low-Dimensional Gaussian Identities

This module formalizes centered multivariate Gaussian orthant evaluations at the all-ones
covariance matrix `Matrix.allOnesMatrix`, continuity of orthant probabilities and cluster
polynomials under convergence to the all-ones matrix at the origin, and explicit bivariate and
trivariate Gaussian cumulative distribution function formulas in terms of `arcsin`, `erf`, and
Owen's `T` function (reusing `Matrix.equicorr` for the `2 × 2` correlation matrix), all proved under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2104_05073.corrMat3` — the `3 × 3` symmetric correlation matrix with entries
  `ρ₁₂`, `ρ₁₃`, `ρ₂₃`.

## Main results

* `Papers.arxiv_2104_05073.allOnesMatrix_posSemidef`,
  `Papers.arxiv_2104_05073.gaussianCDF_allOnes_zero`,
  `Papers.arxiv_2104_05073.blockFun_allOnes_zero`, and
  `Papers.arxiv_2104_05073.clusterPoly_allOnes_zero` — positive semidefiniteness and exact
  values of the Gaussian CDF, block functions, and cluster polynomials at
  `Matrix.allOnesMatrix (Fin n) (Fin n)` and the origin.
* `Papers.arxiv_2104_05073.tendsto_gaussianCDF_allOnes_zero` and
  `Papers.arxiv_2104_05073.tendsto_clusterPoly_allOnes_zero` — continuity of orthant
  probabilities and cluster polynomials along positive-semidefinite families converging to
  `Matrix.allOnesMatrix (Fin n) (Fin n)` with arguments tending to `0`.
* `Papers.arxiv_2104_05073.equicorr_fin2_posSemidef`,
  `Papers.arxiv_2104_05073.gaussianCDF_equicorr_right_zero`,
  `Papers.arxiv_2104_05073.gaussianCDF_equicorr_left_zero`, and
  `Papers.arxiv_2104_05073.gaussianCDF_equicorr_zero` — positive semidefiniteness for `|ρ| ≤ 1`
  and bivariate normal orthant identities via `erf`, `owensT`, and `arcsin`.
* `Papers.arxiv_2104_05073.gaussianCDF_corrMat3_zero`,
  `Papers.arxiv_2104_05073.integral_Ioi_exp_neg_sq_mul_erf_sq`, and
  `Papers.arxiv_2104_05073.gaussianCDF_corrMat3_symm_mid` — trivariate normal orthant
  probabilities and the improper Gaussian error-function square integral.

## Source correspondence

Formalizes the orthant limits and bivariate/trivariate Gaussian CDF evaluations of Alessio
Squarcini, *Multipoint correlation functions at phase separation. Exact results from field theory*,
arXiv:2104.05073v1 (Sec. 2.5 and Appendix B.1).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Real
open scoped Matrix Topology NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_05073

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

private theorem gaussianReal_zero_one_singleton_zero :
    (gaussianReal (0 : ℝ) 1) {0} = 0 :=
  @measure_singleton _ _ (gaussianReal (0 : ℝ) 1) (nullSingletonClass_gaussianReal one_ne_zero) 0

/-! ### All-Ones Matrix, Orthant Probabilities, and Covariance Continuity -/

/-- The `n × n` real all-ones matrix is positive semidefinite. -/
theorem allOnesMatrix_posSemidef (n : ℕ) :
    (Matrix.allOnesMatrix (Fin n) (Fin n) : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
  let A : Matrix (Fin 1) (Fin n) ℝ := Matrix.of (fun _ _ => 1)
  have hA : Aᴴ * A = Matrix.allOnesMatrix (Fin n) (Fin n) := by
    ext i j
    simp [A, Matrix.allOnesMatrix_apply, Matrix.mul_apply]
  rw [← hA]
  exact Matrix.posSemidef_conjTranspose_mul_self A

private theorem ae_eq_coord_zero_allOnes {n : ℕ} (hn : 0 < n) :
    ∀ᵐ u : EuclideanSpace ℝ (Fin n)
      ∂(ProbabilityTheory.multivariateGaussian 0
        (Matrix.allOnesMatrix (Fin n) (Fin n) : Matrix (Fin n) (Fin n) ℝ)),
      ∀ i : Fin n, u i = u ⟨0, hn⟩ := by
  let μ := ProbabilityTheory.multivariateGaussian 0
    (Matrix.allOnesMatrix (Fin n) (Fin n) : Matrix (Fin n) (Fin n) ℝ)
  let j₀ : Fin n := ⟨0, hn⟩
  have hsingle : ∀ i : Fin n, ∀ᵐ u ∂μ, u i = u j₀ := fun i => by
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
      EuclideanSpace.proj i - EuclideanSpace.proj j₀
    have hmean : μ[L] = 0 := by
      rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian,
        map_zero]
    have hvar : Var[L; μ] = 0 := by
      have hLfun : (L : EuclideanSpace ℝ (Fin n) → ℝ) =
          (fun u => u i) - (fun u => u j₀) := by
        ext u
        simp [L]
      have hi_mem : MemLp (fun u : EuclideanSpace ℝ (Fin n) => u i) 2 μ := by
        simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
          (IsGaussian.memLp_two_id (μ := μ))
      have hj_mem : MemLp (fun u : EuclideanSpace ℝ (Fin n) => u j₀) 2 μ := by
        simpa using (EuclideanSpace.proj (𝕜 := ℝ) j₀).comp_memLp'
          (IsGaussian.memLp_two_id (μ := μ))
      rw [hLfun, variance_sub hi_mem hj_mem,
        variance_eval_multivariateGaussian (allOnesMatrix_posSemidef n) i,
        variance_eval_multivariateGaussian (allOnesMatrix_posSemidef n) j₀,
        covariance_eval_multivariateGaussian (allOnesMatrix_posSemidef n) i j₀]
      simp [Matrix.allOnesMatrix_apply]
      norm_num
    have hmap : μ.map L = Measure.dirac 0 := by
      rw [IsGaussian.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_zero, gaussianReal_zero_var]
    have hnull : μ {u | L u ≠ 0} = 0 := by
      have hpre : {u : EuclideanSpace ℝ (Fin n) | L u ≠ 0} = L ⁻¹' ({0}ᶜ) := rfl
      rw [hpre, ← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0).compl,
        hmap, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
      simp
    filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, L, sub_apply,
      sub_eq_zero] at hu
    exact hu
  exact ae_all_iff.mpr hsingle

/-- For `0 < n`, the centered multivariate Gaussian cumulative distribution function at the
all-ones matrix evaluated at the origin equals `1 / 2`. -/
theorem gaussianCDF_allOnes_zero {n : ℕ} (hn : 0 < n) :
    gaussianCDF (Matrix.allOnesMatrix (Fin n) (Fin n) : Matrix (Fin n) (Fin n) ℝ) 0 = 1 / 2 := by
  let μ := ProbabilityTheory.multivariateGaussian 0
    (Matrix.allOnesMatrix (Fin n) (Fin n) : Matrix (Fin n) (Fin n) ℝ)
  let j₀ : Fin n := ⟨0, hn⟩
  have hae : (gaussianOrthantSet (0 : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[μ]
      {u | u j₀ ≤ 0} := by
    filter_upwards [ae_eq_coord_zero_allOnes hn] with u hu
    exact ⟨fun h => h j₀, fun h i => (hu i).symm ▸ h⟩
  have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin n) => u j₀) μ
      (gaussianReal 0 1) := by
    have h := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin n))) (allOnesMatrix_posSemidef n) (i := j₀)
    have h1 : (Matrix.allOnesMatrix (Fin n) (Fin n) j₀ j₀ : ℝ).toNNReal = 1 := by
      simp [Matrix.allOnesMatrix_apply]
    rwa [h1] at h
  rw [gaussianCDF_def, measure_congr hae,
    show {u : EuclideanSpace ℝ (Fin n) | u j₀ ≤ 0} =
      (fun u : EuclideanSpace ℝ (Fin n) => u j₀) ⁻¹' Set.Iic 0 from rfl,
    hmp.measure_preimage measurableSet_Iic.nullMeasurableSet,
    ← measureReal_def, ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_zero_one 0,
    zero_div, TauCeti.Real.erf_zero, add_zero]

/-- For `1 ≤ p`,
`blockFun p n (Matrix.allOnesMatrix (Fin n) (Fin n)) 0 = (Nat.choose n p : ℝ) / 2`. -/
theorem blockFun_allOnes_zero {p n : ℕ} (hp : 1 ≤ p) :
    blockFun p n (Matrix.allOnesMatrix (Fin n) (Fin n) : Matrix (Fin n) (Fin n) ℝ) 0 =
      (Nat.choose n p : ℝ) / 2 := by
  rw [blockFun_def]
  have hterm : ∀ K ∈ (Finset.univ : Finset (Fin n)).powersetCard p,
      gaussianCDFSubset (Matrix.allOnesMatrix (Fin n) (Fin n) : Matrix (Fin n) (Fin n) ℝ) 0 K =
        1 / 2 := fun K hK => by
    have hKpos : 0 < K.card := by
      rw [(Finset.mem_powersetCard.mp hK).2]
      exact hp
    rw [gaussianCDFSubset_def]
    have hsub : (Matrix.allOnesMatrix (Fin n) (Fin n) : Matrix (Fin n) (Fin n) ℝ).submatrix
        (subsetEmbed K) (subsetEmbed K) = Matrix.allOnesMatrix (Fin K.card) (Fin K.card) := by
      ext i j
      simp [Matrix.allOnesMatrix_apply]
    have hz : (0 : Fin n → ℝ) ∘ subsetEmbed K = 0 := rfl
    rw [hsub, hz]
    exact gaussianCDF_allOnes_zero hKpos
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For `p = 0`, `blockFun 0 n (Matrix.allOnesMatrix (Fin n) (Fin n)) 0 = 1`. -/
theorem blockFun_zero_allOnes_zero (n : ℕ) :
    blockFun 0 n (Matrix.allOnesMatrix (Fin n) (Fin n) : Matrix (Fin n) (Fin n) ℝ) 0 = 1 :=
  blockFun_zero n (Matrix.allOnesMatrix (Fin n) (Fin n) : Matrix (Fin n) (Fin n) ℝ) 0

/-- At the all-ones matrix and the origin, `clusterPoly n` equals `(1 + (-1 : ℝ) ^ n) / 2`. -/
theorem clusterPoly_allOnes_zero (n : ℕ) :
    clusterPoly n (Matrix.allOnesMatrix (Fin n) (Fin n) : Matrix (Fin n) (Fin n) ℝ) 0 =
      (1 + (-1 : ℝ) ^ n) / 2 := by
  rw [clusterPoly_def, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, blockFun_zero]
  have hterm : ∀ p ∈ Finset.range n,
      (-1 : ℝ) ^ p * (2 : ℝ) ^ (n - p) *
          blockFun (n - p) n (Matrix.allOnesMatrix (Fin n) (Fin n) : Matrix (Fin n) (Fin n) ℝ) 0 =
        (1 / 2 : ℝ) * ((Nat.choose n p : ℝ) * (-1 : ℝ) ^ p * (2 : ℝ) ^ (n - p)) :=
    fun p hp => by
      have hplt : p < n := Finset.mem_range.mp hp
      have h1 : 1 ≤ n - p := by omega
      rw [blockFun_allOnes_zero h1, Nat.choose_symm hplt.le]
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbinom := add_pow (-1 : ℝ) (2 : ℝ) n
  have hone : (-1 : ℝ) + 2 = 1 := by norm_num
  rw [hone, one_pow, Finset.sum_range_succ] at hbinom
  simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, pow_zero, mul_one] at hbinom
  have hsum :
      (∑ p ∈ Finset.range n, (Nat.choose n p : ℝ) * (-1 : ℝ) ^ p * (2 : ℝ) ^ (n - p)) =
      1 - (-1 : ℝ) ^ n := by
    have hbinom' : (∑ m ∈ Finset.range n,
        (-1 : ℝ) ^ m * (2 : ℝ) ^ (n - m) * (Nat.choose n m : ℝ)) + (-1 : ℝ) ^ n = 1 :=
      hbinom.symm
    have hcomm :
        (∑ p ∈ Finset.range n, (Nat.choose n p : ℝ) * (-1 : ℝ) ^ p * (2 : ℝ) ^ (n - p)) =
        ∑ m ∈ Finset.range n, (-1 : ℝ) ^ m * (2 : ℝ) ^ (n - m) * (Nat.choose n m : ℝ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    linarith
  rw [hsum]
  ring

/-- Continuity of orthant probabilities: if `0 < n`, `S R` is eventually positive semidefinite and
converges to `Matrix.allOnesMatrix (Fin n) (Fin n)`, and `z R` converges to `0`, then
`gaussianCDF (S R) (z R)` converges to `1 / 2`. -/
theorem tendsto_gaussianCDF_allOnes_zero {n : ℕ} (hn : 0 < n)
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} {z : ℝ → Fin n → ℝ}
    (hS_psd : ∀ᶠ R in atTop, (S R).PosSemidef)
    (hS_lim : Tendsto S atTop (𝓝 (Matrix.allOnesMatrix (Fin n) (Fin n))))
    (hz_lim : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun R => gaussianCDF (S R) (z R)) atTop (𝓝 (1 / 2)) := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.allOnesMatrix (Fin n) (Fin n)
  have hwithin :
      Tendsto S atTop (𝓝[{A : Matrix (Fin n) (Fin n) ℝ | 0 ≤ A}] J) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within S hS_lim
      (hS_psd.mono fun _ hR => hR.nonneg)
  have hsqrt : Tendsto (fun R => CFC.sqrt (S R)) atTop (𝓝 (CFC.sqrt J)) :=
    (CFC.continuousOn_sqrt.continuousWithinAt (allOnesMatrix_posSemidef n).nonneg).tendsto.comp
      hwithin
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let T : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun A x => Matrix.toEuclideanCLM (𝕜 := ℝ) A x
  have hT_lim : ∀ x : EuclideanSpace ℝ (Fin n),
      Tendsto (fun R => T (CFC.sqrt (S R)) x) atTop (𝓝 (T (CFC.sqrt J) x)) :=
    fun x =>
      (Matrix.continuous_uncurry_toEuclideanCLM.comp
        (continuous_id.prodMk continuous_const)).tendsto _ |>.comp hsqrt
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun R x =>
    (gaussianOrthantSet (z R)).indicator (fun _ => (1 : ℝ)) (T (CFC.sqrt (S R)) x)
  let F₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
    (gaussianOrthantSet (0 : Fin n → ℝ)).indicator (fun _ => (1 : ℝ)) (T (CFC.sqrt J) x)
  have hF_eq : ∀ R, gaussianCDF (S R) (z R) = ∫ x, F R x ∂γ := fun R => by
    rw [gaussianCDF_def,
      TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt (S R),
      Measure.map_apply
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S R))).continuous.measurable
        (measurableSet_gaussianOrthantSet (z R)),
      ← measureReal_def,
      ← integral_indicator_one ((measurableSet_gaussianOrthantSet (z R)).preimage
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S R))).continuous.measurable)]
    rfl
  have hF₀_eq : (1 / 2 : ℝ) = ∫ x, F₀ x ∂γ := by
    rw [← gaussianCDF_allOnes_zero hn, gaussianCDF_def,
      TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt J,
      Measure.map_apply
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt J)).continuous.measurable
        (measurableSet_gaussianOrthantSet (0 : Fin n → ℝ)),
      ← measureReal_def,
      ← integral_indicator_one ((measurableSet_gaussianOrthantSet (0 : Fin n → ℝ)).preimage
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt J)).continuous.measurable)]
    rfl
  let j₀ : Fin n := ⟨0, hn⟩
  have hmap_allOnes : γ.map (T (CFC.sqrt J)) = ProbabilityTheory.multivariateGaussian 0 J :=
    (TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt J).symm
  have hae_coord : ∀ᵐ x ∂γ, ∀ i : Fin n, T (CFC.sqrt J) x i = T (CFC.sqrt J) x j₀ := by
    have h1 := ae_eq_coord_zero_allOnes hn
    rw [← hmap_allOnes] at h1
    exact ae_of_ae_map
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt J)).continuous.aemeasurable h1
  have hae_ne : ∀ᵐ x ∂γ, T (CFC.sqrt J) x j₀ ≠ 0 := by
    have hmp : MeasurePreserving
        (fun u : EuclideanSpace ℝ (Fin n) => u j₀)
        (ProbabilityTheory.multivariateGaussian 0 J) (gaussianReal 0 1) := by
      have h := measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin n))) (allOnesMatrix_posSemidef n) (i := j₀)
      simpa [J, Matrix.allOnesMatrix_apply] using h
    have hnull1 : (ProbabilityTheory.multivariateGaussian 0 J)
        {u : EuclideanSpace ℝ (Fin n) | u j₀ = 0} = 0 := by
      rw [show {u : EuclideanSpace ℝ (Fin n) | u j₀ = 0} =
        (fun u : EuclideanSpace ℝ (Fin n) => u j₀) ⁻¹' {0} from rfl,
        hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet,
        gaussianReal_zero_one_singleton_zero]
    have hT_meas : Measurable (T (CFC.sqrt J)) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt J)).continuous.measurable
    have hset_meas : MeasurableSet {u : EuclideanSpace ℝ (Fin n) | u j₀ = 0} :=
      (measurableSet_singleton 0).preimage (EuclideanSpace.proj (𝕜 := ℝ) j₀).continuous.measurable
    rw [← hmap_allOnes, Measure.map_apply hT_meas hset_meas] at hnull1
    exact compl_mem_ae_iff.mpr hnull1
  have hae_lim : ∀ᵐ x ∂γ, Tendsto (fun R => F R x) atTop (𝓝 (F₀ x)) := by
    filter_upwards [hae_coord, hae_ne] with x hx_coord hx_ne
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · have hF₀_1 : F₀ x = 1 := by
        simp only [F₀]
        exact Set.indicator_of_mem (fun i => (hx_coord i).symm ▸ hx_neg.le) _
      have hev : ∀ᶠ R in atTop, F R x = 1 := by
        have hi_ev : ∀ i : Fin n, ∀ᶠ R in atTop, T (CFC.sqrt (S R)) x i ≤ z R i := fun i => by
          have hsub_lim : Tendsto (fun R => T (CFC.sqrt (S R)) x i - z R i) atTop
              (𝓝 (T (CFC.sqrt J) x i - 0)) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _ |>.comp (hT_lim x)).sub
              ((continuous_apply i).tendsto _ |>.comp hz_lim)
          rw [sub_zero, hx_coord i] at hsub_lim
          filter_upwards [hsub_lim.eventually (gt_mem_nhds hx_neg)] with R hR
          linarith
        filter_upwards [eventually_all.mpr hi_ev] with R hR
        exact Set.indicator_of_mem hR _
      rw [hF₀_1]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    · have hF₀_0 : F₀ x = 0 := by
        simp only [F₀]
        exact Set.indicator_of_notMem
          (fun h => hx_pos.not_ge ((mem_gaussianOrthantSet _ _).mp h j₀)) _
      have hev : ∀ᶠ R in atTop, F R x = 0 := by
        have hsub_lim : Tendsto (fun R => T (CFC.sqrt (S R)) x j₀ - z R j₀) atTop
            (𝓝 (T (CFC.sqrt J) x j₀ - 0)) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) j₀).continuous.tendsto _ |>.comp (hT_lim x)).sub
            ((continuous_apply j₀).tendsto _ |>.comp hz_lim)
        rw [sub_zero] at hsub_lim
        filter_upwards [hsub_lim.eventually (lt_mem_nhds hx_pos)] with R hR
        exact Set.indicator_of_notMem
          (fun h => by linarith [(mem_gaussianOrthantSet _ _).mp h j₀]) _
      rw [hF₀_0]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  simp_rw [hF_eq]
  rw [hF₀_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun R =>
      ((measurable_const.indicator ((measurableSet_gaussianOrthantSet (z R)).preimage
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (CFC.sqrt (S R))).continuous.measurable))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun R => ae_of_all _ fun x => ?_)
    (integrable_const (1 : ℝ)) hae_lim
  by_cases hx : T (CFC.sqrt (S R)) x ∈ gaussianOrthantSet (z R)
  · simp [F, hx]
  · simp [F, hx]

/-- Continuity of cluster polynomials at the all-ones limit: if `S R` is eventually positive
semidefinite and converges to `Matrix.allOnesMatrix (Fin n) (Fin n)`, and `z R` converges to
`0`, then `clusterPoly n (S R) (z R)` converges to `(1 + (-1 : ℝ) ^ n) / 2`. -/
theorem tendsto_clusterPoly_allOnes_zero {n : ℕ}
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} {z : ℝ → Fin n → ℝ}
    (hS_psd : ∀ᶠ R in atTop, (S R).PosSemidef)
    (hS_lim : Tendsto S atTop (𝓝 (Matrix.allOnesMatrix (Fin n) (Fin n))))
    (hz_lim : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun R => clusterPoly n (S R) (z R)) atTop (𝓝 ((1 + (-1 : ℝ) ^ n) / 2)) := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.allOnesMatrix (Fin n) (Fin n)
  have hsub_lim : ∀ K : Finset (Fin n),
      Tendsto (fun R => gaussianCDFSubset (S R) (z R) K) atTop
        (𝓝 (gaussianCDFSubset J 0 K)) := fun K => by
    by_cases hK : K = ∅
    · subst hK
      simp only [gaussianCDFSubset_empty]
      exact tendsto_const_nhds
    · have hKpos : 0 < K.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hK)
      have hS_sub_psd :
          ∀ᶠ R in atTop, ((S R).submatrix (subsetEmbed K) (subsetEmbed K)).PosSemidef :=
        hS_psd.mono fun _ hR => hR.submatrix (subsetEmbed K)
      have hS_sub_allOnes :
          J.submatrix (subsetEmbed K) (subsetEmbed K) =
            (Matrix.allOnesMatrix (Fin K.card) (Fin K.card) :
              Matrix (Fin K.card) (Fin K.card) ℝ) := by
        ext i j
        simp [J, Matrix.allOnesMatrix_apply]
      have hS_sub_lim :
          Tendsto (fun R => (S R).submatrix (subsetEmbed K) (subsetEmbed K)) atTop
            (𝓝 (Matrix.allOnesMatrix (Fin K.card) (Fin K.card))) := by
        rw [← hS_sub_allOnes]
        refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
        exact ((continuous_apply (subsetEmbed K j)).comp
          (continuous_apply (subsetEmbed K i))).tendsto _ |>.comp hS_lim
      have hz_sub_lim : Tendsto (fun R => z R ∘ subsetEmbed K) atTop (𝓝 0) := by
        refine tendsto_pi_nhds.mpr fun i => ?_
        simpa [Function.comp_def] using
          ((continuous_apply (subsetEmbed K i)).tendsto 0).comp hz_lim
      have hcdf_lim := tendsto_gaussianCDF_allOnes_zero hKpos hS_sub_psd hS_sub_lim hz_sub_lim
      have hval : gaussianCDFSubset J 0 K = 1 / 2 := by
        rw [gaussianCDFSubset_def, hS_sub_allOnes]
        exact gaussianCDF_allOnes_zero hKpos
      rw [hval]
      simpa only [gaussianCDFSubset_def] using hcdf_lim
  have hblock_lim : ∀ p : ℕ,
      Tendsto (fun R => blockFun p n (S R) (z R)) atTop (𝓝 (blockFun p n J 0)) :=
    fun p => by
      simp_rw [blockFun_def]
      exact tendsto_finsetSum _ fun K _ => hsub_lim K
  rw [← clusterPoly_allOnes_zero n]
  simp_rw [clusterPoly_def]
  exact tendsto_finsetSum _ fun p _ => tendsto_const_nhds.mul (hblock_lim (n - p))

/-! ### Bivariate and Trivariate Correlation Matrices and Owen's T Identities -/

private theorem equicorr_fin2_quadForm (ρ : ℝ) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (Matrix.equicorr (Fin 2) ρ) *ᵥ x =
      (x 0 + ρ * x 1) ^ 2 + (1 - ρ ^ 2) * x 1 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.equicorr_apply, star_trivial]
  norm_num
  ring

/-- `Matrix.equicorr (Fin 2) ρ` is positive semidefinite whenever `|ρ| ≤ 1`. -/
theorem equicorr_fin2_posSemidef {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (Matrix.equicorr (Fin 2) ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_equicorr (Fin 2) ρ)
    fun x => ?_
  rw [equicorr_fin2_quadForm]
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  positivity

private theorem integral_gaussianReal_zero_one_eq {f : ℝ → ℝ} :
    ∫ x, f x ∂(gaussianReal 0 1) =
      ∫ x, ProbabilityTheory.gaussianPDFReal 0 1 x * f x ∂volume := by
  simpa [smul_eq_mul] using
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul (μ := (0 : ℝ)) (v := 1)
      one_ne_zero (f := f)

/-- Bivariate normal orthant probability `Φ_2(√2 * η, 0 ∣ ρ)` in terms of `erf` and `owensT`. -/
theorem gaussianCDF_equicorr_right_zero {ρ : ℝ} (hρ : |ρ| < 1) (η : ℝ) :
    gaussianCDF (Matrix.equicorr (Fin 2) ρ) ![√2 * η, 0] =
      1 / 4 + 1 / 4 * TauCeti.Real.erf η +
        Real.owensT (√2 * η) (ρ / √(1 - ρ ^ 2)) := by
  let s : ℝ := √(1 - ρ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith [sq_abs ρ, abs_nonneg ρ])
  have hs_sq : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [sq_abs ρ, abs_nonneg ρ])
  let r : ℝ := ρ / s
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![1, 0], ![ρ, s] ]
  have hL : L * L.transpose = Matrix.equicorr (Fin 2) ρ := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [L, Matrix.equicorr_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [L, Matrix.equicorr_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [L, Matrix.equicorr_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.equicorr_apply,
        Matrix.transpose_apply, Matrix.transpose_apply]
      simp only [↓reduceIte]
      change ρ * ρ + s * s = 1
      linarith [hs_sq, show ρ * ρ = ρ ^ 2 from (sq ρ).symm,
        show s * s = s ^ 2 from (sq s).symm]
  let ν := gaussianReal (0 : ℝ) 1
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p => L.toEuclideanLin (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))
  have hφ_meas : Measurable φ := by fun_prop
  have hmap_pi : (Measure.pi fun _ : Fin 2 => ν).map
      (fun x => L.toEuclideanLin (WithLp.toLp 2 x)) =
      ProbabilityTheory.multivariateGaussian 0 (Matrix.equicorr (Fin 2) ρ) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one L 0
    simp only [map_zero, Matrix.mul_one, add_zero, hL] at haff
    rw [← haff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hmp : MeasurePreserving MeasurableEquiv.finTwoArrow.symm (ν.prod ν)
      (Measure.pi fun _ : Fin 2 => ν) :=
    (measurePreserving_finTwoArrow ν).symm
  have hmap_prod :
      (ν.prod ν).map φ = ProbabilityTheory.multivariateGaussian 0 (Matrix.equicorr (Fin 2) ρ) := by
    rw [← hmap_pi, ← hmp.map_eq, Measure.map_map (by fun_prop) hmp.measurable]
    rfl
  have hφ_coords : ∀ p : ℝ × ℝ, φ p 0 = p.1 ∧ φ p 1 = ρ * p.1 + s * p.2 := fun p => by
    have happly : (φ p).ofLp = Matrix.mulVec L (MeasurableEquiv.finTwoArrow.symm p) := by
      simp [φ, Matrix.toLin'_apply]
    change (φ p).ofLp 0 = p.1 ∧ (φ p).ofLp 1 = ρ * p.1 + s * p.2
    rw [happly]
    simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpre : φ ⁻¹' gaussianOrthantSet ![√2 * η, 0] =
      {p : ℝ × ℝ | p.1 ≤ √2 * η ∧ p.2 ≤ -r * p.1} := by
    ext p
    simp only [Set.mem_preimage, mem_gaussianOrthantSet, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_ofPred_eq,
      (hφ_coords p).1, (hφ_coords p).2]
    have hle_iff : ρ * p.1 + s * p.2 ≤ 0 ↔ p.2 ≤ -r * p.1 := by
      have h1 : ρ * p.1 + s * p.2 ≤ 0 ↔ p.2 ≤ -(ρ * p.1) / s := by
        rw [le_div_iff₀' hs_pos]
        constructor <;> intro h <;> linarith
      have h2 : -(ρ * p.1) / s = -r * p.1 := by
        simp only [r]
        ring
      rw [h1, h2]
    exact and_congr_right fun _ => hle_iff
  have hpre_meas : MeasurableSet (φ ⁻¹' gaussianOrthantSet ![√2 * η, 0]) :=
    (measurableSet_gaussianOrthantSet _).preimage hφ_meas
  rw [gaussianCDF_def, ← hmap_prod, Measure.map_apply hφ_meas (measurableSet_gaussianOrthantSet _),
    ← measureReal_def, ← integral_indicator_one hpre_meas]
  have hind_eq : ∀ p : ℝ × ℝ,
      (φ ⁻¹' gaussianOrthantSet ![√2 * η, 0]).indicator 1 p =
        (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) p.1 *
          (Set.Iic (-r * p.1)).indicator (fun _ => (1 : ℝ)) p.2 := fun p => by
    rw [hpre]
    simp only [neg_mul]
    by_cases h1 : p.1 ≤ √2 * η <;> by_cases h2 : p.2 ≤ -(r * p.1) <;> simp [h1, h2]
  simp_rw [hind_eq]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) p.1 *
        (Set.Iic (-r * p.1)).indicator (fun _ => (1 : ℝ)) p.2) (ν.prod ν) := by
    have hmeas : Measurable (fun p : ℝ × ℝ =>
        (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) p.1 *
          (Set.Iic (-r * p.1)).indicator (fun _ => (1 : ℝ)) p.2) := by
      have hset : {p : ℝ × ℝ | p.2 ≤ -r * p.1} =
          (fun p : ℝ × ℝ => p.2 + r * p.1) ⁻¹' Set.Iic 0 := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
        constructor <;> intro h <;> linarith
      have hm1 : Measurable (fun p : ℝ × ℝ =>
          (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) p.1) :=
        measurable_const.indicator (measurableSet_Iic.preimage measurable_fst)
      have hm2 : Measurable (fun p : ℝ × ℝ =>
          (Set.Iic (-r * p.1)).indicator (fun _ => (1 : ℝ)) p.2) := by
        have heq : (fun p : ℝ × ℝ =>
            (Set.Iic (-r * p.1)).indicator (fun _ => (1 : ℝ)) p.2) =
            {p : ℝ × ℝ | p.2 ≤ -r * p.1}.indicator (fun _ => (1 : ℝ)) := by
          ext p
          simp only [neg_mul]
          by_cases hp : p.2 ≤ -(r * p.1) <;> simp [hp]
        rw [heq, hset]
        exact measurable_const.indicator
          (measurableSet_Iic.preimage (measurable_snd.add (measurable_const.mul measurable_fst)))
      exact hm1.mul hm2
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    simp only [neg_mul]
    by_cases h1 : p.1 ≤ √2 * η <;> by_cases h2 : p.2 ≤ -(r * p.1) <;> simp [h1, h2]
  rw [integral_prod _ hint_prod]
  have hinner : ∀ x₀ : ℝ,
      (∫ x₁, (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) x₀ *
        (Set.Iic (-r * x₀)).indicator (fun _ => (1 : ℝ)) x₁ ∂ν) =
      (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) x₀ * cdf ν (-r * x₀) := fun x₀ => by
    rw [integral_const_mul,
      show (fun x₁ => (Set.Iic (-r * x₀)).indicator (fun _ => (1 : ℝ)) x₁) =
        (Set.Iic (-r * x₀)).indicator 1 from rfl,
      integral_indicator_one measurableSet_Iic, ← cdf_eq_real]
  simp_rw [hinner]
  rw [integral_gaussianReal_zero_one_eq]
  have houter : (∫ x₀, ProbabilityTheory.gaussianPDFReal 0 1 x₀ *
      ((Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) x₀ * cdf ν (-r * x₀)) ∂volume) =
      (1 / 2 : ℝ) * ∫ x₀ in Set.Iic (√2 * η),
        2 * ProbabilityTheory.gaussianPDFReal 0 1 x₀ * cdf (gaussianReal 0 1) ((-r) * x₀) := by
    have hfun : (fun x₀ => ProbabilityTheory.gaussianPDFReal 0 1 x₀ *
        ((Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) x₀ * cdf ν (-r * x₀))) =
        (Set.Iic (√2 * η)).indicator (fun x₀ => (1 / 2 : ℝ) *
          (2 * ProbabilityTheory.gaussianPDFReal 0 1 x₀ *
            cdf (gaussianReal 0 1) ((-r) * x₀))) := by
      ext x₀
      by_cases hx : x₀ ≤ √2 * η
      · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hx), ν]
        ring
      · simp [hx]
    rw [hfun, integral_indicator measurableSet_Iic, integral_const_mul]
  rw [houter, TauCeti.Probability.integral_Iic_two_mul_gaussianPDFReal_mul_cdf_gaussianReal
    (-r) (√2 * η), TauCeti.Probability.cdf_gaussianReal_zero_one (√2 * η),
    Real.owensT_neg_right]
  have hdiv : √2 * η / √2 = η := by
    have h2 : √2 ≠ 0 := by positivity
    field_simp
  rw [hdiv]
  simp only [r, s]
  ring

/-- Bivariate normal orthant probability `Φ_2(0, √2 * η ∣ ρ)` in terms of `erf` and `owensT`. -/
theorem gaussianCDF_equicorr_left_zero {ρ : ℝ} (hρ : |ρ| < 1) (η : ℝ) :
    gaussianCDF (Matrix.equicorr (Fin 2) ρ) ![0, √2 * η] =
      1 / 4 + 1 / 4 * TauCeti.Real.erf η +
        Real.owensT (√2 * η) (ρ / √(1 - ρ ^ 2)) := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hsub : (Matrix.equicorr (Fin 2) ρ).submatrix σ σ = Matrix.equicorr (Fin 2) ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σ, Matrix.equicorr_apply]
  have hz : (![0, √2 * η] : Fin 2 → ℝ) ∘ σ = ![√2 * η, 0] := by
    ext i
    fin_cases i <;> simp [σ]
  have heq := gaussianCDF_equiv σ (Matrix.equicorr (Fin 2) ρ) ![0, √2 * η]
  rw [hsub, hz] at heq
  rw [← heq]
  exact gaussianCDF_equicorr_right_zero hρ η

/-- Bivariate normal orthant probability at the origin: `Φ_2(0, 0 ∣ ρ) = 1 / 4 + arcsin ρ / (2π)`.
-/
theorem gaussianCDF_equicorr_zero {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    gaussianCDF (Matrix.equicorr (Fin 2) ρ) 0 = 1 / 4 + Real.arcsin ρ / (2 * Real.pi) := by
  rcases eq_or_lt_of_le hρ with habs | hlt
  · rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp habs with rfl | rfl
    · have hmat : Matrix.equicorr (Fin 2) 1 =
          (Matrix.allOnesMatrix (Fin 2) (Fin 2) : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.equicorr_apply, Matrix.allOnesMatrix_apply]
      rw [hmat, gaussianCDF_allOnes_zero (by norm_num), Real.arcsin_one]
      field_simp
      norm_num
    · let μ := ProbabilityTheory.multivariateGaussian 0 (Matrix.equicorr (Fin 2) (-1))
      have hpsd : (Matrix.equicorr (Fin 2) (-1)).PosSemidef :=
        equicorr_fin2_posSemidef (by norm_num)
      let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
        EuclideanSpace.proj 0 + EuclideanSpace.proj 1
      have hmean : μ[L] = 0 := by
        rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian,
          map_zero]
      have hvar : Var[L; μ] = 0 := by
        have hLfun : (L : EuclideanSpace ℝ (Fin 2) → ℝ) =
            (fun u => u 0) + (fun u => u 1) := by
          ext u
          simp [L]
        have h0_mem : MemLp (fun u : EuclideanSpace ℝ (Fin 2) => u 0) 2 μ := by
          simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp'
            (IsGaussian.memLp_two_id (μ := μ))
        have h1_mem : MemLp (fun u : EuclideanSpace ℝ (Fin 2) => u 1) 2 μ := by
          simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp'
            (IsGaussian.memLp_two_id (μ := μ))
        rw [hLfun, variance_add h0_mem h1_mem,
          variance_eval_multivariateGaussian hpsd 0,
          variance_eval_multivariateGaussian hpsd 1,
          covariance_eval_multivariateGaussian hpsd 0 1]
        simp [Matrix.equicorr_apply]
        norm_num
      have hmap : μ.map L = Measure.dirac 0 := by
        rw [IsGaussian.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_zero, gaussianReal_zero_var]
      have hnull_sum : μ {u | u 0 + u 1 ≠ 0} = 0 := by
        have hpre : {u : EuclideanSpace ℝ (Fin 2) | u 0 + u 1 ≠ 0} = L ⁻¹' ({0}ᶜ) := by
          ext u
          simp [L]
        rw [hpre, ← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0).compl,
          hmap, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
        simp
      have hmp0 : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin 2) => u 0) μ
          (gaussianReal 0 1) := by
        have h := measurePreserving_eval_multivariateGaussian
          (μ := (0 : EuclideanSpace ℝ (Fin 2))) hpsd (i := 0)
        have h1 : (Matrix.equicorr (Fin 2) (-1) 0 0).toNNReal = 1 := by
          simp [Matrix.equicorr_apply]
        rwa [h1] at h
      have hnull0 : μ {u | u 0 = 0} = 0 := by
        rw [show {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0} =
          (fun u : EuclideanSpace ℝ (Fin 2) => u 0) ⁻¹' {0} from rfl,
          hmp0.measure_preimage (measurableSet_singleton 0).nullMeasurableSet,
          gaussianReal_zero_one_singleton_zero]
      have hsub : gaussianOrthantSet (0 : Fin 2 → ℝ) ⊆
          {u | u 0 + u 1 ≠ 0} ∪ {u | u 0 = 0} := by
        intro u hu
        by_cases hsum : u 0 + u 1 = 0
        · refine Or.inr ?_
          have h0 : u 0 ≤ 0 := hu 0
          have h1 : u 1 ≤ 0 := hu 1
          change u 0 = 0
          linarith
        · exact Or.inl hsum
      have hmeas_zero : μ (gaussianOrthantSet (0 : Fin 2 → ℝ)) = 0 :=
        measure_mono_null hsub (measure_union_null hnull_sum hnull0)
      rw [gaussianCDF_def, hmeas_zero, ENNReal.toReal_zero, Real.arcsin_neg, Real.arcsin_one]
      field_simp
      ring
  · have h := gaussianCDF_equicorr_right_zero hlt 0
    have hvec : (![√2 * (0 : ℝ), 0] : Fin 2 → ℝ) = 0 := by
      ext i
      fin_cases i <;> simp
    rw [hvec, mul_zero, TauCeti.Real.erf_zero, mul_zero, add_zero, Real.owensT_zero_left] at h
    have harctan : Real.arctan (ρ / √(1 - ρ ^ 2)) = Real.arcsin ρ := by
      have htan : Real.tan (Real.arcsin ρ) = ρ / √(1 - ρ ^ 2) := by
        rw [Real.tan_eq_sin_div_cos, Real.sin_arcsin (by linarith [abs_lt.mp hlt])
          (by linarith [abs_lt.mp hlt]), Real.cos_arcsin]
      rw [← htan, Real.arctan_tan (Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hlt).1)
        (Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hlt).2)]
    rw [h, harctan]

/-- The `3 × 3` symmetric correlation matrix with correlations `ρ₁₂`, `ρ₁₃`, `ρ₂₃`. -/
def corrMat3 (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![1, ρ₁₂, ρ₁₃],
    ![ρ₁₂, 1, ρ₂₃],
    ![ρ₁₃, ρ₂₃, 1]
  ]

/-- Definitional equation for `corrMat3`. -/
theorem corrMat3_def (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    corrMat3 ρ₁₂ ρ₁₃ ρ₂₃ = Matrix.of ![
      ![1, ρ₁₂, ρ₁₃],
      ![ρ₁₂, 1, ρ₂₃],
      ![ρ₁₃, ρ₂₃, 1]
    ] :=
  rfl

private theorem corrMat3_isHermitian (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    (corrMat3 ρ₁₂ ρ₁₃ ρ₂₃).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corrMat3_def]

/-- A Markovian `3 × 3` correlation matrix (`ρ₁₃ = ρ₁₂ * ρ₂₃` with `|ρ₁₂| ≤ 1`, `|ρ₂₃| ≤ 1`) is
positive semidefinite. -/
theorem corrMat3_posSemidef_of_markov {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h₁₂ : |ρ₁₂| ≤ 1) (h₂₃ : |ρ₂₃| ≤ 1) (h₁₃ : ρ₁₃ = ρ₁₂ * ρ₂₃) :
    (corrMat3 ρ₁₂ ρ₁₃ ρ₂₃).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (corrMat3_isHermitian _ _ _) fun x => ?_
  have hquad : star x ⬝ᵥ (corrMat3 ρ₁₂ ρ₁₃ ρ₂₃) *ᵥ x =
      (x 0 + ρ₁₂ * x 1 + ρ₁₂ * ρ₂₃ * x 2) ^ 2 +
        (1 - ρ₁₂ ^ 2) * (x 1 + ρ₂₃ * x 2) ^ 2 + (1 - ρ₂₃ ^ 2) * x 2 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, corrMat3_def, h₁₃]
    ring
  rw [hquad]
  have h1 : 0 ≤ 1 - ρ₁₂ ^ 2 := by nlinarith [sq_abs ρ₁₂, abs_nonneg ρ₁₂]
  have h2 : 0 ≤ 1 - ρ₂₃ ^ 2 := by nlinarith [sq_abs ρ₂₃, abs_nonneg ρ₂₃]
  positivity

private theorem clusterPoly_three_zero_of_diag_one {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosSemidef) (hdiag : ∀ i : Fin 3, S i i = 1) :
    clusterPoly 3 S 0 = 0 := by
  let μ := ProbabilityTheory.multivariateGaussian 0 S
  have hneg_map : μ.map (fun u : EuclideanSpace ℝ (Fin 3) => -u) = μ := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 3)) hS 0 (-1)
    simpa [μ] using h
  have hnull : ∀ i : Fin 3, μ {u | u i = 0} = 0 := fun i => by
    have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin 3) => u i) μ
        (gaussianReal 0 1) := by
      have h := measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 3))) hS (i := i)
      simpa [hdiag i] using h
    rw [show {u : EuclideanSpace ℝ (Fin 3) | u i = 0} =
      (fun u : EuclideanSpace ℝ (Fin 3) => u i) ⁻¹' {0} from rfl,
      hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet,
      gaussianReal_zero_one_singleton_zero]
  have hae_ne : ∀ᵐ u ∂μ, ∀ i : Fin 3, u i ≠ 0 :=
    ae_all_iff.mpr fun i => compl_mem_ae_iff.mpr (hnull i)
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun u =>
    ∏ i : Fin 3, if u i ≤ 0 then (1 : ℝ) else -1
  have hodd : ∀ᵐ u ∂μ, g (-u) = -g u := by
    filter_upwards [hae_ne] with u hu
    have hfac : ∀ i : Fin 3,
        (if (-u) i ≤ 0 then (1 : ℝ) else -1) = -(if u i ≤ 0 then (1 : ℝ) else -1) :=
      fun i => by
        have hi : u i ≠ 0 := hu i
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · simp [hlt.le, hlt.not_ge]
        · simp [hgt.not_ge, hgt.le]
    simp only [g]
    rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_neg, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  have hint_neg : ∫ u, g (-u) ∂μ = ∫ u, g u ∂μ := by
    have h1 : ∫ u, g (-u) ∂μ = ∫ v, g v ∂(μ.map (fun u : EuclideanSpace ℝ (Fin 3) => -u)) := by
      refine (integral_map (by fun_prop) ?_).symm
      have hgmeas : Measurable g := Finset.measurable_prod Finset.univ fun i _ =>
        Measurable.ite
          (measurableSet_Iic.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)
          measurable_const measurable_const
      exact hgmeas.aestronglyMeasurable
    rwa [hneg_map] at h1
  have hint_eq : ∫ u, g u ∂μ = 0 := by
    have h2 : ∫ u, g (-u) ∂μ = - ∫ u, g u ∂μ := by
      rw [integral_congr_ae hodd, integral_neg]
    linarith
  simpa [g] using (clusterPoly_eq_integral_sign hS 0).trans hint_eq

/-- Trivariate normal orthant probability at the origin:
`Φ_3(0, 0, 0 ∣ S) = 1 / 8 + (arcsin ρ₁₂ + arcsin ρ₁₃ + arcsin ρ₂₃) / (4π)`. -/
theorem gaussianCDF_corrMat3_zero {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (hS : (corrMat3 ρ₁₂ ρ₁₃ ρ₂₃).PosSemidef) :
    gaussianCDF (corrMat3 ρ₁₂ ρ₁₃ ρ₂₃) 0 =
      1 / 8 + (Real.arcsin ρ₁₂ + Real.arcsin ρ₁₃ + Real.arcsin ρ₂₃) / (4 * Real.pi) := by
  let S := corrMat3 ρ₁₂ ρ₁₃ ρ₂₃
  have hdiag : ∀ i : Fin 3, S i i = 1 := fun i => by
    fin_cases i <;> simp [S, corrMat3_def]
  have hc3 : clusterPoly 3 S 0 = 0 := clusterPoly_three_zero_of_diag_one hS hdiag
  have hsub2 : ∀ (K : Finset (Fin 3)) (a b : Fin 3) (hab : a < b) (hK : K = {a, b}),
      gaussianCDFSubset S 0 K = 1 / 4 + Real.arcsin (S a b) / (2 * Real.pi) := by
    intro K a b hab hK
    subst hK
    have hcard : ({a, b} : Finset (Fin 3)).card = 2 := Finset.card_pair hab.ne
    let eCard : Fin ({a, b} : Finset (Fin 3)).card ≃ Fin 2 :=
      (Fin.castOrderIso hcard).toEquiv
    let f : Fin ({a, b} : Finset (Fin 3)).card → Fin 3 := fun k => ![a, b] (eCard k)
    have hf_mem : ∀ k, f k ∈ ({a, b} : Finset (Fin 3)) := fun k => by
      generalize hk : eCard k = m
      fin_cases m <;> simp [f, hk]
    have hf_mono : StrictMono f := by
      intro i j hij
      have hij' : eCard i < eCard j := (Fin.castOrderIso hcard).strictMono hij
      generalize hi : eCard i = m at hij'
      generalize hj : eCard j = l at hij'
      fin_cases m <;> fin_cases l <;> simp_all [f]
    have heq : ⇑(subsetEmbed ({a, b} : Finset (Fin 3))) = f := by
      rw [subsetEmbed_def]
      exact (Finset.orderEmbOfFin_unique rfl hf_mem hf_mono).symm
    have hmat : S.submatrix (subsetEmbed ({a, b} : Finset (Fin 3)))
        (subsetEmbed ({a, b} : Finset (Fin 3))) =
          (Matrix.equicorr (Fin 2) (S a b)).submatrix eCard eCard := by
      have hsym : S b a = S a b := by simpa using hS.isHermitian.apply a b
      ext i j
      simp only [Matrix.submatrix_apply, heq, f]
      generalize eCard i = m
      generalize eCard j = l
      fin_cases m <;> fin_cases l <;> simp [Matrix.equicorr_apply, hdiag, hsym]
    have hz : (0 : Fin 3 → ℝ) ∘ subsetEmbed ({a, b} : Finset (Fin 3)) = (0 : Fin 2 → ℝ) ∘ eCard :=
      rfl
    rw [gaussianCDFSubset_def, hmat, hz, gaussianCDF_equiv eCard]
    have hrho : |S a b| ≤ 1 := by
      simpa using hS.norm_le_one_of_apply_self_eq_one (hdiag a) (hdiag b)
    exact gaussianCDF_equicorr_zero hrho
  have hsub1 : ∀ a : Fin 3, gaussianCDFSubset S 0 {a} = 1 / 2 := fun a => by
    let e1 : Fin ({a} : Finset (Fin 3)).card ≃ Fin 1 :=
      (Fin.castOrderIso (Finset.card_singleton a)).toEquiv
    rw [gaussianCDFSubset_def, ← gaussianCDF_equiv e1.symm]
    have h00 : ((S.submatrix (subsetEmbed ({a} : Finset (Fin 3)))
        (subsetEmbed ({a} : Finset (Fin 3)))).submatrix e1.symm e1.symm) 0 0 = 1 := by
      simp [hdiag]
    rw [gaussianCDF_finOne _ h00]
    simp [TauCeti.Real.erf_zero]
  have h01 : gaussianCDFSubset S 0 {0, 1} = 1 / 4 + Real.arcsin ρ₁₂ / (2 * Real.pi) := by
    have h := hsub2 {0, 1} 0 1 (by decide) rfl
    simpa [S, corrMat3_def] using h
  have h02 : gaussianCDFSubset S 0 {0, 2} = 1 / 4 + Real.arcsin ρ₁₃ / (2 * Real.pi) := by
    have h := hsub2 {0, 2} 0 2 (by decide) rfl
    simpa [S, corrMat3_def] using h
  have h12 : gaussianCDFSubset S 0 {1, 2} = 1 / 4 + Real.arcsin ρ₂₃ / (2 * Real.pi) := by
    have h := hsub2 {1, 2} 1 2 (by decide) rfl
    simpa [S, corrMat3_def] using h
  have hpoly := clusterPoly_three S 0
  rw [hc3, h01, h02, h12, hsub1 0, hsub1 1, hsub1 2] at hpoly
  linear_combination -hpoly / 8

private theorem trivariate_symm_mid_integral {ρ : ℝ} (hρ : |ρ| < 1) (η : ℝ) :
    gaussianCDF (corrMat3 ρ (ρ ^ 2) ρ) ![0, √2 * η, 0] =
      1 / 8 + 1 / 8 * TauCeti.Real.erf η + Real.owensT (√2 * η) (ρ / √(1 - ρ ^ 2)) +
        (1 / (4 * √Real.pi)) *
          ∫ t in Set.Iic η,
            Real.exp (-t ^ 2) * (TauCeti.Real.erf (ρ / √(1 - ρ ^ 2) * t)) ^ 2 := by
  let s : ℝ := √(1 - ρ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith [sq_abs ρ, abs_nonneg ρ])
  have hs_sq : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [sq_abs ρ, abs_nonneg ρ])
  let r : ℝ := ρ / s
  let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![ ![s, ρ, 0], ![0, 1, 0], ![0, ρ, s] ]
  have hL : L * L.transpose = corrMat3 ρ (ρ ^ 2) ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, corrMat3_def, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> linarith [hs_sq]
  let ν := gaussianReal (0 : ℝ) 1
  let e3 : ℝ × (ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm
  let φ : ℝ × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3) :=
    fun q => L.toEuclideanLin (WithLp.toLp 2 (e3 q))
  have hφ_meas : Measurable φ := by fun_prop
  have hmap_pi : (Measure.pi fun _ : Fin 3 => ν).map
      (fun x => L.toEuclideanLin (WithLp.toLp 2 x)) =
      ProbabilityTheory.multivariateGaussian 0 (corrMat3 ρ (ρ ^ 2) ρ) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 3)) Matrix.PosSemidef.one L 0
    simp only [map_zero, Matrix.mul_one, add_zero, hL] at haff
    rw [← haff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hmp3 : MeasurePreserving e3 (ν.prod (ν.prod ν)) (Measure.pi fun _ : Fin 3 => ν) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν) 1).symm.comp
      ((MeasurePreserving.id ν).prod (measurePreserving_finTwoArrow ν).symm)
  have hmap_prod : (ν.prod (ν.prod ν)).map φ =
      ProbabilityTheory.multivariateGaussian 0 (corrMat3 ρ (ρ ^ 2) ρ) := by
    rw [← hmap_pi, ← hmp3.map_eq, Measure.map_map (by fun_prop) hmp3.measurable]
    rfl
  have hφ_coords : ∀ q : ℝ × (ℝ × ℝ),
      φ q 0 = s * q.2.1 + ρ * q.1 ∧ φ q 1 = q.1 ∧ φ q 2 = ρ * q.1 + s * q.2.2 := fun q => by
    have happly : (φ q).ofLp = Matrix.mulVec L (e3 q) := by
      simp [φ, Matrix.toLin'_apply]
    have hprod : ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm) q =
        (q.1, MeasurableEquiv.finTwoArrow.symm q.2) := rfl
    have he3_0 : e3 q 0 = q.2.1 := by
      have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => ℝ) (i := 1) (j := 0)
        q.1 (MeasurableEquiv.finTwoArrow.symm q.2)
      change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm
        (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm) q) 0 = q.2.1
      rw [hprod]
      simpa [MeasurableEquiv.piFinSuccAbove_symm_apply] using h
    have he3_1 : e3 q 1 = q.1 := by
      change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm
        (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm) q) 1 = q.1
      rw [hprod]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have he3_2 : e3 q 2 = q.2.2 := by
      have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => ℝ) (i := 1) (j := 1)
        q.1 (MeasurableEquiv.finTwoArrow.symm q.2)
      change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm
        (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm) q) 2 = q.2.2
      rw [hprod]
      simpa [MeasurableEquiv.piFinSuccAbove_symm_apply] using h
    change (φ q).ofLp 0 = _ ∧ (φ q).ofLp 1 = _ ∧ (φ q).ofLp 2 = _
    rw [happly]
    simp only [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, he3_0, he3_1, he3_2]
    refine ⟨by ring, by ring, by ring⟩
  have hle_iff : ∀ a b : ℝ, s * a + ρ * b ≤ 0 ↔ a ≤ -r * b := fun a b => by
    have h1 : s * a + ρ * b ≤ 0 ↔ a ≤ -(ρ * b) / s := by
      rw [le_div_iff₀' hs_pos]
      constructor <;> intro h <;> linarith
    have h2 : -(ρ * b) / s = -r * b := by
      simp only [r]
      ring
    rw [h1, h2]
  have hpre : φ ⁻¹' gaussianOrthantSet ![0, √2 * η, 0] =
      {q : ℝ × (ℝ × ℝ) | q.1 ≤ √2 * η ∧ q.2.1 ≤ -r * q.1 ∧ q.2.2 ≤ -r * q.1} := by
    ext q
    simp only [Set.mem_preimage, mem_gaussianOrthantSet, Set.mem_ofPred_eq]
    have h0 : φ q 0 ≤ 0 ↔ q.2.1 ≤ -r * q.1 := by
      rw [(hφ_coords q).1, hle_iff]
    have h1 : φ q 1 ≤ √2 * η ↔ q.1 ≤ √2 * η := by
      rw [(hφ_coords q).2.1]
    have h2 : φ q 2 ≤ 0 ↔ q.2.2 ≤ -r * q.1 := by
      rw [(hφ_coords q).2.2, add_comm, hle_iff]
    constructor
    · intro h
      exact ⟨h1.mp (h 1), h0.mp (h 0), h2.mp (h 2)⟩
    · rintro ⟨hq1, hq21, hq22⟩ i
      fin_cases i
      · exact h0.mpr hq21
      · exact h1.mpr hq1
      · exact h2.mpr hq22
  have hpre_meas : MeasurableSet (φ ⁻¹' gaussianOrthantSet ![0, √2 * η, 0]) :=
    (measurableSet_gaussianOrthantSet _).preimage hφ_meas
  rw [gaussianCDF_def, ← hmap_prod, Measure.map_apply hφ_meas (measurableSet_gaussianOrthantSet _),
    ← measureReal_def, ← integral_indicator_one hpre_meas]
  have hind_eq : ∀ q : ℝ × (ℝ × ℝ),
      (φ ⁻¹' gaussianOrthantSet ![0, √2 * η, 0]).indicator 1 q =
        (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) q.1 *
          ((Set.Iic (-r * q.1)).indicator (fun _ => (1 : ℝ)) q.2.1 *
            (Set.Iic (-r * q.1)).indicator (fun _ => (1 : ℝ)) q.2.2) := fun q => by
    rw [hpre]
    simp only [neg_mul]
    by_cases h1 : q.1 ≤ √2 * η <;> by_cases h2 : q.2.1 ≤ -(r * q.1) <;>
      by_cases h3 : q.2.2 ≤ -(r * q.1) <;> simp [h1, h2, h3]
  simp_rw [hind_eq]
  have hint3 : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) q.1 *
        ((Set.Iic (-r * q.1)).indicator (fun _ => (1 : ℝ)) q.2.1 *
          (Set.Iic (-r * q.1)).indicator (fun _ => (1 : ℝ)) q.2.2)) (ν.prod (ν.prod ν)) := by
    have hmeas : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) q.1 *
          ((Set.Iic (-r * q.1)).indicator (fun _ => (1 : ℝ)) q.2.1 *
            (Set.Iic (-r * q.1)).indicator (fun _ => (1 : ℝ)) q.2.2)) := by
      have hm1 : Measurable (fun q : ℝ × (ℝ × ℝ) =>
          (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) q.1) :=
        measurable_const.indicator (measurableSet_Iic.preimage measurable_fst)
      have hm2 : Measurable (fun q : ℝ × (ℝ × ℝ) =>
          (Set.Iic (-r * q.1)).indicator (fun _ => (1 : ℝ)) q.2.1) := by
        have heq : (fun q : ℝ × (ℝ × ℝ) =>
            (Set.Iic (-r * q.1)).indicator (fun _ => (1 : ℝ)) q.2.1) =
            ((fun q : ℝ × (ℝ × ℝ) => q.2.1 + r * q.1) ⁻¹' Set.Iic 0).indicator (fun _ => 1) := by
          ext q
          have hiff : q.2.1 ≤ -r * q.1 ↔ q.2.1 + r * q.1 ≤ 0 := by
            constructor <;> intro h <;> linarith
          by_cases hq : q.2.1 ≤ -r * q.1
          · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hiff.mp hq)]
          · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (fun h => hq (hiff.mpr h))]
        rw [heq]
        exact measurable_const.indicator
          (measurableSet_Iic.preimage (measurable_fst.comp measurable_snd |>.add
            (measurable_const.mul measurable_fst)))
      have hm3 : Measurable (fun q : ℝ × (ℝ × ℝ) =>
          (Set.Iic (-r * q.1)).indicator (fun _ => (1 : ℝ)) q.2.2) := by
        have heq : (fun q : ℝ × (ℝ × ℝ) =>
            (Set.Iic (-r * q.1)).indicator (fun _ => (1 : ℝ)) q.2.2) =
            ((fun q : ℝ × (ℝ × ℝ) => q.2.2 + r * q.1) ⁻¹' Set.Iic 0).indicator (fun _ => 1) := by
          ext q
          have hiff : q.2.2 ≤ -r * q.1 ↔ q.2.2 + r * q.1 ≤ 0 := by
            constructor <;> intro h <;> linarith
          by_cases hq : q.2.2 ≤ -r * q.1
          · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hiff.mp hq)]
          · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (fun h => hq (hiff.mpr h))]
        rw [heq]
        exact measurable_const.indicator
          (measurableSet_Iic.preimage (measurable_snd.comp measurable_snd |>.add
            (measurable_const.mul measurable_fst)))
      exact hm1.mul (hm2.mul hm3)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
    simp only [neg_mul]
    by_cases h1 : q.1 ≤ √2 * η <;> by_cases h2 : q.2.1 ≤ -(r * q.1) <;>
      by_cases h3 : q.2.2 ≤ -(r * q.1) <;> simp [h1, h2, h3]
  rw [integral_prod _ hint3]
  have hinner2 : ∀ z₁ : ℝ,
      (∫ p : ℝ × ℝ, (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) z₁ *
        ((Set.Iic (-r * z₁)).indicator (fun _ => (1 : ℝ)) p.1 *
          (Set.Iic (-r * z₁)).indicator (fun _ => (1 : ℝ)) p.2) ∂(ν.prod ν)) =
      (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) z₁ * (cdf ν (-r * z₁)) ^ 2 := fun z₁ => by
    rw [integral_const_mul, integral_prod_mul,
      show (fun x => (Set.Iic (-r * z₁)).indicator (fun _ => (1 : ℝ)) x) =
        (Set.Iic (-r * z₁)).indicator 1 from rfl,
      integral_indicator_one measurableSet_Iic, ← cdf_eq_real, sq]
  simp_rw [hinner2]
  rw [integral_gaussianReal_zero_one_eq]
  have hsub_sqrt2 : (∫ z₁, ProbabilityTheory.gaussianPDFReal 0 1 z₁ *
      ((Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) z₁ * (cdf ν (-r * z₁)) ^ 2) ∂volume) =
      √2 * ∫ t in Set.Iic η,
        ProbabilityTheory.gaussianPDFReal 0 1 (√2 * t) * (cdf ν (-r * (√2 * t))) ^ 2 := by
    have hcomp := Measure.integral_comp_mul_left (g := fun z₁ =>
      ProbabilityTheory.gaussianPDFReal 0 1 z₁ *
        ((Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) z₁ * (cdf ν (-r * z₁)) ^ 2)) √2
    have hsqrt2_pos : (0 : ℝ) < √2 := by positivity
    have hcomp' : (∫ x, ProbabilityTheory.gaussianPDFReal 0 1 (√2 * x) *
        ((Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) (√2 * x) *
          (cdf ν (-r * (√2 * x))) ^ 2)) =
        (√2)⁻¹ * ∫ y, ProbabilityTheory.gaussianPDFReal 0 1 y *
          ((Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) y * (cdf ν (-r * y)) ^ 2) := by
      rw [hcomp, abs_of_pos (inv_pos.mpr hsqrt2_pos), smul_eq_mul]
    have hmul : (∫ z₁, ProbabilityTheory.gaussianPDFReal 0 1 z₁ *
        ((Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) z₁ * (cdf ν (-r * z₁)) ^ 2) ∂volume) =
        √2 * ∫ t, ProbabilityTheory.gaussianPDFReal 0 1 (√2 * t) *
          ((Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) (√2 * t) *
            (cdf ν (-r * (√2 * t))) ^ 2) ∂volume := by
      rw [hcomp', ← mul_assoc, mul_inv_cancel₀ hsqrt2_pos.ne', one_mul]
    rw [hmul]
    congr 1
    have hind_t : (fun t => ProbabilityTheory.gaussianPDFReal 0 1 (√2 * t) *
        ((Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) (√2 * t) *
          (cdf ν (-r * (√2 * t))) ^ 2)) =
        (Set.Iic η).indicator (fun t =>
          ProbabilityTheory.gaussianPDFReal 0 1 (√2 * t) * (cdf ν (-r * (√2 * t))) ^ 2) := by
      ext t
      have hiff : √2 * t ≤ √2 * η ↔ t ≤ η := mul_le_mul_iff_right₀ hsqrt2_pos
      by_cases ht : t ≤ η
      · simp [ht, hiff.mpr ht]
      · have ht' : ¬(√2 * t ≤ √2 * η) := fun h => ht (hiff.mp h)
        simp [ht, ht']
    rw [hind_t, integral_indicator measurableSet_Iic]
  rw [hsub_sqrt2]
  have hexpand_integrand : ∀ t : ℝ,
      √2 * (ProbabilityTheory.gaussianPDFReal 0 1 (√2 * t) * (cdf ν (-r * (√2 * t))) ^ 2) =
        (1 / (4 * √Real.pi)) * Real.exp (-t ^ 2) -
          (1 / (2 * √Real.pi)) * (Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)) +
          (1 / (4 * √Real.pi)) * (Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2) := by
    intro t
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.cdf_gaussianReal_zero_one (-r * (√2 * t))]
    have hsqrt2_ne : √2 ≠ 0 := by positivity
    have hpi_ne : √Real.pi ≠ 0 := by positivity
    have harg : -r * (√2 * t) / √2 = -(r * t) := by
      field_simp
    have hexp : -((√2 * t) ^ 2 / 2) = -t ^ 2 := by
      have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
      calc
        -((√2 * t) ^ 2 / 2) = -(√2 ^ 2 * t ^ 2 / 2) := by ring
        _ = -(2 * t ^ 2 / 2) := by rw [h2]
        _ = -t ^ 2 := by ring
    have hsqrt_prod : √(2 * Real.pi) = √2 * √Real.pi :=
      Real.sqrt_mul (by positivity) Real.pi
    rw [harg, TauCeti.Real.erf_neg, hexp, hsqrt_prod]
    field_simp
    ring
  have hcongr : (√2 * ∫ t in Set.Iic η,
      ProbabilityTheory.gaussianPDFReal 0 1 (√2 * t) * (cdf ν (-r * (√2 * t))) ^ 2) =
      ∫ t in Set.Iic η, ((1 / (4 * √Real.pi)) * Real.exp (-t ^ 2) -
        (1 / (2 * √Real.pi)) * (Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)) +
        (1 / (4 * √Real.pi)) * (Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic fun t _ => hexpand_integrand t
  have hint_exp : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have hint_erf1 : Integrable (fun t : ℝ => Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)) := by
    refine hint_exp.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (TauCeti.Real.abs_erf_lt_one _).le
  have hint_erf2 : Integrable
      (fun t : ℝ => Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2) := by
    refine hint_exp.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_sq]
    have hsq1 : (TauCeti.Real.erf (r * t)) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (TauCeti.Real.erf (r * t)), abs_nonneg (TauCeti.Real.erf (r * t)),
        TauCeti.Real.abs_erf_lt_one (r * t)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hsq1
  have hsplit_int :
      (∫ t in Set.Iic η, ((1 / (4 * √Real.pi)) * Real.exp (-t ^ 2) -
        (1 / (2 * √Real.pi)) * (Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)) +
        (1 / (4 * √Real.pi)) * (Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2))) =
      (1 / (4 * √Real.pi)) * (∫ t in Set.Iic η, Real.exp (-t ^ 2)) -
        (1 / (2 * √Real.pi)) *
          (∫ t in Set.Iic η, Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)) +
        (1 / (4 * √Real.pi)) *
          (∫ t in Set.Iic η, Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2) := by
    have h1 : IntegrableOn (fun t => (1 / (4 * √Real.pi)) * Real.exp (-t ^ 2)) (Set.Iic η) :=
      (hint_exp.const_mul _).integrableOn
    have h2 : IntegrableOn
        (fun t => (1 / (2 * √Real.pi)) * (Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)))
        (Set.Iic η) :=
      (hint_erf1.const_mul _).integrableOn
    have h3 : IntegrableOn
        (fun t => (1 / (4 * √Real.pi)) * (Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2))
        (Set.Iic η) :=
      (hint_erf2.const_mul _).integrableOn
    have hsub12 : IntegrableOn
        (fun t => (1 / (4 * √Real.pi)) * Real.exp (-t ^ 2) -
          (1 / (2 * √Real.pi)) * (Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)))
        (Set.Iic η) :=
      h1.sub h2
    have hadd :
        (∫ t in Set.Iic η, ((1 / (4 * √Real.pi)) * Real.exp (-t ^ 2) -
          (1 / (2 * √Real.pi)) * (Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)) +
          (1 / (4 * √Real.pi)) * (Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2))) =
        (∫ t in Set.Iic η, ((1 / (4 * √Real.pi)) * Real.exp (-t ^ 2) -
          (1 / (2 * √Real.pi)) * (Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)))) +
        (∫ t in Set.Iic η,
          (1 / (4 * √Real.pi)) * (Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2)) :=
      integral_add hsub12 h3
    have hsub :
        (∫ t in Set.Iic η, ((1 / (4 * √Real.pi)) * Real.exp (-t ^ 2) -
          (1 / (2 * √Real.pi)) * (Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)))) =
        (∫ t in Set.Iic η, (1 / (4 * √Real.pi)) * Real.exp (-t ^ 2)) -
        (∫ t in Set.Iic η,
          (1 / (2 * √Real.pi)) * (Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t))) :=
      integral_sub h1 h2
    rw [hadd, hsub, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hcongr, hsplit_int]
  have hterm1 : (1 / (4 * √Real.pi)) * ∫ t in Set.Iic η, Real.exp (-t ^ 2) =
      1 / 8 + 1 / 8 * TauCeti.Real.erf η := by
    have hpdf : (fun t : ℝ => Real.exp (-t ^ 2)) =
        fun t => √Real.pi * ProbabilityTheory.gaussianPDFReal 0 (1 / 2 : ℝ≥0) t := by
      ext t
      rw [ProbabilityTheory.gaussianPDFReal_def]
      have hv : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      have hpi : √Real.pi ≠ 0 := by positivity
      simp only [hv]
      have h1 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      have h2 : -(t - 0) ^ 2 / (2 * (1 / 2 : ℝ)) = -t ^ 2 := by ring
      rw [h1, h2]
      field_simp
    have hint_half := TauCeti.Probability.integral_Iic_gaussianPDFReal 0
      (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) η
    have hsqrt_half : (η - 0) / √(2 * ((1 / 2 : ℝ≥0) : ℝ)) = η := by norm_num
    rw [hsqrt_half] at hint_half
    rw [setIntegral_congr_fun measurableSet_Iic fun t _ => congrFun hpdf t,
      integral_const_mul, hint_half]
    have hpi : √Real.pi ≠ 0 := by positivity
    field_simp
    ring
  have hterm2 : -((1 / (2 * √Real.pi)) *
      ∫ t in Set.Iic η, Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)) =
      Real.owensT (√2 * η) r := by
    have hcomp := Measure.integral_comp_mul_left (g := fun z =>
      (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) z *
        (ProbabilityTheory.gaussianPDFReal 0 1 z * (1 - 2 * cdf ν (-r * z)))) √2
    have hsqrt2_pos : (0 : ℝ) < √2 := by positivity
    have hcomp' : (∫ x, (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) (√2 * x) *
        (ProbabilityTheory.gaussianPDFReal 0 1 (√2 * x) * (1 - 2 * cdf ν (-r * (√2 * x))))) =
        (√2)⁻¹ * ∫ y, (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) y *
          (ProbabilityTheory.gaussianPDFReal 0 1 y * (1 - 2 * cdf ν (-r * y))) := by
      rw [hcomp, abs_of_pos (inv_pos.mpr hsqrt2_pos), smul_eq_mul]
    have hfun_eq : (fun t => √2 * ((Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) (√2 * t) *
        (ProbabilityTheory.gaussianPDFReal 0 1 (√2 * t) *
          (1 - 2 * cdf ν (-r * (√2 * t)))))) =
        (Set.Iic η).indicator (fun t =>
          (1 / √Real.pi) * (Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t))) := by
      ext t
      have hiff : √2 * t ≤ √2 * η ↔ t ≤ η := mul_le_mul_iff_right₀ hsqrt2_pos
      by_cases ht : t ≤ η
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr (hiff.mpr ht)),
          Set.indicator_of_mem (Set.mem_Iic.mpr ht)]
        simp only [one_mul, TauCeti.Probability.gaussianPDFReal_zero_one,
          TauCeti.Probability.cdf_gaussianReal_zero_one (-r * (√2 * t)), ν]
        have hsqrt2_ne : √2 ≠ 0 := by positivity
        have harg : -r * (√2 * t) / √2 = -(r * t) := by field_simp
        have hexp : -((√2 * t) ^ 2 / 2) = -t ^ 2 := by
          have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
          calc
            -((√2 * t) ^ 2 / 2) = -(√2 ^ 2 * t ^ 2 / 2) := by ring
            _ = -(2 * t ^ 2 / 2) := by rw [h2]
            _ = -t ^ 2 := by ring
        have hsqrt_prod : √(2 * Real.pi) = √2 * √Real.pi :=
          Real.sqrt_mul (by positivity) Real.pi
        rw [harg, TauCeti.Real.erf_neg, hexp, hsqrt_prod]
        field_simp
        ring
      · have ht' : ¬(√2 * t ≤ √2 * η) := fun h => ht (hiff.mp h)
        simp [ht, ht']
    have hlhs :
        (1 / √Real.pi) * ∫ t in Set.Iic η, Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t) =
        ∫ z in Set.Iic (√2 * η),
          ProbabilityTheory.gaussianPDFReal 0 1 z * (1 - 2 * cdf ν (-r * z)) := by
      have h1 :
          (1 / √Real.pi) * ∫ t in Set.Iic η, Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t) =
          ∫ t, (Set.Iic η).indicator
            (fun t => (1 / √Real.pi) * (Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t))) t := by
        rw [integral_indicator measurableSet_Iic, integral_const_mul]
      have hind_rhs :
          (fun y => (Set.Iic (√2 * η)).indicator (fun _ => (1 : ℝ)) y *
            (ProbabilityTheory.gaussianPDFReal 0 1 y * (1 - 2 * cdf ν (-r * y)))) =
          (Set.Iic (√2 * η)).indicator
            (fun z => ProbabilityTheory.gaussianPDFReal 0 1 z * (1 - 2 * cdf ν (-r * z))) := by
        ext y
        by_cases hy : y ≤ √2 * η <;> simp [hy]
      rw [h1, ← hfun_eq, integral_const_mul, hcomp', ← mul_assoc, mul_inv_cancel₀ hsqrt2_pos.ne',
        one_mul, hind_rhs, integral_indicator measurableSet_Iic]
    have hrhs : (∫ z in Set.Iic (√2 * η),
        ProbabilityTheory.gaussianPDFReal 0 1 z * (1 - 2 * cdf ν (-r * z))) =
        -2 * Real.owensT (√2 * η) r := by
      have hint_z1 :
          IntegrableOn (ProbabilityTheory.gaussianPDFReal 0 1) (Set.Iic (√2 * η)) :=
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
      have hint_z2 : IntegrableOn (fun z =>
          2 * ProbabilityTheory.gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) ((-r) * z))
          (Set.Iic (√2 * η)) :=
        (TauCeti.Probability.integrable_two_mul_gaussianPDFReal_mul_cdf_gaussianReal
          (-r)).integrableOn
      have hsplit_z : (fun z =>
          ProbabilityTheory.gaussianPDFReal 0 1 z * (1 - 2 * cdf ν (-r * z))) =
          fun z => ProbabilityTheory.gaussianPDFReal 0 1 z -
            (2 * ProbabilityTheory.gaussianPDFReal 0 1 z *
              cdf (gaussianReal 0 1) ((-r) * z)) := by
        ext z
        simp only [ν]
        ring
      rw [setIntegral_congr_fun measurableSet_Iic fun z _ => congrFun hsplit_z z,
        integral_sub hint_z1 hint_z2,
        TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero (√2 * η),
        TauCeti.Probability.integral_Iic_two_mul_gaussianPDFReal_mul_cdf_gaussianReal
          (-r) (√2 * η),
        TauCeti.Probability.cdf_gaussianReal_zero_one (√2 * η), Real.owensT_neg_right]
      have h2 : √2 ≠ 0 := by positivity
      have hdiv : (√2 * η - 0) / √(2 * ((1 : ℝ≥0) : ℝ)) = η := by norm_num
      have hdiv2 : √2 * η / √2 = η := by field_simp
      rw [hdiv, hdiv2]
      ring
    rw [← hlhs] at hrhs
    have hhalf : (1 / (2 * √Real.pi)) *
        (∫ t in Set.Iic η, Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)) =
        (1 / 2) * ((1 / √Real.pi) *
          ∫ t in Set.Iic η, Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)) := by
      ring
    rw [hhalf, hrhs]
    ring
  rw [hterm1]
  linear_combination hterm2

private theorem setIntegral_Iic_split_zero {f : ℝ → ℝ} (hf : Integrable f) (η : ℝ) :
    (∫ t in Set.Iic η, f t) = (∫ t in Set.Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..η, f t := by
  rcases le_total 0 η with h0 | h0
  · rw [intervalIntegral.integral_of_le h0,
      ← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf.integrableOn hf.integrableOn,
      Set.Iic_union_Ioc_eq_Iic h0]
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le h0]
    have hunion : (∫ t in Set.Iic (0 : ℝ), f t) =
        (∫ t in Set.Iic η, f t) + ∫ t in Set.Ioc η 0, f t := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf.integrableOn hf.integrableOn, Set.Iic_union_Ioc_eq_Iic h0]
    linarith

private theorem setIntegral_Iic_zero_eq_Ioi_zero_of_even {f : ℝ → ℝ}
    (heven : ∀ t, f (-t) = f t) :
    (∫ t in Set.Iic (0 : ℝ), f t) = ∫ t in Set.Ioi (0 : ℝ), f t := by
  have hmp : MeasurePreserving (fun t : ℝ => -t) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext t
    simp
  rw [integral_Iic_eq_integral_Iio, ← hpre,
    ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Ioi (0 : ℝ)),
    hpre]
  exact setIntegral_congr_fun measurableSet_Iio fun t _ => (heven t).symm

/-- Improper Gaussian error-function square integral:
`(2 / √π) * ∫ t in Ioi 0, exp (-t ^ 2) * (erf (r * t)) ^ 2 = (2 / π) * arcsin (ρ ^ 2)`
for `|ρ| < 1` and `r = ρ / √(1 - ρ ^ 2)`. -/
theorem integral_Ioi_exp_neg_sq_mul_erf_sq {ρ : ℝ} (hρ : |ρ| < 1) :
    (2 / √Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t ^ 2) * (TauCeti.Real.erf (ρ / √(1 - ρ ^ 2) * t)) ^ 2 =
      (2 / Real.pi) * Real.arcsin (ρ ^ 2) := by
  let r : ℝ := ρ / √(1 - ρ ^ 2)
  have h0 := trivariate_symm_mid_integral hρ 0
  have hvec : (![0, √2 * (0 : ℝ), 0] : Fin 3 → ℝ) = 0 := by
    ext i
    fin_cases i <;> simp
  rw [hvec, mul_zero, TauCeti.Real.erf_zero, mul_zero, add_zero, Real.owensT_zero_left] at h0
  have harctan : Real.arctan r = Real.arcsin ρ := by
    have htan : Real.tan (Real.arcsin ρ) = r := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_arcsin (by linarith [abs_lt.mp hρ])
        (by linarith [abs_lt.mp hρ]), Real.cos_arcsin]
    rw [← htan, Real.arctan_tan (Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hρ).1)
      (Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hρ).2)]
  have hpsd : (corrMat3 ρ (ρ ^ 2) ρ).PosSemidef :=
    corrMat3_posSemidef_of_markov hρ.le hρ.le (sq ρ)
  have h3 := gaussianCDF_corrMat3_zero hpsd
  have heven : ∀ t : ℝ, Real.exp (-(-t) ^ 2) * (TauCeti.Real.erf (r * (-t))) ^ 2 =
      Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2 := fun t => by
    have hneg : r * (-t) = -(r * t) := by ring
    rw [hneg, TauCeti.Real.erf_neg, neg_sq, neg_sq]
  have hIic_Ioi : (∫ t in Set.Iic (0 : ℝ), Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2 :=
    setIntegral_Iic_zero_eq_Ioi_zero_of_even heven
  rw [harctan, hIic_Ioi] at h0
  have hpi_split : (Real.arcsin ρ + Real.arcsin (ρ ^ 2) + Real.arcsin ρ) / (4 * Real.pi) =
      Real.arcsin ρ / (2 * Real.pi) + Real.arcsin (ρ ^ 2) / (4 * Real.pi) := by
    ring
  have hcomb : (1 / (4 * √Real.pi)) *
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2) =
      Real.arcsin (ρ ^ 2) / (4 * Real.pi) := by
    linarith [h0, h3, hpi_split]
  have heq_mul := congrArg (fun x => (8 : ℝ) * x) hcomb
  have hlhs : (8 : ℝ) * ((1 / (4 * √Real.pi)) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2) =
      (2 / √Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2 := by
    ring
  have hrhs : (8 : ℝ) * (Real.arcsin (ρ ^ 2) / (4 * Real.pi)) =
      (2 / Real.pi) * Real.arcsin (ρ ^ 2) := by
    ring
  rw [hlhs, hrhs] at heq_mul
  exact heq_mul

/-- Trivariate normal orthant probability `Φ_3(0, √2 * η, 0 ∣ ρ, ρ ^ 2, ρ)` in terms of `erf`,
`owensT`, `arcsin`, and the finite integral `∫ t in 0..η, exp (-t ^ 2) * (erf (r * t)) ^ 2`. -/
theorem gaussianCDF_corrMat3_symm_mid {ρ : ℝ} (hρ : |ρ| < 1) (η : ℝ) :
    gaussianCDF (corrMat3 ρ (ρ ^ 2) ρ) ![0, √2 * η, 0] =
      1 / 8 + 1 / 8 * TauCeti.Real.erf η + Real.owensT (√2 * η) (ρ / √(1 - ρ ^ 2)) +
        Real.arcsin (ρ ^ 2) / (4 * Real.pi) +
        (1 / (4 * √Real.pi)) *
          ∫ t in (0 : ℝ)..η,
            Real.exp (-t ^ 2) * (TauCeti.Real.erf (ρ / √(1 - ρ ^ 2) * t)) ^ 2 := by
  let r : ℝ := ρ / √(1 - ρ ^ 2)
  have hint : Integrable (fun t : ℝ => Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2) := by
    have hint_exp : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq one_pos
    refine hint_exp.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_sq]
    have hsq1 : (TauCeti.Real.erf (r * t)) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (TauCeti.Real.erf (r * t)), abs_nonneg (TauCeti.Real.erf (r * t)),
        TauCeti.Real.abs_erf_lt_one (r * t)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hsq1
  have heven : ∀ t : ℝ, Real.exp (-(-t) ^ 2) * (TauCeti.Real.erf (r * (-t))) ^ 2 =
      Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2 := fun t => by
    have hneg : r * (-t) = -(r * t) := by ring
    rw [hneg, TauCeti.Real.erf_neg, neg_sq, neg_sq]
  have hsplit := setIntegral_Iic_split_zero hint η
  rw [setIntegral_Iic_zero_eq_Ioi_zero_of_even heven] at hsplit
  have himp := integral_Ioi_exp_neg_sq_mul_erf_sq hρ
  have himp_div : (1 / (4 * √Real.pi)) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2 =
      Real.arcsin (ρ ^ 2) / (4 * Real.pi) := by
    have hmul := congrArg (fun x => (1 / 8 : ℝ) * x) himp
    have hlhs : (1 / 8 : ℝ) * ((2 / √Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2) =
        (1 / (4 * √Real.pi)) *
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) * (TauCeti.Real.erf (r * t)) ^ 2 := by
      ring
    have hrhs : (1 / 8 : ℝ) * ((2 / Real.pi) * Real.arcsin (ρ ^ 2)) =
        Real.arcsin (ρ ^ 2) / (4 * Real.pi) := by
      ring
    rwa [hlhs, hrhs] at hmul
  rw [trivariate_symm_mid_integral hρ η, hsplit, mul_add, himp_div]
  ring

end Papers.arxiv_2104_05073
