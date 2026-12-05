module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Klaassen, "A Note on High-Dimensional Confidence Regions", arXiv:2105.09028 (2021-05-19,
manuscript version August 2020), https://arxiv.org/abs/2105.09028. Original paper copyright (c)
2021 Sven Klaassen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_09028.ConfidenceRegions
public import Papers.arxiv_2105_09028.GammaAndMatrixTools
public import Papers.arxiv_2105_09028.GaussianExtremes

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Affine

/-!
# Block Marginal Concentration and Hypercube Quantile Lower Bounds

This module proves the block marginal $\ell_p$ Gaussian concentration upper bounds and the
supremum-norm hypercube quantile lower bounds for Sven Klaassen's *A Note on High-Dimensional
Confidence Regions* (`arXiv:2105.09028`, Theorem 1), proved under standard Lean axioms:

1. **Block marginal spectral bounds & Gaussian Lipschitz concentration**: principal block
   submatrices inherit spectral enclosures `[c, C]` via Rayleigh compression, giving an
   expectation upper bound `E[‖X_{J_k}‖_p] ≤ √(s * C)`, both general (`√C`) and sharp
   (`√M_k * κ_p`) Gaussian Lipschitz concentration tails for each block $\ell_p$ norm, and
   union-bound estimates for `blockLpRadius s l S p α`.
2. **Hypercube radius lower bound**: extracting a weakly correlated coordinate subset via
   `greedy_weakly_correlated_subset` and applying `stdGaussian_sup_inner_quantile_ge` gives
   `(1 - η) * √(2 * τ_sq * log |S_idx|) ≤ hypercubeRadius S α` for any large coordinate subset
   with diagonal entries at least `τ_sq`.

## Main declarations

- `Papers.arxiv_2105_09028.diag_mem_Icc_of_eigenvalues_mem_Icc`,
  `Papers.arxiv_2105_09028.eigenvalues_submatrix_mem_Icc`: diagonal and principal-submatrix
  spectral enclosures.
- `Papers.arxiv_2105_09028.integral_lpNorm_blockSubvec_le`,
  `Papers.arxiv_2105_09028.measureReal_lpNorm_blockSubvec_ge_le`,
  `Papers.arxiv_2105_09028.measureReal_lpNorm_blockSubvec_ge_le_sharp`,
  `Papers.arxiv_2105_09028.blockLpRadius_le_of_sum_tail_le`,
  `Papers.arxiv_2105_09028.blockLpRadius_le_general`: block $\ell_p$ expectation, tail, and
  quantile bounds.
- `Papers.arxiv_2105_09028.hypercubeRadius_ge_of_subset`,
  `Papers.arxiv_2105_09028.hypercubeRadius_ge_univ`: lower bounds on `hypercubeRadius S α`.

## Source correspondence

Supporting concentration and quantile bounds for Theorem 1 (``, lines 56–128) in
`HDCR/main_section.tex` (`arXiv:2105.09028`, publication date
`2021-05-19`, manuscript version `August 2020`).

## Source notes

While the theorem statement in `HDCR/main_section.tex`
(``, lines 56–62) holds as stated, several intermediate proof-step
inequalities for $p > 2$ (lines 79, 80, 83, 91–93, 110, 114) fail on canonical Gaussian and
positive-definite matrix carriers (see `Papers.arxiv_2105_09028.ErrataVolumeAndNorms`,
`Papers.arxiv_2105_09028.ErrataMatrixAndQuantile`, and `Papers/arxiv_2105_09028/README.md`). This
module provides the repaired concentration and quantile bounds used in the two-regime proof.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_09028

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Spectral transfer and block marginal concentration -/

private lemma rayleigh_bounds_of_eigenvalues_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {c C : ℝ} (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C)
    (z : EuclideanSpace ℝ ι) :
    c * ‖z‖ ^ 2 ≤ ⟪z, S.toEuclideanLin z⟫ ∧ ⟪z, S.toEuclideanLin z⟫ ≤ C * ‖z‖ ^ 2 := by
  let b := hS.eigenvectorBasis
  have hz : z = ∑ j, ⟪b j, z⟫ • b j := (b.sum_repr' z).symm
  have hnorm : ‖z‖ ^ 2 = ∑ j, ‖⟪b j, z⟫‖ ^ 2 := (b.sum_sq_norm_inner_right z).symm
  have hquad : ⟪z, S.toEuclideanLin z⟫ = ∑ j, hS.eigenvalues j * ‖⟪b j, z⟫‖ ^ 2 := by
    conv_lhs => rw [hz]
    exact hS.inner_toEuclideanLin_sum_smul_eigenvectorBasis fun j ↦ ⟪b j, z⟫
  rw [hquad, hnorm, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (heig j).1 (sq_nonneg _),
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (heig j).2 (sq_nonneg _)⟩

/-- Every diagonal entry of a Hermitian matrix with eigenvalues in `[c, C]` lies in `[c, C]`. -/
theorem diag_mem_Icc_of_eigenvalues_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {c C : ℝ}
    (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C) (j : ι) : S j j ∈ Set.Icc c C := by
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
  have he_norm : ‖e‖ ^ 2 = 1 := by simp [e, PiLp.norm_single]
  have he_S : ⟪e, S.toEuclideanLin e⟫ = S j j := by
    simp [e, EuclideanSpace.inner_single_left, Matrix.toLpLin_apply, Matrix.mulVec_single]
  simpa only [Set.mem_Icc, he_norm, mul_one, he_S] using
    rayleigh_bounds_of_eigenvalues_mem_Icc hS heig e

/-- Any principal submatrix of a Hermitian matrix with eigenvalues in `[c, C]` along an injective
index map `f : κ → ι` is Hermitian with all eigenvalues in `[c, C]`. -/
theorem eigenvalues_submatrix_mem_Icc {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {c C : ℝ}
    (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C) {f : κ → ι} (hf : Function.Injective f)
    (k : κ) : (hS.submatrix f).eigenvalues k ∈ Set.Icc c C := by
  let hB := hS.submatrix f
  let u : EuclideanSpace ℝ κ := hB.eigenvectorBasis k
  let emb : κ ↪ ι := ⟨f, hf⟩
  let w : EuclideanSpace ℝ ι := LinearIsometry.piLpExtendByZero 2 ℝ ℝ emb u
  have hu_norm : ‖u‖ = 1 := hB.eigenvectorBasis.orthonormal.1 k
  have hw_norm : ‖w‖ ^ 2 = 1 := by
    rw [LinearIsometry.norm_map, hu_norm, one_pow]
  have hBu : hB.eigenvalues k = ⟪(S.submatrix f f).toEuclideanLin u, u⟫ := by
    rw [hB.toEuclideanLin_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hu_norm, one_pow, mul_one, RCLike.ofReal_real_eq_id, id_eq]
  have hcomp : ⟪(S.submatrix f f).toEuclideanLin u, u⟫ = ⟪w, S.toEuclideanLin w⟫ := by
    dsimp only [w]
    change ⟪(S.submatrix emb emb).toEuclideanLin u, u⟫ = _
    rw [← Matrix.inner_toEuclideanLin_piLpExtendByZero S emb u, real_inner_comm]
  rw [hBu, hcomp]
  simpa only [Set.mem_Icc, hw_norm, mul_one] using rayleigh_bounds_of_eigenvalues_mem_Icc hS heig w

private lemma norm_sq_toEuclideanCLM_sqrt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {c C : ℝ} (hc : 0 ≤ c)
    (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C) (y : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y‖ ^ 2 ≤ C * ‖y‖ ^ 2 := by
  have hS_psd : S.PosSemidef :=
    hS.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hc.trans (heig i).1
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y‖ ^ 2 = ⟪y, S.toEuclideanLin y⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.coe_coe,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq,
      show Matrix.toEuclideanLin (CFC.sqrt S) (Matrix.toEuclideanLin (CFC.sqrt S) y) =
        Matrix.toEuclideanLin S y from by
          rw [← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same,
            CFC.sqrt_mul_sqrt_self S hS_psd.nonneg]]
  rw [hsq]
  exact (rayleigh_bounds_of_eigenvalues_mem_Icc hS heig y).2

private lemma integral_lpNorm_eq_block {s l : ℕ} {S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ}
    (hS_psd : S.PosSemidef) (p : ℝ) (k : Fin l) :
    ∫ x, lpNorm p (blockSubvec s l x.ofLp k) ∂multivariateGaussian 0 S =
      ∫ y, lpNorm p y.ofLp
        ∂multivariateGaussian 0 (S.submatrix (blockIdx s l k) (blockIdx s l k)) := by
  have hmap := map_comp_multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) hS_psd
    (blockIdx s l k)
  have hm0 : (WithLp.toLp 2 fun _ : Fin s ↦ (0 : ℝ)) = 0 := by ext j; simp
  have hmap' : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S).map
      (fun x ↦ WithLp.toLp 2 (blockSubvec s l x.ofLp k)) =
      multivariateGaussian 0 (S.submatrix (blockIdx s l k) (blockIdx s l k)) := by
    simpa [hm0, blockSubvec_def] using hmap
  have hmeas_proj : Measurable (fun x : EuclideanSpace ℝ (Fin (s * l)) ↦
      WithLp.toLp 2 (blockSubvec s l x.ofLp k)) := by
    refine Continuous.measurable (PiLp.continuous_toLp 2 _ |>.comp ?_)
    exact continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (blockIdx s l k j)
  have hmeas_lp : Measurable (fun y : EuclideanSpace ℝ (Fin s) ↦ lpNorm p y.ofLp) := by
    simp only [lpNorm_def]
    refine Measurable.pow_const (Finset.measurable_sum Finset.univ fun j _ ↦ ?_) (1 / p)
    exact (continuous_abs.measurable.comp (PiLp.continuous_apply 2 _ j).measurable).pow_const p
  rw [← hmap', integral_map hmeas_proj.aemeasurable hmeas_lp.aestronglyMeasurable]

/-- Expectation bound for each block $\ell_p$ norm: when `0 < s`, `0 < l`, `0 ≤ c`, and `2 ≤ p`,
`∫ x, lpNorm p (blockSubvec s l x.ofLp k) ∂multivariateGaussian 0 S ≤ Real.sqrt (s * C)`. -/
theorem integral_lpNorm_blockSubvec_le {s l : ℕ} (hs : 0 < s) (hl : 0 < l)
    {S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ} (hS : S.IsHermitian) {c C : ℝ} (hc : 0 ≤ c)
    (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C) {p : ℝ} (hp : 2 ≤ p) (k : Fin l) :
    ∫ x, lpNorm p (blockSubvec s l x.ofLp k) ∂multivariateGaussian 0 S ≤
      Real.sqrt ((s : ℝ) * C) := by
  let S_k := S.submatrix (blockIdx s l k) (blockIdx s l k)
  have hS_psd : S.PosSemidef :=
    hS.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hc.trans (heig i).1
  have hSk_eig : ∀ j, (hS.submatrix (blockIdx s l k)).eigenvalues j ∈ Set.Icc c C :=
    eigenvalues_submatrix_mem_Icc hS heig (blockIdx_injective s l k)
  have hSk_psd : S_k.PosSemidef :=
    (hS.submatrix (blockIdx s l k)).posSemidef_iff_eigenvalues_nonneg.mpr
      fun j ↦ hc.trans (hSk_eig j).1
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin s)) S_k
  rw [integral_lpNorm_eq_block hS_psd p k]
  have hnorm_memLp : MemLp (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖) 2 μ :=
    (IsGaussian.memLp_two_id (μ := μ)).norm
  have hnorm_int : Integrable (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖) μ :=
    hnorm_memLp.integrable one_le_two
  have hlp_int : Integrable (fun y : EuclideanSpace ℝ (Fin s) ↦ lpNorm p y.ofLp) μ :=
    hnorm_int.mono' (lipschitzWith_lpNorm_l2 hp).continuous.aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (lpNorm_nonneg p _)]
        simpa only [WithLp.toLp_ofLp] using lpNorm_le_l2_norm hp y.ofLp)
  have h1 : ∫ y, lpNorm p y.ofLp ∂μ ≤ ∫ y, ‖y‖ ∂μ := integral_mono hlp_int hnorm_int fun y ↦ by
    simpa only [WithLp.toLp_ofLp] using lpNorm_le_l2_norm hp y.ofLp
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hnorm_memLp (memLp_const 1)
  have hsq_int : ∫ y, ‖y‖ ^ 2 ∂μ ≤ (s : ℝ) * C := by
    have hcoord (j : Fin s) : MemLp (fun y : EuclideanSpace ℝ (Fin s) ↦ y j) 2 μ := by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
    have hvar_eq (j : Fin s) : ∫ y, y j ^ 2 ∂μ = S_k j j := by
      have hv := variance_eval_multivariateGaussian (μ := 0) hSk_psd j
      rw [variance_eq_sub (hcoord j), integral_eval_multivariateGaussian] at hv; simpa using hv
    simp_rw [fun y : EuclideanSpace ℝ (Fin s) ↦ EuclideanSpace.real_norm_sq_eq y]
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hcoord j).integrable_sq]
    calc ∑ j : Fin s, ∫ y, y j ^ 2 ∂μ
        = ∑ j : Fin s, S_k j j := Finset.sum_congr rfl fun j _ ↦ hvar_eq j
      _ ≤ ∑ _j : Fin s, C := Finset.sum_le_sum fun j _ ↦
          (diag_mem_Icc_of_eigenvalues_mem_Icc hS heig (blockIdx s l k j)).2
      _ = (s : ℝ) * C := by simp
  have hcs' : (∫ y, ‖y‖ ∂μ) ^ 2 ≤ (s : ℝ) * C := by
    simpa [integral_const, probReal_univ] using
      hcs.trans (mul_le_mul_of_nonneg_right hsq_int (by positivity))
  have hne : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hC_nn : 0 ≤ C := hc.trans
    ((diag_mem_Icc_of_eigenvalues_mem_Icc hS heig ⟨0, Nat.mul_pos hs hl⟩).1.trans
      (diag_mem_Icc_of_eigenvalues_mem_Icc hS heig ⟨0, Nat.mul_pos hs hl⟩).2)
  exact h1.trans (Real.le_sqrt_of_sq_le hcs')

private lemma blockSubvec_tail_le_of_lipschitz {s l : ℕ} (hs : 0 < s) (hl : 0 < l)
    {S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ} (hS : S.IsHermitian) {c C : ℝ} (hc : 0 ≤ c)
    (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C) {p : ℝ} (hp : 2 ≤ p) (k : Fin l)
    {K : ℝ≥0}
    (hK : ∀ y : EuclideanSpace ℝ (Fin s),
      lpNorm p (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (CFC.sqrt (S.submatrix (blockIdx s l k) (blockIdx s l k))) y).ofLp ≤ (K : ℝ) * ‖y‖)
    {t : ℝ} (ht : 0 ≤ t) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S).real
        {x | Real.sqrt ((s : ℝ) * C) + t ≤ lpNorm p (blockSubvec s l x.ofLp k)} ≤
      Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  let S_k := S.submatrix (blockIdx s l k) (blockIdx s l k)
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S_k)
  let g : EuclideanSpace ℝ (Fin s) → ℝ := fun z ↦ lpNorm p (A z).ofLp
  have hg_lip : LipschitzWith K g := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    have hsub (a b : EuclideanSpace ℝ (Fin s)) :
        lpNorm p (A a).ofLp - lpNorm p (A b).ofLp ≤ (K : ℝ) * ‖a - b‖ := by
      have htri := lpNorm_add_le (by linarith : 1 ≤ p) (A (a - b)).ofLp (A b).ofLp
      rw [show (A (a - b)).ofLp + (A b).ofLp = (A a).ofLp by rw [map_sub]; ext j; simp] at htri
      linarith [hK (a - b)]
    refine ⟨?_, hsub z₁ z₂⟩
    have hneg := hsub z₂ z₁; rw [norm_sub_rev] at hneg; linarith
  have hS_psd : S.PosSemidef :=
    hS.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hc.trans (heig i).1
  have hmap1 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S).map
      (fun x ↦ WithLp.toLp 2 (blockSubvec s l x.ofLp k)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin s)) S_k := by
    have h := map_comp_multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) hS_psd
      (blockIdx s l k)
    have hm0 : (WithLp.toLp 2 fun _ : Fin s ↦ (0 : ℝ)) = 0 := by ext j; simp
    simpa [hm0, blockSubvec_def] using h
  have hmap2 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin s)) S_k =
      (stdGaussian (EuclideanSpace ℝ (Fin s))).map A :=
    multivariateGaussian_zero_eq_map_stdGaussian_sqrt S_k
  have hmeas_proj : Measurable (fun x : EuclideanSpace ℝ (Fin (s * l)) ↦
      WithLp.toLp 2 (blockSubvec s l x.ofLp k)) :=
    (PiLp.continuous_toLp 2 _ |>.comp
      (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (blockIdx s l k j))).measurable
  have hmeas_lp : MeasurableSet {y : EuclideanSpace ℝ (Fin s) |
      Real.sqrt ((s : ℝ) * C) + t ≤ lpNorm p y.ofLp} :=
    measurableSet_le measurable_const (lipschitzWith_lpNorm_l2 hp).continuous.measurable
  have hint_eq : ∫ z, g z ∂stdGaussian (EuclideanSpace ℝ (Fin s)) =
      ∫ x, lpNorm p (blockSubvec s l x.ofLp k) ∂multivariateGaussian 0 S := by
    rw [integral_lpNorm_eq_block hS_psd p k, hmap2,
      integral_map A.continuous.aemeasurable
        (lipschitzWith_lpNorm_l2 hp).continuous.aestronglyMeasurable]
  have hint_le : ∫ z, g z ∂stdGaussian (EuclideanSpace ℝ (Fin s)) ≤ Real.sqrt ((s : ℝ) * C) :=
    hint_eq.symm ▸ integral_lpNorm_blockSubvec_le hs hl hS hc heig hp k
  have hprob_eq : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S).real
        {x | Real.sqrt ((s : ℝ) * C) + t ≤ lpNorm p (blockSubvec s l x.ofLp k)} =
      (stdGaussian (EuclideanSpace ℝ (Fin s))).real
        {z | Real.sqrt ((s : ℝ) * C) + t ≤ g z} := by
    have h1 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S).real
          {x | Real.sqrt ((s : ℝ) * C) + t ≤ lpNorm p (blockSubvec s l x.ofLp k)} =
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S).map
          (fun x ↦ WithLp.toLp 2 (blockSubvec s l x.ofLp k))).real
          {y : EuclideanSpace ℝ (Fin s) | Real.sqrt ((s : ℝ) * C) + t ≤ lpNorm p y.ofLp} := by
      rw [map_measureReal_apply hmeas_proj hmeas_lp]; rfl
    rw [h1, hmap1, hmap2, map_measureReal_apply A.continuous.measurable hmeas_lp]; rfl
  have hsub : {z | Real.sqrt ((s : ℝ) * C) + t ≤ g z} ⊆
      {z | t ≤ g z - ∫ w, g w ∂stdGaussian (EuclideanSpace ℝ (Fin s))} := fun z hz ↦ by
    rw [Set.mem_ofPred_eq] at hz ⊢
    linarith
  rw [hprob_eq]
  exact (measureReal_mono hsub).trans
    (measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hg_lip ht)

/-- General block $\ell_p$ upper-tail concentration with Lipschitz constant `√C`. -/
theorem measureReal_lpNorm_blockSubvec_ge_le {s l : ℕ} (hs : 0 < s) (hl : 0 < l)
    {S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ} (hS : S.IsHermitian) {c C : ℝ} (hc : 0 ≤ c)
    (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C) {p : ℝ} (hp : 2 ≤ p) (k : Fin l)
    {t : ℝ} (ht : 0 ≤ t) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S).real
        {x | Real.sqrt ((s : ℝ) * C) + t ≤ lpNorm p (blockSubvec s l x.ofLp k)} ≤
      Real.exp (-t ^ 2 / (2 * C)) := by
  have _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hC_nonneg : 0 ≤ C :=
    hc.trans ((diag_mem_Icc_of_eigenvalues_mem_Icc hS heig ⟨0, Nat.mul_pos hs hl⟩).1.trans
      (diag_mem_Icc_of_eigenvalues_mem_Icc hS heig ⟨0, Nat.mul_pos hs hl⟩).2)
  let K : ℝ≥0 := ⟨Real.sqrt C, Real.sqrt_nonneg C⟩
  have hK : ∀ y : EuclideanSpace ℝ (Fin s),
      lpNorm p (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (CFC.sqrt (S.submatrix (blockIdx s l k) (blockIdx s l k))) y).ofLp ≤ (K : ℝ) * ‖y‖ := by
    intro y
    have h1 : lpNorm p (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (CFC.sqrt (S.submatrix (blockIdx s l k) (blockIdx s l k))) y).ofLp ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (CFC.sqrt (S.submatrix (blockIdx s l k) (blockIdx s l k))) y‖ := by
      simpa only [WithLp.toLp_ofLp] using lpNorm_le_l2_norm hp _
    have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (CFC.sqrt (S.submatrix (blockIdx s l k) (blockIdx s l k))) y‖ ^ 2 ≤
        (Real.sqrt C * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC_nonneg]
      exact norm_sq_toEuclideanCLM_sqrt_le (hS.submatrix (blockIdx s l k)) hc
        (eigenvalues_submatrix_mem_Icc hS heig (blockIdx_injective s l k)) y
    exact h1.trans (le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg y)) h2)
  have htail := blockSubvec_tail_le_of_lipschitz hs hl hS hc heig hp k hK ht
  rw [show (K : ℝ) ^ 2 = C by dsimp only [K]; exact Real.sq_sqrt hC_nonneg] at htail
  exact htail

private lemma one_le_kappa {c C p : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hp : 0 ≤ p) :
    1 ≤ (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p) := by
  have hC_pos : 0 < C := hc.trans_le hcC
  have h1c : 0 ≤ 1 - c / (2 * C) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hterm : 0 ≤ (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2) :=
    mul_nonneg (div_nonneg hC_pos.le hc.le) (Real.rpow_nonneg h1c _)
  exact Real.one_le_rpow (by linarith) (one_div_nonneg.mpr hp)

/-- Sharp block $\ell_p$ upper-tail concentration on block `k` with variance bound `M_k` and
dimension-free factor `κ_p = (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p)`. -/
theorem measureReal_lpNorm_blockSubvec_ge_le_sharp {s l : ℕ} (hs : 0 < s) (hl : 0 < l)
    {S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ} (hS : S.IsHermitian) {c C M_k : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C) (k : Fin l)
    (hdiag : ∀ j : Fin s, S (blockIdx s l k j) (blockIdx s l k j) ≤ M_k) (hcM : c ≤ M_k)
    {p : ℝ} (hp : 2 ≤ p) {t : ℝ} (ht : 0 ≤ t) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S).real
        {x | Real.sqrt ((s : ℝ) * C) + t ≤ lpNorm p (blockSubvec s l x.ofLp k)} ≤
      Real.exp (-t ^ 2 / (2 * (M_k *
        ((1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p)) ^ 2))) := by
  let κ_p : ℝ := (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p)
  have hκ_nonneg : 0 ≤ κ_p := zero_le_one.trans (one_le_kappa hc hcC (by linarith))
  let K : ℝ≥0 := ⟨Real.sqrt M_k * κ_p, mul_nonneg (Real.sqrt_nonneg _) hκ_nonneg⟩
  have hK : ∀ y : EuclideanSpace ℝ (Fin s),
      lpNorm p (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (CFC.sqrt (S.submatrix (blockIdx s l k) (blockIdx s l k))) y).ofLp ≤ (K : ℝ) * ‖y‖ := by
    intro y
    rw [lpNorm_def]
    exact rpow_sum_mulVec_sqrt_le (hS.submatrix (blockIdx s l k)) hc hcC
      (eigenvalues_submatrix_mem_Icc hS heig (blockIdx_injective s l k)) hdiag hcM y hp
  have htail := blockSubvec_tail_le_of_lipschitz hs hl hS hc.le heig hp k hK ht
  have hM_nonneg : 0 ≤ M_k := (hc.trans_le hcM).le
  have hK_sq : (K : ℝ) ^ 2 = M_k * κ_p ^ 2 := by
    change (Real.sqrt M_k * κ_p) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt hM_nonneg]
  rw [hK_sq] at htail
  exact htail

/-- Union-bound reduction for `blockLpRadius`: if the sum of block tail probabilities above `r` is
at most `α`, then `blockLpRadius s l S p α ≤ r`. -/
theorem blockLpRadius_le_of_sum_tail_le {s l : ℕ} (hl : 0 < l)
    (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) {p α r : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hsum : ∑ k : Fin l, (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S).real
        {x | r ≤ lpNorm p (blockSubvec s l x.ofLp k)} ≤ α) :
    blockLpRadius s l S p α ≤ r := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S
  have hmeas_blk : AEMeasurable (blockMaxLpNorm s l p) P :=
    (measurable_blockMaxLpNorm s l p).aemeasurable
  rw [blockLpRadius_def, quantileRV_le_iff P _ hmeas_blk hα]
  have hmeas_le : MeasurableSet {x : EuclideanSpace ℝ (Fin (s * l)) | blockMaxLpNorm s l p x ≤ r} :=
    (measurable_blockMaxLpNorm s l p) measurableSet_Iic
  have hcompl : 1 - P.real {x | blockMaxLpNorm s l p x ≤ r} =
      P.real {x | r < blockMaxLpNorm s l p x} := by
    rw [← probReal_univ (μ := P), ← measureReal_compl hmeas_le]
    congr 1; ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hsub : {x : EuclideanSpace ℝ (Fin (s * l)) | r < blockMaxLpNorm s l p x} ⊆
      ⋃ k : Fin l, {x | r ≤ lpNorm p (blockSubvec s l x.ofLp k)} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq, blockMaxLpNorm_eq_sup' hl p x, Finset.lt_sup'_iff] at hx
    rcases hx with ⟨k, _, hk⟩; exact Set.mem_iUnion.mpr ⟨k, hk.le⟩
  linarith [(measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans hsum)]

/-- General upper bound on `blockLpRadius`: for `0 < s`, `0 < l`, `0 < c`, `c ≤ C`, `2 ≤ p`, and
`α ∈ (0, 1)`, `blockLpRadius s l S p α ≤ √(s * C) + √(2 * C * log (l / α))`. -/
theorem blockLpRadius_le_general {s l : ℕ} (hs : 0 < s) (hl : 0 < l)
    {S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ} (hS : S.IsHermitian) {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C)
    {p α : ℝ} (hp : 2 ≤ p) (hα : α ∈ Set.Ioo 0 1) :
    blockLpRadius s l S p α ≤
      Real.sqrt ((s : ℝ) * C) + Real.sqrt (2 * C * Real.log ((l : ℝ) / α)) := by
  have hC_pos : 0 < C := hc.trans_le hcC
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hdiv_gt : 1 < (l : ℝ) / α :=
    (one_lt_div hα.1).mpr (hα.2.trans_le (by exact_mod_cast hl))
  let t : ℝ := Real.sqrt (2 * C * Real.log ((l : ℝ) / α))
  have hexp_eq : Real.exp (-t ^ 2 / (2 * C)) = α / (l : ℝ) := by
    dsimp [t]
    rw [Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_pos hdiv_gt).le),
      show -(2 * C * Real.log ((l : ℝ) / α)) / (2 * C) = -Real.log ((l : ℝ) / α) by
        field_simp [hC_pos.ne'],
      Real.exp_neg, Real.exp_log (div_pos hl_pos hα.1), inv_div]
  refine blockLpRadius_le_of_sum_tail_le hl S hα ?_
  calc ∑ k : Fin l, (multivariateGaussian 0 S).real
          {x | Real.sqrt ((s : ℝ) * C) + t ≤ lpNorm p (blockSubvec s l x.ofLp k)}
      ≤ ∑ _k : Fin l, (α / (l : ℝ)) := Finset.sum_le_sum fun k _ ↦
          (measureReal_lpNorm_blockSubvec_ge_le hs hl hS hc.le heig hp k
            (Real.sqrt_nonneg _)).trans_eq hexp_eq
    _ = α := by simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hl_pos.ne']

/-! ### 2. Hypercube radius lower bound via weakly correlated coordinates -/

private lemma inner_toEuclideanCLM_sqrt_single {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) {c C : ℝ} (hc : 0 < c)
    (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C) :
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
    let u : Fin d → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ (1 / Real.sqrt (S j j)) • A (EuclideanSpace.single j 1)
    (∀ j, ‖u j‖ = 1) ∧
    (∀ i j, |⟪u i, u j⟫| ≤ |S i j| / c) ∧
    (∀ j (z : EuclideanSpace ℝ (Fin d)),
      |(A z).ofLp j| = Real.sqrt (S j j) * |⟪u j, z⟫|) := by
  have hS_psd : S.PosSemidef :=
    hS.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hc.le.trans (heig i).1
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let w : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ A (EuclideanSpace.single j 1)
  let u : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ (1 / Real.sqrt (S j j)) • w j
  have hA_sym : A.adjoint = A := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      show star (CFC.sqrt S) = CFC.sqrt S from
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
  have hA_sq (y : EuclideanSpace ℝ (Fin d)) : A (A y) = S.toEuclideanLin y := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      CFC.sqrt_mul_sqrt_self S hS_psd.nonneg, Matrix.toEuclideanCLM_apply]
  have hw_inner (i j : Fin d) : ⟪w i, w j⟫ = S i j := by
    calc ⟪A (EuclideanSpace.single i 1), A (EuclideanSpace.single j 1)⟫
        = ⟪EuclideanSpace.single i 1, A.adjoint (A (EuclideanSpace.single j 1))⟫ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪EuclideanSpace.single i 1, S.toEuclideanLin (EuclideanSpace.single j 1)⟫ := by
          rw [hA_sym, hA_sq]
      _ = S i j := by
          simp [EuclideanSpace.inner_single_left, Matrix.toLpLin_apply, Matrix.mulVec_single]
  have hdiag_pos (j : Fin d) : 0 < S j j :=
    hc.trans_le (diag_mem_Icc_of_eigenvalues_mem_Icc hS heig j).1
  have hw_norm (j : Fin d) : ‖w j‖ = Real.sqrt (S j j) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hw_inner]
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_, fun j z ↦ ?_⟩
  · dsimp only [u]
    rw [norm_smul, hw_norm j, Real.norm_eq_abs, one_div, abs_inv,
      abs_of_pos (Real.sqrt_pos.mpr (hdiag_pos j)),
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hdiag_pos j)).ne']
  · have hu_in : ⟪u i, u j⟫ = S i j / (Real.sqrt (S i i) * Real.sqrt (S j j)) := by
      simp only [u, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        hw_inner i j]
      ring
    have hsi : c ≤ S i i := (diag_mem_Icc_of_eigenvalues_mem_Icc hS heig i).1
    have hsj : c ≤ S j j := (diag_mem_Icc_of_eigenvalues_mem_Icc hS heig j).1
    have hden_ge : c ≤ Real.sqrt (S i i) * Real.sqrt (S j j) := by
      rw [← Real.sqrt_mul (hdiag_pos i).le]; exact Real.le_sqrt_of_sq_le (by nlinarith)
    rw [hu_in, abs_div, abs_of_pos (mul_pos (Real.sqrt_pos.mpr (hdiag_pos i))
      (Real.sqrt_pos.mpr (hdiag_pos j)))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc hden_ge
  · have hcoord : (A z).ofLp j = ⟪w j, z⟫ := by
      have he : (A z).ofLp j = ⟪EuclideanSpace.single j 1, A z⟫ := by
        simp [EuclideanSpace.inner_single_left]
      rw [he, ← ContinuousLinearMap.adjoint_inner_left, hA_sym]
    have hs_pos : 0 < Real.sqrt (S j j) := Real.sqrt_pos.mpr (hdiag_pos j)
    rw [hcoord, show ⟪u j, z⟫ = (1 / Real.sqrt (S j j)) * ⟪w j, z⟫ by simp [u, inner_smul_left],
      abs_mul, abs_of_pos (one_div_pos.mpr hs_pos), ← mul_assoc, mul_one_div_cancel hs_pos.ne',
      one_mul]

private lemma exists_nat_threshold_hypercube_core {c C η : ℝ} (hc : 0 < c)
    (hη : η ∈ Set.Ioo 0 1) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      let ρ := 1 / Real.log (m : ℝ)
      let θ := Real.sqrt (2 * (1 - η / 2) * Real.log (m : ℝ))
      let K := 32 * Real.sqrt Real.pi * Real.exp 2 * θ
      ρ ≤ 1 / 2 ∧ 1 ≤ θ ∧ 0 ≤ K ∧
        1 ≤ ((m : ℝ) / (1 + (C / c) ^ 2 * Real.log (m : ℝ) ^ 2)) * gaussianQ θ ∧
        8 * Real.sqrt Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 3) * Real.exp (ρ * θ ^ 2) ≤ K ∧
        (1 - η) * Real.sqrt (2 * Real.log (m : ℝ)) ≤
          θ - Real.sqrt (2 * Real.log (2 * (1 + K))) - Real.sqrt (2 * Real.log 4) := by
  let A₀ : ℝ := 32 * Real.sqrt Real.pi * Real.exp 2
  have hA₀_pos : 0 < A₀ := by positivity
  have hhalf_pos : 0 < 1 - η / 2 := by linarith [hη.2]
  have hβ_pos : 0 < Real.sqrt (1 - η / 2) - (1 - η) := by
    have hsq : (1 - η) ^ 2 < 1 - η / 2 := by
      have h1 : 0 < η * (3 / 2 - η) := mul_pos hη.1 (by linarith [hη.2])
      linarith
    have h1 : 1 - η < Real.sqrt (1 - η / 2) := by
      rw [← Real.sqrt_sq (by linarith [hη.2] : 0 ≤ 1 - η)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith
  let β' : ℝ := (Real.sqrt (1 - η / 2) - (1 - η)) / Real.sqrt (1 - η / 2)
  have hβ'_pos : 0 < β' := div_pos hβ_pos (Real.sqrt_pos.mpr hhalf_pos)
  have hlog_tend : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let A₁ : ℝ := 4 * Real.sqrt (2 * Real.pi) * (1 + (C / c) ^ 2)
  have hA₁_pos : 0 < A₁ := by positivity
  have h_exp_dom : ∀ᶠ L : ℝ in atTop, A₁ * L ^ 3 ≤ Real.exp ((η / 2) * L) := by
    have ho := (_root_.isLittleO_pow_exp_pos_mul_atTop 3 (div_pos hη.1 two_pos)).bound
      (show (0 : ℝ) < 1 / A₁ by positivity)
    filter_upwards [ho, eventually_ge_atTop (0 : ℝ)] with L hL hL0
    rw [Real.norm_of_nonneg (pow_nonneg hL0 3), Real.norm_of_nonneg (Real.exp_pos _).le] at hL
    calc A₁ * L ^ 3 ≤ A₁ * ((1 / A₁) * Real.exp ((η / 2) * L)) :=
          mul_le_mul_of_nonneg_left hL hA₁_pos.le
      _ = Real.exp ((η / 2) * L) := by field_simp [hA₁_pos.ne']
  let Θ_min : ℝ := max 1 (max (16 * (1 + A₀) / (β' / 2) ^ 2 / 2)
    (2 * Real.sqrt (2 * Real.log 4) / β'))
  have h_ev : ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ 2 ≤ Real.log (m : ℝ) ∧
      Θ_min ≤ Real.sqrt (2 * (1 - η / 2) * Real.log (m : ℝ)) ∧
      A₁ * Real.log (m : ℝ) ^ 3 ≤ Real.exp ((η / 2) * Real.log (m : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hlog_tend.eventually_ge_atTop 2,
      hlog_tend.eventually_ge_atTop (Θ_min ^ 2 / (2 * (1 - η / 2))),
      hlog_tend.eventually h_exp_dom] with m hm1 hm2 hm3 hm4
    exact ⟨hm1, hm2, Real.le_sqrt_of_sq_le ((div_le_iff₀' (mul_pos two_pos hhalf_pos)).mp hm3), hm4⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp h_ev
  refine ⟨M₀, (hM₀ M₀ le_rfl).1, fun m hm ↦ ?_⟩
  obtain ⟨hm2, hlog2, hθ_min, hexp_dom⟩ := hM₀ m hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
  let ρ := 1 / Real.log (m : ℝ)
  let θ := Real.sqrt (2 * (1 - η / 2) * Real.log (m : ℝ))
  let K := A₀ * θ
  have hθ_ge1 : 1 ≤ θ := (le_max_left _ _).trans hθ_min
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ_ge1
  have hθ_sq : θ ^ 2 = 2 * (1 - η / 2) * Real.log (m : ℝ) :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hhalf_pos.le) hlog_pos.le)
  refine ⟨one_div_le_one_div_of_le two_pos hlog2, hθ_ge1,
    mul_nonneg hA₀_pos.le hθ_pos.le, ?_, ?_, ?_⟩
  · have hmills : θ / (θ ^ 2 + 1) < millsRatio θ := div_add_one_lt_millsRatio θ
    have hrat_ge : 1 / (2 * θ) ≤ θ / (θ ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hq_lb :
        (1 / (2 * θ * Real.sqrt (2 * Real.pi))) * Real.exp (-(θ ^ 2 / 2)) ≤ gaussianQ θ := by
      rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, TauCeti.Probability.gaussianPDFReal_zero_one]
      rw [show 1 / (2 * θ * Real.sqrt (2 * Real.pi)) * Real.exp (-(θ ^ 2 / 2)) =
        1 / (2 * θ) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(θ ^ 2 / 2))) by ring]
      exact mul_le_mul_of_nonneg_right (hrat_ge.trans hmills.le) (by positivity)
    have hnum_eq : (m : ℝ) * Real.exp (-(θ ^ 2 / 2)) = Real.exp ((η / 2) * Real.log (m : ℝ)) := by
      conv_lhs => rw [← Real.exp_log hm_pos]
      rw [← Real.exp_add, hθ_sq]; congr 1; ring
    have hθ_le_L : θ ≤ 2 * Real.log (m : ℝ) :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hθ_sq ▸ by nlinarith [hη.1])
    have hden_le : (1 + (C / c) ^ 2 * Real.log (m : ℝ) ^ 2) * (2 * θ * Real.sqrt (2 * Real.pi)) ≤
        A₁ * Real.log (m : ℝ) ^ 3 := by
      have hL1 : 1 ≤ Real.log (m : ℝ) ^ 2 := by nlinarith
      have hcc : 0 ≤ 1 + (C / c) ^ 2 := by positivity
      calc (1 + (C / c) ^ 2 * Real.log (m : ℝ) ^ 2) * (2 * θ * Real.sqrt (2 * Real.pi))
          ≤ ((1 + (C / c) ^ 2) * Real.log (m : ℝ) ^ 2) *
              (2 * (2 * Real.log (m : ℝ)) * Real.sqrt (2 * Real.pi)) := by
            gcongr; nlinarith [sq_nonneg (C / c)]
        _ = A₁ * Real.log (m : ℝ) ^ 3 := by dsimp [A₁]; ring
    have hden_pos : 0 < (1 + (C / c) ^ 2 * Real.log (m : ℝ) ^ 2) *
        (2 * θ * Real.sqrt (2 * Real.pi)) := by positivity
    have hrew : (m : ℝ) * Real.exp (-(θ ^ 2 / 2)) /
          ((1 + (C / c) ^ 2 * Real.log (m : ℝ) ^ 2) * (2 * θ * Real.sqrt (2 * Real.pi))) =
        ((m : ℝ) / (1 + (C / c) ^ 2 * Real.log (m : ℝ) ^ 2)) *
          ((1 / (2 * θ * Real.sqrt (2 * Real.pi))) * Real.exp (-(θ ^ 2 / 2))) := by
      field_simp [hden_pos.ne']
    calc (1 : ℝ) ≤ Real.exp ((η / 2) * Real.log (m : ℝ)) / (A₁ * Real.log (m : ℝ) ^ 3) :=
          (one_le_div (by positivity)).mpr hexp_dom
      _ ≤ (m : ℝ) * Real.exp (-(θ ^ 2 / 2)) /
            ((1 + (C / c) ^ 2 * Real.log (m : ℝ) ^ 2) * (2 * θ * Real.sqrt (2 * Real.pi))) := by
          rw [← hnum_eq]; exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ ((m : ℝ) / (1 + (C / c) ^ 2 * Real.log (m : ℝ) ^ 2)) * gaussianQ θ :=
          hrew ▸ mul_le_mul_of_nonneg_left hq_lb (by positivity)
  · have hpoly : (θ ^ 2 + 1) ^ 2 / θ ^ 3 ≤ 4 * θ := by
      rw [div_le_iff₀ (pow_pos hθ_pos 3)]
      have h1 : θ ^ 2 + 1 ≤ 2 * θ ^ 2 := by nlinarith
      calc (θ ^ 2 + 1) ^ 2 ≤ (2 * θ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 4 * θ * θ ^ 3 := by ring
    have hexp_le : Real.exp (ρ * θ ^ 2) ≤ Real.exp 2 := by
      rw [Real.exp_le_exp]
      dsimp [ρ]; rw [hθ_sq, show (1 / Real.log (m : ℝ)) * (2 * (1 - η / 2) * Real.log (m : ℝ)) =
        2 * (1 - η / 2) by field_simp [hlog_pos.ne']]
      linarith [hη.1]
    calc 8 * Real.sqrt Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 3) * Real.exp (ρ * θ ^ 2)
        ≤ 8 * Real.sqrt Real.pi * (4 * θ) * Real.exp 2 := by gcongr
      _ = K := by dsimp [K, A₀]; ring
  · have hβ_eq : β' * θ = θ - (1 - η) * Real.sqrt (2 * Real.log (m : ℝ)) := by
      have hsq : θ = Real.sqrt (1 - η / 2) * Real.sqrt (2 * Real.log (m : ℝ)) := by
        dsimp [θ]
        rw [← Real.sqrt_mul hhalf_pos.le, show 2 * (1 - η / 2) * Real.log (m : ℝ) =
          (1 - η / 2) * (2 * Real.log (m : ℝ)) by ring]
      dsimp [β']
      conv_lhs => rw [hsq, ← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hhalf_pos).ne']
      rw [sub_mul, ← hsq]
    have hθ_b1 : 16 * (1 + A₀) / (β' / 2) ^ 2 / 2 ≤ θ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hθ_min)
    have hθ_b2 : 2 * Real.sqrt (2 * Real.log 4) / β' ≤ θ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hθ_min)
    have hlog4_le : Real.sqrt (2 * Real.log 4) ≤ (β' / 2) * θ := by
      have h := (div_le_iff₀ hβ'_pos).mp hθ_b2; linarith
    have hlogK_le : Real.sqrt (2 * Real.log (2 * (1 + K))) ≤ (β' / 2) * θ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hexp1 : 2 * (1 + K) ≤ Real.exp (((β' / 2) * θ) ^ 2 / 2) := by
        have h1 : 2 * (1 + K) ≤ 2 * (1 + A₀) * θ := by dsimp [K]; nlinarith [hθ_ge1]
        have h2 : 2 * (1 + A₀) * θ ≤ ((β' / 2) * θ) ^ 2 / 2 := by
          have hmul2 := (div_le_iff₀ (by positivity : 0 < (β' / 2) ^ 2)).mp (by linarith :
            16 * (1 + A₀) / (β' / 2) ^ 2 ≤ 2 * θ)
          nlinarith [hθ_pos]
        exact h1.trans (h2.trans (by linarith [Real.add_one_le_exp (((β' / 2) * θ) ^ 2 / 2)]))
      have hlog_le := Real.log_le_log (by positivity : 0 < 2 * (1 + K)) hexp1
      rw [Real.log_exp] at hlog_le; linarith
    linarith

/-- Lower bound on `hypercubeRadius S α` from any coordinate subset `S_idx` whose diagonal
variances are bounded below by `τ_sq`: for any `η ∈ (0, 1)`, there exists `M₀ ≥ 2` (depending only
on `c, C, η`) such that `M₀ ≤ S_idx.card` implies
`(1 - η) * √(2 * τ_sq * log |S_idx|) ≤ hypercubeRadius S α`. -/
theorem hypercubeRadius_ge_of_subset {c C : ℝ} (hc : 0 < c)
    {η : ℝ} (hη : η ∈ Set.Ioo 0 1) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian),
      (∀ i, hS.eigenvalues i ∈ Set.Icc c C) → ∀ {α : ℝ}, α ∈ Set.Ioo 0 (1 / 2) →
      ∀ (S_idx : Finset (Fin d)), M₀ ≤ S_idx.card → ∀ {τ_sq : ℝ}, (∀ j ∈ S_idx, τ_sq ≤ S j j) →
      (1 - η) * Real.sqrt (2 * τ_sq * Real.log (S_idx.card : ℝ)) ≤ hypercubeRadius S α := by
  obtain ⟨M₀, hM₀2, hcore⟩ := exists_nat_threshold_hypercube_core (C := C) hc hη
  refine ⟨M₀, hM₀2, fun {d} {S} hS heig {α} hα S_idx hm {τ_sq} hτ ↦ ?_⟩
  have hm2 : 2 ≤ S_idx.card := hM₀2.trans hm
  have hS_ne : S_idx.Nonempty := Finset.card_pos.mp (by omega)
  have hα01 : α ∈ Set.Ioo 0 1 := ⟨hα.1, hα.2.trans (by norm_num)⟩
  rcases le_or_gt τ_sq 0 with hτ0 | hτ_pos
  · have hm1 : (1 : ℝ) ≤ S_idx.card := by exact_mod_cast (by omega : 1 ≤ S_idx.card)
    rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Real.log_nonneg hm1)), mul_zero]
    exact hypercubeRadius_nonneg S hα01
  obtain ⟨hρ, hθ, _, hN_lb, hK, htail_lb⟩ := hcore S_idx.card hm
  have hlog_pos : 0 < Real.log (S_idx.card : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < S_idx.card))
  let ρ := 1 / Real.log (S_idx.card : ℝ)
  let θ := Real.sqrt (2 * (1 - η / 2) * Real.log (S_idx.card : ℝ))
  let K := 32 * Real.sqrt Real.pi * Real.exp 2 * θ
  have heig0 : ∀ i, hS.eigenvalues i ∈ Set.Icc 0 C := fun i ↦ ⟨hc.le.trans (heig i).1, (heig i).2⟩
  obtain ⟨T, hTS, hcard_T, hpair_S⟩ :=
    greedy_weakly_correlated_subset S_idx hS heig0 (div_pos hc hlog_pos)
  have hT_pos_real : 0 < (T.card : ℝ) := by
    have hfac_pos : 0 < 1 + C ^ 2 / (c / Real.log (S_idx.card : ℝ)) ^ 2 := by positivity
    have hS_pos_real : (0 : ℝ) < S_idx.card := by exact_mod_cast (by omega : 0 < S_idx.card)
    nlinarith
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by exact_mod_cast hT_pos_real)
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let u : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ (1 / Real.sqrt (S j j)) • A (EuclideanSpace.single j 1)
  obtain ⟨hu_norm, hinner_le, hcoord_eq⟩ := inner_toEuclideanCLM_sqrt_single hS hc heig
  have hpair_u : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → |⟪u i, u j⟫| ≤ ρ := fun i hi j hj hij ↦
    (hinner_le i j).trans ((div_le_div_of_nonneg_right (hpair_S i hi j hj hij) hc.le).trans_eq
      (by dsimp [ρ]; field_simp [hc.ne']))
  have hN : 1 ≤ (T.card : ℝ) * gaussianQ θ := by
    have hfac : 1 + C ^ 2 / (c / Real.log (S_idx.card : ℝ)) ^ 2 =
        1 + (C / c) ^ 2 * Real.log (S_idx.card : ℝ) ^ 2 := by field_simp [hc.ne', hlog_pos.ne']
    have hT_lb : (S_idx.card : ℝ) / (1 + (C / c) ^ 2 * Real.log (S_idx.card : ℝ) ^ 2) ≤
        (T.card : ℝ) := (div_le_iff₀' (by positivity)).mpr (hfac ▸ hcard_T)
    exact hN_lb.trans (mul_le_mul_of_nonneg_right hT_lb (gaussianQ_nonneg θ))
  have hPZ := stdGaussian_sup_inner_quantile_ge hT_ne u (fun j _ ↦ hu_norm j) hρ hpair_u hθ hN hα
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  have hK₀_nn :
      0 ≤ 8 * Real.sqrt Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 3) * Real.exp (ρ * θ ^ 2) := by
    positivity
  have hlog_mono :
      Real.log (2 * (1 + 8 * Real.sqrt Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 3) *
          Real.exp (ρ * θ ^ 2))) ≤
        Real.log (2 * (1 + K)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hsqrt_mono :
      Real.sqrt (2 * Real.log (2 * (1 + 8 * Real.sqrt Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 3) *
          Real.exp (ρ * θ ^ 2)))) ≤
        Real.sqrt (2 * Real.log (2 * (1 + K))) :=
    Real.sqrt_le_sqrt (by linarith)
  have htail_lb' :
      (1 - η) * Real.sqrt (2 * Real.log (S_idx.card : ℝ)) ≤
        θ - Real.sqrt (2 * Real.log (2 * (1 + 8 * Real.sqrt Real.pi *
            ((θ ^ 2 + 1) ^ 2 / θ ^ 3) * Real.exp (ρ * θ ^ 2)))) -
          Real.sqrt (2 * Real.log 4) := by
    linarith
  let M_u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ T.sup' hT_ne fun j ↦ |⟪u j, z⟫|
  have hM_meas : AEMeasurable M_u (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (Continuous.measurable (Continuous.finset_sup'_apply hT_ne fun j _ ↦
      continuous_abs.comp (continuous_const.inner continuous_id))).aemeasurable
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d), Real.sqrt τ_sq * M_u z ≤ ‖(A z).ofLp‖ := fun z ↦ by
    obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup' hT_ne (fun j ↦ |⟪u j, z⟫|)
    change Real.sqrt τ_sq * (T.sup' hT_ne fun k ↦ |⟪u k, z⟫|) ≤ ‖(A z).ofLp‖
    rw [hj_eq]
    have hcoord_le : |(A z).ofLp j| ≤ ‖(A z).ofLp‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (A z).ofLp j
    calc Real.sqrt τ_sq * |⟪u j, z⟫|
        ≤ Real.sqrt (S j j) * |⟪u j, z⟫| :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hτ j (hTS hj))) (abs_nonneg _)
      _ = |(A z).ofLp j| := (hcoord_eq j z).symm
      _ ≤ ‖(A z).ofLp‖ := hcoord_le
  have hAz_meas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖(A z).ofLp‖)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (continuous_norm.comp ((PiLp.continuous_ofLp 2 _).comp A.continuous)).measurable.aemeasurable
  have hquant_cmp :
      Real.sqrt τ_sq * ((stdGaussian (EuclideanSpace ℝ (Fin d))).map M_u).quantile (1 - α) ≤
        hypercubeRadius S α := by
    have hmono := quantileRV_mono_of_le (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (hM_meas.const_mul (Real.sqrt τ_sq)) hAz_meas hpt hα01
    have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ Real.sqrt τ_sq * M_u z) =
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).map M_u).map
          (fun x ↦ 0 + Real.sqrt τ_sq * x) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hM_meas]; simp [Function.comp_def]
    have _ : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin d))).map M_u) :=
      (Measure.isProbabilityMeasure_map_iff hM_meas).mpr inferInstance
    have haff : quantileRV (stdGaussian (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ Real.sqrt τ_sq * M_u z) α =
        Real.sqrt τ_sq * ((stdGaussian (EuclideanSpace ℝ (Fin d))).map M_u).quantile (1 - α) := by
      rw [quantileRV_def, hmap, quantile_map_affine_pos (Real.sqrt_pos.mpr hτ_pos)
        (sub_pos.mpr hα01.2) (sub_lt_self 1 hα01.1), zero_add]
    have hhy : hypercubeRadius S α =
        quantileRV (stdGaussian (EuclideanSpace ℝ (Fin d))) (fun z ↦ ‖(A z).ofLp‖) α := by
      have hf : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x.ofLp‖) :=
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x.ofLp‖).measurable
      rw [hypercubeRadius_def, quantileRV_def, quantileRV_def,
        multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
      congr 1
      rw [Measure.map_map hf
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable]
      rfl
    rwa [hhy, ← haff]
  have hsqrt_eq : Real.sqrt (2 * τ_sq * Real.log (S_idx.card : ℝ)) =
      Real.sqrt τ_sq * Real.sqrt (2 * Real.log (S_idx.card : ℝ)) := by
    rw [show 2 * τ_sq * Real.log (S_idx.card : ℝ) = τ_sq * (2 * Real.log (S_idx.card : ℝ)) by ring,
      Real.sqrt_mul hτ_pos.le]
  calc (1 - η) * Real.sqrt (2 * τ_sq * Real.log (S_idx.card : ℝ))
      = Real.sqrt τ_sq * ((1 - η) * Real.sqrt (2 * Real.log (S_idx.card : ℝ))) := by
        rw [hsqrt_eq]; ring
    _ ≤ Real.sqrt τ_sq * ((stdGaussian (EuclideanSpace ℝ (Fin d))).map M_u).quantile (1 - α) :=
        mul_le_mul_of_nonneg_left (htail_lb'.trans hPZ) (Real.sqrt_nonneg _)
    _ ≤ hypercubeRadius S α := hquant_cmp

/-- Specialization of `hypercubeRadius_ge_of_subset` on `Finset.univ` with `τ_sq = c`. -/
theorem hypercubeRadius_ge_univ {c C : ℝ} (hc : 0 < c) {η : ℝ} (hη : η ∈ Set.Ioo 0 1) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian),
      (∀ i, hS.eigenvalues i ∈ Set.Icc c C) → ∀ {α : ℝ}, α ∈ Set.Ioo 0 (1 / 2) → M₀ ≤ d →
      (1 - η) * Real.sqrt (2 * c * Real.log (d : ℝ)) ≤ hypercubeRadius S α ∧
        0 < hypercubeRadius S α := by
  obtain ⟨M₀, hM₀2, hsub⟩ := hypercubeRadius_ge_of_subset (C := C) hc hη
  refine ⟨M₀, hM₀2, fun {d} {S} hS heig {α} hα hd ↦ ?_⟩
  have hlb := hsub hS heig hα Finset.univ (by simpa using hd)
    (fun j _ ↦ (diag_mem_Icc_of_eigenvalues_mem_Icc hS heig j).1)
  simp only [Finset.card_univ, Fintype.card_fin] at hlb
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  exact ⟨hlb, (mul_pos (sub_pos.mpr hη.2)
    (Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.log_pos hd_gt1)))).trans_le hlb⟩

end Papers.arxiv_2105_09028

end
