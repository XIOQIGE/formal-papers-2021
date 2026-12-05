module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabrio Rizzuti, Tristan van Leeuwen,
   "WaRIance: wavefield reconstruction inversion with stochastic variable projection",
   arXiv:2112.10550, https://arxiv.org/abs/2112.10550. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2112_10550.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

/-!
# Stochastic Low-Rank Approximation, Woodbury Solver, and Algorithm 1 for WaRIance

Formalization of the stochastic variable-projection framework in Rizzuti and van Leeuwen (2021),
*WaRIance: wavefield reconstruction inversion with stochastic variable projection*
(`arXiv:2112.10550`), proving all results under standard Lean axioms.

## Main declarations

* **Stochastic Lagrangian and unbiasedness**: `stochasticLagrangianVec`,
  `stochasticLagrangianVec_def`, the real Gaussian outer-product identity
  `integral_outer_multivariateGaussian`, real unbiasedness `integral_stochasticLagrangianVec_real`,
  proper complex Gaussian unbiasedness `integral_stochasticLagrangianVec_complex`, and the
  constructive `Fin 2` counterexample and repair `exists_covrand1_diag_sigma_counterexample`.
* **Monte Carlo sketch**: `monteCarloSketch`, `monteCarloSketch_def`, `monteCarloSketch_apply`,
  `monteCarloSketch_mul_conjTranspose` (identifying `Z * Zᴴ` with `Matrix.sampleCovariance`),
  `stochasticLagrangianMat`, `stochasticLagrangianMat_def`, and empirical-mean identity
  `mean_stochasticLagrangianVec_eq_stochasticLagrangianMat`.
* **Woodbury solver**: `stochasticPerturbedCov_posDef` and `stochasticPerturbedCov_inv_woodbury`.
* **WaRIance gradient algorithm**: `WariAlgOutput`, `warianceAlgorithm1`,
  `warianceAlgorithm1_dZ_eq`, `warianceAlgorithm1_y_eq`, `warianceAlgorithm1_ubar_eq`,
  `warianceAlgorithm1_v_eq`, `warianceAlgorithm1_aug_eq`, and `warianceAlgorithm1_pdeSolveCount`.

## Source correspondence

Corresponds to `rizzuti_WaRIance.tex`, Section 4:
* `\label{eq:covrand2}`: `stochasticLagrangianVec`.
* `\label{eq:covrand1}`: `integral_outer_multivariateGaussian`,
  `integral_stochasticLagrangianVec_real`, `integral_stochasticLagrangianVec_complex`, and
  `exists_covrand1_diag_sigma_counterexample`.
* `\label{eq:WRImc}`: `monteCarloSketch`, `monteCarloSketch_mul_conjTranspose`,
  `mean_stochasticLagrangianVec_eq_stochasticLagrangianMat`.
* `\label{eq:WRIstochlr}`: `stochasticLagrangianMat`.
* `\label{eq:Woodbury}`: `stochasticPerturbedCov_posDef`, `stochasticPerturbedCov_inv_woodbury`.
* `\label{alg:WRIstochlr}`: `WariAlgOutput`, `warianceAlgorithm1`, `warianceAlgorithm1_dZ_eq`,
  `warianceAlgorithm1_y_eq`, `warianceAlgorithm1_ubar_eq`, `warianceAlgorithm1_v_eq`,
  `warianceAlgorithm1_aug_eq`, `warianceAlgorithm1_pdeSolveCount`.

## Formalization Notes

* **Covariance matrix in `\label{eq:covrand1}` and `\label{eq:WRImc}`**
  (`rizzuti_WaRIance.tex`, lines 112 and 117):
  The source paper writes $\Sigma_{\mathrm{q}} = \mathrm{diag}(\boldsymbol{\sigma}^2) =
  \mathbb{E}_{\mathbf{z}}[\mathbf{z}\mathbf{z}^*]$ with $\mathbf{z} \sim
  \mathcal{N}(\mathbf{0}, \mathrm{diag}\,\boldsymbol{\sigma})$ (and repeats
  $\mathbf{z}_i \sim \mathcal{N}(\mathbf{0}, \mathrm{diag}\,\boldsymbol{\sigma})$ in line 117),
  which has second moment $\mathrm{diag}(\boldsymbol{\sigma})$ rather than
  $\mathrm{diag}(\boldsymbol{\sigma}^2)$ unless $\sigma_i \in \{0, 1\}$. Algorithm 1 (line 133)
  states the intended distribution $\mathbf{z}_i \sim \mathcal{N}(\mathbf{0}, \Sigma_{\mathrm{q}})$
  with $\Sigma_{\mathrm{q}} = \mathrm{diag}(\boldsymbol{\sigma}^2)$. Theorem
  `exists_covrand1_diag_sigma_counterexample` constructs an explicit counterexample on `Fin 2`
  with $\boldsymbol{\sigma} = (2, 2)$ where $\mathcal{N}(\mathbf{0}, \mathrm{diag}\,
  \boldsymbol{\sigma})$ gives expected stochastic Lagrangian $-3 \neq -5$, and proves that drawing
  $\mathbf{z} \sim \mathcal{N}(\mathbf{0}, \Sigma_{\mathrm{q}})$ restores exact unbiasedness.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Elementwise

namespace Papers.arxiv_2112_10550

/-! ### 1. Stochastic Lagrangian and unbiasedness -/

section StochasticLagrangian

/-- Stochastic rank-one Lagrangian associated with a single source perturbation vector `z`. -/
noncomputable def stochasticLagrangianVec {𝕜 : Type*} [RCLike 𝕜]
    {nd nu : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu)
    (y : EuclideanSpace 𝕜 nd) (z : EuclideanSpace 𝕜 nu) : ℝ :=
  RCLike.re ⟪y, dataResidual d R A q⟫_𝕜 -
    (1 / 2 : ℝ) *
      weightedNormSq (perturbedCov Sd R A (vecMulVec z.ofLp (star z.ofLp)))⁻¹ y

/-- Definitional unfolding of `stochasticLagrangianVec`. -/
theorem stochasticLagrangianVec_def {𝕜 : Type*} [RCLike 𝕜]
    {nd nu : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu)
    (y : EuclideanSpace 𝕜 nd) (z : EuclideanSpace 𝕜 nu) :
    stochasticLagrangianVec Sd R A d q y z =
      RCLike.re ⟪y, dataResidual d R A q⟫_𝕜 -
        (1 / 2 : ℝ) *
          weightedNormSq (perturbedCov Sd R A (vecMulVec z.ofLp (star z.ofLp)))⁻¹ y :=
  (rfl)

private lemma memLp_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    MemLp (fun z : EuclideanSpace ℝ ι ↦ z i) 2 (multivariateGaussian μ S) := by
  rw [← EuclideanSpace.coe_proj]
  exact IsGaussian.memLp_dual _ (EuclideanSpace.proj i) 2 (by norm_num)

private lemma integrable_eval_mul_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ z i * z j) (multivariateGaussian μ S) :=
  (memLp_eval_multivariateGaussian μ S i).integrable_mul
    (memLp_eval_multivariateGaussian μ S j)

private lemma integral_eval_mul_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    ∫ z : EuclideanSpace ℝ ι, z i * z j ∂(multivariateGaussian 0 S) = S i j := by
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hi : MemLp (fun z : EuclideanSpace ℝ ι ↦ z i) 2 γ :=
    memLp_eval_multivariateGaussian 0 S i
  have hj : MemLp (fun z : EuclideanSpace ℝ ι ↦ z j) 2 γ :=
    memLp_eval_multivariateGaussian 0 S j
  have hcov : cov[fun z : EuclideanSpace ℝ ι ↦ z i, fun z : EuclideanSpace ℝ ι ↦ z j; γ] =
      S i j :=
    covariance_eval_multivariateGaussian hS i j
  rw [covariance_eq_sub hi hj] at hcov
  have hint_coord : ∀ k : ι, Integrable (fun z : EuclideanSpace ℝ ι ↦ z k) γ :=
    fun k ↦ (memLp_eval_multivariateGaussian 0 S k).integrable one_le_two
  have hmean_i : (∫ z : EuclideanSpace ℝ ι, z i ∂γ) = 0 := by
    rw [← eval_integral_piLp hint_coord, integral_id_multivariateGaussian]
    rfl
  have hmean_j : (∫ z : EuclideanSpace ℝ ι, z j ∂γ) = 0 := by
    rw [← eval_integral_piLp hint_coord, integral_id_multivariateGaussian]
    rfl
  change (∫ z : EuclideanSpace ℝ ι, z i * z j ∂γ) -
    (∫ z : EuclideanSpace ℝ ι, z i ∂γ) * (∫ z : EuclideanSpace ℝ ι, z j ∂γ) = S i j at hcov
  rw [hmean_i, hmean_j, mul_zero, sub_zero] at hcov
  exact hcov

/-- Centered real multivariate Gaussian vectors have second moment matrix `E[z zᵀ] = Sq`. -/
theorem integral_outer_multivariateGaussian {nu : Type*} [Fintype nu] [DecidableEq nu]
    {Sq : Matrix nu nu ℝ} (hSq : Sq.PosSemidef) :
    ∫ z, vecMulVec z.ofLp z.ofLp
      ∂(ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ nu) Sq) = Sq := by
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ nu) Sq
  ext i j
  have hint_row : ∀ r : nu, Integrable (fun z : EuclideanSpace ℝ nu ↦ fun c ↦ z r * z c) γ :=
    fun r ↦ integrable_pi_iff.mpr fun c ↦ integrable_eval_mul_eval_multivariateGaussian 0 Sq r c
  change (∫ z : EuclideanSpace ℝ nu, (fun r c ↦ z r * z c) ∂γ) i j = Sq i j
  rw [eval_integral hint_row i,
    eval_integral (fun c ↦ integrable_eval_mul_eval_multivariateGaussian 0 Sq i c) j]
  exact integral_eval_mul_eval_multivariateGaussian hSq i j

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma re_inner_perturbedCov_eq_sum {𝕜 : Type*} [RCLike 𝕜]
    {nd nu : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (M : Matrix nu nu 𝕜) (y : EuclideanSpace 𝕜 nd) :
    RCLike.re ⟪y, (perturbedCov Sd R A M).toEuclideanLin y⟫_𝕜 =
      RCLike.re ⟪y, Sd.toEuclideanLin y⟫_𝕜 +
        ∑ i : nu, ∑ j : nu,
          RCLike.re (((star y.ofLp ᵥ* forwardOp R A) i) *
            ((forwardOp R A)ᴴ *ᵥ y.ofLp) j * M i j) := by
  rw [perturbedCov_def, Matrix.toEuclideanLin, map_add (Matrix.toLpLin 2 2),
    LinearMap.add_apply, inner_add_right, map_add]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    dotProduct_comm]
  have hquad : star y.ofLp ⬝ᵥ ((forwardOp R A * M * (forwardOp R A)ᴴ) *ᵥ y.ofLp) =
      ∑ i : nu, ∑ j : nu,
        ((star y.ofLp ᵥ* forwardOp R A) i) * ((forwardOp R A)ᴴ *ᵥ y.ofLp) j * M i j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply]
    have h1 : ∀ a : nd, star (y.ofLp a) *
        ∑ b : nd, (∑ i : nu, (∑ j : nu, forwardOp R A a j * M j i) * (forwardOp R A)ᴴ i b) *
          y.ofLp b =
        ∑ i : nu, ∑ b : nd, ∑ j : nu,
          star (y.ofLp a) * forwardOp R A a i * M i j * (forwardOp R A)ᴴ j b * y.ofLp b := by
      intro a
      rw [Finset.mul_sum]
      have h1' : ∑ b : nd, star (y.ofLp a) *
          ((∑ i : nu, (∑ j : nu, forwardOp R A a j * M j i) * (forwardOp R A)ᴴ i b) * y.ofLp b) =
          ∑ b : nd, ∑ i : nu, ∑ j : nu,
            star (y.ofLp a) * forwardOp R A a i * M i j * (forwardOp R A)ᴴ j b * y.ofLp b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        have h1'' : ∑ i : nu, star (y.ofLp a) *
            ((∑ j : nu, forwardOp R A a j * M j i) * (forwardOp R A)ᴴ i b * y.ofLp b) =
            ∑ i : nu, ∑ j : nu,
              star (y.ofLp a) * forwardOp R A a j * M j i * (forwardOp R A)ᴴ i b * y.ofLp b := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [h1'', Finset.sum_comm]
      rw [h1', Finset.sum_comm]
    trans ∑ a : nd, ∑ i : nu, ∑ b : nd, ∑ j : nu,
      star (y.ofLp a) * forwardOp R A a i * M i j * (forwardOp R A)ᴴ j b * y.ofLp b
    · exact Finset.sum_congr rfl fun a _ ↦ h1 a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : ∀ a : nd, ∑ b : nd, ∑ j : nu,
        star (y.ofLp a) * forwardOp R A a i * M i j * (forwardOp R A)ᴴ j b * y.ofLp b =
        ∑ j : nu, ∑ b : nd,
          star (y.ofLp a) * forwardOp R A a i * M i j * (forwardOp R A)ᴴ j b * y.ofLp b :=
      fun _ ↦ Finset.sum_comm
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Pi.star_apply]
    ring
  rw [hquad]
  change RCLike.reLm (∑ i, ∑ j,
    ((star y.ofLp ᵥ* forwardOp R A) i) * ((forwardOp R A)ᴴ *ᵥ y.ofLp) j * M i j) = _
  rw [map_sum RCLike.reLm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact map_sum RCLike.reLm _ Finset.univ

/-- Unbiasedness of the stochastic Lagrangian under a centered real Gaussian source perturbation
`z ~ N(0, Sq)`: `E_z[L(m, y; z)] = L(m, y)`. -/
theorem integral_stochasticLagrangianVec_real
    {nd nu : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    {Sd : Matrix nd nd ℝ} {Sq : Matrix nu nu ℝ}
    (hSd : Sd.PosDef) (hSq : Sq.PosSemidef)
    (R : Matrix nd nu ℝ) (A : Matrix nu nu ℝ)
    (d : EuclideanSpace ℝ nd) (q : EuclideanSpace ℝ nu)
    (y : EuclideanSpace ℝ nd) :
    ∫ z, stochasticLagrangianVec Sd R A d q y z
      ∂(ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ nu) Sq) =
      RCLike.re ⟪y, dataResidual d R A q⟫_ℝ -
        (1 / 2 : ℝ) * weightedNormSq (perturbedCov Sd R A Sq)⁻¹ y := by
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ nu) Sq
  have hunit_rank1 : ∀ z : EuclideanSpace ℝ nu,
      IsUnit (perturbedCov Sd R A (vecMulVec z.ofLp (star z.ofLp))) := fun z ↦
    perturbedCov_isUnit Sd R A _ hSd (Matrix.posSemidef_vecMulVec_self_star z.ofLp)
  have hunit_Sq : IsUnit (perturbedCov Sd R A Sq) :=
    perturbedCov_isUnit Sd R A Sq hSd hSq
  have hrew : (fun z : EuclideanSpace ℝ nu ↦ stochasticLagrangianVec Sd R A d q y z) =
      fun z ↦ (RCLike.re ⟪y, dataResidual d R A q⟫_ℝ -
        (1 / 2 : ℝ) * RCLike.re ⟪y, Sd.toEuclideanLin y⟫_ℝ) -
        (1 / 2 : ℝ) * ∑ i : nu, ∑ j : nu,
          ((star y.ofLp ᵥ* forwardOp R A) i) * ((forwardOp R A)ᴴ *ᵥ y.ofLp) j *
            (z i * z j) := by
    ext z
    rw [stochasticLagrangianVec_def, weightedNormSq_inv_eq (hunit_rank1 z),
      re_inner_perturbedCov_eq_sum Sd R A _ y]
    simp only [RCLike.re_to_real, vecMulVec_apply, star_trivial]
    ring
  have hint_inner : ∀ i : nu, Integrable
      (fun z : EuclideanSpace ℝ nu ↦ ∑ j : nu,
        ((star y.ofLp ᵥ* forwardOp R A) i) * ((forwardOp R A)ᴴ *ᵥ y.ofLp) j *
          (z i * z j)) γ := fun i ↦
    integrable_finset_sum' Finset.univ fun j _ ↦
      (integrable_eval_mul_eval_multivariateGaussian 0 Sq i j).const_mul _
  have hint_sum : Integrable
      (fun z : EuclideanSpace ℝ nu ↦ ∑ i : nu, ∑ j : nu,
        ((star y.ofLp ᵥ* forwardOp R A) i) * ((forwardOp R A)ᴴ *ᵥ y.ofLp) j *
          (z i * z j)) γ :=
    integrable_finset_sum' Finset.univ fun i _ ↦ hint_inner i
  rw [hrew, integral_sub (integrable_const _) (hint_sum.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finset_sum' Finset.univ fun i _ ↦ hint_inner i]
  have hdouble : (∑ i : nu,
      ∫ z : EuclideanSpace ℝ nu, ∑ j : nu,
        ((star y.ofLp ᵥ* forwardOp R A) i) * ((forwardOp R A)ᴴ *ᵥ y.ofLp) j *
          (z i * z j) ∂γ) =
      ∑ i : nu, ∑ j : nu,
        ((star y.ofLp ᵥ* forwardOp R A) i) * ((forwardOp R A)ᴴ *ᵥ y.ofLp) j * Sq i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum' Finset.univ fun j _ ↦
      (integrable_eval_mul_eval_multivariateGaussian 0 Sq i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_eval_mul_eval_multivariateGaussian hSq i j]
  rw [hdouble, weightedNormSq_inv_eq hunit_Sq, re_inner_perturbedCov_eq_sum Sd R A Sq y]
  simp only [RCLike.re_to_real]
  ring

private lemma complexCoordProd_eq_split {nu : Type*} [Fintype nu] (i j : nu) (z : nu → ℂ) :
    z i * star (z j) =
      (((TauCeti.complexToRealEuclidean nu z (Sum.inl i) *
          TauCeti.complexToRealEuclidean nu z (Sum.inl j) +
        TauCeti.complexToRealEuclidean nu z (Sum.inr i) *
          TauCeti.complexToRealEuclidean nu z (Sum.inr j) : ℝ) : ℂ) +
       ((TauCeti.complexToRealEuclidean nu z (Sum.inr i) *
          TauCeti.complexToRealEuclidean nu z (Sum.inl j) -
        TauCeti.complexToRealEuclidean nu z (Sum.inl i) *
          TauCeti.complexToRealEuclidean nu z (Sum.inr j) : ℝ) : ℂ) * Complex.I) := by
  simp only [TauCeti.complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr, Complex.star_def]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
  · simp [Complex.mul_re, Complex.mul_im]
    ring

private lemma properComplexGaussian_coord_integrable {nu : Type*} [Fintype nu] [DecidableEq nu]
    (Sq : Matrix nu nu ℂ) (i j : nu) :
    Integrable (fun z : nu → ℂ ↦ z i * star (z j))
      (TauCeti.Probability.properComplexGaussianMeasure (0 : nu → ℂ) Sq) := by
  let μc := TauCeti.Probability.properComplexGaussianMeasure (0 : nu → ℂ) Sq
  let μr := multivariateGaussian (0 : EuclideanSpace ℝ (nu ⊕ nu))
    (TauCeti.Probability.complexGaussianRealCovariance Sq)
  have hmap : μc.map (TauCeti.complexToRealEuclidean nu) = μr := by
    simp [μc, μr]
  have hemb : MeasurableEmbedding (TauCeti.complexToRealEuclidean nu) :=
    (TauCeti.complexToRealEuclidean nu).toHomeomorph.measurableEmbedding
  have h1 : Integrable (fun x : EuclideanSpace ℝ (nu ⊕ nu) ↦
      x (Sum.inl i) * x (Sum.inl j) + x (Sum.inr i) * x (Sum.inr j)) μr :=
    (integrable_eval_mul_eval_multivariateGaussian _ _ _ _).add
      (integrable_eval_mul_eval_multivariateGaussian _ _ _ _)
  have h2 : Integrable (fun x : EuclideanSpace ℝ (nu ⊕ nu) ↦
      x (Sum.inr i) * x (Sum.inl j) - x (Sum.inl i) * x (Sum.inr j)) μr :=
    (integrable_eval_mul_eval_multivariateGaussian _ _ _ _).sub
      (integrable_eval_mul_eval_multivariateGaussian _ _ _ _)
  have hg : Integrable (fun x : EuclideanSpace ℝ (nu ⊕ nu) ↦
      (((x (Sum.inl i) * x (Sum.inl j) + x (Sum.inr i) * x (Sum.inr j) : ℝ) : ℂ) +
       ((x (Sum.inr i) * x (Sum.inl j) - x (Sum.inl i) * x (Sum.inr j) : ℝ) : ℂ) *
         Complex.I)) (μc.map (TauCeti.complexToRealEuclidean nu)) := by
    rw [hmap]
    exact (Complex.ofRealCLM.integrable_comp h1).add
      ((Complex.ofRealCLM.integrable_comp h2).mul_const Complex.I)
  have hcomp : (fun z : nu → ℂ ↦ z i * star (z j)) =
      (fun x : EuclideanSpace ℝ (nu ⊕ nu) ↦
        (((x (Sum.inl i) * x (Sum.inl j) + x (Sum.inr i) * x (Sum.inr j) : ℝ) : ℂ) +
         ((x (Sum.inr i) * x (Sum.inl j) - x (Sum.inl i) * x (Sum.inr j) : ℝ) : ℂ) *
           Complex.I)) ∘ TauCeti.complexToRealEuclidean nu := by
    ext z
    exact complexCoordProd_eq_split i j z
  rw [hcomp]
  exact hemb.integrable_map_iff.mp hg

private lemma integral_properComplexGaussian_coord {nu : Type*} [Fintype nu] [DecidableEq nu]
    {Sq : Matrix nu nu ℂ} (hSq : Sq.PosSemidef) (i j : nu) :
    ∫ z : nu → ℂ, z i * star (z j)
      ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : nu → ℂ) Sq) = Sq i j := by
  let μc := TauCeti.Probability.properComplexGaussianMeasure (0 : nu → ℂ) Sq
  let Cr := TauCeti.Probability.complexGaussianRealCovariance Sq
  let μr := multivariateGaussian (0 : EuclideanSpace ℝ (nu ⊕ nu)) Cr
  have hCr : Cr.PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff Sq).mpr hSq
  have hmap : μc.map (TauCeti.complexToRealEuclidean nu) = μr := by
    simp [μc, μr, Cr]
  have h1 : Integrable (fun x : EuclideanSpace ℝ (nu ⊕ nu) ↦
      x (Sum.inl i) * x (Sum.inl j) + x (Sum.inr i) * x (Sum.inr j)) μr :=
    (integrable_eval_mul_eval_multivariateGaussian _ _ _ _).add
      (integrable_eval_mul_eval_multivariateGaussian _ _ _ _)
  have h2 : Integrable (fun x : EuclideanSpace ℝ (nu ⊕ nu) ↦
      x (Sum.inr i) * x (Sum.inl j) - x (Sum.inl i) * x (Sum.inr j)) μr :=
    (integrable_eval_mul_eval_multivariateGaussian _ _ _ _).sub
      (integrable_eval_mul_eval_multivariateGaussian _ _ _ _)
  have h1c : Integrable (fun x : EuclideanSpace ℝ (nu ⊕ nu) ↦
      ((x (Sum.inl i) * x (Sum.inl j) + x (Sum.inr i) * x (Sum.inr j) : ℝ) : ℂ)) μr :=
    Complex.ofRealCLM.integrable_comp h1
  have h2c : Integrable (fun x : EuclideanSpace ℝ (nu ⊕ nu) ↦
      ((x (Sum.inr i) * x (Sum.inl j) - x (Sum.inl i) * x (Sum.inr j) : ℝ) : ℂ)) μr :=
    Complex.ofRealCLM.integrable_comp h2
  have hof1 : ∫ a : EuclideanSpace ℝ (nu ⊕ nu),
      ((a (Sum.inl i) * a (Sum.inl j) + a (Sum.inr i) * a (Sum.inr j) : ℝ) : ℂ) ∂μr =
      ((∫ a : EuclideanSpace ℝ (nu ⊕ nu),
        a (Sum.inl i) * a (Sum.inl j) + a (Sum.inr i) * a (Sum.inr j) ∂μr : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm h1
  have hof2 : ∫ a : EuclideanSpace ℝ (nu ⊕ nu),
      ((a (Sum.inr i) * a (Sum.inl j) - a (Sum.inl i) * a (Sum.inr j) : ℝ) : ℂ) ∂μr =
      ((∫ a : EuclideanSpace ℝ (nu ⊕ nu),
        a (Sum.inr i) * a (Sum.inl j) - a (Sum.inl i) * a (Sum.inr j) ∂μr : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm h2
  have hmap_int : ∫ x : EuclideanSpace ℝ (nu ⊕ nu),
      (((x (Sum.inl i) * x (Sum.inl j) + x (Sum.inr i) * x (Sum.inr j) : ℝ) : ℂ) +
       ((x (Sum.inr i) * x (Sum.inl j) - x (Sum.inl i) * x (Sum.inr j) : ℝ) : ℂ) *
         Complex.I) ∂(μc.map (TauCeti.complexToRealEuclidean nu)) =
      ∫ z : nu → ℂ, z i * star (z j) ∂μc := by
    rw [integral_map (TauCeti.complexToRealEuclidean nu).continuous.aemeasurable (by fun_prop)]
    simp_rw [← complexCoordProd_eq_split i j]
  rw [← hmap_int, hmap, integral_add h1c (h2c.mul_const Complex.I),
    integral_mul_const, hof1, hof2,
    integral_add (integrable_eval_mul_eval_multivariateGaussian _ _ _ _)
      (integrable_eval_mul_eval_multivariateGaussian _ _ _ _),
    integral_sub (integrable_eval_mul_eval_multivariateGaussian _ _ _ _)
      (integrable_eval_mul_eval_multivariateGaussian _ _ _ _),
    integral_eval_mul_eval_multivariateGaussian hCr (Sum.inl i) (Sum.inl j),
    integral_eval_mul_eval_multivariateGaussian hCr (Sum.inr i) (Sum.inr j),
    integral_eval_mul_eval_multivariateGaussian hCr (Sum.inr i) (Sum.inl j),
    integral_eval_mul_eval_multivariateGaussian hCr (Sum.inl i) (Sum.inr j)]
  apply Complex.ext
  · simp [Cr]
  · simp [Cr]
    ring

/-- Unbiasedness of the stochastic Lagrangian under a centered proper complex Gaussian source
perturbation `z ~ CN(0, Sq)`: `E_z[L(m, y; z)] = L(m, y)`. -/
theorem integral_stochasticLagrangianVec_complex
    {nd nu : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    {Sd : Matrix nd nd ℂ} {Sq : Matrix nu nu ℂ}
    (hSd : Sd.PosDef) (hSq : Sq.PosSemidef)
    (R : Matrix nd nu ℂ) (A : Matrix nu nu ℂ)
    (d : EuclideanSpace ℂ nd) (q : EuclideanSpace ℂ nu)
    (y : EuclideanSpace ℂ nd) :
    ∫ z, stochasticLagrangianVec Sd R A d q y (WithLp.toLp 2 z)
      ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : nu → ℂ) Sq) =
      RCLike.re ⟪y, dataResidual d R A q⟫_ℂ -
        (1 / 2 : ℝ) * weightedNormSq (perturbedCov Sd R A Sq)⁻¹ y := by
  let μc := TauCeti.Probability.properComplexGaussianMeasure (0 : nu → ℂ) Sq
  have hunit_rank1 : ∀ z : nu → ℂ,
      IsUnit (perturbedCov Sd R A (vecMulVec (WithLp.toLp 2 z).ofLp
        (star (WithLp.toLp 2 z).ofLp))) := fun z ↦
    perturbedCov_isUnit Sd R A _ hSd (Matrix.posSemidef_vecMulVec_self_star _)
  have hunit_Sq : IsUnit (perturbedCov Sd R A Sq) :=
    perturbedCov_isUnit Sd R A Sq hSd hSq
  have hrew : (fun z : nu → ℂ ↦ stochasticLagrangianVec Sd R A d q y (WithLp.toLp 2 z)) =
      fun z ↦ (RCLike.re ⟪y, dataResidual d R A q⟫_ℂ -
        (1 / 2 : ℝ) * RCLike.re ⟪y, Sd.toEuclideanLin y⟫_ℂ) -
        (1 / 2 : ℝ) * ∑ i : nu, ∑ j : nu,
          Complex.re (((star y.ofLp ᵥ* forwardOp R A) i) *
            ((forwardOp R A)ᴴ *ᵥ y.ofLp) j * (z i * star (z j))) := by
    ext z
    rw [stochasticLagrangianVec_def, weightedNormSq_inv_eq (hunit_rank1 z),
      re_inner_perturbedCov_eq_sum Sd R A _ y]
    simp only [RCLike.re_to_complex, vecMulVec_apply, Pi.star_apply]
    ring
  have hterm_int : ∀ i j : nu, Integrable
      (fun z : nu → ℂ ↦ Complex.re (((star y.ofLp ᵥ* forwardOp R A) i) *
        ((forwardOp R A)ᴴ *ᵥ y.ofLp) j * (z i * star (z j)))) μc := fun i j ↦
    Complex.reCLM.integrable_comp
      ((properComplexGaussian_coord_integrable Sq i j).const_mul _)
  have hint_inner : ∀ i : nu, Integrable
      (fun z : nu → ℂ ↦ ∑ j : nu,
        Complex.re (((star y.ofLp ᵥ* forwardOp R A) i) *
          ((forwardOp R A)ᴴ *ᵥ y.ofLp) j * (z i * star (z j)))) μc := fun i ↦
    integrable_finset_sum' Finset.univ fun j _ ↦ hterm_int i j
  have hint_sum : Integrable
      (fun z : nu → ℂ ↦ ∑ i : nu, ∑ j : nu,
        Complex.re (((star y.ofLp ᵥ* forwardOp R A) i) *
          ((forwardOp R A)ᴴ *ᵥ y.ofLp) j * (z i * star (z j)))) μc :=
    integrable_finset_sum' Finset.univ fun i _ ↦ hint_inner i
  rw [hrew, integral_sub (integrable_const _) (hint_sum.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finset_sum' Finset.univ fun i _ ↦ hint_inner i]
  have hdouble : (∑ i : nu,
      ∫ z : nu → ℂ, ∑ j : nu,
        Complex.re (((star y.ofLp ᵥ* forwardOp R A) i) *
          ((forwardOp R A)ᴴ *ᵥ y.ofLp) j * (z i * star (z j))) ∂μc) =
      ∑ i : nu, ∑ j : nu,
        Complex.re (((star y.ofLp ᵥ* forwardOp R A) i) *
          ((forwardOp R A)ᴴ *ᵥ y.ofLp) j * Sq i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum' Finset.univ fun j _ ↦ hterm_int i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ∫ z : nu → ℂ, Complex.reCLM (((star y.ofLp ᵥ* forwardOp R A) i) *
        ((forwardOp R A)ᴴ *ᵥ y.ofLp) j * (z i * star (z j))) ∂μc =
      Complex.reCLM (((star y.ofLp ᵥ* forwardOp R A) i) *
        ((forwardOp R A)ᴴ *ᵥ y.ofLp) j * Sq i j)
    rw [Complex.reCLM.integral_comp_comm
        ((properComplexGaussian_coord_integrable Sq i j).const_mul _),
      integral_const_mul, integral_properComplexGaussian_coord hSq i j]
  rw [hdouble, weightedNormSq_inv_eq hunit_Sq, re_inner_perturbedCov_eq_sum Sd R A Sq y]
  simp only [RCLike.re_to_complex]
  ring

/-- Counterexample and repair for the Gaussian covariance typo in the stochastic source sketch:
on `Fin 2` over `ℝ` with `σ = ![2, 2]`, `Sq = diag(σ^2) = diag(4, 4)`, `S_bad = diag(σ) =
diag(2, 2)`, `R = 1`, `A = 1`, `Sd = 1`, `d = 0`, `q = 0`, and `y = ![1, 1]`, sampling
`z ~ N(0, S_bad)` yields expected stochastic Lagrangian `-3 ≠ -5`, whereas sampling
`z ~ N(0, Sq)` restores exact unbiasedness (`-5 = -5`). -/
theorem exists_covrand1_diag_sigma_counterexample :
    ∃ (σ : Fin 2 → ℝ) (Sq S_bad : Matrix (Fin 2) (Fin 2) ℝ)
      (y : EuclideanSpace ℝ (Fin 2)),
      Sq = Matrix.diagonal (fun i ↦ σ i ^ 2) ∧
      S_bad = Matrix.diagonal σ ∧
      Sq.PosDef ∧
      S_bad.PosDef ∧
      Sq ≠ S_bad ∧
      (∫ z, stochasticLagrangianVec (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 y z
        ∂(ProbabilityTheory.multivariateGaussian 0 S_bad)) ≠
        RCLike.re ⟪y, dataResidual (0 : EuclideanSpace ℝ (Fin 2))
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0⟫_ℝ -
          (1 / 2 : ℝ) * weightedNormSq
            (perturbedCov (1 : Matrix (Fin 2) (Fin 2) ℝ)
              (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) Sq)⁻¹ y ∧
      (∫ z, stochasticLagrangianVec (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 y z
        ∂(ProbabilityTheory.multivariateGaussian 0 Sq)) =
        RCLike.re ⟪y, dataResidual (0 : EuclideanSpace ℝ (Fin 2))
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0⟫_ℝ -
          (1 / 2 : ℝ) * weightedNormSq
            (perturbedCov (1 : Matrix (Fin 2) (Fin 2) ℝ)
              (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) Sq)⁻¹ y := by
  let σ : Fin 2 → ℝ := ![2, 2]
  let Sq : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ σ i ^ 2)
  let S_bad : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal σ
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hSq_pd : Sq.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num [Sq, σ]
  have hS_bad_pd : S_bad.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num [S_bad, σ]
  have hne_mat : Sq ≠ S_bad := by
    intro h
    have h00 : Sq 0 0 = S_bad 0 0 := congrFun (congrFun h 0) 0
    norm_num [Sq, S_bad, σ] at h00
  have hSd_pd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have h_eval : ∀ (C : Matrix (Fin 2) (Fin 2) ℝ), C.PosSemidef →
      RCLike.re ⟪y, dataResidual (0 : EuclideanSpace ℝ (Fin 2))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0⟫_ℝ -
        (1 / 2 : ℝ) * weightedNormSq
          (perturbedCov (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) C)⁻¹ y =
        -(1 / 2 : ℝ) * (y.ofLp ⬝ᵥ ((1 + C) *ᵥ y.ofLp)) := by
    intro C hC
    have hunit : IsUnit (perturbedCov (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) C) :=
      perturbedCov_isUnit 1 1 1 C hSd_pd hC
    have hres : dataResidual (0 : EuclideanSpace ℝ (Fin 2))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 0 := by
      simp [dataResidual_def]
    have hcov : perturbedCov (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) C = 1 + C := by
      simp [perturbedCov_def, forwardOp_def]
    rw [hres, inner_zero_right, map_zero, zero_sub, weightedNormSq_inv_eq hunit, hcov,
      RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, dotProduct_comm, star_trivial]
    ring
  refine ⟨σ, Sq, S_bad, y, rfl, rfl, hSq_pd, hS_bad_pd, hne_mat, ?_, ?_⟩
  · rw [integral_stochasticLagrangianVec_real hSd_pd hS_bad_pd.posSemidef,
      h_eval S_bad hS_bad_pd.posSemidef, h_eval Sq hSq_pd.posSemidef]
    norm_num [y, Sq, S_bad, σ, Fin.sum_univ_two, dotProduct, Matrix.mulVec]
  · exact integral_stochasticLagrangianVec_real hSd_pd hSq_pd.posSemidef 1 1 0 0 y

end StochasticLagrangian

/-! ### 2. Monte Carlo sketch -/

section MonteCarloSketch

/-- Normalized Monte Carlo sketch matrix `Z = [z_1, ..., z_r] / sqrt(r)` whose columns are the
scaled random source realizations. -/
noncomputable def monteCarloSketch {𝕜 : Type*} [RCLike 𝕜] {nu ι : Type*} [Fintype ι]
    (z : ι → EuclideanSpace 𝕜 nu) : Matrix nu ι 𝕜 :=
  Matrix.of fun i k ↦ ((1 / Real.sqrt (Fintype.card ι : ℝ) : ℝ) : 𝕜) * z k i

/-- Definitional unfolding of `monteCarloSketch`. -/
theorem monteCarloSketch_def {𝕜 : Type*} [RCLike 𝕜] {nu ι : Type*} [Fintype ι]
    (z : ι → EuclideanSpace 𝕜 nu) :
    monteCarloSketch z =
      Matrix.of fun i k ↦ ((1 / Real.sqrt (Fintype.card ι : ℝ) : ℝ) : 𝕜) * z k i :=
  (rfl)

/-- Entrywise evaluation of `monteCarloSketch`. -/
@[simp]
theorem monteCarloSketch_apply {𝕜 : Type*} [RCLike 𝕜] {nu ι : Type*} [Fintype ι]
    (z : ι → EuclideanSpace 𝕜 nu) (i : nu) (k : ι) :
    monteCarloSketch z i k = ((1 / Real.sqrt (Fintype.card ι : ℝ) : ℝ) : 𝕜) * z k i :=
  (rfl)

/-- For any nonempty sample `z : ι → EuclideanSpace 𝕜 nu`, the outer product `Z * Zᴴ` of the
Monte Carlo sketch equals the sample covariance `Matrix.sampleCovariance` of the sample matrix. -/
theorem monteCarloSketch_mul_conjTranspose {𝕜 : Type*} [RCLike 𝕜]
    {nu ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → EuclideanSpace 𝕜 nu) :
    monteCarloSketch z * (monteCarloSketch z)ᴴ =
      Matrix.sampleCovariance (Matrix.of fun i k ↦ z k i) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.sampleCovariance_apply, RCLike.real_smul_eq_coe_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [monteCarloSketch_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    star_mul', RCLike.star_def, RCLike.conj_ofReal]
  have hmul : ((1 / Real.sqrt (Fintype.card ι : ℝ) : ℝ) : 𝕜) * z k i *
      (((1 / Real.sqrt (Fintype.card ι : ℝ) : ℝ) : 𝕜) * (starRingEnd 𝕜) (z k j)) =
      (((1 / Real.sqrt (Fintype.card ι : ℝ)) *
        (1 / Real.sqrt (Fintype.card ι : ℝ)) : ℝ) : 𝕜) *
        (z k i * (starRingEnd 𝕜) (z k j)) := by
    rw [RCLike.ofReal_mul]
    ring
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt : (1 / Real.sqrt (Fintype.card ι : ℝ)) * (1 / Real.sqrt (Fintype.card ι : ℝ)) =
      1 / (Fintype.card ι : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hcard_pos.le]
  rw [hmul, hsqrt]

/-- Sketch-approximated stochastic Lagrangian `L(m, y; Z)` formed from a sketch matrix `Z`. -/
noncomputable def stochasticLagrangianMat {𝕜 : Type*} [RCLike 𝕜]
    {nd nu ι : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu] [Fintype ι]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu)
    (y : EuclideanSpace 𝕜 nd) (Z : Matrix nu ι 𝕜) : ℝ :=
  RCLike.re ⟪y, dataResidual d R A q⟫_𝕜 -
    (1 / 2 : ℝ) * weightedNormSq (perturbedCov Sd R A (Z * Zᴴ))⁻¹ y

/-- Definitional unfolding of `stochasticLagrangianMat`. -/
theorem stochasticLagrangianMat_def {𝕜 : Type*} [RCLike 𝕜]
    {nd nu ι : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu] [Fintype ι]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu)
    (y : EuclideanSpace 𝕜 nd) (Z : Matrix nu ι 𝕜) :
    stochasticLagrangianMat Sd R A d q y Z =
      RCLike.re ⟪y, dataResidual d R A q⟫_𝕜 -
        (1 / 2 : ℝ) * weightedNormSq (perturbedCov Sd R A (Z * Zᴴ))⁻¹ y :=
  (rfl)

/-- The empirical average `(1 / r) ∑_k L(m, y; z_k)` of single-sample stochastic Lagrangians
equals the matrix-sketched stochastic Lagrangian `L(m, y; Z)` for `Z = monteCarloSketch z`. -/
theorem mean_stochasticLagrangianVec_eq_stochasticLagrangianMat {𝕜 : Type*} [RCLike 𝕜]
    {nd nu ι : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    [Fintype ι] [Nonempty ι]
    {Sd : Matrix nd nd 𝕜} (hSd : Sd.PosDef)
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu)
    (y : EuclideanSpace 𝕜 nd) (z : ι → EuclideanSpace 𝕜 nu) :
    (1 / (Fintype.card ι : ℝ)) * ∑ k : ι, stochasticLagrangianVec Sd R A d q y (z k) =
      stochasticLagrangianMat Sd R A d q y (monteCarloSketch z) := by
  have hunit_k : ∀ k : ι,
      IsUnit (perturbedCov Sd R A (vecMulVec (z k).ofLp (star (z k).ofLp))) := fun k ↦
    perturbedCov_isUnit Sd R A _ hSd (Matrix.posSemidef_vecMulVec_self_star _)
  have hunit_Z : IsUnit (perturbedCov Sd R A (monteCarloSketch z * (monteCarloSketch z)ᴴ)) :=
    perturbedCov_isUnit Sd R A _ hSd (Matrix.posSemidef_self_mul_conjTranspose _)
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have hcov_mean : (1 / (Fintype.card ι : ℝ)) •
      (∑ k : ι, vecMulVec (z k).ofLp (star (z k).ofLp)) =
      monteCarloSketch z * (monteCarloSketch z)ᴴ := by
    rw [monteCarloSketch_mul_conjTranspose, Matrix.sampleCovariance_eq_sampleSecondMoment,
      TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum]
    ext a b
    simp [Matrix.smul_apply, Matrix.sum_apply, RCLike.real_smul_eq_coe_mul]
  simp only [stochasticLagrangianVec_def, stochasticLagrangianMat_def]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_sub, ← mul_assoc, one_div_mul_cancel hcard_ne, one_mul, Finset.mul_sum]
  congr 1
  have hquad_sum : ∑ k : ι, (1 / (Fintype.card ι : ℝ)) *
      ((1 / 2 : ℝ) *
        weightedNormSq (perturbedCov Sd R A (vecMulVec (z k).ofLp (star (z k).ofLp)))⁻¹ y) =
      (1 / 2 : ℝ) * ((1 / (Fintype.card ι : ℝ)) *
        ∑ k : ι, RCLike.re ⟪y,
          (perturbedCov Sd R A (vecMulVec (z k).ofLp (star (z k).ofLp))).toEuclideanLin y⟫_𝕜) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightedNormSq_inv_eq (hunit_k k)]
    ring
  rw [hquad_sum, weightedNormSq_inv_eq hunit_Z]
  congr 1
  simp only [re_inner_perturbedCov_eq_sum Sd R A _ y]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_add, ← mul_assoc, one_div_mul_cancel hcard_ne, one_mul]
  congr 1
  have hdouble : (1 / (Fintype.card ι : ℝ)) *
      ∑ k : ι, ∑ i : nu, ∑ j : nu,
        RCLike.re (((star y.ofLp ᵥ* forwardOp R A) i) *
          ((forwardOp R A)ᴴ *ᵥ y.ofLp) j * vecMulVec (z k).ofLp (star (z k).ofLp) i j) =
      ∑ i : nu, ∑ j : nu,
        RCLike.re (((star y.ofLp ᵥ* forwardOp R A) i) *
          ((forwardOp R A)ᴴ *ᵥ y.ofLp) j *
          ((1 / (Fintype.card ι : ℝ)) •
            ∑ k : ι, vecMulVec (z k).ofLp (star (z k).ofLp)) i j) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, Matrix.sum_apply, RCLike.real_smul_eq_coe_mul, Finset.mul_sum,
      ← mul_assoc, ← RCLike.re_ofReal_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ring
  rw [hdouble, hcov_mean]

end MonteCarloSketch

/-! ### 3. Woodbury solver -/

section WoodburySolver

/-- Positive definiteness of the sketch-perturbed data covariance `Sd + F (Z Zᴴ) Fᴴ` whenever
`Sd` is positive definite. -/
theorem stochasticPerturbedCov_posDef {𝕜 : Type*} [RCLike 𝕜]
    {nd nu k : Type*} [Finite nd] [Fintype nu] [DecidableEq nu] [Fintype k]
    {Sd : Matrix nd nd 𝕜} (hSd : Sd.PosDef)
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜) (Z : Matrix nu k 𝕜) :
    (perturbedCov Sd R A (Z * Zᴴ)).PosDef :=
  perturbedCov_posDef Sd R A (Z * Zᴴ) hSd (Matrix.posSemidef_self_mul_conjTranspose Z)

/-- Woodbury matrix-inversion identity for the sketch-perturbed data covariance: with
`dZ = forwardOp R A * Z`,
`(perturbedCov Sd R A (Z * Zᴴ))⁻¹ = Sd⁻¹ - Sd⁻¹ * dZ * (1 + dZᴴ * Sd⁻¹ * dZ)⁻¹ * dZᴴ * Sd⁻¹`. -/
theorem stochasticPerturbedCov_inv_woodbury {𝕜 : Type*} [RCLike 𝕜]
    {nd nu k : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    [Fintype k] [DecidableEq k]
    {Sd : Matrix nd nd 𝕜} (hSd : Sd.PosDef)
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜) (Z : Matrix nu k 𝕜) :
    let dZ := forwardOp R A * Z
    (perturbedCov Sd R A (Z * Zᴴ))⁻¹ =
      Sd⁻¹ - Sd⁻¹ * dZ * (1 + dZᴴ * Sd⁻¹ * dZ)⁻¹ * dZᴴ * Sd⁻¹ := by
  intro dZ
  rw [perturbedCov_factor]
  have hwood := hSd.woodbury_inv_add_div_smul_self_mul_conjTranspose zero_lt_one zero_le_one dZ
  simpa only [div_self one_ne_zero, RCLike.ofReal_one, one_smul] using hwood

end WoodburySolver

/-! ### 4. WaRIance gradient algorithm -/

section Algorithm1

/-- Intermediate and output quantities computed in one gradient evaluation of the WaRIance
stochastic variable-projection scheme. -/
@[ext]
structure WariAlgOutput (𝕜 : Type*) (nd nu ns ι : Type*) where
  /-- Conventional forward wavefield `u = A⁻¹ q` across `ns` sources. -/
  u : Matrix nu ns 𝕜
  /-- Multi-source data residual `r = d - R u`. -/
  r : Matrix nd ns 𝕜
  /-- Normalized Monte Carlo source sketch `Z = [z_1, ..., z_r] / sqrt(r)`. -/
  Z : Matrix nu ι 𝕜
  /-- Stochastic forward wavefields `u_Z = A⁻¹ Z` across `r` sketch columns. -/
  uZ : Matrix nu ι 𝕜
  /-- Restricted stochastic forward wavefields `d_Z = R u_Z`. -/
  dZ : Matrix nd ι 𝕜
  /-- Dual multiplier `y = \widetilde{Σ}_d(m; Z)⁻¹ r` solved via the Woodbury formula. -/
  y : Matrix nd ns 𝕜
  /-- Augmented forward wavefield `\bar{u} = u + u_Z d_Z^* y`. -/
  ubar : Matrix nu ns 𝕜
  /-- Backward adjoint wavefield `v = F(m)^* y`. -/
  v : Matrix nu ns 𝕜

/-- Execute lines 1–6 of the WaRIance gradient algorithm given data covariance `Sd`, receiver
restriction `R`, wave operator `A`, source matrix `q`, data matrix `d`, and random source
realizations `z`. -/
noncomputable def warianceAlgorithm1 {𝕜 : Type*} [RCLike 𝕜]
    {nd nu ns ι : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    [Fintype ι] [DecidableEq ι]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (q : Matrix nu ns 𝕜) (d : Matrix nd ns 𝕜)
    (z : ι → EuclideanSpace 𝕜 nu) : WariAlgOutput 𝕜 nd nu ns ι :=
  let u := A⁻¹ * q
  let r := d - R * u
  let Z := monteCarloSketch z
  let uZ := A⁻¹ * Z
  let dZ := R * uZ
  let y := (Sd⁻¹ - Sd⁻¹ * dZ * (1 + dZᴴ * Sd⁻¹ * dZ)⁻¹ * dZᴴ * Sd⁻¹) * r
  let ubar := u + uZ * dZᴴ * y
  let v := (forwardOp R A)ᴴ * y
  { u := u, r := r, Z := Z, uZ := uZ, dZ := dZ, y := y, ubar := ubar, v := v }

/-- Definitional unfolding of `warianceAlgorithm1`. -/
theorem warianceAlgorithm1_def {𝕜 : Type*} [RCLike 𝕜]
    {nd nu ns ι : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    [Fintype ι] [DecidableEq ι]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (q : Matrix nu ns 𝕜) (d : Matrix nd ns 𝕜)
    (z : ι → EuclideanSpace 𝕜 nu) :
    warianceAlgorithm1 Sd R A q d z =
      let u := A⁻¹ * q
      let r := d - R * u
      let Z := monteCarloSketch z
      let uZ := A⁻¹ * Z
      let dZ := R * uZ
      let y := (Sd⁻¹ - Sd⁻¹ * dZ * (1 + dZᴴ * Sd⁻¹ * dZ)⁻¹ * dZᴴ * Sd⁻¹) * r
      let ubar := u + uZ * dZᴴ * y
      let v := (forwardOp R A)ᴴ * y
      { u := u, r := r, Z := Z, uZ := uZ, dZ := dZ, y := y, ubar := ubar, v := v } :=
  (rfl)

/-- The restricted stochastic wavefield `dZ` computed in line 3 equals `forwardOp R A * Z`. -/
theorem warianceAlgorithm1_dZ_eq {𝕜 : Type*} [RCLike 𝕜]
    {nd nu ns ι : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    [Fintype ι] [DecidableEq ι]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (q : Matrix nu ns 𝕜) (d : Matrix nd ns 𝕜)
    (z : ι → EuclideanSpace 𝕜 nu) :
    (warianceAlgorithm1 Sd R A q d z).dZ =
      forwardOp R A * (warianceAlgorithm1 Sd R A q d z).Z := by
  simp only [warianceAlgorithm1_def, forwardOp_def, Matrix.mul_assoc]

/-- The data residual `r` computed in line 1 equals `matDataResidual d R A q`. -/
theorem warianceAlgorithm1_r_eq {𝕜 : Type*} [RCLike 𝕜]
    {nd nu ns ι : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    [Fintype ι] [DecidableEq ι]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (q : Matrix nu ns 𝕜) (d : Matrix nd ns 𝕜)
    (z : ι → EuclideanSpace 𝕜 nu) :
    (warianceAlgorithm1 Sd R A q d z).r = matDataResidual d R A q := by
  simp only [warianceAlgorithm1_def, matDataResidual_def, forwardOp_def, Matrix.mul_assoc]

/-- For positive definite `Sd`, the dual multiplier `y` computed via the Woodbury formula in
line 4 equals `(perturbedCov Sd R A (Z * Zᴴ))⁻¹ * matDataResidual d R A q`. -/
theorem warianceAlgorithm1_y_eq {𝕜 : Type*} [RCLike 𝕜]
    {nd nu ns ι : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    [Fintype ι] [DecidableEq ι]
    {Sd : Matrix nd nd 𝕜} (hSd : Sd.PosDef)
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (q : Matrix nu ns 𝕜) (d : Matrix nd ns 𝕜)
    (z : ι → EuclideanSpace 𝕜 nu) :
    (warianceAlgorithm1 Sd R A q d z).y =
      (perturbedCov Sd R A ((warianceAlgorithm1 Sd R A q d z).Z *
        (warianceAlgorithm1 Sd R A q d z).Zᴴ))⁻¹ * matDataResidual d R A q := by
  have hdZ : (warianceAlgorithm1 Sd R A q d z).dZ =
      forwardOp R A * (warianceAlgorithm1 Sd R A q d z).Z :=
    warianceAlgorithm1_dZ_eq Sd R A q d z
  have hr : (warianceAlgorithm1 Sd R A q d z).r = matDataResidual d R A q :=
    warianceAlgorithm1_r_eq Sd R A q d z
  have hwood := stochasticPerturbedCov_inv_woodbury hSd R A (warianceAlgorithm1 Sd R A q d z).Z
  dsimp only at hwood
  have hy_def : (warianceAlgorithm1 Sd R A q d z).y =
      (Sd⁻¹ - Sd⁻¹ * (warianceAlgorithm1 Sd R A q d z).dZ *
        (1 + (warianceAlgorithm1 Sd R A q d z).dZᴴ * Sd⁻¹ *
          (warianceAlgorithm1 Sd R A q d z).dZ)⁻¹ *
        (warianceAlgorithm1 Sd R A q d z).dZᴴ * Sd⁻¹) *
        (warianceAlgorithm1 Sd R A q d z).r := by
    rw [warianceAlgorithm1_def]
  rw [hy_def, hdZ, hr, hwood]

/-- The augmented wavefield `\bar{u}` computed in line 5 equals
`A⁻¹ * (q + (Z * Zᴴ) * (forwardOp R A)ᴴ * y)`. -/
theorem warianceAlgorithm1_ubar_eq {𝕜 : Type*} [RCLike 𝕜]
    {nd nu ns ι : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    [Fintype ι] [DecidableEq ι]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (q : Matrix nu ns 𝕜) (d : Matrix nd ns 𝕜)
    (z : ι → EuclideanSpace 𝕜 nu) :
    (warianceAlgorithm1 Sd R A q d z).ubar =
      A⁻¹ * (q + ((warianceAlgorithm1 Sd R A q d z).Z *
        (warianceAlgorithm1 Sd R A q d z).Zᴴ) * (forwardOp R A)ᴴ *
        (warianceAlgorithm1 Sd R A q d z).y) := by
  simp only [warianceAlgorithm1_def, forwardOp_def, Matrix.conjTranspose_mul,
    Matrix.mul_add, Matrix.mul_assoc]

/-- For invertible `A`, the augmented wavefield `\bar{u}` solves the augmented wave equation
`A * \bar{u} = q + (Z * Zᴴ) * (forwardOp R A)ᴴ * y`. -/
theorem warianceAlgorithm1_aug_eq {𝕜 : Type*} [RCLike 𝕜]
    {nd nu ns ι : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    [Fintype ι] [DecidableEq ι]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) {A : Matrix nu nu 𝕜} (hA : IsUnit A)
    (q : Matrix nu ns 𝕜) (d : Matrix nd ns 𝕜)
    (z : ι → EuclideanSpace 𝕜 nu) :
    A * (warianceAlgorithm1 Sd R A q d z).ubar =
      q + ((warianceAlgorithm1 Sd R A q d z).Z *
        (warianceAlgorithm1 Sd R A q d z).Zᴴ) * (forwardOp R A)ᴴ *
        (warianceAlgorithm1 Sd R A q d z).y := by
  rw [warianceAlgorithm1_ubar_eq, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul]

/-- The backward wavefield `v` computed in line 6 equals `(forwardOp R A)ᴴ * y`. -/
theorem warianceAlgorithm1_v_eq {𝕜 : Type*} [RCLike 𝕜]
    {nd nu ns ι : Type*} [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    [Fintype ι] [DecidableEq ι]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (q : Matrix nu ns 𝕜) (d : Matrix nd ns 𝕜)
    (z : ι → EuclideanSpace 𝕜 nu) :
    (warianceAlgorithm1 Sd R A q d z).v =
      (forwardOp R A)ᴴ * (warianceAlgorithm1 Sd R A q d z).y := by
  rw [warianceAlgorithm1_def]

/-- Total PDE solve count per WaRIance gradient evaluation across `ns` sources and `r` sketch
realizations (`ns` conventional forward + `r` stochastic forward + `ns` adjoint = `2 * ns + r`). -/
theorem warianceAlgorithm1_pdeSolveCount (ns ι : Type*) [Fintype ns] [Fintype ι] :
    Fintype.card ns + Fintype.card ι + Fintype.card ns =
      2 * Fintype.card ns + Fintype.card ι := by
  omega

end Algorithm1

end Papers.arxiv_2112_10550
