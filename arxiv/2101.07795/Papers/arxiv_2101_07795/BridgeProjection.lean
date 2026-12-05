module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leigh A Roberts, "On the derivation of the
   Khmaladze transforms", arXiv:2101.07795, https://arxiv.org/abs/2101.07795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07795.DiscreteGrid

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Time-Changed Brownian Bridges and Primal–Dual Projections

This module formalizes Sections 2.3.2–2.3.3 and Section 2.4 of Leigh A Roberts,
*On the derivation of the Khmaladze transforms* (`arXiv:2101.07795`), in Lean with standard
axioms. Building on `Papers.arxiv_2101_07795.DiscreteGrid`, we construct the primal and dual
$q_0$-projection operators $\Pi_P^{q_0}$, the $P$-Brownian bridge $v_P$, the $L^2_P$ inner
product $\langle \cdot, \cdot \rangle_P$, and the function-parametric processes $w_P(\varphi)$ and
$v_P^{q_0}(\varphi)$, together with their primal–dual transpose identity, centering decomposition,
covariance formulas, and indicator retrieval properties.

## Main declarations

- **Sections 2.3.2–2.3.3**: `Papers.arxiv_2101_07795.primalBridgeProj`,
  `Papers.arxiv_2101_07795.bbIncrementVec`, `Papers.arxiv_2101_07795.bbVec`,
  `Papers.arxiv_2101_07795.bbAt`, `Papers.arxiv_2101_07795.bbAt_eq_bmAt_sub_mul_bmAt_last`,
  `Papers.arxiv_2101_07795.covariance_bbAt`,
  `Papers.arxiv_2101_07795.variance_bbAt_sub_bbAt_of_mem_gridCell`.
- **Section 2.4**: `Papers.arxiv_2101_07795.probInner`, `Papers.arxiv_2101_07795.bmFunc`,
  `Papers.arxiv_2101_07795.bbFunc`,
  `Papers.arxiv_2101_07795.bbFunc_eq_bmFunc_transpose_primalBridgeProj`,
  `Papers.arxiv_2101_07795.bbFunc_eq_bmFunc_sub`,
  `Papers.arxiv_2101_07795.bbFunc_indicator_Iic_eq_bbAt`,
  `Papers.arxiv_2101_07795.covariance_bmFunc`,
  `Papers.arxiv_2101_07795.covariance_bbFunc_eq_dotProduct_sub`,
  `Papers.arxiv_2101_07795.covariance_bbFunc`,
  `Papers.arxiv_2101_07795.covariance_bbFunc_comp_eq_integral`.

## Source correspondence

From `main.tex` (`arXiv:2101.07795`):

- Sections 2.3.2–2.3.3 (``, ``, ``, lines 303–399):
  `Papers.arxiv_2101_07795.primalBridgeProj`,
  `Papers.arxiv_2101_07795.primalBridgeProj_mul_self`,
  `Papers.arxiv_2101_07795.primalBridgeProj_mul_diagProbMatrix_mul_transpose`,
  `Papers.arxiv_2101_07795.primalBridgeProj_mul_diagProbMatrix`,
  `Papers.arxiv_2101_07795.diagProbMatrix_mul_transpose_primalBridgeProj`,
  `Papers.arxiv_2101_07795.diagSqrtProbMatrix_mul_one_sub_vecMulVec_sqrt`,
  `Papers.arxiv_2101_07795.bbIncrementVec`, `Papers.arxiv_2101_07795.bbVec`,
  `Papers.arxiv_2101_07795.bbAt`, `Papers.arxiv_2101_07795.covariance_bbAt`,
  `Papers.arxiv_2101_07795.covariance_bbAt_of_mem_gridCell`,
  `Papers.arxiv_2101_07795.variance_bbAt_sub_bbAt`,
  `Papers.arxiv_2101_07795.variance_bbAt_sub_bbAt_of_mem_gridCell`.
- Section 2.4 (``, ``, ``, ``, lines 400–479):
  `Papers.arxiv_2101_07795.probInner`, `Papers.arxiv_2101_07795.bmFunc`,
  `Papers.arxiv_2101_07795.bbFunc`,
  `Papers.arxiv_2101_07795.bbFunc_eq_bmFunc_transpose_primalBridgeProj`,
  `Papers.arxiv_2101_07795.bbFunc_eq_bmFunc_sub`,
  `Papers.arxiv_2101_07795.bbFunc_indicator_Iic_eq_bbAt`,
  `Papers.arxiv_2101_07795.bbAt_eq_bmAt_sub_mul_bmAt_last`,
  `Papers.arxiv_2101_07795.covariance_bmFunc`,
  `Papers.arxiv_2101_07795.covariance_bmFunc_comp_eq_integral`,
  `Papers.arxiv_2101_07795.covariance_bbFunc_eq_dotProduct_sub`,
  `Papers.arxiv_2101_07795.covariance_bbFunc`,
  `Papers.arxiv_2101_07795.covariance_bbFunc_comp_eq_integral`.

## Formalization notes

In `arXiv:2101.07795`, Section 2.4.1 (lines 438–446), setting $\phi_t(s) = \mathbf{1}_{\{s < t\}}$
under the right-continuous discrete step CDF $P$ of Section 2.1 ($p_j > 0$ at $x_j$) evaluates to
the left-limit expression involving `Function.leftLim (discreteGridCdf p x) t`
(`Papers.arxiv_2101_07795.bbFunc_indicator_Iio_eq_sub_leftLim`), agreeing with `bbAt p x t` away
from grid atoms (`Papers.arxiv_2101_07795.bbFunc_indicator_Iio_eq_bbAt_of_forall_ne`) and giving
coordinate $k$ at $t = x_{k+1}$ (`Papers.arxiv_2101_07795.bbFunc_indicator_Iio_succ_eq_bbVec`),
while differing at atoms with $p_k > 0$
(`Papers.arxiv_2101_07795.exists_strictMono_pos_weights_bbFunc_indicator_Iio_ne_bbAt`). The
closed-ray indicator $\mathbf{1}_{(-\infty, t]}$ recovers `bmAt` and `bbAt` at every
$t \in \mathbb{R}$ (`Papers.arxiv_2101_07795.bmFunc_indicator_Iic_eq_bmAt`,
`Papers.arxiv_2101_07795.bbFunc_indicator_Iic_eq_bbAt`).
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2101_07795

/-! ### Sections 2.3.2 & 2.3.3: Primal Projection $\Pi_P^{q_0}$ -/

section PrimalProjection
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Primal $q_0$-projection matrix $\Pi_P^{q_0} = I - D_p q_0 q_0^T$. -/
def primalBridgeProj (p : StdSimplex ℝ≥0 ι) : Matrix ι ι ℝ :=
  1 - diagProbMatrix p * Matrix.vecMulVec (onesVec ι) (onesVec ι)
lemma primalBridgeProj_def (p : StdSimplex ℝ≥0 ι) :
    primalBridgeProj p = 1 - diagProbMatrix p * Matrix.vecMulVec (onesVec ι) (onesVec ι) := rfl
lemma primalBridgeProj_apply (p : StdSimplex ℝ≥0 ι) (j k : ι) :
    primalBridgeProj p j k = (if j = k then 1 else 0) - (p.weights j : ℝ) := by
  rw [primalBridgeProj_def, Matrix.sub_apply, Matrix.one_apply, diagProbMatrix_def,
    Matrix.diagonal_mul, Matrix.vecMulVec_apply, onesVec_apply, onesVec_apply, mul_one, mul_one]

/-- Dual projection operator $(\Pi_P^{q_0})^T = I - q_0 q_0^T D_p$. -/
theorem transpose_primalBridgeProj (p : StdSimplex ℝ≥0 ι) :
    (primalBridgeProj p)ᵀ = 1 - Matrix.vecMulVec (onesVec ι) (onesVec ι) * diagProbMatrix p := by
  rw [primalBridgeProj_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    transpose_diagProbMatrix, Matrix.transpose_vecMulVec]
private lemma vecMulVec_onesVec_mul_diagProbMatrix_mul_vecMulVec_onesVec (p : StdSimplex ℝ≥0 ι) :
    Matrix.vecMulVec (onesVec ι) (onesVec ι) * diagProbMatrix p *
        Matrix.vecMulVec (onesVec ι) (onesVec ι) = Matrix.vecMulVec (onesVec ι) (onesVec ι) := by
  ext j k; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, onesVec_apply, one_mul, mul_one,
    diagProbMatrix_def, Matrix.diagonal_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact_mod_cast p.total_of_fintype
private lemma diagProbMatrix_mul_vecMulVec_onesVec_mul_diagProbMatrix_apply
    (p : StdSimplex ℝ≥0 ι) (j k : ι) :
    (diagProbMatrix p * Matrix.vecMulVec (onesVec ι) (onesVec ι) * diagProbMatrix p) j k =
      (p.weights j : ℝ) * (p.weights k : ℝ) := by
  simp [diagProbMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vecMulVec_apply]

/-- Idempotence $(\Pi_P^{q_0})^2 = \Pi_P^{q_0}$. -/
@[simp] theorem primalBridgeProj_mul_self (p : StdSimplex ℝ≥0 ι) :
    primalBridgeProj p * primalBridgeProj p = primalBridgeProj p := by
  let D := diagProbMatrix p
  let E := Matrix.vecMulVec (onesVec ι) (onesVec ι)
  have hE : E * D * E = E := vecMulVec_onesVec_mul_diagProbMatrix_mul_vecMulVec_onesVec p
  change (1 - D * E) * (1 - D * E) = 1 - D * E
  calc
    (1 - D * E) * (1 - D * E) = 1 - D * E - D * E + D * (E * D * E) := by noncomm_ring
    _ = 1 - D * E := by rw [hE]; abel

/-- Product identity $\Pi_P^{q_0} D_p = D_p - D_p q_0 q_0^T D_p$. -/
theorem primalBridgeProj_mul_diagProbMatrix (p : StdSimplex ℝ≥0 ι) :
    primalBridgeProj p * diagProbMatrix p =
      diagProbMatrix p -
        diagProbMatrix p * Matrix.vecMulVec (onesVec ι) (onesVec ι) * diagProbMatrix p := by
  rw [primalBridgeProj_def, Matrix.sub_mul, Matrix.one_mul]

/-- Product identity $D_p (\Pi_P^{q_0})^T = D_p - D_p q_0 q_0^T D_p$. -/
theorem diagProbMatrix_mul_transpose_primalBridgeProj (p : StdSimplex ℝ≥0 ι) :
    diagProbMatrix p * (primalBridgeProj p)ᵀ =
      diagProbMatrix p -
        diagProbMatrix p * Matrix.vecMulVec (onesVec ι) (onesVec ι) * diagProbMatrix p := by
  rw [transpose_primalBridgeProj, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

/-- Self-adjointness $\Pi_P^{q_0} D_p = D_p (\Pi_P^{q_0})^T$. -/
theorem primalBridgeProj_mul_diagProbMatrix_eq_mul_transpose (p : StdSimplex ℝ≥0 ι) :
    primalBridgeProj p * diagProbMatrix p = diagProbMatrix p * (primalBridgeProj p)ᵀ := by
  rw [primalBridgeProj_mul_diagProbMatrix, diagProbMatrix_mul_transpose_primalBridgeProj]

/-- Sandwiched covariance factorization
$\Pi_P^{q_0} D_p (\Pi_P^{q_0})^T = D_p - D_p q_0 q_0^T D_p$. -/
theorem primalBridgeProj_mul_diagProbMatrix_mul_transpose (p : StdSimplex ℝ≥0 ι) :
    primalBridgeProj p * diagProbMatrix p * (primalBridgeProj p)ᵀ =
      diagProbMatrix p -
        diagProbMatrix p * Matrix.vecMulVec (onesVec ι) (onesVec ι) * diagProbMatrix p := by
  let D := diagProbMatrix p
  let E := Matrix.vecMulVec (onesVec ι) (onesVec ι)
  have hE : E * D * E = E := vecMulVec_onesVec_mul_diagProbMatrix_mul_vecMulVec_onesVec p
  rw [primalBridgeProj_mul_diagProbMatrix, transpose_primalBridgeProj]
  change (D - D * E * D) * (1 - E * D) = D - D * E * D
  calc
    (D - D * E * D) * (1 - E * D) = D - D * E * D - D * E * D + D * (E * D * E) * D := by
      noncomm_ring
    _ = D - D * E * D := by rw [hE]; abel

/-- Intertwining identity $D_p^{1/2}(I - \sqrt{p}\sqrt{p}^T) = \Pi_P^{q_0} D_p^{1/2}$. -/
theorem diagSqrtProbMatrix_mul_one_sub_vecMulVec_sqrt (p : StdSimplex ℝ≥0 ι) :
    diagSqrtProbMatrix p *
        (1 - Matrix.vecMulVec (fun j ↦ Real.sqrt (p.weights j : ℝ))
          (fun j ↦ Real.sqrt (p.weights j : ℝ))) =
      primalBridgeProj p * diagSqrtProbMatrix p := by
  ext j k; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, diagSqrtProbMatrix_def,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
    primalBridgeProj_apply]
  by_cases hjk : j = k
  · subst hjk; simp [Real.mul_self_sqrt (NNReal.coe_nonneg _)]; ring
  · simp [hjk, ← mul_assoc, Real.mul_self_sqrt (NNReal.coe_nonneg _)]
end PrimalProjection

section GaussianHelpers
variable {ι : Type*} [Fintype ι]
private lemma dotProduct_ofLp_eq_innerSL (u : ι → ℝ) :
    (fun z : EuclideanSpace ℝ ι ↦ u ⬝ᵥ z.ofLp) = ⇑(innerSL ℝ (WithLp.toLp 2 u)) := by
  ext z
  simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (u j) (z j)
private lemma integral_dotProduct_stdGaussian (u : ι → ℝ) :
    ∫ z, u ⬝ᵥ z.ofLp ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  rw [dotProduct_ofLp_eq_innerSL]; exact integral_strongDual_stdGaussian _
private lemma covariance_dotProduct_stdGaussian (u v : ι → ℝ) :
    cov[fun z : EuclideanSpace ℝ ι ↦ u ⬝ᵥ z.ofLp,
        fun z : EuclideanSpace ℝ ι ↦ v ⬝ᵥ z.ofLp;
        stdGaussian (EuclideanSpace ℝ ι)] = u ⬝ᵥ v := by
  have hu : (fun z : EuclideanSpace ℝ ι ↦ u ⬝ᵥ z.ofLp) = fun z ↦ ⟪WithLp.toLp 2 u, z⟫ :=
    dotProduct_ofLp_eq_innerSL u
  have hv : (fun z : EuclideanSpace ℝ ι ↦ v ⬝ᵥ z.ofLp) = fun z ↦ ⟪WithLp.toLp 2 v, z⟫ :=
    dotProduct_ofLp_eq_innerSL v
  rw [hu, hv, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (v j) (u j)
private lemma variance_dotProduct_stdGaussian (u : ι → ℝ) :
    Var[fun z : EuclideanSpace ℝ ι ↦ u ⬝ᵥ z.ofLp; stdGaussian (EuclideanSpace ℝ ι)] = u ⬝ᵥ u := by
  have hmeas : AEMeasurable (fun z : EuclideanSpace ℝ ι ↦ u ⬝ᵥ z.ofLp)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [dotProduct_ofLp_eq_innerSL]; exact (innerSL ℝ _).continuous.measurable.aemeasurable
  rw [← covariance_self hmeas, covariance_dotProduct_stdGaussian]
private lemma map_dotProduct_stdGaussian (u : ι → ℝ) {v : ℝ} (hv : u ⬝ᵥ u = v) (hnonneg : 0 ≤ v) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ u ⬝ᵥ z.ofLp) =
      gaussianReal 0 (⟨v, hnonneg⟩ : ℝ≥0) := by
  have hvar : Var[innerSL ℝ (WithLp.toLp 2 u); stdGaussian (EuclideanSpace ℝ ι)] = v := by
    rw [← hv, ← variance_dotProduct_stdGaussian u, dotProduct_ofLp_eq_innerSL]
  rw [dotProduct_ofLp_eq_innerSL, IsGaussian.map_eq_gaussianReal,
    integral_strongDual_stdGaussian, hvar]
  exact congrArg (gaussianReal 0) (Subtype.ext (Real.coe_toNNReal v hnonneg))
private lemma covMatrix_map_toEuclideanCLM_stdGaussian [DecidableEq ι] (A : Matrix ι ι ℝ) :
    TauCeti.covMatrix
      ((stdGaussian (EuclideanSpace ℝ ι)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) = A * Aᵀ := by
  ext i j; rw [TauCeti.covMatrix_apply]
  have hp (k : ι) : (fun z : EuclideanSpace ℝ ι ↦ z k) = ⇑(EuclideanSpace.proj k) := rfl
  rw [hp i, hp j,
    covariance_map (EuclideanSpace.proj i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj j).continuous.aestronglyMeasurable
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable.aemeasurable]
  have hrow (k : ι) :
      (⇑(EuclideanSpace.proj k) ∘ ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) A)) =
        fun z : EuclideanSpace ℝ ι ↦ A k ⬝ᵥ z.ofLp := rfl
  rw [hrow i, hrow j, covariance_dotProduct_stdGaussian, Matrix.mul_apply]; rfl
private lemma integral_toEuclideanCLM_stdGaussian [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ∫ z, Matrix.toEuclideanCLM (𝕜 := ℝ) A z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  rw [(Matrix.toEuclideanCLM (𝕜 := ℝ) A).integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_stdGaussian, map_zero]
end GaussianHelpers

/-! ### Section 2.4: Function-Parametric $P$-BM and $q_0$-Projected $P$-BM -/

section FunctionalParametrization
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Vectorized increments $\vec{\Delta v_P} = \Pi_P^{q_0} \vec{\Delta w_P}$ of the $P$-Brownian
bridge. -/
def bbIncrementVec (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (primalBridgeProj p) (bmIncrementVec p z)
lemma bbIncrementVec_def (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) : bbIncrementVec p z =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (primalBridgeProj p) (bmIncrementVec p z) := rfl

lemma bbIncrementVec_eq_toEuclideanCLM (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) :
    bbIncrementVec p z =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (primalBridgeProj p * diagSqrtProbMatrix p) z := by
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← bmIncrementVec_def,
    ← bbIncrementVec_def]

/-- Standardized projection representation $\vec{\Delta v_P} = D_p^{1/2}(I - \sqrt{p}\sqrt{p}^T) Z$.
-/
theorem bbIncrementVec_eq_diagSqrtProbMatrix_proj (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) :
    bbIncrementVec p z =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (diagSqrtProbMatrix p *
          (1 - Matrix.vecMulVec (fun j ↦ Real.sqrt (p.weights j : ℝ))
            (fun j ↦ Real.sqrt (p.weights j : ℝ)))) z := by
  rw [bbIncrementVec_eq_toEuclideanCLM, diagSqrtProbMatrix_mul_one_sub_vecMulVec_sqrt]
@[simp, grind =] lemma bbIncrementVec_ofLp (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) :
    (bbIncrementVec p z).ofLp = primalBridgeProj p *ᵥ (bmIncrementVec p z).ofLp := rfl
@[simp, grind =]
lemma bbIncrementVec_apply (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) (j : ι) :
    bbIncrementVec p z j =
      Real.sqrt (p.weights j : ℝ) * z j -
        (p.weights j : ℝ) * ∑ m : ι, Real.sqrt (p.weights m : ℝ) * z m := by
  change (primalBridgeProj p *ᵥ (bmIncrementVec p z).ofLp) j = _
  simp only [mulVec, dotProduct, primalBridgeProj_apply, bmIncrementVec_apply, sub_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum]

/-- `bbIncrementVec p` has expectation $0$ under `stdGaussian`. -/
@[simp] theorem integral_bbIncrementVec (p : StdSimplex ℝ≥0 ι) :
    ∫ z, bbIncrementVec p z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  simp_rw [bbIncrementVec_eq_toEuclideanCLM]; exact integral_toEuclideanCLM_stdGaussian _

/-- The covariance matrix of $\vec{\Delta v_P}$ under `stdGaussian` equals
$D_p - D_p q_0 q_0^T D_p$. -/
@[simp] theorem covMatrix_map_bbIncrementVec (p : StdSimplex ℝ≥0 ι) :
    TauCeti.covMatrix ((stdGaussian (EuclideanSpace ℝ ι)).map (bbIncrementVec p)) =
      diagProbMatrix p -
        diagProbMatrix p * Matrix.vecMulVec (onesVec ι) (onesVec ι) * diagProbMatrix p := by
  have hfun : bbIncrementVec p =
      ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) (primalBridgeProj p * diagSqrtProbMatrix p)) :=
    funext (bbIncrementVec_eq_toEuclideanCLM p)
  rw [hfun, covMatrix_map_toEuclideanCLM_stdGaussian, Matrix.transpose_mul,
    transpose_diagSqrtProbMatrix, ← Matrix.mul_assoc,
    Matrix.mul_assoc (primalBridgeProj p) (diagSqrtProbMatrix p), diagSqrtProbMatrix_mul_self,
    primalBridgeProj_mul_diagProbMatrix_mul_transpose]

/-- Weighted $L^2_P$ inner product $\langle \varphi, \psi \rangle_P = \varphi^T D_p \psi$. -/
def probInner (p : StdSimplex ℝ≥0 ι) (φ ψ : ι → ℝ) : ℝ := φ ⬝ᵥ (diagProbMatrix p *ᵥ ψ)
lemma probInner_def (p : StdSimplex ℝ≥0 ι) (φ ψ : ι → ℝ) :
    probInner p φ ψ = φ ⬝ᵥ (diagProbMatrix p *ᵥ ψ) := rfl

lemma probInner_eq_sum (p : StdSimplex ℝ≥0 ι) (φ ψ : ι → ℝ) :
    probInner p φ ψ = ∑ j : ι, (p.weights j : ℝ) * (φ j * ψ j) := by
  simp only [probInner_def, dotProduct, mulVec_diagProbMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetry $\langle \varphi, \psi \rangle_P = \langle \psi, \varphi \rangle_P$. -/
theorem probInner_comm (p : StdSimplex ℝ≥0 ι) (φ ψ : ι → ℝ) :
    probInner p φ ψ = probInner p ψ φ := by simp only [probInner_eq_sum, mul_comm (φ _)]

/-- Nonnegativity $\langle \varphi, \varphi \rangle_P \ge 0$. -/
theorem probInner_self_nonneg (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) : 0 ≤ probInner p φ φ := by
  rw [probInner_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (NNReal.coe_nonneg _) (mul_self_nonneg (φ j))

/-- Unit $P$-norm $\langle q_0, q_0 \rangle_P = 1$. -/
@[simp]
theorem probInner_onesVec_self (p : StdSimplex ℝ≥0 ι) : probInner p (onesVec ι) (onesVec ι) = 1 :=
  onesVec_dotProduct_diagProbMatrix_mulVec p

/-- Expectation identity $\langle \varphi, q_0 \rangle_P = \sum_j p_j \varphi_j$. -/
theorem probInner_onesVec_right (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) :
    probInner p φ (onesVec ι) = ∑ j : ι, (p.weights j : ℝ) * φ j := by
  simp [probInner_eq_sum, onesVec_apply]

/-- Lebesgue–Stieltjes bridge
$\langle \varphi \circ x, \psi \circ x \rangle_P = \int \varphi\psi\,\mathrm{d}P$. -/
theorem probInner_comp_eq_integral (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (φ ψ : ℝ → ℝ) :
    probInner p (fun j ↦ φ (x j)) (fun j ↦ ψ (x j)) =
      ∫ s, φ s * ψ s ∂(discreteGridMeasure p x) := by
  rw [probInner_eq_sum, integral_discreteGridMeasure]

/-- Expectation bridge $\langle \varphi \circ x, q_0 \rangle_P = \int \varphi\,\mathrm{d}P$. -/
theorem probInner_onesVec_comp_eq_integral (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (φ : ℝ → ℝ) :
    probInner p (fun j ↦ φ (x j)) (onesVec ι) = ∫ s, φ s ∂(discreteGridMeasure p x) := by
  rw [probInner_onesVec_right, integral_discreteGridMeasure]

/-- Function-parametric $P$-Brownian motion $w_P(\varphi) = \varphi^T \vec{\Delta w_P}$. -/
def bmFunc (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  φ ⬝ᵥ (bmIncrementVec p z).ofLp
lemma bmFunc_def (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    bmFunc p φ z = φ ⬝ᵥ (bmIncrementVec p z).ofLp := rfl
private lemma bmFunc_eq_dotProduct (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) :
    bmFunc p φ = fun z ↦ (diagSqrtProbMatrix p *ᵥ φ) ⬝ᵥ z.ofLp := by
  ext z; rw [bmFunc_def, bmIncrementVec_ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_diagSqrtProbMatrix]

lemma bmFunc_eq_sum (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    bmFunc p φ z = ∑ j : ι, φ j * (Real.sqrt (p.weights j : ℝ) * z j) := by
  simp [bmFunc_def, dotProduct]
@[simp, grind =]
lemma bmFunc_zero_left (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) : bmFunc p 0 z = 0 := by
  simp [bmFunc_def]
@[simp, grind =]
lemma bmFunc_add_left (p : StdSimplex ℝ≥0 ι) (φ ψ : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    bmFunc p (φ + ψ) z = bmFunc p φ z + bmFunc p ψ z := add_dotProduct φ ψ _
@[simp, grind =]
lemma bmFunc_sub_left (p : StdSimplex ℝ≥0 ι) (φ ψ : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    bmFunc p (φ - ψ) z = bmFunc p φ z - bmFunc p ψ z := sub_dotProduct φ ψ _
@[simp, grind =]
lemma bmFunc_smul_left (p : StdSimplex ℝ≥0 ι) (c : ℝ) (φ : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    bmFunc p (c • φ) z = c * bmFunc p φ z := smul_dotProduct c φ _

/-- Function-parametric $q_0$-projected $P$-Brownian motion
$v_P^{q_0}(\varphi) = \varphi^T \vec{\Delta v_P}$. -/
def bbFunc (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  φ ⬝ᵥ (bbIncrementVec p z).ofLp
lemma bbFunc_def (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    bbFunc p φ z = φ ⬝ᵥ (bbIncrementVec p z).ofLp := rfl
@[simp, grind =]
lemma bbFunc_zero_left (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) : bbFunc p 0 z = 0 := by
  simp [bbFunc_def]
@[simp, grind =]
lemma bbFunc_add_left (p : StdSimplex ℝ≥0 ι) (φ ψ : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    bbFunc p (φ + ψ) z = bbFunc p φ z + bbFunc p ψ z := add_dotProduct φ ψ _
@[simp, grind =]
lemma bbFunc_sub_left (p : StdSimplex ℝ≥0 ι) (φ ψ : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    bbFunc p (φ - ψ) z = bbFunc p φ z - bbFunc p ψ z := sub_dotProduct φ ψ _

/-- Primal–dual transpose identity $v_P^{q_0}(\varphi) = w_P((\Pi_P^{q_0})^T \varphi)$. -/
theorem bbFunc_eq_bmFunc_transpose_primalBridgeProj (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ)
    (z : EuclideanSpace ℝ ι) : bbFunc p φ z = bmFunc p ((primalBridgeProj p)ᵀ *ᵥ φ) z := by
  rw [bbFunc_def, bbIncrementVec_ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    bmFunc_def]

/-- Centering decomposition
$v_P^{q_0}(\varphi) = w_P(\varphi) - \langle \varphi, q_0 \rangle_P\,w_P(q_0)$. -/
theorem bbFunc_eq_bmFunc_sub (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    bbFunc p φ z = bmFunc p φ z - probInner p φ (onesVec ι) * bmFunc p (onesVec ι) z := by
  have hdual : (primalBridgeProj p)ᵀ *ᵥ φ = φ - probInner p φ (onesVec ι) • onesVec ι := by
    ext j; simp only [mulVec, dotProduct, Matrix.transpose_apply, primalBridgeProj_apply, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
      probInner_onesVec_right]
  rw [bbFunc_eq_bmFunc_transpose_primalBridgeProj, hdual, bmFunc_sub_left, bmFunc_smul_left]

/-- Centering property $v_P^{q_0}(q_0) = 0$. -/
@[simp] theorem bbFunc_onesVec (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) :
    bbFunc p (onesVec ι) z = 0 := by
  rw [bbFunc_eq_bmFunc_sub, probInner_onesVec_self, one_mul, sub_self]

/-- `bmFunc p φ` has expectation $0$ under `stdGaussian`. -/
@[simp] theorem integral_bmFunc (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) :
    ∫ z, bmFunc p φ z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  simp_rw [congrFun (bmFunc_eq_dotProduct p φ)]; exact integral_dotProduct_stdGaussian _

/-- `bbFunc p φ` has expectation $0$ under `stdGaussian`. -/
@[simp] theorem integral_bbFunc (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) :
    ∫ z, bbFunc p φ z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  simp_rw [bbFunc_eq_bmFunc_transpose_primalBridgeProj]; exact integral_bmFunc p _

/-- Functional covariance $\mathrm{Cov}(w_P(\varphi), w_P(\psi)) = \langle \varphi, \psi \rangle_P$.
-/
theorem covariance_bmFunc (p : StdSimplex ℝ≥0 ι) (φ ψ : ι → ℝ) :
    cov[bmFunc p φ, bmFunc p ψ; stdGaussian (EuclideanSpace ℝ ι)] = probInner p φ ψ := by
  rw [bmFunc_eq_dotProduct p φ, bmFunc_eq_dotProduct p ψ, covariance_dotProduct_stdGaussian,
    ← Matrix.vecMul_transpose, transpose_diagSqrtProbMatrix, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, diagSqrtProbMatrix_mul_self, ← probInner_def]

/-- Variance $\mathrm{Var}(w_P(\varphi)) = \langle \varphi, \varphi \rangle_P$. -/
theorem variance_bmFunc (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) :
    Var[bmFunc p φ; stdGaussian (EuclideanSpace ℝ ι)] = probInner p φ φ := by
  have hmeas : AEMeasurable (bmFunc p φ) (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [bmFunc_eq_dotProduct p φ, dotProduct_ofLp_eq_innerSL]
    exact (innerSL ℝ _).continuous.measurable.aemeasurable
  rw [← covariance_self hmeas, covariance_bmFunc]

/-- Under `stdGaussian`, $w_P(\varphi)$ has Gaussian law
$\mathcal{N}(0, \langle \varphi, \varphi \rangle_P)$. -/
theorem map_bmFunc_stdGaussian (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (bmFunc p φ) =
      gaussianReal 0 (⟨probInner p φ φ, probInner_self_nonneg p φ⟩ : ℝ≥0) := by
  have hv := variance_bmFunc p φ
  rw [bmFunc_eq_dotProduct p φ] at hv ⊢; rw [variance_dotProduct_stdGaussian] at hv
  exact map_dotProduct_stdGaussian _ hv (probInner_self_nonneg p φ)

/-- Integral covariance $\mathrm{Cov}(w_P(\varphi \circ x), w_P(\psi \circ x)) =
\int \varphi\psi\,\mathrm{d}P$. -/
theorem covariance_bmFunc_comp_eq_integral (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (φ ψ : ℝ → ℝ) :
    cov[bmFunc p (fun j ↦ φ (x j)), bmFunc p (fun j ↦ ψ (x j));
        stdGaussian (EuclideanSpace ℝ ι)] = ∫ s, φ s * ψ s ∂(discreteGridMeasure p x) := by
  rw [covariance_bmFunc, probInner_comp_eq_integral]

/-- Matrix quadratic-form covariance
$\mathrm{Cov}(v_P^{q_0}(\varphi), v_P^{q_0}(\psi)) = \varphi^T (D_p - D_p q_0 q_0^T D_p) \psi$. -/
theorem covariance_bbFunc_eq_dotProduct_sub (p : StdSimplex ℝ≥0 ι) (φ ψ : ι → ℝ) :
    cov[bbFunc p φ, bbFunc p ψ; stdGaussian (EuclideanSpace ℝ ι)] =
      φ ⬝ᵥ ((diagProbMatrix p -
        diagProbMatrix p * Matrix.vecMulVec (onesVec ι) (onesVec ι) * diagProbMatrix p) *ᵥ ψ) := by
  rw [funext (bbFunc_eq_bmFunc_transpose_primalBridgeProj p φ),
    funext (bbFunc_eq_bmFunc_transpose_primalBridgeProj p ψ), covariance_bmFunc, probInner_def,
    ← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, primalBridgeProj_mul_diagProbMatrix_mul_transpose]

/-- Inner-product covariance
$\mathrm{Cov}(v_P^{q_0}(\varphi), v_P^{q_0}(\psi)) =
\langle \varphi, \psi \rangle_P - \langle \varphi, q_0 \rangle_P \langle \psi, q_0 \rangle_P$. -/
theorem covariance_bbFunc (p : StdSimplex ℝ≥0 ι) (φ ψ : ι → ℝ) :
    cov[bbFunc p φ, bbFunc p ψ; stdGaussian (EuclideanSpace ℝ ι)] =
      probInner p φ ψ - probInner p φ (onesVec ι) * probInner p ψ (onesVec ι) := by
  rw [covariance_bbFunc_eq_dotProduct_sub, Matrix.sub_mulVec, dotProduct_sub, ← probInner_def]
  congr 1
  calc
    φ ⬝ᵥ ((diagProbMatrix p * Matrix.vecMulVec (onesVec ι) (onesVec ι) * diagProbMatrix p) *ᵥ ψ)
      = ∑ j, ((p.weights j : ℝ) * φ j) * ∑ k, (p.weights k : ℝ) * ψ k := by
        simp only [dotProduct, mulVec,
          diagProbMatrix_mul_vecMulVec_onesVec_mul_diagProbMatrix_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [mul_assoc (p.weights j : ℝ), ← Finset.mul_sum]
        ring
    _ = probInner p φ (onesVec ι) * probInner p ψ (onesVec ι) := by
        rw [← Finset.sum_mul, probInner_onesVec_right, probInner_onesVec_right]
private lemma aemeasurable_bbFunc (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) :
    AEMeasurable (bbFunc p φ) (stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [funext (bbFunc_eq_bmFunc_transpose_primalBridgeProj p φ), bmFunc_eq_dotProduct,
    dotProduct_ofLp_eq_innerSL]
  exact (innerSL ℝ _).continuous.measurable.aemeasurable

/-- Variance $\mathrm{Var}(v_P^{q_0}(\varphi)) =
\langle \varphi, \varphi \rangle_P - \langle \varphi, q_0 \rangle_P^2$. -/
theorem variance_bbFunc (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) :
    Var[bbFunc p φ; stdGaussian (EuclideanSpace ℝ ι)] =
      probInner p φ φ - probInner p φ (onesVec ι) ^ 2 := by
  rw [← covariance_self (aemeasurable_bbFunc p φ), covariance_bbFunc, sq]

/-- Nonnegativity $\langle \varphi, \varphi \rangle_P - \langle \varphi, q_0 \rangle_P^2 \ge 0$. -/
theorem sub_sq_probInner_onesVec_nonneg (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) :
    0 ≤ probInner p φ φ - probInner p φ (onesVec ι) ^ 2 := by
  rw [← variance_bbFunc]; exact variance_nonneg _ _

/-- Under `stdGaussian`, $v_P^{q_0}(\varphi)$ has Gaussian law
$\mathcal{N}(0, \langle \varphi, \varphi \rangle_P - \langle \varphi, q_0 \rangle_P^2)$. -/
theorem map_bbFunc_stdGaussian (p : StdSimplex ℝ≥0 ι) (φ : ι → ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (bbFunc p φ) =
      gaussianReal 0 (⟨probInner p φ φ - probInner p φ (onesVec ι) ^ 2,
        sub_sq_probInner_onesVec_nonneg p φ⟩ : ℝ≥0) := by
  have hfun := funext (bbFunc_eq_bmFunc_transpose_primalBridgeProj p φ)
  rw [hfun, map_bmFunc_stdGaussian]
  refine congrArg (gaussianReal 0) (Subtype.ext ?_)
  change probInner p ((primalBridgeProj p)ᵀ *ᵥ φ) ((primalBridgeProj p)ᵀ *ᵥ φ) = _
  rw [← variance_bmFunc, ← hfun, variance_bbFunc]

/-- Integral covariance formula
$\mathrm{Cov}(v_P^{q_0}(\varphi \circ x), v_P^{q_0}(\psi \circ x)) =
\int \varphi\psi\,\mathrm{d}P - (\int \varphi\,\mathrm{d}P)(\int \psi\,\mathrm{d}P)$. -/
theorem covariance_bbFunc_comp_eq_integral (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (φ ψ : ℝ → ℝ) :
    cov[bbFunc p (fun j ↦ φ (x j)), bbFunc p (fun j ↦ ψ (x j));
        stdGaussian (EuclideanSpace ℝ ι)] =
      (∫ s, φ s * ψ s ∂(discreteGridMeasure p x)) -
        (∫ s, φ s ∂(discreteGridMeasure p x)) * (∫ s, ψ s ∂(discreteGridMeasure p x)) := by
  rw [covariance_bbFunc, probInner_comp_eq_integral, probInner_onesVec_comp_eq_integral,
    probInner_onesVec_comp_eq_integral]
end FunctionalParametrization

/-! ### Section 2.3.2 & Section 2.4.1: Point-Parametric $P$-Brownian Bridge and Retrieval -/

section BbPoint
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Point-parametric $P$-Brownian bridge $v_P(t) = \sum_{x_j \le t} (\vec{\Delta v_P})_j$. -/
def bbAt (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  ∑ j : ι, if x j ≤ t then bbIncrementVec p z j else 0
lemma bbAt_def (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) (z : EuclideanSpace ℝ ι) :
    bbAt p x t z = ∑ j : ι, if x j ≤ t then bbIncrementVec p z j else 0 := rfl
@[simp, grind =] lemma bbAt_zero (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) : bbAt p x t 0 = 0 := by
  simp [bbAt_def, bbIncrementVec_def]

/-- Evaluating `bmFunc p` on $\mathbf{1}_{(-\infty, t]} \circ x$ recovers `bmAt p x t`. -/
theorem bmFunc_indicator_Iic_eq_bmAt (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ ι) :
    bmFunc p (fun j ↦ (Set.Iic t).indicator 1 (x j)) z = bmAt p x t z := by
  rw [bmFunc_def, dotProduct, bmAt_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : x j ≤ t <;> simp [hj]

/-- Evaluating `bbFunc p` on $\mathbf{1}_{(-\infty, t]} \circ x$ recovers `bbAt p x t`. -/
theorem bbFunc_indicator_Iic_eq_bbAt (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ ι) :
    bbFunc p (fun j ↦ (Set.Iic t).indicator 1 (x j)) z = bbAt p x t z := by
  rw [bbFunc_def, dotProduct, bbAt_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : x j ≤ t <;> simp [hj]
private lemma bbAt_eq_bbFunc_indicator (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    bbAt p x t = bbFunc p (fun j ↦ (Set.Iic t).indicator 1 (x j)) :=
  funext fun z ↦ (bbFunc_indicator_Iic_eq_bbAt p x t z).symm
private lemma probInner_indicator_Iic_onesVec (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    probInner p (fun j ↦ (Set.Iic t).indicator 1 (x j)) (onesVec ι) = discreteGridCdf p x t := by
  rw [probInner_onesVec_right, discreteGridCdf_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : x j ≤ t <;> simp [hj]

/-- Unconditional bridge decomposition $v_P(t) = w_P(t) - P(t)\,w_P(q_0)$. -/
theorem bbAt_eq_bmAt_sub_mul_bmFunc_onesVec (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ ι) :
    bbAt p x t z = bmAt p x t z - discreteGridCdf p x t * bmFunc p (onesVec ι) z := by
  rw [← bbFunc_indicator_Iic_eq_bbAt, bbFunc_eq_bmFunc_sub, bmFunc_indicator_Iic_eq_bmAt,
    probInner_indicator_Iic_onesVec]

/-- Evaluating `bbFunc p` on the strict indicator $\mathbf{1}_{(-\infty, t)} \circ x$ gives the
left-limit bridge expression. -/
theorem bbFunc_indicator_Iio_eq_sub_leftLim (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ ι) : bbFunc p (fun j ↦ (Set.Iio t).indicator 1 (x j)) z =
      (∑ j : ι, if x j < t then Real.sqrt (p.weights j : ℝ) * z j else 0) -
        Function.leftLim (discreteGridCdf p x) t * bmFunc p (onesVec ι) z := by
  rw [bbFunc_eq_bmFunc_sub]; congr 1
  · rw [bmFunc_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : x j < t <;> simp [hj]
  · congr 1; rw [probInner_onesVec_right, leftLim_discreteGridCdf]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : x j < t <;> simp [hj]

/-- Away from grid atoms ($\forall j, x_j \ne t$), `bbFunc p` on $\mathbf{1}_{(-\infty, t)} \circ x$
agrees with `bbAt p x t z`. -/
theorem bbFunc_indicator_Iio_eq_bbAt_of_forall_ne (p : StdSimplex ℝ≥0 ι) {x : ι → ℝ} {t : ℝ}
    (ht : ∀ j, x j ≠ t) (z : EuclideanSpace ℝ ι) :
    bbFunc p (fun j ↦ (Set.Iio t).indicator 1 (x j)) z = bbAt p x t z := by
  rw [← bbFunc_indicator_Iic_eq_bbAt]; congr 1 with j
  by_cases hle : x j ≤ t
  · rw [Set.indicator_of_mem (lt_of_le_of_ne hle (ht j)), Set.indicator_of_mem hle]
  · have hlt : x j ∉ Set.Iio t := fun h ↦ hle h.le
    rw [Set.indicator_of_notMem hlt, Set.indicator_of_notMem hle]

/-- `bbAt p x t` has expectation $0$ under `stdGaussian`. -/
@[simp] theorem integral_bbAt (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    ∫ z, bbAt p x t z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  simp_rw [← bbFunc_indicator_Iic_eq_bbAt]; exact integral_bbFunc p _

/-- Bridge covariance $\mathrm{Cov}(v_P(t), v_P(t')) = P(\min(t, t')) - P(t) P(t')$ for all
$t, t' \in \mathbb{R}$. -/
theorem covariance_bbAt (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t t' : ℝ) :
    cov[bbAt p x t, bbAt p x t'; stdGaussian (EuclideanSpace ℝ ι)] =
      discreteGridCdf p x (min t t') - discreteGridCdf p x t * discreteGridCdf p x t' := by
  rw [bbAt_eq_bbFunc_indicator p x t, bbAt_eq_bbFunc_indicator p x t', covariance_bbFunc,
    probInner_indicator_Iic_onesVec, probInner_indicator_Iic_onesVec]
  congr 1; rw [probInner_eq_sum, discreteGridCdf_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : x j ≤ t <;> by_cases h2 : x j ≤ t' <;> simp [h1, h2]

/-- Variance $\mathrm{Var}(v_P(t)) = P(t) - P(t)^2$ under `stdGaussian`. -/
theorem variance_bbAt (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    Var[bbAt p x t; stdGaussian (EuclideanSpace ℝ ι)] =
      discreteGridCdf p x t - discreteGridCdf p x t ^ 2 := by
  rw [bbAt_eq_bbFunc_indicator p x t, variance_bbFunc, probInner_indicator_Iic_onesVec]
  congr 1; rw [probInner_eq_sum, discreteGridCdf_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : x j ≤ t <;> simp [hj]

/-- Under `stdGaussian`, $v_P(t)$ has Gaussian law $\mathcal{N}(0, P(t) - P(t)^2)$. -/
theorem map_bbAt_stdGaussian (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (bbAt p x t) =
      gaussianReal 0 (⟨discreteGridCdf p x t - discreteGridCdf p x t ^ 2, by
        have h0 := discreteGridCdf_nonneg p x t; have h1 := discreteGridCdf_le_one p x t
        nlinarith⟩ : ℝ≥0) := by
  have hfun := bbAt_eq_bbFunc_indicator p x t
  rw [hfun, map_bbFunc_stdGaussian]
  refine congrArg (gaussianReal 0) (Subtype.ext ?_)
  change probInner p _ _ - probInner p _ (onesVec ι) ^ 2 = _
  rw [← variance_bbFunc, ← hfun, variance_bbAt]

/-- For $t_1 \le t_2$, $\mathrm{Var}(v_P(t_2) - v_P(t_1)) =
(P(t_2) - P(t_1)) - (P(t_2) - P(t_1))^2$. -/
theorem variance_bbAt_sub_bbAt (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    Var[fun z ↦ bbAt p x t₂ z - bbAt p x t₁ z; stdGaussian (EuclideanSpace ℝ ι)] =
      (discreteGridCdf p x t₂ - discreteGridCdf p x t₁) -
        (discreteGridCdf p x t₂ - discreteGridCdf p x t₁) ^ 2 := by
  let ind (t : ℝ) : ι → ℝ := fun j ↦ (Set.Iic t).indicator 1 (x j)
  have hsub : (fun z ↦ bbAt p x t₂ z - bbAt p x t₁ z) = bbFunc p (ind t₂ - ind t₁) := by
    ext z; rw [bbFunc_sub_left, bbFunc_indicator_Iic_eq_bbAt, bbFunc_indicator_Iic_eq_bbAt]
  rw [hsub, variance_bbFunc]
  have hmean : probInner p (ind t₂ - ind t₁) (onesVec ι) =
      discreteGridCdf p x t₂ - discreteGridCdf p x t₁ := by
    rw [probInner_def, sub_dotProduct, ← probInner_def, ← probInner_def,
      probInner_indicator_Iic_onesVec, probInner_indicator_Iic_onesVec]
  have hsq : probInner p (ind t₂ - ind t₁) (ind t₂ - ind t₁) =
      discreteGridCdf p x t₂ - discreteGridCdf p x t₁ := by
    rw [probInner_eq_sum, discreteGridCdf_apply, discreteGridCdf_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : x j ≤ t₁
    · simp [ind, h1, h1.trans ht]
    · by_cases h2 : x j ≤ t₂ <;> simp [ind, h1, h2]
  rw [hsq, hmean]
end BbPoint

section BbOrderedGrid
variable {N : ℕ}
/-- Vectorized $P$-Brownian bridge $\vec{v_P} = J \vec{\Delta v_P}$ on `Fin N`. -/
def bbVec (p : StdSimplex ℝ≥0 (Fin N)) (z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (accumMatrix N) (bbIncrementVec p z)
lemma bbVec_def (p : StdSimplex ℝ≥0 (Fin N)) (z : EuclideanSpace ℝ (Fin N)) :
    bbVec p z = Matrix.toEuclideanCLM (𝕜 := ℝ) (accumMatrix N) (bbIncrementVec p z) := rfl
@[simp, grind =]
lemma bbVec_apply (p : StdSimplex ℝ≥0 (Fin N)) (z : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    bbVec p z k = ∑ j ≤ k, bbIncrementVec p z j := by
  rw [bbVec_def]; change (accumMatrix N *ᵥ (bbIncrementVec p z).ofLp) k = _
  simp only [mulVec_accumMatrix_apply]
private lemma bbVec_eq_toEuclideanCLM (p : StdSimplex ℝ≥0 (Fin N)) : bbVec p =
      ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ)
        (accumMatrix N * (primalBridgeProj p * diagSqrtProbMatrix p))) := by
  funext z; rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ← bbIncrementVec_eq_toEuclideanCLM, ← bbVec_def]

/-- Vectorized $P$-Brownian bridge `bbVec p` has expectation $0$ under `stdGaussian`. -/
@[simp] theorem integral_bbVec (p : StdSimplex ℝ≥0 (Fin N)) :
    ∫ z, bbVec p z ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) = 0 := by
  simp_rw [congrFun (bbVec_eq_toEuclideanCLM p)]; exact integral_toEuclideanCLM_stdGaussian _

/-- The covariance matrix of $\vec{v_P}$ under `stdGaussian` equals
$J (D_p - D_p q_0 q_0^T D_p) J^T$. -/
@[simp] theorem covMatrix_map_bbVec (p : StdSimplex ℝ≥0 (Fin N)) :
    TauCeti.covMatrix ((stdGaussian (EuclideanSpace ℝ (Fin N))).map (bbVec p)) =
      accumMatrix N *
        (diagProbMatrix p -
          diagProbMatrix p * Matrix.vecMulVec (onesVec (Fin N)) (onesVec (Fin N)) *
            diagProbMatrix p) * (accumMatrix N)ᵀ := by
  let A := accumMatrix N
  let P := primalBridgeProj p
  let S := diagSqrtProbMatrix p
  rw [bbVec_eq_toEuclideanCLM, covMatrix_map_toEuclideanCLM_stdGaussian]
  simp only [Matrix.transpose_mul, transpose_diagSqrtProbMatrix]
  calc
    A * (P * S) * (S * Pᵀ * Aᵀ) = A * (P * (S * S) * Pᵀ) * Aᵀ := by noncomm_ring
    _ = A * (diagProbMatrix p -
          diagProbMatrix p * Matrix.vecMulVec (onesVec (Fin N)) (onesVec (Fin N)) *
            diagProbMatrix p) * Aᵀ := by
        rw [diagSqrtProbMatrix_mul_self, primalBridgeProj_mul_diagProbMatrix_mul_transpose]

/-- Under `StrictMono x` and `[NeZero N]`, $v_P(t) = w_P(t) - P(t)\,w_P(x_{N-1})$ for all
$t \in \mathbb{R}$. -/
theorem bbAt_eq_bmAt_sub_mul_bmAt_last [NeZero N] (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) (t : ℝ) (z : EuclideanSpace ℝ (Fin N)) : bbAt p x t z =
      bmAt p x t z -
        discreteGridCdf p x t * bmAt p x (x ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩) z := by
  rw [bbAt_eq_bmAt_sub_mul_bmFunc_onesVec]; congr 2; rw [bmFunc_eq_sum, bmAt_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : x j ≤ x ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ :=
    hx.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))
  simp [onesVec_apply, hj]

/-- Under `StrictMono x` and `[NeZero N]`, $v_P(t) = 0$ whenever $t \ge x_{N-1}$. -/
theorem bbAt_eq_zero_of_le [NeZero N] (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) {t : ℝ} (ht : x ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ ≤ t)
    (z : EuclideanSpace ℝ (Fin N)) : bbAt p x t z = 0 := by
  rw [bbAt_eq_bmAt_sub_mul_bmAt_last p hx t z, discreteGridCdf_eq_one_of_le p hx ht, one_mul]
  have hbm : bmAt p x t z = bmAt p x (x ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩) z := by
    simp only [bmAt_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : x j ≤ x ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ :=
      hx.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))
    simp [hj, hj.trans ht]
  rw [hbm, sub_self]

/-- Under `StrictMono x`, for $t \in \mathrm{gridCell}\,x\,k$,
$v_P(t) = \sum_{j \le k} (\vec{\Delta v_P})_j$. -/
theorem bbAt_eq_sum_ic_of_mem_gridCell (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) {k : Fin N} {t : ℝ} (ht : t ∈ gridCell x k)
    (z : EuclideanSpace ℝ (Fin N)) : bbAt p x t z = ∑ j ≤ k, bbIncrementVec p z j := by
  rw [bbAt_def, ← Finset.sum_filter]; congr 1; ext j; simp [le_iff_of_mem_gridCell hx ht]

/-- Matrix–vector expression $v_P(t) = j_k^T \vec{\Delta v_P}$ for
$t \in \mathrm{gridCell}\,x\,k$. -/
theorem bbAt_eq_prefixOnesVec_dotProduct_of_mem_gridCell (p : StdSimplex ℝ≥0 (Fin N))
    {x : Fin N → ℝ} (hx : StrictMono x) {k : Fin N} {t : ℝ} (ht : t ∈ gridCell x k)
    (z : EuclideanSpace ℝ (Fin N)) :
    bbAt p x t z = prefixOnesVec k ⬝ᵥ (bbIncrementVec p z).ofLp := by
  rw [bbAt_eq_sum_ic_of_mem_gridCell p hx ht z, prefixOnesVec_dotProduct]

/-- Cell specialization
$\mathrm{Cov}(v_P(t), v_P(t')) = \sum_{j \le k} p_j - (\sum_{j \le k} p_j)(\sum_{j \le l} p_j)$
for $t \in \mathrm{gridCell}\,x\,k$, $t' \in \mathrm{gridCell}\,x\,l$, and $k \le l$. -/
theorem covariance_bbAt_of_mem_gridCell (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) {k l : Fin N} (hkl : k ≤ l) {t t' : ℝ}
    (ht : t ∈ gridCell x k) (ht' : t' ∈ gridCell x l) :
    cov[bbAt p x t, bbAt p x t'; stdGaussian (EuclideanSpace ℝ (Fin N))] =
      (∑ j ≤ k, (p.weights j : ℝ)) -
        (∑ j ≤ k, (p.weights j : ℝ)) * (∑ j ≤ l, (p.weights j : ℝ)) := by
  rw [covariance_bbAt,
    discreteGridCdf_eq_sum_ic_of_mem_gridCell p hx (min_mem_gridCell_of_le hx hkl ht ht'),
    discreteGridCdf_eq_sum_ic_of_mem_gridCell p hx ht,
    discreteGridCdf_eq_sum_ic_of_mem_gridCell p hx ht']

/-- Increment identity $v_P(t_2) - v_P(t_1) = (j_m - j_k)^T \vec{\Delta v_P}$ on grid cells. -/
theorem bbAt_sub_bbAt_eq_sub_prefixOnesVec_dotProduct (p : StdSimplex ℝ≥0 (Fin N))
    {x : Fin N → ℝ} (hx : StrictMono x) {k m : Fin N} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ gridCell x k) (ht₂ : t₂ ∈ gridCell x m) (z : EuclideanSpace ℝ (Fin N)) :
    bbAt p x t₂ z - bbAt p x t₁ z =
      (prefixOnesVec m - prefixOnesVec k) ⬝ᵥ (bbIncrementVec p z).ofLp := by
  rw [bbAt_eq_prefixOnesVec_dotProduct_of_mem_gridCell p hx ht₁ z,
    bbAt_eq_prefixOnesVec_dotProduct_of_mem_gridCell p hx ht₂ z, ← sub_dotProduct]

/-- For $t_1 \in \mathrm{gridCell}\,x\,k$ and $t_2 \in \mathrm{gridCell}\,x\,m$ with $k \le m$,
$\mathrm{Var}(v_P(t_2) - v_P(t_1)) = \sum_{k < j \le m} p_j - (\sum_{k < j \le m} p_j)^2$. -/
theorem variance_bbAt_sub_bbAt_of_mem_gridCell (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) {k m : Fin N} (hkm : k ≤ m) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ gridCell x k) (ht₂ : t₂ ∈ gridCell x m) :
    Var[fun z ↦ bbAt p x t₂ z - bbAt p x t₁ z; stdGaussian (EuclideanSpace ℝ (Fin N))] =
      (∑ j ∈ Finset.Ioc k m, (p.weights j : ℝ)) -
        (∑ j ∈ Finset.Ioc k m, (p.weights j : ℝ)) ^ 2 := by
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · have heq0 : (fun z : EuclideanSpace ℝ (Fin N) ↦ bbAt p x t₂ z - bbAt p x t₁ z) = 0 := by
      ext z; rw [Pi.zero_apply, bbAt_sub_bbAt_eq_sub_prefixOnesVec_dotProduct p hx ht₁ ht₂ z,
        prefixOnesVec_sub_dotProduct le_rfl, Finset.Ioc_self, Finset.sum_empty]
    simp [heq0]
  · have htt : t₁ ≤ t₂ := (lt_of_mem_gridCell_of_lt hx hlt ht₁).le.trans (le_of_mem_gridCell ht₂)
    rw [variance_bbAt_sub_bbAt p x htt,
      discreteGridCdf_sub_eq_sum_Ioc_of_mem_gridCell p hx hkm ht₁ ht₂]
end BbOrderedGrid

/-- Under `StrictMono x`, evaluating `bbFunc p` on $\mathbf{1}_{(-\infty, x_{k+1})} \circ x$
recovers coordinate $k$ of `bbVec p z`. -/
theorem bbFunc_indicator_Iio_succ_eq_bbVec {n : ℕ} (p : StdSimplex ℝ≥0 (Fin (n + 1)))
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (k : Fin n) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    bbFunc p (fun j ↦ (Set.Iio (x k.succ)).indicator 1 (x j)) z = bbVec p z k.castSucc := by
  have hiff (j : Fin (n + 1)) : x j < x k.succ ↔ j ≤ k.castSucc := by
    rw [hx.lt_iff_lt, Fin.lt_def, Fin.val_succ, Nat.lt_succ_iff, ← Fin.val_castSucc k, ← Fin.le_def]
  rw [bbFunc_def, dotProduct, bbVec_apply]
  trans ∑ j ∈ Finset.univ.filter (· ≤ k.castSucc), bbIncrementVec p z j
  · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ≤ k.castSucc <;> simp [hiff j, hj]
  · congr 1; ext j; simp

/-- On a two-point strictly increasing grid with positive weights $p_0 = p_1 = 1/2$, evaluating
`bbFunc p` on $\mathbf{1}_{(-\infty, x_0)} \circ x$ differs from `bbAt p x (x 0) z`. -/
theorem exists_strictMono_pos_weights_bbFunc_indicator_Iio_ne_bbAt :
    ∃ (p : StdSimplex ℝ≥0 (Fin 2)) (x : Fin 2 → ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      StrictMono x ∧ (∀ j : Fin 2, 0 < p.weights j) ∧
        bbFunc p (fun j ↦ (Set.Iio (x 0)).indicator 1 (x j)) z ≠ bbAt p x (x 0) z := by
  let p : StdSimplex ℝ≥0 (Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ≥0)
      nonneg := fun _ ↦ by simp
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; ext; push_cast; norm_num }
  let x : Fin 2 → ℝ := ![0, 1]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨p, x, z, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x],
    fun _ ↦ by change (0 : ℝ≥0) < (1 / 2 : ℝ≥0); norm_num, ?_⟩
  have h_ind : (fun j : Fin 2 ↦ (Set.Iio (x 0)).indicator (1 : ℝ → ℝ) (x j)) = 0 := by
    ext j; fin_cases j <;> simp [x]
  rw [h_ind, bbFunc_zero_left]; intro h_eq
  have h_val : bbAt p x (x 0) z = Real.sqrt (1 / 2 : ℝ) / 2 := by
    rw [bbAt_def, Fin.sum_univ_two]
    have hx0 : x 0 ≤ x 0 := le_rfl
    have hx1 : ¬ x 1 ≤ x 0 := by simp [x]
    simp only [hx0, hx1, ↓reduceIte, add_zero, bbIncrementVec_apply, Fin.sum_univ_two]
    have hp0 : (p.weights 0 : ℝ) = 1 / 2 := by change ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2; norm_num
    have hp1 : (p.weights 1 : ℝ) = 1 / 2 := by change ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2; norm_num
    rw [hp0, hp1, show z 0 = 1 from rfl, show z 1 = 0 from rfl]; ring
  have hpos : 0 < Real.sqrt (1 / 2 : ℝ) / 2 := by positivity
  linarith

end Papers.arxiv_2101_07795
