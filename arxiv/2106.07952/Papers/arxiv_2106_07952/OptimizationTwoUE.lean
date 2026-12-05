module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Laura
   Cottatellucci, David Gesbert, "Enforcing Statistical Orthogonality in Massive MIMO Systems
   via Covariance Shaping", arXiv:2106.07952 (v2), https://arxiv.org/abs/2106.07952. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BlockGaussSeidel.Basic
public import Papers.arxiv_2106_07952.SpatialCorrelation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Two-UE Covariance Shaping Optimization (Problem (P1), Algorithm 1, and Proposition 2)

Formalizes the two-UE covariance shaping problem `(P1)`, the slice coefficient
`η_{j,mn}(v_j)` (Eq. (27)), the generalized Rayleigh quotient slice equivalence (Eq. (28)) and
closed-form generalized eigenvector update (Eq. (29)), smoothness away from `0` together with
a discontinuity witness at `0`, Algorithm 1, and Proposition 2 from
Section IV.A of Mursia, Atzeni, Cottatellucci, and Gesbert (`arXiv:2106.07952v2`) under standard
Lean axioms:

1. **Problem `(P1)` and slice coefficients**: `twoUEObjective`, its `[0, 1]` bounds, symmetry,
   nonzero complex scale invariance, `etaCoeff`, and `twoUESliceNum` with exact quadratic-form
   representation, Hermiticity, and positive semidefiniteness.
2. **Slice equivalence and closed-form update**: equivalence of each coordinate slice of
   `twoUEObjective` with `Matrix.euclideanGenRayleigh`, and unit generalized eigenvector update
   `twoUESliceMinVec` attaining the global slice minimum over the unit sphere, punctured unit
   ball, and nonzero vectors.
3. **Smoothness away from zero and boundary singularity**: `ContDiffAt ℝ ⊤` smoothness and
   Fréchet differentiability on `{v | v ≠ 0} ×ˢ {v | v ≠ 0}`, continuity on the product of unit
   spheres and punctured unit balls, and `twoUEObjective_discontinuous_at_zero_witness` showing
   why relaxing `‖v‖ = 1` to the ball in `main.tex:350` must exclude `0`.
4. **Algorithm 1 and Proposition 2**: `algA1Step`, `algA1Seq`, sphere feasibility, verification
   of `Optimization.IsTwoBlockGSSeq` on both the sphere and punctured unit ball, monotone
   objective descent, cluster-point existence, Grippo–Sciandrone blockwise global optimality,
   vanishing full Fréchet derivative `fderiv ℝ (twoUEObjective Cov₁ Cov₂) v* = 0`, Riemannian
   tangent-sphere stationarity, and relaxed unit-ball variational inequality stationarity.

## Main declarations

- `Papers.arxiv_2106_07952.twoUEObjective`,
  `Papers.arxiv_2106_07952.twoUEObjective_def`,
  `Papers.arxiv_2106_07952.twoUEObjective_nonneg`,
  `Papers.arxiv_2106_07952.twoUEObjective_le_one`,
  `Papers.arxiv_2106_07952.etaCoeff`,
  `Papers.arxiv_2106_07952.etaCoeff_def`,
  `Papers.arxiv_2106_07952.twoUESliceNum`,
  `Papers.arxiv_2106_07952.twoUESliceNum_def`,
  `Papers.arxiv_2106_07952.twoUESliceNum_quadForm`,
  `Papers.arxiv_2106_07952.twoUESliceNum_isHermitian`,
  `Papers.arxiv_2106_07952.twoUESliceNum_posSemidef`.
- `Papers.arxiv_2106_07952.twoUEObjective_eq_euclideanGenRayleigh_left`,
  `Papers.arxiv_2106_07952.twoUEObjective_eq_euclideanGenRayleigh_right`,
  `Papers.arxiv_2106_07952.twoUESliceMinVec`,
  `Papers.arxiv_2106_07952.norm_twoUESliceMinVec`,
  `Papers.arxiv_2106_07952.twoUESliceMinVec_eigenvector`,
  `Papers.arxiv_2106_07952.isMinOn_sphere_twoUESliceMinVec_left`,
  `Papers.arxiv_2106_07952.isMinOn_puncturedBall_twoUESliceMinVec_left`,
  `Papers.arxiv_2106_07952.isMinOn_sphere_twoUESliceMinVec_right`,
  `Papers.arxiv_2106_07952.isMinOn_puncturedBall_twoUESliceMinVec_right`.
- `Papers.arxiv_2106_07952.contDiffAt_twoUEObjective`,
  `Papers.arxiv_2106_07952.differentiableAt_twoUEObjective`,
  `Papers.arxiv_2106_07952.continuousOn_twoUEObjective_nonzero`,
  `Papers.arxiv_2106_07952.continuousOn_twoUEObjective_sphere`,
  `Papers.arxiv_2106_07952.twoUEObjective_zero_left`,
  `Papers.arxiv_2106_07952.twoUEObjective_discontinuous_at_zero_witness`.
- `Papers.arxiv_2106_07952.algA1Step`,
  `Papers.arxiv_2106_07952.algA1Seq`,
  `Papers.arxiv_2106_07952.algA1Seq_mem_sphere`,
  `Papers.arxiv_2106_07952.isTwoBlockGSSeq_algA1Seq_sphere`,
  `Papers.arxiv_2106_07952.isTwoBlockGSSeq_algA1Seq_puncturedBall`,
  `Papers.arxiv_2106_07952.algA1Seq_antitone_obj`,
  `Papers.arxiv_2106_07952.algA1Seq_exists_mapClusterPt`,
  `Papers.arxiv_2106_07952.prop_twoUE_algA1`.

## Source correspondence

`arXiv:2106.07952v2`, Section IV.A:
- Problem `(P1)`: `twoUEObjective`, `twoUEObjective_nonneg`, `twoUEObjective_le_one`.
- Eq. (27): `etaCoeff`, `twoUESliceNum`, `twoUESliceNum_quadForm`.
- Eqs. (28)–(29): `twoUEObjective_eq_euclideanGenRayleigh_left`,
  `twoUEObjective_eq_euclideanGenRayleigh_right`, `twoUESliceMinVec`,
  `twoUESliceMinVec_eigenvector`, `isMinOn_sphere_twoUESliceMinVec_left`,
  `isMinOn_puncturedBall_twoUESliceMinVec_left`, `isMinOn_sphere_twoUESliceMinVec_right`,
  `isMinOn_puncturedBall_twoUESliceMinVec_right`.
- Algorithm 1: `algA1Step`, `algA1Seq`, `algA1Seq_mem_sphere`, `algA1Seq_antitone_obj`.
- Proposition 2: `isTwoBlockGSSeq_algA1Seq_sphere`, `isTwoBlockGSSeq_algA1Seq_puncturedBall`,
  `algA1Seq_exists_mapClusterPt`, `prop_twoUE_algA1`.

## Formalization notes

In the proof of Proposition 2 (`main.tex:350`), relaxing the sphere constraint `‖v_k‖^2 = 1` to
`‖v_k‖^2 ≤ 1` must exclude the origin (`0 < ‖v_k‖ ≤ 1`), since `δ(v_k, v_j)` is singular and
discontinuous at `v_k = 0` (`twoUEObjective_discontinuous_at_zero_witness`).
-/

public section

open Bornology Filter Metric Set
open PaperLib
open scoped ComplexOrder InnerProductSpace Matrix Topology

namespace Papers.arxiv_2106_07952

section ProblemP1AndSliceCoeffs

variable {M N : ℕ}

/-- Two-UE covariance shaping objective `δ(v₁, v₂)` for problem `(P1)` (`eq:P1`). -/
noncomputable def twoUEObjective
    (Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)) : ℝ :=
  spatialCorrelation Cov₁ Cov₂ p.1 p.2

/-- Definitional unfolding of `twoUEObjective`. -/
theorem twoUEObjective_def
    (Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)) :
    twoUEObjective Cov₁ Cov₂ p = spatialCorrelation Cov₁ Cov₂ p.1 p.2 := by
  rfl

/-- `twoUEObjective` is nonnegative for positive-semidefinite channel covariances. -/
theorem twoUEObjective_nonneg
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.PosSemidef) (hCov₂ : Cov₂.PosSemidef)
    (p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)) :
    0 ≤ twoUEObjective Cov₁ Cov₂ p :=
  spatialCorrelation_nonneg hCov₁ hCov₂ p.1 p.2

/-- `twoUEObjective` is bounded above by `1` for positive-semidefinite channel covariances. -/
theorem twoUEObjective_le_one
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.PosSemidef) (hCov₂ : Cov₂.PosSemidef)
    (p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)) :
    twoUEObjective Cov₁ Cov₂ p ≤ 1 :=
  spatialCorrelation_le_one hCov₁ hCov₂ p.1 p.2

/-- Symmetry of `twoUEObjective` under swapping the two UEs. -/
theorem twoUEObjective_symm
    (Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v₁ v₂ : EuclideanSpace ℂ (Fin N)) :
    twoUEObjective Cov₁ Cov₂ (v₁, v₂) = twoUEObjective Cov₂ Cov₁ (v₂, v₁) :=
  spatialCorrelation_symm Cov₁ Cov₂ v₁ v₂

/-- Left invariance of `twoUEObjective` under nonzero complex scalar multiplication. -/
theorem twoUEObjective_smul_left
    (Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    {c : ℂ} (hc : c ≠ 0) (v₁ v₂ : EuclideanSpace ℂ (Fin N)) :
    twoUEObjective Cov₁ Cov₂ (c • v₁, v₂) = twoUEObjective Cov₁ Cov₂ (v₁, v₂) :=
  spatialCorrelation_smul_left Cov₁ Cov₂ hc v₁ v₂

/-- Right invariance of `twoUEObjective` under nonzero complex scalar multiplication. -/
theorem twoUEObjective_smul_right
    (Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v₁ : EuclideanSpace ℂ (Fin N)) {c : ℂ} (hc : c ≠ 0) (v₂ : EuclideanSpace ℂ (Fin N)) :
    twoUEObjective Cov₁ Cov₂ (v₁, c • v₂) = twoUEObjective Cov₁ Cov₂ (v₁, v₂) :=
  spatialCorrelation_smul_right Cov₁ Cov₂ v₁ hc v₂

/-- Normalized slice weighting coefficient `η_{j,mn}(v_j)` (`eq:etaj`). -/
noncomputable def etaCoeff
    (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) (m n : Fin M) : ℂ :=
  (star v.ofLp ⬝ᵥ (covBlock Cov m n)ᴴ *ᵥ v.ofLp) /
    (star v.ofLp ⬝ᵥ ueCovariance Cov *ᵥ v.ofLp)

/-- Definitional unfolding of `etaCoeff`. -/
theorem etaCoeff_def
    (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) (m n : Fin M) :
    etaCoeff Cov v m n =
      (star v.ofLp ⬝ᵥ (covBlock Cov m n)ᴴ *ᵥ v.ofLp) /
        (star v.ofLp ⬝ᵥ ueCovariance Cov *ᵥ v.ofLp) := by
  rfl

/-- Numerator matrix `∑_{m,n} η_{j,mn}(v_j) Σ_{k,mn}` of the `k`-th slice subproblem
(`eq:P1_1`). -/
noncomputable def twoUESliceNum
    (Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v_j : EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ m : Fin M, ∑ n : Fin M, etaCoeff Cov_j v_j m n • covBlock Cov_k m n

/-- Definitional unfolding of `twoUESliceNum`. -/
theorem twoUESliceNum_def
    (Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v_j : EuclideanSpace ℂ (Fin N)) :
    twoUESliceNum Cov_k Cov_j v_j =
      ∑ m : Fin M, ∑ n : Fin M, etaCoeff Cov_j v_j m n • covBlock Cov_k m n := by
  rfl

private lemma quadForm_conjTranspose (A : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    star (star x ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ Aᴴ *ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma quadForm_isReal_of_isHermitian {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (x : Fin N → ℂ) :
    star (star x ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ A *ᵥ x := by
  rw [quadForm_conjTranspose, hA.eq]

/-- Exact quadratic-form identity for `twoUESliceNum`: for Hermitian `Σ_j`,
`v_kᴴ (twoUESliceNum Σ_k Σ_j v_j) v_k = tr(PhiBar_k(v_k) PhiBar_j(v_j)) / tr(PhiBar_j(v_j))`. -/
theorem twoUESliceNum_quadForm
    (Cov_k : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    {Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hCov_j : Cov_j.IsHermitian)
    (v_k v_j : EuclideanSpace ℂ (Fin N)) :
    star v_k.ofLp ⬝ᵥ twoUESliceNum Cov_k Cov_j v_j *ᵥ v_k.ofLp =
      (effCov Cov_k v_k * effCov Cov_j v_j).trace / (effCov Cov_j v_j).trace := by
  rw [twoUESliceNum_def, Matrix.sum_mulVec, dotProduct_sum]
  have hterm : ∀ m n : Fin M,
      star v_k.ofLp ⬝ᵥ (etaCoeff Cov_j v_j m n • covBlock Cov_k m n) *ᵥ v_k.ofLp =
        ((star v_k.ofLp ⬝ᵥ covBlock Cov_k m n *ᵥ v_k.ofLp) *
          (star v_j.ofLp ⬝ᵥ (covBlock Cov_j m n)ᴴ *ᵥ v_j.ofLp)) /
            (effCov Cov_j v_j).trace := by
    intro m n
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, etaCoeff_def,
      trace_effCov Cov_j v_j]
    ring
  calc
    (∑ m : Fin M, star v_k.ofLp ⬝ᵥ
        ((∑ n : Fin M, etaCoeff Cov_j v_j m n • covBlock Cov_k m n) *ᵥ v_k.ofLp))
        = ∑ m : Fin M, ∑ n : Fin M,
            star v_k.ofLp ⬝ᵥ (etaCoeff Cov_j v_j m n • covBlock Cov_k m n) *ᵥ v_k.ofLp := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Matrix.sum_mulVec, dotProduct_sum]
    _ = ∑ m : Fin M, ∑ n : Fin M,
          ((star v_k.ofLp ⬝ᵥ covBlock Cov_k m n *ᵥ v_k.ofLp) *
            (star v_j.ofLp ⬝ᵥ (covBlock Cov_j m n)ᴴ *ᵥ v_j.ofLp)) /
              (effCov Cov_j v_j).trace := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ hterm m n
    _ = (∑ m : Fin M, ∑ n : Fin M,
          (star v_k.ofLp ⬝ᵥ covBlock Cov_k m n *ᵥ v_k.ofLp) *
            (star v_j.ofLp ⬝ᵥ (covBlock Cov_j m n)ᴴ *ᵥ v_j.ofLp)) /
              (effCov Cov_j v_j).trace := by
          simp_rw [← Finset.sum_div]
    _ = (effCov Cov_k v_k * effCov Cov_j v_j).trace / (effCov Cov_j v_j).trace := by
          rw [trace_effCov_mul_effCov_eq_block_sum Cov_k hCov_j v_k v_j]

/-- `twoUESliceNum Cov_k Cov_j v_j` is Hermitian whenever `Cov_k` and `Cov_j` are Hermitian. -/
theorem twoUESliceNum_isHermitian
    {Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov_k : Cov_k.IsHermitian) (hCov_j : Cov_j.IsHermitian)
    (v_j : EuclideanSpace ℂ (Fin N)) :
    (twoUESliceNum Cov_k Cov_j v_j).IsHermitian := by
  have hden_star :
      star (star v_j.ofLp ⬝ᵥ ueCovariance Cov_j *ᵥ v_j.ofLp) =
        star v_j.ofLp ⬝ᵥ ueCovariance Cov_j *ᵥ v_j.ofLp :=
    quadForm_isReal_of_isHermitian (ueCovariance_isHermitian hCov_j) v_j.ofLp
  have heta_star : ∀ m n : Fin M, star (etaCoeff Cov_j v_j m n) = etaCoeff Cov_j v_j n m := by
    intro m n
    simp only [etaCoeff_def, star_div₀, hden_star, quadForm_conjTranspose,
      Matrix.conjTranspose_conjTranspose, covBlock_conjTranspose hCov_j n m]
  rw [Matrix.IsHermitian, twoUESliceNum_def, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [heta_star m n, covBlock_conjTranspose hCov_k m n]

/-- `twoUESliceNum Cov_k Cov_j v_j` is positive semidefinite whenever `Cov_k` and `Cov_j` are
positive semidefinite (even when `v_j = 0`, where `twoUESliceNum = 0`). -/
theorem twoUESliceNum_posSemidef
    {Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov_k : Cov_k.PosSemidef) (hCov_j : Cov_j.PosSemidef)
    (v_j : EuclideanSpace ℂ (Fin N)) :
    (twoUESliceNum Cov_k Cov_j v_j).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨twoUESliceNum_isHermitian hCov_k.isHermitian hCov_j.isHermitian v_j, fun x ↦ ?_⟩
  let v_k : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 x
  have hx_eq : star x ⬝ᵥ twoUESliceNum Cov_k Cov_j v_j *ᵥ x =
      (effCov Cov_k v_k * effCov Cov_j v_j).trace / (effCov Cov_j v_j).trace :=
    twoUESliceNum_quadForm Cov_k hCov_j.isHermitian v_k v_j
  have hΦk : (effCov Cov_k v_k).PosSemidef := effCov_posSemidef hCov_k v_k
  have hΦj : (effCov Cov_j v_j).PosSemidef := effCov_posSemidef hCov_j v_j
  have hnum_real : (((effCov Cov_k v_k * effCov Cov_j v_j).trace.re : ℝ) : ℂ) =
      (effCov Cov_k v_k * effCov Cov_j v_j).trace :=
    hΦk.ofReal_re_trace_mul hΦj
  have hden_real : (((effCov Cov_j v_j).trace.re : ℝ) : ℂ) = (effCov Cov_j v_j).trace := by
    have h := Matrix.PosSemidef.one.ofReal_re_trace_mul hΦj
    simpa [Matrix.one_mul] using h
  have hnum_nonneg : 0 ≤ (effCov Cov_k v_k * effCov Cov_j v_j).trace.re :=
    hΦk.re_trace_mul_nonneg hΦj
  have hden_nonneg : 0 ≤ (effCov Cov_j v_j).trace.re := by
    simpa only [Matrix.one_mul, RCLike.re_to_complex] using
      Matrix.PosSemidef.one.re_trace_mul_nonneg hΦj
  rw [hx_eq, ← hnum_real, ← hden_real, ← Complex.ofReal_div]
  exact Complex.zero_le_real.mpr (div_nonneg hnum_nonneg hden_nonneg)

end ProblemP1AndSliceCoeffs

section SliceEquivalenceAndMinimizer

variable {M N : ℕ}

private lemma inner_toEuclideanLin_eq_dotProduct
    (A : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    ⟪v, A.toEuclideanLin v⟫_ℂ = star v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, dotProduct,
    Matrix.mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]; rfl

private lemma effCov_re_trace_pos
    {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hR : (ueCovariance Cov).PosDef) {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0) :
    0 < (effCov Cov v).trace.re := by
  have htr : (effCov Cov v).trace = star v.ofLp ⬝ᵥ ueCovariance Cov *ᵥ v.ofLp :=
    trace_effCov Cov v
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (PiLp.ext fun i ↦ congrFun h i)
  simpa [htr, RCLike.re_to_complex] using hR.re_dotProduct_pos hv'

private lemma effCov_ofReal_re_trace
    {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hR : (ueCovariance Cov).IsHermitian) (v : EuclideanSpace ℂ (Fin N)) :
    (((effCov Cov v).trace.re : ℝ) : ℂ) = (effCov Cov v).trace := by
  rw [trace_effCov]
  exact Complex.conj_eq_iff_re.mp (quadForm_isReal_of_isHermitian hR v.ofLp)

/-- Left slice equivalence (`eq:P1_1`): for `v₂ ≠ 0`, Hermitian `Σ₂`, and positive-definite UE
receive covariances `R₁, R₂`, `twoUEObjective Cov₁ Cov₂ (v₁, v₂)` equals the generalized Rayleigh
quotient of `(twoUESliceNum Cov₁ Cov₂ v₂, ueCovariance Cov₁)` at `v₁`. -/
theorem twoUEObjective_eq_euclideanGenRayleigh_left
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₂ : EuclideanSpace ℂ (Fin N)} (hv₂ : v₂ ≠ 0) (v₁ : EuclideanSpace ℂ (Fin N)) :
    twoUEObjective Cov₁ Cov₂ (v₁, v₂) =
      Matrix.euclideanGenRayleigh (twoUESliceNum Cov₁ Cov₂ v₂) (ueCovariance Cov₁) v₁ := by
  have hden₂_real : (((effCov Cov₂ v₂).trace.re : ℝ) : ℂ) = (effCov Cov₂ v₂).trace :=
    effCov_ofReal_re_trace hR₂.isHermitian v₂
  have hnum_re :
      (⟪v₁, (twoUESliceNum Cov₁ Cov₂ v₂).toEuclideanLin v₁⟫_ℂ).re =
        (effCov Cov₁ v₁ * effCov Cov₂ v₂).trace.re / (effCov Cov₂ v₂).trace.re := by
    rw [inner_toEuclideanLin_eq_dotProduct,
      twoUESliceNum_quadForm Cov₁ hCov₂ v₁ v₂, ← hden₂_real, Complex.div_ofReal_re,
      Complex.ofReal_re]
  rw [twoUEObjective_def, spatialCorrelation_def, Matrix.euclideanGenRayleigh_eq_re_inner]
  simp only [RCLike.re_to_complex]
  rw [hnum_re, ← re_trace_effCov_eq_inner Cov₁ v₁]
  by_cases hv₁ : v₁ = 0
  · subst hv₁
    have htr0 : (effCov Cov₁ 0).trace.re = 0 := by
      simp [Matrix.trace, effCov_apply]
    simp [htr0]
  · have hpos₁ : 0 < (effCov Cov₁ v₁).trace.re := effCov_re_trace_pos hR₁ hv₁
    have hpos₂ : 0 < (effCov Cov₂ v₂).trace.re := effCov_re_trace_pos hR₂ hv₂
    field_simp [hpos₁.ne', hpos₂.ne']

/-- Right slice equivalence (`eq:P1_1`): for `v₁ ≠ 0`, Hermitian `Σ₁`, and positive-definite UE
receive covariances `R₁, R₂`, `twoUEObjective Cov₁ Cov₂ (v₁, v₂)` equals the generalized Rayleigh
quotient of `(twoUESliceNum Cov₂ Cov₁ v₁, ueCovariance Cov₂)` at `v₂`. -/
theorem twoUEObjective_eq_euclideanGenRayleigh_right
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₁ : EuclideanSpace ℂ (Fin N)} (hv₁ : v₁ ≠ 0) (v₂ : EuclideanSpace ℂ (Fin N)) :
    twoUEObjective Cov₁ Cov₂ (v₁, v₂) =
      Matrix.euclideanGenRayleigh (twoUESliceNum Cov₂ Cov₁ v₁) (ueCovariance Cov₂) v₂ := by
  rw [twoUEObjective_symm, twoUEObjective_eq_euclideanGenRayleigh_left hCov₁ hR₂ hR₁ hv₁]

/-- Closed-form unit generalized eigenvector `v_k★ = u_min(R_k⁻¹ twoUESliceNum(Σ_k, Σ_j, v_j))`
minimizing the `k`-th slice subproblem (`eq:vk_star`). -/
noncomputable def twoUESliceMinVec [NeZero N]
    {Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov_k : Cov_k.IsHermitian) (hCov_j : Cov_j.IsHermitian)
    (v_j : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  (twoUESliceNum_isHermitian hCov_k hCov_j v_j).minGenRayleighVec (ueCovariance Cov_k)

/-- Definitional unfolding of `twoUESliceMinVec`. -/
theorem twoUESliceMinVec_def [NeZero N]
    {Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov_k : Cov_k.IsHermitian) (hCov_j : Cov_j.IsHermitian)
    (v_j : EuclideanSpace ℂ (Fin N)) :
    twoUESliceMinVec hCov_k hCov_j v_j =
      (twoUESliceNum_isHermitian hCov_k hCov_j v_j).minGenRayleighVec (ueCovariance Cov_k) := by
  rfl

/-- Every `twoUESliceMinVec` update vector has unit Euclidean norm. -/
@[simp]
theorem norm_twoUESliceMinVec [NeZero N]
    {Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov_k : Cov_k.IsHermitian) (hCov_j : Cov_j.IsHermitian)
    (hRk : (ueCovariance Cov_k).PosDef)
    (v_j : EuclideanSpace ℂ (Fin N)) :
    ‖twoUESliceMinVec hCov_k hCov_j v_j‖ = 1 :=
  (twoUESliceNum_isHermitian hCov_k hCov_j v_j).norm_minGenRayleighVec hRk

/-- Every `twoUESliceMinVec` update vector is nonzero. -/
theorem twoUESliceMinVec_ne_zero [NeZero N]
    {Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov_k : Cov_k.IsHermitian) (hCov_j : Cov_j.IsHermitian)
    (hRk : (ueCovariance Cov_k).PosDef)
    (v_j : EuclideanSpace ℂ (Fin N)) :
    twoUESliceMinVec hCov_k hCov_j v_j ≠ 0 :=
  (twoUESliceNum_isHermitian hCov_k hCov_j v_j).minGenRayleighVec_ne_zero hRk

/-- Every `twoUESliceMinVec` update vector lies on the unit sphere `Metric.sphere 0 1`. -/
theorem twoUESliceMinVec_mem_sphere [NeZero N]
    {Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov_k : Cov_k.IsHermitian) (hCov_j : Cov_j.IsHermitian)
    (hRk : (ueCovariance Cov_k).PosDef)
    (v_j : EuclideanSpace ℂ (Fin N)) :
    twoUESliceMinVec hCov_k hCov_j v_j ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_twoUESliceMinVec hCov_k hCov_j hRk v_j)

/-- Generalized eigenvector property (`eq:vk_star`): `twoUESliceMinVec` is a unit eigenvector of
`(ueCovariance Cov_k)⁻¹ * twoUESliceNum Cov_k Cov_j v_j` associated with its minimum generalized
eigenvalue. -/
theorem twoUESliceMinVec_eigenvector [NeZero N]
    {Cov_k Cov_j : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov_k : Cov_k.IsHermitian) (hCov_j : Cov_j.IsHermitian)
    (hRk : (ueCovariance Cov_k).PosDef)
    (v_j : EuclideanSpace ℂ (Fin N)) :
    ((ueCovariance Cov_k)⁻¹ * twoUESliceNum Cov_k Cov_j v_j).toEuclideanLin
        (twoUESliceMinVec hCov_k hCov_j v_j) =
      ((twoUESliceNum_isHermitian hCov_k hCov_j v_j).minGenRayleigh (ueCovariance Cov_k) : ℂ) •
        twoUESliceMinVec hCov_k hCov_j v_j :=
  (twoUESliceNum_isHermitian hCov_k hCov_j v_j).toEuclideanLin_inv_mul_minGenRayleighVec hRk

/-- Global slice optimality of `twoUESliceMinVec` on nonzero vectors for the left block. -/
theorem isMinOn_nonzero_twoUESliceMinVec_left [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₂ : EuclideanSpace ℂ (Fin N)} (hv₂ : v₂ ≠ 0) :
    IsMinOn (fun z₁ ↦ twoUEObjective Cov₁ Cov₂ (z₁, v₂))
      {v : EuclideanSpace ℂ (Fin N) | v ≠ 0} (twoUESliceMinVec hCov₁ hCov₂ v₂) := by
  have hA := twoUESliceNum_isHermitian hCov₁ hCov₂ v₂
  refine isMinOn_iff.mpr fun z₁ hz₁ ↦ ?_
  rw [twoUEObjective_eq_euclideanGenRayleigh_left hCov₂ hR₁ hR₂ hv₂,
    twoUEObjective_eq_euclideanGenRayleigh_left hCov₂ hR₁ hR₂ hv₂,
    twoUESliceMinVec_def, hA.euclideanGenRayleigh_minGenRayleighVec hR₁]
  exact hA.minGenRayleigh_le_euclideanGenRayleigh hR₁ hz₁

/-- Global slice optimality of `twoUESliceMinVec` on `Metric.sphere 0 1` for the left block. -/
theorem isMinOn_sphere_twoUESliceMinVec_left [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₂ : EuclideanSpace ℂ (Fin N)} (hv₂ : v₂ ≠ 0) :
    IsMinOn (fun z₁ ↦ twoUEObjective Cov₁ Cov₂ (z₁, v₂))
      (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (twoUESliceMinVec hCov₁ hCov₂ v₂) :=
  (isMinOn_nonzero_twoUESliceMinVec_left hCov₁ hCov₂ hR₁ hR₂ hv₂).of_subset fun _ hz ↦
    ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩

/-- Global slice optimality of `twoUESliceMinVec` on `{v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}` for the left
block. -/
theorem isMinOn_puncturedBall_twoUESliceMinVec_left [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₂ : EuclideanSpace ℂ (Fin N)} (hv₂ : v₂ ≠ 0) :
    IsMinOn (fun z₁ ↦ twoUEObjective Cov₁ Cov₂ (z₁, v₂))
      {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} (twoUESliceMinVec hCov₁ hCov₂ v₂) :=
  (isMinOn_nonzero_twoUESliceMinVec_left hCov₁ hCov₂ hR₁ hR₂ hv₂).of_subset fun _ hz ↦
    norm_pos_iff.mp hz.1

/-- Global slice optimality of `twoUESliceMinVec` on nonzero vectors for the right block. -/
theorem isMinOn_nonzero_twoUESliceMinVec_right [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₁ : EuclideanSpace ℂ (Fin N)} (hv₁ : v₁ ≠ 0) :
    IsMinOn (fun z₂ ↦ twoUEObjective Cov₁ Cov₂ (v₁, z₂))
      {v : EuclideanSpace ℂ (Fin N) | v ≠ 0} (twoUESliceMinVec hCov₂ hCov₁ v₁) := by
  have h := isMinOn_nonzero_twoUESliceMinVec_left hCov₂ hCov₁ hR₂ hR₁ hv₁
  refine isMinOn_iff.mpr fun z₂ hz₂ ↦ ?_
  rw [twoUEObjective_symm, twoUEObjective_symm Cov₁ Cov₂ v₁ z₂]
  exact isMinOn_iff.mp h z₂ hz₂

/-- Global slice optimality of `twoUESliceMinVec` on `Metric.sphere 0 1` for the right block. -/
theorem isMinOn_sphere_twoUESliceMinVec_right [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₁ : EuclideanSpace ℂ (Fin N)} (hv₁ : v₁ ≠ 0) :
    IsMinOn (fun z₂ ↦ twoUEObjective Cov₁ Cov₂ (v₁, z₂))
      (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (twoUESliceMinVec hCov₂ hCov₁ v₁) :=
  (isMinOn_nonzero_twoUESliceMinVec_right hCov₁ hCov₂ hR₁ hR₂ hv₁).of_subset fun _ hz ↦
    ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩

/-- Global slice optimality of `twoUESliceMinVec` on `{v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}` for the right
block. -/
theorem isMinOn_puncturedBall_twoUESliceMinVec_right [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₁ : EuclideanSpace ℂ (Fin N)} (hv₁ : v₁ ≠ 0) :
    IsMinOn (fun z₂ ↦ twoUEObjective Cov₁ Cov₂ (v₁, z₂))
      {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} (twoUESliceMinVec hCov₂ hCov₁ v₁) :=
  (isMinOn_nonzero_twoUESliceMinVec_right hCov₁ hCov₂ hR₁ hR₂ hv₁).of_subset fun _ hz ↦
    norm_pos_iff.mp hz.1

end SliceEquivalenceAndMinimizer

section SmoothnessAndSingularity

variable {M N : ℕ}

private lemma contDiff_effCov_entry
    (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (m n : Fin M) :
    ContDiff ℝ ⊤ (fun v : EuclideanSpace ℂ (Fin N) ↦ effCov Cov v m n) := by
  let coord : Fin N → EuclideanSpace ℂ (Fin N) →L[ℝ] ℂ :=
    fun i ↦ (EuclideanSpace.proj i).restrictScalars ℝ
  let conjCoord : Fin N → EuclideanSpace ℂ (Fin N) →L[ℝ] ℂ :=
    fun i ↦ Complex.conjCLE.toContinuousLinearMap.comp (coord i)
  have hfun : (fun v : EuclideanSpace ℂ (Fin N) ↦ effCov Cov v m n) =
      fun v ↦ ∑ i : Fin N, ∑ j : Fin N,
        conjCoord i v * (Cov (n, i) (m, j) * coord j v) := by
    ext v
    simp only [effCov_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change star (v i) * Cov (n, i) (m, j) * v j =
      star (v i) * (Cov (n, i) (m, j) * v j)
    ring
  rw [hfun]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  exact (conjCoord i).contDiff.mul (contDiff_const.mul (coord j).contDiff)

private lemma contDiff_effCov_re_trace
    (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    ContDiff ℝ ⊤ (fun v : EuclideanSpace ℂ (Fin N) ↦ (effCov Cov v).trace.re) := by
  have htr : (fun v : EuclideanSpace ℂ (Fin N) ↦ (effCov Cov v).trace.re) =
      fun v ↦ Complex.reCLM (∑ m : Fin M, effCov Cov v m m) := by
    ext v; rfl
  rw [htr]
  exact Complex.reCLM.contDiff.comp (ContDiff.sum fun m _ ↦ contDiff_effCov_entry Cov m m)

/-- `twoUEObjective Cov₁ Cov₂` is `ContDiffAt ℝ ⊤` at every pair `(v₁, v₂)` with `v₁ ≠ 0` and
`v₂ ≠ 0` whenever the UE receive covariances `ueCovariance Cov₁` and `ueCovariance Cov₂` are
positive definite. -/
theorem contDiffAt_twoUEObjective
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)}
    (hv₁ : v.1 ≠ 0) (hv₂ : v.2 ≠ 0) :
    ContDiffAt ℝ ⊤ (twoUEObjective Cov₁ Cov₂) v := by
  have hnum : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) ↦
        (effCov Cov₁ p.1 * effCov Cov₂ p.2).trace.re) := by
    have hfun : (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) ↦
        (effCov Cov₁ p.1 * effCov Cov₂ p.2).trace.re) =
        fun p ↦ Complex.reCLM (∑ m : Fin M, ∑ k : Fin M,
          effCov Cov₁ p.1 m k * effCov Cov₂ p.2 k m) := by
      ext p
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.reCLM_apply]
    rw [hfun]
    refine Complex.reCLM.contDiff.comp (ContDiff.sum fun m _ ↦ ContDiff.sum fun k _ ↦ ?_)
    exact ((contDiff_effCov_entry Cov₁ m k).comp contDiff_fst).mul
      ((contDiff_effCov_entry Cov₂ k m).comp contDiff_snd)
  have hden : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) ↦
        (effCov Cov₁ p.1).trace.re * (effCov Cov₂ p.2).trace.re) :=
    ((contDiff_effCov_re_trace Cov₁).comp contDiff_fst).mul
      ((contDiff_effCov_re_trace Cov₂).comp contDiff_snd)
  have hden_ne : (effCov Cov₁ v.1).trace.re * (effCov Cov₂ v.2).trace.re ≠ 0 :=
    (mul_pos (effCov_re_trace_pos hR₁ hv₁) (effCov_re_trace_pos hR₂ hv₂)).ne'
  have hfun : twoUEObjective Cov₁ Cov₂ = fun p ↦
      (effCov Cov₁ p.1 * effCov Cov₂ p.2).trace.re /
        ((effCov Cov₁ p.1).trace.re * (effCov Cov₂ p.2).trace.re) := by
    ext p
    rw [twoUEObjective_def, spatialCorrelation_def]
  rw [hfun]
  exact hnum.contDiffAt.div hden.contDiffAt hden_ne

/-- `twoUEObjective Cov₁ Cov₂` is real Fréchet differentiable at every `(v₁, v₂)` with `v₁ ≠ 0`
and `v₂ ≠ 0` whenever `ueCovariance Cov₁` and `ueCovariance Cov₂` are positive definite. -/
theorem differentiableAt_twoUEObjective
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)}
    (hv₁ : v.1 ≠ 0) (hv₂ : v.2 ≠ 0) :
    DifferentiableAt ℝ (twoUEObjective Cov₁ Cov₂) v :=
  (contDiffAt_twoUEObjective hR₁ hR₂ hv₁ hv₂).differentiableAt (by simp)

/-- Continuity of `twoUEObjective Cov₁ Cov₂` on `{v | v ≠ 0} ×ˢ {v | v ≠ 0}`. -/
theorem continuousOn_twoUEObjective_nonzero
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef) :
    ContinuousOn (twoUEObjective Cov₁ Cov₂)
      ({v : EuclideanSpace ℂ (Fin N) | v ≠ 0} ×ˢ {v : EuclideanSpace ℂ (Fin N) | v ≠ 0}) :=
  fun _ hv ↦ (contDiffAt_twoUEObjective hR₁ hR₂ hv.1 hv.2).continuousAt.continuousWithinAt

/-- Continuity of `twoUEObjective Cov₁ Cov₂` on `Metric.sphere 0 1 ×ˢ Metric.sphere 0 1`. -/
theorem continuousOn_twoUEObjective_sphere
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef) :
    ContinuousOn (twoUEObjective Cov₁ Cov₂)
      (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
        Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
  (continuousOn_twoUEObjective_nonzero hR₁ hR₂).mono
    (Set.prod_mono (fun _ hv ↦ ne_zero_of_mem_sphere one_ne_zero ⟨_, hv⟩)
      (fun _ hv ↦ ne_zero_of_mem_sphere one_ne_zero ⟨_, hv⟩))

/-- Continuity of `twoUEObjective Cov₁ Cov₂` on the product of punctured unit balls
`{v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} ×ˢ {v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}`. -/
theorem continuousOn_twoUEObjective_puncturedBall
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef) :
    ContinuousOn (twoUEObjective Cov₁ Cov₂)
      ({v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} ×ˢ
        {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}) :=
  (continuousOn_twoUEObjective_nonzero hR₁ hR₂).mono
    (Set.prod_mono (fun _ hv ↦ norm_pos_iff.mp hv.1) (fun _ hv ↦ norm_pos_iff.mp hv.1))

/-- Under totalized division by zero, `twoUEObjective` vanishes when the first argument is
`0`. -/
theorem twoUEObjective_zero_left
    (Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v₂ : EuclideanSpace ℂ (Fin N)) :
    twoUEObjective Cov₁ Cov₂ (0, v₂) = 0 := by
  have heff0 : effCov Cov₁ 0 = 0 := by
    ext m n; simp [effCov_apply]
  simp [twoUEObjective_def, spatialCorrelation_def, heff0]

/-- Under totalized division by zero, `twoUEObjective` vanishes when the second argument is
`0`. -/
theorem twoUEObjective_zero_right
    (Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v₁ : EuclideanSpace ℂ (Fin N)) :
    twoUEObjective Cov₁ Cov₂ (v₁, 0) = 0 := by
  rw [twoUEObjective_symm, twoUEObjective_zero_left]

/-- **Non-Degenerate Boundary Singularity Witness (`main.tex:350`)**: for `M = 2, N = 2` and
positive-definite channel covariances `Cov₁ = diag(10, 1, 1, 10)` and `Cov₂ = diag(1, 1, 2, 2)`,
approaching `(0, e₀)` along the orthogonal rays `c • e₀` and `c • e₁` (`c ≠ 0`) produces two
distinct constant values `4 / 11` and `7 / 11`. Thus `v₁ ↦ twoUEObjective Cov₁ Cov₂ (v₁, e₀)`
has no limit in `𝓝[≠] 0`, and **no** function `f` agreeing with `twoUEObjective Cov₁ Cov₂` on
`{v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} ×ˢ {v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}` can be continuous at `(0, e₀)` or on
`Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1`, demonstrating why the relaxed constraint in
`main.tex:350` must exclude `0` (`0 < ‖v_k‖ ≤ 1`) independently of `0 / 0 = 0`. -/
theorem twoUEObjective_discontinuous_at_zero_witness :
    let Cov₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.diagonal fun a ↦ if a.1 = a.2 then (10 : ℂ) else 1
    let Cov₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.diagonal fun a ↦ if a.1 = 0 then (1 : ℂ) else 2
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    Cov₁.PosDef ∧ Cov₂.PosDef ∧
      e₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
      e₁ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
      (∀ c : ℂ, c ≠ 0 → twoUEObjective Cov₁ Cov₂ (c • e₀, e₀) = 4 / 11) ∧
      (∀ c : ℂ, c ≠ 0 → twoUEObjective Cov₁ Cov₂ (c • e₁, e₀) = 7 / 11) ∧
      (¬ ∃ L : ℝ,
        Tendsto (fun v₁ ↦ twoUEObjective Cov₁ Cov₂ (v₁, e₀)) (𝓝[≠] 0) (𝓝 L)) ∧
      (∀ f : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) → ℝ,
        (∀ p ∈ {v : EuclideanSpace ℂ (Fin 2) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} ×ˢ
            {v : EuclideanSpace ℂ (Fin 2) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1},
          f p = twoUEObjective Cov₁ Cov₂ p) →
        ¬ ContinuousAt f (0, e₀) ∧
          ¬ ContinuousOn f (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1 ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1)) := by
  intro Cov₁ Cov₂ e₀ e₁
  have hCov₁_pd : Cov₁.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro a; split_ifs <;> exact Complex.pos_iff.mpr ⟨by norm_num, rfl⟩
  have hCov₂_pd : Cov₂.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro a; split_ifs <;> exact Complex.pos_iff.mpr ⟨by norm_num, rfl⟩
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  have he₀_mem : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    mem_sphere_zero_iff_norm.mpr he₀_norm
  have he₁_mem : e₁ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    mem_sphere_zero_iff_norm.mpr he₁_norm
  have he₀_ne : e₀ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨e₀, he₀_mem⟩
  have he₁_ne : e₁ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨e₁, he₁_mem⟩
  have heff₂ : effCov Cov₂ e₀ 0 0 = 1 ∧ effCov Cov₂ e₀ 0 1 = 0 ∧
      effCov Cov₂ e₀ 1 0 = 0 ∧ effCov Cov₂ e₀ 1 1 = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [effCov_apply, Fin.sum_univ_two, Cov₂, e₀]
  have heff₁_e₀ : ∀ c : ℂ, effCov Cov₁ (c • e₀) 0 0 = 10 * (star c * c) ∧
      effCov Cov₁ (c • e₀) 0 1 = 0 ∧ effCov Cov₁ (c • e₀) 1 0 = 0 ∧
      effCov Cov₁ (c • e₀) 1 1 = star c * c := by
    intro c
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [effCov_apply, Fin.sum_univ_two, Cov₁, e₀]; ring
    · simp [effCov_apply, Cov₁, e₀]
    · simp [effCov_apply, Cov₁, e₀]
    · simp [effCov_apply, Fin.sum_univ_two, Cov₁, e₀]
  have heff₁_e₁ : ∀ c : ℂ, effCov Cov₁ (c • e₁) 0 0 = star c * c ∧
      effCov Cov₁ (c • e₁) 0 1 = 0 ∧ effCov Cov₁ (c • e₁) 1 0 = 0 ∧
      effCov Cov₁ (c • e₁) 1 1 = 10 * (star c * c) := by
    intro c
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [effCov_apply, Fin.sum_univ_two, Cov₁, e₁]
    · simp [effCov_apply, Cov₁, e₁]
    · simp [effCov_apply, Cov₁, e₁]
    · simp [effCov_apply, Fin.sum_univ_two, Cov₁, e₁]; ring
  have hstar_re : ∀ c : ℂ, (star c * c).re = ‖c‖ ^ 2 := fun c ↦ by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hval₀ : ∀ c : ℂ, c ≠ 0 → twoUEObjective Cov₁ Cov₂ (c • e₀, e₀) = 4 / 11 := by
    intro c hc
    have h00 := (heff₁_e₀ c).1; have h01 := (heff₁_e₀ c).2.1
    have h10 := (heff₁_e₀ c).2.2.1; have h11 := (heff₁_e₀ c).2.2.2
    have htr_prod : (effCov Cov₁ (c • e₀) * effCov Cov₂ e₀).trace.re = 12 * ‖c‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
        h00, h01, h10, h11, heff₂.1, heff₂.2.1, heff₂.2.2.1, heff₂.2.2.2,
        mul_zero, add_zero, zero_add, mul_one, Complex.add_re]
      have h10re : (10 * (star c * c)).re = 10 * ‖c‖ ^ 2 := by
        change (((10 : ℝ) : ℂ) * _).re = _; rw [Complex.re_ofReal_mul, hstar_re]
      have h2re : (star c * c * 2).re = 2 * ‖c‖ ^ 2 := by
        change (_ * ((2 : ℝ) : ℂ)).re = _; rw [mul_comm, Complex.re_ofReal_mul, hstar_re]
      rw [h10re, h2re]; ring
    have htr₁ : (effCov Cov₁ (c • e₀)).trace.re = 11 * ‖c‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, h00, h11, Complex.add_re]
      have h10re : (10 * (star c * c)).re = 10 * ‖c‖ ^ 2 := by
        change (((10 : ℝ) : ℂ) * _).re = _; rw [Complex.re_ofReal_mul, hstar_re]
      rw [h10re, hstar_re]; ring
    have htr₂ : (effCov Cov₂ e₀).trace.re = 3 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, heff₂.1, heff₂.2.2.2]; norm_num
    have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
    rw [twoUEObjective_def, spatialCorrelation_def, htr_prod, htr₁, htr₂]
    field_simp [hc_pos.ne']; norm_num
  have hval₁ : ∀ c : ℂ, c ≠ 0 → twoUEObjective Cov₁ Cov₂ (c • e₁, e₀) = 7 / 11 := by
    intro c hc
    have h00 := (heff₁_e₁ c).1; have h01 := (heff₁_e₁ c).2.1
    have h10 := (heff₁_e₁ c).2.2.1; have h11 := (heff₁_e₁ c).2.2.2
    have htr_prod : (effCov Cov₁ (c • e₁) * effCov Cov₂ e₀).trace.re = 21 * ‖c‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
        h00, h01, h10, h11, heff₂.1, heff₂.2.1, heff₂.2.2.1, heff₂.2.2.2,
        mul_zero, add_zero, zero_add, mul_one, Complex.add_re]
      have h20re : (10 * (star c * c) * 2).re = 20 * ‖c‖ ^ 2 := by
        change (((10 : ℝ) : ℂ) * _ * ((2 : ℝ) : ℂ)).re = _
        rw [mul_comm _ ((2 : ℝ) : ℂ), ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
          hstar_re]
        norm_num
      rw [hstar_re, h20re]; ring
    have htr₁ : (effCov Cov₁ (c • e₁)).trace.re = 11 * ‖c‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, h00, h11, Complex.add_re]
      have h10re : (10 * (star c * c)).re = 10 * ‖c‖ ^ 2 := by
        change (((10 : ℝ) : ℂ) * _).re = _; rw [Complex.re_ofReal_mul, hstar_re]
      rw [h10re, hstar_re]; ring
    have htr₂ : (effCov Cov₂ e₀).trace.re = 3 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, heff₂.1, heff₂.2.2.2]; norm_num
    have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
    rw [twoUEObjective_def, spatialCorrelation_def, htr_prod, htr₁, htr₂]
    field_simp [hc_pos.ne']; norm_num
  let cSeq : ℕ → ℂ := fun n ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hc_ne : ∀ n : ℕ, cSeq n ≠ 0 := fun n ↦ Complex.ofReal_ne_zero.mpr (by positivity)
  have hc_lim : Tendsto cSeq atTop (𝓝 (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hc_norm_mem : ∀ (u : EuclideanSpace ℂ (Fin 2)) (hu : ‖u‖ = 1) (n : ℕ),
      0 < ‖cSeq n • u‖ ∧ ‖cSeq n • u‖ ≤ 1 := fun u hu n ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu, mul_one]
    exact ⟨by positivity,
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hno_lim : ¬ ∃ L : ℝ,
      Tendsto (fun v₁ ↦ twoUEObjective Cov₁ Cov₂ (v₁, e₀)) (𝓝[≠] 0) (𝓝 L) := by
    rintro ⟨L, hL⟩
    have h0 : Tendsto (fun n : ℕ ↦ cSeq n • e₀) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_smul] using hc_lim.smul_const e₀,
        Eventually.of_forall fun n ↦ smul_ne_zero (hc_ne n) he₀_ne⟩
    have h1 : Tendsto (fun n : ℕ ↦ cSeq n • e₁) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_smul] using hc_lim.smul_const e₁,
        Eventually.of_forall fun n ↦ smul_ne_zero (hc_ne n) he₁_ne⟩
    have hl0 : Tendsto (fun n : ℕ ↦ (4 / 11 : ℝ)) atTop (𝓝 L) :=
      (hL.comp h0).congr fun n ↦ hval₀ (cSeq n) (hc_ne n)
    have hl1 : Tendsto (fun n : ℕ ↦ (7 / 11 : ℝ)) atTop (𝓝 L) :=
      (hL.comp h1).congr fun n ↦ hval₁ (cSeq n) (hc_ne n)
    have h4 : (4 / 11 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds hl0
    have h7 : (7 / 11 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds hl1
    linarith
  have hno_ext : ∀ f : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) → ℝ,
      (∀ p ∈ {v : EuclideanSpace ℂ (Fin 2) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} ×ˢ
          {v : EuclideanSpace ℂ (Fin 2) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1},
        f p = twoUEObjective Cov₁ Cov₂ p) →
      ¬ ContinuousAt f (0, e₀) ∧
        ¬ ContinuousOn f (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1 ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
    intro f hf
    let seq₀ : ℕ → EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) :=
      fun n ↦ (cSeq n • e₀, e₀)
    let seq₁ : ℕ → EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) :=
      fun n ↦ (cSeq n • e₁, e₀)
    have he₀_pb : e₀ ∈ {v : EuclideanSpace ℂ (Fin 2) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} :=
      ⟨by rw [he₀_norm]; norm_num, he₀_norm.le⟩
    have hseq₀_pb : ∀ n : ℕ,
        seq₀ n ∈ {v : EuclideanSpace ℂ (Fin 2) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} ×ˢ
          {v : EuclideanSpace ℂ (Fin 2) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} :=
      fun n ↦ ⟨hc_norm_mem e₀ he₀_norm n, he₀_pb⟩
    have hseq₁_pb : ∀ n : ℕ,
        seq₁ n ∈ {v : EuclideanSpace ℂ (Fin 2) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} ×ˢ
          {v : EuclideanSpace ℂ (Fin 2) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} :=
      fun n ↦ ⟨hc_norm_mem e₁ he₁_norm n, he₀_pb⟩
    have hf₀ : ∀ n : ℕ, f (seq₀ n) = 4 / 11 := fun n ↦
      (hf (seq₀ n) (hseq₀_pb n)).trans (hval₀ (cSeq n) (hc_ne n))
    have hf₁ : ∀ n : ℕ, f (seq₁ n) = 7 / 11 := fun n ↦
      (hf (seq₁ n) (hseq₁_pb n)).trans (hval₁ (cSeq n) (hc_ne n))
    have hlim₀_fst : Tendsto (fun n : ℕ ↦ cSeq n • e₀) atTop (𝓝 0) := by
      simpa only [zero_smul] using hc_lim.smul_const e₀
    have hlim₁_fst : Tendsto (fun n : ℕ ↦ cSeq n • e₁) atTop (𝓝 0) := by
      simpa only [zero_smul] using hc_lim.smul_const e₁
    have hlim₀ : Tendsto seq₀ atTop (𝓝 (0, e₀)) :=
      hlim₀_fst.prodMk_nhds tendsto_const_nhds
    have hlim₁ : Tendsto seq₁ atTop (𝓝 (0, e₀)) :=
      hlim₁_fst.prodMk_nhds tendsto_const_nhds
    refine ⟨fun hcont ↦ ?_, fun hcontOn ↦ ?_⟩
    · have hl0 : Tendsto (fun n : ℕ ↦ (4 / 11 : ℝ)) atTop (𝓝 (f (0, e₀))) :=
        (hcont.tendsto.comp hlim₀).congr hf₀
      have hl1 : Tendsto (fun n : ℕ ↦ (7 / 11 : ℝ)) atTop (𝓝 (f (0, e₀))) :=
        (hcont.tendsto.comp hlim₁).congr hf₁
      have h4 : (4 / 11 : ℝ) = f (0, e₀) := tendsto_nhds_unique tendsto_const_nhds hl0
      have h7 : (7 / 11 : ℝ) = f (0, e₀) := tendsto_nhds_unique tendsto_const_nhds hl1
      linarith
    · let B : Set (EuclideanSpace ℂ (Fin 2)) := Metric.closedBall 0 1
      have h0e_mem : (0, e₀) ∈ B ×ˢ B :=
        ⟨mem_closedBall_zero_iff.mpr (by simp), mem_closedBall_zero_iff.mpr he₀_norm.le⟩
      have hseq₀_B : ∀ n : ℕ, seq₀ n ∈ B ×ˢ B := fun n ↦
        ⟨mem_closedBall_zero_iff.mpr (hseq₀_pb n).1.2, mem_closedBall_zero_iff.mpr he₀_norm.le⟩
      have hseq₁_B : ∀ n : ℕ, seq₁ n ∈ B ×ˢ B := fun n ↦
        ⟨mem_closedBall_zero_iff.mpr (hseq₁_pb n).1.2, mem_closedBall_zero_iff.mpr he₀_norm.le⟩
      have hl0 : Tendsto (fun n : ℕ ↦ (4 / 11 : ℝ)) atTop (𝓝 (f (0, e₀))) :=
        ((hcontOn (0, e₀) h0e_mem).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hlim₀, Eventually.of_forall hseq₀_B⟩)).congr hf₀
      have hl1 : Tendsto (fun n : ℕ ↦ (7 / 11 : ℝ)) atTop (𝓝 (f (0, e₀))) :=
        ((hcontOn (0, e₀) h0e_mem).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hlim₁, Eventually.of_forall hseq₁_B⟩)).congr hf₁
      have h4 : (4 / 11 : ℝ) = f (0, e₀) := tendsto_nhds_unique tendsto_const_nhds hl0
      have h7 : (7 / 11 : ℝ) = f (0, e₀) := tendsto_nhds_unique tendsto_const_nhds hl1
      linarith
  exact ⟨hCov₁_pd, hCov₂_pd, he₀_mem, he₁_mem, hval₀, hval₁, hno_lim, hno_ext⟩

end SmoothnessAndSingularity

section Algorithm1AndProposition2

variable {M N : ℕ}

/-- Single alternating minimization step of Algorithm 1 (`alg:A1`): updates `v₁' = v₁★(p.2)` and
then `v₂' = v₂★(v₁')`. -/
noncomputable def algA1Step [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) :=
  let v₁' := twoUESliceMinVec hCov₁ hCov₂ p.2
  (v₁', twoUESliceMinVec hCov₂ hCov₁ v₁')

/-- Definitional unfolding of `algA1Step`. -/
theorem algA1Step_def [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)) :
    algA1Step hCov₁ hCov₂ p =
      let v₁' := twoUESliceMinVec hCov₁ hCov₂ p.2
      (v₁', twoUESliceMinVec hCov₂ hCov₁ v₁') := by
  rfl

/-- Sequence generated by Algorithm 1 (`alg:A1`) starting from `v₀`. -/
noncomputable def algA1Seq [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (v₀ : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)) :
    ℕ → EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) :=
  Nat.rec v₀ (fun _ p ↦ algA1Step hCov₁ hCov₂ p)

/-- Definitional unfolding of `algA1Seq`. -/
theorem algA1Seq_def [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (v₀ : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)) :
    algA1Seq hCov₁ hCov₂ v₀ = Nat.rec v₀ (fun _ p ↦ algA1Step hCov₁ hCov₂ p) := by
  rfl

/-- Initial iterate of `algA1Seq`. -/
@[simp]
theorem algA1Seq_zero [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (v₀ : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)) :
    algA1Seq hCov₁ hCov₂ v₀ 0 = v₀ := by
  rfl

/-- Successor iterate of `algA1Seq`. -/
@[simp]
theorem algA1Seq_succ [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (v₀ : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)) (n : ℕ) :
    algA1Seq hCov₁ hCov₂ v₀ (n + 1) =
      algA1Step hCov₁ hCov₂ (algA1Seq hCov₁ hCov₂ v₀ n) := by
  rfl

/-- All iterates of `algA1Seq` remain on `Metric.sphere 0 1 ×ˢ Metric.sphere 0 1` whenever the
initial pair `v₀` does. -/
theorem algA1Seq_mem_sphere [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₀ : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)}
    (hv₀ : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (n : ℕ) :
    algA1Seq hCov₁ hCov₂ v₀ n ∈
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
        Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := by
  cases n with
  | zero => exact hv₀
  | succ k =>
    rw [algA1Seq_succ, algA1Step_def]
    exact ⟨twoUESliceMinVec_mem_sphere hCov₁ hCov₂ hR₁ _,
      twoUESliceMinVec_mem_sphere hCov₂ hCov₁ hR₂ _⟩

private lemma algA1Seq_ne_zero [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₀ : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)}
    (hv₀ : v₀ ∈ {v : EuclideanSpace ℂ (Fin N) | v ≠ 0} ×ˢ
      {v : EuclideanSpace ℂ (Fin N) | v ≠ 0}) (n : ℕ) :
    (algA1Seq hCov₁ hCov₂ v₀ n).1 ≠ 0 ∧ (algA1Seq hCov₁ hCov₂ v₀ n).2 ≠ 0 := by
  cases n with
  | zero => exact hv₀
  | succ k =>
    rw [algA1Seq_succ, algA1Step_def]
    exact ⟨twoUESliceMinVec_ne_zero hCov₁ hCov₂ hR₁ _,
      twoUESliceMinVec_ne_zero hCov₂ hCov₁ hR₂ _⟩

/-- Algorithm 1 generates a constrained two-block nonlinear Gauss–Seidel sequence on
`Metric.sphere 0 1 ×ˢ Metric.sphere 0 1`. -/
theorem isTwoBlockGSSeq_algA1Seq_sphere [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₀ : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)}
    (hv₀ : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    Optimization.IsTwoBlockGSSeq (twoUEObjective Cov₁ Cov₂)
      (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
      (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
      (algA1Seq hCov₁ hCov₂ v₀) := by
  refine ⟨hv₀, fun k ↦ ?_⟩
  have hk₂_ne : (algA1Seq hCov₁ hCov₂ v₀ k).2 ≠ 0 :=
    ne_zero_of_mem_sphere one_ne_zero ⟨_, (algA1Seq_mem_sphere hCov₁ hCov₂ hR₁ hR₂ hv₀ k).2⟩
  rw [algA1Seq_succ, algA1Step_def]
  exact ⟨twoUESliceMinVec_mem_sphere hCov₁ hCov₂ hR₁ _,
    isMinOn_sphere_twoUESliceMinVec_left hCov₁ hCov₂ hR₁ hR₂ hk₂_ne,
    twoUESliceMinVec_mem_sphere hCov₂ hCov₁ hR₂ _,
    isMinOn_sphere_twoUESliceMinVec_right hCov₁ hCov₂ hR₁ hR₂
      (twoUESliceMinVec_ne_zero hCov₁ hCov₂ hR₁ _)⟩

/-- Algorithm 1 also generates a constrained two-block nonlinear Gauss–Seidel sequence on the
product of punctured unit balls `{v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} ×ˢ {v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}`. -/
theorem isTwoBlockGSSeq_algA1Seq_puncturedBall [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₀ : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)}
    (hv₀ : v₀ ∈ {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} ×ˢ
      {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}) :
    Optimization.IsTwoBlockGSSeq (twoUEObjective Cov₁ Cov₂)
      {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}
      {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}
      (algA1Seq hCov₁ hCov₂ v₀) := by
  refine ⟨hv₀, fun k ↦ ?_⟩
  have hv₀_nz : v₀ ∈ {v : EuclideanSpace ℂ (Fin N) | v ≠ 0} ×ˢ
      {v : EuclideanSpace ℂ (Fin N) | v ≠ 0} :=
    ⟨norm_pos_iff.mp hv₀.1.1, norm_pos_iff.mp hv₀.2.1⟩
  have hk₂_ne : (algA1Seq hCov₁ hCov₂ v₀ k).2 ≠ 0 :=
    (algA1Seq_ne_zero hCov₁ hCov₂ hR₁ hR₂ hv₀_nz k).2
  have hmem_pb : ∀ w : EuclideanSpace ℂ (Fin N),
      ‖w‖ = 1 → w ∈ {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} :=
    fun w hw ↦ ⟨by simp [hw], by simp [hw]⟩
  rw [algA1Seq_succ, algA1Step_def]
  exact ⟨hmem_pb _ (norm_twoUESliceMinVec hCov₁ hCov₂ hR₁ _),
    isMinOn_puncturedBall_twoUESliceMinVec_left hCov₁ hCov₂ hR₁ hR₂ hk₂_ne,
    hmem_pb _ (norm_twoUESliceMinVec hCov₂ hCov₁ hR₂ _),
    isMinOn_puncturedBall_twoUESliceMinVec_right hCov₁ hCov₂ hR₁ hR₂
      (twoUESliceMinVec_ne_zero hCov₁ hCov₂ hR₁ _)⟩

/-- The objective sequence `n ↦ twoUEObjective Cov₁ Cov₂ (algA1Seq hCov₁ hCov₂ v₀ n)` is
monotonically nonincreasing along Algorithm 1. -/
theorem algA1Seq_antitone_obj [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₀ : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)}
    (hv₀ : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    Antitone (fun n ↦ twoUEObjective Cov₁ Cov₂ (algA1Seq hCov₁ hCov₂ v₀ n)) :=
  (isTwoBlockGSSeq_algA1Seq_sphere hCov₁ hCov₂ hR₁ hR₂ hv₀).antitone_obj

/-- Algorithm 1 admits at least one cluster point
`v* ∈ Metric.sphere 0 1 ×ˢ Metric.sphere 0 1`. -/
theorem algA1Seq_exists_mapClusterPt [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₀ : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)}
    (hv₀ : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    ∃ vStar ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
        Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
      MapClusterPt vStar atTop (algA1Seq hCov₁ hCov₂ v₀) :=
  (isTwoBlockGSSeq_algA1Seq_sphere hCov₁ hCov₂ hR₁ hR₂ hv₀).exists_mapClusterPt_of_isSeqCoerciveOn
    Metric.isClosed_sphere Metric.isClosed_sphere
    (continuousOn_twoUEObjective_sphere hR₁ hR₂)
    (Optimization.IsSeqCoerciveOn.of_isBounded
      (Metric.isBounded_sphere.prod Metric.isBounded_sphere))

/-- **Proposition 2 (`prop:prop_2UE`)**: For any Hermitian channel covariances `Σ₁, Σ₂` with
positive-definite UE receive covariances `R₁ = ueCovariance Σ₁`, `R₂ = ueCovariance Σ₂` (`0 < N`)
and initial unit vectors `v₀ ∈ S^{2N-1} × S^{2N-1}`, Algorithm 1 (`alg:A1`) admits at least one
cluster point `v* ∈ S^{2N-1} × S^{2N-1}`, and for every cluster point `v*`:
1. `v* ∈ S^{2N-1} × S^{2N-1}` and the full objective sequence converges to `δ(v*)`.
2. `v*` is blockwise globally optimal on `Metric.sphere 0 1`, on the punctured unit ball
   `{v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}`, and on all nonzero vectors `{v | v ≠ 0}`.
3. The full real Fréchet derivative vanishes at `v*`
   (`fderiv ℝ (twoUEObjective Cov₁ Cov₂) v* = 0`), yielding both Riemannian tangent-sphere
   stationarity and the relaxed unit-ball variational inequality
   `0 ≤ fderiv ℝ (twoUEObjective Cov₁ Cov₂) v* (z - v*)` for all `z` in
   `Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1`. -/
theorem prop_twoUE_algA1 [NeZero N]
    {Cov₁ Cov₂ : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov₁ : Cov₁.IsHermitian) (hCov₂ : Cov₂.IsHermitian)
    (hR₁ : (ueCovariance Cov₁).PosDef) (hR₂ : (ueCovariance Cov₂).PosDef)
    {v₀ : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)}
    (hv₀ : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    (∃ vStar ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
        Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
      MapClusterPt vStar atTop (algA1Seq hCov₁ hCov₂ v₀)) ∧
    ∀ vStar, MapClusterPt vStar atTop (algA1Seq hCov₁ hCov₂ v₀) →
      vStar ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
          Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ∧
        Tendsto (fun n ↦ twoUEObjective Cov₁ Cov₂ (algA1Seq hCov₁ hCov₂ v₀ n))
          atTop (𝓝 (twoUEObjective Cov₁ Cov₂ vStar)) ∧
        IsMinOn (fun z₁ ↦ twoUEObjective Cov₁ Cov₂ (z₁, vStar.2))
          (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) vStar.1 ∧
        IsMinOn (fun z₂ ↦ twoUEObjective Cov₁ Cov₂ (vStar.1, z₂))
          (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) vStar.2 ∧
        IsMinOn (fun z₁ ↦ twoUEObjective Cov₁ Cov₂ (z₁, vStar.2))
          {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} vStar.1 ∧
        IsMinOn (fun z₂ ↦ twoUEObjective Cov₁ Cov₂ (vStar.1, z₂))
          {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} vStar.2 ∧
        IsMinOn (fun z₁ ↦ twoUEObjective Cov₁ Cov₂ (z₁, vStar.2))
          {v : EuclideanSpace ℂ (Fin N) | v ≠ 0} vStar.1 ∧
        IsMinOn (fun z₂ ↦ twoUEObjective Cov₁ Cov₂ (vStar.1, z₂))
          {v : EuclideanSpace ℂ (Fin N) | v ≠ 0} vStar.2 ∧
        fderiv ℝ (twoUEObjective Cov₁ Cov₂) vStar = 0 ∧
        (∀ h : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N),
          (⟪vStar.1, h.1⟫_ℂ).re = 0 → (⟪vStar.2, h.2⟫_ℂ).re = 0 →
            fderiv ℝ (twoUEObjective Cov₁ Cov₂) vStar h = 0) ∧
        (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1,
          0 ≤ fderiv ℝ (twoUEObjective Cov₁ Cov₂) vStar (z - vStar)) := by
  refine ⟨algA1Seq_exists_mapClusterPt hCov₁ hCov₂ hR₁ hR₂ hv₀, fun vStar hcluster ↦ ?_⟩
  obtain ⟨hvStar, htendsto, hmin₁_sphere, hmin₂_sphere⟩ :=
    (isTwoBlockGSSeq_algA1Seq_sphere hCov₁ hCov₂ hR₁ hR₂ hv₀).isMinOn_blocks_of_mapClusterPt
      Metric.isClosed_sphere Metric.isClosed_sphere
      (continuousOn_twoUEObjective_sphere hR₁ hR₂) hcluster
  have hv₁_ne : vStar.1 ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hvStar.1⟩
  have hv₂_ne : vStar.2 ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hvStar.2⟩
  have hmin₁_nz :
      IsMinOn (fun z₁ ↦ twoUEObjective Cov₁ Cov₂ (z₁, vStar.2))
        {v : EuclideanSpace ℂ (Fin N) | v ≠ 0} vStar.1 := by
    refine isMinOn_iff.mpr fun z₁ hz₁ ↦ ?_
    have hc_ne : ((‖z₁‖ : ℝ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₁))
    have hunit : (((‖z₁‖ : ℝ) : ℂ)⁻¹ • z₁) ∈
        Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₁)]
    rw [← twoUEObjective_smul_left Cov₁ Cov₂ hc_ne z₁ vStar.2]
    exact isMinOn_iff.mp hmin₁_sphere _ hunit
  have hmin₂_nz :
      IsMinOn (fun z₂ ↦ twoUEObjective Cov₁ Cov₂ (vStar.1, z₂))
        {v : EuclideanSpace ℂ (Fin N) | v ≠ 0} vStar.2 := by
    refine isMinOn_iff.mpr fun z₂ hz₂ ↦ ?_
    have hc_ne : ((‖z₂‖ : ℝ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₂))
    have hunit : (((‖z₂‖ : ℝ) : ℂ)⁻¹ • z₂) ∈
        Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₂)]
    rw [← twoUEObjective_smul_right Cov₁ Cov₂ vStar.1 hc_ne z₂]
    exact isMinOn_iff.mp hmin₂_sphere _ hunit
  have hmin₁_pb :
      IsMinOn (fun z₁ ↦ twoUEObjective Cov₁ Cov₂ (z₁, vStar.2))
        {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} vStar.1 :=
    hmin₁_nz.of_subset fun _ hz ↦ norm_pos_iff.mp hz.1
  have hmin₂_pb :
      IsMinOn (fun z₂ ↦ twoUEObjective Cov₁ Cov₂ (vStar.1, z₂))
        {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} vStar.2 :=
    hmin₂_nz.of_subset fun _ hz ↦ norm_pos_iff.mp hz.1
  have hdiff : DifferentiableAt ℝ (twoUEObjective Cov₁ Cov₂) vStar :=
    differentiableAt_twoUEObjective hR₁ hR₂ hv₁_ne hv₂_ne
  have hfd_left :
      (fderiv ℝ (twoUEObjective Cov₁ Cov₂) vStar).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℂ (Fin N)) (EuclideanSpace ℂ (Fin N))) =
        0 := by
    have hloc₁ : IsLocalMin (fun z₁ ↦ twoUEObjective Cov₁ Cov₂ (z₁, vStar.2)) vStar.1 :=
      hmin₁_nz.isLocalMin (isOpen_ne.mem_nhds hv₁_ne)
    have hinj₁ : HasFDerivAt (fun z₁ ↦ (z₁, vStar.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℂ (Fin N)) (EuclideanSpace ℂ (Fin N)))
        vStar.1 :=
      (hasFDerivAt_id vStar.1).prodMk (hasFDerivAt_const vStar.2 vStar.1)
    have hcomp₁ := hdiff.hasFDerivAt.comp vStar.1 hinj₁
    exact hcomp₁.fderiv.symm.trans hloc₁.fderiv_eq_zero
  have hfd_right :
      (fderiv ℝ (twoUEObjective Cov₁ Cov₂) vStar).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℂ (Fin N)) (EuclideanSpace ℂ (Fin N))) =
        0 := by
    have hloc₂ : IsLocalMin (fun z₂ ↦ twoUEObjective Cov₁ Cov₂ (vStar.1, z₂)) vStar.2 :=
      hmin₂_nz.isLocalMin (isOpen_ne.mem_nhds hv₂_ne)
    have hinj₂ : HasFDerivAt (fun z₂ ↦ (vStar.1, z₂))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℂ (Fin N)) (EuclideanSpace ℂ (Fin N)))
        vStar.2 :=
      (hasFDerivAt_const vStar.1 vStar.2).prodMk (hasFDerivAt_id vStar.2)
    have hcomp₂ := hdiff.hasFDerivAt.comp vStar.2 hinj₂
    exact hcomp₂.fderiv.symm.trans hloc₂.fderiv_eq_zero
  have hfd_zero : fderiv ℝ (twoUEObjective Cov₁ Cov₂) vStar = 0 := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    have hsplit : h =
        ContinuousLinearMap.inl ℝ (EuclideanSpace ℂ (Fin N)) (EuclideanSpace ℂ (Fin N)) h.1 +
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℂ (Fin N)) (EuclideanSpace ℂ (Fin N)) h.2 :=
      Prod.ext (by simp) (by simp)
    rw [hsplit, map_add]
    have h1 :
        fderiv ℝ (twoUEObjective Cov₁ Cov₂) vStar
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℂ (Fin N)) (EuclideanSpace ℂ (Fin N))
              h.1) = 0 :=
      congrArg (fun L : EuclideanSpace ℂ (Fin N) →L[ℝ] ℝ ↦ L h.1) hfd_left
    have h2 :
        fderiv ℝ (twoUEObjective Cov₁ Cov₂) vStar
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℂ (Fin N)) (EuclideanSpace ℂ (Fin N))
              h.2) = 0 :=
      congrArg (fun L : EuclideanSpace ℂ (Fin N) →L[ℝ] ℝ ↦ L h.2) hfd_right
    rw [h1, h2, add_zero, zero_apply]
  have htan :
      ∀ h : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N),
        (⟪vStar.1, h.1⟫_ℂ).re = 0 → (⟪vStar.2, h.2⟫_ℂ).re = 0 →
          fderiv ℝ (twoUEObjective Cov₁ Cov₂) vStar h = 0 := by
    intro h _ _
    rw [hfd_zero, zero_apply]
  have hvi :
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1,
        0 ≤ fderiv ℝ (twoUEObjective Cov₁ Cov₂) vStar (z - vStar) := by
    intro z _
    rw [hfd_zero, zero_apply]
  exact ⟨hvStar, htendsto, hmin₁_sphere, hmin₂_sphere, hmin₁_pb, hmin₂_pb, hmin₁_nz, hmin₂_nz,
    hfd_zero, htan, hvi⟩

end Algorithm1AndProposition2

end Papers.arxiv_2106_07952
