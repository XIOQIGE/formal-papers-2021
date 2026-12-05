module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Guyard, Cédric Herzet, Clément Elvira,
   "Screen & Relax: Accelerating the resolution of Elastic-net by safe identification of the
   solution support", arXiv:2110.07281, https://arxiv.org/abs/2110.07281. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07281.Problem

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Weighted Quadratic Norms and Reduced Non-Negative Elastic-Net Subproblems

This module formalizes the symmetric positive-definite matrix-weighted norm `‖x‖_M² = xᵀ M x`,
the weighted non-negative Elastic-Net objective arising in safe relaxing and Screen & Relax
dimensionality reductions, existence and uniqueness of its global minimizer for arbitrary linear
penalties, bridges to the unweighted primal problem when `M = I`, and a quadratic convexity
criterion on half-open intervals.

## Main declarations

* `Papers.arxiv_2110_07281.weightedNormSq`,
  `Papers.arxiv_2110_07281.exists_pos_mul_norm_sq_le_weightedNormSq`,
  `Papers.arxiv_2110_07281.weightedNormSq_sub_expansion`: matrix-weighted quadratic form,
  coercivity lower bound, and second-order expansion.
* `Papers.arxiv_2110_07281.weightedPrimalObj`,
  `Papers.arxiv_2110_07281.IsWeightedPrimalMinimizer`,
  `Papers.arxiv_2110_07281.existsUnique_isWeightedPrimalMinimizer`,
  `Papers.arxiv_2110_07281.weightedPrimalMinimizer`: weighted reduced Elastic-Net problem,
  unique solvability, and characterization.
* `Papers.arxiv_2110_07281.weightedPrimalMinimizer_one_eq_primalMinimizer`: coincidence with
  the unweighted primal minimizer when `M = I` and `0 ≤ λ`.
* `Papers.arxiv_2110_07281.nonneg_of_quadratic_nonneg_on_Ioc`: global nonnegativity of
  `L + Q` from local nonnegativity of `t * L + t² * Q` on `(0, t₀]`.

## Source correspondence

Read against `arXiv:2110.07281` (`sections/introduction.tex`, `sections/relaxing.tex`, and
`sections/screen_relax.tex`):

* Weighted norm `‖x‖_M²` (`sections/introduction.tex`): `Papers.arxiv_2110_07281.weightedNormSq`,
  `Papers.arxiv_2110_07281.exists_pos_mul_norm_sq_le_weightedNormSq`,
  `Papers.arxiv_2110_07281.weightedNormSq_sub_expansion`.
* `\label{eq: relax reduced problem A}`, `\label{eq: screen-relax reduced problem A}`
  (`sections/relaxing.tex`, `sections/screen_relax.tex`):
  `Papers.arxiv_2110_07281.weightedPrimalObj`,
  `Papers.arxiv_2110_07281.IsWeightedPrimalMinimizer`,
  `Papers.arxiv_2110_07281.existsUnique_isWeightedPrimalMinimizer`,
  `Papers.arxiv_2110_07281.weightedPrimalMinimizer`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix Set

namespace Papers.arxiv_2110_07281

/-! ### 1. Matrix-weighted quadratic norm `‖x‖_M²` -/

section WeightedNorm

variable {k : Type*} [Fintype k]

/-- Weighted squared quadratic norm `‖x‖_M² = xᵀ M x` induced by a matrix `M : Matrix k k ℝ`. -/
def weightedNormSq (M : Matrix k k ℝ) (x : EuclideanSpace ℝ k) : ℝ :=
  dotProduct x.ofLp (M *ᵥ x.ofLp)

/-- Definitional equation for `weightedNormSq`. -/
theorem weightedNormSq_def (M : Matrix k k ℝ) (x : EuclideanSpace ℝ k) :
    weightedNormSq M x = dotProduct x.ofLp (M *ᵥ x.ofLp) :=
  rfl

@[simp, grind =]
theorem weightedNormSq_apply (M : Matrix k k ℝ) (x : EuclideanSpace ℝ k) :
    weightedNormSq M x = dotProduct x.ofLp (M *ᵥ x.ofLp) :=
  rfl

/-- Coordinate-sum expansion of `weightedNormSq M x`. -/
theorem weightedNormSq_eq_sum (M : Matrix k k ℝ) (x : EuclideanSpace ℝ k) :
    weightedNormSq M x = ∑ i, x i * ∑ j, M i j * x j :=
  rfl

theorem weightedNormSq_zero (M : Matrix k k ℝ) : weightedNormSq M 0 = 0 := by
  simp [weightedNormSq_apply]

theorem weightedNormSq_smul (M : Matrix k k ℝ) (c : ℝ) (x : EuclideanSpace ℝ k) :
    weightedNormSq M (c • x) = c ^ 2 * weightedNormSq M x := by
  simp only [weightedNormSq_eq_sum, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem weightedNormSq_one [DecidableEq k] (x : EuclideanSpace ℝ k) :
    weightedNormSq (1 : Matrix k k ℝ) x = ‖x‖ ^ 2 := by
  rw [weightedNormSq_apply, one_mulVec, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- Weighted norm squared for `M = I + Bᵀ B`: `‖x‖_{I + Bᵀ B}² = ‖x‖₂² + ‖B x‖₂²`. -/
theorem weightedNormSq_one_add_transpose_mul_self {m : Type*} [Fintype m] [DecidableEq k]
    (B : Matrix m k ℝ) (x : EuclideanSpace ℝ k) :
    weightedNormSq ((1 : Matrix k k ℝ) + Bᵀ * B) x =
      ‖x‖ ^ 2 + ‖WithLp.toLp 2 (B *ᵥ x.ofLp)‖ ^ 2 := by
  rw [weightedNormSq_apply, add_mulVec, one_mulVec, dotProduct_add,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- Continuity of `weightedNormSq M` on `EuclideanSpace ℝ k`. -/
theorem continuous_weightedNormSq (M : Matrix k k ℝ) : Continuous (weightedNormSq M) := by
  rw [show weightedNormSq M = fun x : EuclideanSpace ℝ k ↦ ∑ i, x i * ∑ j, M i j * x j from
    funext (weightedNormSq_eq_sum M)]
  have hcoord : ∀ i : k, Continuous fun x : EuclideanSpace ℝ k ↦ x i :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : k ↦ ℝ) i
  fun_prop

/-- Strict positivity of `weightedNormSq M x` for `x ≠ 0` when `M` is positive definite. -/
theorem weightedNormSq_pos {M : Matrix k k ℝ} (hM : M.PosDef) {x : EuclideanSpace ℝ k}
    (hx : x ≠ 0) :
    0 < weightedNormSq M x := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 (by simpa using h))
  simpa [weightedNormSq_apply] using hM.dotProduct_mulVec_pos hx'

/-- Nonnegativity of `weightedNormSq M x` when `M` is positive definite. -/
theorem weightedNormSq_nonneg {M : Matrix k k ℝ} (hM : M.PosDef) (x : EuclideanSpace ℝ k) :
    0 ≤ weightedNormSq M x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (weightedNormSq_pos hM hx).le

theorem weightedNormSq_eq_zero_iff {M : Matrix k k ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ k) :
    weightedNormSq M x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hx
  exact (weightedNormSq_pos hM hx).ne' h

/-- Uniform quadratic coercivity bound `c ‖x‖₂² ≤ ‖x‖_M²` for any positive definite `M`. -/
theorem exists_pos_mul_norm_sq_le_weightedNormSq {M : Matrix k k ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ k, c * ‖x‖ ^ 2 ≤ weightedNormSq M x := by
  by_cases hk : IsEmpty k
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  · rw [not_isEmpty_iff] at hk
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ k) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ k) 1) :=
      isCompact_sphere (0 : EuclideanSpace ℝ k) 1
    obtain ⟨u, huS, humin⟩ :=
      hcomp.exists_isMinOn hne (continuous_weightedNormSq M).continuousOn
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp huS
    have hu_ne : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hu_norm
      norm_num at hu_norm
    refine ⟨weightedNormSq M u, weightedNormSq_pos hM hu_ne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hunit_mem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : EuclideanSpace ℝ k) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      have hle : weightedNormSq M u ≤ weightedNormSq M (‖x‖⁻¹ • x) := humin hunit_mem
      rw [weightedNormSq_smul] at hle
      calc weightedNormSq M u * ‖x‖ ^ 2
          ≤ ((‖x‖⁻¹) ^ 2 * weightedNormSq M x) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = weightedNormSq M x := by field_simp [hx_pos.ne']

/-- Second-order expansion of `weightedNormSq M` for a symmetric (Hermitian) matrix `M`:
`‖z‖_M² - ‖x‖_M² = ‖z - x‖_M² + 2 (M x) ⬝ᵥ (z - x)`. -/
theorem weightedNormSq_sub_expansion {M : Matrix k k ℝ} (hM : M.IsHermitian)
    (x z : EuclideanSpace ℝ k) :
    weightedNormSq M z - weightedNormSq M x =
      weightedNormSq M (z - x) + 2 * dotProduct (M *ᵥ x.ofLp) (z - x).ofLp := by
  have hsymm : ∀ i j : k, M j i = M i j := fun i j ↦ hM.apply i j
  have hcross :
      ∑ i, (z i - x i) * ∑ j, M i j * x j = ∑ i, x i * ∑ j, M i j * (z j - x j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm j i]
    ring
  simp only [weightedNormSq_eq_sum, dotProduct, mulVec, PiLp.sub_apply]
  calc ∑ i, z i * ∑ j, M i j * z j - ∑ i, x i * ∑ j, M i j * x j
      = (∑ i, (z i - x i) * ∑ j, M i j * (z j - x j) +
          ∑ i, x i * ∑ j, M i j * (z j - x j)) +
          ∑ i, (z i - x i) * ∑ j, M i j * x j := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = ∑ i, (z i - x i) * ∑ j, M i j * (z j - x j) +
          2 * ∑ i, (∑ j, M i j * x j) * (z i - x i) := by
        rw [← hcross]
        have hcomm : ∑ i, (z i - x i) * ∑ j, M i j * x j =
            ∑ i, (∑ j, M i j * x j) * (z i - x i) :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hcomm]
        ring

end WeightedNorm

/-! ### 2. Weighted Elastic-Net objective and unique global minimizer -/

section WeightedObjective

variable {m k : Type*} [Fintype m] [Fintype k]

/-- Matrix-weighted non-negative Elastic-Net objective:
`P_M(x) = (1/2) ‖y - A x‖₂² + ⟪λ, x⟫ + (ε/2) ‖x‖_M²`. -/
def weightedPrimalObj (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ k)
    (eps : ℝ) (M : Matrix k k ℝ) (x : EuclideanSpace ℝ k) : ℝ :=
  1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 + inner ℝ lam x +
    eps / 2 * weightedNormSq M x

/-- Definitional equation for `weightedPrimalObj`. -/
theorem weightedPrimalObj_def (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ k) (eps : ℝ) (M : Matrix k k ℝ) (x : EuclideanSpace ℝ k) :
    weightedPrimalObj A y lam eps M x =
      1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 + inner ℝ lam x +
        eps / 2 * weightedNormSq M x :=
  rfl

@[simp, grind =]
theorem weightedPrimalObj_apply (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ k) (eps : ℝ) (M : Matrix k k ℝ) (x : EuclideanSpace ℝ k) :
    weightedPrimalObj A y lam eps M x =
      1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 + inner ℝ lam x +
        eps / 2 * weightedNormSq M x :=
  rfl

theorem weightedPrimalObj_one_eq_primalObj [DecidableEq k] (A : Matrix m k ℝ)
    (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ k) (eps : ℝ) (x : EuclideanSpace ℝ k) :
    weightedPrimalObj A y lam eps (1 : Matrix k k ℝ) x = primalObj A y lam eps x := by
  rw [weightedPrimalObj_apply, weightedNormSq_one, primalObj_apply]

/-- Continuity of `weightedPrimalObj A y lam eps M`. -/
theorem continuous_weightedPrimalObj (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ k) (eps : ℝ) (M : Matrix k k ℝ) :
    Continuous (weightedPrimalObj A y lam eps M) := by
  have h1 : Continuous fun x : EuclideanSpace ℝ k ↦
      1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 := by
    rw [show (fun x : EuclideanSpace ℝ k ↦ 1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2) =
        fun x ↦ 1 / 2 * ∑ j, (y j - (A *ᵥ x.ofLp) j) ^ 2 from by
      ext x
      simp [EuclideanSpace.real_norm_sq_eq]]
    have hcoord : ∀ i : k, Continuous fun x : EuclideanSpace ℝ k ↦ x i :=
      fun i ↦ PiLp.continuous_apply 2 (fun _ : k ↦ ℝ) i
    fun_prop
  have h2 : Continuous fun x : EuclideanSpace ℝ k ↦ inner ℝ lam x :=
    continuous_const.inner continuous_id
  have h3 : Continuous fun x : EuclideanSpace ℝ k ↦ eps / 2 * weightedNormSq M x :=
    continuous_const.mul (continuous_weightedNormSq M)
  exact (h1.add h2).add h3

/-- Second-order Taylor expansion of `weightedPrimalObj A y lam eps M` around any point `x`:
`P_M(z) - P_M(x) = (1/2) ‖A(z - x)‖₂² + (ε/2) ‖z - x‖_M²
  + ∑ i, (ε (M x)_i - ((Aᵀ (y - A x))_i - λ_i)) (z_i - x_i)`. -/
theorem weightedPrimalObj_sub_eq (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ k) (eps : ℝ) {M : Matrix k k ℝ} (hM : M.IsHermitian)
    (x z : EuclideanSpace ℝ k) :
    weightedPrimalObj A y lam eps M z - weightedPrimalObj A y lam eps M x =
      1 / 2 * ‖WithLp.toLp 2 (A *ᵥ (z - x).ofLp)‖ ^ 2 +
        eps / 2 * weightedNormSq M (z - x) +
        ∑ i, (eps * (M *ᵥ x.ofLp) i -
          ((Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) i - lam i)) * (z i - x i) := by
  classical
  have hdiff_unweighted := primalObj_sub_eq A y lam eps x z
  have hM_exp := weightedNormSq_sub_expansion hM x z
  have h1_exp :=
    weightedNormSq_sub_expansion (isHermitian_one : (1 : Matrix k k ℝ).IsHermitian) x z
  rw [weightedNormSq_one, weightedNormSq_one, weightedNormSq_one, one_mulVec] at h1_exp
  have hP_rel :
      weightedPrimalObj A y lam eps M z - weightedPrimalObj A y lam eps M x =
        (primalObj A y lam eps z - primalObj A y lam eps x) +
          eps / 2 * (weightedNormSq M z - weightedNormSq M x) -
          eps / 2 * (‖z‖ ^ 2 - ‖x‖ ^ 2) := by
    simp only [weightedPrimalObj_apply, primalObj_apply]
    ring
  have hdot :
      eps / 2 * (2 * dotProduct (M *ᵥ x.ofLp) (z - x).ofLp) -
          eps / 2 * (2 * dotProduct x.ofLp (z - x).ofLp) =
        eps * ∑ i, ((M *ᵥ x.ofLp) i - x i) * (z i - x i) := by
    simp only [dotProduct, PiLp.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hlin :
      ∑ i, (eps * x i - ((Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) i - lam i)) *
          (z i - x i) +
        eps * ∑ i, ((M *ᵥ x.ofLp) i - x i) * (z i - x i) =
      ∑ i, (eps * (M *ᵥ x.ofLp) i -
        ((Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) i - lam i)) * (z i - x i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc weightedPrimalObj A y lam eps M z - weightedPrimalObj A y lam eps M x
      = (primalObj A y lam eps z - primalObj A y lam eps x) +
          eps / 2 * (weightedNormSq M z - weightedNormSq M x) -
          eps / 2 * (‖z‖ ^ 2 - ‖x‖ ^ 2) := hP_rel
    _ = 1 / 2 * ‖WithLp.toLp 2 (A *ᵥ (z - x).ofLp)‖ ^ 2 +
          eps / 2 * weightedNormSq M (z - x) +
          (∑ i, (eps * x i - ((Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) i - lam i)) *
              (z i - x i) +
            (eps / 2 * (2 * dotProduct (M *ᵥ x.ofLp) (z - x).ofLp) -
              eps / 2 * (2 * dotProduct x.ofLp (z - x).ofLp))) := by
        rw [hdiff_unweighted, hM_exp, h1_exp]
        ring
    _ = 1 / 2 * ‖WithLp.toLp 2 (A *ᵥ (z - x).ofLp)‖ ^ 2 +
          eps / 2 * weightedNormSq M (z - x) +
          ∑ i, (eps * (M *ᵥ x.ofLp) i -
            ((Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) i - lam i)) * (z i - x i) := by
        rw [hdot, hlin]

/-- Predicate that `x : EuclideanSpace ℝ k` minimizes `weightedPrimalObj A y lam eps M` over the
nonnegative orthant `{z | 0 ≤ z}`. -/
def IsWeightedPrimalMinimizer (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ k) (eps : ℝ) (M : Matrix k k ℝ) (x : EuclideanSpace ℝ k) : Prop :=
  0 ≤ x ∧
    ∀ z : EuclideanSpace ℝ k, 0 ≤ z →
      weightedPrimalObj A y lam eps M x ≤ weightedPrimalObj A y lam eps M z

/-- Definitional equation for `IsWeightedPrimalMinimizer`. -/
theorem isWeightedPrimalMinimizer_def (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ k) (eps : ℝ) (M : Matrix k k ℝ) (x : EuclideanSpace ℝ k) :
    IsWeightedPrimalMinimizer A y lam eps M x =
      (0 ≤ x ∧ ∀ z : EuclideanSpace ℝ k, 0 ≤ z →
        weightedPrimalObj A y lam eps M x ≤ weightedPrimalObj A y lam eps M z) :=
  rfl

@[simp, grind =]
theorem isWeightedPrimalMinimizer_iff {A : Matrix m k ℝ} {y : EuclideanSpace ℝ m}
    {lam : EuclideanSpace ℝ k} {eps : ℝ} {M : Matrix k k ℝ} {x : EuclideanSpace ℝ k} :
    IsWeightedPrimalMinimizer A y lam eps M x ↔
      0 ≤ x ∧ ∀ z : EuclideanSpace ℝ k, 0 ≤ z →
        weightedPrimalObj A y lam eps M x ≤ weightedPrimalObj A y lam eps M z :=
  Iff.rfl

theorem isWeightedPrimalMinimizer_one_iff_isPrimalMinimizer [DecidableEq k] {A : Matrix m k ℝ}
    {y : EuclideanSpace ℝ m} {lam : EuclideanSpace ℝ k} {eps : ℝ} {x : EuclideanSpace ℝ k} :
    IsWeightedPrimalMinimizer A y lam eps (1 : Matrix k k ℝ) x ↔
      IsPrimalMinimizer A y lam eps x := by
  simp only [isWeightedPrimalMinimizer_iff, weightedPrimalObj_one_eq_primalObj,
    isPrimalMinimizer_iff]

/-- Coercive existence of a global minimizer for `weightedPrimalObj A y lam eps M` on `{z | 0 ≤ z}`
for any `lam`, any `0 < ε`, and any positive-definite `M`. -/
theorem exists_isWeightedPrimalMinimizer (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ k) {eps : ℝ} (heps : 0 < eps) {M : Matrix k k ℝ}
    (hM : M.PosDef) :
    ∃ x : EuclideanSpace ℝ k, IsWeightedPrimalMinimizer A y lam eps M x := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_sq_le_weightedNormSq hM
  let a : ℝ := eps * c / 2
  have ha_pos : 0 < a := by positivity
  let P0 : ℝ := weightedPrimalObj A y lam eps M 0
  let R : ℝ := (‖lam‖ + Real.sqrt (‖lam‖ ^ 2 + 4 * a * (P0 + 1))) / (2 * a) + 1
  have hR_nonneg : 0 ≤ R := by simp only [R]; positivity
  let K : Set (EuclideanSpace ℝ k) := {x | 0 ≤ x} ∩ Metric.closedBall 0 R
  have hclosed_orth : IsClosed {x : EuclideanSpace ℝ k | 0 ≤ x} := by
    have heq : {x : EuclideanSpace ℝ k | 0 ≤ x} =
        ⋂ i : k, {x : EuclideanSpace ℝ k | 0 ≤ x i} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      exact Iff.rfl
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : k ↦ ℝ) i)
  have hcompact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ k) R).inter_left hclosed_orth
  have h0K : (0 : EuclideanSpace ℝ k) ∈ K :=
    ⟨show (0 : EuclideanSpace ℝ k) ≤ 0 from le_rfl,
      by simp only [Metric.mem_closedBall, dist_self]; exact hR_nonneg⟩
  obtain ⟨x, hxK, hxmin⟩ :=
    hcompact.exists_isMinOn ⟨0, h0K⟩ (continuous_weightedPrimalObj A y lam eps M).continuousOn
  refine ⟨x, hxK.1, fun z hz ↦ ?_⟩
  by_cases hzR : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ k) R
  · exact hxmin ⟨hz, hzR⟩
  · have hnorm_gt : R < ‖z‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hzR
      exact hzR
    have hP0_nonneg : 0 ≤ P0 := by
      simp [P0, weightedPrimalObj_apply]
    have hR_ge : (‖lam‖ + Real.sqrt (‖lam‖ ^ 2 + 4 * a * (P0 + 1))) / (2 * a) < R := by
      simp [R]
    have hquad : P0 < a * ‖z‖ ^ 2 - ‖lam‖ * ‖z‖ := by
      have h1 : ‖lam‖ + Real.sqrt (‖lam‖ ^ 2 + 4 * a * (P0 + 1)) < 2 * a * ‖z‖ := by
        calc ‖lam‖ + Real.sqrt (‖lam‖ ^ 2 + 4 * a * (P0 + 1))
            = (2 * a) * ((‖lam‖ + Real.sqrt (‖lam‖ ^ 2 + 4 * a * (P0 + 1))) / (2 * a)) := by
              field_simp [ha_pos.ne']
          _ < (2 * a) * ‖z‖ := mul_lt_mul_of_pos_left (hR_ge.trans hnorm_gt) (by positivity)
      have h2 : Real.sqrt (‖lam‖ ^ 2 + 4 * a * (P0 + 1)) < 2 * a * ‖z‖ - ‖lam‖ := by linarith
      have h3 : ‖lam‖ ^ 2 + 4 * a * (P0 + 1) < (2 * a * ‖z‖ - ‖lam‖) ^ 2 := by
        calc ‖lam‖ ^ 2 + 4 * a * (P0 + 1)
            = Real.sqrt (‖lam‖ ^ 2 + 4 * a * (P0 + 1)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ < (2 * a * ‖z‖ - ‖lam‖) ^ 2 :=
              (sq_lt_sq₀ (Real.sqrt_nonneg _)
                (le_trans (Real.sqrt_nonneg _) h2.le)).mpr h2
      nlinarith
    have hcs : -‖lam‖ * ‖z‖ ≤ inner ℝ lam z := by
      have h := abs_real_inner_le_norm lam z
      linarith [(abs_le.mp h).1]
    have hdata_nonneg : 0 ≤ 1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ z.ofLp)‖ ^ 2 := by positivity
    have hquad_le : a * ‖z‖ ^ 2 ≤ eps / 2 * weightedNormSq M z := by
      calc a * ‖z‖ ^ 2 = eps / 2 * (c * ‖z‖ ^ 2) := by simp only [a]; ring
        _ ≤ eps / 2 * weightedNormSq M z :=
            mul_le_mul_of_nonneg_left (hc_le z) (by positivity)
    have hP0_lt : P0 < weightedPrimalObj A y lam eps M z := by
      rw [weightedPrimalObj_apply]
      linarith
    exact (hxmin h0K).trans hP0_lt.le

/-- First-order variational inequality for a minimizer of `weightedPrimalObj` on `{z | 0 ≤ z}`. -/
theorem weightedPrimal_variational_ineq (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ k) {eps : ℝ} (heps : 0 < eps) {M : Matrix k k ℝ}
    (hM : M.PosDef) {x : EuclideanSpace ℝ k}
    (hx : IsWeightedPrimalMinimizer A y lam eps M x) {z : EuclideanSpace ℝ k} (hz : 0 ≤ z) :
    0 ≤ ∑ i, (eps * (M *ᵥ x.ofLp) i -
      ((Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) i - lam i)) * (z i - x i) := by
  let u : EuclideanSpace ℝ m := y - WithLp.toLp 2 (A *ᵥ x.ofLp)
  let g : EuclideanSpace ℝ k :=
    WithLp.toLp 2 fun i ↦ eps * (M *ᵥ x.ofLp) i - ((Aᵀ *ᵥ u.ofLp) i - lam i)
  change 0 ≤ ∑ i, g i * (z i - x i)
  by_contra hneg
  obtain ⟨c, hlt⟩ : ∃ c : ℝ, ∑ i, g i * (z i - x i) = -c ∧ 0 < c :=
    ⟨-(∑ i, g i * (z i - x i)), by ring, neg_pos.mpr (not_le.mp hneg)⟩
  let q : ℝ :=
    1 / 2 * ‖WithLp.toLp 2 (A *ᵥ (z - x).ofLp)‖ ^ 2 + eps / 2 * weightedNormSq M (z - x)
  have hq_nonneg : 0 ≤ q := by
    have h1 : 0 ≤ 1 / 2 * ‖WithLp.toLp 2 (A *ᵥ (z - x).ofLp)‖ ^ 2 := by positivity
    have h2 : 0 ≤ eps / 2 * weightedNormSq M (z - x) :=
      mul_nonneg (by positivity) (weightedNormSq_nonneg hM _)
    dsimp only [q]
    linarith
  have hdenom_pos : 0 < 2 * (q + 1) := by positivity
  let t : ℝ := min (1 / 2) (c / (2 * (q + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hlt.2 hdenom_pos)
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_bound : t ≤ c / (2 * (q + 1)) := min_le_right _ _
  let xt : EuclideanSpace ℝ k := x + t • (z - x)
  have hxt_nonneg : 0 ≤ xt := fun i ↦ by
    have h1 : 0 ≤ (1 - t) * x i := mul_nonneg (sub_nonneg.mpr ht_le_one) (hx.1 i)
    have h2 : 0 ≤ t * z i := mul_nonneg ht_pos.le (hz i)
    have hcomp : xt i = x i + t * (z i - x i) := rfl
    change (0 : ℝ) ≤ xt i
    linarith
  have hdiff := weightedPrimalObj_sub_eq A y lam eps hM.isHermitian x xt
  have hxt_sub : xt - x = t • (z - x) := add_sub_cancel_left x (t • (z - x))
  have hquad_xt :
      1 / 2 * ‖WithLp.toLp 2 (A *ᵥ (xt - x).ofLp)‖ ^ 2 +
        eps / 2 * weightedNormSq M (xt - x) = t ^ 2 * q := by
    rw [hxt_sub]
    have hmul : WithLp.toLp 2 (A *ᵥ (t • (z - x)).ofLp) =
        t • WithLp.toLp 2 (A *ᵥ (z - x).ofLp) := by
      ext j
      simp only [PiLp.smul_apply, smul_eq_mul, mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    rw [hmul, norm_smul, Real.norm_of_nonneg ht_pos.le, weightedNormSq_smul]
    simp only [q]
    ring
  have hlin_xt :
      ∑ i, (eps * (M *ᵥ x.ofLp) i - ((Aᵀ *ᵥ u.ofLp) i - lam i)) * (xt i - x i) = -t * c := by
    calc ∑ i, (eps * (M *ᵥ x.ofLp) i - ((Aᵀ *ᵥ u.ofLp) i - lam i)) * (xt i - x i)
        = ∑ i, g i * (t * (z i - x i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [g, u, xt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      _ = t * ∑ i, g i * (z i - x i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = -t * c := by rw [hlt.1]; ring
  have hP_le : weightedPrimalObj A y lam eps M x ≤ weightedPrimalObj A y lam eps M xt :=
    hx.2 xt hxt_nonneg
  have htq_lt : t * q < c / 2 := by
    have hlt_q1 : q < q + 1 := lt_add_one q
    calc t * q ≤ (c / (2 * (q + 1))) * q := mul_le_mul_of_nonneg_right ht_bound hq_nonneg
      _ < (c / (2 * (q + 1))) * (q + 1) :=
          mul_lt_mul_of_pos_left hlt_q1 (div_pos hlt.2 hdenom_pos)
      _ = c / 2 := by field_simp [hdenom_pos.ne']
  have hstrict : t ^ 2 * q - t * c < 0 := by nlinarith
  have hdiff' :
      weightedPrimalObj A y lam eps M xt - weightedPrimalObj A y lam eps M x =
        t ^ 2 * q - t * c := by
    rw [hdiff, hquad_xt, hlin_xt]
    ring
  linarith

/-- Unique existence of the global minimizer for `weightedPrimalObj A y lam eps M` on `{z | 0 ≤ z}`
when `0 < ε` and `M` is positive definite. -/
theorem existsUnique_isWeightedPrimalMinimizer (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ k) {eps : ℝ} (heps : 0 < eps) {M : Matrix k k ℝ}
    (hM : M.PosDef) :
    ∃! x : EuclideanSpace ℝ k, IsWeightedPrimalMinimizer A y lam eps M x := by
  obtain ⟨x0, hx0⟩ := exists_isWeightedPrimalMinimizer A y lam heps hM
  refine ⟨x0, hx0, fun x hx ↦ ?_⟩
  have hdiff := weightedPrimalObj_sub_eq A y lam eps hM.isHermitian x0 x
  have hvar := weightedPrimal_variational_ineq A y lam heps hM hx0 hx.1
  have hdata_nonneg : 0 ≤ 1 / 2 * ‖WithLp.toLp 2 (A *ᵥ (x - x0).ofLp)‖ ^ 2 := by positivity
  have hP_le : weightedPrimalObj A y lam eps M x ≤ weightedPrimalObj A y lam eps M x0 :=
    hx.2 x0 hx0.1
  have hM_nonneg : 0 ≤ weightedNormSq M (x - x0) := weightedNormSq_nonneg hM _
  have hM_le : eps / 2 * weightedNormSq M (x - x0) ≤ 0 := by linarith
  have hM_zero : weightedNormSq M (x - x0) = 0 := by nlinarith
  exact sub_eq_zero.mp ((weightedNormSq_eq_zero_iff hM (x - x0)).mp hM_zero)

/-- The unique global minimizer of `weightedPrimalObj A y lam eps M` on `{z | 0 ≤ z}` when `0 < ε`
and `M.PosDef` (defaulting to `0` otherwise). -/
noncomputable def weightedPrimalMinimizer (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ k) (eps : ℝ) (M : Matrix k k ℝ) : EuclideanSpace ℝ k := by
  classical
  exact if h : 0 < eps ∧ M.PosDef then
    (existsUnique_isWeightedPrimalMinimizer A y lam h.1 h.2).choose
  else 0

/-- Definitional equation for `weightedPrimalMinimizer`. -/
theorem weightedPrimalMinimizer_def (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ k) (eps : ℝ) (M : Matrix k k ℝ) :
    weightedPrimalMinimizer A y lam eps M = by
      classical
      exact if h : 0 < eps ∧ M.PosDef then
        (existsUnique_isWeightedPrimalMinimizer A y lam h.1 h.2).choose
      else 0 :=
  rfl

/-- `weightedPrimalMinimizer A y lam eps M` satisfies `IsWeightedPrimalMinimizer`. -/
theorem isWeightedPrimalMinimizer_weightedPrimalMinimizer (A : Matrix m k ℝ)
    (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ k) {eps : ℝ} (heps : 0 < eps)
    {M : Matrix k k ℝ} (hM : M.PosDef) :
    IsWeightedPrimalMinimizer A y lam eps M (weightedPrimalMinimizer A y lam eps M) := by
  classical
  simpa [weightedPrimalMinimizer, heps, hM] using
    (existsUnique_isWeightedPrimalMinimizer A y lam heps hM).choose_spec.1

/-- Nonnegativity `0 ≤ weightedPrimalMinimizer A y lam eps M`. -/
theorem zero_le_weightedPrimalMinimizer (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ k) (eps : ℝ) (M : Matrix k k ℝ) :
    0 ≤ weightedPrimalMinimizer A y lam eps M := by
  classical
  by_cases h : 0 < eps ∧ M.PosDef
  · simpa [weightedPrimalMinimizer, h] using
      (isWeightedPrimalMinimizer_weightedPrimalMinimizer A y lam h.1 h.2).1
  · simp [weightedPrimalMinimizer, h]

/-- Uniqueness characterization of `weightedPrimalMinimizer`. -/
theorem eq_weightedPrimalMinimizer_iff (A : Matrix m k ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ k) {eps : ℝ} (heps : 0 < eps) {M : Matrix k k ℝ}
    (hM : M.PosDef) {x : EuclideanSpace ℝ k} :
    IsWeightedPrimalMinimizer A y lam eps M x ↔
      x = weightedPrimalMinimizer A y lam eps M := by
  classical
  refine ⟨fun hx ↦ ?_,
    fun h ↦ h ▸ isWeightedPrimalMinimizer_weightedPrimalMinimizer A y lam heps hM⟩
  have hex := existsUnique_isWeightedPrimalMinimizer A y lam heps hM
  simpa [weightedPrimalMinimizer, heps, hM] using hex.choose_spec.2 x hx

/-- When `M = I` and `0 ≤ λ`, `weightedPrimalMinimizer` coincides with `primalMinimizer`. -/
theorem weightedPrimalMinimizer_one_eq_primalMinimizer [DecidableEq k] (A : Matrix m k ℝ)
    (y : EuclideanSpace ℝ m) {lam : EuclideanSpace ℝ k} (hlam : 0 ≤ lam) {eps : ℝ}
    (heps : 0 < eps) :
    weightedPrimalMinimizer A y lam eps (1 : Matrix k k ℝ) = primalMinimizer A y lam eps := by
  have hpos1 : (1 : Matrix k k ℝ).PosDef := by
    simpa using posDef_transpose_mul_self_add_smul_one (0 : Matrix Empty k ℝ) one_pos
  have hmin : IsPrimalMinimizer A y lam eps
      (weightedPrimalMinimizer A y lam eps (1 : Matrix k k ℝ)) :=
    isWeightedPrimalMinimizer_one_iff_isPrimalMinimizer.mp
      (isWeightedPrimalMinimizer_weightedPrimalMinimizer A y lam heps hpos1)
  exact (eq_primalMinimizer_iff A y hlam heps).mp hmin

end WeightedObjective

/-! ### 3. Quadratic convexity helper on half-open intervals -/

section QuadraticConvexity

/-- If `0 < t₀`, `0 ≤ Q`, and `0 ≤ t * L + t² * Q` for every `t ∈ Set.Ioc 0 t₀`, then
`0 ≤ L + Q`. Used to upgrade local feasibility along a line segment to global optimality. -/
theorem nonneg_of_quadratic_nonneg_on_Ioc {L Q t₀ : ℝ} (ht₀ : 0 < t₀) (hQ : 0 ≤ Q)
    (h : ∀ t ∈ Set.Ioc 0 t₀, 0 ≤ t * L + t ^ 2 * Q) :
    0 ≤ L + Q := by
  by_contra hneg
  have hL_neg : L < 0 := by linarith
  obtain ⟨c, hc_eq, hc_pos⟩ : ∃ c : ℝ, L = -c ∧ 0 < c := ⟨-L, by ring, neg_pos.mpr hL_neg⟩
  have hdenom_pos : 0 < 2 * (Q + 1) := by positivity
  let t : ℝ := min t₀ (c / (2 * (Q + 1)))
  have ht_pos : 0 < t := lt_min ht₀ (div_pos hc_pos hdenom_pos)
  have ht_le : t ≤ t₀ := min_le_left _ _
  have ht_bound : t ≤ c / (2 * (Q + 1)) := min_le_right _ _
  have htQ_lt : t * Q < c / 2 := by
    have hlt_Q1 : Q < Q + 1 := lt_add_one Q
    calc t * Q ≤ (c / (2 * (Q + 1))) * Q := mul_le_mul_of_nonneg_right ht_bound hQ
      _ < (c / (2 * (Q + 1))) * (Q + 1) :=
          mul_lt_mul_of_pos_left hlt_Q1 (div_pos hc_pos hdenom_pos)
      _ = c / 2 := by field_simp [hdenom_pos.ne']
  have hstrict : t * L + t ^ 2 * Q < 0 := by
    rw [hc_eq]
    nlinarith
  linarith [h t ⟨ht_pos, ht_le⟩]

end QuadraticConvexity

end Papers.arxiv_2110_07281
