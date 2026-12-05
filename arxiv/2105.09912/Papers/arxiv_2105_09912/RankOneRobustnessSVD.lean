module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John W. Simpson-Porco, Nima Monshizadeh,
   "Diagonal Stability of Systems with Rank-1 Interconnections and Application to Automatic
   Generation Control in Power Systems", arXiv:2105.09912v1, https://arxiv.org/abs/2105.09912.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09912.RankOneDiagonalStability
public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Perturbation Robustness and SVD Dominant-Mode Diagonal Stability

This module formalizes the second half of Section II (from Eq. (17) through Remark II.5) of
Simpson-Porco and Monshizadeh (`arXiv:2105.09912v1`), covering robustness of explicit rank-one
diagonal stability certificates under higher-rank additive perturbations, the five-dimensional
numerical example, Eckart–Young SVD dominant-mode diagonal stability criteria, and
Perron–Frobenius strict dominance and sign-definiteness for irreducible Gram matrices.

## Main declarations

* `Papers.arxiv_2105_09912.isDiagonallyStableWith_neg_diagonal_add_vecMulVec_add`,
  `Papers.arxiv_2105_09912.isDiagonallyStableWith_neg_diagonal_add_vecMulVec_add_smul`:
  robustness of the explicit rank-one diagonal certificate under additive perturbations `E` and
  scaled perturbations `σ • E`.
* `Papers.arxiv_2105_09912.exampleTwoFourPerturb`,
  `Papers.arxiv_2105_09912.exampleTwoFourPerturb_def`,
  `Papers.arxiv_2105_09912.exampleTwoFourMatrix`,
  `Papers.arxiv_2105_09912.exampleTwoFourMatrix_def`,
  `Papers.arxiv_2105_09912.exampleTwoFourMatrix_eq_of`,
  `Papers.arxiv_2105_09912.l2_opNorm_exampleTwoFourPerturb_le`,
  `Papers.arxiv_2105_09912.isDiagonallyStableWith_exampleTwoFourMatrix`:
  the `5 × 5` perturbed rank-one example certified via an explicit rational sum-of-squares operator
  norm bound.
* `Papers.arxiv_2105_09912.isFullSVD_l2_opNorm_sub_dominant_rankOne`,
  `Papers.arxiv_2105_09912.isFullSVD_isDiagonallyStableWith_neg_diagonal_add`,
  `Papers.arxiv_2105_09912.isFullSVD_isDiagonallyStable_neg_diagonal_add`,
  `Papers.arxiv_2105_09912.isFullSVD_dominant_singularValue_strict_of_isIrreducible`,
  `Papers.arxiv_2105_09912.exists_isFullSVD_dominant_pos_right_of_isIrreducible`,
  `Papers.arxiv_2105_09912.exists_isFullSVD_dominant_pos_left_of_isIrreducible`:
  Eckart–Young rank-one remainder operator norm, SVD dominant-mode diagonal stability criteria,
  and Perron–Frobenius positivity and strict dominance for irreducible `Sᵀ * S` or `S * Sᵀ`.

## Source correspondence

- Paper: `arXiv:2105.09912v1` (`main.tex`).
- Section II:
  - Eq. (17):
    `isDiagonallyStableWith_neg_diagonal_add_vecMulVec_add`,
    `isDiagonallyStableWith_neg_diagonal_add_vecMulVec_add_smul`.
  - Example II.4 (`main.tex` lines 1023–1045):
    `exampleTwoFourPerturb`, `exampleTwoFourPerturb_def`, `exampleTwoFourMatrix`,
    `exampleTwoFourMatrix_def`, `exampleTwoFourMatrix_eq_of`,
    `l2_opNorm_exampleTwoFourPerturb_le`, `isDiagonallyStableWith_exampleTwoFourMatrix`.
  - Remark II.5 (Eqs. (18)–(19) and Perron–Frobenius remark):
    `isFullSVD_l2_opNorm_sub_dominant_rankOne`,
    `isFullSVD_isDiagonallyStableWith_neg_diagonal_add`,
    `isFullSVD_isDiagonallyStable_neg_diagonal_add`,
    `isFullSVD_dominant_singularValue_strict_of_isIrreducible`,
    `exists_isFullSVD_dominant_pos_right_of_isIrreducible`,
    `exists_isFullSVD_dominant_pos_left_of_isIrreducible`.
-/

public section

namespace Papers.arxiv_2105_09912

open Matrix
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Robustness Under Higher-Rank Additive Perturbations -/

section PerturbationRobustness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma euclideanSpace_norm_sq_eq_dotProduct {κ : Type*} [Fintype κ] (u : κ → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma real_inner_toLp_eq_dotProduct {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = u ⬝ᵥ v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Robustness under additive perturbation**: for `δ > 0`, `x ≠ 0` entrywise, `y > 0` on a
nonempty finite index type, let `d i = y i / |x i|`, `μ = 1 - ∑ i, (δ i)⁻¹ * max (x i * y i) 0`,
`m = min_i (d i * δ i)`, and `M = max_i d i`. If `∑ i, (δ i)⁻¹ * max (x i * y i) 0 < 1` and
`‖E‖ < μ * (m / M)`, then `-diagonal δ + (vecMulVec x y + E)` is diagonally stable with
certificate `d`. -/
theorem isDiagonallyStableWith_neg_diagonal_add_vecMulVec_add [Nonempty ι]
    (δ x y : ι → ℝ) (hδ : ∀ i, 0 < δ i) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, 0 < y i)
    (hcond : (∑ i, (δ i)⁻¹ * max (x i * y i) 0) < 1) (E : Matrix ι ι ℝ)
    (hE : ‖E‖ <
      (1 - ∑ i, (δ i)⁻¹ * max (x i * y i) 0) *
        (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (y i / |x i|) * δ i) /
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i / |x i|))) :
    (-diagonal δ + (vecMulVec x y + E)).IsDiagonallyStableWith (fun i ↦ y i / |x i|) := by
  let d : ι → ℝ := fun i ↦ y i / |x i|
  let μ : ℝ := 1 - ∑ i, (δ i)⁻¹ * max (x i * y i) 0
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ d i * δ i)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  let A₁ : Matrix ι ι ℝ := -diagonal δ + vecMulVec x y
  let A : Matrix ι ι ℝ := -diagonal δ + (vecMulVec x y + E)
  have hd_pos : ∀ i, 0 < d i := fun i ↦ div_pos (hy i) (abs_pos.mpr (hx i))
  have hμ_pos : 0 < μ := sub_pos.mpr hcond
  have hM_pos : 0 < M := lt_of_lt_of_le (hd_pos (Classical.arbitrary ι))
    (Finset.le_sup' d (Finset.mem_univ (Classical.arbitrary ι)))
  have hA_eq : A = A₁ + E := by dsimp only [A, A₁]; abel
  rw [isDiagonallyStableWith_iff]
  refine ⟨hd_pos, PosDef.of_dotProduct_mulVec_pos
    (isHermitian_neg_transpose_mul_diagonal_add A d) fun v hv ↦ ?_⟩
  rw [star_trivial]
  have hsplit_lyap :
      -(Aᵀ * diagonal d + diagonal d * A) =
        -(A₁ᵀ * diagonal d + diagonal d * A₁) - (Eᵀ * diagonal d + diagonal d * E) := by
    rw [hA_eq, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
  rw [hsplit_lyap, sub_mulVec, dotProduct_sub]
  have hvv_pos : 0 < v ⬝ᵥ v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hA₁_lower : 2 * μ * m * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((-(A₁ᵀ * diagonal d + diagonal d * A₁)) *ᵥ v) := by
    have h2 : m * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((diagonal δ * diagonal d) *ᵥ v) := by
      simp only [diagonal_mul_diagonal, mulVec_diagonal, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hm_le : m ≤ d i * δ i := Finset.inf'_le (fun j ↦ d j * δ j) (Finset.mem_univ i)
      calc
        m * (v i * v i) ≤ (d i * δ i) * (v i * v i) :=
          mul_le_mul_of_nonneg_right hm_le (mul_self_nonneg _)
        _ = v i * (δ i * d i * v i) := by ring
    calc
      2 * μ * m * (v ⬝ᵥ v) = 2 * μ * (m * (v ⬝ᵥ v)) := by ring
      _ ≤ 2 * μ * (v ⬝ᵥ ((diagonal δ * diagonal d) *ᵥ v)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ v ⬝ᵥ ((-(A₁ᵀ * diagonal d + diagonal d * A₁)) *ᵥ v) :=
        rankOne_lyapunov_quad_lower_bound δ x y hδ hx hy v
  have hE_upper : v ⬝ᵥ ((Eᵀ * diagonal d + diagonal d * E) *ᵥ v) ≤ 2 * M * ‖E‖ * (v ⬝ᵥ v) := by
    rw [dotProduct_transpose_mul_diagonal_add_mulVec]
    have hDE : v ⬝ᵥ ((diagonal d * E) *ᵥ v) = (diagonal d *ᵥ v) ⬝ᵥ (E *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, diagonal_transpose]
    have hcs : |(diagonal d *ᵥ v) ⬝ᵥ (E *ᵥ v)| ≤
        ‖WithLp.toLp 2 (diagonal d *ᵥ v)‖ * ‖WithLp.toLp 2 (E *ᵥ v)‖ := by
      simpa only [real_inner_toLp_eq_dotProduct] using
        abs_real_inner_le_norm (WithLp.toLp 2 (diagonal d *ᵥ v)) (WithLp.toLp 2 (E *ᵥ v))
    have hDv : ‖WithLp.toLp 2 (diagonal d *ᵥ v)‖ ≤ M * ‖WithLp.toLp 2 v‖ := by
      have hsq : ‖WithLp.toLp 2 (diagonal d *ᵥ v)‖ ^ 2 ≤ (M * ‖WithLp.toLp 2 v‖) ^ 2 := by
        rw [mul_pow, euclideanSpace_norm_sq_eq_dotProduct, euclideanSpace_norm_sq_eq_dotProduct]
        simp only [mulVec_diagonal, dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsq_le : d i ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (hd_pos i).le (Finset.le_sup' d (Finset.mem_univ i)) 2
        calc
          d i * v i * (d i * v i) = d i ^ 2 * (v i * v i) := by ring
          _ ≤ M ^ 2 * (v i * v i) := mul_le_mul_of_nonneg_right hsq_le (mul_self_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_pos.le (norm_nonneg _))).mp hsq
    have hbound : v ⬝ᵥ ((diagonal d * E) *ᵥ v) ≤ M * ‖E‖ * (v ⬝ᵥ v) := by
      calc
        v ⬝ᵥ ((diagonal d * E) *ᵥ v) = (diagonal d *ᵥ v) ⬝ᵥ (E *ᵥ v) := hDE
        _ ≤ |(diagonal d *ᵥ v) ⬝ᵥ (E *ᵥ v)| := le_abs_self _
        _ ≤ ‖WithLp.toLp 2 (diagonal d *ᵥ v)‖ * ‖WithLp.toLp 2 (E *ᵥ v)‖ := hcs
        _ ≤ (M * ‖WithLp.toLp 2 v‖) * (‖E‖ * ‖WithLp.toLp 2 v‖) :=
          mul_le_mul hDv (E.l2_opNorm_mulVec (WithLp.toLp 2 v)) (norm_nonneg _)
            (mul_nonneg hM_pos.le (norm_nonneg _))
        _ = M * ‖E‖ * (v ⬝ᵥ v) := by rw [← euclideanSpace_norm_sq_eq_dotProduct]; ring
    linarith
  have hmargin : M * ‖E‖ < μ * m := by
    have h := (lt_div_iff₀ hM_pos).mp (by rwa [← mul_div_assoc] at hE : ‖E‖ < μ * m / M)
    linarith
  nlinarith

/-- **Robustness under scaled perturbation `σ • E`**: for `δ > 0`, `x ≠ 0` entrywise, `y > 0` on a
nonempty finite index type, and `‖E‖ ≤ 1`, if `∑ i, (δ i)⁻¹ * max (x i * y i) 0 < 1` and
`|σ| < μ * (m / M)`, then `-diagonal δ + (vecMulVec x y + σ • E)` is diagonally stable with
certificate `d i = y i / |x i|`. -/
theorem isDiagonallyStableWith_neg_diagonal_add_vecMulVec_add_smul [Nonempty ι]
    (δ x y : ι → ℝ) (hδ : ∀ i, 0 < δ i) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, 0 < y i)
    (hcond : (∑ i, (δ i)⁻¹ * max (x i * y i) 0) < 1) (σ : ℝ) (E : Matrix ι ι ℝ)
    (hE : ‖E‖ ≤ 1)
    (hσ : |σ| <
      (1 - ∑ i, (δ i)⁻¹ * max (x i * y i) 0) *
        (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (y i / |x i|) * δ i) /
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i / |x i|))) :
    (-diagonal δ + (vecMulVec x y + σ • E)).IsDiagonallyStableWith (fun i ↦ y i / |x i|) := by
  refine isDiagonallyStableWith_neg_diagonal_add_vecMulVec_add δ x y hδ hx hy hcond (σ • E) ?_
  calc
    ‖σ • E‖ ≤ ‖σ‖ * ‖E‖ := norm_smul_le σ E
    _ = |σ| * ‖E‖ := by rw [Real.norm_eq_abs]
    _ ≤ |σ| * 1 := mul_le_mul_of_nonneg_left hE (abs_nonneg σ)
    _ < _ := by simpa only [mul_one] using hσ

end PerturbationRobustness

/-! ### 2. Five-Dimensional Perturbed Rank-1 Numerical Example -/

section ExampleTwoFour

/-- The `5 × 5` perturbation matrix `E₀` in the five-dimensional numerical robustness example. -/
def exampleTwoFourPerturb : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![2, -1, 0, -1, -1],
    ![-1, 0, -1, 1, -1],
    ![0, 1, -1, 0, 0],
    ![0, 1, -1, 1, 0],
    ![1, 2, 2, -1, 0]]

/-- Definitional expansion of `exampleTwoFourPerturb`. -/
theorem exampleTwoFourPerturb_def :
    exampleTwoFourPerturb =
      Matrix.of ![
        ![2, -1, 0, -1, -1],
        ![-1, 0, -1, 1, -1],
        ![0, 1, -1, 0, 0],
        ![0, 1, -1, 1, 0],
        ![1, 2, 2, -1, 0]] := by rfl

/-- The `5 × 5` parameter-dependent matrix
`-diagonal ![5, 4, 3, 4, 5] + (vecMulVec ![-3, 1, -1, -3, 2] ![1, 1, 1, 1, 1] + a • E₀)`. -/
def exampleTwoFourMatrix (a : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  -diagonal ![5, 4, 3, 4, 5] +
    (vecMulVec ![-3, 1, -1, -3, 2] ![1, 1, 1, 1, 1] + a • exampleTwoFourPerturb)

/-- Definitional expansion of `exampleTwoFourMatrix`. -/
theorem exampleTwoFourMatrix_def (a : ℝ) :
    exampleTwoFourMatrix a =
      -diagonal ![5, 4, 3, 4, 5] +
        (vecMulVec ![-3, 1, -1, -3, 2] ![1, 1, 1, 1, 1] + a • exampleTwoFourPerturb) := by rfl

/-- Explicit `5 × 5` entrywise representation of `exampleTwoFourMatrix`. -/
theorem exampleTwoFourMatrix_eq_of (a : ℝ) :
    exampleTwoFourMatrix a =
      Matrix.of ![
        ![2 * a - 8, -a - 3, -3, -a - 3, -a - 3],
        ![1 - a, -3, 1 - a, a + 1, 1 - a],
        ![-1, a - 1, -a - 4, -1, -1],
        ![-3, a - 3, -a - 3, a - 7, -3],
        ![a + 2, 2 * a + 2, 2 * a + 2, 2 - a, -3]] := by
  ext i j
  rw [exampleTwoFourMatrix_def]
  change -diagonal ![5, 4, 3, 4, 5] i j +
      (vecMulVec ![-3, 1, -1, -3, 2] ![1, 1, 1, 1, 1] i j + a * exampleTwoFourPerturb i j) = _
  rw [exampleTwoFourPerturb_def]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Exact upper bound `‖exampleTwoFourPerturb‖ ≤ 3651 / 1000` in the Euclidean operator norm,
certified by an explicit rational sum-of-squares decomposition of
`(973 / 73) • 1 - exampleTwoFourPerturbᵀ * exampleTwoFourPerturb`. -/
theorem l2_opNorm_exampleTwoFourPerturb_le : ‖exampleTwoFourPerturb‖ ≤ 3651 / 1000 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hsq :
      ‖exampleTwoFourPerturb.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 ≤
        ((3651 / 1000 : ℝ) * ‖v‖) ^ 2 := by
    have hv0 :
        ‖exampleTwoFourPerturb.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 =
          (exampleTwoFourPerturb *ᵥ v.ofLp) ⬝ᵥ (exampleTwoFourPerturb *ᵥ v.ofLp) := by
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, LinearMap.coe_toContinuousLinearMap']
        using euclideanSpace_norm_sq_eq_dotProduct (exampleTwoFourPerturb *ᵥ v.ofLp)
    have hv1 : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      simpa only [WithLp.toLp_ofLp] using euclideanSpace_norm_sq_eq_dotProduct v.ofLp
    rw [hv0, mul_pow, hv1]
    set v₀ : ℝ := v.ofLp 0
    set v₁ : ℝ := v.ofLp 1
    set v₂ : ℝ := v.ofLp 2
    set v₃ : ℝ := v.ofLp 3
    set v₄ : ℝ := v.ofLp 4
    have hmul0 : (exampleTwoFourPerturb *ᵥ v.ofLp) 0 = 2 * v₀ - v₁ - v₃ - v₄ := by
      rw [mulVec, dotProduct, Fin.sum_univ_five, exampleTwoFourPerturb_def]
      simp [v₀, v₁, v₃, v₄]; ring
    have hmul1 : (exampleTwoFourPerturb *ᵥ v.ofLp) 1 = -v₀ - v₂ + v₃ - v₄ := by
      rw [mulVec, dotProduct, Fin.sum_univ_five, exampleTwoFourPerturb_def]
      simp [v₀, v₂, v₃, v₄]; ring
    have hmul2 : (exampleTwoFourPerturb *ᵥ v.ofLp) 2 = v₁ - v₂ := by
      rw [mulVec, dotProduct, Fin.sum_univ_five, exampleTwoFourPerturb_def]
      simp [v₁, v₂]; ring
    have hmul3 : (exampleTwoFourPerturb *ᵥ v.ofLp) 3 = v₁ - v₂ + v₃ := by
      rw [mulVec, dotProduct, Fin.sum_univ_five, exampleTwoFourPerturb_def]
      simp [v₁, v₂, v₃]; ring
    have hmul4 : (exampleTwoFourPerturb *ᵥ v.ofLp) 4 = v₀ + 2 * v₁ + 2 * v₂ - v₃ := by
      rw [mulVec, dotProduct, Fin.sum_univ_five, exampleTwoFourPerturb_def]
      simp [v₀, v₁, v₂, v₃]; ring
    have hlhs :
        (exampleTwoFourPerturb *ᵥ v.ofLp) ⬝ᵥ (exampleTwoFourPerturb *ᵥ v.ofLp) =
          (2 * v₀ - v₁ - v₃ - v₄) ^ 2 + (-v₀ - v₂ + v₃ - v₄) ^ 2 + (v₁ - v₂) ^ 2 +
            (v₁ - v₂ + v₃) ^ 2 + (v₀ + 2 * v₁ + 2 * v₂ - v₃) ^ 2 := by
      rw [dotProduct, Fin.sum_univ_five]
      simp [Fin.isValue, hmul0, hmul1, hmul2, hmul3, hmul4]; ring
    have hrhs : v.ofLp ⬝ᵥ v.ofLp = v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 + v₄ ^ 2 := by
      rw [dotProduct, Fin.sum_univ_five]
      simp [Fin.isValue, v₀, v₁, v₂, v₃, v₄]; ring
    rw [hlhs, hrhs]
    have hsos :
        (973 / 73 : ℝ) * (v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 + v₄ ^ 2) -
          ((2 * v₀ - v₁ - v₃ - v₄) ^ 2 + (-v₀ - v₂ + v₃ - v₄) ^ 2 + (v₁ - v₂) ^ 2 +
            (v₁ - v₂ + v₃) ^ 2 + (v₀ + 2 * v₁ + 2 * v₂ - v₃) ^ 2) =
          (535 / 73 : ℝ) * (v₀ + (292 / 535) * v₃ - (219 / 535) * v₂ + (73 / 535) * v₄) ^ 2 +
            (462 / 73 : ℝ) * (v₁ - (73 / 231) * v₂ - (73 / 462) * v₄) ^ 2 +
            (279071 / 39055 : ℝ) *
              (v₃ + (16936 / 21467) * v₂ - (21316 / 279071) * v₄) ^ 2 +
            (7668557 / 361998021 : ℝ) * (v₂ - (172338911 / 7668557) * v₄) ^ 2 +
            (328640003 / 1119609322 : ℝ) * v₄ ^ 2 := by ring
    have hnonneg :
        0 ≤ (973 / 73 : ℝ) * (v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 + v₄ ^ 2) -
          ((2 * v₀ - v₁ - v₃ - v₄) ^ 2 + (-v₀ - v₂ + v₃ - v₄) ^ 2 + (v₁ - v₂) ^ 2 +
            (v₁ - v₂ + v₃) ^ 2 + (v₀ + 2 * v₁ + 2 * v₂ - v₃) ^ 2) := by
      rw [hsos]; positivity
    have hcoeff : (973 / 73 : ℝ) ≤ (3651 / 1000 : ℝ) ^ 2 := by norm_num
    have hsum_nonneg : 0 ≤ v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 + v₄ ^ 2 := by positivity
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- For every real `a` with `|a| < 1278 / 10000`, `exampleTwoFourMatrix a` is diagonally stable
with explicit certificate `![1 / 3, 1, 1, 1 / 3, 1 / 2]`. -/
theorem isDiagonallyStableWith_exampleTwoFourMatrix {a : ℝ} (ha : |a| < 1278 / 10000) :
    (exampleTwoFourMatrix a).IsDiagonallyStableWith ![1 / 3, 1, 1, 1 / 3, 1 / 2] := by
  let δ : Fin 5 → ℝ := ![5, 4, 3, 4, 5]
  let x : Fin 5 → ℝ := ![-3, 1, -1, -3, 2]
  let y : Fin 5 → ℝ := ![1, 1, 1, 1, 1]
  have hδ : ∀ i, 0 < δ i := fun i ↦ by fin_cases i <;> norm_num [δ]
  have hx : ∀ i, x i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [x]
  have hy : ∀ i, 0 < y i := fun i ↦ by fin_cases i <;> norm_num [y]
  have hsum : (∑ i : Fin 5, (δ i)⁻¹ * max (x i * y i) 0) = 13 / 20 := by
    rw [Fin.sum_univ_five]; norm_num [δ, x, y]
  have hd_eq : (fun i : Fin 5 ↦ y i / |x i|) = ![1 / 3, 1, 1, 1 / 3, 1 / 2] := by
    ext i; fin_cases i <;> norm_num [x, y]
  have hmin :
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 5 ↦ (y i / |x i|) * δ i) = 4 / 3 := by
    apply le_antisymm
    · exact (Finset.inf'_le (fun i : Fin 5 ↦ (y i / |x i|) * δ i) (Finset.mem_univ 3)).trans_eq
        (by norm_num [δ, x, y])
    · rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> norm_num [δ, x, y]
  have hmax : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 ↦ y i / |x i|) = 1 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _; fin_cases i <;> norm_num [x, y]
    · exact (by norm_num [x, y] : (1 : ℝ) ≤ y 1 / |x 1|).trans
        (Finset.le_sup' (fun i : Fin 5 ↦ y i / |x i|) (Finset.mem_univ 1))
  have hnorm :
      ‖a • exampleTwoFourPerturb‖ <
        (1 - ∑ i : Fin 5, (δ i)⁻¹ * max (x i * y i) 0) *
          (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 5 ↦ (y i / |x i|) * δ i) /
            Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i / |x i|)) := by
    rw [hsum, hmin, hmax]
    calc
      ‖a • exampleTwoFourPerturb‖ ≤ ‖a‖ * ‖exampleTwoFourPerturb‖ := norm_smul_le a _
      _ = |a| * ‖exampleTwoFourPerturb‖ := by rw [Real.norm_eq_abs]
      _ ≤ |a| * (3651 / 1000) :=
        mul_le_mul_of_nonneg_left l2_opNorm_exampleTwoFourPerturb_le (abs_nonneg a)
      _ < (1278 / 10000) * (3651 / 1000) := mul_lt_mul_of_pos_right ha (by norm_num)
      _ < (1 - 13 / 20) * (4 / 3 / 1) := by norm_num
  have hres := isDiagonallyStableWith_neg_diagonal_add_vecMulVec_add δ x y hδ hx hy
    (by rw [hsum]; norm_num) (a • exampleTwoFourPerturb) hnorm
  simpa only [exampleTwoFourMatrix_def, hd_eq] using hres

end ExampleTwoFour

/-! ### 3. SVD Dominant-Mode Diagonal Stability Criterion and Irreducible Gram Matrices -/

section DominantSVD

private lemma norm_toLp_mulVec_of_mem_orthogonalGroup {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ) (v : Fin N → ℝ) :
    ‖WithLp.toLp 2 (Q *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  have hQgram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hQ
  have hsq : ‖WithLp.toLp 2 (Q *ᵥ v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [euclideanSpace_norm_sq_eq_dotProduct, euclideanSpace_norm_sq_eq_dotProduct,
      dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQgram, one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Eckart–Young rank-one remainder norm**: for an `N × N` real matrix `S` (`2 ≤ N`) with full
ordered SVD `D`, subtracting the dominant rank-one mode `σ₁ • vecMulVec u₁ v₁` leaves a remainder
whose Euclidean operator norm equals the second singular value `σ₂`. -/
theorem isFullSVD_l2_opNorm_sub_dominant_rankOne {N : ℕ} (hN : 2 ≤ N)
    {D : FullSVD N N} {S : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsFullSVD S) :
    ‖S - D.s ⟨0, by omega⟩ •
        vecMulVec (fun i ↦ D.U i ⟨0, by omega⟩) (fun j ↦ D.V j ⟨0, by omega⟩)‖ =
      D.s ⟨1, by omega⟩ := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let k0 : Fin (min N N) := ⟨0, by omega⟩
  let k1 : Fin (min N N) := ⟨1, by omega⟩
  let u₁ : Fin N → ℝ := fun i ↦ D.U i i0
  let v₁ : Fin N → ℝ := fun j ↦ D.V j i0
  let E : Matrix (Fin N) (Fin N) ℝ := S - D.s k0 • vecMulVec u₁ v₁
  let w : Fin N → ℝ := fun k ↦ if k.1 = 0 then 0 else D.s ⟨k.1, by omega⟩
  have hE_eq : E = D.U * diagonal w * D.Vᵀ := by
    have hS : S = D.U * D.sigmaMatrix * D.Vᵀ := hD.2.2.2.2
    have hdiag : D.sigmaMatrix - diagonal (Pi.single i0 (D.s k0)) = diagonal w := by
      ext a b
      by_cases hab : a = b
      · subst hab
        by_cases ha0 : a.1 = 0
        · have ha_eq : a = i0 := Fin.ext ha0; subst ha_eq
          simp [FullSVD.sigmaMatrix_apply, w, i0, k0]
        · have ha_ne : a ≠ i0 := fun h ↦ ha0 (congrArg Fin.val h)
          simp [FullSVD.sigmaMatrix_apply, w, ha0, Pi.single_eq_of_ne ha_ne]
      · have hval : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
        simp [FullSVD.sigmaMatrix_apply, hab, hval]
    have hrank1 : D.s k0 • vecMulVec u₁ v₁ = D.U * diagonal (Pi.single i0 (D.s k0)) * D.Vᵀ := by
      ext a b
      change D.s k0 * vecMulVec u₁ v₁ a b = (D.U * diagonal (Pi.single i0 (D.s k0)) * D.Vᵀ) a b
      rw [Matrix.mul_apply]
      symm
      rw [Finset.sum_eq_single i0]
      · rw [Matrix.mul_diagonal, Pi.single_eq_same, transpose_apply, vecMulVec_apply]
        dsimp only [u₁, v₁]
        ring
      · intro k _ hk
        rw [Matrix.mul_diagonal, Pi.single_eq_of_ne hk, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i0) h
    dsimp only [E]
    rw [hS, hrank1, ← Matrix.sub_mul, ← Matrix.mul_sub, hdiag]
  have hV_orth_T : D.Vᵀ ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff', Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp hD.2.1
  have hσ₂_nonneg : 0 ≤ D.s k1 := hD.2.2.1 k1
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hσ₂_nonneg fun x ↦ ?_
    have hact :
        ‖((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E) x‖ =
          ‖WithLp.toLp 2 (E *ᵥ x.ofLp)‖ := by
      change ‖WithLp.toLp 2 (E *ᵥ x.ofLp)‖ = ‖WithLp.toLp 2 (E *ᵥ x.ofLp)‖
      rfl
    have hvec : E *ᵥ x.ofLp = D.U *ᵥ (diagonal w *ᵥ (D.Vᵀ *ᵥ x.ofLp)) := by
      rw [hE_eq, mulVec_mulVec, mulVec_mulVec]
    rw [hact, hvec, norm_toLp_mulVec_of_mem_orthogonalGroup hD.1]
    have hsq : ‖WithLp.toLp 2 (diagonal w *ᵥ (D.Vᵀ *ᵥ x.ofLp))‖ ^ 2 ≤ (D.s k1 * ‖x‖) ^ 2 := by
      have hy_norm : ‖WithLp.toLp 2 (D.Vᵀ *ᵥ x.ofLp)‖ = ‖x‖ := by
        simpa only [WithLp.toLp_ofLp] using
          norm_toLp_mulVec_of_mem_orthogonalGroup hV_orth_T x.ofLp
      rw [mul_pow, ← hy_norm, euclideanSpace_norm_sq_eq_dotProduct,
        euclideanSpace_norm_sq_eq_dotProduct]
      simp only [mulVec_diagonal, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hw_le : 0 ≤ w k ∧ w k ≤ D.s k1 := by
        dsimp only [w]
        split_ifs with hk0
        · exact ⟨le_rfl, hσ₂_nonneg⟩
        · exact ⟨hD.2.2.1 _, hD.2.2.2.1 (by change 1 ≤ k.1; omega)⟩
      have hsq_le : w k ^ 2 ≤ D.s k1 ^ 2 := pow_le_pow_left₀ hw_le.1 hw_le.2 2
      have hv2 : 0 ≤ (D.Vᵀ *ᵥ x.ofLp) k * (D.Vᵀ *ᵥ x.ofLp) k := mul_self_nonneg _
      calc
        w k * (D.Vᵀ *ᵥ x.ofLp) k * (w k * (D.Vᵀ *ᵥ x.ofLp) k)
            = w k ^ 2 * ((D.Vᵀ *ᵥ x.ofLp) k * (D.Vᵀ *ᵥ x.ofLp) k) := by ring
        _ ≤ D.s k1 ^ 2 * ((D.Vᵀ *ᵥ x.ofLp) k * (D.Vᵀ *ᵥ x.ofLp) k) :=
          mul_le_mul_of_nonneg_right hsq_le hv2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hσ₂_nonneg (norm_nonneg _))).mp hsq
  · let u₂ : Fin N → ℝ := fun i ↦ D.U i i1
    let v₂ : Fin N → ℝ := fun j ↦ D.V j i1
    have hthin := hD.toOrderedThinSVD.1
    have hu₂_eq : u₂ = fun i ↦ D.toThin.U i k1 := rfl
    have hv₂_eq : v₂ = fun j ↦ D.toThin.V j k1 := rfl
    have hv₁_eq : v₁ = fun j ↦ D.toThin.V j k0 := rfl
    have hu₂_norm : ‖WithLp.toLp 2 u₂‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
        rw [euclideanSpace_norm_sq_eq_dotProduct, one_pow, hu₂_eq]
        simpa only [↓reduceIte] using hthin.dotProduct_col_U k1 k1)
    have hv₂_norm : ‖WithLp.toLp 2 v₂‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
        rw [euclideanSpace_norm_sq_eq_dotProduct, one_pow, hv₂_eq]
        simpa only [↓reduceIte] using hthin.dotProduct_col_V k1 k1)
    have hv₁₂ : v₁ ⬝ᵥ v₂ = 0 := by
      have hne : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; norm_num [k0, k1] at this
      rw [hv₁_eq, hv₂_eq, hthin.dotProduct_col_V k0 k1]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    have hEv₂ : E *ᵥ v₂ = D.s k1 • u₂ := by
      have hSv₂ : S *ᵥ v₂ = D.s k1 • u₂ := by
        rw [hv₂_eq, hu₂_eq]
        exact hthin.mulVec_col_V k1
      dsimp only [E]
      rw [sub_mulVec, hSv₂, smul_mulVec, vecMulVec_mulVec, hv₁₂]
      simp [zero_smul]
    have hmul := E.l2_opNorm_mulVec (WithLp.toLp 2 v₂)
    rw [WithLp.ofLp_toLp, hEv₂, hv₂_norm, mul_one] at hmul
    have hnorm_lhs : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (D.s k1 • u₂)‖ = D.s k1 := by
      have hsmul : (EuclideanSpace.equiv (Fin N) ℝ).symm (D.s k1 • u₂) =
          D.s k1 • WithLp.toLp 2 u₂ := rfl
      rw [hsmul, norm_smul, hu₂_norm, mul_one, Real.norm_of_nonneg hσ₂_nonneg]
    rwa [hnorm_lhs] at hmul

/-- **SVD dominant-mode diagonal stability criterion (explicit weight form)**: for an `N × N`
matrix `S` (`2 ≤ N`) with full ordered SVD `D`, positive diagonal `δ`, nonzero dominant left
singular vector `u₁`, and strictly positive dominant right singular vector `v₁`, if the second
singular value satisfies `σ₂ < ρ * (1 - σ₁ * ∑ i, (δ i)⁻¹ * max (u₁ i * v₁ i) 0)` where
`ρ = (min_i δ i * (v₁ i / |u₁ i|)) / (max_i (v₁ i / |u₁ i|))`, then `-diagonal δ + S` is
diagonally stable with weight `d i = v₁ i / |u₁ i|`. -/
theorem isFullSVD_isDiagonallyStableWith_neg_diagonal_add {N : ℕ} (hN : 2 ≤ N)
    {D : FullSVD N N} {S : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsFullSVD S)
    (δ : Fin N → ℝ) (hδ : ∀ i, 0 < δ i)
    (hu₁ : ∀ i, D.U i ⟨0, by omega⟩ ≠ 0) (hv₁ : ∀ i, 0 < D.V i ⟨0, by omega⟩)
    (hcond :
      let u₁ : Fin N → ℝ := fun i ↦ D.U i ⟨0, by omega⟩
      let v₁ : Fin N → ℝ := fun j ↦ D.V j ⟨0, by omega⟩
      let d : Fin N → ℝ := fun i ↦ v₁ i / |u₁ i|
      D.s ⟨1, by omega⟩ <
        (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ δ i * d i) /
          Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ d) *
          (1 - D.s ⟨0, by omega⟩ * ∑ i, (δ i)⁻¹ * max (u₁ i * v₁ i) 0)) :
    (-diagonal δ + S).IsDiagonallyStableWith
      (fun i ↦ D.V i ⟨0, by omega⟩ / |D.U i ⟨0, by omega⟩|) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let u₁ : Fin N → ℝ := fun i ↦ D.U i ⟨0, by omega⟩
  let v₁ : Fin N → ℝ := fun j ↦ D.V j ⟨0, by omega⟩
  let d : Fin N → ℝ := fun i ↦ v₁ i / |u₁ i|
  let σ₁ : ℝ := D.s ⟨0, by omega⟩
  let σ₂ : ℝ := D.s ⟨1, by omega⟩
  have hd_pos : ∀ i, 0 < d i := fun i ↦ div_pos (hv₁ i) (abs_pos.mpr (hu₁ i))
  have hσ₁_nonneg : 0 ≤ σ₁ := hD.2.2.1 ⟨0, by omega⟩
  have hσ₂_nonneg : 0 ≤ σ₂ := hD.2.2.1 ⟨1, by omega⟩
  by_cases hσ₁_zero : σ₁ = 0
  · have hσ₂_zero : σ₂ = 0 :=
      le_antisymm ((hD.2.2.2.1 (by change (0 : ℕ) ≤ 1; omega)).trans_eq hσ₁_zero) hσ₂_nonneg
    have hE_norm : ‖S‖ = 0 := by
      have h := isFullSVD_l2_opNorm_sub_dominant_rankOne hN hD
      simpa only [σ₁, σ₂, hσ₁_zero, zero_smul, sub_zero, hσ₂_zero] using h
    have hneg_diag : (-diagonal δ : Matrix (Fin N) (Fin N) ℝ) = diagonal (-δ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [norm_eq_zero.mp hE_norm, add_zero, hneg_diag]
    exact (isDiagonallyStableWith_diagonal_iff (-δ) d).mpr ⟨hd_pos, fun i ↦ neg_lt_zero.mpr (hδ i)⟩
  · have hσ₁_pos : 0 < σ₁ := lt_of_le_of_ne hσ₁_nonneg (Ne.symm hσ₁_zero)
    let x : Fin N → ℝ := σ₁ • u₁
    let E : Matrix (Fin N) (Fin N) ℝ := S - σ₁ • vecMulVec u₁ v₁
    have hx_ne : ∀ i, x i ≠ 0 := fun i ↦ mul_ne_zero hσ₁_pos.ne' (hu₁ i)
    have hdx : (fun i ↦ v₁ i / |x i|) = fun i ↦ σ₁⁻¹ * d i := funext fun i ↦ by
      dsimp only [x, d, Pi.smul_apply, smul_eq_mul]
      rw [abs_mul, abs_of_pos hσ₁_pos]; field_simp [hσ₁_pos.ne', (abs_pos.mpr (hu₁ i)).ne']
    have hsum_eq : ∑ i, (δ i)⁻¹ * max (x i * v₁ i) 0 =
        σ₁ * ∑ i, (δ i)⁻¹ * max (u₁ i * v₁ i) 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [x, Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [mul_assoc, ← mul_zero σ₁, ← mul_max_of_nonneg (u₁ i * v₁ i) 0 hσ₁_pos.le]
      ring
    have hm_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ δ i * d i) :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ mul_pos (hδ i) (hd_pos i)
    have hM_pos : 0 < Finset.univ.sup' Finset.univ_nonempty d :=
      lt_of_lt_of_le (hd_pos ⟨0, by omega⟩) (Finset.le_sup' d (Finset.mem_univ _))
    have hinf_scale :
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (v₁ i / |x i|) * δ i) =
          σ₁⁻¹ * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ δ i * d i) := by
      have hfun : (fun i ↦ (v₁ i / |x i|) * δ i) = fun i ↦ σ₁⁻¹ * (δ i * d i) :=
        funext fun i ↦ by
          have hi : v₁ i / |x i| = σ₁⁻¹ * d i := congrFun hdx i
          rw [show v₁ i / |x i| = σ₁⁻¹ * d i from hi]
          ring
      rw [hfun]
      apply le_antisymm
      · have h3 : σ₁ * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ σ₁⁻¹ * (δ i * d i)) ≤
            Finset.univ.inf' Finset.univ_nonempty (fun i ↦ δ i * d i) := by
          rw [Finset.le_inf'_iff]; intro i _
          calc
            σ₁ * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ σ₁⁻¹ * (δ j * d j))
                ≤ σ₁ * (σ₁⁻¹ * (δ i * d i)) := mul_le_mul_of_nonneg_left
                  (Finset.inf'_le (fun j ↦ σ₁⁻¹ * (δ j * d j)) (Finset.mem_univ i)) hσ₁_pos.le
            _ = δ i * d i := mul_inv_cancel_left₀ hσ₁_pos.ne' _
        calc
          Finset.univ.inf' Finset.univ_nonempty (fun i ↦ σ₁⁻¹ * (δ i * d i))
              = σ₁⁻¹ *
                  (σ₁ * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ σ₁⁻¹ * (δ i * d i))) :=
            (inv_mul_cancel_left₀ hσ₁_pos.ne' _).symm
          _ ≤ σ₁⁻¹ * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ δ i * d i) :=
            mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hσ₁_pos).le
      · rw [Finset.le_inf'_iff]; intro i _
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le (fun j ↦ δ j * d j) (Finset.mem_univ i))
          (inv_pos.mpr hσ₁_pos).le
    have hsup_scale :
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v₁ i / |x i|) =
          σ₁⁻¹ * Finset.univ.sup' Finset.univ_nonempty d := by
      rw [hdx]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro i _
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' d (Finset.mem_univ i))
          (inv_pos.mpr hσ₁_pos).le
      · have h3 : Finset.univ.sup' Finset.univ_nonempty d ≤
            σ₁ * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ σ₁⁻¹ * d j) := by
          rw [Finset.sup'_le_iff]; intro i _
          calc
            d i = σ₁ * (σ₁⁻¹ * d i) := by field_simp [hσ₁_pos.ne']
            _ ≤ σ₁ * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ σ₁⁻¹ * d j) :=
              mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun j ↦ σ₁⁻¹ * d j) (Finset.mem_univ i)) hσ₁_pos.le
        calc
          σ₁⁻¹ * Finset.univ.sup' Finset.univ_nonempty d
              ≤ σ₁⁻¹ * (σ₁ * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ σ₁⁻¹ * d j)) :=
            mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hσ₁_pos).le
          _ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ σ₁⁻¹ * d j) :=
            inv_mul_cancel_left₀ hσ₁_pos.ne' _
    have hratio :
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (v₁ i / |x i|) * δ i) /
            Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v₁ i / |x i|) =
          Finset.univ.inf' Finset.univ_nonempty (fun i ↦ δ i * d i) /
            Finset.univ.sup' Finset.univ_nonempty d := by
      rw [hinf_scale, hsup_scale, mul_div_mul_left _ _ (inv_ne_zero hσ₁_pos.ne')]
    have hμ_pos : 0 < 1 - σ₁ * ∑ i, (δ i)⁻¹ * max (u₁ i * v₁ i) 0 :=
      (mul_pos_iff_of_pos_left (div_pos hm_pos hM_pos)).mp (lt_of_le_of_lt hσ₂_nonneg hcond)
    have hcond_x : (∑ i, (δ i)⁻¹ * max (x i * v₁ i) 0) < 1 := by rw [hsum_eq]; linarith
    have hE_lt :
        ‖E‖ <
          (1 - ∑ i, (δ i)⁻¹ * max (x i * v₁ i) 0) *
            (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (v₁ i / |x i|) * δ i) /
              Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v₁ i / |x i|)) := by
      rw [isFullSVD_l2_opNorm_sub_dominant_rankOne hN hD, hsum_eq, hratio, mul_comm]; exact hcond
    have hS_decomp : vecMulVec x v₁ + E = S := by
      dsimp only [x, E]; rw [smul_vecMulVec, add_sub_cancel]
    have hres := (isDiagonallyStableWith_neg_diagonal_add_vecMulVec_add δ x v₁ hδ hx_ne hv₁
      hcond_x E hE_lt).smul hσ₁_pos
    have hw_eq : (fun i ↦ σ₁ * (v₁ i / |x i|)) = d := by
      funext i
      rw [congrFun hdx i]
      exact mul_inv_cancel_left₀ hσ₁_pos.ne' (d i)
    rwa [hS_decomp, hw_eq] at hres

/-- **SVD dominant-mode diagonal stability criterion**: under the hypotheses of
`isFullSVD_isDiagonallyStableWith_neg_diagonal_add`, `-diagonal δ + S` is diagonally stable. -/
theorem isFullSVD_isDiagonallyStable_neg_diagonal_add {N : ℕ} (hN : 2 ≤ N)
    {D : FullSVD N N} {S : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsFullSVD S)
    (δ : Fin N → ℝ) (hδ : ∀ i, 0 < δ i)
    (hu₁ : ∀ i, D.U i ⟨0, by omega⟩ ≠ 0) (hv₁ : ∀ i, 0 < D.V i ⟨0, by omega⟩)
    (hcond :
      let u₁ : Fin N → ℝ := fun i ↦ D.U i ⟨0, by omega⟩
      let v₁ : Fin N → ℝ := fun j ↦ D.V j ⟨0, by omega⟩
      let d : Fin N → ℝ := fun i ↦ v₁ i / |u₁ i|
      D.s ⟨1, by omega⟩ <
        (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ δ i * d i) /
          Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ d) *
          (1 - D.s ⟨0, by omega⟩ * ∑ i, (δ i)⁻¹ * max (u₁ i * v₁ i) 0)) :
    (-diagonal δ + S).IsDiagonallyStable :=
  (isFullSVD_isDiagonallyStableWith_neg_diagonal_add hN hD δ hδ hu₁ hv₁ hcond).isDiagonallyStable

/-- **Perron–Frobenius dominant singular mode**: if `Sᵀ * S` is an irreducible nonnegative
`N × N` matrix (`2 ≤ N`), then every full ordered SVD `D` of `S` has strictly dominant largest
singular value `D.s 1 < D.s 0`, and its dominant right singular vector `col D.V 0` has entries of
strict uniform sign (all strictly positive or all strictly negative). -/
theorem isFullSVD_dominant_singularValue_strict_of_isIrreducible {N : ℕ} (hN : 2 ≤ N)
    {D : FullSVD N N} {S : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsFullSVD S)
    (hIrr : (Sᵀ * S).IsIrreducible) :
    D.s ⟨1, by omega⟩ < D.s ⟨0, by omega⟩ ∧
      ((∀ i, 0 < D.V i ⟨0, by omega⟩) ∨ ∀ i, D.V i ⟨0, by omega⟩ < 0) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let k0 : Fin (min N N) := ⟨0, by omega⟩
  let k1 : Fin (min N N) := ⟨1, by omega⟩
  let v₀ : Fin N → ℝ := fun j ↦ D.V j ⟨0, by omega⟩
  let v₁ : Fin N → ℝ := fun j ↦ D.V j ⟨1, by omega⟩
  have hthin := hD.toOrderedThinSVD
  obtain ⟨r, hr, w, hw, hGw⟩ := hIrr.exists_mulVec_eq_smul
  have hw_dot_pos : 0 < w ⬝ᵥ w :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (hw i)) Finset.univ_nonempty
  have hv₀_eig : (Sᵀ * S) *ᵥ v₀ = (D.s k0 ^ 2) • v₀ := hthin.1.transpose_mul_self_mulVec_col_V k0
  have hv₁_eig : (Sᵀ * S) *ᵥ v₁ = (D.s k1 ^ 2) • v₁ := hthin.1.transpose_mul_self_mulVec_col_V k1
  have hv₀_norm : v₀ ⬝ᵥ v₀ = 1 := hthin.1.dotProduct_col_V k0 k0
  have hv₁_norm : v₁ ⬝ᵥ v₁ = 1 := hthin.1.dotProduct_col_V k1 k1
  have hv₀₁_orth : v₀ ⬝ᵥ v₁ = 0 := by
    have hne : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; norm_num [k0, k1] at this
    rw [show v₀ = fun j ↦ D.toThin.V j k0 from rfl, show v₁ = fun j ↦ D.toThin.V j k1 from rfl,
      hthin.1.dotProduct_col_V k0 k1]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  have hσ₁_sq_le : D.s k0 ^ 2 ≤ r := by
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simp [h] at hv₀_norm
    have hv₀C_ne : (fun j ↦ (v₀ j : ℂ)) ≠ 0 := fun h ↦
      hv₀_ne (funext fun j ↦ Complex.ofReal_eq_zero.mp (congrFun h j))
    have hv₀C_eig :
        (Sᵀ * S).map (↑) *ᵥ (fun j ↦ (v₀ j : ℂ)) =
          ((D.s k0 ^ 2 : ℝ) : ℂ) • (fun j ↦ (v₀ j : ℂ)) := by
      ext i
      simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hv₀_eig i)
    have hle := Matrix.norm_le_of_mulVec_le_smul hIrr.nonneg hw hGw.le hv₀C_ne hv₀C_eig
    rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hle
  have hr_le_σ₁_sq : r ≤ D.s k0 ^ 2 := by
    have hnorm : D.s k0 = ‖S‖ := by
      rw [Matrix.l2_opNorm_def]
      exact hthin.singularValues_zero_eq_l2_opNorm (by omega)
    have hray : r * (w ⬝ᵥ w) = ‖WithLp.toLp 2 (S *ᵥ w)‖ ^ 2 := by
      rw [euclideanSpace_norm_sq_eq_dotProduct, dotProduct_mulVec, ← mulVec_transpose,
        mulVec_mulVec, hGw]
      change r * (w ⬝ᵥ w) = (r • w) ⬝ᵥ w
      rw [smul_dotProduct, smul_eq_mul]
    have hSw : ‖WithLp.toLp 2 (S *ᵥ w)‖ ^ 2 ≤ (D.s k0) ^ 2 * (w ⬝ᵥ w) := by
      have h1 : ‖WithLp.toLp 2 (S *ᵥ w)‖ ≤ D.s k0 * ‖WithLp.toLp 2 w‖ := by
        rw [hnorm]
        exact S.l2_opNorm_mulVec (WithLp.toLp 2 w)
      calc
        ‖WithLp.toLp 2 (S *ᵥ w)‖ ^ 2 ≤ (D.s k0 * ‖WithLp.toLp 2 w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = D.s k0 ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2 := mul_pow _ _ 2
        _ = D.s k0 ^ 2 * (w ⬝ᵥ w) := by rw [euclideanSpace_norm_sq_eq_dotProduct]
    exact le_of_mul_le_mul_right (hray ▸ hSw) hw_dot_pos
  have hσ₁_sq_eq : D.s k0 ^ 2 = r := le_antisymm hσ₁_sq_le hr_le_σ₁_sq
  obtain ⟨c₀, hc₀⟩ :=
    hIrr.exists_eq_smul_of_mulVec_eq_smul hw hGw (by rwa [hσ₁_sq_eq] at hv₀_eig)
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by rw [h0, zero_smul] at hc₀; simp [hc₀] at hv₀_norm
  refine ⟨?_, ?_⟩
  · have hle : D.s k1 ≤ D.s k0 := hD.2.2.2.1 (by change (0 : ℕ) ≤ 1; omega)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hv₁_r : (Sᵀ * S) *ᵥ v₁ = r • v₁ := by rwa [heq, hσ₁_sq_eq] at hv₁_eig
    obtain ⟨c₁, hc₁⟩ := hIrr.exists_eq_smul_of_mulVec_eq_smul hw hGw hv₁_r
    have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_smul] at hc₁; simp [hc₁] at hv₁_norm
    rw [hc₀, hc₁, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hv₀₁_orth
    exact mul_ne_zero hc₀_ne (mul_ne_zero hc₁_ne hw_dot_pos.ne') hv₀₁_orth
  · rcases lt_or_gt_of_ne hc₀_ne with hc₀_neg | hc₀_pos
    · right
      exact fun i ↦ by rw [show D.V i ⟨0, by omega⟩ = c₀ * w i from congrFun hc₀ i]
                       exact mul_neg_of_neg_of_pos hc₀_neg (hw i)
    · left
      exact fun i ↦ by rw [show D.V i ⟨0, by omega⟩ = c₀ * w i from congrFun hc₀ i]
                       exact mul_pos hc₀_pos (hw i)

/-- **Existence of a full SVD with strictly dominant singular value and strictly positive dominant
right singular vector**: if `(Sᵀ * S).IsIrreducible` (`2 ≤ N`), then `S` admits a full ordered SVD
`D` with `D.s 1 < D.s 0` and `∀ i, 0 < D.V i 0`. -/
theorem exists_isFullSVD_dominant_pos_right_of_isIrreducible {N : ℕ} (hN : 2 ≤ N)
    {S : Matrix (Fin N) (Fin N) ℝ} (hIrr : (Sᵀ * S).IsIrreducible) :
    ∃ D : FullSVD N N,
      D.IsFullSVD S ∧ D.s ⟨1, by omega⟩ < D.s ⟨0, by omega⟩ ∧
        ∀ i, 0 < D.V i ⟨0, by omega⟩ := by
  obtain ⟨D, hD⟩ := exists_fullSVD S
  obtain ⟨hstrict, hpos | hneg⟩ :=
    isFullSVD_dominant_singularValue_strict_of_isIrreducible hN hD hIrr
  · exact ⟨D, hD, hstrict, hpos⟩
  · let sgn : Fin N → ℝ := fun j ↦ if j.1 = 0 then -1 else 1
    let J : Matrix (Fin N) (Fin N) ℝ := diagonal sgn
    have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      dsimp only [J]
      rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext j; dsimp only [sgn]; split_ifs <;> norm_num
    let D' : FullSVD N N := ⟨D.U * J, D.s, D.V * J⟩
    have hD'_eval : D'.eval = D.eval := by
      have hcomm : J * D.sigmaMatrix * Jᵀ = D.sigmaMatrix := by
        ext i j
        dsimp only [J]
        rw [diagonal_transpose, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
        simp only [FullSVD.sigmaMatrix_apply]
        split_ifs with hij
        · have heq : i = j := Fin.ext hij; subst heq; dsimp only [sgn]; split_ifs <;> ring
        · ring
      rw [FullSVD.eval_def, FullSVD.eval_def]
      dsimp only [D']
      rw [transpose_mul]
      calc
        D.U * J * D.sigmaMatrix * (Jᵀ * D.Vᵀ)
            = D.U * (J * D.sigmaMatrix * Jᵀ) * D.Vᵀ := by simp only [Matrix.mul_assoc]
        _ = D.U * D.sigmaMatrix * D.Vᵀ := by rw [hcomm]
    have hD' : D'.IsFullSVD S :=
      ⟨Submonoid.mul_mem _ hD.1 hJ_orth, Submonoid.mul_mem _ hD.2.1 hJ_orth,
        hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.trans hD'_eval.symm⟩
    refine ⟨D', hD', hstrict, fun i ↦ ?_⟩
    dsimp only [D', J]
    rw [Matrix.mul_diagonal]
    simp only [sgn, ↓reduceIte, mul_neg, mul_one, neg_pos]
    exact hneg i

/-- **Existence of a full SVD with strictly dominant singular value and strictly positive dominant
left singular vector**: if `(S * Sᵀ).IsIrreducible` (`2 ≤ N`), then `S` admits a full ordered SVD
`D` with `D.s 1 < D.s 0` and `∀ i, 0 < D.U i 0`. -/
theorem exists_isFullSVD_dominant_pos_left_of_isIrreducible {N : ℕ} (hN : 2 ≤ N)
    {S : Matrix (Fin N) (Fin N) ℝ} (hIrr : (S * Sᵀ).IsIrreducible) :
    ∃ D : FullSVD N N,
      D.IsFullSVD S ∧ D.s ⟨1, by omega⟩ < D.s ⟨0, by omega⟩ ∧
        ∀ i, 0 < D.U i ⟨0, by omega⟩ := by
  have hIrrT : (Sᵀᵀ * Sᵀ).IsIrreducible := by simpa only [transpose_transpose] using hIrr
  obtain ⟨D, hD, hstrict, hpos⟩ :=
    exists_isFullSVD_dominant_pos_right_of_isIrreducible hN hIrrT
  refine ⟨D.transpose, ?_, hstrict, hpos⟩
  simpa only [transpose_transpose] using hD.transpose

end DominantSVD

end Papers.arxiv_2105_09912
