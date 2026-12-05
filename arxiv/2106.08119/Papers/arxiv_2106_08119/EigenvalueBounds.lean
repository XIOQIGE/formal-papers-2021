module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, Mark Rudelson, "When a
   system of real quadratic equations has a solution", arXiv:2106.08119,
   https://arxiv.org/abs/2106.08119, DOI: https://doi.org/10.1016/j.aim.2022.108391. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08119.EigenvalueMoments

import PaperLib.Analysis.Matrix.NumericalRange
import PaperLib.Probability.Concentration.UniformSphereExt
import PaperLib.Probability.Distributions.UniformSphereMoments
import Mathlib.Analysis.Convex.Integral

/-!
# Uniform Spectral Bounds and Spherical Concentration of Matrix Combinations

This module proves the uniform operator-norm, Frobenius, and 4-Schatten estimates (``)
and the spherical measure concentration inequality (``) under standard Lean axioms
from Section 4 (``) of Alexander Barvinok and Mark Rudelson, *When a system of real
quadratic equations has a solution*, `arXiv:2106.08119v2`
(`main.tex`).

## Main declarations

- **Uniform spectral, Frobenius, and 4-Schatten bounds on `matrixCombo`**:
  `Papers.arxiv_2106_08119.opNorm_matrixCombo_le_sqrt`,
  `Papers.arxiv_2106_08119.opNorm_matrixCombo_le`,
  `Papers.arxiv_2106_08119.opNorm_matrixCombo_le_rpow_of_mem_sphere`,
  `Papers.arxiv_2106_08119.opNorm_matrixCombo_le_sqrt_of_mem_sphere`,
  `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.trace_matrixCombo_mul_self`,
  `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.trace_matrixCombo_mul_self_of_mem_sphere`,
  `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.schattenNorm_four_matrixCombo_le`,
  `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.trace_pow_four_matrixCombo_le`,
  `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.sum_eigenvalues_pow_four_matrixCombo_le`.
- **Spherical concentration of the 4-Schatten norm and `Fin 3` witness**:
  `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.integral_schattenNorm_four_matrixCombo_le`,
  `Papers.arxiv_2106_08119.exists_isFrobeniusOrthonormal_eigenvalue_bounds_fin_three`,
`Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.measureReal_schattenNorm_four_matrixCombo_ge_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.08119v2`, ``):
- ``, `` (L729–753): `opNorm_matrixCombo_le_sqrt` through
  `IsFrobeniusOrthonormal.sum_eigenvalues_pow_four_matrixCombo_le`.
- `` (L756–788):
  `IsFrobeniusOrthonormal.integral_schattenNorm_four_matrixCombo_le`,
  `IsFrobeniusOrthonormal.measureReal_schattenNorm_four_matrixCombo_ge_le`,
  `exists_isFrobeniusOrthonormal_eigenvalue_bounds_fin_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08119

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal

/-! ### 1. Uniform spectral, Frobenius, and 4-Schatten bounds on `matrixCombo` -/

section UniformBounds

private lemma norm_toEuclideanLin_sq_eq_quadEval_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (v : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin v‖ ^ 2 = quadEval (M ^ 2) v := by
  rw [← quadEval_one, ← quadEval_conj_transpose, hM.eq, Matrix.mul_one, ← sq]

/-- For any family `A : Fin m → Matrix (Fin n) (Fin n) ℝ` of symmetric matrices (without assuming
orthonormality) and `x : EuclideanSpace ℝ (Fin m)`,
`‖matrixCombo A x‖ ≤ √‖∑ i, A i ^ 2‖ * ‖x‖`. -/
theorem opNorm_matrixCombo_le_sqrt {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) (x : EuclideanSpace ℝ (Fin m)) :
    ‖matrixCombo A x‖ ≤ Real.sqrt ‖∑ i : Fin m, A i ^ 2‖ * ‖x‖ := by
  have hH : (matrixCombo A x).IsHermitian := isHermitian_matrixCombo hA x
  rw [← hH.numericalRadius_eq_l2_opNorm, Matrix.numericalRadius_le_iff (by positivity)]
  rintro z hz
  rcases Matrix.mem_numericalRange_iff.mp hz with ⟨v, hv, rfl⟩
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ quadEval (A i) v
  have hinner_eq : ⟪v, (matrixCombo A x).toEuclideanLin v⟫_ℝ = ⟪x, u⟫_ℝ := by
    rw [real_inner_comm, ← quadEval_def, quadEval_matrixCombo, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [u, RCLike.inner_apply, conj_trivial, mul_comm]
  have hu_sq : ‖u‖ ^ 2 ≤ ‖∑ i : Fin m, A i ^ 2‖ := by
    have hsum_le : ‖u‖ ^ 2 ≤ quadEval (∑ i : Fin m, A i ^ 2) v := by
      rw [EuclideanSpace.norm_sq_eq, quadEval_sum_left]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [u, Real.norm_eq_abs, sq_abs]
      have hcs : |quadEval (A i) v| ≤ ‖(A i).toEuclideanLin v‖ := by
        simpa only [quadEval_def, hv, mul_one] using
          abs_real_inner_le_norm ((A i).toEuclideanLin v) v
      calc quadEval (A i) v ^ 2
        _ = |quadEval (A i) v| ^ 2 := (sq_abs _).symm
        _ ≤ ‖(A i).toEuclideanLin v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = quadEval (A i ^ 2) v := norm_toEuclideanLin_sq_eq_quadEval_sq (hA i) v
    have hmem : ⟪v, (∑ i : Fin m, A i ^ 2).toEuclideanLin v⟫_ℝ ∈
        (∑ i : Fin m, A i ^ 2).numericalRange :=
      Matrix.mem_numericalRange_iff.mpr ⟨v, hv, rfl⟩
    have hnr := Matrix.norm_le_l2_opNorm_of_mem_numericalRange hmem
    rw [real_inner_comm, ← quadEval_def, Real.norm_eq_abs] at hnr
    exact hsum_le.trans ((le_abs_self _).trans hnr)
  have hu_le : ‖u‖ ≤ Real.sqrt ‖∑ i : Fin m, A i ^ 2‖ := by
    rw [← Real.sqrt_sq (norm_nonneg u)]; exact Real.sqrt_le_sqrt hu_sq
  rw [hinner_eq, Real.norm_eq_abs]
  calc |⟪x, u⟫_ℝ|
    _ ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
    _ ≤ ‖x‖ * Real.sqrt ‖∑ i : Fin m, A i ^ 2‖ := mul_le_mul_of_nonneg_left hu_le (norm_nonneg x)
    _ = Real.sqrt ‖∑ i : Fin m, A i ^ 2‖ * ‖x‖ := mul_comm _ _

/-- Homogeneous operator-norm bound
`‖matrixCombo A x‖ ≤ ‖∑ i, A i ^ 2‖ ^ (1 / 2) * ‖x‖` for symmetric matrices `A i`. -/
theorem opNorm_matrixCombo_le {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) (x : EuclideanSpace ℝ (Fin m)) :
    ‖matrixCombo A x‖ ≤ ‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 2 : ℝ) * ‖x‖ := by
  rw [← Real.sqrt_eq_rpow]; exact opNorm_matrixCombo_le_sqrt hA x

/-- Uniform operator-norm bound `‖matrixCombo A w‖ ≤ ‖∑ i, A i ^ 2‖ ^ (1 / 2)` for symmetric
matrices `A i` and `w ∈ Metric.sphere 0 1`. -/
theorem opNorm_matrixCombo_le_rpow_of_mem_sphere {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ‖matrixCombo A w‖ ≤ ‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 2 : ℝ) := by
  simpa only [mem_sphere_zero_iff_norm.mp hw, mul_one] using opNorm_matrixCombo_le hA w

/-- Uniform operator-norm bound `‖matrixCombo A w‖ ≤ √‖∑ i, A i ^ 2‖` for symmetric matrices `A i`
and `w ∈ Metric.sphere 0 1`. -/
theorem opNorm_matrixCombo_le_sqrt_of_mem_sphere {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ‖matrixCombo A w‖ ≤ Real.sqrt ‖∑ i : Fin m, A i ^ 2‖ := by
  simpa only [mem_sphere_zero_iff_norm.mp hw, mul_one] using opNorm_matrixCombo_le_sqrt hA w

/-- Parseval Frobenius identity `(matrixCombo A x * matrixCombo A x).trace = ‖x‖ ^ 2` for a
Frobenius-orthonormal family `A`. -/
theorem IsFrobeniusOrthonormal.trace_matrixCombo_mul_self {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (x : EuclideanSpace ℝ (Fin m)) :
    (matrixCombo A x * matrixCombo A x).trace = ‖x‖ ^ 2 :=
  trace_sq_matrixCombo_of_isFrobeniusOrthonormal hA x

/-- Unit-sphere Frobenius identity `(matrixCombo A w * matrixCombo A w).trace = 1` for a
Frobenius-orthonormal family `A` and `w ∈ Metric.sphere 0 1`. -/
theorem IsFrobeniusOrthonormal.trace_matrixCombo_mul_self_of_mem_sphere {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    (matrixCombo A w * matrixCombo A w).trace = 1 :=
  trace_sq_matrixCombo_eq_one_of_mem_sphere hA hw

/-- Homogeneous `4`-Schatten bound
`Matrix.schattenNorm 4 (matrixCombo A x) ≤ ‖∑ i, A i ^ 2‖ ^ (1 / 4) * ‖x‖` for any
Frobenius-orthonormal family `A` and `x : EuclideanSpace ℝ (Fin m)`. -/
theorem IsFrobeniusOrthonormal.schattenNorm_four_matrixCombo_le {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (x : EuclideanSpace ℝ (Fin m)) :
    Matrix.schattenNorm 4 (matrixCombo A x) ≤ ‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 4 : ℝ) * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Matrix.schattenNorm_zero (by norm_num : (0 : ℝ) < 4)]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hop : ‖matrixCombo A x‖ ^ (1 / 2 : ℝ) ≤
        ‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 4 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
      calc ‖matrixCombo A x‖ ^ (1 / 2 : ℝ)
        _ ≤ (‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 2 : ℝ) * ‖x‖) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) (opNorm_matrixCombo_le hA.isSymm x) (by positivity)
        _ = (‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by positivity) hx_pos.le
        _ = ‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 4 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
    calc Matrix.schattenNorm 4 (matrixCombo A x)
      _ ≤ ‖matrixCombo A x‖ ^ (1 / 2 : ℝ) *
            (Real.sqrt (matrixCombo A x * matrixCombo A x).trace) ^ (1 / 2 : ℝ) :=
          schattenNorm_four_le_opNorm_rpow_mul_hs_rpow (isSymm_matrixCombo hA.isSymm x)
      _ = ‖matrixCombo A x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
          rw [hA.trace_matrixCombo_mul_self x, Real.sqrt_sq hx_pos.le]
      _ ≤ (‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 4 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ)) * ‖x‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hop (by positivity)
      _ = ‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 4 : ℝ) * ‖x‖ := by
          rw [mul_assoc, ← Real.rpow_add hx_pos]; norm_num

/-- Uniform fourth-power eigenvalue bound on the unit sphere: for `w ∈ Metric.sphere 0 1`,
`∑ j, eigenvalues(matrixCombo A w) j ^ 4 ≤ ‖∑ i, A i ^ 2‖`. -/
theorem IsFrobeniusOrthonormal.sum_eigenvalues_pow_four_matrixCombo_le {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ∑ j : Fin n,
        (isHermitian_iff_isSymm.mpr (isSymm_matrixCombo hA.isSymm w)).eigenvalues j ^ 4 ≤
      ‖∑ i : Fin m, A i ^ 2‖ := by
  calc ∑ j : Fin n,
        (isHermitian_iff_isSymm.mpr (isSymm_matrixCombo hA.isSymm w)).eigenvalues j ^ 4
    _ ≤ ‖matrixCombo A w‖ ^ 2 * (matrixCombo A w * matrixCombo A w).trace :=
        sum_eigenvalues_pow_four_le_sq_opNorm_mul_trace (isSymm_matrixCombo hA.isSymm w)
    _ = ‖matrixCombo A w‖ ^ 2 := by rw [hA.trace_matrixCombo_mul_self_of_mem_sphere hw, mul_one]
    _ ≤ (Real.sqrt ‖∑ i : Fin m, A i ^ 2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (opNorm_matrixCombo_le_sqrt_of_mem_sphere hA.isSymm hw) 2
    _ = ‖∑ i : Fin m, A i ^ 2‖ := Real.sq_sqrt (norm_nonneg _)

/-- Uniform fourth-power trace bound `(matrixCombo A w ^ 4).trace ≤ ‖∑ i, A i ^ 2‖` for any
Frobenius-orthonormal family `A` and `w ∈ Metric.sphere 0 1`. -/
theorem IsFrobeniusOrthonormal.trace_pow_four_matrixCombo_le {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    (matrixCombo A w ^ 4).trace ≤ ‖∑ i : Fin m, A i ^ 2‖ := by
  rw [trace_pow_eq_sum_eigenvalues_pow_of_isSymm (isSymm_matrixCombo hA.isSymm w) 4]
  exact hA.sum_eigenvalues_pow_four_matrixCombo_le hw

end UniformBounds

/-! ### 2. Spherical concentration of the 4-Schatten norm and `Fin 3` witness -/

section ConcentrationAndWitness

private lemma isEmpty_sphere_zero_fin_zero :
    IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  ⟨fun u ↦ by
    have hnorm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    rw [Subsingleton.elim u.1 0, norm_zero] at hnorm
    exact zero_ne_one hnorm⟩

private lemma integrable_sphere_of_continuous {m : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ} (hf : Continuous f) :
    Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))) := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma lipschitzWith_schattenNorm_four_matrixCombo {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) :
    LipschitzWith (Real.toNNReal (‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 4 : ℝ)))
      (fun x : EuclideanSpace ℝ (Fin m) ↦ Matrix.schattenNorm 4 (matrixCombo A x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  calc |Matrix.schattenNorm 4 (matrixCombo A x) - Matrix.schattenNorm 4 (matrixCombo A y)|
    _ ≤ Matrix.schattenNorm 4 (matrixCombo A x - matrixCombo A y) :=
        abs_schattenNorm_four_sub_le _ _
    _ = Matrix.schattenNorm 4 (matrixCombo A (x - y)) := by rw [matrixCombo_sub]
    _ ≤ ‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 4 : ℝ) * ‖x - y‖ :=
        hA.schattenNorm_four_matrixCombo_le (x - y)

/-- Spherical expectation bound for the `4`-Schatten norm: for any Frobenius-orthonormal family
`A : Fin m → Matrix (Fin n) (Fin n) ℝ`, the integral of `Matrix.schattenNorm 4 (matrixCombo A w.1)`
over the unit sphere is at most `(3 / (m + 2) * ‖∑ i, A i ^ 2‖) ^ (1 / 4)`. -/
theorem IsFrobeniusOrthonormal.integral_schattenNorm_four_matrixCombo_le {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) :
    ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        Matrix.schattenNorm 4 (matrixCombo A w.1)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) ≤
      (3 / ((m : ℝ) + 2) * ‖∑ i : Fin m, A i ^ 2‖) ^ (1 / 4 : ℝ) := by
  rcases eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := isEmpty_sphere_zero_fin_zero
    rw [MeasureTheory.integral_of_isEmpty]; positivity
  · let E := EuclideanSpace ℝ (Fin m)
    let μ := TauCeti.Probability.uniformSphereMeasure E
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [E] using hm)
    let f : Metric.sphere (0 : E) 1 → ℝ := fun w ↦ Matrix.schattenNorm 4 (matrixCombo A w.1)
    have hf_cont : Continuous f :=
      (lipschitzWith_schattenNorm_four_matrixCombo hA).continuous.comp continuous_subtype_val
    have hf_int : Integrable f μ := integrable_sphere_of_continuous hf_cont
    have hf4_int : Integrable ((fun t : ℝ ↦ t ^ 4) ∘ f) μ :=
      integrable_sphere_of_continuous ((continuous_pow 4).comp hf_cont)
    have hint_nn : 0 ≤ ∫ w, f w ∂μ :=
      integral_nonneg fun w ↦ Matrix.schattenNorm_nonneg 4 (matrixCombo A w.1)
    have hjensen : (∫ w, f w ∂μ) ^ 4 ≤ 3 / ((m : ℝ) + 2) * ‖∑ i : Fin m, A i ^ 2‖ := by
      have hconv := ConvexOn.map_integral_le (μ := μ) ((by decide : Even 4).convexOn_pow)
        (continuous_pow 4).continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ ↦ mem_univ _) hf_int hf4_int
      have hcomp : (fun w : Metric.sphere (0 : E) 1 ↦ f w ^ 4) =
          fun w ↦ (matrixCombo A w.1 ^ 4).trace := funext fun w ↦
        schattenNorm_four_pow_four_eq_trace_of_isSymm (isSymm_matrixCombo hA.isSymm w.1)
      rw [hcomp] at hconv
      exact hconv.trans hA.integral_trace_pow_four_matrixCombo_le
    calc ∫ w, f w ∂μ
      _ = ((∫ w, f w ∂μ) ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hint_nn]; norm_num
      _ ≤ (3 / ((m : ℝ) + 2) * ‖∑ i : Fin m, A i ^ 2‖) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hjensen (by positivity)

/-- Spherical concentration inequality for the `4`-Schatten norm of `matrixCombo A w.1`: for any
Frobenius-orthonormal family `A : Fin m → Matrix (Fin n) (Fin n) ℝ` and `0 ≤ δ`, the uniform
spherical measure of `{w | (3 / (m + 2) * ‖∑ i, A i ^ 2‖) ^ (1 / 4) + δ ≤ ‖A(w)‖_{S_4}}` is at
most `exp (-δ ^ 2 * (m - 1) / (2 * ‖∑ i, A i ^ 2‖ ^ (1 / 2)))`. -/
theorem IsFrobeniusOrthonormal.measureReal_schattenNorm_four_matrixCombo_ge_le {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 |
          (3 / ((m : ℝ) + 2) * ‖∑ i : Fin m, A i ^ 2‖) ^ (1 / 4 : ℝ) + δ ≤
            Matrix.schattenNorm 4 (matrixCombo A w.1)} ≤
      Real.exp (-δ ^ 2 * ((m : ℝ) - 1) / (2 * ‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 2 : ℝ))) := by
  rcases eq_zero_or_pos m with rfl | hm_pos
  · have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := isEmpty_sphere_zero_fin_zero
    simp only [Set.eq_empty_of_isEmpty, measureReal_empty]
    exact (Real.exp_pos _).le
  · rcases lt_or_ge m 2 with hm1 | hm2
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
      have hrhs : Real.exp (-δ ^ 2 * (((1 : ℕ) : ℝ) - 1) /
          (2 * ‖∑ i : Fin 1, A i ^ 2‖ ^ (1 / 2 : ℝ))) = 1 := by simp
      rw [hrhs]
      exact measureReal_le_one
    · let E := EuclideanSpace ℝ (Fin m)
      have hd : 2 ≤ Module.finrank ℝ E := by simpa [E] using hm2
      have hhomog : ∀ {r : ℝ}, 0 < r → ∀ x : E,
          Matrix.schattenNorm 4 (matrixCombo A (r • x)) =
            r * Matrix.schattenNorm 4 (matrixCombo A x) := fun hr x ↦ by
        rw [matrixCombo_smul, Matrix.schattenNorm_smul (by norm_num : (0 : ℝ) < 4),
          Real.norm_of_nonneg hr.le]
      have hconc :=
        ProbabilityTheory.measureReal_uniformSphereMeasure_ge_le_of_integral_le_of_posHomog
          hd (lipschitzWith_schattenNorm_four_matrixCombo hA) hhomog
          hA.integral_schattenNorm_four_matrixCombo_le hδ
      have hK_sq : (Real.toNNReal (‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 4 : ℝ)) : ℝ) ^ 2 =
          ‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 2 : ℝ) := by
        rw [Real.coe_toNNReal _ (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      rw [finrank_euclideanSpace_fin, hK_sq] at hconc
      exact hconc

/-- Domain-authentic `Fin 3` witness (`m = 3, n = 3`): the diagonal basis
`A i = Matrix.single i i 1` is Frobenius-orthonormal with `‖∑ i, A i ^ 2‖ = 1`, attains the exact
fourth-moment value `3 / 5` on `S²`, satisfies the cubic trace second-moment bound `≤ 24 / 7`, and
satisfies a strictly nontrivial concentration tail `< 1` at `δ = 1`. -/
theorem exists_isFrobeniusOrthonormal_eigenvalue_bounds_fin_three :
    ∃ A : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ,
      IsFrobeniusOrthonormal A ∧
      ‖∑ i : Fin 3, A i ^ 2‖ = 1 ∧
      (∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ((matrixCombo A w.1 ^ 3).trace) ^ 2
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ≤ 24 / 7 ∧
      (∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (matrixCombo A w.1 ^ 4).trace
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) = 3 / 5 ∧
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
          {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            (3 / 5 : ℝ) ^ (1 / 4 : ℝ) + 1 ≤ Matrix.schattenNorm 4 (matrixCombo A w.1)} ≤
        Real.exp (-1) ∧
      Real.exp (-1) < 1 := by
  let A : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ Matrix.single i i 1
  have hA : IsFrobeniusOrthonormal A := by
    rw [isFrobeniusOrthonormal_iff]
    refine ⟨fun i ↦ by ext r c; simp [A, Matrix.single_apply, and_comm], fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.trace]
  have hsum_sq : ∑ i : Fin 3, A i ^ 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [A, sq, Fin.sum_univ_three]
  have hnorm : ‖∑ i : Fin 3, A i ^ 2‖ = 1 := by
    rw [hsum_sq, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    refine le_antisymm (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun _ ↦ by norm_num) ?_
    simpa only [norm_one] using norm_le_pi_norm (fun _ : Fin 3 ↦ (1 : ℝ)) 0
  have h42 : (∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((matrixCombo A w.1 ^ 3).trace) ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ≤ 24 / 7 := by
    have hb := hA.integral_sq_trace_cube_matrixCombo_le
    rw [hnorm] at hb; exact hb.trans_eq (by norm_num)
  have h43 : (∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (matrixCombo A w.1 ^ 4).trace
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) = 3 / 5 := by
    have htr4 : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (matrixCombo A w.1 ^ 4).trace) = fun w ↦ ∑ k : Fin 3, w.1 k ^ 4 := by
      ext w
      have hmc : matrixCombo A w.1 = Matrix.diagonal w.1 := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [matrixCombo_def, A, Fin.sum_univ_three]
      rw [hmc, Matrix.diagonal_pow]; simp [Matrix.trace]
    have hint : ∀ k : Fin 3,
        Integrable (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ w.1 k ^ 4)
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
      fun k ↦ integrable_sphere_of_continuous <|
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val).pow 4
    rw [htr4, integral_finsetSum _ fun k _ ↦ hint k]
    simp_rw [ProbabilityTheory.integral_eval_pow_four_uniformSphereMeasure, Fintype.card_fin]
    norm_num
  have h45 : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
      {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (3 / 5 : ℝ) ^ (1 / 4 : ℝ) + 1 ≤ Matrix.schattenNorm 4 (matrixCombo A w.1)} ≤
        Real.exp (-1) := by
    have hc := hA.measureReal_schattenNorm_four_matrixCombo_ge_le (δ := 1) zero_le_one
    rw [hnorm] at hc; norm_num at hc; exact hc
  exact ⟨A, hA, hnorm, h42, h43, h45, Real.exp_lt_one_iff.mpr (by norm_num)⟩

end ConcentrationAndWitness

end Papers.arxiv_2106_08119
