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

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2106_08119.IntegralBounds
public import Papers.arxiv_2106_08119.Relaxation
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Distributions.UniformSphereMoments
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Schatten Preliminaries and Spherical Eigenvalue Moment Bounds

This module establishes the symmetric 4-Schatten norm identities, interpolation inequality,
Frobenius Bessel projection inequality, and spherical sixth- and fourth-moment eigenvalue bounds
(`` and ``) under standard Lean axioms from Section 4 (``) of
Alexander Barvinok and Mark Rudelson, *When a system of real quadratic equations has a solution*,
`arXiv:2106.08119v2` (`main.tex`).

## Main declarations

- **Symmetric Schatten-norm identities, interpolation, and Frobenius Bessel inequality**:
  `Papers.arxiv_2106_08119.schattenNorm_two_of_isSymm`,
  `Papers.arxiv_2106_08119.schattenNorm_four_eq_trace_rpow_of_isSymm`,
  `Papers.arxiv_2106_08119.schattenNorm_four_of_isSymm`,
  `Papers.arxiv_2106_08119.schattenNorm_four_pow_four_eq_trace_of_isSymm`,
  `Papers.arxiv_2106_08119.schattenNorm_four_pow_four_of_isSymm`,
  `Papers.arxiv_2106_08119.abs_schattenNorm_four_sub_le`,
  `Papers.arxiv_2106_08119.sum_eigenvalues_pow_four_le_sq_opNorm_mul_trace`,
  `Papers.arxiv_2106_08119.schattenNorm_four_le_opNorm_rpow_mul_hs_rpow`,
  `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.sum_sq_trace_mul_le`.
- **Spherical moments of cubic and quartic eigenvalue sums**:
  `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.integral_sq_trace_cube_matrixCombo_le`,
  `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.integral_sq_sum_eigenvalues_cube_le`,
  `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.integral_trace_pow_four_matrixCombo_le`,
  `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.integral_sum_eigenvalues_pow_four_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.08119v2`, ``):
- `` (``, ``, ``, L517–554):
  `schattenNorm_two_of_isSymm` through `IsFrobeniusOrthonormal.sum_sq_trace_mul_le`.
- ``, `` (L578–686):
  `IsFrobeniusOrthonormal.integral_sq_trace_cube_matrixCombo_le`,
  `IsFrobeniusOrthonormal.integral_sq_sum_eigenvalues_cube_le`.
- `` (L689–726):
  `IsFrobeniusOrthonormal.integral_trace_pow_four_matrixCombo_le`,
  `IsFrobeniusOrthonormal.integral_sum_eigenvalues_pow_four_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08119

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal

/-! ### 1. Symmetric Schatten-norm identities, interpolation, and Frobenius Bessel inequality -/

section SchattenPreliminaries

private lemma trace_transpose_mul_self_nonneg {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    0 ≤ (Mᵀ * M).trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg (M j i)

private lemma trace_mul_self_nonneg_of_isSymm {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) : 0 ≤ (A * A).trace := by
  simpa only [hA.eq] using trace_transpose_mul_self_nonneg A

private lemma trace_pow_four_nonneg_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) : 0 ≤ (A ^ 4).trace := by
  rw [trace_pow_eq_sum_eigenvalues_pow_of_isSymm hA 4]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma abs_rpow_four_eq_pow_four_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) : (CFC.abs A) ^ (4 : ℝ) = A ^ 4 := by
  have hsq : CFC.abs A * CFC.abs A = A * A := by
    rw [Matrix.abs_mul_self, isHermitian_iff_isSymm.mpr hA]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast (ha := CFC.abs_nonneg A)]
  calc (CFC.abs A) ^ 4
    _ = (CFC.abs A * CFC.abs A) * (CFC.abs A * CFC.abs A) := by simp [pow_succ, Matrix.mul_assoc]
    _ = (A * A) * (A * A) := by rw [hsq]
    _ = A ^ 4 := by simp [pow_succ, Matrix.mul_assoc]

/-- For any symmetric real matrix `A`, the `2`-Schatten norm equals `√(A * A).trace`. -/
theorem schattenNorm_two_of_isSymm {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) : Matrix.schattenNorm 2 A = Real.sqrt (A * A).trace := by
  have hsq := Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul A
  rw [isHermitian_iff_isSymm.mpr hA, RCLike.re_to_real] at hsq
  rw [← hsq, Real.sqrt_sq (Matrix.schattenNorm_nonneg 2 A)]

/-- For any symmetric real matrix `A`, `Matrix.schattenNorm 4 A = ((A ^ 4).trace) ^ (1 / 4 : ℝ)`. -/
theorem schattenNorm_four_eq_trace_rpow_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    Matrix.schattenNorm 4 A = ((A ^ 4).trace) ^ (1 / 4 : ℝ) := by
  rw [Matrix.schattenNorm_eq_re_trace_rpow, abs_rpow_four_eq_pow_four_of_isSymm hA,
    RCLike.re_to_real]

/-- For any symmetric real matrix `A`, `Matrix.schattenNorm 4 A` equals the fourth root of the sum
of the fourth powers of the eigenvalues of `A`. -/
theorem schattenNorm_four_of_isSymm {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) :
    Matrix.schattenNorm 4 A =
      (∑ j : n, (isHermitian_iff_isSymm.mpr hA).eigenvalues j ^ 4) ^ (1 / 4 : ℝ) := by
  rw [schattenNorm_four_eq_trace_rpow_of_isSymm hA,
    trace_pow_eq_sum_eigenvalues_pow_of_isSymm hA 4]

/-- For any symmetric real matrix `A`, `Matrix.schattenNorm 4 A ^ 4 = (A ^ 4).trace`. -/
theorem schattenNorm_four_pow_four_eq_trace_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    Matrix.schattenNorm 4 A ^ 4 = (A ^ 4).trace := by
  rw [schattenNorm_four_eq_trace_rpow_of_isSymm hA, ← Real.rpow_natCast,
    ← Real.rpow_mul (trace_pow_four_nonneg_of_isSymm hA)]
  norm_num

/-- For any symmetric real matrix `A`, `Matrix.schattenNorm 4 A ^ 4` equals the sum of the fourth
powers of the eigenvalues of `A`. -/
theorem schattenNorm_four_pow_four_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    Matrix.schattenNorm 4 A ^ 4 =
      ∑ j : n, (isHermitian_iff_isSymm.mpr hA).eigenvalues j ^ 4 := by
  rw [schattenNorm_four_pow_four_eq_trace_of_isSymm hA,
    trace_pow_eq_sum_eigenvalues_pow_of_isSymm hA 4]

/-- Reverse triangle inequality for the `4`-Schatten norm of real `m × n` matrices:
`|Matrix.schattenNorm 4 A - Matrix.schattenNorm 4 B| ≤ Matrix.schattenNorm 4 (A - B)`. -/
theorem abs_schattenNorm_four_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) :
    |Matrix.schattenNorm 4 A - Matrix.schattenNorm 4 B| ≤ Matrix.schattenNorm 4 (A - B) := by
  have h1 : Matrix.schattenNorm 4 A - Matrix.schattenNorm 4 B ≤ Matrix.schattenNorm 4 (A - B) := by
    have htri := Matrix.schattenNorm_add_le (by norm_num : (1 : ℝ) ≤ 4) (A - B) B
    rw [sub_add_cancel] at htri; linarith
  have h2 : Matrix.schattenNorm 4 B - Matrix.schattenNorm 4 A ≤ Matrix.schattenNorm 4 (A - B) := by
    have htri := Matrix.schattenNorm_add_le (by norm_num : (1 : ℝ) ≤ 4) (B - A) A
    rw [sub_add_cancel, show B - A = (-1 : ℝ) • (A - B) by simp,
      Matrix.schattenNorm_smul (by norm_num : (0 : ℝ) < 4)] at htri
    norm_num at htri; linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- For any symmetric real matrix `A`, the sum of fourth powers of its eigenvalues is bounded by
`‖A‖ ^ 2 * (A * A).trace`. -/
theorem sum_eigenvalues_pow_four_le_sq_opNorm_mul_trace {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    ∑ j : n, (isHermitian_iff_isSymm.mpr hA).eigenvalues j ^ 4 ≤ ‖A‖ ^ 2 * (A * A).trace := by
  let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  rw [← sq A, trace_pow_eq_sum_eigenvalues_pow_of_isSymm hA 2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsq : hH.eigenvalues j ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_eigenvalues_le_opNorm_of_isHermitian hH j) 2
  calc hH.eigenvalues j ^ 4
    _ = hH.eigenvalues j ^ 2 * hH.eigenvalues j ^ 2 := by ring
    _ ≤ ‖A‖ ^ 2 * hH.eigenvalues j ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Interpolation bound `Matrix.schattenNorm 4 A ≤ ‖A‖ ^ (1 / 2) * (√(A * A).trace) ^ (1 / 2)`
for any symmetric real matrix `A`. -/
theorem schattenNorm_four_le_opNorm_rpow_mul_hs_rpow {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    Matrix.schattenNorm 4 A ≤ ‖A‖ ^ (1 / 2 : ℝ) * (Real.sqrt (A * A).trace) ^ (1 / 2 : ℝ) := by
  have htr_nn : 0 ≤ (A * A).trace := trace_mul_self_nonneg_of_isSymm hA
  rw [schattenNorm_four_of_isSymm hA]
  calc (∑ j : n, (isHermitian_iff_isSymm.mpr hA).eigenvalues j ^ 4) ^ (1 / 4 : ℝ)
    _ ≤ (‖A‖ ^ 2 * (A * A).trace) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (sum_eigenvalues_pow_four_le_sq_opNorm_mul_trace hA) (by positivity)
    _ = (‖A‖ ^ 2) ^ (1 / 4 : ℝ) * ((A * A).trace) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (sq_nonneg ‖A‖) htr_nn
    _ = ‖A‖ ^ (1 / 2 : ℝ) * (Real.sqrt (A * A).trace) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ‖A‖ 2, ← Real.rpow_mul (norm_nonneg A), Real.sqrt_eq_rpow,
          ← Real.rpow_mul htr_nn]
        norm_num

/-- Frobenius Bessel projection inequality: for any Frobenius-orthonormal family
`A : Fin m → Matrix (Fin n) (Fin n) ℝ` and any (not necessarily symmetric) real `n × n` matrix `B`,
`∑ i : Fin m, (A i * B).trace ^ 2 ≤ (Bᵀ * B).trace`. -/
theorem IsFrobeniusOrthonormal.sum_sq_trace_mul_le {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin m, (A i * B).trace ^ 2 ≤ (Bᵀ * B).trace := by
  let c : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ (A i * B).trace
  let P : Matrix (Fin n) (Fin n) ℝ := matrixCombo A c
  have hP_symm : Pᵀ = P := (isSymm_matrixCombo hA.isSymm c).eq
  have hPP : (P * P).trace = ∑ i : Fin m, (A i * B).trace ^ 2 := by
    rw [trace_sq_matrixCombo_of_isFrobeniusOrthonormal hA c, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [c, Real.norm_eq_abs, sq_abs]
  have hPB : (P * B).trace = ∑ i : Fin m, (A i * B).trace ^ 2 := by
    dsimp [P]; rw [matrixCombo_def, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_mul_assoc, trace_smul, smul_eq_mul]; simp [c, sq]
  have hBtP : (Bᵀ * P).trace = (P * B).trace := by
    rw [← Matrix.trace_transpose (P * B), Matrix.transpose_mul, hP_symm]
  have hnn : 0 ≤ ((B - P)ᵀ * (B - P)).trace := trace_transpose_mul_self_nonneg (B - P)
  have hexp : ((B - P)ᵀ * (B - P)).trace =
      (Bᵀ * B).trace - ∑ i : Fin m, (A i * B).trace ^ 2 := by
    rw [Matrix.transpose_sub, hP_symm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      trace_sub, trace_sub, trace_sub, hBtP, hPB, hPP]
    ring
  linarith

end SchattenPreliminaries

/-! ### 2. Spherical sixth-moment cubic trace bound and fourth-moment eigenvalue bound -/

section SphericalMoments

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

private lemma integral_sphere_sum_div {m : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ) (g : ι → ℝ) (D : ℝ)
    (hf : ∀ i, Continuous (f i))
    (hg : ∀ i, ∫ w, f i w
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) = g i / D) :
    (∫ w, (∑ i : ι, f i w)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))) =
      (∑ i : ι, g i) / D := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_sphere_of_continuous (hf i), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ hg i

private def cubicTrace {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (i j k : Fin m) : ℝ := (A i * A j * A k).trace

private lemma cubicTrace_cycle {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (i j k : Fin m) : cubicTrace A j k i = cubicTrace A i j k := by
  dsimp [cubicTrace]
  rw [Matrix.trace_mul_comm (A i * A j) (A k), ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (A k * A i) (A j), ← Matrix.mul_assoc]

private lemma cubicTrace_rev {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ r, (A r).IsSymm) (i j k : Fin m) :
    cubicTrace A k j i = cubicTrace A i j k := by
  dsimp [cubicTrace]
  rw [← Matrix.trace_transpose (A i * A j * A k), Matrix.transpose_mul, Matrix.transpose_mul,
    (hA i).eq, (hA j).eq, (hA k).eq, Matrix.mul_assoc]

private lemma cubicTrace_swap_12 {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ r, (A r).IsSymm) (i j k : Fin m) :
    cubicTrace A j i k = cubicTrace A i j k := by
  rw [← cubicTrace_rev hA j i k, ← cubicTrace_cycle A k i j]

private lemma cubicTrace_swap_23 {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ r, (A r).IsSymm) (i j k : Fin m) :
    cubicTrace A i k j = cubicTrace A i j k := by
  rw [← cubicTrace_rev hA i k j, cubicTrace_cycle A i j k]

private lemma matrixCombo_mul_sum {m n : ℕ} {κ : Type*} [Fintype κ]
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin m))
    (c : κ → ℝ) (M : κ → Matrix (Fin n) (Fin n) ℝ) :
    matrixCombo A x * ∑ p : κ, c p • M p =
      ∑ q : Fin m × κ, (x q.1 * c q.2) • (A q.1 * M q.2) := by
  rw [matrixCombo_def, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_mul_assoc, mul_smul_comm, smul_smul]

private lemma trace_cube_matrixCombo {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (matrixCombo A x ^ 3).trace =
      ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m,
        cubicTrace A i₁ i₂ i₃ * (x i₁ * x i₂ * x i₃) := by
  have hpow : matrixCombo A x ^ 3 = matrixCombo A x * (matrixCombo A x * matrixCombo A x) := by
    simp [pow_succ, Matrix.mul_assoc]
  have hm2 : matrixCombo A x * matrixCombo A x =
      ∑ q : Fin m × Fin m, (x q.1 * x q.2) • (A q.1 * A q.2) := by
    nth_rw 2 [matrixCombo_def]
    exact matrixCombo_mul_sum A x (fun i ↦ x i) A
  rw [hpow, hm2, matrixCombo_mul_sum, trace_sum]
  dsimp [cubicTrace]
  simp only [Fintype.sum_prod_type, trace_smul, smul_eq_mul, Matrix.mul_assoc]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_pairSum4_cubicTrace_diag {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ r, (A r).IsSymm) :
    ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
        (∑ i₁ : Fin m, cubicTrace A i₁ i₁ i₃) * cubicTrace A i₄ i₅ i₆ *
          pairSum4 i₃ i₄ i₅ i₆ =
      3 * ∑ k : Fin m, (∑ i : Fin m, cubicTrace A i i k) ^ 2 := by
  let d : Fin m → ℝ := fun k ↦ ∑ i : Fin m, cubicTrace A i i k
  have ht1 : ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
      d i₃ * cubicTrace A i₄ i₅ i₆ * (if i₃ = i₄ ∧ i₅ = i₆ then 1 else 0) =
        ∑ k : Fin m, d k ^ 2 := by
    have hs : ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
        d i₃ * cubicTrace A i₄ i₅ i₆ * (if i₃ = i₄ ∧ i₅ = i₆ then 1 else 0) =
        ∑ k : Fin m, ∑ i₅ : Fin m, d k * cubicTrace A k i₅ i₅ :=
      Finset.sum_congr rfl fun k _ ↦ by simp [ite_and]
    rw [hs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, sq]
    exact congrArg (d k * ·) (Finset.sum_congr rfl fun i₅ _ ↦ (cubicTrace_rev hA k i₅ i₅).symm)
  have ht2 : ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
      d i₃ * cubicTrace A i₄ i₅ i₆ * (if i₃ = i₅ ∧ i₄ = i₆ then 1 else 0) =
        ∑ k : Fin m, d k ^ 2 := by
    have hs : ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
        d i₃ * cubicTrace A i₄ i₅ i₆ * (if i₃ = i₅ ∧ i₄ = i₆ then 1 else 0) =
        ∑ k : Fin m, ∑ i₄ : Fin m, d k * cubicTrace A i₄ k i₄ :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i₄ _ ↦ by simp [ite_and]
    rw [hs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, sq]
    exact congrArg (d k * ·)
      (Finset.sum_congr rfl fun i₄ _ ↦ (cubicTrace_swap_23 hA i₄ k i₄).symm)
  have ht3 : ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
      d i₃ * cubicTrace A i₄ i₅ i₆ * (if i₃ = i₆ ∧ i₄ = i₅ then 1 else 0) =
        ∑ k : Fin m, d k ^ 2 := by
    have hs : ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
        d i₃ * cubicTrace A i₄ i₅ i₆ * (if i₃ = i₆ ∧ i₄ = i₅ then 1 else 0) =
        ∑ k : Fin m, ∑ i₄ : Fin m, d k * cubicTrace A i₄ i₄ k :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i₄ _ ↦ by simp [ite_and]
    rw [hs]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, ← sq]
  simp_rw [pairSum4_def, mul_add, Finset.sum_add_distrib]
  change _ + _ + _ = 3 * ∑ k : Fin m, d k ^ 2
  rw [ht1, ht2, ht3]; ring

private lemma sum_pairSum4_cubicTrace_cross {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ r, (A r).IsSymm) :
    ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
        cubicTrace A i₁ i₂ i₃ * cubicTrace A i₁ i₅ i₆ * pairSum4 i₂ i₃ i₅ i₆ =
      (∑ k : Fin m, (∑ i : Fin m, cubicTrace A i i k) ^ 2) +
        2 * ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, cubicTrace A i₁ i₂ i₃ ^ 2 := by
  let d : Fin m → ℝ := fun k ↦ ∑ i : Fin m, cubicTrace A i i k
  have hc1 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
      cubicTrace A i₁ i₂ i₃ * cubicTrace A i₁ i₅ i₆ *
        (if i₂ = i₃ ∧ i₅ = i₆ then 1 else 0) = ∑ k : Fin m, d k ^ 2 := by
    have hs : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
        cubicTrace A i₁ i₂ i₃ * cubicTrace A i₁ i₅ i₆ *
          (if i₂ = i₃ ∧ i₅ = i₆ then 1 else 0) =
        ∑ k : Fin m, ∑ i₂ : Fin m, ∑ i₅ : Fin m,
          cubicTrace A k i₂ i₂ * cubicTrace A k i₅ i₅ :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by simp [ite_and]
    rw [hs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i₅ _ ↦ by
      rw [cubicTrace_rev hA k i₂ i₂, cubicTrace_rev hA k i₅ i₅]
  have hc2 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
      cubicTrace A i₁ i₂ i₃ * cubicTrace A i₁ i₅ i₆ *
        (if i₂ = i₅ ∧ i₃ = i₆ then 1 else 0) =
          ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, cubicTrace A i₁ i₂ i₃ ^ 2 :=
    Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun i₃ _ ↦ by simp [ite_and, sq]
  have hc3 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
      cubicTrace A i₁ i₂ i₃ * cubicTrace A i₁ i₅ i₆ *
        (if i₂ = i₆ ∧ i₃ = i₅ then 1 else 0) =
          ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, cubicTrace A i₁ i₂ i₃ ^ 2 :=
    Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun i₃ _ ↦ by simp [ite_and, cubicTrace_swap_23 hA i₁ i₃ i₂, sq]
  simp_rw [pairSum4_def, mul_add, Finset.sum_add_distrib]
  change _ + _ + _ = (∑ k : Fin m, d k ^ 2) + _
  rw [hc1, hc2, hc3]; ring

private lemma sum_pairSum6_cubicTrace {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ r, (A r).IsSymm) :
    ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
        (cubicTrace A i₁ i₂ i₃ * cubicTrace A i₄ i₅ i₆) * pairSum6 i₁ i₂ i₃ i₄ i₅ i₆ =
      9 * (∑ k : Fin m, (∑ i : Fin m, cubicTrace A i i k) ^ 2) +
        6 * ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, cubicTrace A i₁ i₂ i₃ ^ 2 := by
  have h12 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
      (cubicTrace A i₁ i₂ i₃ * cubicTrace A i₄ i₅ i₆) *
        (if i₁ = i₂ then pairSum4 i₃ i₄ i₅ i₆ else 0) =
      3 * ∑ k : Fin m, (∑ i : Fin m, cubicTrace A i i k) ^ 2 := by
    have hstep : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
        (cubicTrace A i₁ i₂ i₃ * cubicTrace A i₄ i₅ i₆) *
          (if i₁ = i₂ then pairSum4 i₃ i₄ i₅ i₆ else 0) =
        ∑ i₁ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
          cubicTrace A i₁ i₁ i₃ * cubicTrace A i₄ i₅ i₆ * pairSum4 i₃ i₄ i₅ i₆ :=
      Finset.sum_congr rfl fun i₁ _ ↦ by simp
    rw [hstep, ← sum_pairSum4_cubicTrace_diag hA, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₃ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₄ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₅ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i₆ _ ↦ by simp_rw [Finset.sum_mul]
  have h13 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
      (cubicTrace A i₁ i₂ i₃ * cubicTrace A i₄ i₅ i₆) *
        (if i₁ = i₃ then pairSum4 i₂ i₄ i₅ i₆ else 0) =
      3 * ∑ k : Fin m, (∑ i : Fin m, cubicTrace A i i k) ^ 2 := by
    rw [← h12]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦
      Finset.sum_congr rfl fun i₄ _ ↦ Finset.sum_congr rfl fun i₅ _ ↦
        Finset.sum_congr rfl fun i₆ _ ↦ by rw [cubicTrace_swap_23 hA i₁ i₃ i₂]
  have h14 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
      (cubicTrace A i₁ i₂ i₃ * cubicTrace A i₄ i₅ i₆) *
        (if i₁ = i₄ then pairSum4 i₂ i₃ i₅ i₆ else 0) =
      (∑ k : Fin m, (∑ i : Fin m, cubicTrace A i i k) ^ 2) +
        2 * ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, cubicTrace A i₁ i₂ i₃ ^ 2 := by
    rw [← sum_pairSum4_cubicTrace_cross hA]
    exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun i₃ _ ↦ by simp
  have h15 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
      (cubicTrace A i₁ i₂ i₃ * cubicTrace A i₄ i₅ i₆) *
        (if i₁ = i₅ then pairSum4 i₂ i₃ i₄ i₆ else 0) =
      (∑ k : Fin m, (∑ i : Fin m, cubicTrace A i i k) ^ 2) +
        2 * ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, cubicTrace A i₁ i₂ i₃ ^ 2 := by
    rw [← h14]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun i₄ _ ↦ Finset.sum_congr rfl fun i₅ _ ↦
      Finset.sum_congr rfl fun i₆ _ ↦ by rw [cubicTrace_swap_12 hA i₅ i₄ i₆]
  have h16 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m, ∑ i₅ : Fin m, ∑ i₆ : Fin m,
      (cubicTrace A i₁ i₂ i₃ * cubicTrace A i₄ i₅ i₆) *
        (if i₁ = i₆ then pairSum4 i₂ i₃ i₄ i₅ else 0) =
      (∑ k : Fin m, (∑ i : Fin m, cubicTrace A i i k) ^ 2) +
        2 * ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, cubicTrace A i₁ i₂ i₃ ^ 2 := by
    rw [← h15]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun i₄ _ ↦ Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun i₅ _ ↦ Finset.sum_congr rfl fun i₆ _ ↦ by
      rw [cubicTrace_swap_23 hA i₄ i₆ i₅]
  simp_rw [pairSum6_def, mul_add, Finset.sum_add_distrib]
  rw [h12, h13, h14, h15, h16]; ring

private lemma sum_sq_cubicTrace_diag_le {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsFrobeniusOrthonormal A) :
    ∑ k : Fin m, (∑ i : Fin m, cubicTrace A i i k) ^ 2 ≤
      ((∑ i : Fin m, A i ^ 2) * ∑ i : Fin m, A i ^ 2).trace := by
  have hrew : ∀ k : Fin m,
      ∑ i : Fin m, cubicTrace A i i k = (A k * ∑ i : Fin m, A i ^ 2).trace := fun k ↦ by
    rw [Finset.mul_sum, trace_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp [cubicTrace]; rw [← sq (A i), Matrix.trace_mul_comm]
  simp_rw [hrew]
  have hsymm : (∑ i : Fin m, A i ^ 2)ᵀ = ∑ i : Fin m, A i ^ 2 :=
    (posSemidef_sum_sq_of_isSymm hA.isSymm).isHermitian.eq
  have hb := hA.sum_sq_trace_mul_le (∑ i : Fin m, A i ^ 2)
  rwa [hsymm] at hb

private lemma sum_sq_cubicTrace_all_le {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsFrobeniusOrthonormal A) :
    ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, cubicTrace A i₁ i₂ i₃ ^ 2 ≤
      ((∑ i : Fin m, A i ^ 2) * ∑ i : Fin m, A i ^ 2).trace := by
  have hinner : ∀ j k : Fin m,
      ∑ i : Fin m, cubicTrace A i j k ^ 2 ≤ (A j ^ 2 * A k ^ 2).trace := fun j k ↦ by
    have hb := hA.sum_sq_trace_mul_le (A j * A k)
    have htr : ((A j * A k)ᵀ * (A j * A k)).trace = (A j ^ 2 * A k ^ 2).trace := by
      have hassoc : (A j * A k)ᵀ * (A j * A k) = A k * (A j * A j * A k) := by
        rw [Matrix.transpose_mul, (hA.isSymm j).eq, (hA.isSymm k).eq]
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm (A k) (A j * A j * A k)]
      simp only [sq, Matrix.mul_assoc]
    rw [htr] at hb
    simpa only [cubicTrace, Matrix.mul_assoc] using hb
  calc ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, cubicTrace A i₁ i₂ i₃ ^ 2
    _ = ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₁ : Fin m, cubicTrace A i₁ i₂ i₃ ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ i₂ : Fin m, ∑ i₃ : Fin m, (A i₂ ^ 2 * A i₃ ^ 2).trace :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hinner j k
    _ = ((∑ i : Fin m, A i ^ 2) * ∑ i : Fin m, A i ^ 2).trace := by
        rw [Finset.sum_mul, trace_sum]
        exact (Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, trace_sum]).symm

/-- For any Frobenius-orthonormal family `A : Fin m → Matrix (Fin n) (Fin n) ℝ`, the spherical
expectation of `((matrixCombo A w.1 ^ 3).trace) ^ 2` is at most
`120 / ((m + 2) * (m + 4)) * ‖∑ i, A i ^ 2‖`. -/
theorem IsFrobeniusOrthonormal.integral_sq_trace_cube_matrixCombo_le {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) :
    ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        ((matrixCombo A w.1 ^ 3).trace) ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) ≤
      120 / (((m : ℝ) + 2) * ((m : ℝ) + 4)) * ‖∑ i : Fin m, A i ^ 2‖ := by
  rcases eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := isEmpty_sphere_zero_fin_zero
    rw [MeasureTheory.integral_of_isEmpty]; positivity
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let D : ℝ := (m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4)
    have hD_pos : 0 < D := by positivity
    let Idx := (Fin m × Fin m × Fin m) × (Fin m × Fin m × Fin m)
    have hexp : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
        ((matrixCombo A w.1 ^ 3).trace) ^ 2) =
        fun w ↦ ∑ p : Idx, (cubicTrace A p.1.1 p.1.2.1 p.1.2.2 *
          cubicTrace A p.2.1 p.2.2.1 p.2.2.2) *
          (w.1 p.1.1 * w.1 p.1.2.1 * w.1 p.1.2.2 * w.1 p.2.1 * w.1 p.2.2.1 * w.1 p.2.2.2) := by
      ext w
      rw [sq ((matrixCombo A w.1 ^ 3).trace), trace_cube_matrixCombo]
      simp only [Idx, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hc : ∀ k : Fin m,
        Continuous fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦ w.1 k :=
      fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val
    have hint_eq := integral_sphere_sum_div
      (fun (p : Idx) (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
        (cubicTrace A p.1.1 p.1.2.1 p.1.2.2 * cubicTrace A p.2.1 p.2.2.1 p.2.2.2) *
          (w.1 p.1.1 * w.1 p.1.2.1 * w.1 p.1.2.2 * w.1 p.2.1 * w.1 p.2.2.1 * w.1 p.2.2.2))
      (fun (p : Idx) ↦ (cubicTrace A p.1.1 p.1.2.1 p.1.2.2 *
        cubicTrace A p.2.1 p.2.2.1 p.2.2.2) *
        pairSum6 p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      D
      (fun p ↦ continuous_const.mul ((((((hc p.1.1).mul (hc p.1.2.1)).mul (hc p.1.2.2)).mul
        (hc p.2.1)).mul (hc p.2.2.1)).mul (hc p.2.2.2)))
      (fun p ↦ by
        rw [integral_const_mul, ProbabilityTheory.integral_eval_mul_six_uniformSphereMeasure,
          Fintype.card_fin, mul_div_assoc])
    rw [hexp, hint_eq]
    have hprod_sum : (∑ p : Idx, (cubicTrace A p.1.1 p.1.2.1 p.1.2.2 *
        cubicTrace A p.2.1 p.2.2.1 p.2.2.2) *
        pairSum6 p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) =
      9 * (∑ k : Fin m, (∑ i : Fin m, cubicTrace A i i k) ^ 2) +
        6 * ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, cubicTrace A i₁ i₂ i₃ ^ 2 := by
      simpa only [Idx, Fintype.sum_prod_type] using sum_pairSum6_cubicTrace hA.isSymm
    rw [hprod_sum]
    have hH_le : 9 * (∑ k : Fin m, (∑ i : Fin m, cubicTrace A i i k) ^ 2) +
        6 * ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, cubicTrace A i₁ i₂ i₃ ^ 2 ≤
          15 * ((m : ℝ) * ‖∑ i : Fin m, A i ^ 2‖) := by
      linarith [sum_sq_cubicTrace_diag_le hA, sum_sq_cubicTrace_all_le hA,
        hA.trace_sum_sq_mul_self_le]
    calc _ ≤ 15 * ((m : ℝ) * ‖∑ i : Fin m, A i ^ 2‖) / D :=
          div_le_div_of_nonneg_right hH_le hD_pos.le
      _ = 15 / (((m : ℝ) + 2) * ((m : ℝ) + 4)) * ‖∑ i : Fin m, A i ^ 2‖ := by
          dsimp [D]; field_simp [hm_pos.ne']
      _ ≤ 120 / (((m : ℝ) + 2) * ((m : ℝ) + 4)) * ‖∑ i : Fin m, A i ^ 2‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (norm_nonneg _)

/-- For any Frobenius-orthonormal family `A : Fin m → Matrix (Fin n) (Fin n) ℝ`, the spherical
expectation of the squared sum of cubed eigenvalues of `matrixCombo A w.1` is at most
`120 / ((m + 2) * (m + 4)) * ‖∑ i, A i ^ 2‖`. -/
theorem IsFrobeniusOrthonormal.integral_sq_sum_eigenvalues_cube_le {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) :
    ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        (∑ j : Fin n,
          (isHermitian_iff_isSymm.mpr (isSymm_matrixCombo hA.isSymm w.1)).eigenvalues j ^ 3) ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) ≤
      120 / (((m : ℝ) + 2) * ((m : ℝ) + 4)) * ‖∑ i : Fin m, A i ^ 2‖ := by
  have heq : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      (∑ j : Fin n,
        (isHermitian_iff_isSymm.mpr (isSymm_matrixCombo hA.isSymm w.1)).eigenvalues j ^ 3) ^ 2) =
      fun w ↦ ((matrixCombo A w.1 ^ 3).trace) ^ 2 :=
    funext fun w ↦ by rw [← trace_pow_eq_sum_eigenvalues_pow_of_isSymm
      (isSymm_matrixCombo hA.isSymm w.1) 3]
  rw [heq]
  exact hA.integral_sq_trace_cube_matrixCombo_le

private lemma trace_alternating_four_le_trace_sq_mul_sq {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (hY : Y.IsSymm) :
    (X * Y * X * Y).trace ≤ (X ^ 2 * Y ^ 2).trace := by
  have hnn : 0 ≤ ((X * Y - Y * X)ᵀ * (X * Y - Y * X)).trace :=
    trace_transpose_mul_self_nonneg (X * Y - Y * X)
  have ht1 : (Y * X * (X * Y)).trace = (X ^ 2 * Y ^ 2).trace := by
    have ha : Y * X * (X * Y) = Y * (X * X * Y) := by simp [Matrix.mul_assoc]
    rw [ha, Matrix.trace_mul_comm Y (X * X * Y)]; simp [sq, Matrix.mul_assoc]
  have ht2 : (X * Y * (Y * X)).trace = (X ^ 2 * Y ^ 2).trace := by
    have ha : X * Y * (Y * X) = (X * Y * Y) * X := by simp [Matrix.mul_assoc]
    rw [ha, Matrix.trace_mul_comm (X * Y * Y) X]; simp [sq, Matrix.mul_assoc]
  have ht3 : (Y * X * (Y * X)).trace = (X * Y * X * Y).trace := by
    have ha : Y * X * (Y * X) = Y * (X * Y * X) := by simp [Matrix.mul_assoc]
    rw [ha, Matrix.trace_mul_comm Y (X * Y * X)]
  have hexp : ((X * Y - Y * X)ᵀ * (X * Y - Y * X)).trace =
      2 * (X ^ 2 * Y ^ 2).trace - 2 * (X * Y * X * Y).trace := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hX.eq, hY.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      ht1, ht2, ht3]
    simp only [Matrix.mul_assoc]; ring
  linarith

private lemma sum_pairSum4_quarticTrace_le {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ r, (A r).IsSymm) :
    ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
        (A i₁ * A i₂ * A i₃ * A i₄).trace * pairSum4 i₁ i₂ i₃ i₄ ≤
      3 * ((∑ i : Fin m, A i ^ 2) * ∑ i : Fin m, A i ^ 2).trace := by
  have hH_sum : ∑ i : Fin m, ∑ j : Fin m, (A i ^ 2 * A j ^ 2).trace =
      ((∑ i : Fin m, A i ^ 2) * ∑ i : Fin m, A i ^ 2).trace := by
    rw [Finset.sum_mul, trace_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, trace_sum]).symm
  have hs1 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
      (A i₁ * A i₂ * A i₃ * A i₄).trace * (if i₁ = i₂ ∧ i₃ = i₄ then 1 else 0) =
        ((∑ i : Fin m, A i ^ 2) * ∑ i : Fin m, A i ^ 2).trace := by
    rw [← hH_sum]; exact Finset.sum_congr rfl fun i₁ _ ↦ by simp [ite_and, sq, Matrix.mul_assoc]
  have hs2 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
      (A i₁ * A i₂ * A i₃ * A i₄).trace * (if i₁ = i₃ ∧ i₂ = i₄ then 1 else 0) ≤
        ((∑ i : Fin m, A i ^ 2) * ∑ i : Fin m, A i ^ 2).trace := by
    have heq : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
        (A i₁ * A i₂ * A i₃ * A i₄).trace * (if i₁ = i₃ ∧ i₂ = i₄ then 1 else 0) =
          ∑ i₁ : Fin m, ∑ i₂ : Fin m, (A i₁ * A i₂ * A i₁ * A i₂).trace :=
      Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by simp [ite_and]
    rw [heq, ← hH_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      trace_alternating_four_le_trace_sq_mul_sq (hA i) (hA j)
  have hs3 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
      (A i₁ * A i₂ * A i₃ * A i₄).trace * (if i₁ = i₄ ∧ i₂ = i₃ then 1 else 0) =
        ((∑ i : Fin m, A i ^ 2) * ∑ i : Fin m, A i ^ 2).trace := by
    rw [← hH_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Matrix.trace_mul_comm (A i₁ * A i₂ * A i₂) (A i₁)]; simp only [sq, Matrix.mul_assoc]
  simp_rw [pairSum4_def, mul_add, Finset.sum_add_distrib]
  linarith

/-- For any Frobenius-orthonormal family `A : Fin m → Matrix (Fin n) (Fin n) ℝ`, the spherical
expectation of `(matrixCombo A w.1 ^ 4).trace` is at most
`3 / (m + 2) * ‖∑ i, A i ^ 2‖`. -/
theorem IsFrobeniusOrthonormal.integral_trace_pow_four_matrixCombo_le {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) :
    ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        (matrixCombo A w.1 ^ 4).trace
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) ≤
      3 / ((m : ℝ) + 2) * ‖∑ i : Fin m, A i ^ 2‖ := by
  rcases eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := isEmpty_sphere_zero_fin_zero
    rw [MeasureTheory.integral_of_isEmpty]; positivity
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let D : ℝ := (m : ℝ) * ((m : ℝ) + 2)
    have hD_pos : 0 < D := by positivity
    let Idx := (Fin m × Fin m) × (Fin m × Fin m)
    have hexp : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
        (matrixCombo A w.1 ^ 4).trace) =
        fun w ↦ ∑ p : Idx, (A p.1.1 * A p.1.2 * A p.2.1 * A p.2.2).trace *
          (w.1 p.1.1 * w.1 p.1.2 * w.1 p.2.1 * w.1 p.2.2) := by
      ext w
      have hpow : matrixCombo A w.1 ^ 4 =
          matrixCombo A w.1 * (matrixCombo A w.1 * (matrixCombo A w.1 * matrixCombo A w.1)) := by
        simp [pow_succ, Matrix.mul_assoc]
      have hm2 : matrixCombo A w.1 * matrixCombo A w.1 =
          ∑ q : Fin m × Fin m, (w.1 q.1 * w.1 q.2) • (A q.1 * A q.2) := by
        nth_rw 2 [matrixCombo_def]
        exact matrixCombo_mul_sum A w.1 (fun i ↦ w.1 i) A
      have hm3 : matrixCombo A w.1 * (matrixCombo A w.1 * matrixCombo A w.1) =
          ∑ q : Fin m × (Fin m × Fin m),
            (w.1 q.1 * (w.1 q.2.1 * w.1 q.2.2)) • (A q.1 * (A q.2.1 * A q.2.2)) := by
        rw [hm2, matrixCombo_mul_sum]
      rw [hpow, hm3, matrixCombo_mul_sum, trace_sum]
      simp only [Idx, Fintype.sum_prod_type, trace_smul, smul_eq_mul, Matrix.mul_assoc]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hc : ∀ k : Fin m,
        Continuous fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦ w.1 k :=
      fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val
    have hint_eq := integral_sphere_sum_div
      (fun (p : Idx) (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
        (A p.1.1 * A p.1.2 * A p.2.1 * A p.2.2).trace *
          (w.1 p.1.1 * w.1 p.1.2 * w.1 p.2.1 * w.1 p.2.2))
      (fun (p : Idx) ↦ (A p.1.1 * A p.1.2 * A p.2.1 * A p.2.2).trace *
        pairSum4 p.1.1 p.1.2 p.2.1 p.2.2)
      D
      (fun p ↦ continuous_const.mul
        ((((hc p.1.1).mul (hc p.1.2)).mul (hc p.2.1)).mul (hc p.2.2)))
      (fun p ↦ by
        rw [integral_const_mul, ProbabilityTheory.integral_eval_mul_four_uniformSphereMeasure,
          Fintype.card_fin, mul_div_assoc])
    rw [hexp, hint_eq]
    have hnum_le : (∑ p : Idx, (A p.1.1 * A p.1.2 * A p.2.1 * A p.2.2).trace *
        pairSum4 p.1.1 p.1.2 p.2.1 p.2.2) ≤ 3 * ((m : ℝ) * ‖∑ i : Fin m, A i ^ 2‖) := by
      simpa only [Idx, Fintype.sum_prod_type] using
        (sum_pairSum4_quarticTrace_le hA.isSymm).trans
          (mul_le_mul_of_nonneg_left hA.trace_sum_sq_mul_self_le (by positivity))
    calc _ ≤ 3 * ((m : ℝ) * ‖∑ i : Fin m, A i ^ 2‖) / D :=
          div_le_div_of_nonneg_right hnum_le hD_pos.le
      _ = 3 / ((m : ℝ) + 2) * ‖∑ i : Fin m, A i ^ 2‖ := by dsimp [D]; field_simp [hm_pos.ne']

/-- For any Frobenius-orthonormal family `A : Fin m → Matrix (Fin n) (Fin n) ℝ`, the spherical
expectation of the sum of fourth powers of the eigenvalues of `matrixCombo A w.1` is at most
`3 / (m + 2) * ‖∑ i, A i ^ 2‖`. -/
theorem IsFrobeniusOrthonormal.integral_sum_eigenvalues_pow_four_le {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) :
    ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        (∑ j : Fin n,
          (isHermitian_iff_isSymm.mpr (isSymm_matrixCombo hA.isSymm w.1)).eigenvalues j ^ 4)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) ≤
      3 / ((m : ℝ) + 2) * ‖∑ i : Fin m, A i ^ 2‖ := by
  have heq : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      ∑ j : Fin n,
        (isHermitian_iff_isSymm.mpr (isSymm_matrixCombo hA.isSymm w.1)).eigenvalues j ^ 4) =
      fun w ↦ (matrixCombo A w.1 ^ 4).trace :=
    funext fun w ↦ (trace_pow_eq_sum_eigenvalues_pow_of_isSymm
      (isSymm_matrixCombo hA.isSymm w.1) 4).symm
  rw [heq]
  exact hA.integral_trace_pow_four_matrixCombo_le

end SphericalMoments

end Papers.arxiv_2106_08119
