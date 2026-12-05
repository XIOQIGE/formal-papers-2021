module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Baddoo, Benjamin Herrmann,
   Beverley J. McKeon, J. Nathan Kutz, Steven L. Brunton, "Physics-informed dynamic mode
   decomposition (piDMD)", arXiv:2112.04307 (v1), https://arxiv.org/abs/2112.04307. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2112_04307.Defs
public import Papers.arxiv_2112_04307.SelfAdjoint
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

/-!
# Statistical Sensitivity of Symmetric piDMD (`arXiv:2112.04307v1`, Appendix B.2)

This module formalizes Appendix B.2 (Lemma `NoiseLemma`, Eqs. `Eq:exactVar` and `Eq:symmetricVar`)
of Baddoo–Herrmann–McKeon–Kutz–Brunton on the statistical noise sensitivity of real symmetric
piDMD compared to exact DMD, together with the exact full-SVD variance decomposition and a
concrete counterexample clarifying the rank-deficient untruncated case:

- **Uncorrelated zero-mean noise & orthogonal invariance**: `IsUncorrelatedNoise` captures
  square-integrable zero-mean random matrix noise with common entrywise variance `s` and zero
  pairwise covariance (instantiated on a canonical i.i.d. Gaussian product probability space by
  `isUncorrelatedNoise_iidGaussian`). Linear combinations have zero mean and variance
  `s * ∑ p, ∑ q, W p q ^ 2`, and left/right orthogonal transformations preserve
  `IsUncorrelatedNoise`.
- **Exact DMD noise variance (`Eq:exactVar`)**: under a real full SVD
  `X = U * rectDiagMatrix σ * Vᴴ`, `exactDMD (E ω) X` is unbiased and has entrywise variance
  `s * ∑ k : Fin (min n m), U j k ^ 2 / σ k ^ 2`.
- **Truncated rank-`r` symmetric piDMD variance (`Eq:symmetricVar`) and Lemma `NoiseLemma`**:
  for the rank-`r` truncated symmetric piDMD operator
  `A_r(ω) = truncatedHermitianPiDMD U_r (hermitianProcrustesL σ_r (U_rᴴ * E ω * V))`, the
  estimator is unbiased, its entrywise variance matches `Eq:symmetricVar`, and Sedrakyan's
  inequality (`sedrakyan_two`) yields `Var[A_r(·) i j; P] ≤ Var[exactDMD (E ·) X i j; P]`
  (`variance_truncatedHermitianPiDMD_le_exactDMD`). In particular, when `X` has full row rank
  (`n ≤ m` and every `σ k ≠ 0`), `Eq:symmetricVar` and Lemma `NoiseLemma` hold verbatim for the
  full symmetric piDMD operator `hermitianPiDMD`.
- **Full-SVD variance decomposition & rank-deficient erratum**: for the untruncated full
  minimum-norm symmetric piDMD operator `hermitianPiDMD U V σ (E ω)`, the exact variance equals
  the truncated `Eq:symmetricVar` sum plus a nonnegative nullspace cross term over
  `{k | paddedSingularValue σ k = 0}` and `{l | paddedSingularValue σ l ≠ 0}`
  (`variance_hermitianPiDMD_eq_truncated_add_nullspace`). On a rank-1 `2 × 2` real matrix
  `X = diagonal ![1, 0]` under i.i.d. standard Gaussian noise, this cross term yields
  `Var[hermitianPiDMD ... 0 1] = 1 > 0 = Var[exactDMD ... 0 1]`
  (`counterexample_untruncated_hermitianPiDMD_variance_gt_exactDMD`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2112_04307

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder NNReal

public section

/-! ### Uncorrelated Zero-Mean Noise and Orthogonal Invariance -/

/-- A random `n × m` real matrix `E` on a measure space `(Ω, P)` is uncorrelated zero-mean noise
with common entrywise variance `s` if every entry belongs to `L²(P)`, has zero expectation, has
variance `s`, and distinct entries have zero covariance. -/
def IsUncorrelatedNoise {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (E : Ω → Matrix (Fin n) (Fin m) ℝ) (s : ℝ) (P : Measure Ω) : Prop :=
  (∀ i j, MemLp (fun ω ↦ E ω i j) 2 P) ∧
  (∀ i j, ∫ ω, E ω i j ∂P = 0) ∧
  (∀ i j, Var[fun ω ↦ E ω i j; P] = s) ∧
  (∀ p q : Fin n × Fin m, p ≠ q → cov[fun ω ↦ E ω p.1 p.2, fun ω ↦ E ω q.1 q.2; P] = 0)

/-- Definitional unfolding of `IsUncorrelatedNoise`. -/
theorem isUncorrelatedNoise_def {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (E : Ω → Matrix (Fin n) (Fin m) ℝ) (s : ℝ) (P : Measure Ω) :
    IsUncorrelatedNoise E s P ↔
      (∀ i j, MemLp (fun ω ↦ E ω i j) 2 P) ∧
      (∀ i j, ∫ ω, E ω i j ∂P = 0) ∧
      (∀ i j, Var[fun ω ↦ E ω i j; P] = s) ∧
      (∀ p q : Fin n × Fin m, p ≠ q →
        cov[fun ω ↦ E ω p.1 p.2, fun ω ↦ E ω q.1 q.2; P] = 0) := by
  rfl

/-- Characterization of `IsUncorrelatedNoise`. -/
@[simp]
theorem isUncorrelatedNoise_iff {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {E : Ω → Matrix (Fin n) (Fin m) ℝ} {s : ℝ} {P : Measure Ω} :
    IsUncorrelatedNoise E s P ↔
      (∀ i j, MemLp (fun ω ↦ E ω i j) 2 P) ∧
      (∀ i j, ∫ ω, E ω i j ∂P = 0) ∧
      (∀ i j, Var[fun ω ↦ E ω i j; P] = s) ∧
      (∀ p q : Fin n × Fin m, p ≠ q →
        cov[fun ω ↦ E ω p.1 p.2, fun ω ↦ E ω q.1 q.2; P] = 0) := by
  rfl

/-- Any deterministic linear combination of uncorrelated zero-mean noise entries lies in `L²(P)`. -/
theorem memLp_linear_noise {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {E : Ω → Matrix (Fin n) (Fin m) ℝ} {s : ℝ} {P : Measure Ω}
    (hE : IsUncorrelatedNoise E s P) (W : Matrix (Fin n) (Fin m) ℝ) :
    MemLp (fun ω ↦ ∑ p : Fin n, ∑ q : Fin m, W p q * E ω p q) 2 P := by
  have h1 := (isUncorrelatedNoise_iff.mp hE).1
  exact memLp_finsetSum _ fun p _ ↦ memLp_finsetSum _ fun q _ ↦ (h1 p q).const_mul (W p q)

/-- Any deterministic linear combination of zero-mean noise entries has expectation zero. -/
theorem integral_linear_noise {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {E : Ω → Matrix (Fin n) (Fin m) ℝ} {s : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : IsUncorrelatedNoise E s P) (W : Matrix (Fin n) (Fin m) ℝ) :
    ∫ ω, (∑ p : Fin n, ∑ q : Fin m, W p q * E ω p q) ∂P = 0 := by
  rcases isUncorrelatedNoise_iff.mp hE with ⟨hmem, hmean, _, _⟩
  have hint : ∀ p q, Integrable (fun ω ↦ W p q * E ω p q) P := fun p q ↦
    ((hmem p q).integrable one_le_two).const_mul (W p q)
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hint p q]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [integral_const_mul, hmean p q, mul_zero]

/-- Covariance of two deterministic linear functionals of uncorrelated noise equals `s` times the
Frobenius inner product of their weight matrices. -/
theorem covariance_linear_noise {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {E : Ω → Matrix (Fin n) (Fin m) ℝ} {s : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : IsUncorrelatedNoise E s P) (W₁ W₂ : Matrix (Fin n) (Fin m) ℝ) :
    cov[fun ω ↦ ∑ p : Fin n, ∑ q : Fin m, W₁ p q * E ω p q,
        fun ω ↦ ∑ p : Fin n, ∑ q : Fin m, W₂ p q * E ω p q; P] =
      s * ∑ p : Fin n, ∑ q : Fin m, W₁ p q * W₂ p q := by
  rcases isUncorrelatedNoise_iff.mp hE with ⟨hmem, _, hvar, hcov⟩
  have hrew₁ : (fun ω ↦ ∑ p : Fin n, ∑ q : Fin m, W₁ p q * E ω p q) =
      fun ω ↦ ∑ r : Fin n × Fin m, W₁ r.1 r.2 * E ω r.1 r.2 := by
    ext ω
    exact (Fintype.sum_prod_type (fun r : Fin n × Fin m ↦ W₁ r.1 r.2 * E ω r.1 r.2)).symm
  have hrew₂ : (fun ω ↦ ∑ p : Fin n, ∑ q : Fin m, W₂ p q * E ω p q) =
      fun ω ↦ ∑ r : Fin n × Fin m, W₂ r.1 r.2 * E ω r.1 r.2 := by
    ext ω
    exact (Fintype.sum_prod_type (fun r : Fin n × Fin m ↦ W₂ r.1 r.2 * E ω r.1 r.2)).symm
  rw [hrew₁, hrew₂]
  have hcs : cov[fun ω ↦ ∑ r : Fin n × Fin m, W₁ r.1 r.2 * E ω r.1 r.2,
      fun ω ↦ ∑ r : Fin n × Fin m, W₂ r.1 r.2 * E ω r.1 r.2; P] =
      ∑ r : Fin n × Fin m, ∑ t : Fin n × Fin m,
        cov[fun ω ↦ W₁ r.1 r.2 * E ω r.1 r.2, fun ω ↦ W₂ t.1 t.2 * E ω t.1 t.2; P] :=
    covariance_fun_sum_fun_sum
      (X := fun (r : Fin n × Fin m) ω ↦ W₁ r.1 r.2 * E ω r.1 r.2)
      (Y := fun (r : Fin n × Fin m) ω ↦ W₂ r.1 r.2 * E ω r.1 r.2)
      (fun r ↦ (hmem r.1 r.2).const_mul (W₁ r.1 r.2))
      (fun r ↦ (hmem r.1 r.2).const_mul (W₂ r.1 r.2))
  rw [hcs]
  have hterm : ∀ r : Fin n × Fin m,
      ∑ t : Fin n × Fin m,
        cov[fun ω ↦ W₁ r.1 r.2 * E ω r.1 r.2, fun ω ↦ W₂ t.1 t.2 * E ω t.1 t.2; P] =
        s * (W₁ r.1 r.2 * W₂ r.1 r.2) := by
    intro r
    rw [Finset.sum_eq_single r]
    · rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_self (hmem r.1 r.2).aestronglyMeasurable.aemeasurable, hvar r.1 r.2]
      ring
    · intro t _ htr
      rw [covariance_const_mul_left, covariance_const_mul_right, hcov r t (Ne.symm htr),
        mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_prod_type]

/-- Variance of a deterministic linear functional of uncorrelated noise equals `s` times the
squared Frobenius norm of the weight matrix. -/
theorem variance_linear_noise {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {E : Ω → Matrix (Fin n) (Fin m) ℝ} {s : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : IsUncorrelatedNoise E s P) (W : Matrix (Fin n) (Fin m) ℝ) :
    Var[fun ω ↦ ∑ p : Fin n, ∑ q : Fin m, W p q * E ω p q; P] =
      s * ∑ p : Fin n, ∑ q : Fin m, W p q ^ 2 := by
  have hmem := memLp_linear_noise hE W
  rw [← covariance_self hmem.aestronglyMeasurable.aemeasurable, covariance_linear_noise hE W W]
  simp_rw [sq]

/-- Left and right orthogonal transformations preserve zero mean, common variance `s`, and zero
pairwise covariance of random matrix noise. -/
theorem isUncorrelatedNoise_orthogonal_transform {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {E : Ω → Matrix (Fin n) (Fin m) ℝ} {s : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : IsUncorrelatedNoise E s P)
    {U : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin m) ℝ) :
    IsUncorrelatedNoise (fun ω ↦ Uᵀ * E ω * V) s P := by
  have hUU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hU
  have hVV : Vᵀ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hV
  have hentry : ∀ (a : Fin n) (b : Fin m),
      (fun ω ↦ (Uᵀ * E ω * V) a b) =
        fun ω ↦ ∑ p : Fin n, ∑ q : Fin m, (U p a * V q b) * E ω p q := by
    intro a b
    ext ω
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hinner : ∀ (a c : Fin n) (b d : Fin m),
      ∑ p : Fin n, ∑ q : Fin m, (U p a * V q b) * (U p c * V q d) =
        (if a = c then 1 else 0) * (if b = d then 1 else 0) := by
    intro a c b d
    have hfac : ∑ p : Fin n, ∑ q : Fin m, (U p a * V q b) * (U p c * V q d) =
        (∑ p : Fin n, U p a * U p c) * (∑ q : Fin m, V q b * V q d) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hfac]
    have h1 : ∑ p : Fin n, U p a * U p c = if a = c then 1 else 0 := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M a c) hUU
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    have h2 : ∑ q : Fin m, V q b * V q d = if b = d then 1 else 0 := by
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M b d) hVV
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    rw [h1, h2]
  rw [isUncorrelatedNoise_iff]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [hentry a b]
    exact memLp_linear_noise hE (Matrix.of fun r t ↦ U r a * V t b)
  · rw [hentry a b]
    exact integral_linear_noise hE (Matrix.of fun r t ↦ U r a * V t b)
  · have hvar := variance_linear_noise hE (Matrix.of fun r t ↦ U r a * V t b)
    simp only [Matrix.of_apply] at hvar
    rw [hentry a b, hvar]
    have hsq := hinner a a b b
    simp_rw [sq]
    simpa using congrArg (s * ·) hsq
  · have hcov := covariance_linear_noise hE (Matrix.of fun r t ↦ U r p.1 * V t p.2)
      (Matrix.of fun r t ↦ U r q.1 * V t q.2)
    simp only [Matrix.of_apply] at hcov
    rw [hentry p.1 p.2, hentry q.1 q.2, hcov]
    have hprod := hinner p.1 q.1 p.2 q.2
    have hne : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)
    rw [hprod]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hne ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

/-! ### Exact DMD Error Mean and Variance (`Eq:exactVar`) -/

private lemma rectDiagMatrix_pinv {n m : ℕ} (σ : Fin (min n m) → ℝ) :
    (Matrix.rectDiagMatrix σ).pinv =
      Matrix.of fun (j : Fin m) (i : Fin n) ↦
        if h : i.1 = j.1 then (σ ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩)⁻¹ else 0 := by
  let S : Matrix (Fin n) (Fin m) ℝ := Matrix.rectDiagMatrix σ
  let T : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun j i ↦ if h : i.1 = j.1 then (σ ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩)⁻¹ else 0
  have hST : S * T = Matrix.of fun (i k : Fin n) ↦
      if h : i = k ∧ i.1 < m then
        σ ⟨i.1, Nat.lt_min.2 ⟨i.2, h.2⟩⟩ * (σ ⟨i.1, Nat.lt_min.2 ⟨i.2, h.2⟩⟩)⁻¹
      else 0 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hi : i.1 < m
    · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · by_cases hik : i = k
        · subst hik
          simp [S, T, Matrix.rectDiagMatrix_apply, hi]
        · have hne : k.1 ≠ i.1 := fun h ↦ hik (Fin.ext h.symm)
          simp [S, T, Matrix.rectDiagMatrix_apply, hik, hne]
      · intro j _ hj
        have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [S, Matrix.rectDiagMatrix_apply, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hcond : ¬(i = k ∧ i.1 < m) := fun h ↦ hi h.2
      rw [dite_eq_right hcond]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : i.1 ≠ j.1 := fun h ↦ hi (h ▸ j.2)
      simp [S, Matrix.rectDiagMatrix_apply, hne]
  have hTS : T * S = Matrix.of fun (j l : Fin m) ↦
      if h : j = l ∧ j.1 < n then
        (σ ⟨j.1, Nat.lt_min.2 ⟨h.2, j.2⟩⟩)⁻¹ * σ ⟨j.1, Nat.lt_min.2 ⟨h.2, j.2⟩⟩
      else 0 := by
    ext j l
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hj : j.1 < n
    · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · by_cases hjl : j = l
        · subst hjl
          simp [S, T, Matrix.rectDiagMatrix_apply, hj]
        · have hne : j.1 ≠ l.1 := fun h ↦ hjl (Fin.ext h)
          simp [S, T, Matrix.rectDiagMatrix_apply, hjl, hne]
      · intro i _ hi
        have hne : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
        simp [T, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hcond : ¬(j = l ∧ j.1 < n) := fun h ↦ hj h.2
      rw [dite_eq_right hcond]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : i.1 ≠ j.1 := fun h ↦ hj (h ▸ i.2)
      simp [T, hne]
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rw [hST, Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases hij : i.1 = j.1
      · simp only [Matrix.of_apply, true_and, Matrix.rectDiagMatrix_apply, hij, j.2, dite_true]
        by_cases h0 : σ ⟨j.1, Nat.lt_min.2 ⟨hij ▸ i.2, j.2⟩⟩ = 0
        · simp [h0]
        · field_simp [h0]
      · simp [Matrix.rectDiagMatrix_apply, hij]
    · intro k _ hk
      simp [Matrix.of_apply, hk.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · ext j i
    rw [hTS, Matrix.mul_apply, Finset.sum_eq_single j]
    · by_cases hij : i.1 = j.1
      · have hj : j.1 < n := hij ▸ i.2
        simp only [Matrix.of_apply, true_and, hj, dite_true, hij]
        by_cases h0 : σ ⟨j.1, Nat.lt_min.2 ⟨hj, j.2⟩⟩ = 0
        · simp [h0]
        · field_simp [h0]
      · simp [hij]
    · intro l _ hl
      simp [Matrix.of_apply, hl.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hST, Matrix.IsHermitian]
    ext i k
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    by_cases hik : i = k
    · subst hik; rfl
    · have hki : k ≠ i := Ne.symm hik
      simp [hik, hki]
  · rw [hTS, Matrix.IsHermitian]
    ext j l
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    by_cases hjl : j = l
    · subst hjl; rfl
    · have hlj : l ≠ j := Ne.symm hjl
      simp [hjl, hlj]

/-- Entrywise expansion of `exactDMD Y X` in the SVD coordinates `Z = Uᵀ * Y * V`. -/
theorem exactDMD_svd_apply {n m : ℕ}
    {X Y : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    {σ : Fin (min n m) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (hX : X = U * Matrix.rectDiagMatrix σ * Vᴴ) (i j : Fin n) :
    exactDMD Y X i j =
      ∑ a : Fin n, ∑ b : Fin m,
        (if hb : b.1 < n then
          U i a * U j ⟨b.1, hb⟩ * (σ ⟨b.1, Nat.lt_min.2 ⟨hb, b.2⟩⟩)⁻¹
        else 0) * (Uᵀ * Y * V) a b := by
  have hUU : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hU
  have hrew : exactDMD Y X = U * ((Uᵀ * Y * V) * (Matrix.rectDiagMatrix σ).pinv) * Uᵀ := by
    rw [exactDMD_eq_svd hU hV hX, Matrix.conjTranspose_eq_transpose_of_trivial]
    calc
      Y * V * (Matrix.rectDiagMatrix σ).pinv * Uᵀ
        = (U * Uᵀ) * (Y * V * (Matrix.rectDiagMatrix σ).pinv * Uᵀ) := by rw [hUU, Matrix.one_mul]
      _ = U * ((Uᵀ * Y * V) * (Matrix.rectDiagMatrix σ).pinv) * Uᵀ := by
        simp only [Matrix.mul_assoc]
  rw [hrew, rectDiagMatrix_pinv]
  generalize Uᵀ * Y * V = Z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have hinner : ∀ k : Fin n,
      (∑ a : Fin n, U i a *
        ∑ b : Fin m, Z a b *
          if h : k.1 = b.1 then (σ ⟨k.1, Nat.lt_min.2 ⟨k.2, h ▸ b.2⟩⟩)⁻¹ else 0) * U j k =
      ∑ a : Fin n, ∑ b : Fin m,
        (if h : k.1 = b.1 then
          U i a * U j k * (σ ⟨k.1, Nat.lt_min.2 ⟨k.2, h ▸ b.2⟩⟩)⁻¹ * Z a b
        else 0) := by
    intro k
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b.1 < n
  · rw [Finset.sum_eq_single ⟨b.1, hb⟩]
    · simp [hb]
    · intro k _ hk
      have hne : k.1 ≠ b.1 := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hb, zero_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : k.1 ≠ b.1 := fun h ↦ hb (h ▸ k.2)
    simp [hne]

/-- Exact DMD is unbiased under zero-mean uncorrelated noise on `Y` (Appendix B.2). -/
theorem integral_exactDMD_noise {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} {E : Ω → Matrix (Fin n) (Fin m) ℝ}
    {s : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : IsUncorrelatedNoise E s P)
    {U : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    {σ : Fin (min n m) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (hX : X = U * Matrix.rectDiagMatrix σ * Vᴴ) (i j : Fin n) :
    ∫ ω, exactDMD (E ω) X i j ∂P = 0 := by
  have hZ := isUncorrelatedNoise_orthogonal_transform hE hU hV
  let W : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun a b ↦
    if hb : b.1 < n then U i a * U j ⟨b.1, hb⟩ * (σ ⟨b.1, Nat.lt_min.2 ⟨hb, b.2⟩⟩)⁻¹ else 0
  have hfun : (fun ω ↦ exactDMD (E ω) X i j) =
      fun ω ↦ ∑ a : Fin n, ∑ b : Fin m, W a b * (Uᵀ * E ω * V) a b := by
    ext ω
    exact exactDMD_svd_apply hU hV hX i j
  rw [hfun]
  exact integral_linear_noise hZ W

/-- Exact DMD entrywise noise variance (`Eq:exactVar`, Appendix B.2):
`Var[exactDMD (E ·) X i j; P] = s * ∑ k : Fin (min n m), U j k ^ 2 / σ k ^ 2`. -/
theorem variance_exactDMD_noise {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} {E : Ω → Matrix (Fin n) (Fin m) ℝ}
    {s : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : IsUncorrelatedNoise E s P)
    {U : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    {σ : Fin (min n m) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (hX : X = U * Matrix.rectDiagMatrix σ * Vᴴ) (i j : Fin n) :
    Var[fun ω ↦ exactDMD (E ω) X i j; P] =
      s * ∑ k : Fin (min n m),
        U j ⟨k.1, lt_of_lt_of_le k.2 (min_le_left n m)⟩ ^ 2 / σ k ^ 2 := by
  have hZ := isUncorrelatedNoise_orthogonal_transform hE hU hV
  have hUU : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hU
  have hrow : ∑ a : Fin n, U i a ^ 2 = 1 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i i) hUU
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using h
  let W : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun a b ↦
    if hb : b.1 < n then U i a * U j ⟨b.1, hb⟩ * (σ ⟨b.1, Nat.lt_min.2 ⟨hb, b.2⟩⟩)⁻¹ else 0
  have hfun : (fun ω ↦ exactDMD (E ω) X i j) =
      fun ω ↦ ∑ a : Fin n, ∑ b : Fin m, W a b * (Uᵀ * E ω * V) a b := by
    ext ω
    exact exactDMD_svd_apply hU hV hX i j
  rw [hfun, variance_linear_noise hZ W]
  congr 1
  have hfactor : ∑ a : Fin n, ∑ b : Fin m, W a b ^ 2 =
      (∑ a : Fin n, U i a ^ 2) *
        ∑ b : Fin m,
          if hb : b.1 < n then
            U j ⟨b.1, hb⟩ ^ 2 / σ ⟨b.1, Nat.lt_min.2 ⟨hb, b.2⟩⟩ ^ 2
          else 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [W, Matrix.of_apply]
    split_ifs with hb
    · rw [div_eq_mul_inv, mul_pow, mul_pow, inv_pow]
      ring
    · simp
  rw [hfactor, hrow, one_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin m ↦ b.1 < n)]
  have hzero : ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ ¬ b.1 < n),
      (if hb : b.1 < n then
        U j ⟨b.1, hb⟩ ^ 2 / σ ⟨b.1, Nat.lt_min.2 ⟨hb, b.2⟩⟩ ^ 2
      else 0) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ dite_eq_right (Finset.mem_filter.mp hb).2
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun b hb ↦ ⟨b.1, Nat.lt_min.2 ⟨(Finset.mem_filter.mp hb).2, b.2⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro b₁ _ b₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin (min n m) → ℕ) h)
  · intro k _
    refine ⟨⟨k.1, lt_of_lt_of_le k.2 (min_le_right n m)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le k.2 (min_le_left n m)⟩,
      Fin.ext rfl⟩
  · intro b hb
    have hlt : b.1 < n := (Finset.mem_filter.mp hb).2
    simp [hlt]

/-! ### Truncated Symmetric piDMD Variance (`Eq:symmetricVar`) and Lemma `NoiseLemma` -/

/-- Sedrakyan's inequality (Engel form of Cauchy–Schwarz) for two terms: for `c > 0` and `d > 0`,
`(a + b) ^ 2 / (c + d) ≤ a ^ 2 / c + b ^ 2 / d`. -/
theorem sedrakyan_two {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (a + b) ^ 2 / (c + d) ≤ a ^ 2 / c + b ^ 2 / d := by
  have hcd : 0 < c + d := add_pos hc hd
  rw [div_add_div _ _ hc.ne' hd.ne', div_le_div_iff₀ hcd (mul_pos hc hd)]
  have hsq : 0 ≤ (a * d - b * c) ^ 2 := sq_nonneg _
  nlinarith

private lemma padS_symm_sq_pair (a b c : ℝ) :
    (c * b / (a ^ 2 + b ^ 2)) ^ 2 + (c * a / (b ^ 2 + a ^ 2)) ^ 2 = c ^ 2 / (a ^ 2 + b ^ 2) := by
  by_cases h : a ^ 2 + b ^ 2 = 0
  · have h' : b ^ 2 + a ^ 2 = 0 := by linarith
    simp [h, h']
  · have h' : b ^ 2 + a ^ 2 ≠ 0 := by intro h0; exact h (by linarith)
    field_simp [h, h']
    ring

private lemma truncatedHermitianPiDMD_apply_eq_linear {n m r : ℕ} (hr : r ≤ min n m)
    (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min n m) → ℝ) (Y : Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    let incl : Fin r → Fin n := Fin.castLE (hr.trans (min_le_left n m))
    let U_r : Matrix (Fin n) (Fin r) ℝ := U.submatrix id incl
    let σ_r : Fin (min r m) → ℝ :=
      fun k ↦ σ ⟨k.1, lt_of_lt_of_le (lt_of_lt_of_le k.2 (min_le_left r m)) hr⟩
    truncatedHermitianPiDMD U_r (hermitianProcrustesL σ_r (U_rᴴ * Y * V)) i j =
      ∑ a : Fin n, ∑ b : Fin m,
        (if h : a.1 < r ∧ b.1 < r then
          (U i a * U j ⟨b.1, lt_of_lt_of_le h.2 (hr.trans (min_le_left n m))⟩ +
            U i ⟨b.1, lt_of_lt_of_le h.2 (hr.trans (min_le_left n m))⟩ * U j a) *
            σ ⟨b.1, lt_of_lt_of_le h.2 hr⟩ /
            (σ ⟨a.1, lt_of_lt_of_le h.1 hr⟩ ^ 2 + σ ⟨b.1, lt_of_lt_of_le h.2 hr⟩ ^ 2)
        else 0) * (Uᵀ * Y * V) a b := by
  intro incl U_r σ_r
  let Z : Matrix (Fin n) (Fin m) ℝ := Uᵀ * Y * V
  have hC : ∀ (k : Fin r) (l : Fin m), (U_rᵀ * Y * V) k l = Z (incl k) l := by
    intro k l
    simp [Z, U_r, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  have hrm : r ≤ m := hr.trans (min_le_right n m)
  have hrn : r ≤ n := hr.trans (min_le_left n m)
  have hL : ∀ k l : Fin r,
      hermitianProcrustesL σ_r (U_rᴴ * Y * V) k l =
        (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ * Z (incl l) ⟨k.1, lt_of_lt_of_le k.2 hrm⟩ +
         σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ * Z (incl k) ⟨l.1, lt_of_lt_of_le l.2 hrm⟩) /
          (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2) := by
    intro k l
    have hk : k.1 < m := lt_of_lt_of_le k.2 hrm
    have hl : l.1 < m := lt_of_lt_of_le l.2 hrm
    rw [hermitianProcrustesL_apply_of_lt σ_r _ hk hl]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial,
      RCLike.ofReal_real_eq_id, id_eq, hC, σ_r]
  have hA : truncatedHermitianPiDMD U_r (hermitianProcrustesL σ_r (U_rᴴ * Y * V)) i j =
      ∑ k : Fin r, ∑ l : Fin r,
        U i (incl k) * U j (incl l) * hermitianProcrustesL σ_r (U_rᴴ * Y * V) k l := by
    rw [truncatedHermitianPiDMD_def]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_apply, U_r, Matrix.submatrix_apply, id_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hA]
  simp_rw [hL]
  have hsplit :
      ∑ k : Fin r, ∑ l : Fin r,
        U i (incl k) * U j (incl l) *
          ((σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ * Z (incl l) ⟨k.1, lt_of_lt_of_le k.2 hrm⟩ +
            σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ * Z (incl k) ⟨l.1, lt_of_lt_of_le l.2 hrm⟩) /
            (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2)) =
      ∑ k : Fin r, ∑ l : Fin r,
        ((U i (incl k) * U j (incl l) + U i (incl l) * U j (incl k)) *
          σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ /
          (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2)) *
          Z (incl k) ⟨l.1, lt_of_lt_of_le l.2 hrm⟩ := by
    have hsep : ∀ k l : Fin r,
        U i (incl k) * U j (incl l) *
          ((σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ * Z (incl l) ⟨k.1, lt_of_lt_of_le k.2 hrm⟩ +
            σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ * Z (incl k) ⟨l.1, lt_of_lt_of_le l.2 hrm⟩) /
            (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2)) =
        (U i (incl k) * U j (incl l) * σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ /
          (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2)) *
          Z (incl l) ⟨k.1, lt_of_lt_of_le k.2 hrm⟩ +
        (U i (incl k) * U j (incl l) * σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ /
          (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2)) *
          Z (incl k) ⟨l.1, lt_of_lt_of_le l.2 hrm⟩ := by
      intro k l; ring
    simp_rw [hsep, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun k l : Fin r ↦
      (U i (incl k) * U j (incl l) * σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ /
        (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2)) *
        Z (incl l) ⟨k.1, lt_of_lt_of_le k.2 hrm⟩)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [add_comm (σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2)]
    ring
  rw [hsplit]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n ↦ a.1 < r)]
  have hzero_a : ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ ¬ a.1 < r),
      ∑ b : Fin m,
        (if h : a.1 < r ∧ b.1 < r then
          (U i a * U j ⟨b.1, lt_of_lt_of_le h.2 hrn⟩ +
            U i ⟨b.1, lt_of_lt_of_le h.2 hrn⟩ * U j a) *
            σ ⟨b.1, lt_of_lt_of_le h.2 hr⟩ /
            (σ ⟨a.1, lt_of_lt_of_le h.1 hr⟩ ^ 2 + σ ⟨b.1, lt_of_lt_of_le h.2 hr⟩ ^ 2)
        else 0) * Z a b = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hnot : ¬(a.1 < r ∧ b.1 < r) := fun h ↦ (Finset.mem_filter.mp ha).2 h.1
    simp [hnot]
  rw [hzero_a, add_zero]
  refine Finset.sum_bij (fun a ha ↦ (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin r))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ _ a₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
  · intro k _
    exact ⟨incl k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩
  · intro a ha
    have ha' : a.1 < r := (Finset.mem_filter.mp ha).2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin m ↦ b.1 < r)]
    have hzero_b : ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ ¬ b.1 < r),
        (if h : a.1 < r ∧ b.1 < r then
          (U i a * U j ⟨b.1, lt_of_lt_of_le h.2 hrn⟩ +
            U i ⟨b.1, lt_of_lt_of_le h.2 hrn⟩ * U j a) *
            σ ⟨b.1, lt_of_lt_of_le h.2 hr⟩ /
            (σ ⟨a.1, lt_of_lt_of_le h.1 hr⟩ ^ 2 + σ ⟨b.1, lt_of_lt_of_le h.2 hr⟩ ^ 2)
        else 0) * Z a b = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hnot : ¬(a.1 < r ∧ b.1 < r) := fun h ↦ (Finset.mem_filter.mp hb).2 h.2
      simp [hnot]
    rw [hzero_b, add_zero]
    refine Finset.sum_bij (fun b hb ↦ (⟨b.1, (Finset.mem_filter.mp hb).2⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro b₁ _ b₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
    · intro l _
      exact ⟨⟨l.1, lt_of_lt_of_le l.2 hrm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, Fin.ext rfl⟩
    · intro b hb
      have hb' : b.1 < r := (Finset.mem_filter.mp hb).2
      have hcond : a.1 < r ∧ b.1 < r := ⟨ha', hb'⟩
      simp [hcond, incl, Z]

/-- Truncated rank-`r` symmetric piDMD is unbiased under zero-mean uncorrelated noise on `Y`
(Appendix B.2). -/
theorem integral_truncatedHermitianPiDMD_noise {Ω : Type*} [MeasurableSpace Ω] {n m r : ℕ}
    (hr : r ≤ min n m)
    {E : Ω → Matrix (Fin n) (Fin m) ℝ} {s : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : IsUncorrelatedNoise E s P)
    {U : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    (σ : Fin (min n m) → ℝ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (i j : Fin n) :
    let incl : Fin r → Fin n := Fin.castLE (hr.trans (min_le_left n m))
    let U_r : Matrix (Fin n) (Fin r) ℝ := U.submatrix id incl
    let σ_r : Fin (min r m) → ℝ :=
      fun k ↦ σ ⟨k.1, lt_of_lt_of_le (lt_of_lt_of_le k.2 (min_le_left r m)) hr⟩
    ∫ ω, truncatedHermitianPiDMD U_r (hermitianProcrustesL σ_r (U_rᴴ * E ω * V)) i j ∂P = 0 := by
  intro incl U_r σ_r
  have hZ := isUncorrelatedNoise_orthogonal_transform hE hU hV
  let W : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun a b ↦
    if h : a.1 < r ∧ b.1 < r then
      (U i a * U j ⟨b.1, lt_of_lt_of_le h.2 (hr.trans (min_le_left n m))⟩ +
        U i ⟨b.1, lt_of_lt_of_le h.2 (hr.trans (min_le_left n m))⟩ * U j a) *
        σ ⟨b.1, lt_of_lt_of_le h.2 hr⟩ /
        (σ ⟨a.1, lt_of_lt_of_le h.1 hr⟩ ^ 2 + σ ⟨b.1, lt_of_lt_of_le h.2 hr⟩ ^ 2)
    else 0
  have hfun :
      (fun ω ↦ truncatedHermitianPiDMD U_r (hermitianProcrustesL σ_r (U_rᴴ * E ω * V)) i j) =
      fun ω ↦ ∑ a : Fin n, ∑ b : Fin m, W a b * (Uᵀ * E ω * V) a b := by
    ext ω
    exact truncatedHermitianPiDMD_apply_eq_linear hr U V σ (E ω) i j
  rw [hfun]
  exact integral_linear_noise hZ W

/-- Entrywise variance of the rank-`r` truncated symmetric piDMD operator (`Eq:symmetricVar`,
Appendix B.2):
`Var[A_r(·) i j; P] = s * ((1 / 2) * ∑ k : Fin r, ∑ l : Fin r,
(U i k * U j l + U i l * U j k) ^ 2 / (σ k ^ 2 + σ l ^ 2))`. -/
theorem variance_truncatedHermitianPiDMD_noise {Ω : Type*} [MeasurableSpace Ω] {n m r : ℕ}
    (hr : r ≤ min n m)
    {E : Ω → Matrix (Fin n) (Fin m) ℝ} {s : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : IsUncorrelatedNoise E s P)
    {U : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    (σ : Fin (min n m) → ℝ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (i j : Fin n) :
    let incl : Fin r → Fin n := Fin.castLE (hr.trans (min_le_left n m))
    let U_r : Matrix (Fin n) (Fin r) ℝ := U.submatrix id incl
    let σ_r : Fin (min r m) → ℝ :=
      fun k ↦ σ ⟨k.1, lt_of_lt_of_le (lt_of_lt_of_le k.2 (min_le_left r m)) hr⟩
    Var[fun ω ↦ truncatedHermitianPiDMD U_r
        (hermitianProcrustesL σ_r (U_rᴴ * E ω * V)) i j; P] =
      s * ((1 / 2 : ℝ) * ∑ k : Fin r, ∑ l : Fin r,
        (U i (incl k) * U j (incl l) + U i (incl l) * U j (incl k)) ^ 2 /
          (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2)) := by
  intro incl U_r σ_r
  have hZ := isUncorrelatedNoise_orthogonal_transform hE hU hV
  have hrn : r ≤ n := hr.trans (min_le_left n m)
  have hrm : r ≤ m := hr.trans (min_le_right n m)
  let W : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun a b ↦
    if h : a.1 < r ∧ b.1 < r then
      (U i a * U j ⟨b.1, lt_of_lt_of_le h.2 hrn⟩ +
        U i ⟨b.1, lt_of_lt_of_le h.2 hrn⟩ * U j a) *
        σ ⟨b.1, lt_of_lt_of_le h.2 hr⟩ /
        (σ ⟨a.1, lt_of_lt_of_le h.1 hr⟩ ^ 2 + σ ⟨b.1, lt_of_lt_of_le h.2 hr⟩ ^ 2)
    else 0
  have hfun :
      (fun ω ↦ truncatedHermitianPiDMD U_r (hermitianProcrustesL σ_r (U_rᴴ * E ω * V)) i j) =
      fun ω ↦ ∑ a : Fin n, ∑ b : Fin m, W a b * (Uᵀ * E ω * V) a b := by
    ext ω
    exact truncatedHermitianPiDMD_apply_eq_linear hr U V σ (E ω) i j
  rw [hfun, variance_linear_noise hZ W]
  congr 1
  have hred : ∑ a : Fin n, ∑ b : Fin m, W a b ^ 2 =
      ∑ k : Fin r, ∑ l : Fin r,
        ((U i (incl k) * U j (incl l) + U i (incl l) * U j (incl k)) *
          σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ /
          (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2)) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n ↦ a.1 < r)]
    have hzero_a : ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ ¬ a.1 < r),
        ∑ b : Fin m, W a b ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hnot : ¬(a.1 < r ∧ b.1 < r) := fun h ↦ (Finset.mem_filter.mp ha).2 h.1
      simp [W, hnot]
    rw [hzero_a, add_zero]
    refine Finset.sum_bij (fun a ha ↦ (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ _ a₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
    · intro k _
      exact ⟨incl k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩
    · intro a ha
      have ha' : a.1 < r := (Finset.mem_filter.mp ha).2
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin m ↦ b.1 < r)]
      have hzero_b : ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ ¬ b.1 < r), W a b ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hnot : ¬(a.1 < r ∧ b.1 < r) := fun h ↦ (Finset.mem_filter.mp hb).2 h.2
        simp [W, hnot]
      rw [hzero_b, add_zero]
      refine Finset.sum_bij (fun b hb ↦ (⟨b.1, (Finset.mem_filter.mp hb).2⟩ : Fin r))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro b₁ _ b₂ _ h
        exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
      · intro l _
        exact ⟨⟨l.1, lt_of_lt_of_le l.2 hrm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, Fin.ext rfl⟩
      · intro b hb
        have hb' : b.1 < r := (Finset.mem_filter.mp hb).2
        have hcond : a.1 < r ∧ b.1 < r := ⟨ha', hb'⟩
        simp [W, hcond, incl]
  rw [hred]
  let f : Fin r → Fin r → ℝ := fun k l ↦
    ((U i (incl k) * U j (incl l) + U i (incl l) * U j (incl k)) *
      σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ /
      (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2)) ^ 2
  have hsym : 2 * ∑ k : Fin r, ∑ l : Fin r, f k l =
      ∑ k : Fin r, ∑ l : Fin r, (f k l + f l k) := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun k l ↦ f l k), two_mul]
  have hpair : ∀ k l : Fin r,
      f k l + f l k =
        (U i (incl k) * U j (incl l) + U i (incl l) * U j (incl k)) ^ 2 /
          (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2) := by
    intro k l
    have hcomm : U i (incl l) * U j (incl k) + U i (incl k) * U j (incl l) =
        U i (incl k) * U j (incl l) + U i (incl l) * U j (incl k) := add_comm _ _
    dsimp only [f]
    rw [hcomm]
    exact padS_symm_sq_pair (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩) (σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩)
      (U i (incl k) * U j (incl l) + U i (incl l) * U j (incl k))
  have hdouble : 2 * ∑ k : Fin r, ∑ l : Fin r, f k l =
      ∑ k : Fin r, ∑ l : Fin r,
        (U i (incl k) * U j (incl l) + U i (incl l) * U j (incl k)) ^ 2 /
          (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2) := by
    rw [hsym]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hpair k l
  linarith

/-- Lemma `NoiseLemma` (Appendix B.2) for the rank-`r` truncated symmetric piDMD operator:
under zero-mean uncorrelated noise on `Y`, if the leading `r` singular values `σ_k` (`k < r`) are
nonzero, then every entry of the rank-`r` truncated symmetric piDMD estimator has variance at most
the variance of the corresponding entry of the exact DMD estimator. -/
theorem variance_truncatedHermitianPiDMD_le_exactDMD {Ω : Type*} [MeasurableSpace Ω] {n m r : ℕ}
    (hr : r ≤ min n m)
    {X : Matrix (Fin n) (Fin m) ℝ} {E : Ω → Matrix (Fin n) (Fin m) ℝ}
    {s : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : IsUncorrelatedNoise E s P)
    {U : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    {σ : Fin (min n m) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (hX : X = U * Matrix.rectDiagMatrix σ * Vᴴ)
    (hσ : ∀ k : Fin r, σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ≠ 0)
    (i j : Fin n) :
    let incl : Fin r → Fin n := Fin.castLE (hr.trans (min_le_left n m))
    let U_r : Matrix (Fin n) (Fin r) ℝ := U.submatrix id incl
    let σ_r : Fin (min r m) → ℝ :=
      fun k ↦ σ ⟨k.1, lt_of_lt_of_le (lt_of_lt_of_le k.2 (min_le_left r m)) hr⟩
    Var[fun ω ↦ truncatedHermitianPiDMD U_r
        (hermitianProcrustesL σ_r (U_rᴴ * E ω * V)) i j; P] ≤
      Var[fun ω ↦ exactDMD (E ω) X i j; P] := by
  intro incl U_r σ_r
  by_cases hr0 : r = 0
  · subst hr0
    rw [variance_truncatedHermitianPiDMD_noise hr hE σ hU hV i j]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact variance_nonneg _ _
  · have hpos_r : 0 < r := Nat.pos_of_ne_zero hr0
    have hpos_n : 0 < n := lt_of_lt_of_le hpos_r (hr.trans (min_le_left n m))
    have hpos_m : 0 < m := lt_of_lt_of_le hpos_r (hr.trans (min_le_right n m))
    have hs_nn : 0 ≤ s := by
      have hvar := (isUncorrelatedNoise_iff.mp hE).2.2.1 ⟨0, hpos_n⟩ ⟨0, hpos_m⟩
      rw [← hvar]
      exact variance_nonneg _ _
    rw [variance_truncatedHermitianPiDMD_noise hr hE σ hU hV i j,
      variance_exactDMD_noise hE hU hV hX i j]
    refine mul_le_mul_of_nonneg_left ?_ hs_nn
    have hsed :
        (1 / 2 : ℝ) * ∑ k : Fin r, ∑ l : Fin r,
          (U i (incl k) * U j (incl l) + U i (incl l) * U j (incl k)) ^ 2 /
            (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2) ≤
        (1 / 2 : ℝ) * ∑ k : Fin r, ∑ l : Fin r,
          (U i (incl k) ^ 2 * U j (incl l) ^ 2 / σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2 +
           U i (incl l) ^ 2 * U j (incl k) ^ 2 / σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
      have hcl : 0 < σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2 := sq_pos_of_ne_zero (hσ l)
      have hdk : 0 < σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 := sq_pos_of_ne_zero (hσ k)
      have h := sedrakyan_two (a := U i (incl k) * U j (incl l))
        (b := U i (incl l) * U j (incl k)) hcl hdk
      rw [add_comm (σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2), mul_pow, mul_pow] at h
      exact h
    have hswap :
        (1 / 2 : ℝ) * ∑ k : Fin r, ∑ l : Fin r,
          (U i (incl k) ^ 2 * U j (incl l) ^ 2 / σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2 +
           U i (incl l) ^ 2 * U j (incl k) ^ 2 / σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2) =
        (∑ k : Fin r, U i (incl k) ^ 2) *
          ∑ l : Fin r, U j (incl l) ^ 2 / σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun k l : Fin r ↦
        U i (incl l) ^ 2 * U j (incl k) ^ 2 / σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2)]
      rw [← two_mul, ← mul_assoc]
      norm_num
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hUU : U * Uᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hU
    have hrow_eq : ∑ a : Fin n, U i a ^ 2 = 1 := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i i) hUU
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using h
    have hrow_le : ∑ k : Fin r, U i (incl k) ^ 2 ≤ 1 := by
      rw [← hrow_eq]
      have hsub : ∑ k : Fin r, U i (incl k) ^ 2 =
          ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < r), U i a ^ 2 := by
        symm
        refine Finset.sum_bij (fun a ha ↦ (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin r))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
        · intro k _; exact ⟨incl k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩
        · intro a ha; simp [incl]
      rw [hsub]
      exact Finset.sum_le_univ_sum_of_nonneg fun a ↦ sq_nonneg _
    have hsum_r_le :
        ∑ l : Fin r, U j (incl l) ^ 2 / σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2 ≤
          ∑ k : Fin (min n m),
            U j ⟨k.1, lt_of_lt_of_le k.2 (min_le_left n m)⟩ ^ 2 / σ k ^ 2 := by
      have hsub :
          ∑ l : Fin r, U j (incl l) ^ 2 / σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2 =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (min n m) ↦ k.1 < r),
            U j ⟨k.1, lt_of_lt_of_le k.2 (min_le_left n m)⟩ ^ 2 / σ k ^ 2 := by
        symm
        refine Finset.sum_bij (fun k hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin r))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
        · intro l _
          exact ⟨⟨l.1, lt_of_lt_of_le l.2 hr⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, Fin.ext rfl⟩
        · intro k hk; simp [incl]
      rw [hsub]
      exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ l : Fin r, U j (incl l) ^ 2 / σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2 :=
      Finset.sum_nonneg fun l _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
    calc
      (1 / 2 : ℝ) * ∑ k : Fin r, ∑ l : Fin r,
          (U i (incl k) * U j (incl l) + U i (incl l) * U j (incl k)) ^ 2 /
            (σ ⟨k.1, lt_of_lt_of_le k.2 hr⟩ ^ 2 + σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2)
        ≤ (∑ k : Fin r, U i (incl k) ^ 2) *
            ∑ l : Fin r, U j (incl l) ^ 2 / σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2 := by
          rw [← hswap]; exact hsed
      _ ≤ 1 * ∑ l : Fin r, U j (incl l) ^ 2 / σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2 :=
          mul_le_mul_of_nonneg_right hrow_le hsum_nn
      _ = ∑ l : Fin r, U j (incl l) ^ 2 / σ ⟨l.1, lt_of_lt_of_le l.2 hr⟩ ^ 2 := one_mul _
      _ ≤ ∑ k : Fin (min n m),
            U j ⟨k.1, lt_of_lt_of_le k.2 (min_le_left n m)⟩ ^ 2 / σ k ^ 2 := hsum_r_le

/-- Full-row-rank specialization of Lemma `NoiseLemma`: when `n ≤ m` and all `n` singular values
of `X` are nonzero, the full symmetric piDMD operator `hermitianPiDMD U V σ (E ω)` agrees with
the rank-`n` truncated model, so its entrywise variance is bounded above by the exact DMD
entrywise variance. -/
theorem variance_hermitianPiDMD_le_exactDMD_of_fullRowRank {Ω : Type*} [MeasurableSpace Ω]
    {n m : ℕ} (hnm : n ≤ m)
    {X : Matrix (Fin n) (Fin m) ℝ} {E : Ω → Matrix (Fin n) (Fin m) ℝ}
    {s : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : IsUncorrelatedNoise E s P)
    {U : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    {σ : Fin (min n m) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (hX : X = U * Matrix.rectDiagMatrix σ * Vᴴ)
    (hσ : ∀ k : Fin n, σ ⟨k.1, lt_of_lt_of_le k.2 (le_min le_rfl hnm)⟩ ≠ 0)
    (i j : Fin n) :
    Var[fun ω ↦ hermitianPiDMD U V σ (E ω) i j; P] ≤
      Var[fun ω ↦ exactDMD (E ω) X i j; P] := by
  have hr : n ≤ min n m := le_min le_rfl hnm
  have heq : ∀ ω, hermitianPiDMD U V σ (E ω) =
      truncatedHermitianPiDMD (U.submatrix id (Fin.castLE (hr.trans (min_le_left n m))))
        (hermitianProcrustesL
          (fun k : Fin (min n m) ↦
            σ ⟨k.1, lt_of_lt_of_le (lt_of_lt_of_le k.2 (min_le_left n m)) hr⟩)
          ((U.submatrix id (Fin.castLE (hr.trans (min_le_left n m))))ᴴ * E ω * V)) := by
    intro ω
    have hUsub : U.submatrix id (Fin.castLE (hr.trans (min_le_left n m))) = U := by
      ext a b; simp [Matrix.submatrix_apply]
    have hσsub : (fun k : Fin (min n m) ↦
        σ ⟨k.1, lt_of_lt_of_le (lt_of_lt_of_le k.2 (min_le_left n m)) hr⟩) = σ := by
      ext k; rfl
    rw [hUsub, hσsub, hermitianPiDMD_def, truncatedHermitianPiDMD_def]
  simp_rw [heq]
  exact variance_truncatedHermitianPiDMD_le_exactDMD hr hE hU hV hX hσ i j

/-! ### Exact Full-SVD Variance Decomposition for Untruncated Symmetric piDMD -/

/-- Padded singular value vector on `Fin n`, extending `σ : Fin (min n m) → ℝ` by zero for
indices `k ≥ m`. -/
def paddedSingularValue {n m : ℕ} (σ : Fin (min n m) → ℝ) (k : Fin n) : ℝ :=
  if hk : k.1 < m then σ ⟨k.1, Nat.lt_min.2 ⟨k.2, hk⟩⟩ else 0

/-- Definitional unfolding of `paddedSingularValue`. -/
theorem paddedSingularValue_def {n m : ℕ} (σ : Fin (min n m) → ℝ) :
    paddedSingularValue σ =
      fun k : Fin n ↦ if hk : k.1 < m then σ ⟨k.1, Nat.lt_min.2 ⟨k.2, hk⟩⟩ else 0 := by
  rfl

/-- Evaluation of `paddedSingularValue`. -/
@[simp]
theorem paddedSingularValue_apply {n m : ℕ} (σ : Fin (min n m) → ℝ) (k : Fin n) :
    paddedSingularValue σ k =
      if hk : k.1 < m then σ ⟨k.1, Nat.lt_min.2 ⟨k.2, hk⟩⟩ else 0 := by
  rfl

private lemma hermitianPiDMD_apply_eq_linear {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min n m) → ℝ) (Y : Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    hermitianPiDMD U V σ Y i j =
      ∑ a : Fin n, ∑ b : Fin m,
        (if hb : b.1 < n then
          (U i a * U j ⟨b.1, hb⟩ + U i ⟨b.1, hb⟩ * U j a) *
            paddedSingularValue σ ⟨b.1, hb⟩ /
            (paddedSingularValue σ a ^ 2 + paddedSingularValue σ ⟨b.1, hb⟩ ^ 2)
        else 0) * (Uᵀ * Y * V) a b := by
  let Z : Matrix (Fin n) (Fin m) ℝ := Uᵀ * Y * V
  let padZ : Fin n → Fin n → ℝ := fun a k ↦ if hk : k.1 < m then Z a ⟨k.1, hk⟩ else 0
  have hA : hermitianPiDMD U V σ Y i j =
      ∑ k : Fin n, ∑ l : Fin n,
        U i k * U j l *
          ((paddedSingularValue σ k * padZ l k + paddedSingularValue σ l * padZ k l) /
            (paddedSingularValue σ k ^ 2 + paddedSingularValue σ l ^ 2)) := by
    rw [hermitianPiDMD_def]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hermitianProcrustesL_apply]
    simp only [paddedSingularValue_apply, padZ, Z, star_trivial, RCLike.ofReal_real_eq_id, id_eq]
    ring
  rw [hA]
  have hsep : ∀ k l : Fin n,
      U i k * U j l *
        ((paddedSingularValue σ k * padZ l k + paddedSingularValue σ l * padZ k l) /
          (paddedSingularValue σ k ^ 2 + paddedSingularValue σ l ^ 2)) =
      (U i k * U j l * paddedSingularValue σ k /
        (paddedSingularValue σ k ^ 2 + paddedSingularValue σ l ^ 2)) * padZ l k +
      (U i k * U j l * paddedSingularValue σ l /
        (paddedSingularValue σ k ^ 2 + paddedSingularValue σ l ^ 2)) * padZ k l := by
    intro k l; ring
  simp_rw [hsep, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l : Fin n ↦
    (U i k * U j l * paddedSingularValue σ k /
      (paddedSingularValue σ k ^ 2 + paddedSingularValue σ l ^ 2)) * padZ l k)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  have hcomb : ∀ l : Fin n,
      (U i l * U j a * paddedSingularValue σ l /
        (paddedSingularValue σ l ^ 2 + paddedSingularValue σ a ^ 2)) * padZ a l +
      (U i a * U j l * paddedSingularValue σ l /
        (paddedSingularValue σ a ^ 2 + paddedSingularValue σ l ^ 2)) * padZ a l =
      ((U i a * U j l + U i l * U j a) * paddedSingularValue σ l /
        (paddedSingularValue σ a ^ 2 + paddedSingularValue σ l ^ 2)) * padZ a l := by
    intro l
    rw [add_comm (paddedSingularValue σ l ^ 2)]
    ring
  simp_rw [hcomb]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ l.1 < m)]
  have hzero_l : ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ ¬ l.1 < m),
      ((U i a * U j l + U i l * U j a) * paddedSingularValue σ l /
        (paddedSingularValue σ a ^ 2 + paddedSingularValue σ l ^ 2)) * padZ a l = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hnot : ¬ l.1 < m := (Finset.mem_filter.mp hl).2
    simp [padZ, hnot]
  rw [hzero_l, add_zero]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin m ↦ b.1 < n)]
  have hzero_b : ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ ¬ b.1 < n),
      (if hb : b.1 < n then
        (U i a * U j ⟨b.1, hb⟩ + U i ⟨b.1, hb⟩ * U j a) *
          paddedSingularValue σ ⟨b.1, hb⟩ /
          (paddedSingularValue σ a ^ 2 + paddedSingularValue σ ⟨b.1, hb⟩ ^ 2)
      else 0) * Z a b = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by simp [(Finset.mem_filter.mp hb).2]
  rw [hzero_b, add_zero]
  refine Finset.sum_bij (fun b hb ↦ (⟨b.1, (Finset.mem_filter.mp hb).2⟩ : Fin n))
    (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩) ?_ ?_ ?_
  · intro b₁ _ b₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  · intro l hl
    exact ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, Fin.ext rfl⟩
  · intro b hb
    have hlt : b.1 < n := (Finset.mem_filter.mp hb).2
    simp [hlt, padZ, b.2, Z]

/-- The full untruncated symmetric piDMD estimator `hermitianPiDMD U V σ (E ω)` is unbiased under
zero-mean uncorrelated noise on `Y` at all ranks. -/
theorem integral_hermitianPiDMD_noise {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {E : Ω → Matrix (Fin n) (Fin m) ℝ} {s : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : IsUncorrelatedNoise E s P)
    {U : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    (σ : Fin (min n m) → ℝ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (i j : Fin n) :
    ∫ ω, hermitianPiDMD U V σ (E ω) i j ∂P = 0 := by
  have hZ := isUncorrelatedNoise_orthogonal_transform hE hU hV
  let W : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun a b ↦
    if hb : b.1 < n then
      (U i a * U j ⟨b.1, hb⟩ + U i ⟨b.1, hb⟩ * U j a) *
        paddedSingularValue σ ⟨b.1, hb⟩ /
        (paddedSingularValue σ a ^ 2 + paddedSingularValue σ ⟨b.1, hb⟩ ^ 2)
    else 0
  have hfun : (fun ω ↦ hermitianPiDMD U V σ (E ω) i j) =
      fun ω ↦ ∑ a : Fin n, ∑ b : Fin m, W a b * (Uᵀ * E ω * V) a b := by
    ext ω
    exact hermitianPiDMD_apply_eq_linear U V σ (E ω) i j
  rw [hfun]
  exact integral_linear_noise hZ W

/-- Exact full-SVD entrywise variance of the untruncated symmetric piDMD operator
`hermitianPiDMD U V σ (E ω)`, valid for arbitrary dimensions `n, m` and arbitrary rank. -/
theorem variance_hermitianPiDMD_full {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {E : Ω → Matrix (Fin n) (Fin m) ℝ} {s : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : IsUncorrelatedNoise E s P)
    {U : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    (σ : Fin (min n m) → ℝ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (i j : Fin n) :
    Var[fun ω ↦ hermitianPiDMD U V σ (E ω) i j; P] =
      s * ∑ k : Fin n, ∑ l : Fin n,
        ((U i k * U j l + U i l * U j k) * paddedSingularValue σ l /
          (paddedSingularValue σ k ^ 2 + paddedSingularValue σ l ^ 2)) ^ 2 := by
  have hZ := isUncorrelatedNoise_orthogonal_transform hE hU hV
  let W : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun a b ↦
    if hb : b.1 < n then
      (U i a * U j ⟨b.1, hb⟩ + U i ⟨b.1, hb⟩ * U j a) *
        paddedSingularValue σ ⟨b.1, hb⟩ /
        (paddedSingularValue σ a ^ 2 + paddedSingularValue σ ⟨b.1, hb⟩ ^ 2)
    else 0
  have hfun : (fun ω ↦ hermitianPiDMD U V σ (E ω) i j) =
      fun ω ↦ ∑ a : Fin n, ∑ b : Fin m, W a b * (Uᵀ * E ω * V) a b := by
    ext ω
    exact hermitianPiDMD_apply_eq_linear U V σ (E ω) i j
  rw [hfun, variance_linear_noise hZ W]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin m ↦ b.1 < n)]
  have hzero_b : ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ ¬ b.1 < n), W k b ^ 2 = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by simp [W, (Finset.mem_filter.mp hb).2]
  rw [hzero_b, add_zero]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ l.1 < m)]
  have hzero_l : ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ ¬ l.1 < m),
      ((U i k * U j l + U i l * U j k) * paddedSingularValue σ l /
        (paddedSingularValue σ k ^ 2 + paddedSingularValue σ l ^ 2)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hnot : ¬ l.1 < m := (Finset.mem_filter.mp hl).2
    simp [paddedSingularValue_apply, hnot]
  rw [hzero_l, add_zero]
  refine Finset.sum_bij (fun l hl ↦ (⟨l.1, (Finset.mem_filter.mp hl).2⟩ : Fin m))
    (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩) ?_ ?_ ?_
  · intro l₁ _ l₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
  · intro b hb
    exact ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩
  · intro l hl
    have hl' : l.1 < m := (Finset.mem_filter.mp hl).2
    simp [W, l.2, hl']

/-- Exact active-plus-nullspace variance decomposition for untruncated symmetric piDMD:
the full entrywise variance equals the active-subspace sum matching `Eq:symmetricVar` plus the
nonnegative nullspace cross term over `paddedSingularValue σ k = 0` and
`paddedSingularValue σ l ≠ 0`. -/
theorem variance_hermitianPiDMD_eq_truncated_add_nullspace {Ω : Type*} [MeasurableSpace Ω]
    {n m : ℕ} {E : Ω → Matrix (Fin n) (Fin m) ℝ} {s : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : IsUncorrelatedNoise E s P)
    {U : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    (σ : Fin (min n m) → ℝ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (i j : Fin n) :
    let act : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ paddedSingularValue σ k ≠ 0)
    let nul : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ paddedSingularValue σ k = 0)
    Var[fun ω ↦ hermitianPiDMD U V σ (E ω) i j; P] =
      s * ((1 / 2 : ℝ) * ∑ k ∈ act, ∑ l ∈ act,
        (U i k * U j l + U i l * U j k) ^ 2 /
          (paddedSingularValue σ k ^ 2 + paddedSingularValue σ l ^ 2)) +
      s * ∑ k ∈ nul, ∑ l ∈ act,
        (U i k * U j l + U i l * U j k) ^ 2 / paddedSingularValue σ l ^ 2 := by
  intro act nul
  rw [variance_hermitianPiDMD_full hE σ hU hV i j, ← mul_add]
  congr 1
  let f : Fin n → Fin n → ℝ := fun k l ↦
    ((U i k * U j l + U i l * U j k) * paddedSingularValue σ l /
      (paddedSingularValue σ k ^ 2 + paddedSingularValue σ l ^ 2)) ^ 2
  have hinner_act : ∀ k : Fin n, ∑ l : Fin n, f k l = ∑ l ∈ act, f k l := by
    intro k
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun l : Fin n ↦ paddedSingularValue σ l ≠ 0)]
    have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ ¬ paddedSingularValue σ l ≠ 0),
        f k l = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have h0 : paddedSingularValue σ l = 0 := not_not.mp (Finset.mem_filter.mp hl).2
      dsimp only [f]
      rw [h0]
      simp
    rw [hzero, add_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ hinner_act k]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin n ↦ paddedSingularValue σ k ≠ 0)]
  congr 1
  · have hsym : 2 * ∑ k ∈ act, ∑ l ∈ act, f k l =
        ∑ k ∈ act, ∑ l ∈ act, (f k l + f l k) := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun k l ↦ f l k), two_mul]
    have hpair : ∀ k l : Fin n,
        f k l + f l k =
          (U i k * U j l + U i l * U j k) ^ 2 /
            (paddedSingularValue σ k ^ 2 + paddedSingularValue σ l ^ 2) := by
      intro k l
      have hcomm : U i l * U j k + U i k * U j l = U i k * U j l + U i l * U j k := add_comm _ _
      dsimp only [f]
      rw [hcomm]
      exact padS_symm_sq_pair (paddedSingularValue σ k) (paddedSingularValue σ l)
        (U i k * U j l + U i l * U j k)
    have hdouble : 2 * ∑ k ∈ act, ∑ l ∈ act, f k l =
        ∑ k ∈ act, ∑ l ∈ act,
          (U i k * U j l + U i l * U j k) ^ 2 /
            (paddedSingularValue σ k ^ 2 + paddedSingularValue σ l ^ 2) := by
      rw [hsym]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hpair k l
    linarith
  · have hnul_eq : Finset.univ.filter (fun k : Fin n ↦ ¬ paddedSingularValue σ k ≠ 0) = nul := by
      ext k; simp [nul]
    rw [hnul_eq]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    have hk0 : paddedSingularValue σ k = 0 := (Finset.mem_filter.mp hk).2
    have hl0 : paddedSingularValue σ l ≠ 0 := (Finset.mem_filter.mp hl).2
    dsimp only [f]
    rw [hk0]
    field_simp [hl0]
    ring

/-! ### Canonical i.i.d. Gaussian Noise Model, Witness, and Rank-Deficient Counterexample -/

/-- Canonical product probability measure on `(Fin n × Fin m) → ℝ` with i.i.d. centered Gaussian
coordinates `N(0, v)`. -/
noncomputable def iidGaussianMeasure (n m : ℕ) (v : ℝ≥0) :
    Measure ((Fin n × Fin m) → ℝ) :=
  Measure.pi fun _ : Fin n × Fin m ↦ gaussianReal 0 v

/-- Definitional unfolding of `iidGaussianMeasure`. -/
theorem iidGaussianMeasure_def (n m : ℕ) (v : ℝ≥0) :
    iidGaussianMeasure n m v = Measure.pi fun _ : Fin n × Fin m ↦ gaussianReal 0 v := by
  rfl

/-- Random matrix coordinate map extracting an `n × m` real matrix from a sample point
`ω : (Fin n × Fin m) → ℝ`. -/
def iidNoiseMatrix {n m : ℕ} (ω : (Fin n × Fin m) → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ω (i, j)

/-- Definitional unfolding of `iidNoiseMatrix`. -/
theorem iidNoiseMatrix_def {n m : ℕ} :
    (iidNoiseMatrix (n := n) (m := m)) = fun ω ↦ Matrix.of fun i j ↦ ω (i, j) := by
  rfl

/-- Entrywise evaluation of `iidNoiseMatrix`. -/
@[simp]
theorem iidNoiseMatrix_apply {n m : ℕ} (ω : (Fin n × Fin m) → ℝ) (i : Fin n) (j : Fin m) :
    iidNoiseMatrix ω i j = ω (i, j) := by
  rfl

/-- `iidGaussianMeasure n m v` is a probability measure. -/
theorem isProbabilityMeasure_iidGaussianMeasure (n m : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (iidGaussianMeasure n m v) := by
  rw [iidGaussianMeasure_def]
  infer_instance

/-- The canonical i.i.d. centered Gaussian random matrix `iidNoiseMatrix` satisfies
`IsUncorrelatedNoise` with entrywise variance `(v : ℝ)`. -/
theorem isUncorrelatedNoise_iidGaussian (n m : ℕ) (v : ℝ≥0) :
    IsUncorrelatedNoise (iidNoiseMatrix (n := n) (m := m)) (v : ℝ)
      (iidGaussianMeasure n m v) := by
  have hlaw : ∀ p : Fin n × Fin m,
      HasLaw (fun ω : (Fin n × Fin m) → ℝ ↦ ω p) (gaussianReal 0 v)
        (iidGaussianMeasure n m v) := by
    intro p
    have hmp : MeasurePreserving (Function.eval p) (iidGaussianMeasure n m v) (gaussianReal 0 v) :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin n × Fin m ↦ gaussianReal 0 v) p
    exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
  have hindep : iIndepFun (fun (p : Fin n × Fin m) (ω : (Fin n × Fin m) → ℝ) ↦ ω p)
      (iidGaussianMeasure n m v) :=
    iIndepFun_pi (μ := fun _ : Fin n × Fin m ↦ gaussianReal 0 v)
      (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  rw [isUncorrelatedNoise_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun p q hpq ↦ ?_⟩
  · exact (hlaw (i, j)).memLp (memLp_id_gaussianReal 2)
  · simpa [iidNoiseMatrix_apply] using (hlaw (i, j)).integral_eq.trans integral_id_gaussianReal
  · simpa [iidNoiseMatrix_apply] using (hlaw (i, j)).variance_eq.trans variance_id_gaussianReal
  · exact (hindep.indepFun hpq).covariance_eq_zero
      ((hlaw p).memLp (memLp_id_gaussianReal 2))
      ((hlaw q).memLp (memLp_id_gaussianReal 2))

/-- Concrete counterexample showing that Lemma `NoiseLemma` (`Var[A^s_{i,j}] ≤ Var[A^e_{i,j}]`)
and `Eq:symmetricVar` fail for the **untruncated** full minimum-norm symmetric piDMD operator
`hermitianPiDMD` when `rank(X) < n`: on `2 × 2` real matrices with `X = diagonal ![1, 0]` and
i.i.d. standard Gaussian noise `N(0, 1)`, the exact DMD `(0, 1)` entry has variance `0` whereas
the untruncated full symmetric piDMD `(0, 1)` entry has variance `1`. -/
theorem counterexample_untruncated_hermitianPiDMD_variance_gt_exactDMD :
    let P := iidGaussianMeasure 2 2 1
    let E := iidNoiseMatrix (n := 2) (m := 2)
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let σ : Fin (min 2 2) → ℝ := ![1, 0]
    IsProbabilityMeasure P ∧
      IsUncorrelatedNoise E 1 P ∧
      X = U * Matrix.rectDiagMatrix σ * Vᴴ ∧
      (∀ ω, IsMinNormPiDMDMin {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsSymm} X (E ω)
        (hermitianPiDMD U V σ (E ω))) ∧
      Var[fun ω ↦ exactDMD (E ω) X 0 1; P] = 0 ∧
      Var[fun ω ↦ hermitianPiDMD U V σ (E ω) 0 1; P] = 1 ∧
      Var[fun ω ↦ exactDMD (E ω) X 0 1; P] <
        Var[fun ω ↦ hermitianPiDMD U V σ (E ω) 0 1; P] := by
  intro P E X U V σ
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_iidGaussianMeasure 2 2 1
  have hE : IsUncorrelatedNoise E 1 P := by
    simpa only [NNReal.coe_one] using isUncorrelatedNoise_iidGaussian 2 2 1
  have hX : X = U * Matrix.rectDiagMatrix σ * Vᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, U, V, σ, Matrix.rectDiagMatrix_apply]
  have hopt : ∀ ω, IsMinNormPiDMDMin {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsSymm} X (E ω)
      (hermitianPiDMD U V σ (E ω)) := by
    intro ω
    have hset : {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsSymm} =
        {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsHermitian} := by
      ext A; exact Matrix.isHermitian_iff_isSymm.symm
    rw [hset]
    exact isMinNormPiDMDMin_hermitianPiDMD (one_mem _) (one_mem _) hX
  have hv_e : Var[fun ω ↦ exactDMD (E ω) X 0 1; P] = 0 := by
    rw [variance_exactDMD_noise hE (one_mem _) (one_mem _) hX 0 1]
    change 1 * ∑ k : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 k ^ 2 / σ k ^ 2 = 0
    simp [σ, Fin.sum_univ_two]
  have hv_s : Var[fun ω ↦ hermitianPiDMD U V σ (E ω) 0 1; P] = 1 := by
    rw [variance_hermitianPiDMD_full hE σ (one_mem _) (one_mem _) 0 1]
    simp [σ, paddedSingularValue_apply, Fin.sum_univ_two]
  exact ⟨hprob, hE, hX, hopt, hv_e, hv_s, by linarith⟩

/-- Non-vacuity witness for Lemma `NoiseLemma` on a canonical i.i.d. standard Gaussian probability
space: for full-rank `X = diagonal ![1, 2]`, symmetric piDMD strictly reduces the `(0, 1)` entry
variance from `1 / 4` (exact DMD) to `1 / 5`. -/
theorem exists_noiseLemma_gaussian_witness :
    let P := iidGaussianMeasure 2 2 1
    let E := iidNoiseMatrix (n := 2) (m := 2)
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let σ : Fin (min 2 2) → ℝ := ![1, 2]
    IsProbabilityMeasure P ∧
      IsUncorrelatedNoise E 1 P ∧
      X = U * Matrix.rectDiagMatrix σ * Vᴴ ∧
      Var[fun ω ↦ exactDMD (E ω) X 0 1; P] = 1 / 4 ∧
      Var[fun ω ↦ hermitianPiDMD U V σ (E ω) 0 1; P] = 1 / 5 ∧
      Var[fun ω ↦ hermitianPiDMD U V σ (E ω) 0 1; P] <
        Var[fun ω ↦ exactDMD (E ω) X 0 1; P] := by
  intro P E X U V σ
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_iidGaussianMeasure 2 2 1
  have hE : IsUncorrelatedNoise E 1 P := by
    simpa only [NNReal.coe_one] using isUncorrelatedNoise_iidGaussian 2 2 1
  have hX : X = U * Matrix.rectDiagMatrix σ * Vᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, U, V, σ, Matrix.rectDiagMatrix_apply]
  have hv_e : Var[fun ω ↦ exactDMD (E ω) X 0 1; P] = 1 / 4 := by
    rw [variance_exactDMD_noise hE (one_mem _) (one_mem _) hX 0 1]
    change 1 * ∑ k : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 k ^ 2 / σ k ^ 2 = 1 / 4
    simp [σ, Fin.sum_univ_two]
    norm_num
  have hv_s : Var[fun ω ↦ hermitianPiDMD U V σ (E ω) 0 1; P] = 1 / 5 := by
    rw [variance_hermitianPiDMD_full hE σ (one_mem _) (one_mem _) 0 1]
    simp [σ, paddedSingularValue_apply, Fin.sum_univ_two]
    norm_num
  exact ⟨hprob, hE, hX, hv_e, hv_s, by linarith⟩

end

end Papers.arxiv_2112_04307
