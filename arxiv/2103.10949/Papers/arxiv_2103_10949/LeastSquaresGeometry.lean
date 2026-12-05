module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ofir Lindenbaum and Stefan Steinerberger, "Refined Least Squares for Support Recovery",
arXiv:2103.10949 (v1), https://arxiv.org/abs/2103.10949. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Signal Model and Minimum-`ℓ²`-Norm Least-Squares Geometry

This module formalizes the sparse ternary signal model, noisy linear observation model, and
minimum-`ℓ²`-norm Moore–Penrose least-squares geometry from Ofir Lindenbaum and Stefan
Steinerberger, *"Refined Least Squares for Support Recovery"* (`arXiv:2103.10949v1`, Sections 1.1,
2.1–2.3, 3, and 4):

1. **Signal support, ternary signals, and noisy linear observations**: finite support
   `Papers.arxiv_2103_10949.signalSupport`, ternary signal predicate
   `Papers.arxiv_2103_10949.IsTernarySignal` (`θ ∈ {-1, 0, 1}^D`), and noisy measurement model
   `Papers.arxiv_2103_10949.linearObservation` (`y = X θ + ω`).
2. **Minimum-`ℓ²`-norm least-squares estimator (`X^\dagger y`)**: canonical bridge to
   `Matrix.IsLeastSquaresSol`, row-space membership, Pythagorean residual decomposition, global
   least-squares optimality, unique minimum-`ℓ²`-norm characterization, strict `ℓ²`-norm reduction
   off the row space, the full-row-rank formula `X.pinv = Xᵀ * (X * Xᵀ)⁻¹` with zero residual
   `X *ᵥ (X.pinv *ᵥ y) = y` when `X * Xᵀ` is positive definite, and exact signal cancellation
   `minNormLeastSquares X (linearObservation X θ ω) - minNormLeastSquares X (X *ᵥ θ) = X.pinv *ᵥ ω`.

## Main declarations

- `Papers.arxiv_2103_10949.signalSupport`, `Papers.arxiv_2103_10949.IsTernarySignal`,
  `Papers.arxiv_2103_10949.linearObservation`: sparse support, ternary signal predicate, and
  noisy linear model `y = X *ᵥ θ + ω`.
- `Papers.arxiv_2103_10949.minNormLeastSquares`: canonical Moore–Penrose least-squares estimator
  `X.pinv *ᵥ y`.
- `Papers.arxiv_2103_10949.isLeastSquaresSol_toLp_minNormLeastSquares`,
  `Papers.arxiv_2103_10949.eq_minNormLeastSquares_iff_isLeastSquaresSol`: canonical bridge to
  `Matrix.IsLeastSquaresSol`.
- `Papers.arxiv_2103_10949.minNormLeastSquares_mem_range_transpose_mulVecLin`: row-space
  membership of `minNormLeastSquares X y`.
- `Papers.arxiv_2103_10949.norm_sq_mulVec_sub_eq_add`,
  `Papers.arxiv_2103_10949.norm_mulVec_minNormLeastSquares_sub_le`,
  `Papers.arxiv_2103_10949.norm_mulVec_sub_le_iff_mulVec_eq`: Pythagorean residual identity and
  least-squares optimality.
- `Papers.arxiv_2103_10949.norm_sq_eq_norm_sq_minNormLeastSquares_add`,
  `Papers.arxiv_2103_10949.eq_minNormLeastSquares_iff_isLeastSquares_minNorm`,
  `Papers.arxiv_2103_10949.norm_minNormLeastSquares_mulVec_lt_of_notMem_range`: unique
  minimum-`ℓ²`-norm property and strict norm drop off the row space.
- `Papers.arxiv_2103_10949.minNormLeastSquares_of_posDef_mul_transpose`: explicit formula
  `Xᵀ * (X * Xᵀ)⁻¹` and exact interpolation `X *ᵥ minNormLeastSquares X y = y` when
  `(X * Xᵀ).PosDef`.
- `Papers.arxiv_2103_10949.minNormLeastSquares_linearObservation_sub`,
  `Papers.arxiv_2103_10949.norm_minNormLeastSquares_linearObservation_sub`: linearity and
  signal-cancellation identity `‖X^\dagger y - X^\dagger X θ‖₂ = ‖X^\dagger ω‖₂`.
-/

public section

namespace Papers.arxiv_2103_10949

open Matrix

/-! ### Signal support, ternary signals, and noisy linear observations -/

section SignalModel

/-- The finite support `{j : n | θ j ≠ 0}` of a finite-dimensional signal `θ : n → R`. -/
noncomputable def signalSupport {n R : Type*} [Fintype n] [Zero R] (θ : n → R) : Finset n := by
  classical exact Finset.univ.filter fun j ↦ θ j ≠ 0

/-- Definitional description of `signalSupport` as a `Finset.univ.filter` when equality on `R` is
decidable. -/
theorem signalSupport_def {n R : Type*} [Fintype n] [Zero R] [DecidableEq R] (θ : n → R) :
    signalSupport θ = Finset.univ.filter fun j ↦ θ j ≠ 0 := by
  unfold signalSupport
  congr

/-- An index `j` belongs to `signalSupport θ` if and only if `θ j ≠ 0`. -/
@[simp, grind =]
theorem mem_signalSupport_iff {n R : Type*} [Fintype n] [Zero R] {θ : n → R} {j : n} :
    j ∈ signalSupport θ ↔ θ j ≠ 0 := by
  classical
  simp [signalSupport]

/-- Coercing `signalSupport θ` to `Set n` recovers `Function.support θ`. -/
@[simp]
theorem coe_signalSupport {n R : Type*} [Fintype n] [Zero R] (θ : n → R) :
    (signalSupport θ : Set n) = Function.support θ := by
  ext j
  simp

/-- The zero signal has empty support. -/
@[simp]
theorem signalSupport_zero {n R : Type*} [Fintype n] [Zero R] :
    signalSupport (0 : n → R) = ∅ := by
  ext j
  simp

/-- Two signals have the same finite support if and only if they have the same nonzero coordinates
(exact support recovery criterion `S(θ) = S(θ')`). -/
theorem signalSupport_eq_iff {n R : Type*} [Fintype n] [Zero R] {θ θ' : n → R} :
    signalSupport θ = signalSupport θ' ↔ ∀ j, (θ j ≠ 0 ↔ θ' j ≠ 0) := by
  simp only [Finset.ext_iff, mem_signalSupport_iff]

/-- Setting coordinate `ℓ` of a signal `θ` to `0` erases `ℓ` from `signalSupport θ`. -/
@[simp]
theorem signalSupport_update_zero {n R : Type*} [Fintype n] [DecidableEq n] [Zero R]
    (θ : n → R) (ℓ : n) :
    signalSupport (Function.update θ ℓ 0) = (signalSupport θ).erase ℓ := by
  ext j
  by_cases hj : j = ℓ
  · subst hj
    simp
  · simp [hj]

/-- A vector `θ : n → R` is a *ternary signal* (`θ ∈ {-1, 0, 1}^n`) if every coordinate equals
`-1`, `0`, or `1`. -/
def IsTernarySignal {n R : Type*} [Zero R] [One R] [Neg R] (θ : n → R) : Prop :=
  ∀ j, θ j = -1 ∨ θ j = 0 ∨ θ j = 1

/-- Definitional equivalence for `IsTernarySignal`. -/
theorem isTernarySignal_def {n R : Type*} [Zero R] [One R] [Neg R] (θ : n → R) :
    IsTernarySignal θ ↔ ∀ j, θ j = -1 ∨ θ j = 0 ∨ θ j = 1 :=
  Iff.rfl

/-- Pointwise characterization of `IsTernarySignal`. -/
@[simp, grind =]
theorem isTernarySignal_iff {n R : Type*} [Zero R] [One R] [Neg R] {θ : n → R} :
    IsTernarySignal θ ↔ ∀ j, θ j = -1 ∨ θ j = 0 ∨ θ j = 1 :=
  Iff.rfl

/-- The zero vector is a ternary signal. -/
theorem isTernarySignal_zero {n R : Type*} [Zero R] [One R] [Neg R] :
    IsTernarySignal (0 : n → R) :=
  fun _ ↦ Or.inr (Or.inl rfl)

/-- Every active coordinate in the support of a real ternary signal `θ ∈ {-1, 0, 1}^n` has unit
magnitude `|θ j| = 1`. -/
theorem IsTernarySignal.abs_eq_one_of_mem_signalSupport {n : Type*} [Fintype n] {θ : n → ℝ}
    (hθ : IsTernarySignal θ) {j : n} (hj : j ∈ signalSupport θ) :
    |θ j| = 1 := by
  have hne : θ j ≠ 0 := mem_signalSupport_iff.mp hj
  rcases hθ j with h | h | h
  · rw [h, abs_neg, abs_one]
  · exact absurd h hne
  · rw [h, abs_one]

/-- Noisy linear measurement vector `y = X *ᵥ θ + ω` produced by design matrix `X`, signal `θ`,
and additive noise vector `ω`. -/
def linearObservation {m n R : Type*} [Fintype n] [Semiring R]
    (X : Matrix m n R) (θ : n → R) (ω : m → R) : m → R :=
  X *ᵥ θ + ω

/-- Definitional unfolding of `linearObservation`. -/
theorem linearObservation_def {m n R : Type*} [Fintype n] [Semiring R]
    (X : Matrix m n R) (θ : n → R) (ω : m → R) :
    linearObservation X θ ω = X *ᵥ θ + ω := by
  rfl

/-- Coordinatewise evaluation of `linearObservation`. -/
@[simp, grind =]
theorem linearObservation_apply {m n R : Type*} [Fintype n] [Semiring R]
    (X : Matrix m n R) (θ : n → R) (ω : m → R) (i : m) :
    linearObservation X θ ω i = (X *ᵥ θ) i + ω i := by
  rfl

/-- Noiseless specialization of `linearObservation`: when `ω = 0`, `y = X *ᵥ θ`. -/
@[simp]
theorem linearObservation_zero_right {m n R : Type*} [Fintype n] [Semiring R]
    (X : Matrix m n R) (θ : n → R) :
    linearObservation X θ 0 = X *ᵥ θ := by
  rw [linearObservation_def, add_zero]

/-- Zero-signal specialization of `linearObservation`: when `θ = 0`, `y = ω`. -/
@[simp]
theorem linearObservation_zero_left {m n R : Type*} [Fintype n] [Semiring R]
    (X : Matrix m n R) (ω : m → R) :
    linearObservation X 0 ω = ω := by
  rw [linearObservation_def, mulVec_zero, zero_add]

end SignalModel

/-! ### Minimum-`ℓ²`-norm least-squares estimator and Moore–Penrose geometry -/

section MinNormLeastSquares

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The canonical minimum-`ℓ²`-norm least-squares estimator `X^\dagger y = X.pinv *ᵥ y` associated
to design matrix `X : Matrix m n ℝ` and observation vector `y : m → ℝ`. -/
noncomputable def minNormLeastSquares (X : Matrix m n ℝ) (y : m → ℝ) : n → ℝ :=
  X.pinv *ᵥ y

/-- Definitional unfolding of `minNormLeastSquares` as `X.pinv *ᵥ y`. -/
theorem minNormLeastSquares_def (X : Matrix m n ℝ) (y : m → ℝ) :
    minNormLeastSquares X y = X.pinv *ᵥ y := by
  rfl

/-- `minNormLeastSquares` maps the zero observation vector to `0`. -/
@[simp]
theorem minNormLeastSquares_zero_right (X : Matrix m n ℝ) :
    minNormLeastSquares X 0 = 0 := by
  rw [minNormLeastSquares_def, mulVec_zero]

/-- For the zero design matrix, `minNormLeastSquares` is identically zero. -/
@[simp]
theorem minNormLeastSquares_zero_left (y : m → ℝ) :
    minNormLeastSquares (0 : Matrix m n ℝ) y = 0 := by
  rw [minNormLeastSquares_def, pinv_zero, zero_mulVec]

/-- Linearity of `minNormLeastSquares` with respect to addition of observations. -/
theorem minNormLeastSquares_add (X : Matrix m n ℝ) (y₁ y₂ : m → ℝ) :
    minNormLeastSquares X (y₁ + y₂) =
      minNormLeastSquares X y₁ + minNormLeastSquares X y₂ := by
  rw [minNormLeastSquares_def, minNormLeastSquares_def, minNormLeastSquares_def, mulVec_add]

/-- Linearity of `minNormLeastSquares` with respect to subtraction of observations. -/
theorem minNormLeastSquares_sub (X : Matrix m n ℝ) (y₁ y₂ : m → ℝ) :
    minNormLeastSquares X (y₁ - y₂) =
      minNormLeastSquares X y₁ - minNormLeastSquares X y₂ := by
  rw [minNormLeastSquares_def, minNormLeastSquares_def, minNormLeastSquares_def, mulVec_sub]

/-- Homogeneity of `minNormLeastSquares` with respect to scalar multiplication. -/
theorem minNormLeastSquares_smul (X : Matrix m n ℝ) (c : ℝ) (y : m → ℝ) :
    minNormLeastSquares X (c • y) = c • minNormLeastSquares X y := by
  rw [minNormLeastSquares_def, minNormLeastSquares_def, mulVec_smul]

/-- **Row-space membership.** For every matrix `X : Matrix m n ℝ` and observation `y : m → ℝ`,
`minNormLeastSquares X y` lies in the row space `LinearMap.range Xᵀ.mulVecLin` spanned by the rows
of `X`. -/
theorem minNormLeastSquares_mem_range_transpose_mulVecLin (X : Matrix m n ℝ) (y : m → ℝ) :
    minNormLeastSquares X y ∈ LinearMap.range Xᵀ.mulVecLin := by
  refine ⟨(X.pinvᵀ * X.pinv) *ᵥ y, ?_⟩
  have hsym : (X.pinv * X)ᵀ = X.pinv * X := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul X).eq
  calc Xᵀ.mulVecLin ((X.pinvᵀ * X.pinv) *ᵥ y)
      = (Xᵀ * (X.pinvᵀ * X.pinv)) *ᵥ y := by rw [mulVecLin_apply, mulVec_mulVec]
    _ = ((X.pinv * X)ᵀ * X.pinv) *ᵥ y := by rw [transpose_mul, Matrix.mul_assoc]
    _ = (X.pinv * X * X.pinv) *ᵥ y := by rw [hsym]
    _ = minNormLeastSquares X y := by rw [pinv_mul_self_mul_pinv, minNormLeastSquares_def]

private lemma toEuclideanLin_toLp {l k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix l k ℝ) (u : k → ℝ) :
    A.toEuclideanLin (WithLp.toLp 2 u) = WithLp.toLp 2 (A *ᵥ u) :=
  rfl

private lemma pinv_toEuclideanLin_toLp [DecidableEq m] (X : Matrix m n ℝ) (y : m → ℝ) :
    X.pinv.toEuclideanLin (WithLp.toLp 2 y) = WithLp.toLp 2 (minNormLeastSquares X y) :=
  rfl

/-- **Canonical least-squares solution witness.** Under the `EuclideanSpace` embedding
`WithLp.toLp 2`, `minNormLeastSquares X y` satisfies `Matrix.IsLeastSquaresSol`. -/
theorem isLeastSquaresSol_toLp_minNormLeastSquares [DecidableEq n]
    (X : Matrix m n ℝ) (y : m → ℝ) :
    X.IsLeastSquaresSol (WithLp.toLp 2 y) (WithLp.toLp 2 (minNormLeastSquares X y)) := by
  classical
  rw [← pinv_toEuclideanLin_toLp]
  exact X.isLeastSquaresSol_pinv (WithLp.toLp 2 y)

/-- **Canonical `Matrix.IsLeastSquaresSol` characterization of `minNormLeastSquares`.** A vector
`θ : n → ℝ` equals `minNormLeastSquares X y` if and only if `WithLp.toLp 2 θ` solves the
least-squares problem `X.IsLeastSquaresSol (WithLp.toLp 2 y)` with minimal `ℓ²`-norm. -/
theorem eq_minNormLeastSquares_iff_isLeastSquaresSol [DecidableEq n]
    (X : Matrix m n ℝ) (y : m → ℝ) (θ : n → ℝ) :
    θ = minNormLeastSquares X y ↔
      X.IsLeastSquaresSol (WithLp.toLp 2 y) (WithLp.toLp 2 θ) ∧
        ∀ θ', X.IsLeastSquaresSol (WithLp.toLp 2 y) (WithLp.toLp 2 θ') →
          ‖WithLp.toLp 2 θ‖ ≤ ‖WithLp.toLp 2 θ'‖ := by
  classical
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨isLeastSquaresSol_toLp_minNormLeastSquares X y, fun θ' hθ' ↦ ?_⟩
    simpa only [pinv_toEuclideanLin_toLp] using X.norm_pinv_toEuclideanLin_le hθ'
  · rintro ⟨hLS, hMin⟩
    have hle₁ : ‖WithLp.toLp 2 θ‖ ≤ ‖X.pinv.toEuclideanLin (WithLp.toLp 2 y)‖ := by
      simpa only [pinv_toEuclideanLin_toLp] using
        hMin (minNormLeastSquares X y) (isLeastSquaresSol_toLp_minNormLeastSquares X y)
    have hle₂ : ‖X.pinv.toEuclideanLin (WithLp.toLp 2 y)‖ ≤ ‖WithLp.toLp 2 θ‖ :=
      X.norm_pinv_toEuclideanLin_le hLS
    have heq : WithLp.toLp 2 θ = X.pinv.toEuclideanLin (WithLp.toLp 2 y) :=
      (X.norm_eq_norm_pinv_iff_eq hLS).mp (le_antisymm hle₁ hle₂)
    exact congrArg WithLp.ofLp heq

/-- **Pythagorean residual decomposition.** For every matrix `X : Matrix m n ℝ`, target vector
`y : m → ℝ`, and candidate vector `θ : n → ℝ`, the squared Euclidean residual decomposes into the
minimum least-squares residual at `minNormLeastSquares X y` plus the squared image difference
`‖X *ᵥ (θ - minNormLeastSquares X y)‖₂²`. -/
theorem norm_sq_mulVec_sub_eq_add (X : Matrix m n ℝ) (y : m → ℝ) (θ : n → ℝ) :
    ‖WithLp.toLp 2 (X *ᵥ θ - y)‖ ^ 2 =
      ‖WithLp.toLp 2 (X *ᵥ minNormLeastSquares X y - y)‖ ^ 2 +
        ‖WithLp.toLp 2 (X *ᵥ (θ - minNormLeastSquares X y))‖ ^ 2 := by
  classical
  have hpyth := X.norm_toEuclideanLin_sub_sq_eq_pinv (WithLp.toLp 2 y) (WithLp.toLp 2 θ)
  have h1 :
      X.toEuclideanLin (WithLp.toLp 2 θ) - WithLp.toLp 2 y =
        WithLp.toLp 2 (X *ᵥ θ - y) := by
    rw [toEuclideanLin_toLp, ← WithLp.toLp_sub]
  have h2 :
      X.toEuclideanLin (WithLp.toLp 2 θ - X.pinv.toEuclideanLin (WithLp.toLp 2 y)) =
        WithLp.toLp 2 (X *ᵥ (θ - minNormLeastSquares X y)) := by
    rw [pinv_toEuclideanLin_toLp, ← WithLp.toLp_sub, toEuclideanLin_toLp]
  have h3 :
      (1 - X * X.pinv).toEuclideanLin (WithLp.toLp 2 y) =
        WithLp.toLp 2 (y - X *ᵥ minNormLeastSquares X y) := by
    rw [toEuclideanLin_toLp, sub_mulVec, one_mulVec, ← mulVec_mulVec, minNormLeastSquares_def]
  rw [h1, h2, h3] at hpyth
  have hrev :
      ‖WithLp.toLp 2 (y - X *ᵥ minNormLeastSquares X y)‖ =
        ‖WithLp.toLp 2 (X *ᵥ minNormLeastSquares X y - y)‖ := by
    rw [WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]
  linarith [congrArg (fun t : ℝ ↦ t ^ 2) hrev]

/-- **Global least-squares optimality.** The Moore–Penrose estimator `minNormLeastSquares X y`
minimizes the Euclidean residual `‖X *ᵥ θ - y‖₂` over all `θ : n → ℝ`. -/
theorem norm_mulVec_minNormLeastSquares_sub_le (X : Matrix m n ℝ) (y : m → ℝ) (θ : n → ℝ) :
    ‖WithLp.toLp 2 (X *ᵥ minNormLeastSquares X y - y)‖ ≤ ‖WithLp.toLp 2 (X *ᵥ θ - y)‖ := by
  classical
  have hLS := isLeastSquaresSol_toLp_minNormLeastSquares X y (WithLp.toLp 2 θ)
  rwa [toEuclideanLin_toLp, toEuclideanLin_toLp, ← WithLp.toLp_sub, ← WithLp.toLp_sub] at hLS

/-- A vector `θ : n → ℝ` achieves Euclidean residual no larger than that of
`minNormLeastSquares X y` if and only if `X *ᵥ θ = X *ᵥ minNormLeastSquares X y`. -/
theorem norm_mulVec_sub_le_iff_mulVec_eq (X : Matrix m n ℝ) (y : m → ℝ) (θ : n → ℝ) :
    ‖WithLp.toLp 2 (X *ᵥ θ - y)‖ ≤ ‖WithLp.toLp 2 (X *ᵥ minNormLeastSquares X y - y)‖ ↔
      X *ᵥ θ = X *ᵥ minNormLeastSquares X y := by
  refine ⟨fun hle ↦ ?_, fun heq ↦ by rw [heq]⟩
  have hsq := norm_sq_mulVec_sub_eq_add X y θ
  have hsq_le :
      ‖WithLp.toLp 2 (X *ᵥ θ - y)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (X *ᵥ minNormLeastSquares X y - y)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  have hdiff_nonpos : ‖WithLp.toLp 2 (X *ᵥ (θ - minNormLeastSquares X y))‖ ^ 2 ≤ 0 := by
    linarith
  have hdiff_zero : ‖WithLp.toLp 2 (X *ᵥ (θ - minNormLeastSquares X y))‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hdiff_nonpos (sq_nonneg _))
  have hvec_zero : X *ᵥ (θ - minNormLeastSquares X y) = 0 :=
    congrArg WithLp.ofLp (norm_eq_zero.mp hdiff_zero)
  rwa [mulVec_sub, sub_eq_zero] at hvec_zero

private lemma isLeastSquaresSol_toLp_of_mulVec_eq [DecidableEq n]
    {X : Matrix m n ℝ} {y : m → ℝ} {θ : n → ℝ}
    (hθ : X *ᵥ θ = X *ᵥ minNormLeastSquares X y) :
    X.IsLeastSquaresSol (WithLp.toLp 2 y) (WithLp.toLp 2 θ) := by
  intro z
  have hmin := isLeastSquaresSol_toLp_minNormLeastSquares X y z
  rwa [toEuclideanLin_toLp, ← hθ, ← toEuclideanLin_toLp] at hmin

/-- **Pythagorean minimum-norm identity.** Whenever `θ : n → ℝ` has the same matrix image under `X`
as `minNormLeastSquares X y`, `θ - minNormLeastSquares X y` lies in `ker X` while
`minNormLeastSquares X y` lies in `range Xᵀ`, yielding
`‖θ‖₂² = ‖minNormLeastSquares X y‖₂² + ‖θ - minNormLeastSquares X y‖₂²`. -/
theorem norm_sq_eq_norm_sq_minNormLeastSquares_add {X : Matrix m n ℝ} {y : m → ℝ} {θ : n → ℝ}
    (hθ : X *ᵥ θ = X *ᵥ minNormLeastSquares X y) :
    ‖WithLp.toLp 2 θ‖ ^ 2 =
      ‖WithLp.toLp 2 (minNormLeastSquares X y)‖ ^ 2 +
        ‖WithLp.toLp 2 (θ - minNormLeastSquares X y)‖ ^ 2 := by
  classical
  have hpyth := X.norm_sq_eq_norm_pinv_sq_add_norm_sub_sq (isLeastSquaresSol_toLp_of_mulVec_eq hθ)
  rwa [pinv_toEuclideanLin_toLp, ← WithLp.toLp_sub] at hpyth

/-- Among all vectors `θ` sharing the least-squares image `X *ᵥ θ = X *ᵥ minNormLeastSquares X y`,
`minNormLeastSquares X y` has minimal `ℓ²`-norm. -/
theorem norm_minNormLeastSquares_le_of_mulVec_eq {X : Matrix m n ℝ} {y : m → ℝ} {θ : n → ℝ}
    (hθ : X *ᵥ θ = X *ᵥ minNormLeastSquares X y) :
    ‖WithLp.toLp 2 (minNormLeastSquares X y)‖ ≤ ‖WithLp.toLp 2 θ‖ := by
  classical
  have hle := X.norm_pinv_toEuclideanLin_le (isLeastSquaresSol_toLp_of_mulVec_eq hθ)
  rwa [pinv_toEuclideanLin_toLp] at hle

/-- **Variational characterization of `X^\dagger y`.** A vector `θ : n → ℝ` equals
`minNormLeastSquares X y` if and only if `θ` globally minimizes `‖X *ᵥ θ' - y‖₂` and has minimal
`ℓ²`-norm among all global minimizers of `‖X *ᵥ θ' - y‖₂`. -/
theorem eq_minNormLeastSquares_iff_isLeastSquares_minNorm
    (X : Matrix m n ℝ) (y : m → ℝ) (θ : n → ℝ) :
    θ = minNormLeastSquares X y ↔
      (∀ θ', ‖WithLp.toLp 2 (X *ᵥ θ - y)‖ ≤ ‖WithLp.toLp 2 (X *ᵥ θ' - y)‖) ∧
        ∀ θ', (∀ θ'', ‖WithLp.toLp 2 (X *ᵥ θ' - y)‖ ≤ ‖WithLp.toLp 2 (X *ᵥ θ'' - y)‖) →
          ‖WithLp.toLp 2 θ‖ ≤ ‖WithLp.toLp 2 θ'‖ := by
  classical
  have hLS_iff (u : n → ℝ) :
      X.IsLeastSquaresSol (WithLp.toLp 2 y) (WithLp.toLp 2 u) ↔
        ∀ θ', ‖WithLp.toLp 2 (X *ᵥ u - y)‖ ≤ ‖WithLp.toLp 2 (X *ᵥ θ' - y)‖ := by
    refine ⟨fun h θ' ↦ ?_, fun h z ↦ ?_⟩
    · have hz := h (WithLp.toLp 2 θ')
      rwa [toEuclideanLin_toLp, toEuclideanLin_toLp, ← WithLp.toLp_sub, ← WithLp.toLp_sub] at hz
    · have hz := h z.ofLp
      rwa [toEuclideanLin_toLp, toEuclideanLin_toLp, ← WithLp.toLp_sub, ← WithLp.toLp_sub]
  simp only [eq_minNormLeastSquares_iff_isLeastSquaresSol, hLS_iff]

/-- **Row-space projection strict norm drop.** If `θ : n → ℝ` does not belong to the row space
`LinearMap.range Xᵀ.mulVecLin`, then `minNormLeastSquares X (X *ᵥ θ)` has the exact same measurement
image under `X` as `θ` while having strictly smaller `ℓ²`-norm. -/
theorem norm_minNormLeastSquares_mulVec_lt_of_notMem_range {X : Matrix m n ℝ} {θ : n → ℝ}
    (hθ : θ ∉ LinearMap.range Xᵀ.mulVecLin) :
    X *ᵥ minNormLeastSquares X (X *ᵥ θ) = X *ᵥ θ ∧
      ‖WithLp.toLp 2 (minNormLeastSquares X (X *ᵥ θ))‖ < ‖WithLp.toLp 2 θ‖ := by
  have himg : X *ᵥ minNormLeastSquares X (X *ᵥ θ) = X *ᵥ θ := by
    rw [minNormLeastSquares_def, mulVec_mulVec, mulVec_mulVec, mul_pinv_mul_self]
  refine ⟨himg, ?_⟩
  have hpyth := norm_sq_eq_norm_sq_minNormLeastSquares_add himg.symm
  have hne : θ - minNormLeastSquares X (X *ᵥ θ) ≠ 0 := by
    intro hzero
    apply hθ
    rw [sub_eq_zero.mp hzero]
    exact minNormLeastSquares_mem_range_transpose_mulVecLin X (X *ᵥ θ)
  have hlp_ne : WithLp.toLp 2 (θ - minNormLeastSquares X (X *ᵥ θ)) ≠ 0 := by
    intro hzero
    exact hne (congrArg WithLp.ofLp hzero)
  have hpos : 0 < ‖WithLp.toLp 2 (θ - minNormLeastSquares X (X *ᵥ θ))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hlp_ne)
  have hsq_lt :
      ‖WithLp.toLp 2 (minNormLeastSquares X (X *ᵥ θ))‖ ^ 2 < ‖WithLp.toLp 2 θ‖ ^ 2 := by
    linarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt

/-- **Full-row-rank pseudoinverse formula and zero least-squares residual.** Whenever `X * Xᵀ` is
positive definite (the full-row-rank underdetermined regime), `X.pinv = Xᵀ * (X * Xᵀ)⁻¹` and
`X *ᵥ minNormLeastSquares X y = y` for every `y : m → ℝ`. -/
theorem minNormLeastSquares_of_posDef_mul_transpose [DecidableEq m] {X : Matrix m n ℝ}
    (hX : (X * Xᵀ).PosDef) (y : m → ℝ) :
    X.pinv = Xᵀ * (X * Xᵀ)⁻¹ ∧ X *ᵥ minNormLeastSquares X y = y := by
  have hinj : Function.Injective X.vecMul := by
    intro u v huv
    have h0 : (u - v) ᵥ* X = 0 := by
      rw [sub_vecMul, sub_eq_zero]
      exact huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < dotProduct (u - v) ((X * Xᵀ) *ᵥ (u - v)) := by
      simpa only [star_trivial] using hX.dotProduct_mulVec_pos hsub
    have hzero : dotProduct (u - v) ((X * Xᵀ) *ᵥ (u - v)) = 0 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, h0, zero_dotProduct]
    linarith
  have hpinv : X.pinv = Xᵀ * (X * Xᵀ)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_vecMul_injective hinj
  have hunit : IsUnit (X * Xᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  refine ⟨hpinv, ?_⟩
  rw [minNormLeastSquares_def, mulVec_mulVec, hpinv, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hunit, one_mulVec]

/-- **Signal-cancellation identity.** For `y = linearObservation X θ ω = X *ᵥ θ + ω`, the difference
between the least-squares reconstructions of `y` and of the noiseless measurement `X *ᵥ θ` equals
`X.pinv *ᵥ ω`, independent of the signal `θ`. -/
@[simp]
theorem minNormLeastSquares_linearObservation_sub
    (X : Matrix m n ℝ) (θ : n → ℝ) (ω : m → ℝ) :
    minNormLeastSquares X (linearObservation X θ ω) - minNormLeastSquares X (X *ᵥ θ) =
      X.pinv *ᵥ ω := by
  rw [linearObservation_def, minNormLeastSquares_add, add_sub_cancel_left, minNormLeastSquares_def]

/-- **Norm signal-cancellation identity.** In Euclidean `ℓ²`-norm,
`‖X^\dagger (X θ + ω) - X^\dagger (X θ)‖₂ = ‖X^\dagger ω‖₂`. -/
theorem norm_minNormLeastSquares_linearObservation_sub
    (X : Matrix m n ℝ) (θ : n → ℝ) (ω : m → ℝ) :
    ‖WithLp.toLp 2 (minNormLeastSquares X (linearObservation X θ ω) -
        minNormLeastSquares X (X *ᵥ θ))‖ =
      ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ := by
  rw [minNormLeastSquares_linearObservation_sub]

end MinNormLeastSquares

end Papers.arxiv_2103_10949
