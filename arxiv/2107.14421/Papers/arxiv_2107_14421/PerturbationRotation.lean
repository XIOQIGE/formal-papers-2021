module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueheng Zhang, "On the principal
   eigenvector of a graph", arXiv:2107.14421, https://arxiv.org/abs/2107.14421. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14421.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm
import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Orthogonal Rotation and Single-Edge Perturbation Matrix Bounds

Formalization of the orthogonal rotation construction and single-edge perturbation matrix block
bounds from Section 6.2 of Yueheng Zhang, "On the principal eigenvector of a graph"
(`arXiv:2107.14421`), using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_14421

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Euclidean Norm and Dot-Product Helpers -/

section Helpers

-- Self dot product of a real vector is nonnegative.
private lemma dotProduct_nonneg_self {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Adjoint identity `x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y` for real matrices. -/
theorem dotProduct_mulVec_eq_transpose {m n : Type*} [Fintype m] [Fintype n]
    (x : m → ℝ) (A : Matrix m n ℝ) (y : n → ℝ) : x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Euclidean `PiLp 2` norm of `(EuclideanSpace.equiv ι ℝ).symm u` equals `√(u ⬝ᵥ u)`. -/
theorem norm_toLp_eq_sqrt_dotProduct {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖(EuclideanSpace.equiv ι ℝ).symm u‖ = Real.sqrt (u ⬝ᵥ u) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- Cauchy–Schwarz inequality `|u ⬝ᵥ v| ≤ √(u ⬝ᵥ u) * √(v ⬝ᵥ v)`. -/
theorem abs_dotProduct_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  have hin : ⟪(EuclideanSpace.equiv ι ℝ).symm u, (EuclideanSpace.equiv ι ℝ).symm v⟫_ℝ =
      u ⬝ᵥ v := by
    rw [PiLp.inner_apply]; simp only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
  rw [← hin, ← norm_toLp_eq_sqrt_dotProduct, ← norm_toLp_eq_sqrt_dotProduct]
  exact abs_real_inner_le_norm _ _

/-- Euclidean triangle inequality `√((u + v) ⬝ᵥ (u + v)) ≤ √(u ⬝ᵥ u) + √(v ⬝ᵥ v)`. -/
theorem sqrt_dotProduct_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    Real.sqrt ((u + v) ⬝ᵥ (u + v)) ≤ Real.sqrt (u ⬝ᵥ u) + Real.sqrt (v ⬝ᵥ v) := by
  rw [← norm_toLp_eq_sqrt_dotProduct, ← norm_toLp_eq_sqrt_dotProduct,
    ← norm_toLp_eq_sqrt_dotProduct, map_add]; exact norm_add_le _ _

/-- Euclidean homogeneity `√((r • u) ⬝ᵥ (r • u)) = |r| * √(u ⬝ᵥ u)`. -/
theorem sqrt_dotProduct_smul {ι : Type*} [Fintype ι] (r : ℝ) (u : ι → ℝ) :
    Real.sqrt ((r • u) ⬝ᵥ (r • u)) = |r| * Real.sqrt (u ⬝ᵥ u) := by
  rw [← norm_toLp_eq_sqrt_dotProduct, ← norm_toLp_eq_sqrt_dotProduct, map_smul, norm_smul,
    Real.norm_eq_abs]

/-- Euclidean operator norm bound `√((A *ᵥ u) ⬝ᵥ (A *ᵥ u)) ≤ ‖A‖ * √(u ⬝ᵥ u)`. -/
theorem sqrt_dotProduct_mulVec_le {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (u : ι → ℝ) :
    Real.sqrt ((A *ᵥ u) ⬝ᵥ (A *ᵥ u)) ≤ ‖A‖ * Real.sqrt (u ⬝ᵥ u) := by
  classical
  rw [← norm_toLp_eq_sqrt_dotProduct, ← norm_toLp_eq_sqrt_dotProduct]
  exact A.l2_opNorm_mulVec ((EuclideanSpace.equiv ι ℝ).symm u)

private lemma l2_opNorm_le_of_mulVec_dotProduct_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] (A : Matrix κ ι ℝ) (hA : ∀ u : ι → ℝ, (A *ᵥ u) ⬝ᵥ (A *ᵥ u) ≤ u ⬝ᵥ u) :
    ‖A‖ ≤ 1 := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    have h1 : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := κ) (n := ι)).trans
          LinearMap.toContinuousLinearMap A) x‖ ^ 2 = (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Matrix.toLpLin_apply, dotProduct, Real.norm_eq_abs, sq]
    have h2 : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [h1, h2]; exact hA x.ofLp)

/-- Isometry of `Y *ᵥ ·` when `Yᵀ * Y = 1`. -/
theorem mulVec_dotProduct_eq_of_transpose_mul {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {Y : Matrix V ι ℝ} (hYY : Yᵀ * Y = 1) (z : ι → ℝ) :
    (Y *ᵥ z) ⬝ᵥ (Y *ᵥ z) = z ⬝ᵥ z := by
  rw [dotProduct_mulVec_eq_transpose, dotProduct_comm, Matrix.mulVec_mulVec, hYY,
    Matrix.one_mulVec]

private lemma transpose_mulVec_dotProduct_le {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {Y : Matrix V ι ℝ} (hYY : Yᵀ * Y = 1) (w : V → ℝ) :
    (Yᵀ *ᵥ w) ⬝ᵥ (Yᵀ *ᵥ w) ≤ w ⬝ᵥ w := by
  let v := Yᵀ *ᵥ w; have hnn : 0 ≤ (w - Y *ᵥ v) ⬝ᵥ (w - Y *ᵥ v) := dotProduct_nonneg_self _
  have hdot : w ⬝ᵥ (Y *ᵥ v) = v ⬝ᵥ v := by rw [dotProduct_mulVec_eq_transpose]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hdot, dotProduct_comm (Y *ᵥ v) w, hdot,
    mulVec_dotProduct_eq_of_transpose_mul hYY v] at hnn; linarith

-- Rank-1 matrix-vector product `(u vᵀ) *ᵥ w = (v ⬝ᵥ w) • u` over `ℝ`.
private lemma vecMulVec_mulVec_real {m n : Type*} [Fintype n] (u : m → ℝ) (v w : n → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

end Helpers

/-! ### 1. Rank-1 Inverse Square Root and Orthogonal Rotation -/

section OrthogonalRotation

/-- Explicit inverse square root `(1 + p ⬝ᵥ p)⁻¹/²` of `1 + p pᵀ`. -/
noncomputable def invSqrtOneAddVecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) : Matrix ι ι ℝ :=
  1 - (1 / (Real.sqrt (1 + p ⬝ᵥ p) * (1 + Real.sqrt (1 + p ⬝ᵥ p)))) • Matrix.vecMulVec p p

/-- Definitional unfolding of `invSqrtOneAddVecMulVec`. -/
theorem invSqrtOneAddVecMulVec_def {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    invSqrtOneAddVecMulVec p = 1 -
      (1 / (Real.sqrt (1 + p ⬝ᵥ p) * (1 + Real.sqrt (1 + p ⬝ᵥ p)))) •
        Matrix.vecMulVec p p := by rfl

/-- `invSqrtOneAddVecMulVec p` is symmetric. -/
theorem invSqrtOneAddVecMulVec_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    (invSqrtOneAddVecMulVec p).IsSymm := by
  rw [invSqrtOneAddVecMulVec_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- `invSqrtOneAddVecMulVec p` is Hermitian. -/
theorem invSqrtOneAddVecMulVec_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    (invSqrtOneAddVecMulVec p).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (invSqrtOneAddVecMulVec_isSymm p)

/-- Exact congruence identity `S * (1 + p pᵀ) * S = 1` for `S = invSqrtOneAddVecMulVec p`. -/
theorem invSqrtOneAddVecMulVec_mul_one_add_vecMulVec_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) :
    invSqrtOneAddVecMulVec p * (1 + Matrix.vecMulVec p p) * invSqrtOneAddVecMulVec p = 1 := by
  set s := p ⬝ᵥ p; have hs_nn : 0 ≤ s := dotProduct_nonneg_self p
  set r := Real.sqrt (1 + s); have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
  set a := 1 / (r * (1 + r)); set P : Matrix ι ι ℝ := Matrix.vecMulVec p p
  have hPP : P * P = s • P := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show ∑ k : ι, p i * p k * (p k * p j) = ∑ k : ι, p k * p k * (p i * p j) from
      Finset.sum_congr rfl fun _ _ ↦ by ring, ← Finset.sum_mul]; rfl
  rw [invSqrtOneAddVecMulVec_def]; change (1 - a • P) * (1 + P) * (1 - a • P) = 1
  have hexp : (1 - a • P) * (1 + P) * (1 - a • P) =
      1 + (1 - 2 * a + (a ^ 2 - 2 * a) * s + a ^ 2 * s ^ 2) • P := by
    simp only [sub_mul, mul_sub, mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hPP, smul_smul]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hcoeff : 1 - 2 * a + (a ^ 2 - 2 * a) * s + a ^ 2 * s ^ 2 = 0 := by
    rw [show s = r ^ 2 - 1 by linarith]; dsimp only [a]
    have h1r : 1 + r ≠ 0 := by linarith
    have hr0 : r ≠ 0 := hr_pos.ne'; field_simp; ring
  rw [hexp, hcoeff, zero_smul, add_zero]

/-- Rotated unit vector `(x + Y *ᵥ p) / √(1 + p ⬝ᵥ p)`. -/
noncomputable def rotatedUnitVec {V ι : Type*} [Fintype ι]
    (x : V → ℝ) (Y : Matrix V ι ℝ) (p : ι → ℝ) : V → ℝ :=
  (1 / Real.sqrt (1 + p ⬝ᵥ p)) • (x + Y *ᵥ p)

/-- Definitional unfolding of `rotatedUnitVec`. -/
theorem rotatedUnitVec_def {V ι : Type*} [Fintype ι] (x : V → ℝ) (Y : Matrix V ι ℝ) (p : ι → ℝ) :
    rotatedUnitVec x Y p = (1 / Real.sqrt (1 + p ⬝ᵥ p)) • (x + Y *ᵥ p) := by rfl

/-- Rotated orthogonal complement matrix `(Y - x pᵀ) * (1 + p pᵀ)⁻¹/²`. -/
noncomputable def rotatedOrthoCols {V ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : V → ℝ) (Y : Matrix V ι ℝ) (p : ι → ℝ) : Matrix V ι ℝ :=
  (Y - Matrix.vecMulVec x p) * invSqrtOneAddVecMulVec p

/-- Definitional unfolding of `rotatedOrthoCols`. -/
theorem rotatedOrthoCols_def {V ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : V → ℝ) (Y : Matrix V ι ℝ) (p : ι → ℝ) :
    rotatedOrthoCols x Y p = (Y - Matrix.vecMulVec x p) * invSqrtOneAddVecMulVec p := by rfl

/-- The rotated vector `rotatedUnitVec x Y p` has Euclidean norm `1`. -/
theorem rotatedUnitVec_dot_self {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {x : V → ℝ} {Y : Matrix V ι ℝ} (hx : x ⬝ᵥ x = 1) (hYY : Yᵀ * Y = 1) (hYx : Yᵀ *ᵥ x = 0)
    (p : ι → ℝ) : rotatedUnitVec x Y p ⬝ᵥ rotatedUnitVec x Y p = 1 := by
  have h1s : 0 < 1 + p ⬝ᵥ p := by linarith [dotProduct_nonneg_self p]
  have hxYp : x ⬝ᵥ (Y *ᵥ p) = 0 := by rw [dotProduct_mulVec_eq_transpose, hYx, zero_dotProduct]
  have hsum : (x + Y *ᵥ p) ⬝ᵥ (x + Y *ᵥ p) = 1 + p ⬝ᵥ p := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hx, hxYp,
      dotProduct_comm (Y *ᵥ p) x, hxYp, mulVec_dotProduct_eq_of_transpose_mul hYY p]; ring
  rw [rotatedUnitVec_def, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hsum]
  have hne : Real.sqrt (1 + p ⬝ᵥ p) ≠ 0 := Real.sqrt_ne_zero'.mpr h1s
  field_simp; rw [Real.sq_sqrt h1s.le]

/-- The columns of `rotatedOrthoCols x Y p` are orthonormal: `Y_tildeᵀ * Y_tilde = 1`. -/
theorem rotatedOrthoCols_transpose_mul_self {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {x : V → ℝ} {Y : Matrix V ι ℝ} (hx : x ⬝ᵥ x = 1) (hYY : Yᵀ * Y = 1) (hYx : Yᵀ *ᵥ x = 0)
    (p : ι → ℝ) : (rotatedOrthoCols x Y p)ᵀ * rotatedOrthoCols x Y p = 1 := by
  have hYxp : Yᵀ * Matrix.vecMulVec x p = 0 := by
    ext i j; have hi := congrFun hYx i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.zero_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
    rw [show ∑ k : V, Y k i * (x k * p j) = (∑ k : V, Y k i * x k) * p j by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hi, zero_mul]
  have hpxY : Matrix.vecMulVec p x * Y = 0 := by
    rw [← Matrix.transpose_transpose (Matrix.vecMulVec p x * Y), Matrix.transpose_mul,
      Matrix.transpose_vecMulVec, hYxp, Matrix.transpose_zero]
  have hmid : (Yᵀ - Matrix.vecMulVec p x) * (Y - Matrix.vecMulVec x p) =
      1 + Matrix.vecMulVec p p := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hYY, hYxp, hpxY,
      Matrix.vecMulVec_mul_vecMulVec, hx, one_smul, sub_zero, zero_sub, sub_neg_eq_add]
  calc (rotatedOrthoCols x Y p)ᵀ * rotatedOrthoCols x Y p
      = invSqrtOneAddVecMulVec p * ((Yᵀ - Matrix.vecMulVec p x) * (Y - Matrix.vecMulVec x p)) *
          invSqrtOneAddVecMulVec p := by
        rw [rotatedOrthoCols_def, Matrix.transpose_mul, invSqrtOneAddVecMulVec_isSymm p,
          Matrix.transpose_sub, Matrix.transpose_vecMulVec]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hmid]; exact invSqrtOneAddVecMulVec_mul_one_add_vecMulVec_mul p

/-- `rotatedUnitVec x Y p` is orthogonal to all columns of `rotatedOrthoCols x Y p`. -/
theorem rotatedOrthoCols_transpose_mulVec_rotatedUnitVec {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {x : V → ℝ} {Y : Matrix V ι ℝ} (hx : x ⬝ᵥ x = 1) (hYY : Yᵀ * Y = 1)
    (hYx : Yᵀ *ᵥ x = 0) (p : ι → ℝ) :
    (rotatedOrthoCols x Y p)ᵀ *ᵥ rotatedUnitVec x Y p = 0 := by
  have hxYp : x ⬝ᵥ (Y *ᵥ p) = 0 := by rw [dotProduct_mulVec_eq_transpose, hYx, zero_dotProduct]
  have hcore : (Yᵀ - Matrix.vecMulVec p x) *ᵥ (x + Y *ᵥ p) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, hYx, Matrix.mulVec_mulVec, hYY,
      Matrix.one_mulVec, zero_add, vecMulVec_mulVec_real, vecMulVec_mulVec_real, hx, hxYp,
      one_smul, zero_smul, add_zero, sub_self]
  rw [rotatedOrthoCols_def, rotatedUnitVec_def, Matrix.transpose_mul,
    invSqrtOneAddVecMulVec_isSymm p, Matrix.transpose_sub, Matrix.transpose_vecMulVec,
    Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hcore, Matrix.mulVec_zero, smul_zero]

/-- Proposition `frac_use`: if `x` is unit and orthogonal to the orthonormal columns of `Y`, then
the rotated pair `(rotatedUnitVec x Y p, rotatedOrthoCols x Y p)` is orthonormal. -/
theorem rotatedBasis_orthonormal {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {x : V → ℝ} {Y : Matrix V ι ℝ} (hx : x ⬝ᵥ x = 1) (hYY : Yᵀ * Y = 1) (hYx : Yᵀ *ᵥ x = 0)
    (p : ι → ℝ) :
    rotatedUnitVec x Y p ⬝ᵥ rotatedUnitVec x Y p = 1 ∧
      (rotatedOrthoCols x Y p)ᵀ * rotatedOrthoCols x Y p = 1 ∧
      (rotatedOrthoCols x Y p)ᵀ *ᵥ rotatedUnitVec x Y p = 0 :=
  ⟨rotatedUnitVec_dot_self hx hYY hYx p, rotatedOrthoCols_transpose_mul_self hx hYY hYx p,
    rotatedOrthoCols_transpose_mulVec_rotatedUnitVec hx hYY hYx p⟩

/-- Completeness of the rotated orthonormal basis when `|V| = |ι| + 1`:
`x_tilde x_tildeᵀ + Y_tilde Y_tildeᵀ = 1`. -/
theorem rotatedBasis_completeness {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] (hcard : Fintype.card V = Fintype.card ι + 1)
    {x : V → ℝ} {Y : Matrix V ι ℝ} (hx : x ⬝ᵥ x = 1) (hYY : Yᵀ * Y = 1) (hYx : Yᵀ *ᵥ x = 0)
    (p : ι → ℝ) :
    Matrix.vecMulVec (rotatedUnitVec x Y p) (rotatedUnitVec x Y p) +
        rotatedOrthoCols x Y p * (rotatedOrthoCols x Y p)ᵀ = 1 := by
  let x' := rotatedUnitVec x Y p; let Y' := rotatedOrthoCols x Y p
  let U : Matrix V (Unit ⊕ ι) ℝ := Matrix.fromCols (Matrix.replicateCol Unit x') Y'
  have hUtU : Uᵀ * U = 1 := by
    ext a b; rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · simpa [U, dotProduct, Matrix.mul_apply] using rotatedUnitVec_dot_self hx hYY hYx p
    · simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using
        congrFun (rotatedOrthoCols_transpose_mulVec_rotatedUnitVec hx hYY hYx p) j
    · simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        congrFun (rotatedOrthoCols_transpose_mulVec_rotatedUnitVec hx hYY hYx p) i
    · simpa [U, Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (rotatedOrthoCols_transpose_mul_self hx hYY hYx p) i) j
  have hcard' : Fintype.card (Unit ⊕ ι) = Fintype.card V := by
    simp [Fintype.card_sum, hcard, add_comm]
  rw [← (Matrix.mul_eq_one_comm_of_card_eq (Unit ⊕ ι) V ℝ hcard').mp hUtU]; ext u v
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, U, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr]; rfl

end OrthogonalRotation

/-! ### 2. Single-Edge Perturbation Matrix and Block Bounds -/

section EdgePerturbation

/-- Symmetric single-edge perturbation matrix with entries `s` at `(u, v)` and `(v, u)` when
`u ≠ v`, and `0` elsewhere. -/
def edgePerturbMatrix {V : Type*} [DecidableEq V] (u v : V) (s : ℝ) : Matrix V V ℝ :=
  Matrix.of fun x y ↦ if u ≠ v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) then s else 0

/-- Definitional unfolding of `edgePerturbMatrix`. -/
theorem edgePerturbMatrix_def {V : Type*} [DecidableEq V] (u v : V) (s : ℝ) :
    edgePerturbMatrix u v s = Matrix.of fun x y ↦
      if u ≠ v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) then s else 0 := by rfl

/-- Entrywise evaluation of `edgePerturbMatrix`. -/
@[simp, grind =]
theorem edgePerturbMatrix_apply {V : Type*} [DecidableEq V] (u v x y : V) (s : ℝ) :
    edgePerturbMatrix u v s x y =
      if u ≠ v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) then s else 0 := by rfl

/-- `edgePerturbMatrix u v s` is symmetric. -/
theorem edgePerturbMatrix_isSymm {V : Type*} [DecidableEq V] (u v : V) (s : ℝ) :
    (edgePerturbMatrix u v s).IsSymm := by
  ext x y; simp only [Matrix.transpose_apply, edgePerturbMatrix_apply]
  have hiff : (u ≠ v ∧ ((y = u ∧ x = v) ∨ (y = v ∧ x = u))) ↔
      (u ≠ v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) := by tauto
  simp only [hiff]

/-- `edgePerturbMatrix u v s` is Hermitian. -/
theorem edgePerturbMatrix_isHermitian {V : Type*} [DecidableEq V] (u v : V) (s : ℝ) :
    (edgePerturbMatrix u v s).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (edgePerturbMatrix_isSymm u v s)

/-- Adding a non-edge `{u, v}` adds `edgePerturbMatrix u v 1` to the adjacency matrix. -/
theorem adjMatrix_addEdge_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    (addEdge G u v).adjMatrix ℝ = G.adjMatrix ℝ + edgePerturbMatrix u v 1 := by
  ext x y
  simp only [Matrix.add_apply, SimpleGraph.adjMatrix_apply, addEdge_adj, edgePerturbMatrix_apply]
  by_cases hG : G.Adj x y <;> by_cases hxy : u ≠ v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
  · rcases hxy with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exacts [absurd hG hn, absurd hG.symm hn]
  all_goals simp [hG, hxy]

/-- Deleting an edge `{u, v}` adds `edgePerturbMatrix u v (-1)` to the adjacency matrix. -/
theorem adjMatrix_delEdge_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hadj : G.Adj u v) :
    (delEdge G u v).adjMatrix ℝ = G.adjMatrix ℝ + edgePerturbMatrix u v (-1) := by
  ext x y
  simp only [Matrix.add_apply, SimpleGraph.adjMatrix_apply, delEdge_adj, edgePerturbMatrix_apply,
    ne_eq, Sym2.eq_iff]
  have huv : u ≠ v := hadj.ne
  by_cases hG : G.Adj x y <;> by_cases hpair : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · simp [hG, huv, hpair]
  · simp [hG, huv, hpair]
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [absurd hadj hG, absurd hadj.symm hG]
  · simp [hG, hpair]

/-- For `|s| ≤ 1`, `edgePerturbMatrix u v s` is a Euclidean contraction:
`(E *ᵥ w) ⬝ᵥ (E *ᵥ w) ≤ w ⬝ᵥ w`. -/
theorem edgePerturbMatrix_norm_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} {s : ℝ} (hs : |s| ≤ 1) (w : V → ℝ) :
    (edgePerturbMatrix u v s *ᵥ w) ⬝ᵥ (edgePerturbMatrix u v s *ᵥ w) ≤ w ⬝ᵥ w := by
  by_cases huv : u = v
  · subst huv; rw [show edgePerturbMatrix u u s = 0 by ext x y; simp, Matrix.zero_mulVec,
      dotProduct_zero]; exact dotProduct_nonneg_self w
  · have hmul : ∀ z : V, (edgePerturbMatrix u v s *ᵥ w) z =
        if z = u then s * w v else if z = v then s * w u else 0 := fun z ↦ by
      rw [Matrix.mulVec, dotProduct]
      by_cases h1 : z = u
      · subst h1; simp only [edgePerturbMatrix_apply, ite_mul, zero_mul]
        rw [Fintype.sum_eq_single v (fun y hy ↦ by simp [huv, hy])]; simp [huv]
      · by_cases h2 : z = v
        · subst h2; simp only [edgePerturbMatrix_apply, ite_mul, zero_mul]
          rw [Fintype.sum_eq_single u (fun y hy ↦ by simp [h1, hy])]; simp [h1, huv]
        · simp [h1, h2]
    have hLHS : (edgePerturbMatrix u v s *ᵥ w) ⬝ᵥ (edgePerturbMatrix u v s *ᵥ w) =
        s ^ 2 * (w u ^ 2 + w v ^ 2) := by
      simp only [dotProduct]; rw [Fintype.sum_eq_add u v huv]
      · simp [hmul u, hmul v, Ne.symm huv]; ring
      · intro z ⟨h1, h2⟩; simp [hmul z, h1, h2]
    have hsub : w u ^ 2 + w v ^ 2 ≤ w ⬝ᵥ w := by
      rw [show w u ^ 2 + w v ^ 2 = ∑ z ∈ ({u, v} : Finset V), w z * w z by
        rw [Finset.sum_pair huv]; ring, dotProduct]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ mul_self_nonneg _
    have hs2 : s ^ 2 ≤ 1 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
    rw [hLHS]; nlinarith [sq_nonneg (w u), sq_nonneg (w v)]

/-- Euclidean operator norm of `edgePerturbMatrix u v s` is at most `1` when `|s| ≤ 1`. -/
theorem l2_opNorm_edgePerturbMatrix_le {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} {s : ℝ} (hs : |s| ≤ 1) : ‖edgePerturbMatrix u v s‖ ≤ 1 :=
  l2_opNorm_le_of_mulVec_dotProduct_le _ fun w ↦ edgePerturbMatrix_norm_sq_le hs w

/-- Observation `local_idk` (scalar block): `|e₁₁| = |x ⬝ᵥ (E *ᵥ x)| ≤ 1`. -/
theorem abs_edgePerturb_e11_le {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → ℝ} (hx : x ⬝ᵥ x = 1) {u v : V} {s : ℝ} (hs : |s| ≤ 1) :
    |x ⬝ᵥ (edgePerturbMatrix u v s *ᵥ x)| ≤ 1 := by
  have hcs := abs_dotProduct_le_sqrt_mul_sqrt x (edgePerturbMatrix u v s *ᵥ x)
  have hE := Real.sqrt_le_sqrt (edgePerturbMatrix_norm_sq_le (u := u) (v := v) hs x)
  rw [hx, Real.sqrt_one, one_mul] at hcs; rw [hx, Real.sqrt_one] at hE; exact hcs.trans hE

/-- Observation `local_idk` (vector block): `e₂₁ ⬝ᵥ e₂₁ ≤ 1` for `e₂₁ = Yᵀ *ᵥ (E *ᵥ x)`. -/
theorem dotProduct_edgePerturb_e21_le {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] {x : V → ℝ} {Y : Matrix V ι ℝ} (hx : x ⬝ᵥ x = 1) (hYY : Yᵀ * Y = 1)
    {u v : V} {s : ℝ} (hs : |s| ≤ 1) :
    (Yᵀ *ᵥ (edgePerturbMatrix u v s *ᵥ x)) ⬝ᵥ (Yᵀ *ᵥ (edgePerturbMatrix u v s *ᵥ x)) ≤ 1 :=
  (transpose_mulVec_dotProduct_le hYY _).trans ((edgePerturbMatrix_norm_sq_le hs x).trans hx.le)

/-- Observation `local_idk` (matrix block quadratic contraction):
`(E₂₂ *ᵥ z) ⬝ᵥ (E₂₂ *ᵥ z) ≤ z ⬝ᵥ z` for `E₂₂ = Yᵀ * E * Y`. -/
theorem dotProduct_edgePerturb_E22_mulVec_le {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {Y : Matrix V ι ℝ} (hYY : Yᵀ * Y = 1) {u v : V} {s : ℝ}
    (hs : |s| ≤ 1) (z : ι → ℝ) :
    ((Yᵀ * edgePerturbMatrix u v s * Y) *ᵥ z) ⬝ᵥ
        ((Yᵀ * edgePerturbMatrix u v s * Y) *ᵥ z) ≤ z ⬝ᵥ z := by
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  exact (transpose_mulVec_dotProduct_le hYY _).trans
    ((edgePerturbMatrix_norm_sq_le hs _).trans (mulVec_dotProduct_eq_of_transpose_mul hYY z).le)

/-- Observation `local_idk` (matrix block operator norm): `‖Yᵀ * E * Y‖ ≤ 1`. -/
theorem l2_opNorm_edgePerturb_E22_le {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] {Y : Matrix V ι ℝ} (hYY : Yᵀ * Y = 1) {u v : V} {s : ℝ} (hs : |s| ≤ 1) :
    ‖Yᵀ * edgePerturbMatrix u v s * Y‖ ≤ 1 :=
  l2_opNorm_le_of_mulVec_dotProduct_le _ (dotProduct_edgePerturb_E22_mulVec_le hYY hs)

end EdgePerturbation

end Papers.arxiv_2107_14421
