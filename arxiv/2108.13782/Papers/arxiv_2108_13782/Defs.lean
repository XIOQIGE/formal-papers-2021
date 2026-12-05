module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyang Zhang, Chao Shen, Bo Ai, Zhangdui
   Zhong, "Robust Symbol-Level Precoding and Passive Beamforming for IRS-Aided Communications",
   arXiv:2108.13782 (v1), https://arxiv.org/abs/2108.13782. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-!
# Signal Model, Realification, Pilot Estimation, and CIR Constraints

This module formalizes Sections II.A–II.C (Eqs. (1)–(15) and Remark 1) of Guangyang Zhang,
Chao Shen, Bo Ai, and Zhangdui Zhong, *Robust Symbol-Level Precoding and Passive Beamforming for
IRS-Aided Communications* (`arXiv:2108.13782v1`).

All Euclidean vector norms use Mathlib's canonical `EuclideanSpace` norm `‖WithLp.toLp 2 v‖`, and
all matrix Frobenius norms use Mathlib's canonical `Matrix.Norms.Frobenius` norm `‖A‖`.

## Main declarations

* `realVec`, `complexOfRealVec`, `realMat`: complex-to-real vector and block-matrix
  transformations (Eqs. (2a)–(2d), Eq. (3)) with Euclidean and Frobenius norm identities.
* `concatChannel`, `receivedSignal`, `receivedSignal_eq_concatChannel`, `thetaRow`,
  `thetaRealMat`, `realVec_receivedSignal_eq`: complex and realified IRS signal models
  (Eqs. (1) and (4)).
* `pilotReceived`, `IsOrthonormalPilots`, `pilotMatchedFilter_eq`, `estimatedConcatChannel`,
  `pilotNoiseError`, `estimatedConcatChannel_eq`, `channelEstError`: orthogonal-pilot channel
  estimation model (Eqs. (5)–(8)).
* `vec2`, `cirConstraint`, `cirConstraint_iff_forall_row`, `qpskA`, `qpskB`, `qpskCIR`,
  `mem_qpskCIR_iff`, `qpskSecondQuadPoint_mem_qpskCIR`: CIR polyhedra and Remark 1 QPSK example
  (Eqs. (9)–(11)).
* `tildeTheta`, `cirMat`, `cirMat_eq_kronecker`, `vecMul_thetaRealMat_eq_tildeTheta_cirMat`,
  `cirRow_iff_tildeTheta_cirMat`, `norm_vecMul_cirMat`: Kronecker-structured CIR matrix
  $\mathbf{D}_{k,i}$ (Eqs. (12)–(14)).
* `modulusSelector`, `norm_sq_modulusSelector_mulVec`,
  `norm_modulusSelector_tildeTheta_eq_one_iff`, `norm_eq_sqrt_card_of_modulusSelector`:
  unit-modulus selector matrix $\mathbf{B}_n$ (Eq. (15)).

## Formalization Notes

Purely typographical codomain slips on lines 180 and 280 write
$\mathbf{\Theta} \in \mathbb{C}^{2 \times 2N}$ and
$\bar{\bm{\Delta}}_k \in \mathbb{C}^{2N \times 2M}$ where $\mathcal{T}$ is real-valued by Eq. (3).
-/

public section

open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2108_13782

/-! ### 1. Complex-to-Real Transformations and Canonical Norm Identities (Eqs. (2)–(3), (8)) -/

/-- Real stacked vector representation
$\tilde{\mathbf{x}} = [\Re(\mathbf{x}^T), \Im(\mathbf{x}^T)]^T$
of a complex vector $\mathbf{x} : n \to \mathbb{C}$ (Section II.A, Eqs. (2a)–(2c)). -/
def realVec {n : Type*} (x : n → ℂ) : n ⊕ n → ℝ :=
  Sum.elim (fun i ↦ (x i).re) (fun i ↦ (x i).im)

theorem realVec_def {n : Type*} (x : n → ℂ) :
    realVec x = Sum.elim (fun i ↦ (x i).re) (fun i ↦ (x i).im) := by
  rfl

@[simp, grind =]
theorem realVec_inl {n : Type*} (x : n → ℂ) (i : n) :
    realVec x (Sum.inl i) = (x i).re := by
  rfl

@[simp, grind =]
theorem realVec_inr {n : Type*} (x : n → ℂ) (i : n) :
    realVec x (Sum.inr i) = (x i).im := by
  rfl

/-- Inverse transformation reconstructing a complex vector $n \to \mathbb{C}$ from its real stacked
representation $n \oplus n \to \mathbb{R}$. -/
def complexOfRealVec {n : Type*} (v : n ⊕ n → ℝ) : n → ℂ :=
  fun i ↦ ⟨v (Sum.inl i), v (Sum.inr i)⟩

theorem complexOfRealVec_def {n : Type*} (v : n ⊕ n → ℝ) :
    complexOfRealVec v = fun i ↦ ⟨v (Sum.inl i), v (Sum.inr i)⟩ := by
  rfl

@[simp, grind =]
theorem complexOfRealVec_apply {n : Type*} (v : n ⊕ n → ℝ) (i : n) :
    complexOfRealVec v i = ⟨v (Sum.inl i), v (Sum.inr i)⟩ := by
  rfl

@[grind =]
theorem complexOfRealVec_re {n : Type*} (v : n ⊕ n → ℝ) (i : n) :
    (complexOfRealVec v i).re = v (Sum.inl i) := by
  rfl

@[grind =]
theorem complexOfRealVec_im {n : Type*} (v : n ⊕ n → ℝ) (i : n) :
    (complexOfRealVec v i).im = v (Sum.inr i) := by
  rfl

@[simp, grind =]
theorem complexOfRealVec_realVec {n : Type*} (x : n → ℂ) :
    complexOfRealVec (realVec x) = x := by
  ext i
  rfl

@[simp, grind =]
theorem realVec_complexOfRealVec {n : Type*} (v : n ⊕ n → ℝ) :
    realVec (complexOfRealVec v) = v := by
  ext (i | i) <;> rfl

@[simp, grind =]
theorem realVec_zero {n : Type*} :
    realVec (0 : n → ℂ) = 0 := by
  ext (i | i) <;> rfl

@[simp, grind =]
theorem realVec_add {n : Type*} (x y : n → ℂ) :
    realVec (x + y) = realVec x + realVec y := by
  ext (i | i) <;> rfl

@[simp, grind =]
theorem realVec_sub {n : Type*} (x y : n → ℂ) :
    realVec (x - y) = realVec x - realVec y := by
  ext (i | i) <;> rfl

@[simp, grind =]
theorem realVec_neg {n : Type*} (x : n → ℂ) :
    realVec (-x) = -realVec x := by
  ext (i | i) <;> rfl

@[simp, grind =]
theorem realVec_smul {n : Type*} (c : ℝ) (x : n → ℂ) :
    realVec (c • x) = c • realVec x := by
  ext (i | i) <;> simp [Complex.real_smul]

/-- Complex-to-real block-matrix transformation operator
$\mathcal{T}(\mathbf{U}) = \begin{bmatrix} \Re(\mathbf{U}) & -\Im(\mathbf{U}) \\
\Im(\mathbf{U}) & \Re(\mathbf{U}) \end{bmatrix} \in \mathbb{R}^{2m \times 2n}$
(Section II.A, Eq. (3), line 167). -/
def realMat {m n : Type*} (U : Matrix m n ℂ) : Matrix (m ⊕ m) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (U.map Complex.re) (-U.map Complex.im) (U.map Complex.im) (U.map Complex.re)

theorem realMat_def {m n : Type*} (U : Matrix m n ℂ) :
    realMat U =
      Matrix.fromBlocks (U.map Complex.re) (-U.map Complex.im)
        (U.map Complex.im) (U.map Complex.re) := by
  rfl

@[simp, grind =]
theorem realMat_inl_inl {m n : Type*} (U : Matrix m n ℂ) (i : m) (j : n) :
    realMat U (Sum.inl i) (Sum.inl j) = (U i j).re := by
  rfl

@[simp, grind =]
theorem realMat_inl_inr {m n : Type*} (U : Matrix m n ℂ) (i : m) (j : n) :
    realMat U (Sum.inl i) (Sum.inr j) = -(U i j).im := by
  rfl

@[simp, grind =]
theorem realMat_inr_inl {m n : Type*} (U : Matrix m n ℂ) (i : m) (j : n) :
    realMat U (Sum.inr i) (Sum.inl j) = (U i j).im := by
  rfl

@[simp, grind =]
theorem realMat_inr_inr {m n : Type*} (U : Matrix m n ℂ) (i : m) (j : n) :
    realMat U (Sum.inr i) (Sum.inr j) = (U i j).re := by
  rfl

@[simp, grind =]
theorem realMat_zero {m n : Type*} :
    realMat (0 : Matrix m n ℂ) = 0 := by
  ext (i | i) (j | j) <;> simp

@[simp, grind =]
theorem realMat_one {n : Type*} [DecidableEq n] :
    realMat (1 : Matrix n n ℂ) = 1 := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp, grind =]
theorem realMat_add {m n : Type*} (U V : Matrix m n ℂ) :
    realMat (U + V) = realMat U + realMat V := by
  ext (i | i) (j | j) <;>
    simp only [realMat_inl_inl, realMat_inl_inr, realMat_inr_inl, realMat_inr_inr,
      Matrix.add_apply, Complex.add_re, Complex.add_im]
  ring

@[simp, grind =]
theorem realMat_sub {m n : Type*} (U V : Matrix m n ℂ) :
    realMat (U - V) = realMat U - realMat V := by
  ext (i | i) (j | j) <;>
    simp only [realMat_inl_inl, realMat_inl_inr, realMat_inr_inl, realMat_inr_inr,
      Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
  ring

@[simp, grind =]
theorem realMat_neg {m n : Type*} (U : Matrix m n ℂ) :
    realMat (-U) = -realMat U := by
  ext (i | i) (j | j) <;> simp

@[simp, grind =]
theorem realMat_smul {m n : Type*} (c : ℝ) (U : Matrix m n ℂ) :
    realMat (c • U) = c • realMat U := by
  ext (i | i) (j | j) <;> simp [Complex.real_smul, mul_neg]

/-- Transpose of $\mathcal{T}(\mathbf{U})$ equals $\mathcal{T}(\mathbf{U}^H)$. -/
theorem realMat_transpose_conjTranspose {m n : Type*} (U : Matrix m n ℂ) :
    (realMat U)ᵀ = realMat Uᴴ := by
  ext (i | i) (j | j) <;> simp

/-- Multiplicativity of the block-matrix transformation $\mathcal{T}(\mathbf{U}\mathbf{V}) =
\mathcal{T}(\mathbf{U})\mathcal{T}(\mathbf{V})$. -/
theorem realMat_mul {l m n : Type*} [Fintype m]
    (U : Matrix l m ℂ) (V : Matrix m n ℂ) :
    realMat (U * V) = realMat U * realMat V := by
  ext (i | i) (j | j) <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, realMat_inl_inl, realMat_inl_inr,
      realMat_inr_inl, realMat_inr_inr, Complex.re_sum, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib] <;>
    refine Finset.sum_congr rfl (fun k _ ↦ by ring)

/-- Compatibility of $\mathcal{T}$ with matrix-vector multiplication:
$\mathcal{T}(\mathbf{U})\tilde{\mathbf{x}} = \widetilde{\mathbf{U}\mathbf{x}}$. -/
theorem realMat_mulVec_realVec {m n : Type*} [Fintype n]
    (U : Matrix m n ℂ) (x : n → ℂ) :
    (realMat U).mulVec (realVec x) = realVec (U.mulVec x) := by
  ext (i | i) <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, realMat_inl_inl, realMat_inl_inr,
      realMat_inr_inl, realMat_inr_inr, realVec_inl, realVec_inr, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl (fun k _ ↦ by ring)

/-! ### 2. Canonical Euclidean and Frobenius Norm Lemmas -/

/-- Squared Euclidean norm of a real vector as a sum of squares. -/
theorem norm_toLp_sq_eq_sum {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : n, (v i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm of a real vector equals its self dot product. -/
theorem norm_toLp_sq_eq_dotProduct {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [norm_toLp_sq_eq_sum]
  simp [dotProduct, sq]

/-- Squared Euclidean norm of a complex vector as a sum of `Complex.normSq`. -/
theorem norm_toLp_complex_sq_eq_sum {n : Type*} [Fintype n] (x : n → ℂ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : n, Complex.normSq (x i) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Complex.sq_norm]

/-- Realification preserves the squared Euclidean norm:
$\|\tilde{\mathbf{x}}\|_2^2 = \|\mathbf{x}\|_2^2$. -/
@[grind =]
theorem norm_toLp_realVec_sq {n : Type*} [Fintype n] (x : n → ℂ) :
    ‖WithLp.toLp 2 (realVec x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [norm_toLp_sq_eq_sum, norm_toLp_complex_sq_eq_sum]
  simp [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Complex.normSq_apply, sq]

/-- Realification preserves the Euclidean norm:
$\|\tilde{\mathbf{x}}\|_2 = \|\mathbf{x}\|_2$. -/
@[simp, grind =]
theorem norm_toLp_realVec {n : Type*} [Fintype n] (x : n → ℂ) :
    ‖WithLp.toLp 2 (realVec x)‖ = ‖WithLp.toLp 2 x‖ := by
  have h := congrArg Real.sqrt (norm_toLp_realVec_sq x)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- Squared Frobenius norm of a real matrix as a double sum of squares. -/
theorem frobenius_norm_sq_real {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ by positivity))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Squared Frobenius norm of a complex matrix as a double sum of `Complex.normSq`. -/
theorem frobenius_norm_sq_complex {m n : Type*} [Fintype m] [Fintype n] (U : Matrix m n ℂ) :
    ‖U‖ ^ 2 = ∑ i : m, ∑ j : n, Complex.normSq (U i j) := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖U i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ by positivity))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num [Real.rpow_two, Complex.sq_norm]

/-- Squared Frobenius norm under $\mathcal{T}$:
$\|\mathcal{T}(\mathbf{U})\|_F^2 = 2 \|\mathbf{U}\|_F^2$. -/
@[grind =]
theorem frobenius_norm_sq_realMat {m n : Type*} [Fintype m] [Fintype n] (U : Matrix m n ℂ) :
    ‖realMat U‖ ^ 2 = 2 * ‖U‖ ^ 2 := by
  rw [frobenius_norm_sq_real, frobenius_norm_sq_complex]
  simp only [Fintype.sum_sum_type, realMat_inl_inl, realMat_inl_inr, realMat_inr_inl,
    realMat_inr_inr, neg_sq, Complex.normSq_apply, ← sq, two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))

/-- Frobenius norm under $\mathcal{T}$:
$\|\mathcal{T}(\mathbf{U})\|_F = \sqrt{2} \|\mathbf{U}\|_F$. -/
@[simp, grind =]
theorem frobenius_norm_realMat {m n : Type*} [Fintype m] [Fintype n] (U : Matrix m n ℂ) :
    ‖realMat U‖ = Real.sqrt 2 * ‖U‖ := by
  have h := congrArg Real.sqrt (frobenius_norm_sq_realMat U)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (norm_nonneg _)] at h
  exact h

/-- Error-radius equivalence connecting Eq. (8)
($\|\bm{\Delta}_k\|_F \le \frac{\sqrt{2}}{2}\delta_k$, line 199) and Eq. (16b)
($\|\bar{\bm{\Delta}}_k\|_F \le \delta_k$ for $\bar{\bm{\Delta}}_k = \mathcal{T}(\bm{\Delta}_k)$,
line 285). -/
theorem frobenius_norm_le_sqrt_two_div_two_iff {m n : Type*} [Fintype m] [Fintype n]
    (Δ : Matrix m n ℂ) {δ : ℝ} :
    ‖Δ‖ ≤ Real.sqrt 2 / 2 * δ ↔ ‖realMat Δ‖ ≤ δ := by
  rw [frobenius_norm_realMat]
  have h2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linarith
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    calc
      Real.sqrt 2 * ‖Δ‖ ≤ Real.sqrt 2 * (Real.sqrt 2 / 2 * δ) := hmul
      _ = (Real.sqrt 2 * (Real.sqrt 2 / 2)) * δ := by ring
      _ = δ := by rw [h2, one_mul]
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ Real.sqrt 2 / 2 by positivity)
    calc
      ‖Δ‖ = (Real.sqrt 2 / 2) * (Real.sqrt 2 * ‖Δ‖) := by
        have : (Real.sqrt 2 / 2) * Real.sqrt 2 = 1 := by linarith
        calc
          ‖Δ‖ = 1 * ‖Δ‖ := (one_mul _).symm
          _ = ((Real.sqrt 2 / 2) * Real.sqrt 2) * ‖Δ‖ := by rw [this]
          _ = (Real.sqrt 2 / 2) * (Real.sqrt 2 * ‖Δ‖) := by ring
      _ ≤ Real.sqrt 2 / 2 * δ := hmul

/-! ### 3. Signal Model without Direct Links (Section II.A, Eqs. (1) and (4)) -/

/-- Concatenated BS-IRS-user channel $\mathbf{H}_k \triangleq \mathrm{diag}(\mathbf{h}_k^H)
\mathbf{G} \in \mathbb{C}^{N \times M}$ (Section II.A, line 154). -/
def concatChannel {N M : Type*} [DecidableEq N] [Fintype N]
    (h : N → ℂ) (G : Matrix N M ℂ) : Matrix N M ℂ :=
  Matrix.diagonal (fun n ↦ star (h n)) * G

theorem concatChannel_def {N M : Type*} [DecidableEq N] [Fintype N]
    (h : N → ℂ) (G : Matrix N M ℂ) :
    concatChannel h G = Matrix.diagonal (fun n ↦ star (h n)) * G := by
  rfl

@[simp, grind =]
theorem concatChannel_apply {N M : Type*} [DecidableEq N] [Fintype N]
    (h : N → ℂ) (G : Matrix N M ℂ) (n : N) (m : M) :
    concatChannel h G n m = star (h n) * G n m := by
  simp [concatChannel, Matrix.mul_apply, Matrix.diagonal]

/-- Complex baseband received signal at a user reflected via the IRS:
$y_k = \mathbf{h}_k^H \mathrm{diag}(\bm{\theta}^H) \mathbf{G} \mathbf{x} + z_k$
(Section II.A, Eq. (1), line 152). -/
def receivedSignal {N M : Type*} [Fintype N] [Fintype M]
    (h θ : N → ℂ) (G : Matrix N M ℂ) (x : M → ℂ) (z : ℂ) : ℂ :=
  (∑ n : N, star (h n) * star (θ n) * G.mulVec x n) + z

theorem receivedSignal_def {N M : Type*} [Fintype N] [Fintype M]
    (h θ : N → ℂ) (G : Matrix N M ℂ) (x : M → ℂ) (z : ℂ) :
    receivedSignal h θ G x z = (∑ n : N, star (h n) * star (θ n) * G.mulVec x n) + z := by
  rfl

/-- Equation (1) (line 152):
$y_k = \mathbf{h}_k^H \mathrm{diag}(\bm{\theta}^H) \mathbf{G} \mathbf{x} + z_k =
\bm{\theta}^H \mathbf{H}_k \mathbf{x} + z_k$. -/
theorem receivedSignal_eq_concatChannel {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (h θ : N → ℂ) (G : Matrix N M ℂ) (x : M → ℂ) (z : ℂ) :
    receivedSignal h θ G x z =
      (∑ n : N, star (θ n) * (concatChannel h G).mulVec x n) + z := by
  simp only [receivedSignal, Matrix.mulVec, dotProduct, concatChannel_apply]
  congr 1
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ ↦ by ring)

/-- The $1 \times N$ complex row matrix $\bm{\theta}^H$ indexed by `Unit × N`. -/
def thetaRow {N : Type*} (θ : N → ℂ) : Matrix Unit N ℂ :=
  fun _ n ↦ star (θ n)

theorem thetaRow_def {N : Type*} (θ : N → ℂ) :
    thetaRow θ = fun _ n ↦ star (θ n) := by
  rfl

@[simp, grind =]
theorem thetaRow_apply {N : Type*} (θ : N → ℂ) (u : Unit) (n : N) :
    thetaRow θ u n = star (θ n) := by
  rfl

/-- Realified IRS phase-shift matrix $\mathbf{\Theta} \triangleq \mathcal{T}(\bm{\theta}^H) \in
\mathbb{R}^{2 \times 2N}$ (Section II.A, line 180). -/
def thetaRealMat {N : Type*} (θ : N → ℂ) : Matrix (Unit ⊕ Unit) (N ⊕ N) ℝ :=
  realMat (thetaRow θ)

theorem thetaRealMat_def {N : Type*} (θ : N → ℂ) :
    thetaRealMat θ = realMat (thetaRow θ) := by
  rfl

/-- First equality of Equation (4) (line 178):
$\tilde{\mathbf{y}}_k = \mathcal{T}(\bm{\theta}^H \mathbf{H}_k)\tilde{\mathbf{x}} +
\tilde{\mathbf{z}}_k$. -/
theorem realVec_receivedSignal_eq_realMat_mul {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (h θ : N → ℂ) (G : Matrix N M ℂ) (x : M → ℂ) (z : ℂ) :
    realVec (fun _ : Unit ↦ receivedSignal h θ G x z) =
      (realMat (thetaRow θ * concatChannel h G)).mulVec (realVec x) +
        realVec (fun _ : Unit ↦ z) := by
  have hsig :
      (fun _ : Unit ↦ receivedSignal h θ G x z) =
        (thetaRow θ * concatChannel h G).mulVec x + fun _ : Unit ↦ z := by
    ext ⟨⟩
    rw [Pi.add_apply, receivedSignal_eq_concatChannel, ← Matrix.mulVec_mulVec]
    rfl
  rw [hsig, realVec_add, realMat_mulVec_realVec]

/-- Equation (4) (line 178):
$\tilde{\mathbf{y}}_k = \mathcal{T}(\bm{\theta}^H \mathbf{H}_k)\tilde{\mathbf{x}} +
\tilde{\mathbf{z}}_k = \mathbf{\Theta}\tilde{\mathbf{H}}_k\tilde{\mathbf{x}} +
\tilde{\mathbf{z}}_k$. -/
theorem realVec_receivedSignal_eq {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (h θ : N → ℂ) (G : Matrix N M ℂ) (x : M → ℂ) (z : ℂ) :
    realVec (fun _ : Unit ↦ receivedSignal h θ G x z) =
      (thetaRealMat θ).mulVec ((realMat (concatChannel h G)).mulVec (realVec x)) +
        realVec (fun _ : Unit ↦ z) := by
  rw [realVec_receivedSignal_eq_realMat_mul, realMat_mul, Matrix.mulVec_mulVec, thetaRealMat]

/-! ### 4. Orthogonal Pilot Channel Estimation Model (Section II.B, Eqs. (5)–(7)) -/

/-- Received pilot signal matrix $\mathbf{R}_n \in \mathbb{C}^{L \times M}$ at the BS during the
$n$-th time slot (Section II.B, Eq. (5), line 187):
$\mathbf{R}_n = \sum_{k=1}^K \overline{h_{kn}} \mathbf{p}_k \mathbf{g}_n^H + \mathbf{Z}_n$. -/
def pilotReceived {K L M : Type*} [Fintype K]
    (h_n : K → ℂ) (p : K → L → ℂ) (g_n : M → ℂ) (Z_n : Matrix L M ℂ) : Matrix L M ℂ :=
  Matrix.of (fun l m ↦ (∑ k : K, star (h_n k) * p k l * star (g_n m)) + Z_n l m)

theorem pilotReceived_def {K L M : Type*} [Fintype K]
    (h_n : K → ℂ) (p : K → L → ℂ) (g_n : M → ℂ) (Z_n : Matrix L M ℂ) :
    pilotReceived h_n p g_n Z_n =
      Matrix.of (fun l m ↦ (∑ k : K, star (h_n k) * p k l * star (g_n m)) + Z_n l m) := by
  rfl

@[simp, grind =]
theorem pilotReceived_apply {K L M : Type*} [Fintype K]
    (h_n : K → ℂ) (p : K → L → ℂ) (g_n : M → ℂ) (Z_n : Matrix L M ℂ) (l : L) (m : M) :
    pilotReceived h_n p g_n Z_n l m =
      (∑ k : K, star (h_n k) * p k l * star (g_n m)) + Z_n l m := by
  rfl

/-- Orthonormality of user pilot sequences $\mathbf{p}_k \in \mathbb{C}^L$:
$\mathbf{p}_j^H \mathbf{p}_k = \delta_{j,k}$ (Section II.B, lines 185–192). -/
def IsOrthonormalPilots {K L : Type*} [DecidableEq K] [Fintype L] (p : K → L → ℂ) : Prop :=
  ∀ j k : K, (∑ l : L, star (p j l) * p k l) = if j = k then 1 else 0

theorem isOrthonormalPilots_def {K L : Type*} [DecidableEq K] [Fintype L] (p : K → L → ℂ) :
    IsOrthonormalPilots p ↔
      ∀ j k : K, (∑ l : L, star (p j l) * p k l) = if j = k then 1 else 0 :=
  Iff.rfl

/-- Equation (6) (line 191): under orthonormal pilot sequences,
$\mathbf{R}_n^H \mathbf{p}_k = h_{kn} \mathbf{g}_n + \mathbf{z}_{nk}$ where
$\mathbf{z}_{nk} = \mathbf{Z}_n^H \mathbf{p}_k$. -/
theorem pilotMatchedFilter_eq {K L M : Type*} [Fintype K] [DecidableEq K] [Fintype L]
    (h_n : K → ℂ) (p : K → L → ℂ) (hp : IsOrthonormalPilots p)
    (g_n : M → ℂ) (Z_n : Matrix L M ℂ) (k : K) :
    (pilotReceived h_n p g_n Z_n)ᴴ.mulVec (p k) =
      fun m ↦ h_n k * g_n m + (Z_nᴴ.mulVec (p k)) m := by
  ext m
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, pilotReceived_apply, star_add,
    star_sum, star_mul', star_star, add_mul, Finset.sum_add_distrib]
  congr 1
  trans ∑ l : L, ∑ j : K, h_n j * g_n m * (star (p j l) * p k l)
  · refine Finset.sum_congr rfl (fun l _ ↦ ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ ↦ by ring)
  · rw [Finset.sum_comm]
    trans ∑ j : K, h_n j * g_n m * (∑ l : L, star (p j l) * p k l)
    · refine Finset.sum_congr rfl (fun j _ ↦ (Finset.mul_sum _ _ _).symm)
    · rw [isOrthonormalPilots_def] at hp
      simp only [hp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Assembled concatenated channel estimate
$\hat{\mathbf{H}}_k = [\mathbf{R}_1^H \mathbf{p}_k, \dots, \mathbf{R}_N^H \mathbf{p}_k]^H \in
\mathbb{C}^{N \times M}$ (Section II.B, Eq. (7), line 195). -/
def estimatedConcatChannel {K L N M : Type*} [Fintype K] [Fintype L]
    (h : K → N → ℂ) (p : K → L → ℂ) (G : Matrix N M ℂ) (Z : N → Matrix L M ℂ) (k : K) :
    Matrix N M ℂ :=
  Matrix.of (fun n m ↦
    star (((pilotReceived (fun j ↦ h j n) p (fun m' ↦ (Gᴴ) m' n) (Z n))ᴴ.mulVec (p k)) m))

theorem estimatedConcatChannel_def {K L N M : Type*} [Fintype K] [Fintype L]
    (h : K → N → ℂ) (p : K → L → ℂ) (G : Matrix N M ℂ) (Z : N → Matrix L M ℂ) (k : K) :
    estimatedConcatChannel h p G Z k =
      Matrix.of (fun n m ↦
        star (((pilotReceived (fun j ↦ h j n) p (fun m' ↦ (Gᴴ) m' n) (Z n))ᴴ.mulVec (p k)) m)) := by
  rfl

/-- Effective projected pilot noise matrix $\mathbf{E}_k \in \mathbb{C}^{N \times M}$ with entries
$(\mathbf{E}_k)_{n,m} = \overline{(\mathbf{Z}_n^H \mathbf{p}_k)_m}$ (Section II.B, lines 191–196).
-/
def pilotNoiseError {K L N M : Type*} [Fintype L]
    (p : K → L → ℂ) (Z : N → Matrix L M ℂ) (k : K) : Matrix N M ℂ :=
  Matrix.of (fun n m ↦ star (((Z n)ᴴ.mulVec (p k)) m))

theorem pilotNoiseError_def {K L N M : Type*} [Fintype L]
    (p : K → L → ℂ) (Z : N → Matrix L M ℂ) (k : K) :
    pilotNoiseError p Z k = Matrix.of (fun n m ↦ star (((Z n)ᴴ.mulVec (p k)) m)) := by
  rfl

/-- Equation (7) decomposition (lines 191–197): under orthonormal pilots,
$\hat{\mathbf{H}}_k = \mathbf{H}_k + \mathbf{E}_k$. -/
theorem estimatedConcatChannel_eq {K L N M : Type*} [Fintype K] [DecidableEq K] [Fintype L]
    [Fintype N] [DecidableEq N]
    (h : K → N → ℂ) (p : K → L → ℂ) (hp : IsOrthonormalPilots p)
    (G : Matrix N M ℂ) (Z : N → Matrix L M ℂ) (k : K) :
    estimatedConcatChannel h p G Z k =
      concatChannel (h k) G + pilotNoiseError p Z k := by
  ext n m
  simp [estimatedConcatChannel, pilotMatchedFilter_eq _ p hp, pilotNoiseError, mul_comm]

/-- Channel estimation error matrix $\bm{\Delta}_k \triangleq \mathbf{H}_k - \hat{\mathbf{H}}_k$
(Section II.B, line 197). -/
def channelEstError {N M : Type*} (H H_hat : Matrix N M ℂ) : Matrix N M ℂ :=
  H - H_hat

theorem channelEstError_def {N M : Type*} (H H_hat : Matrix N M ℂ) :
    channelEstError H H_hat = H - H_hat := by
  rfl

theorem channel_eq_add_channelEstError {N M : Type*} (H H_hat : Matrix N M ℂ) :
    H = H_hat + channelEstError H H_hat := by
  simp [channelEstError]

/-- Realified channel decomposition $\tilde{\mathbf{H}}_k = \bar{\mathbf{H}}_k +
\bar{\bm{\Delta}}_k$ (Section II.C, line 280). -/
theorem realMat_channel_eq_add_realMat_channelEstError {N M : Type*} (H H_hat : Matrix N M ℂ) :
    realMat H = realMat H_hat + realMat (channelEstError H H_hat) := by
  rw [← realMat_add, ← channel_eq_add_channelEstError]

/-! ### 5. CIR Constraints, Kronecker Matrix $\mathbf{D}_{k,i}$, and Selector $\mathbf{B}_n$
(Section II.C, Eqs. (9)–(15), Remark 1) -/

/-- Two-dimensional real vector on `Unit ⊕ Unit` with components `(a₁, a₂)`. -/
def vec2 (a₁ a₂ : ℝ) : Unit ⊕ Unit → ℝ :=
  Sum.elim (fun _ ↦ a₁) (fun _ ↦ a₂)

theorem vec2_def (a₁ a₂ : ℝ) :
    vec2 a₁ a₂ = Sum.elim (fun _ ↦ a₁) (fun _ ↦ a₂) := by
  rfl

@[simp, grind =]
theorem vec2_inl (a₁ a₂ : ℝ) (u : Unit) :
    vec2 a₁ a₂ (Sum.inl u) = a₁ := by
  rfl

@[simp, grind =]
theorem vec2_inr (a₁ a₂ : ℝ) (u : Unit) :
    vec2 a₁ a₂ (Sum.inr u) = a₂ := by
  rfl

theorem norm_toLp_sq_unit_sum (a : Unit ⊕ Unit → ℝ) :
    ‖WithLp.toLp 2 a‖ ^ 2 = a (Sum.inl ()) ^ 2 + a (Sum.inr ()) ^ 2 := by
  rw [norm_toLp_sq_eq_sum]
  simp [Fintype.sum_sum_type]

@[grind =]
theorem norm_toLp_sq_vec2 (a₁ a₂ : ℝ) :
    ‖WithLp.toLp 2 (vec2 a₁ a₂)‖ ^ 2 = a₁ ^ 2 + a₂ ^ 2 := by
  rw [norm_toLp_sq_unit_sum]
  simp

/-- Constructive Interference Region (CIR) polyhedral constraint for user $k$:
$\mathbf{A}_k \mathbf{\Theta} \tilde{\mathbf{H}}_k \tilde{\mathbf{x}} \succeq
\sigma_k \sqrt{\gamma_k} \mathbf{b}_k$ (Section II.C, Eq. (9), line 210). -/
def cirConstraint {S N M : Type*} [Fintype N] [Fintype M]
    (A : Matrix S (Unit ⊕ Unit) ℝ) (b : S → ℝ) (σ γ : ℝ)
    (Θ : Matrix (Unit ⊕ Unit) (N ⊕ N) ℝ)
    (H_tilde : Matrix (N ⊕ N) (M ⊕ M) ℝ) (x_tilde : M ⊕ M → ℝ) : Prop :=
  ∀ i : S, σ * Real.sqrt γ * b i ≤ (A.mulVec (Θ.mulVec (H_tilde.mulVec x_tilde))) i

theorem cirConstraint_def {S N M : Type*} [Fintype N] [Fintype M]
    (A : Matrix S (Unit ⊕ Unit) ℝ) (b : S → ℝ) (σ γ : ℝ)
    (Θ : Matrix (Unit ⊕ Unit) (N ⊕ N) ℝ)
    (H_tilde : Matrix (N ⊕ N) (M ⊕ M) ℝ) (x_tilde : M ⊕ M → ℝ) :
    cirConstraint A b σ γ Θ H_tilde x_tilde ↔
      ∀ i : S, σ * Real.sqrt γ * b i ≤ (A.mulVec (Θ.mulVec (H_tilde.mulVec x_tilde))) i :=
  Iff.rfl

/-- Equivalence of matrix CIR constraint Eq. (9) and row-wise CIR constraints Eq. (11). -/
theorem cirConstraint_iff_forall_row {S N M : Type*} [Fintype N] [Fintype M]
    (A : Matrix S (Unit ⊕ Unit) ℝ) (b : S → ℝ) (σ γ : ℝ)
    (Θ : Matrix (Unit ⊕ Unit) (N ⊕ N) ℝ)
    (H_tilde : Matrix (N ⊕ N) (M ⊕ M) ℝ) (x_tilde : M ⊕ M → ℝ) :
    cirConstraint A b σ γ Θ H_tilde x_tilde ↔
      ∀ i : S, σ * Real.sqrt γ * b i ≤
        dotProduct (Matrix.vecMul (A i) Θ) (H_tilde.mulVec x_tilde) := by
  simp only [cirConstraint, Matrix.mulVec, ← Matrix.dotProduct_mulVec]

/-- Boundary normal matrix $\mathbf{A}^{\mathrm{QPSK}} =
\begin{bmatrix} -\sqrt{2} & 0 \\ 0 & \sqrt{2} \end{bmatrix}$ for the second-quadrant QPSK
constellation point (Section II.C, Remark 1, Eq. (10), line 220). -/
noncomputable def qpskA : Matrix (Fin 2) (Unit ⊕ Unit) ℝ :=
  ![vec2 (-Real.sqrt 2) 0, vec2 0 (Real.sqrt 2)]

theorem qpskA_def :
    qpskA = ![vec2 (-Real.sqrt 2) 0, vec2 0 (Real.sqrt 2)] := by
  rfl

/-- Threshold vector $\mathbf{b} = [1, 1]^T$ for the QPSK CIR (Remark 1, Eq. (10), line 220). -/
def qpskB : Fin 2 → ℝ :=
  fun _ ↦ 1

theorem qpskB_def :
    qpskB = fun _ ↦ 1 := by
  rfl

/-- The Constructive Interference Region
$\mathcal{S} \triangleq \{\tilde{\mathbf{s}} \mid \mathbf{A}^{\mathrm{QPSK}}\tilde{\mathbf{s}}
\succeq \mathbf{b}\}$ of the second-quadrant QPSK constellation point
(Section II.C, Remark 1, Eq. (10), line 218). -/
def qpskCIR : Set (Unit ⊕ Unit → ℝ) :=
  {s | ∀ i : Fin 2, qpskB i ≤ (qpskA.mulVec s) i}

theorem qpskCIR_def :
    qpskCIR = {s | ∀ i : Fin 2, qpskB i ≤ (qpskA.mulVec s) i} := by
  rfl

/-- Explicit half-plane characterization of the second-quadrant QPSK CIR (Remark 1, Eq. (10)). -/
theorem mem_qpskCIR_iff (s : Unit ⊕ Unit → ℝ) :
    s ∈ qpskCIR ↔
      -Real.sqrt 2 * s (Sum.inl ()) ≥ 1 ∧ Real.sqrt 2 * s (Sum.inr ()) ≥ 1 := by
  simp [qpskCIR, Fin.forall_fin_two, qpskA, qpskB, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]

/-- The nominal second-quadrant unit-energy QPSK constellation point
$(-\frac{\sqrt{2}}{2}, \frac{\sqrt{2}}{2})$. -/
noncomputable def qpskSecondQuadPoint : Unit ⊕ Unit → ℝ :=
  vec2 (-Real.sqrt 2 / 2) (Real.sqrt 2 / 2)

theorem qpskSecondQuadPoint_def :
    qpskSecondQuadPoint = vec2 (-Real.sqrt 2 / 2) (Real.sqrt 2 / 2) := by
  rfl

/-- The nominal second-quadrant QPSK constellation point lies on the vertex of `qpskCIR`. -/
theorem qpskSecondQuadPoint_mem_qpskCIR :
    qpskSecondQuadPoint ∈ qpskCIR := by
  rw [mem_qpskCIR_iff]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor <;>
    simp only [qpskSecondQuadPoint, vec2_inl, vec2_inr, ge_iff_le] <;>
    nlinarith

/-- Realified conjugate phase-shift vector
$\tilde{\bm{\theta}} \triangleq [\Re(\bm{\theta}^H), \Im(\bm{\theta}^H)]^T \in \mathbb{R}^{2N}$
(Section II.C, line 254). -/
def tildeTheta {N : Type*} (θ : N → ℂ) : N ⊕ N → ℝ :=
  realVec (fun n ↦ star (θ n))

theorem tildeTheta_def {N : Type*} (θ : N → ℂ) :
    tildeTheta θ = realVec (fun n ↦ star (θ n)) := by
  rfl

@[simp, grind =]
theorem tildeTheta_inl {N : Type*} (θ : N → ℂ) (n : N) :
    tildeTheta θ (Sum.inl n) = (θ n).re := by
  rfl

@[simp, grind =]
theorem tildeTheta_inr {N : Type*} (θ : N → ℂ) (n : N) :
    tildeTheta θ (Sum.inr n) = -(θ n).im := by
  rfl

/-- The Kronecker-structured CIR matrix
$\mathbf{D}_{k,i} = (\mathbf{I}_2 \otimes \mathbf{a}_{k,i}^T)
\begin{bmatrix} 1 & 0 \\ 0 & 1 \\ 0 & -1 \\ 1 & 0 \end{bmatrix} \otimes \mathbf{I}_N =
\begin{bmatrix} a_1 \mathbf{I}_N & a_2 \mathbf{I}_N \\
a_2 \mathbf{I}_N & -a_1 \mathbf{I}_N \end{bmatrix} \in \mathbb{R}^{2N \times 2N}$
(Section II.C, Eq. (13), line 260). -/
def cirMat {N : Type*} [DecidableEq N] (a : Unit ⊕ Unit → ℝ) : Matrix (N ⊕ N) (N ⊕ N) ℝ :=
  Matrix.fromBlocks
    (a (Sum.inl ()) • (1 : Matrix N N ℝ))
    (a (Sum.inr ()) • (1 : Matrix N N ℝ))
    (a (Sum.inr ()) • (1 : Matrix N N ℝ))
    ((-a (Sum.inl ())) • (1 : Matrix N N ℝ))

theorem cirMat_def {N : Type*} [DecidableEq N] (a : Unit ⊕ Unit → ℝ) :
    cirMat a =
      Matrix.fromBlocks
        (a (Sum.inl ()) • (1 : Matrix N N ℝ))
        (a (Sum.inr ()) • (1 : Matrix N N ℝ))
        (a (Sum.inr ()) • (1 : Matrix N N ℝ))
        ((-a (Sum.inl ())) • (1 : Matrix N N ℝ)) := by
  rfl

/-- Canonical equivalence `(Unit ⊕ Unit) × N ≃ N ⊕ N` aligning Kronecker-product indices with
block-matrix indices. -/
def sumProdEquiv (N : Type*) : (Unit ⊕ Unit) × N ≃ N ⊕ N where
  toFun
    | (Sum.inl _, n) => Sum.inl n
    | (Sum.inr _, n) => Sum.inr n
  invFun
    | Sum.inl n => (Sum.inl (), n)
    | Sum.inr n => (Sum.inr (), n)
  left_inv := by rintro ⟨⟨⟩ | ⟨⟩, n⟩ <;> rfl
  right_inv := by rintro (n | n) <;> rfl

/-- The $4 \times 2$ mixing matrix appearing in Eq. (13) (line 260):
$\begin{bmatrix} 1 & 0 \\ 0 & 1 \\ 0 & -1 \\ 1 & 0 \end{bmatrix}$ indexed by
`(Unit ⊕ Unit) × (Unit ⊕ Unit)` and `Unit ⊕ Unit`. -/
def cirMixMat : Matrix ((Unit ⊕ Unit) × (Unit ⊕ Unit)) (Unit ⊕ Unit) ℝ :=
  Matrix.of fun
    | (Sum.inl _, Sum.inl _), Sum.inl _ => 1
    | (Sum.inl _, Sum.inr _), Sum.inr _ => 1
    | (Sum.inr _, Sum.inl _), Sum.inr _ => -1
    | (Sum.inr _, Sum.inr _), Sum.inl _ => 1
    | _, _ => 0

/-- Equation (13) (line 260): `cirMat a` equals the Kronecker product
$((\mathbf{I}_2 \otimes \mathbf{a}^T) \mathbf{J}_4) \otimes \mathbf{I}_N$ under the canonical
index equivalence `sumProdEquiv N`. -/
theorem cirMat_eq_kronecker {N : Type*} [DecidableEq N] (a : Unit ⊕ Unit → ℝ) :
    Matrix.reindex (sumProdEquiv N) (sumProdEquiv N)
      ((Matrix.reindex (Equiv.prodPUnit (Unit ⊕ Unit)) (Equiv.refl (Unit ⊕ Unit))
        (((1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ).kronecker
            (Matrix.of (fun (_ : Unit) (j : Unit ⊕ Unit) ↦ a j))) * cirMixMat)).kronecker
        (1 : Matrix N N ℝ)) =
    cirMat a := by
  ext (i | i) (j | j) <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, sumProdEquiv, Matrix.kronecker,
      Matrix.kroneckerMap_apply, Matrix.mul_apply, cirMixMat, cirMat, Matrix.one_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type]
  by_cases h : i = j <;> simp [h]

@[simp, grind =]
theorem cirMat_transpose {N : Type*} [DecidableEq N] (a : Unit ⊕ Unit → ℝ) :
    (cirMat (N := N) a)ᵀ = cirMat a := by
  simp [cirMat, Matrix.fromBlocks_transpose]

@[simp, grind =]
theorem vecMul_cirMat_inl {N : Type*} [Fintype N] [DecidableEq N]
    (ϑ : N ⊕ N → ℝ) (a : Unit ⊕ Unit → ℝ) (n : N) :
    Matrix.vecMul ϑ (cirMat a) (Sum.inl n) =
      ϑ (Sum.inl n) * a (Sum.inl ()) + ϑ (Sum.inr n) * a (Sum.inr ()) := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, cirMat, Matrix.one_apply]

@[simp, grind =]
theorem vecMul_cirMat_inr {N : Type*} [Fintype N] [DecidableEq N]
    (ϑ : N ⊕ N → ℝ) (a : Unit ⊕ Unit → ℝ) (n : N) :
    Matrix.vecMul ϑ (cirMat a) (Sum.inr n) =
      ϑ (Sum.inl n) * a (Sum.inr ()) - ϑ (Sum.inr n) * a (Sum.inl ()) := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, cirMat, Matrix.one_apply, sub_eq_add_neg]

/-- Equation (12) (line 256):
$\mathbf{a}_{k,i}^T \mathbf{\Theta} = \tilde{\bm{\theta}}^T \mathbf{D}_{k,i}$. -/
theorem vecMul_thetaRealMat_eq_tildeTheta_cirMat {N : Type*} [Fintype N] [DecidableEq N]
    (a : Unit ⊕ Unit → ℝ) (θ : N → ℂ) :
    Matrix.vecMul a (thetaRealMat θ) = Matrix.vecMul (tildeTheta θ) (cirMat a) := by
  ext (n | n)
  · rw [vecMul_cirMat_inl]
    simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, thetaRealMat]
    ring
  · rw [vecMul_cirMat_inr]
    simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, thetaRealMat]
    ring

/-- Equation (14) (line 270): equivalence of the row-wise CIR constraint Eq. (11) and its
$\tilde{\bm{\theta}}^T \mathbf{D}_{k,i}$-reformulation. -/
theorem cirRow_iff_tildeTheta_cirMat {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (a : Unit ⊕ Unit → ℝ) (b_i σ γ : ℝ) (θ : N → ℂ)
    (H_tilde : Matrix (N ⊕ N) (M ⊕ M) ℝ) (x_tilde : M ⊕ M → ℝ) :
    σ * Real.sqrt γ * b_i ≤
      dotProduct (Matrix.vecMul a (thetaRealMat θ)) (H_tilde.mulVec x_tilde) ↔
    σ * Real.sqrt γ * b_i ≤
      dotProduct (Matrix.vecMul (tildeTheta θ) (cirMat a)) (H_tilde.mulVec x_tilde) := by
  rw [vecMul_thetaRealMat_eq_tildeTheta_cirMat]

/-- Squared Euclidean norm scaling identity for $\mathbf{D}_a$:
$\|\bm{\vartheta}^T \mathbf{D}_a\|_2^2 = \|\mathbf{a}\|_2^2 \|\bm{\vartheta}\|_2^2$. -/
@[grind =]
theorem norm_sq_vecMul_cirMat {N : Type*} [Fintype N] [DecidableEq N]
    (ϑ : N ⊕ N → ℝ) (a : Unit ⊕ Unit → ℝ) :
    ‖WithLp.toLp 2 (Matrix.vecMul ϑ (cirMat a))‖ ^ 2 =
      ‖WithLp.toLp 2 a‖ ^ 2 * ‖WithLp.toLp 2 ϑ‖ ^ 2 := by
  rw [norm_toLp_sq_eq_sum, norm_toLp_sq_unit_sum, norm_toLp_sq_eq_sum]
  simp only [Fintype.sum_sum_type, vecMul_cirMat_inl, vecMul_cirMat_inr, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ ↦ by ring)

/-- Euclidean norm scaling identity for $\mathbf{D}_a$:
$\|\bm{\vartheta}^T \mathbf{D}_a\|_2 = \|\mathbf{a}\|_2 \|\bm{\vartheta}\|_2$. -/
@[simp, grind =]
theorem norm_vecMul_cirMat {N : Type*} [Fintype N] [DecidableEq N]
    (ϑ : N ⊕ N → ℝ) (a : Unit ⊕ Unit → ℝ) :
    ‖WithLp.toLp 2 (Matrix.vecMul ϑ (cirMat a))‖ =
      ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 ϑ‖ := by
  have h := congrArg Real.sqrt (norm_sq_vecMul_cirMat ϑ a)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  exact h

/-- Unit-modulus coordinate selector matrix
$\mathbf{B}_n = [\mathbf{e}_n, \mathbf{e}_{n+N}]^T \in \mathbb{R}^{2 \times 2N}$
(Section II.C, line 277). -/
def modulusSelector {N : Type*} [DecidableEq N] (n : N) :
    Matrix (Unit ⊕ Unit) (N ⊕ N) ℝ :=
  Matrix.of (fun u j ↦
    Sum.casesOn u
      (fun _ ↦ if j = Sum.inl n then 1 else 0)
      (fun _ ↦ if j = Sum.inr n then 1 else 0))

theorem modulusSelector_def {N : Type*} [DecidableEq N] (n : N) :
    modulusSelector n =
      Matrix.of (fun u j ↦
        Sum.casesOn u
          (fun _ ↦ if j = Sum.inl n then 1 else 0)
          (fun _ ↦ if j = Sum.inr n then 1 else 0)) := by
  rfl

@[simp, grind =]
theorem modulusSelector_mulVec {N : Type*} [Fintype N] [DecidableEq N]
    (n : N) (ϑ : N ⊕ N → ℝ) :
    (modulusSelector n).mulVec ϑ = vec2 (ϑ (Sum.inl n)) (ϑ (Sum.inr n)) := by
  ext (⟨⟩ | ⟨⟩) <;> simp [modulusSelector, Matrix.mulVec, dotProduct]

/-- For any $\bm{\vartheta} \in \mathbb{R}^{2N}$,
$\|\mathbf{B}_n \bm{\vartheta}\|_2^2 = \vartheta_n^2 + \vartheta_{n+N}^2$
(Section II.C, lines 273–277). -/
@[grind =]
theorem norm_sq_modulusSelector_mulVec {N : Type*} [Fintype N] [DecidableEq N]
    (ϑ : N ⊕ N → ℝ) (n : N) :
    ‖WithLp.toLp 2 ((modulusSelector n).mulVec ϑ)‖ ^ 2 =
      ϑ (Sum.inl n) ^ 2 + ϑ (Sum.inr n) ^ 2 := by
  rw [modulusSelector_mulVec, norm_toLp_sq_vec2]

@[grind =]
theorem norm_modulusSelector_tildeTheta {N : Type*} [Fintype N] [DecidableEq N]
    (θ : N → ℂ) (n : N) :
    ‖WithLp.toLp 2 ((modulusSelector n).mulVec (tildeTheta θ))‖ = ‖θ n‖ := by
  have hsq : ‖WithLp.toLp 2 ((modulusSelector n).mulVec (tildeTheta θ))‖ ^ 2 = ‖θ n‖ ^ 2 := by
    rw [norm_sq_modulusSelector_mulVec, tildeTheta_inl, tildeTheta_inr, neg_sq,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- Equation (15) (line 275): the realified unit-modulus constraint
$\|\mathbf{B}_n \tilde{\bm{\theta}}\|_2 = 1$ is equivalent to $|\theta_n| = 1$. -/
theorem norm_modulusSelector_tildeTheta_eq_one_iff {N : Type*} [Fintype N] [DecidableEq N]
    (θ : N → ℂ) (n : N) :
    ‖WithLp.toLp 2 ((modulusSelector n).mulVec (tildeTheta θ))‖ = 1 ↔ ‖θ n‖ = 1 := by
  rw [norm_modulusSelector_tildeTheta]

/-- If $\|\mathbf{B}_n \bm{\vartheta}\|_2 = 1$ for all $n \in N$, then
$\|\bm{\vartheta}\|_2^2 = |N|$ (Section III, line 344). -/
theorem norm_sq_eq_card_of_modulusSelector {N : Type*} [Fintype N] [DecidableEq N]
    (ϑ : N ⊕ N → ℝ)
    (hϑ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec ϑ)‖ = 1) :
    ‖WithLp.toLp 2 ϑ‖ ^ 2 = Fintype.card N := by
  have hsq : ∀ n : N, ϑ (Sum.inl n) ^ 2 + ϑ (Sum.inr n) ^ 2 = 1 := by
    intro n
    have h1 := congrArg (fun x : ℝ ↦ x ^ 2) (hϑ n)
    rw [norm_sq_modulusSelector_mulVec] at h1
    simpa using h1
  calc
    ‖WithLp.toLp 2 ϑ‖ ^ 2 = ∑ n : N, (ϑ (Sum.inl n) ^ 2 + ϑ (Sum.inr n) ^ 2) := by
      rw [norm_toLp_sq_eq_sum]
      simp [Fintype.sum_sum_type, Finset.sum_add_distrib]
    _ = ∑ _n : N, (1 : ℝ) := Finset.sum_congr rfl (fun n _ ↦ hsq n)
    _ = Fintype.card N := by simp

/-- If $\|\mathbf{B}_n \bm{\vartheta}\|_2 = 1$ for all $n \in N$, then
$\|\bm{\vartheta}\|_2 = \sqrt{|N|}$ (Section III, line 344). -/
theorem norm_eq_sqrt_card_of_modulusSelector {N : Type*} [Fintype N] [DecidableEq N]
    (ϑ : N ⊕ N → ℝ)
    (hϑ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec ϑ)‖ = 1) :
    ‖WithLp.toLp 2 ϑ‖ = Real.sqrt (Fintype.card N) := by
  have h := congrArg Real.sqrt (norm_sq_eq_card_of_modulusSelector ϑ hϑ)
  rwa [Real.sqrt_sq (norm_nonneg _)] at h

end Papers.arxiv_2108_13782
