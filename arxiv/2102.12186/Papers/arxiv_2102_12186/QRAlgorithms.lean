module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Serkh, Vladimir Rokhlin, "A Provably
   Componentwise Backward Stable $O(n^2)$ QR Algorithm for the Diagonalization of Colleague
   Matrices", arXiv:2102.12186 (v1), https://arxiv.org/abs/2102.12186. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12186.SweepForwardError
import all Papers.arxiv_2102_12186.Defs
import all Papers.arxiv_2102_12186.PlaneRotations
import all Papers.arxiv_2102_12186.SweepForwardError
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius
/-!
# Explicit Shifted and Unshifted QR Algorithms and Unified Backward Stability

Deflation operators, block-triangular characteristic-polynomial factorization, subdiagonal checks,
eigenvalue extraction, the $2 \times 2$ Wilkinson shift, Algorithms 3 and 4 (`algQRNoShift`,
`algQRNoShiftLiteralD`, `algQRShift`), and backward stability setup (`arXiv:2102.12186v1`,
`manuscript.tex`, lines 1556–1642 and 3037–3378).

## Formalization notes
- In Algorithm 3 (`\label{alg:qrnoshift}`, line 1582), Line 6 prints `\lambda \gets d` instead of
  `\lambda_i \gets d_i + p_i q_i^*` (matching Algorithm 4, line 1639). On matrices with `p_i q_i^*
  ≠ 0`, setting `λ := d` omits the rank-one diagonal term (`counterexample_algQRNoShift_literal_d`).
-/

public section
namespace Papers.arxiv_2102_12186
open Matrix
open scoped Matrix Matrix.Norms.Frobenius
private abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
private abbrev Vec (m : ℕ) := Fin m → ℂ
private abbrev lp2 {m : ℕ} (v : Vec m) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 v
private abbrev UG (m : ℕ) := Matrix.unitaryGroup (Fin m) ℂ
private abbrev hfg {m : ℕ} := @hermitianFromGenerators m
private abbrev nnn {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg x
private abbrev mlr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_right h hc
private abbrev mll {b c a : ℝ} (h : b ≤ c) (ha : 0 ≤ a) := mul_le_mul_of_nonneg_left h ha
private lemma sq_frob_eq {m : ℕ} (A : Mat m) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Complex.normSq_eq_norm_sq _
private lemma norm_mk_mul_le (w : ℂ) {δ₁ δ₂ u : ℝ} (hu : 0 ≤ u) (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) :
    ‖(⟨w.re * δ₁, w.im * δ₂⟩ : ℂ)‖ ≤ u * ‖w‖ := by
  have h1' : δ₁ ^ 2 ≤ u ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hu])
  have h2' : δ₂ ^ 2 ≤ u ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hu])
  rw [← sq_le_sq₀ (nnn _) (by positivity), mul_pow, Complex.sq_norm, Complex.normSq_apply,
    Complex.sq_norm, Complex.normSq_apply]; dsimp only; nlinarith [sq_nonneg w.re, sq_nonneg w.im]
private lemma u_ct {n : ℕ} {U : Mat n} (hU : U ∈ UG n) : Uᴴ ∈ UG n := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
private lemma u_mul_ct {n : ℕ} {U : Mat n} (hU : U ∈ UG n) : U * Uᴴ = 1 := by
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
private lemma u_conj_n {n : ℕ} {U : Mat n} (hU : U ∈ UG n) (X : Mat n) : ‖U * X * Uᴴ‖ = ‖X‖ := by
  rw [frobenius_norm_mul_unitary _ (u_ct hU), frobenius_norm_unitary_mul hU]

/-! ### 1. Submatrix deflation operators and block-triangular characteristic polynomials -/
/-- Drops entry `0` of an `(m + 1)`-vector. -/
@[expose] def tailVec {m : ℕ} (v : Fin (m + 1) → ℂ) : Fin m → ℂ := v ∘ Fin.succ
/-- Drops entry `0` of a length-`m` superdiagonal vector. -/
@[expose] def tailSub {m : ℕ} (β : Fin m → ℂ) : Fin (m - 1) → ℂ := fun i ↦ β ⟨i.1 + 1, by omega⟩
/-- Trailing `m × m` principal submatrix obtained by deleting row `0` and column `0`. -/
@[expose] def tailMat {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Matrix (Fin m) (Fin m) ℂ := A.submatrix Fin.succ Fin.succ
/-- Prepends `0` to an `m`-vector. -/
@[expose] def zeroConsVec {m : ℕ} (v : Fin m → ℂ) : Fin (m + 1) → ℂ := Fin.cons 0 v
/-- Embeds an `m × m` matrix into the trailing `m × m` block with zero row `0` and column `0`. -/
@[expose] def zeroConsMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j ↦ Fin.cases 0 (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i
/-- Block-diagonal unitary lift `diag(1, U)` from `Fin m` to `Fin (m + 1)`. -/
@[expose] def blockLiftUnitary {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j ↦
  Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i
@[simp] theorem tailVec_apply {m : ℕ} (v : Fin (m + 1) → ℂ) (i : Fin m) : tailVec v i = v i.succ :=
  rfl
@[simp] theorem tailSub_apply {m : ℕ} (β : Fin m → ℂ) (i : Fin (m - 1)) :
    tailSub β i = β ⟨i.1 + 1, by omega⟩ := rfl
@[simp] theorem tailMat_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (i j : Fin m) :
    tailMat A i j = A i.succ j.succ := rfl
@[simp] theorem zeroConsVec_zero {m : ℕ} (v : Fin m → ℂ) : zeroConsVec v 0 = 0 := rfl
@[simp] theorem zeroConsVec_succ {m : ℕ} (v : Fin m → ℂ) (i : Fin m) :
    zeroConsVec v i.succ = v i := rfl
@[simp] theorem zeroConsMat_zero_row {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (j : Fin (m + 1)) :
    zeroConsMat M 0 j = 0 := rfl
@[simp] theorem zeroConsMat_zero_col {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    zeroConsMat M i.succ 0 = 0 := rfl
@[simp] theorem zeroConsMat_succ_succ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    zeroConsMat M i.succ j.succ = M i j := rfl
@[simp] theorem tailMat_zeroConsMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    tailMat (zeroConsMat M) = M := by ext i j; rfl
@[simp] theorem tailVec_zeroConsVec {m : ℕ} (v : Fin m → ℂ) :
    tailVec (zeroConsVec v) = v := by ext i; rfl
@[simp] theorem tailVec_add {m : ℕ} (v w : Fin (m + 1) → ℂ) :
    tailVec (v + w) = tailVec v + tailVec w := rfl
@[simp] theorem tailMat_add {m : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    tailMat (A + B) = tailMat A + tailMat B := rfl
@[simp] theorem tailMat_rankOne {m : ℕ} (p q : Fin (m + 1) → ℂ) :
    tailMat (rankOne p q) = rankOne (tailVec p) (tailVec q) := by ext i j; simp [tailMat]
@[simp] theorem diag_tailMat {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Matrix.diag (tailMat A) = tailVec (Matrix.diag A) := rfl
@[simp] theorem superdiag_tailMat {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    superdiag (tailMat A) = tailSub (superdiag A) := by
  ext i; simp only [superdiag_apply, tailMat_apply, tailSub_apply]; rfl
/-- `blockLiftUnitary` preserves membership in `Matrix.unitaryGroup`. -/
theorem blockLiftUnitary_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    blockLiftUnitary U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU ⊢
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [blockLiftUnitary, conjTranspose_apply]
  · simp [blockLiftUnitary, conjTranspose_apply, Fin.ext_iff]
  · simp [blockLiftUnitary, conjTranspose_apply, Fin.ext_iff]
  · have hij := congrFun (congrFun hU i') j'
    simpa [blockLiftUnitary, conjTranspose_apply, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff]
      using hij
/-- `zeroConsMat` preserves the Frobenius norm. -/
@[simp] theorem frobenius_norm_zeroConsMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    ‖zeroConsMat M‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (nnn _) (nnn _), sq_frob_eq, sq_frob_eq, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ]
/-- `zeroConsVec` preserves the Euclidean `ℓ²` norm. -/
@[simp] theorem norm_toLp_zeroConsVec {m : ℕ} (v : Fin m → ℂ) :
    ‖WithLp.toLp 2 (zeroConsVec v)‖ = ‖WithLp.toLp 2 v‖ := by
  rw [← sq_eq_sq₀ (nnn _) (nnn _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ]; simp
/-- Deleting row `0` and column `0` cannot increase the Frobenius norm. -/
theorem frobenius_norm_tailMat_le {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    ‖tailMat A‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (nnn _) (nnn _), sq_frob_eq, sq_frob_eq, Fin.sum_univ_succ]
  have h1 : ∑ i : Fin m, ∑ j : Fin m, ‖tailMat A i j‖ ^ 2 ≤
      ∑ i : Fin m, ∑ j : Fin (m + 1), ‖A i.succ j‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [Fin.sum_univ_succ]; simp [tailMat, sq_nonneg ‖A i.succ 0‖]
  linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun j : Fin (m + 1) ↦ ‖A 0 j‖ ^ 2)
    fun _ _ ↦ sq_nonneg _]
/-- Deleting entry `0` cannot increase the Euclidean `ℓ²` norm. -/
theorem norm_toLp_tailVec_le {m : ℕ} (v : Fin (m + 1) → ℂ) :
    ‖WithLp.toLp 2 (tailVec v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  rw [← sq_le_sq₀ (nnn _) (nnn _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ]; simp [sq_nonneg ‖v 0‖]
/-- Skew-Hermitian diagonal norm of `tailMat A` is bounded by that of `A`. -/
theorem frobenius_norm_skewDiagPart_tailMat_le {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : ‖skewDiagPart (tailMat A)‖ ≤ ‖skewDiagPart A‖ := by
  have heq : skewDiagPart (tailMat A) = tailMat (skewDiagPart A) := by
    ext i j; rw [skewDiagPart_def, skewDiagPart_def]; simp [conjTranspose_apply]
  rw [heq]; exact frobenius_norm_tailMat_le _
/-- `tailMat` preserves off-diagonal conjugate symmetry. -/
theorem isOffDiagHermitian_tailMat {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hA : IsOffDiagHermitian A) : IsOffDiagHermitian (tailMat A) :=
  isOffDiagHermitian_iff.mpr fun _ _ hij ↦
    isOffDiagHermitian_iff.mp hA _ _ (fun h ↦ hij (Fin.succ_inj.mp h))
/-- `tailMat` preserves lower-Hessenberg structure of `A + rankOne p q`. -/
theorem tailMat_add_rankOne_isLowerHessenberg {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    {p q : Fin (m + 1) → ℂ} (hH : (A + rankOne p q).IsLowerHessenberg) :
    (tailMat A + rankOne (tailVec p) (tailVec q)).IsLowerHessenberg := by
  rw [Matrix.isLowerHessenberg_fin_iff]; intro i j hij
  simpa using Matrix.isLowerHessenberg_fin_iff.mp hH i.succ j.succ (by simp; omega)
/-- `tailMat` commutes with `hermitianFromGenerators` via `(tailVec, tailSub)`. -/
theorem tailMat_hermitianFromGenerators {m : ℕ} (d : Fin (m + 1) → ℂ) (β : Fin m → ℂ)
    (p q : Fin (m + 1) → ℂ) : tailMat (hermitianFromGenerators d β p q) =
      hermitianFromGenerators (tailVec d) (tailSub β) (tailVec p) (tailVec q) := by
  ext i j; rcases lt_trichotomy ((i : ℕ) + 1) (j : ℕ) with h1 | h1 | h1
  · rw [tailMat_apply, hermitianFromGenerators_apply_of_gt_succ _ _ _ _ (by simp; omega),
      hermitianFromGenerators_apply_of_gt_succ _ _ _ _ h1]; rfl
  · rw [tailMat_apply, hermitianFromGenerators_apply_of_eq_succ _ _ _ _ (by simp; omega),
      hermitianFromGenerators_apply_of_eq_succ _ _ _ _ h1]; rfl
  · rcases eq_or_ne i j with rfl | hne
    · simp
    · rcases eq_or_ne ((j : ℕ) + 1) (i : ℕ) with h2 | h2
      · rw [tailMat_apply, hermitianFromGenerators_apply_of_succ_eq _ _ _ _ (by simp; omega),
          hermitianFromGenerators_apply_of_succ_eq _ _ _ _ h2]; rfl
      · have hlt : (j : ℕ) + 1 < (i : ℕ) := by have := Fin.val_ne_of_ne hne; omega
        rw [tailMat_apply, hermitianFromGenerators_apply_of_succ_lt _ _ _ _ (by simp; omega),
          hermitianFromGenerators_apply_of_succ_lt _ _ _ _ hlt]; rfl
/-- Block-triangular `charpoly` factorization when row `0` vanishes off the diagonal. -/
theorem charpoly_eq_X_sub_C_mul_tailMat {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hrow : ∀ j : Fin m, H 0 j.succ = 0) :
    H.charpoly = (Polynomial.X - Polynomial.C (H 0 0)) * (tailMat H).charpoly := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsum : ∑ j : Fin m, (-1 : Polynomial ℂ) ^ (j.succ : ℕ) * H.charmatrix 0 j.succ *
      (H.charmatrix.submatrix Fin.succ j.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero j).symm, hrow j]; simp
  have hsub : H.charmatrix.submatrix Fin.succ (Fin.succAbove 0) = (tailMat H).charmatrix := by
    ext a b; rcases eq_or_ne a b with rfl | hab
    · simp [tailMat]
    · simp [tailMat, Matrix.charmatrix_apply_ne, hab]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.charmatrix_apply_eq, hsub, hsum, add_zero,
    Matrix.charpoly]

/-! ### 2. Termination check, eigenvalue extraction, and $2 \times 2$ Wilkinson shift -/
/-- Rounding parameters for checking `fl(β_0 + p_0 * star q_1)`. -/
@[ext] structure SubDiagCheckRound where
  /-- Multiplication error. -/ mul : ComplexMulRound
  /-- Addition error. -/ add : ComplexAddRound
/-- Componentwise bound `u` for `SubDiagCheckRound`. -/
def SubDiagCheckRound.BoundedBy (ρ : SubDiagCheckRound) (u : ℝ) : Prop :=
  ρ.mul.BoundedBy u ∧ ρ.add.BoundedBy u
/-- Zero rounding record. -/ def SubDiagCheckRound.zero : SubDiagCheckRound := ⟨.zero, .zero⟩
/-- Uniform rounding record. -/ def SubDiagCheckRound.uniform (δ : ℝ) : SubDiagCheckRound :=
  ⟨.uniform δ, .uniform δ⟩
@[simp] theorem SubDiagCheckRound.boundedBy_zero {u : ℝ} (hu : 0 ≤ u) :
    SubDiagCheckRound.zero.BoundedBy u :=
  ⟨ComplexMulRound.boundedBy_zero hu, ComplexAddRound.boundedBy_zero hu⟩
theorem SubDiagCheckRound.boundedBy_uniform {δ u : ℝ} (hδ : |δ| ≤ u) :
    (SubDiagCheckRound.uniform δ).BoundedBy u :=
  ⟨ComplexMulRound.boundedBy_uniform hδ, ComplexAddRound.boundedBy_uniform hδ⟩
/-- Floating-point evaluation of `β_0 + p_0 * star q_1`. -/
def evalSubDiagCheck (b p0 q1 : ℂ) (ρ : SubDiagCheckRound) : ℂ :=
  flCAdd b (flCMul p0 (star q1) ρ.mul) ρ.add
@[simp] theorem evalSubDiagCheck_zero (b p0 q1 : ℂ) :
    evalSubDiagCheck b p0 q1 SubDiagCheckRound.zero = b + p0 * star q1 := by
  simp [evalSubDiagCheck, SubDiagCheckRound.zero]
/-- Forward bound on exact `‖b + p0 * star q1‖` when `‖evalSubDiagCheck b p0 q1 ρ‖ < ε`. -/
theorem norm_add_mul_star_le_of_evalSubDiagCheck_lt {b p0 q1 : ℂ} {u ε : ℝ} (hu0 : 0 ≤ u)
    (hu16 : u ≤ 1 / 16) {ρ : SubDiagCheckRound} (hρ : ρ.BoundedBy u)
    (hε : ‖evalSubDiagCheck b p0 q1 ρ‖ < ε) : ‖b + p0 * star q1‖ ≤ 2 * ε + 18 * u * ‖b‖ := by
  set m := flCMul p0 (star q1) ρ.mul; set s := b + m
  have ha : ‖evalSubDiagCheck b p0 q1 ρ - s‖ ≤ u * ‖s‖ := norm_flCAdd_sub_le hu0 hρ.2 b m
  have h1 : (1 - u) * ‖s‖ < ε := by
    have := norm_sub_norm_le s (evalSubDiagCheck b p0 q1 ρ); rw [norm_sub_rev] at this; linarith
  have hs : ‖s‖ ≤ 2 * ε := by nlinarith [nnn s]
  have hm : ‖m - p0 * star q1‖ ≤ 6 * u * ‖p0 * star q1‖ := by
    simpa [m, norm_mul, norm_star, mul_assoc] using
      norm_flCMul_sub_le hu0 (by linarith) hρ.1 p0 (star q1)
  have hpq : ‖p0 * star q1‖ ≤ ‖b‖ + ‖b + p0 * star q1‖ := by
    simpa using norm_add_le (-b) (b + p0 * star q1)
  have hdiff : ‖b + p0 * star q1‖ ≤ ‖s‖ + ‖m - p0 * star q1‖ := by
    rw [show b + p0 * star q1 = s - (m - p0 * star q1) by dsimp [s]; ring]; exact norm_sub_le _ _
  have h3 : (1 - 6 * u) * ‖b + p0 * star q1‖ ≤ 2 * ε + 6 * u * ‖b‖ := by
    nlinarith [mul_nonneg hu0 (nnn b), mul_nonneg hu0 (nnn (b + p0 * star q1))]
  nlinarith [nnn (b + p0 * star q1), mul_nonneg hu0 (nnn b)]

/-- Rounding parameters for extracting `λ_i = d_i + p_i * star q_i`. -/
@[ext] structure EigExtractRound where
  /-- Multiplication error. -/ mul : ComplexMulRound
  /-- Addition error. -/ add : ComplexAddRound
/-- Componentwise bound `u` for `EigExtractRound`. -/
def EigExtractRound.BoundedBy (ρ : EigExtractRound) (u : ℝ) : Prop :=
  ρ.mul.BoundedBy u ∧ ρ.add.BoundedBy u
/-- Zero rounding record. -/ def EigExtractRound.zero : EigExtractRound := ⟨.zero, .zero⟩
/-- Uniform rounding record. -/ def EigExtractRound.uniform (δ : ℝ) : EigExtractRound :=
  ⟨.uniform δ, .uniform δ⟩
@[simp] theorem EigExtractRound.boundedBy_zero {u : ℝ} (hu : 0 ≤ u) :
    EigExtractRound.zero.BoundedBy u :=
  ⟨ComplexMulRound.boundedBy_zero hu, ComplexAddRound.boundedBy_zero hu⟩
theorem EigExtractRound.boundedBy_uniform {δ u : ℝ} (hδ : |δ| ≤ u) :
    (EigExtractRound.uniform δ).BoundedBy u :=
  ⟨ComplexMulRound.boundedBy_uniform hδ, ComplexAddRound.boundedBy_uniform hδ⟩
/-- Floating-point eigenvalue extraction `fl(d_i + p_i * star q_i)`. -/
def evalEigExtract (d p q : ℂ) (ρ : EigExtractRound) : ℂ :=
  flCAdd d (flCMul p (star q) ρ.mul) ρ.add
@[simp] theorem evalEigExtract_zero (d p q : ℂ) :
    evalEigExtract d p q EigExtractRound.zero = d + p * star q := by
  simp [evalEigExtract, EigExtractRound.zero]
/-- Backward split of `evalEigExtract d p q ρ` into `d`-perturbation `ed` and `p`-perturbation `ep`.
-/ theorem exists_evalEigExtract_split {d p q : ℂ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {ρ : EigExtractRound} (hρ : ρ.BoundedBy u) : ∃ ed ep : ℂ, ‖ed‖ ≤ u * ‖d‖ ∧
      ‖ep‖ ≤ 13 * u * ‖p‖ ∧ evalEigExtract d p q ρ = (d + ed) + (p + ep) * star q := by
  set m := flCMul p (star q) ρ.mul; let ed : ℂ := ⟨d.re * ρ.add.re, d.im * ρ.add.im⟩
  let em : ℂ := ⟨m.re * ρ.add.re, m.im * ρ.add.im⟩; let err : ℂ := (m - p * star q) + em
  have hadd : |ρ.add.re| ≤ u ∧ |ρ.add.im| ≤ u := hρ.2
  have hed : ‖ed‖ ≤ u * ‖d‖ := norm_mk_mul_le d hu0 hadd.1 hadd.2
  have heq : evalEigExtract d p q ρ = (d + ed) + p * star q + err := by
    apply Complex.ext
    · change FloatingPoint.flAdd d.re m.re ρ.add.re = _
      simp [FloatingPoint.flAdd_def, ed, em, err, m]; ring
    · change FloatingPoint.flAdd d.im m.im ρ.add.im = _
      simp [FloatingPoint.flAdd_def, ed, em, err, m]; ring
  have hm_sub : ‖m - p * star q‖ ≤ 6 * u * ‖p‖ * ‖q‖ := by
    simpa [m, norm_star] using norm_flCMul_sub_le hu0 hu1 hρ.1 p (star q)
  have hm_le : ‖m‖ ≤ 7 * ‖p‖ * ‖q‖ := by
    have htri := norm_add_le (p * star q) (m - p * star q)
    rw [add_sub_cancel, norm_mul, norm_star] at htri
    nlinarith [mlr hu1 (mul_nonneg (nnn p) (nnn q))]
  have hem : ‖em‖ ≤ 7 * u * ‖p‖ * ‖q‖ :=
    (norm_mk_mul_le m hu0 hadd.1 hadd.2).trans (by nlinarith [mll hm_le hu0])
  have herr : ‖err‖ ≤ 13 * u * ‖p‖ * ‖q‖ := (norm_add_le _ _).trans (by linarith)
  by_cases hq : q = 0
  · refine ⟨ed, 0, hed, by rw [norm_zero]; positivity, ?_⟩
    have hm0 : flCMul p (star (0 : ℂ)) ρ.mul = 0 := by
      apply Complex.ext
      · change FloatingPoint.flSub (FloatingPoint.flMul _ _ _) (FloatingPoint.flMul _ _ _) _ = 0
        simp
      · change FloatingPoint.flAdd (FloatingPoint.flMul _ _ _) (FloatingPoint.flMul _ _ _) _ = 0
        simp
    rw [hq, star_zero, mul_zero, add_zero, evalEigExtract, show flCMul p (star (0 : ℂ)) ρ.mul = 0
      from hm0]
    apply Complex.ext
    · change FloatingPoint.flAdd d.re (0 : ℂ).re ρ.add.re = _
      simp [FloatingPoint.flAdd_def, ed]; ring
    · change FloatingPoint.flAdd d.im (0 : ℂ).im ρ.add.im = _
      simp [FloatingPoint.flAdd_def, ed]; ring
  · refine ⟨ed, err / star q, hed, ?_, ?_⟩
    · rw [norm_div, norm_star, div_le_iff₀ (norm_pos_iff.mpr hq)]; exact herr
    · rw [heq, add_mul, div_mul_cancel₀ _ (star_ne_zero.mpr hq)]; ring

/-- Principal complex square root satisfying `(cpxSqrt z) ^ 2 = z`. -/
noncomputable def cpxSqrt (z : ℂ) : ℂ :=
  if z = 0 then 0 else Complex.exp ((1 / 2 : ℂ) * Complex.log z)
@[simp] theorem cpxSqrt_zero : cpxSqrt 0 = 0 := ite_eq_left rfl
@[simp] theorem cpxSqrt_sq (z : ℂ) : (cpxSqrt z) ^ 2 = z := by
  unfold cpxSqrt; split_ifs with hz; · simp [hz]
  · rw [← Complex.exp_nat_mul]; simp [Complex.exp_log hz]

/-- Rounding-error parameters for computing the $2 \times 2$ Wilkinson shift (Algorithm 4). -/
@[ext] structure WilkinsonShiftRound where
  /-- Rank-one multiplication errors for top-left $2 \times 2$ block. -/
  (m00 m01 m10 m11 : ComplexMulRound)
  /-- Addition errors for top-left $2 \times 2$ block. -/ (a00 a01 a10 a11 : ComplexAddRound)
  /-- Trace addition error. -/ traceAdd : ComplexAddRound
  /-- Diagonal difference subtraction error. -/ diffSub : ComplexSubRound
  /-- Quadratic discriminant intermediate multiplication errors. -/
  (diffSq offMul fourMul : ComplexMulRound)
  /-- Discriminant sum, square-root, and `tr + s` rounding errors. -/
  (discAdd sqrtErr rootPlus : ComplexAddRound)
  /-- `tr - s` subtraction error. -/ rootMinus : ComplexSubRound
  /-- Division-by-2 perturbations. -/ (divTwo1 divTwo2 : ComplexAddRound)
  /-- Distance comparison subtraction errors. -/ (distSub1 distSub2 : ComplexSubRound)
/-- Componentwise bound `u` for `WilkinsonShiftRound`. -/
def WilkinsonShiftRound.BoundedBy (ρ : WilkinsonShiftRound) (u : ℝ) : Prop :=
  ρ.m00.BoundedBy u ∧ ρ.m01.BoundedBy u ∧ ρ.m10.BoundedBy u ∧ ρ.m11.BoundedBy u ∧
  ρ.a00.BoundedBy u ∧ ρ.a01.BoundedBy u ∧ ρ.a10.BoundedBy u ∧ ρ.a11.BoundedBy u ∧
  ρ.traceAdd.BoundedBy u ∧ ρ.diffSub.BoundedBy u ∧ ρ.diffSq.BoundedBy u ∧ ρ.offMul.BoundedBy u ∧
  ρ.fourMul.BoundedBy u ∧ ρ.discAdd.BoundedBy u ∧ ρ.sqrtErr.BoundedBy u ∧
  ρ.rootPlus.BoundedBy u ∧ ρ.rootMinus.BoundedBy u ∧ ρ.divTwo1.BoundedBy u ∧
  ρ.divTwo2.BoundedBy u ∧ ρ.distSub1.BoundedBy u ∧ ρ.distSub2.BoundedBy u
/-- Zero rounding record. -/ def WilkinsonShiftRound.zero : WilkinsonShiftRound :=
  ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero,
    .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩
/-- Uniform rounding record. -/ def WilkinsonShiftRound.uniform (δ : ℝ) : WilkinsonShiftRound :=
  ⟨.uniform δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ,
    .uniform δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ,
    .uniform δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ⟩
@[simp] theorem WilkinsonShiftRound.boundedBy_zero {u : ℝ} (hu : 0 ≤ u) :
    WilkinsonShiftRound.zero.BoundedBy u := by simp [BoundedBy, zero, hu]
theorem WilkinsonShiftRound.boundedBy_uniform {δ u : ℝ} (hδ : |δ| ≤ u) :
    (WilkinsonShiftRound.uniform δ).BoundedBy u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    <;> first | exact ComplexMulRound.boundedBy_uniform hδ |
      exact ComplexAddRound.boundedBy_uniform hδ
/-- Floating-point $2 \times 2$ Wilkinson shift selecting the eigenvalue of the top-left
$2 \times 2$ block of `A + p q^*` closest to `(A + p q^*)_{0, 0}` (Algorithm 4, Lines 5–6). -/
noncomputable def wilkinsonShift2x2 (d0 d1 β0 p0 p1 q0 q1 : ℂ) (ρ : WilkinsonShiftRound) : ℂ :=
  let m00 := flCAdd d0 (flCMul p0 (star q0) ρ.m00) ρ.a00
  let m01 := flCAdd β0 (flCMul p0 (star q1) ρ.m01) ρ.a01
  let m10 := flCAdd (star β0) (flCMul p1 (star q0) ρ.m10) ρ.a10
  let m11 := flCAdd d1 (flCMul p1 (star q1) ρ.m11) ρ.a11
  let tr := flCAdd m00 m11 ρ.traceAdd; let diff := flCSub m00 m11 ρ.diffSub
  let disc := flCAdd (flCMul diff diff ρ.diffSq)
    (flCMul 4 (flCMul m01 m10 ρ.offMul) ρ.fourMul) ρ.discAdd
  let s := flCAdd (cpxSqrt disc) 0 ρ.sqrtErr
  let μ1 := flCAdd (flCAdd tr s ρ.rootPlus / 2) 0 ρ.divTwo1
  let μ2 := flCAdd (flCSub tr s ρ.rootMinus / 2) 0 ρ.divTwo2
  if ‖flCSub μ1 m00 ρ.distSub1‖ ≤ ‖flCSub μ2 m00 ρ.distSub2‖ then μ1 else μ2
/-- Exact-arithmetic (`ρ = .zero`) simplification of `wilkinsonShift2x2`. -/
@[simp] theorem wilkinsonShift2x2_zero (d0 d1 β0 p0 p1 q0 q1 : ℂ) :
    wilkinsonShift2x2 d0 d1 β0 p0 p1 q0 q1 .zero =
      let m00 := d0 + p0 * star q0; let m01 := β0 + p0 * star q1
      let m10 := star β0 + p1 * star q0; let m11 := d1 + p1 * star q1
      let tr := m00 + m11; let diff := m00 - m11
      let s := cpxSqrt (diff * diff + 4 * (m01 * m10))
      let μ1 := (tr + s) / 2; let μ2 := (tr - s) / 2
      if ‖μ1 - m00‖ ≤ ‖μ2 - m00‖ then μ1 else μ2 := by
  simp [wilkinsonShift2x2, WilkinsonShiftRound.zero]
/-- Exact-arithmetic (`ρ = .zero`) `wilkinsonShift2x2` is a root of the top-left $2 \times 2$
characteristic polynomial of `A + rankOne p q`. -/
theorem wilkinsonShift2x2_zero_isRoot_charpoly {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hA : IsOffDiagHermitian A) (p q : Fin (m + 2) → ℂ) :
    let idx : Fin 2 → Fin (m + 2) := fun k ↦ ⟨k.1, by omega⟩
    let M : Matrix (Fin 2) (Fin 2) ℂ := (A + rankOne p q).submatrix idx idx
    M.charpoly.IsRoot (wilkinsonShift2x2 (A 0 0) (A 1 1)
      (superdiag A (0 : Fin (m + 1))) (p 0) (p 1) (q 0) (q 1) .zero) := by
  dsimp only; set M : Matrix (Fin 2) (Fin 2) ℂ :=
    (A + rankOne p q).submatrix (fun k : Fin 2 ↦ ⟨k.1, by omega⟩) (fun k : Fin 2 ↦ ⟨k.1, by omega⟩)
  have hM00 : M 0 0 = A 0 0 + p 0 * star (q 0) := by simp [M]
  have hM01 : M 0 1 = superdiag A (0 : Fin (m + 1)) + p 0 * star (q 1) := by
    simp [M, superdiag_apply]
  have hM10 : M 1 0 = star (superdiag A (0 : Fin (m + 1))) + p 1 * star (q 0) := by
    have h10 : A 1 0 = star (A 0 1) := isOffDiagHermitian_iff.mp hA 1 0 (by simp)
    simp [M, h10, superdiag_apply]
  have hM11 : M 1 1 = A 1 1 + p 1 * star (q 1) := by simp [M]
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.det_fin_two]
  dsimp only [wilkinsonShift2x2, WilkinsonShiftRound.zero]; simp only [flCAdd_zero, flCMul_zero,
    flCSub_zero, add_zero, ← hM00, ← hM01, ← hM10, ← hM11, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_sub]
  have hsq := cpxSqrt_sq ((M 0 0 - M 1 1) * (M 0 0 - M 1 1) + 4 * (M 0 1 * M 1 0))
  split_ifs <;> linear_combination (1 / 4 : ℂ) * hsq

/-! ### 3. Algorithm 3 (`algQRNoShift`, `algQRNoShiftLiteralD`) and Algorithm 4 (`algQRShift`) -/
/-- Rounding-error schedule for one inner iteration of Algorithm 4 at dimension `m + 2`. -/
@[ext] structure QRShiftStepRound (m : ℕ) where
  /-- Wilkinson shift rounding schedule. -/ wilk : WilkinsonShiftRound
  /-- Shifted sweep step rounding schedule. -/ sweep : ShiftedQRSweepStepRound (m + 2)
/-- Componentwise bound `u` for `QRShiftStepRound`. -/
def QRShiftStepRound.BoundedBy {m : ℕ} (ρ : QRShiftStepRound m) (u : ℝ) : Prop :=
  ρ.wilk.BoundedBy u ∧ ρ.sweep.BoundedBy u
/-- Zero rounding record. -/ def QRShiftStepRound.zero {m : ℕ} : QRShiftStepRound m :=
  ⟨.zero, .zero⟩
/-- Uniform rounding record. -/ def QRShiftStepRound.uniform {m : ℕ} (δ : ℝ) :
    QRShiftStepRound m := ⟨.uniform δ, .uniform δ⟩
@[simp] theorem QRShiftStepRound.boundedBy_zero {m : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    (QRShiftStepRound.zero (m := m)).BoundedBy u :=
  ⟨WilkinsonShiftRound.boundedBy_zero hu, ShiftedQRSweepStepRound.boundedBy_zero hu⟩
theorem QRShiftStepRound.boundedBy_uniform {m : ℕ} {δ u : ℝ} (hδ : |δ| ≤ u) :
    (QRShiftStepRound.uniform (m := m) δ).BoundedBy u :=
  ⟨WilkinsonShiftRound.boundedBy_uniform hδ, ShiftedQRSweepStepRound.boundedBy_uniform hδ⟩
/-- Per-iteration rounding schedule parameterized by `useShift : Bool`. -/
@[expose] def QRStepRound : Bool → ℕ → Type
  | true, m => QRShiftStepRound m
  | false, m => QRSweepRound (m + 2)
/-- Per-stage final shift-addition rounding schedule parameterized by `useShift : Bool`. -/
@[expose] def QRAddBackRound : Bool → ℕ → Type
  | true, m => Fin (m + 2) → ComplexAddRound
  | false, _ => PUnit
/-- Componentwise bound `u` for `QRStepRound`. -/
def QRStepRound.BoundedBy : {b : Bool} → {m : ℕ} → QRStepRound b m → ℝ → Prop
  | true, _, ρ, u => QRShiftStepRound.BoundedBy ρ u
  | false, _, ρ, u => QRSweepRound.BoundedBy ρ u
/-- Componentwise bound `u` for `QRAddBackRound`. -/
def QRAddBackRound.BoundedBy : {b : Bool} → {m : ℕ} → QRAddBackRound b m → ℝ → Prop
  | true, _, ρ, u => ∀ i, (ρ i).BoundedBy u
  | false, _, _, _ => True
/-- Inductive execution trace of Algorithms 3 (`false`) and 4 (`true`) across deflation stages. -/
inductive QRRun (useShift : Bool) : ℕ → Type
  | zero : QRRun useShift 0
  | one (eig0 : EigExtractRound) : QRRun useShift 1
  | succ {m : ℕ} (k : ℕ) (steps : Fin k → QRStepRound useShift m)
      (addBack : QRAddBackRound useShift m) (checks : Fin (k + 1) → SubDiagCheckRound)
      (eig : EigExtractRound) (rest : QRRun useShift (m + 1)) : QRRun useShift (m + 2)
/-- Componentwise rounding bound `u` for an entire `QRRun`. -/
def QRRun.BoundedBy {b : Bool} (u : ℝ) : {n : ℕ} → QRRun b n → Prop
  | 0, .zero => True
  | 1, .one eig0 => eig0.BoundedBy u
  | _ + 2, .succ _ steps addBack checks eig rest =>
      (∀ t, QRStepRound.BoundedBy (steps t) u) ∧ QRAddBackRound.BoundedBy addBack u ∧
      (∀ t, (checks t).BoundedBy u) ∧ eig.BoundedBy u ∧ QRRun.BoundedBy u rest
/-- Total number of inner QR sweeps executed during the first `ℓ` outer stages of `run`. -/
def prefixSteps {b : Bool} : {n : ℕ} → QRRun b n → ℕ → ℕ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | _ + 2, _, 0 => 0
  | _ + 2, .succ k _ _ _ _ rest, ℓ + 1 => k + prefixSteps rest ℓ
/-- Total number of inner QR sweeps across all outer stages of `run`. -/
def QRRun.totalSteps {b : Bool} {n : ℕ} (run : QRRun b n) : ℕ := prefixSteps run n
/-- Inner-loop state of Algorithm 4 after `t ≤ k` Wilkinson-shifted QR iterations. -/
noncomputable def qrShiftInnerStateAt {m k : ℕ} (steps : Fin k → QRShiftStepRound m)
    (d : Fin (m + 2) → ℂ) (β : Fin (m + 1) → ℂ) (p q : Fin (m + 2) → ℂ) :
    ∀ t : ℕ, t ≤ k → QRMultiState (m + 2)
  | 0, _ => ⟨d, β, p, q, 0⟩
  | t + 1, ht =>
      let st := qrShiftInnerStateAt steps d β p q t (Nat.le_of_succ_le ht)
      let μ := wilkinsonShift2x2 (st.d 0) (st.d 1) (st.β (0 : Fin (m + 1))) (st.p 0) (st.p 1)
        (st.q 0) (st.q 1) (steps ⟨t, ht⟩).wilk
      (qrShiftedStep μ (steps ⟨t, ht⟩).sweep st).1
/-- Full shifted outer stage: `k` Wilkinson-shifted sweeps followed by adding `μSum` back to `d`. -/
noncomputable def qrShiftInnerRun {m : ℕ} (k : ℕ) (steps : Fin k → QRShiftStepRound m)
    (addBack : Fin (m + 2) → ComplexAddRound) (d : Fin (m + 2) → ℂ) (β : Fin (m + 1) → ℂ)
    (p q : Fin (m + 2) → ℂ) : QRMultiOutput (m + 2) :=
  let st := qrShiftInnerStateAt steps d β p q k le_rfl
  ⟨fun i ↦ flCAdd (st.d i) st.μSum (addBack i), st.β, st.p, st.q⟩
/-- Maximum `‖μSum‖` encountered during steps `0..t` of a shifted outer stage. -/
noncomputable def qrShiftMaxAt {m k : ℕ} (steps : Fin k → QRShiftStepRound m)
    (d : Fin (m + 2) → ℂ) (β : Fin (m + 1) → ℂ) (p q : Fin (m + 2) → ℂ) : ∀ t : ℕ, t ≤ k → ℝ
  | 0, _ => 0
  | t + 1, ht => max (qrShiftMaxAt steps d β p q t (Nat.le_of_succ_le ht))
      ‖(qrShiftInnerStateAt steps d β p q (t + 1) ht).μSum‖
private lemma qrShiftMaxAt_nonneg {m k : ℕ} (steps : Fin k → QRShiftStepRound m)
    (d : Vec (m + 2)) (β : Vec (m + 1)) (p q : Vec (m + 2)) :
    ∀ t (ht : t ≤ k), 0 ≤ qrShiftMaxAt steps d β p q t ht
  | 0, _ => le_rfl
  | t + 1, ht => le_max_of_le_left (qrShiftMaxAt_nonneg steps d β p q t (Nat.le_of_succ_le ht))
private lemma qrShiftMaxAt_mono {m k : ℕ} (steps : Fin k → QRShiftStepRound m)
    (d : Vec (m + 2)) (β : Vec (m + 1)) (p q : Vec (m + 2)) : ∀ {s t : ℕ} (hs : s ≤ t) (ht : t ≤ k),
      ‖(qrShiftInnerStateAt steps d β p q s (hs.trans ht)).μSum‖ ≤ qrShiftMaxAt steps d β p q t ht
  | 0, t, _, ht => by simpa [qrShiftInnerStateAt] using qrShiftMaxAt_nonneg steps d β p q t ht
  | s + 1, t + 1, hst, ht => by
      rcases eq_or_lt_of_le hst with h | h
      · cases h; exact le_max_right _ _
      · exact (qrShiftMaxAt_mono steps d β p q (Nat.le_of_lt_succ h)
          (Nat.le_of_succ_le ht)).trans (le_max_left _ _)
/-- Inner-loop state after `t ≤ k` iterations for either Algorithm 3 (`false`) or 4 (`true`). -/
noncomputable def runQRStageStateAt : (b : Bool) → {m k : ℕ} → (Fin k → QRStepRound b m) →
    (Fin (m + 2) → ℂ) → (Fin (m + 1) → ℂ) → (Fin (m + 2) → ℂ) → (Fin (m + 2) → ℂ) →
    ∀ t : ℕ, t ≤ k → QRMultiState (m + 2)
  | true, _, _, steps, d, β, p, q, t, ht => qrShiftInnerStateAt steps d β p q t ht
  | false, _, _, steps, d, β, p, q, t, ht =>
      (qrShiftedStateAt 0 (fun j ↦ ⟨.zero, fun _ ↦ .zero, steps j⟩) d β p q t ht).1
/-- Single outer deflation stage runner for Algorithm 3 (`false`) or Algorithm 4 (`true`). -/
noncomputable def runQRStage : (b : Bool) → {m : ℕ} → (k : ℕ) → (Fin k → QRStepRound b m) →
    QRAddBackRound b m → (Fin (m + 2) → ℂ) → (Fin (m + 1) → ℂ) →
    (Fin (m + 2) → ℂ) → (Fin (m + 2) → ℂ) → QRMultiOutput (m + 2)
  | true, _, k, steps, addBack, d, β, p, q => qrShiftInnerRun k steps addBack d β p q
  | false, _, k, steps, _, d, β, p, q => qrMultiSweep k steps d β p q
private noncomputable def stageShiftedSchedule : (b : Bool) → {m k : ℕ} →
    (Fin k → QRStepRound b m) → QRAddBackRound b m → (Fin (m + 2) → ℂ) →
    (Fin (m + 1) → ℂ) → (Fin (m + 2) → ℂ) → (Fin (m + 2) → ℂ) →
    (Fin k → ℂ) × (Fin k → ShiftedQRSweepStepRound (m + 2)) × (Fin (m + 2) → ComplexAddRound)
  | true, m, _, steps, addBack, d, β, p, q =>
      (fun t ↦ let st := qrShiftInnerStateAt steps d β p q t.1 (Nat.le_of_lt t.2)
        wilkinsonShift2x2 (st.d 0) (st.d 1) (st.β (0 : Fin (m + 1))) (st.p 0) (st.p 1)
          (st.q 0) (st.q 1) (steps t).wilk,
        fun t ↦ (steps t).sweep, addBack)
  | false, _, _, steps, _, _, _, _, _ =>
      (0, fun t ↦ ⟨.zero, fun _ ↦ .zero, steps t⟩, fun _ ↦ .zero)
private lemma qrShiftInnerStateAt_eq_shifted {m k : ℕ} (steps : Fin k → QRShiftStepRound m)
    (d : Vec (m + 2)) (β : Vec (m + 1)) (p q : Vec (m + 2)) : ∀ t (ht : t ≤ k),
    qrShiftInnerStateAt steps d β p q t ht =
      (qrShiftedStateAt (stageShiftedSchedule true steps (fun _ ↦ .zero) d β p q).1
        (stageShiftedSchedule true steps (fun _ ↦ .zero) d β p q).2.1 d β p q t ht).1
  | 0, _ => rfl
  | t + 1, ht => by
      have ih := qrShiftInnerStateAt_eq_shifted steps d β p q t (Nat.le_of_succ_le ht)
      dsimp only [stageShiftedSchedule] at ih
      simp only [qrShiftInnerStateAt, qrShiftedStateAt_succ, stageShiftedSchedule]; rw [← ih]
private lemma runQRStage_eq_qrShiftedMultiRun (b : Bool) {m : ℕ} (k : ℕ)
    (steps : Fin k → QRStepRound b m) (addBack : QRAddBackRound b m) (d : Vec (m + 2))
    (β : Vec (m + 1)) (p q : Vec (m + 2)) : let sc := stageShiftedSchedule b steps addBack d β p q
    runQRStage b k steps addBack d β p q = qrShiftedMultiRun k sc.1 sc.2.1 sc.2.2 d β p q ∧
    (∀ u, (∀ t, QRStepRound.BoundedBy (steps t) u) → QRAddBackRound.BoundedBy addBack u → 0 ≤ u →
      (∀ t, (sc.2.1 t).BoundedBy u) ∧ ∀ i, (sc.2.2 i).BoundedBy u) := by
  cases b with
  | false =>
      refine ⟨qrMultiSweep_eq_qrShiftedMultiRun k steps d β p q, fun u hst _ hu0 ↦ ?_⟩
      refine ⟨fun t ↦ ?_, fun _ ↦ ComplexAddRound.boundedBy_zero hu0⟩
      dsimp only [stageShiftedSchedule]
      exact ⟨ComplexAddRound.boundedBy_zero hu0, fun _ ↦ ComplexSubRound.boundedBy_zero hu0, hst t⟩
  | true =>
      have hst := qrShiftInnerStateAt_eq_shifted steps d β p q k le_rfl
      refine ⟨?_, fun u hstB hab hu0 ↦ ⟨fun t ↦ (hstB t).2, hab⟩⟩
      exact congrArg (fun st : QRMultiState (m + 2) ↦
        (⟨fun i ↦ flCAdd (st.d i) st.μSum (addBack i), st.β, st.p, st.q⟩ : QRMultiOutput (m + 2)))
        hst
/-- Unified runner for Algorithm 3 (`false`) and Algorithm 4 (`true`). -/
noncomputable def runQR (useShift : Bool) : {n : ℕ} → (Fin n → ℂ) → (Fin (n - 1) → ℂ) →
    (Fin n → ℂ) → (Fin n → ℂ) → QRRun useShift n → Fin n → ℂ
  | 0, _, _, _, _, .zero => Fin.elim0
  | 1, d, _, p, q, .one eig0 => fun _ ↦ evalEigExtract (d 0) (p 0) (q 0) eig0
  | _ + 2, d, β, p, q, .succ k steps addBack _ eig rest =>
      let out := runQRStage useShift k steps addBack d β p q
      Fin.cons (evalEigExtract (out.d 0) (out.p 0) (out.q 0) eig)
        (runQR useShift (tailVec out.d) (tailSub out.β) (tailVec out.p) (tailVec out.q) rest)
@[simp] theorem runQR_one (b : Bool) (d : Fin 1 → ℂ) (β : Fin 0 → ℂ) (p q : Fin 1 → ℂ)
    (eig0 : EigExtractRound) :
    runQR b d β p q (.one eig0) = fun _ ↦ evalEigExtract (d 0) (p 0) (q 0) eig0 := by
  rw [runQR.eq_2]
@[simp] theorem runQR_succ (b : Bool) {m k : ℕ} (d : Fin (m + 2) → ℂ) (β : Fin (m + 1) → ℂ)
    (p q : Fin (m + 2) → ℂ) (steps : Fin k → QRStepRound b m) (addBack : QRAddBackRound b m)
    (checks : Fin (k + 1) → SubDiagCheckRound) (eig : EigExtractRound) (rest : QRRun b (m + 1)) :
    runQR b d β p q (.succ k steps addBack checks eig rest) =
      let out := runQRStage b k steps addBack d β p q
      Fin.cons (evalEigExtract (out.d 0) (out.p 0) (out.q 0) eig)
        (runQR b (tailVec out.d) (tailSub out.β) (tailVec out.p) (tailVec out.q) rest) := by
  rw [runQR.eq_3]
/-- Algorithm 3 (`\label{alg:qrnoshift}`), repaired at Line 6 to return `d_i + p_i q_i^*`. -/
noncomputable def algQRNoShift {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ)
    (run : QRRun false n) : Fin n → ℂ := runQR false d β p q run
/-- Literal Algorithm 3 (`\label{alg:qrnoshift}`, line 1582) setting `λ_i ← d_i`. -/
noncomputable def algQRNoShiftLiteralD : {n : ℕ} → (Fin n → ℂ) → (Fin (n - 1) → ℂ) →
    (Fin n → ℂ) → (Fin n → ℂ) → QRRun false n → Fin n → ℂ
  | 0, _, _, _, _, .zero => Fin.elim0
  | 1, d, _, _, _, .one _ => fun _ ↦ d 0
  | _ + 2, d, β, p, q, .succ k steps _ _ _ rest =>
      let out := qrMultiSweep k steps d β p q
      Fin.cons (out.d 0)
        (algQRNoShiftLiteralD (tailVec out.d) (tailSub out.β) (tailVec out.p) (tailVec out.q) rest)
@[simp] theorem algQRNoShiftLiteralD_succ {m k : ℕ} (d : Fin (m + 2) → ℂ) (β : Fin (m + 1) → ℂ)
    (p q : Fin (m + 2) → ℂ) (steps : Fin k → QRStepRound false m)
    (addBack : QRAddBackRound false m) (checks : Fin (k + 1) → SubDiagCheckRound)
    (eig : EigExtractRound) (rest : QRRun false (m + 1)) :
    algQRNoShiftLiteralD d β p q (.succ k steps addBack checks eig rest) =
      let out := qrMultiSweep k steps d β p q
      Fin.cons (out.d 0) (algQRNoShiftLiteralD (tailVec out.d) (tailSub out.β)
        (tailVec out.p) (tailVec out.q) rest) := by
  rw [algQRNoShiftLiteralD.eq_3]
/-- Algorithm 4 (`\label{alg:qrshift}`): shifted explicit structured QR with Wilkinson shifts. -/
noncomputable def algQRShift {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ)
    (run : QRRun true n) : Fin n → ℂ := runQR true d β p q run
@[simp] theorem prefixSteps_zero_dim {b : Bool} (run : QRRun b 0) (ℓ : ℕ) :
    prefixSteps run ℓ = 0 := by cases run; rfl
@[simp] theorem prefixSteps_one_dim {b : Bool} (run : QRRun b 1) (ℓ : ℕ) :
    prefixSteps run ℓ = 0 := by cases run; rfl
@[simp] theorem prefixSteps_zero_len {b : Bool} {n : ℕ} (run : QRRun b n) :
    prefixSteps run 0 = 0 := by cases run <;> rfl
@[simp] theorem prefixSteps_succ {b : Bool} {m k : ℕ} (steps : Fin k → QRStepRound b m)
    (addBack : QRAddBackRound b m) (checks : Fin (k + 1) → SubDiagCheckRound)
    (eig : EigExtractRound) (rest : QRRun b (m + 1)) (ℓ : ℕ) :
    prefixSteps (.succ k steps addBack checks eig rest) (ℓ + 1) =
      k + prefixSteps rest ℓ := by
  rw [prefixSteps.eq_4]
/-- Convergence trace predicate for the first `ℓ` stages of `run`: each stage `while`-loop guard
holds for `t < k` and fails (`< ε`) at termination `t = k`. -/
def IsConvergedPrefix (b : Bool) (ε : ℝ) : {n : ℕ} → (Fin n → ℂ) → (Fin (n - 1) → ℂ) →
    (Fin n → ℂ) → (Fin n → ℂ) → QRRun b n → ℕ → Prop
  | 0, _, _, _, _, .zero, _ => True
  | 1, _, _, _, _, .one _, _ => True
  | _ + 2, _, _, _, _, _, 0 => True
  | m + 2, d, β, p, q, .succ k steps addBack checks _ rest, ℓ + 1 =>
      let out := runQRStage b k steps addBack d β p q
      (∀ t : Fin k, let st := runQRStageStateAt b steps d β p q t.1 (Nat.le_of_lt t.2)
        ε ≤ ‖evalSubDiagCheck (st.β (0 : Fin (m + 1))) (st.p 0) (st.q 1) (checks t.castSucc)‖) ∧
      ‖evalSubDiagCheck (out.β (0 : Fin (m + 1))) (out.p 0) (out.q 1)
        (checks (Fin.last k))‖ < ε ∧
      IsConvergedPrefix b ε (tailVec out.d) (tailSub out.β) (tailVec out.p) (tailVec out.q) rest ℓ
@[simp] theorem isConvergedPrefix_succ {b : Bool} {m k : ℕ} (ε : ℝ) (d : Fin (m + 2) → ℂ)
    (β : Fin (m + 1) → ℂ) (p q : Fin (m + 2) → ℂ) (steps : Fin k → QRStepRound b m)
    (addBack : QRAddBackRound b m) (checks : Fin (k + 1) → SubDiagCheckRound)
    (eig : EigExtractRound) (rest : QRRun b (m + 1)) (ℓ : ℕ) :
    IsConvergedPrefix b ε d β p q (.succ k steps addBack checks eig rest) (ℓ + 1) ↔
      let out := runQRStage b k steps addBack d β p q
      (∀ t : Fin k, let st := runQRStageStateAt b steps d β p q t.1 (Nat.le_of_lt t.2)
        ε ≤ ‖evalSubDiagCheck (st.β (0 : Fin (m + 1))) (st.p 0) (st.q 1) (checks t.castSucc)‖) ∧
      ‖evalSubDiagCheck (out.β (0 : Fin (m + 1))) (out.p 0) (out.q 1)
        (checks (Fin.last k))‖ < ε ∧
      IsConvergedPrefix b ε (tailVec out.d) (tailSub out.β) (tailVec out.p) (tailVec out.q)
        rest ℓ := by
  rw [IsConvergedPrefix.eq_4]
/-- Largest total shift magnitude `‖μSum‖` encountered during the first `ℓ` outer stages. -/
noncomputable def prefixMaxTotalShift : (b : Bool) → {n : ℕ} → (Fin n → ℂ) →
    (Fin (n - 1) → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) → QRRun b n → ℕ → ℝ
  | false, _, _, _, _, _, _, _ => 0
  | true, 0, _, _, _, _, .zero, _ => 0
  | true, 1, _, _, _, _, .one _, _ => 0
  | true, _ + 2, _, _, _, _, _, 0 => 0
  | true, _ + 2, d, β, p, q, .succ k steps addBack _ _ rest, ℓ + 1 =>
      let out := runQRStage true k steps addBack d β p q
      max (qrShiftMaxAt steps d β p q k le_rfl) (prefixMaxTotalShift true (tailVec out.d)
        (tailSub out.β) (tailVec out.p) (tailVec out.q) rest ℓ)
private lemma stageMaxShift_le {b : Bool} {m k : ℕ} (steps : Fin k → QRStepRound b m)
    (addBack : QRAddBackRound b m) (d : Vec (m + 2)) (β : Vec (m + 1)) (p q : Vec (m + 2))
    (checks : Fin (k + 1) → SubDiagCheckRound) (eig : EigExtractRound) (rest : QRRun b (m + 1))
    {ℓ : ℕ} {μMax : ℝ} (hμ0 : 0 ≤ μMax)
    (hμ : prefixMaxTotalShift b d β p q (.succ k steps addBack checks eig rest) (ℓ + 1) ≤ μMax) :
    let sc := stageShiftedSchedule b steps addBack d β p q
    (∀ t (ht : t ≤ k), ‖(qrShiftedStateAt sc.1 sc.2.1 d β p q t ht).1.μSum‖ ≤ μMax) ∧
    prefixMaxTotalShift b (tailVec (runQRStage b k steps addBack d β p q).d)
      (tailSub (runQRStage b k steps addBack d β p q).β) (tailVec (runQRStage b k steps addBack
        d β p q).p) (tailVec (runQRStage b k steps addBack d β p q).q) rest ℓ ≤ μMax := by
  cases b with
  | false =>
      refine ⟨fun t ht ↦ ?_, by simpa [prefixMaxTotalShift] using hμ0⟩
      have h0 : ∀ s (hs : s ≤ k), ‖(qrShiftedStateAt (0 : Fin k → ℂ)
          (fun j ↦ ⟨.zero, fun _ ↦ .zero, steps j⟩) d β p q s hs).1.μSum‖ = 0 := fun s hs ↦ by
        induction s with
          | zero => simp
          | succ s ih =>
              rw [qrShiftedStateAt_succ]
              change ‖flCAdd _ 0 ComplexAddRound.zero‖ = 0
              rw [flCAdd_zero, add_zero]; exact ih (Nat.le_of_succ_le hs)
      dsimp only [stageShiftedSchedule]; rw [h0 t ht]; exact hμ0
  | true =>
      have hm := max_le_iff.mp hμ; refine ⟨fun t ht ↦ ?_, hm.2⟩
      let steps' : Fin k → QRShiftStepRound m := steps
      have hst := qrShiftInnerStateAt_eq_shifted steps' d β p q t ht
      dsimp only [stageShiftedSchedule] at hst ⊢; rw [← hst]
      exact (qrShiftMaxAt_mono steps' d β p q ht le_rfl).trans hm.1
/-- Backward stability of a single outer stage of Algorithm 3 (`false`) or Algorithm 4 (`true`),
together with the remaining-stages total shift bound. -/
theorem runQRStage_backstab {b : Bool} {m k ℓ : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hA : IsOffDiagHermitian A) {p q : Fin (m + 2) → ℂ}
    (hH : (A + rankOne p q).IsLowerHessenberg) {u μMax : ℝ} (hu0 : 0 ≤ u)
    (huk : 262144 * ((k : ℝ) + 1) ^ 2 * (((m + 2 : ℕ) : ℝ) + 1) ^ 2 * u ≤ 1) (hμ0 : 0 ≤ μMax)
    (steps : Fin k → QRStepRound b m) (addBack : QRAddBackRound b m)
    (checks : Fin (k + 1) → SubDiagCheckRound) (eig : EigExtractRound) (rest : QRRun b (m + 1))
    (hsteps : ∀ t, QRStepRound.BoundedBy (steps t) u) (hadd : QRAddBackRound.BoundedBy addBack u)
    (hμ : prefixMaxTotalShift b (Matrix.diag A) (superdiag A) p q
      (.succ k steps addBack checks eig rest) (ℓ + 1) ≤ μMax) :
    let out := runQRStage b k steps addBack (Matrix.diag A) (superdiag A) p q
    let Ahat := hermitianFromGenerators out.d out.β out.p out.q
    let M := ‖A‖ + Real.sqrt (m + 2 : ℕ) * μMax + 3 * (k : ℝ) * ‖skewDiagPart A‖
    prefixMaxTotalShift b (tailVec out.d) (tailSub out.β) (tailVec out.p) (tailVec out.q)
      rest ℓ ≤ μMax ∧
    ∃ (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (δA : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
      (δp δq : Fin (m + 2) → ℂ),
      U ∈ Matrix.unitaryGroup (Fin (m + 2)) ℂ ∧ Ahat = U * (A + δA) * Uᴴ ∧
      out.p = U *ᵥ (p + δp) ∧ out.q = U *ᵥ (q + δq) ∧
      ‖δA‖ ≤ 262144 * ((k : ℝ) + 1) ^ 2 * ((m + 2 : ℕ) : ℝ) ^ 2 * M * u +
        3 * (k : ℝ) * ‖skewDiagPart A‖ ∧
      ‖skewDiagPart Ahat‖ ≤ ‖skewDiagPart A‖ +
        131072 * ((k : ℝ) + 1) * ((m + 2 : ℕ) : ℝ) ^ 2 * M * u ∧
      ‖WithLp.toLp 2 δp‖ ≤ 8192 * (k : ℝ) * ((m + 2 : ℕ) : ℝ) * ‖WithLp.toLp 2 p‖ * u ∧
      ‖WithLp.toLp 2 δq‖ ≤ 1024 * (k : ℝ) * ((m + 2 : ℕ) : ℝ) * ‖WithLp.toLp 2 q‖ * u := by
  obtain ⟨hstageEq, hB⟩ :=
    runQRStage_eq_qrShiftedMultiRun b k steps addBack A.diag (superdiag A) p q
  obtain ⟨hstepB, haddB⟩ := hB u hsteps hadd hu0
  obtain ⟨hμt, hμrest⟩ := stageMaxShift_le steps addBack A.diag (superdiag A) p q checks eig rest
    hμ0 hμ
  refine ⟨hμrest, ?_⟩
  rw [hstageEq]
  exact lem_backstabiter_shifted hA hH k hu0 huk hμ0 hstepB haddB hμt
/-- Counterexample showing literal Algorithm 3 Line 6 (`λ ← d`) fails backward stability at `u = 0`
on `A = Matrix.of (fun i j ↦ if i = j then 0 else -1)`, `p = q = ![1, 1]`, where `A + p q* = 1`. -/
theorem counterexample_algQRNoShift_literal_d :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else -1
    let p : Fin 2 → ℂ := ![1, 1]; let q : Fin 2 → ℂ := ![1, 1]
    let run : QRRun false 2 := QRRun.succ 0 Fin.elim0 (PUnit.unit : QRAddBackRound false 0)
      (fun _ ↦ .zero) .zero (.one .zero)
    A.IsHermitian ∧ (A + rankOne p q).IsLowerHessenberg ∧
      IsConvergedPrefix false (1 / 100) A.diag (superdiag A) p q run 2 ∧ run.BoundedBy 0 ∧
      let evals := algQRNoShiftLiteralD A.diag (superdiag A) p q run
      ¬∃ δA : Matrix (Fin 2) (Fin 2) ℂ, ‖δA‖ ≤ 1 / 2 ∧
        ((A + δA) + rankOne p q).charpoly.IsRoot (evals 0) := by
  dsimp only; set A : Mat 2 := Matrix.of fun i j ↦ if i = j then 0 else -1
  set p : Vec 2 := ![1, 1]; set q : Vec 2 := ![1, 1]
  let run : QRRun false 2 := QRRun.succ 0 Fin.elim0 (PUnit.unit : QRAddBackRound false 0)
    (fun _ ↦ .zero) .zero (.one .zero)
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply]
  have hApq : A + rankOne p q = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, p, q]
  have hH : (A + rankOne p q).IsLowerHessenberg := hApq ▸ Matrix.IsLowerTriangular.isLowerHessenberg
    (fun i j hij ↦ by simp [OrderDual.toDual_lt_toDual.mp hij |>.ne])
  have hconv : IsConvergedPrefix false (1 / 100) A.diag (superdiag A) p q run 2 := by
    refine ⟨fun t ↦ Fin.elim0 t, ?_, trivial⟩
    change ‖evalSubDiagCheck (superdiag A 0) (p 0) (q 1) .zero‖ < 1 / 100
    rw [evalSubDiagCheck_zero, superdiag_apply]; simp [A, p, q]
  refine ⟨hA, hH, hconv, ⟨fun t ↦ Fin.elim0 t, trivial, fun _ ↦ SubDiagCheckRound.boundedBy_zero
    le_rfl, EigExtractRound.boundedBy_zero le_rfl, EigExtractRound.boundedBy_zero le_rfl⟩, ?_⟩
  rintro ⟨δA, hδA, hroot⟩
  have hlam : algQRNoShiftLiteralD A.diag (superdiag A) p q run 0 = 0 := by
    change A 0 0 = 0; simp [A]
  rw [hlam, Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot
  have hmat : Matrix.scalar (Fin 2) (0 : ℂ) - ((A + δA) + rankOne p q) = -(1 + δA) := by
    rw [show (A + δA) + rankOne p q = (A + rankOne p q) + δA by abel, hApq]; ext i j; simp
  rw [hmat, Matrix.det_neg, Fintype.card_fin] at hroot
  have hdet0 : (1 + δA).det = 0 := by simpa using hroot
  have hnb (i j : Fin 2) : ‖δA i j‖ ≤ 1 / 2 := (norm_apply_le_frobenius_norm δA i j).trans hδA
  have hdg (i : Fin 2) : 1 / 2 ≤ ‖1 + δA i i‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-δA i i)
    rw [sub_neg_eq_add, norm_one, norm_neg] at h1; linarith [hnb i i]
  have heq : (1 + δA 0 0) * (1 + δA 1 1) = δA 0 1 * δA 1 0 := by
    have hd : (1 + δA).det = (1 + δA 0 0) * (1 + δA 1 1) - δA 0 1 * δA 1 0 := by
      rw [Matrix.det_fin_two]; simp
    rw [hd] at hdet0; linear_combination hdet0
  have hlo : 1 / 4 ≤ ‖δA 0 1‖ * ‖δA 1 0‖ := by
    rw [← norm_mul, ← heq, norm_mul]
    nlinarith [mul_le_mul (hdg 0) (hdg 1) (by positivity) (by positivity)]
  have h00s : ‖δA 0 0‖ ^ 2 + ‖δA 1 1‖ ^ 2 + ‖δA 0 1‖ ^ 2 + ‖δA 1 0‖ ^ 2 ≤ 1 / 4 := by
    have hs := (sq_le_sq₀ (nnn _) (by norm_num)).mpr hδA
    rw [sq_frob_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hs; linarith
  nlinarith [sq_nonneg (‖δA 0 1‖ - ‖δA 1 0‖), sq_nonneg ‖δA 0 0‖, sq_nonneg ‖δA 1 1‖]

end Papers.arxiv_2102_12186

