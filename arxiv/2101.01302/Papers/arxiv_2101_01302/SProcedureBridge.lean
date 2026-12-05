module

public import PaperLib.Optimization.Conic.YakubovichSLemma
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
public import TauCeti.Analysis.Matrix.Realify

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Zhang, Kanapathippillai Cumanan,
   Jeyarajan Thiyagalingam, Yanqun Tang, Wei Wang, Zhiguo Ding, Octavia A. Dobre, "Exploiting
   Deep Learning for Secure Transmission in an Underlay Cognitive Radio Network",
   arXiv:2101.01302 (v1), https://arxiv.org/abs/2101.01302. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Complex Hermitian $\mathcal{S}$-Procedure and $2 \times 2$ Positive Semidefinite Calculus

This module develops the $2 \times 2$ complex Hermitian positive semidefinite (PSD) calculus,
convexity of the complex Hermitian PSD cone, the general inhomogeneous complex Hermitian
$\mathcal{S}$-procedure, and the scalar complex disk $\mathcal{S}$-procedure used in the robust
semidefinite reformulation of secrecy rate maximization under bounded channel uncertainties
(`arXiv:2101.01302v1`, Section III-B and Appendix A):

1. **$2 \times 2$ Complex Hermitian Matrices**:
   `hermTwoByTwo a b d` constructs the $2 \times 2$ complex Hermitian matrix with real diagonal
   entries `a`, `d` and off-diagonal entries `star b`, `b`, equipped with `@[simp, grind =]`
   entry evaluation lemmas, algebraic linearity rules, quadratic form expansion
   `dotProduct_hermTwoByTwo_mulVec`, and Sylvester's PSD characterization
   `hermTwoByTwo_posSemidef_iff` (via `IsHermitian.posSemidef_iff_trace_nonneg_and_det_nonneg`).
2. **Convexity of the Complex Hermitian PSD Cone**:
   nonnegative real scalar multiplication (`posSemidef_smul_real`) and convexity over `ℝ`
   (`convex_setOf_posSemidef`).
3. **General Complex Hermitian $\mathcal{S}$-Procedure**:
   realification of inhomogeneous complex Hermitian quadratic forms `complexInhomogQuad` via
   `Matrix.realify` (`complexHermitian_sProcedure_iff`), together with the homogenized
   `(n ⊕ Unit) × (n ⊕ Unit)` complex Hermitian block matrix `complexHomogQuadMatrix` and block LMI
   equivalence `complexHermitian_sProcedure_lmi_iff` under Slater strict feasibility.
4. **Scalar Complex Disk $\mathcal{S}$-Procedure and Zero-Radius Sharpness**:
   soundness (`complexDisk_sProcedure_sound`) and exact equivalence
   (`complexDisk_sProcedure_iff`) for $2 \times 2$ complex Hermitian LMI relaxations over disks
   `‖e‖ ≤ ε` (`0 < ε`), together with an explicit zero-radius counterexample
   `complexDisk_sProcedure_zeroRadius_counterexample` showing necessity of `0 < ε` and a
   positive-radius non-vacuity witness `exists_complexDisk_sProcedure_witness`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_01302.hermTwoByTwo`,
  `Papers.arxiv_2101_01302.hermTwoByTwo_def`,
  `Papers.arxiv_2101_01302.hermTwoByTwo_zero_zero`,
  `Papers.arxiv_2101_01302.hermTwoByTwo_zero_one`,
  `Papers.arxiv_2101_01302.hermTwoByTwo_one_zero`,
  `Papers.arxiv_2101_01302.hermTwoByTwo_one_one`,
  `Papers.arxiv_2101_01302.hermTwoByTwo_add`,
  `Papers.arxiv_2101_01302.hermTwoByTwo_sub`,
  `Papers.arxiv_2101_01302.hermTwoByTwo_neg`,
  `Papers.arxiv_2101_01302.hermTwoByTwo_smul`,
  `Papers.arxiv_2101_01302.isHermitian_hermTwoByTwo`,
  `Papers.arxiv_2101_01302.dotProduct_hermTwoByTwo_mulVec`,
  `Papers.arxiv_2101_01302.hermTwoByTwo_posSemidef_iff`: $2 \times 2$ complex Hermitian matrices
  and their PSD characterization.
- `Papers.arxiv_2101_01302.posSemidef_smul_real`,
  `Papers.arxiv_2101_01302.convex_setOf_posSemidef`: real convexity of the complex Hermitian PSD
  cone.
- `Papers.arxiv_2101_01302.complexInhomogQuad`,
  `Papers.arxiv_2101_01302.complexInhomogQuad_def`,
  `Papers.arxiv_2101_01302.complexInhomogQuad_apply`,
  `Papers.arxiv_2101_01302.complexHermitian_sProcedure_iff`,
  `Papers.arxiv_2101_01302.complexHomogQuadMatrix`,
  `Papers.arxiv_2101_01302.complexHomogQuadMatrix_def`,
  `Papers.arxiv_2101_01302.complexHomogQuadMatrix_inl_inl`,
  `Papers.arxiv_2101_01302.complexHomogQuadMatrix_inl_inr`,
  `Papers.arxiv_2101_01302.complexHomogQuadMatrix_inr_inl`,
  `Papers.arxiv_2101_01302.complexHomogQuadMatrix_inr_inr`,
  `Papers.arxiv_2101_01302.isHermitian_complexHomogQuadMatrix`,
  `Papers.arxiv_2101_01302.complexHomogQuadMatrix_sub`,
  `Papers.arxiv_2101_01302.complexHomogQuadMatrix_smul_real`,
  `Papers.arxiv_2101_01302.sumElim_dotProduct_complexHomogQuadMatrix_mulVec`,
  `Papers.arxiv_2101_01302.complexHomogQuadMatrix_posSemidef_iff`,
  `Papers.arxiv_2101_01302.complexHermitian_sProcedure_lmi_iff`: inhomogeneous complex Hermitian
  quadratic forms, homogenized block matrix API, and the general complex Hermitian
  $\mathcal{S}$-procedure.
- `Papers.arxiv_2101_01302.complexDisk_sProcedure_sound`,
  `Papers.arxiv_2101_01302.complexDisk_sProcedure_iff`,
  `Papers.arxiv_2101_01302.complexDisk_sProcedure_zeroRadius_counterexample`,
  `Papers.arxiv_2101_01302.exists_complexDisk_sProcedure_witness`: scalar complex disk
  $\mathcal{S}$-procedure, zero-radius counterexample, and positive-radius witness.

## Source correspondence

- Appendix A, Lemma 1 (`S-Procedure`): formalized in general complex Hermitian form by
  `Papers.arxiv_2101_01302.complexHermitian_sProcedure_iff` and
  `Papers.arxiv_2101_01302.complexHermitian_sProcedure_lmi_iff`, and specialized to scalar complex
  uncertainty disks by `Papers.arxiv_2101_01302.complexDisk_sProcedure_sound` and
  `Papers.arxiv_2101_01302.complexDisk_sProcedure_iff`.
- Section III-B, Proposition 1 (``): $2 \times 2$ Hermitian PSD
  matrix API `Papers.arxiv_2101_01302.hermTwoByTwo` and PSD cone convexity
  `Papers.arxiv_2101_01302.convex_setOf_posSemidef`.

## Formalization Notes

- In Appendix A (Lemma 1) of `arXiv:2101.01302v1`, the $\mathcal{S}$-procedure equivalence is
  stated without Slater's strict feasibility hypothesis `∃ x₀, f₁(x₀) < 0`. When specialized to
  the complex uncertainty disk `‖e‖ ≤ ε` (`|e|² - ε² ≤ 0`), Slater feasibility holds if and
  only if `0 < ε`. At `ε = 0` (the perfect-CSI specialization considered in Section IV), the
  converse direction fails, as witnessed by
  `Papers.arxiv_2101_01302.complexDisk_sProcedure_zeroRadius_counterexample`.
- In Section III-B and Appendix A, the $2 \times 2$ LMI matrices print the complex channel
  estimate without conjugation in the upper-right entry; `hermTwoByTwo` places `star b` in the
  `(0, 1)` entry so the matrix is genuinely Hermitian.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Papers.arxiv_2101_01302

/-! ### $2 \times 2$ Complex Hermitian Matrices and PSD Characterization -/

section HermTwoByTwo

/-- The $2 \times 2$ complex Hermitian matrix with real diagonal entries `a`, `d`, upper-right
entry `star b`, and lower-left entry `b`. -/
def hermTwoByTwo (a : ℝ) (b : ℂ) (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => star b
    | 1, 0 => b
    | 1, 1 => d

/-- Definitional unfolding lemma for `hermTwoByTwo`. -/
theorem hermTwoByTwo_def (a : ℝ) (b : ℂ) (d : ℝ) :
    hermTwoByTwo a b d =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => a
        | 0, 1 => star b
        | 1, 0 => b
        | 1, 1 => d := rfl

/-- Top-left entry of `hermTwoByTwo a b d`. -/
@[simp, grind =]
theorem hermTwoByTwo_zero_zero (a : ℝ) (b : ℂ) (d : ℝ) :
    hermTwoByTwo a b d 0 0 = a := by
  rfl

/-- Top-right entry of `hermTwoByTwo a b d`. -/
@[simp, grind =]
theorem hermTwoByTwo_zero_one (a : ℝ) (b : ℂ) (d : ℝ) :
    hermTwoByTwo a b d 0 1 = star b := by
  rfl

/-- Bottom-left entry of `hermTwoByTwo a b d`. -/
@[simp, grind =]
theorem hermTwoByTwo_one_zero (a : ℝ) (b : ℂ) (d : ℝ) :
    hermTwoByTwo a b d 1 0 = b := by
  rfl

/-- Bottom-right entry of `hermTwoByTwo a b d`. -/
@[simp, grind =]
theorem hermTwoByTwo_one_one (a : ℝ) (b : ℂ) (d : ℝ) :
    hermTwoByTwo a b d 1 1 = d := by
  rfl

/-- Addition rule for `hermTwoByTwo` in its parameters. -/
theorem hermTwoByTwo_add (a₁ a₂ : ℝ) (b₁ b₂ : ℂ) (d₁ d₂ : ℝ) :
    hermTwoByTwo (a₁ + a₂) (b₁ + b₂) (d₁ + d₂) =
      hermTwoByTwo a₁ b₁ d₁ + hermTwoByTwo a₂ b₂ d₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Subtraction rule for `hermTwoByTwo` in its parameters. -/
theorem hermTwoByTwo_sub (a₁ a₂ : ℝ) (b₁ b₂ : ℂ) (d₁ d₂ : ℝ) :
    hermTwoByTwo (a₁ - a₂) (b₁ - b₂) (d₁ - d₂) =
      hermTwoByTwo a₁ b₁ d₁ - hermTwoByTwo a₂ b₂ d₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Negation rule for `hermTwoByTwo` in its parameters. -/
theorem hermTwoByTwo_neg (a : ℝ) (b : ℂ) (d : ℝ) :
    hermTwoByTwo (-a) (-b) (-d) = -hermTwoByTwo a b d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Real scalar multiplication rule for `hermTwoByTwo`. -/
theorem hermTwoByTwo_smul (r a : ℝ) (b : ℂ) (d : ℝ) :
    hermTwoByTwo (r * a) ((r : ℂ) * b) (r * d) = (r : ℂ) • hermTwoByTwo a b d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Every matrix `hermTwoByTwo a b d` is Hermitian. -/
theorem isHermitian_hermTwoByTwo (a : ℝ) (b : ℂ) (d : ℝ) :
    (hermTwoByTwo a b d).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]

private lemma complex_star_re (z : ℂ) : (star z).re = z.re := rfl

private lemma complex_star_im (z : ℂ) : (star z).im = -z.im := rfl

private lemma complex_star_mul_self (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp
    ring

/-- Quadratic form expansion of `hermTwoByTwo a b d` at any vector `x : Fin 2 → ℂ`. -/
theorem dotProduct_hermTwoByTwo_mulVec (a : ℝ) (b : ℂ) (d : ℝ) (x : Fin 2 → ℂ) :
    star x ⬝ᵥ (hermTwoByTwo a b d) *ᵥ x =
      ((a * Complex.normSq (x 0) + 2 * (star (x 0) * star b * x 1).re +
        d * Complex.normSq (x 1) : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, hermTwoByTwo_zero_zero, hermTwoByTwo_zero_one,
    hermTwoByTwo_one_zero, hermTwoByTwo_one_one, Complex.normSq_apply, Pi.star_apply]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, complex_star_re, complex_star_im]
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, complex_star_re, complex_star_im]
    ring

/-- Sylvester's criterion for `hermTwoByTwo a b d`: the matrix is positive semidefinite if and
only if its diagonal entries are nonnegative and `Complex.normSq b ≤ a * d`. -/
theorem hermTwoByTwo_posSemidef_iff (a : ℝ) (b : ℂ) (d : ℝ) :
    (hermTwoByTwo a b d).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ d ∧ Complex.normSq b ≤ a * d := by
  have hHerm := isHermitian_hermTwoByTwo a b d
  rw [hHerm.posSemidef_iff_trace_nonneg_and_det_nonneg]
  have htr : (hermTwoByTwo a b d).trace = ((a + d : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_two]
    simp [Complex.ofReal_add]
  have hdet : (hermTwoByTwo a b d).det = ((a * d - Complex.normSq b : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp [← Complex.normSq_eq_conj_mul_self]
  rw [htr, hdet, Complex.zero_le_real, Complex.zero_le_real]
  refine ⟨fun ⟨htr0, hdet0⟩ ↦ ?_, fun ⟨ha, hd, hbd⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hns : 0 ≤ Complex.normSq b := Complex.normSq_nonneg b
  have hbd : Complex.normSq b ≤ a * d := by linarith
  have had : 0 ≤ a * d := hns.trans hbd
  rcases le_or_gt 0 a with ha | ha
  · exact ⟨ha, by nlinarith, hbd⟩
  · nlinarith

end HermTwoByTwo

/-! ### Convexity of the Complex Hermitian PSD Cone -/

section PSDConeConvexity

/-- Scaling a complex positive semidefinite matrix by a nonnegative real scalar preserves positive
semidefiniteness. -/
theorem posSemidef_smul_real {n : Type*} {A : Matrix n n ℂ}
    (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) : ((r : ℂ) • A).PosSemidef := by
  have hsmul : (r : ℂ) • A = r • A := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul]
  exact hA.smul hr

/-- The cone of complex Hermitian positive semidefinite matrices `{A : Matrix n n ℂ | A.PosSemidef}`
is convex over `ℝ`. -/
theorem convex_setOf_posSemidef {n : Type*} :
    Convex ℝ {A : Matrix n n ℂ | A.PosSemidef} := by
  intro A hA B hB a b ha hb _
  change (a • A + b • B).PosSemidef
  exact (hA.smul ha).add (hB.smul hb)

end PSDConeConvexity

/-! ### General Inhomogeneous Complex Hermitian $\mathcal{S}$-Procedure -/

section ComplexHermitianSProcedure

/-- The inhomogeneous complex Hermitian quadratic form
`x ↦ (star x ⬝ᵥ A *ᵥ x).re + 2 * (star b ⬝ᵥ x).re + c` associated with matrix
`A : Matrix n n ℂ`, linear vector `b : n → ℂ`, and real constant `c : ℝ`. -/
def complexInhomogQuad {n : Type*} [Fintype n] (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ)
    (x : n → ℂ) : ℝ :=
  (star x ⬝ᵥ A *ᵥ x).re + 2 * (star b ⬝ᵥ x).re + c

/-- Definitional expansion of `complexInhomogQuad`. -/
theorem complexInhomogQuad_def {n : Type*} [Fintype n] (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) :
    complexInhomogQuad A b c = fun x ↦ (star x ⬝ᵥ A *ᵥ x).re + 2 * (star b ⬝ᵥ x).re + c := by
  rfl

/-- Evaluation formula for `complexInhomogQuad`. -/
@[simp, grind =]
theorem complexInhomogQuad_apply {n : Type*} [Fintype n] (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ)
    (x : n → ℂ) :
    complexInhomogQuad A b c x = (star x ⬝ᵥ A *ᵥ x).re + 2 * (star b ⬝ᵥ x).re + c := by
  rfl

private def splitRealVec {n : Type*} (x : n → ℂ) : n ⊕ n → ℝ :=
  Sum.elim (fun i ↦ (x i).re) (fun i ↦ (x i).im)

private def unsplitComplexVec {n : Type*} (y : n ⊕ n → ℝ) : n → ℂ :=
  fun i ↦ ⟨y (Sum.inl i), y (Sum.inr i)⟩

private lemma splitRealVec_unsplit {n : Type*} (y : n ⊕ n → ℝ) :
    splitRealVec (unsplitComplexVec y) = y := by
  ext (i | i) <;> rfl

private lemma inhomogQuad_realify {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (b : n → ℂ) (c : ℝ) (x : n → ℂ) :
    Matrix.inhomogQuad A.realify (splitRealVec b) c (splitRealVec x) =
      complexInhomogQuad A b c x := by
  simp only [Matrix.inhomogQuad_apply, complexInhomogQuad_apply]
  have hlin : splitRealVec b ⬝ᵥ splitRealVec x = (star b ⬝ᵥ x).re := by
    simp only [splitRealVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Complex.re_sum, Complex.mul_re, Pi.star_apply, complex_star_re, complex_star_im]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hquad : splitRealVec x ⬝ᵥ A.realify *ᵥ splitRealVec x = (star x ⬝ᵥ A *ᵥ x).re := by
    simpa [splitRealVec] using Matrix.dotProduct_realify_mulVec A x
  rw [hquad, hlin]

private lemma inhomogQuad_realify_eq {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (b : n → ℂ) (c : ℝ) (y : n ⊕ n → ℝ) :
    Matrix.inhomogQuad A.realify (splitRealVec b) c y =
      complexInhomogQuad A b c (unsplitComplexVec y) := by
  simpa [splitRealVec_unsplit] using inhomogQuad_realify A b c (unsplitComplexVec y)

/-- **Complex Hermitian $\mathcal{S}$-Procedure**: for Hermitian matrices `A₁ A₂ : Matrix n n ℂ`,
vectors `b₁ b₂ : n → ℂ`, and real scalars `c₁ c₂ : ℝ` satisfying Slater's strict feasibility
condition `∃ x₀, complexInhomogQuad A₁ b₁ c₁ x₀ < 0`, the quadratic implication
`∀ x, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0` holds if and only
if there exists `lam ≥ 0` such that
`complexInhomogQuad A₂ b₂ c₂ x ≤ lam * complexInhomogQuad A₁ b₁ c₁ x` for all `x : n → ℂ`. -/
theorem complexHermitian_sProcedure_iff {n : Type*} [Fintype n] {A₁ A₂ : Matrix n n ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) {b₁ b₂ : n → ℂ} {c₁ c₂ : ℝ}
    (hSlater : ∃ x₀ : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x₀ < 0) :
    (∀ x : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∀ x : n → ℂ,
        complexInhomogQuad A₂ b₂ c₂ x ≤ lam * complexInhomogQuad A₁ b₁ c₁ x := by
  obtain ⟨x₀, hx₀⟩ := hSlater
  have hSlaterReal :
      ∃ y₀ : n ⊕ n → ℝ,
        Matrix.inhomogQuad A₁.realify (splitRealVec b₁) c₁ y₀ < 0 :=
    ⟨splitRealVec x₀, by rwa [inhomogQuad_realify]⟩
  have hs := Matrix.sLemma_inhomog_iff hA₂.isSymm_realify hA₁.isSymm_realify
    (a := splitRealVec b₂) (α := c₂) hSlaterReal
  have hlhs :
      (∀ x : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0) ↔
        (∀ y : n ⊕ n → ℝ,
          Matrix.inhomogQuad A₁.realify (splitRealVec b₁) c₁ y ≤ 0 →
            Matrix.inhomogQuad A₂.realify (splitRealVec b₂) c₂ y ≤ 0) := by
    refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
    · rw [inhomogQuad_realify_eq] at hy ⊢
      exact h (unsplitComplexVec y) hy
    · rw [← inhomogQuad_realify A₁ b₁ c₁ x] at hx
      rw [← inhomogQuad_realify A₂ b₂ c₂ x]
      exact h (splitRealVec x) hx
  have hrhs :
      (∃ lam : ℝ, 0 ≤ lam ∧ ∀ y : n ⊕ n → ℝ,
        Matrix.inhomogQuad A₂.realify (splitRealVec b₂) c₂ y ≤
          lam * Matrix.inhomogQuad A₁.realify (splitRealVec b₁) c₁ y) ↔
      (∃ lam : ℝ, 0 ≤ lam ∧ ∀ x : n → ℂ,
        complexInhomogQuad A₂ b₂ c₂ x ≤ lam * complexInhomogQuad A₁ b₁ c₁ x) := by
    refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
    · rw [← inhomogQuad_realify A₂ b₂ c₂ x, ← inhomogQuad_realify A₁ b₁ c₁ x]
      exact h (splitRealVec x)
    · rw [inhomogQuad_realify_eq, inhomogQuad_realify_eq]
      exact h (unsplitComplexVec y)
  exact hlhs.trans (hs.trans hrhs)

private lemma nonpos_of_forall_real_quad_nonneg {A B C : ℝ}
    (h : ∀ t : ℝ, 0 ≤ A * t ^ 2 + B * t + C) : 0 ≤ A := by
  by_contra! hA
  let t : ℝ := max 1 ((|B| + |C| + 1) / (-A))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 ≤ t := by linarith
  have hAt : |B| + |C| + 1 ≤ (-A) * t := by
    have hdiv : (|B| + |C| + 1) / (-A) ≤ t := le_max_right _ _
    linarith [(div_le_iff₀ (neg_pos.mpr hA)).mp hdiv]
  have hB : B ≤ |B| := le_abs_self B
  have hC : C ≤ |C| := le_abs_self C
  have hval := h t
  have h1 : |C| + 1 ≤ (-A) * t - B := by linarith
  have h2 : t * (|C| + 1) ≤ t * ((-A) * t - B) := mul_le_mul_of_nonneg_left h1 ht0
  have heq : t * ((-A) * t - B) = -(A * t ^ 2 + B * t) := by ring
  rw [heq] at h2
  have h3 : 1 ≤ t * (|C| + 1) - |C| := by nlinarith [abs_nonneg C]
  linarith

/-- Homogenized `(n ⊕ Unit) × (n ⊕ Unit)` complex Hermitian block matrix associated with the
inhomogeneous complex Hermitian quadratic form
`x ↦ (star x ⬝ᵥ A *ᵥ x).re + 2 * (star b ⬝ᵥ x).re + c`. -/
def complexHomogQuadMatrix {n : Type*} (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  Matrix.fromBlocks A (Matrix.of fun i _ ↦ b i) (Matrix.of fun _ j ↦ star (b j))
    (Matrix.of fun _ _ ↦ (c : ℂ))

/-- Definitional unfolding lemma for `complexHomogQuadMatrix`. -/
theorem complexHomogQuadMatrix_def {n : Type*} (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) :
    complexHomogQuadMatrix A b c =
      Matrix.fromBlocks A (Matrix.of fun i _ ↦ b i) (Matrix.of fun _ j ↦ star (b j))
        (Matrix.of fun _ _ ↦ (c : ℂ)) := rfl

@[simp, grind =]
theorem complexHomogQuadMatrix_inl_inl {n : Type*} (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ)
    (i j : n) :
    complexHomogQuadMatrix A b c (Sum.inl i) (Sum.inl j) = A i j := rfl

@[simp, grind =]
theorem complexHomogQuadMatrix_inl_inr {n : Type*} (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ)
    (i : n) (u : Unit) :
    complexHomogQuadMatrix A b c (Sum.inl i) (Sum.inr u) = b i := rfl

@[simp, grind =]
theorem complexHomogQuadMatrix_inr_inl {n : Type*} (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ)
    (u : Unit) (j : n) :
    complexHomogQuadMatrix A b c (Sum.inr u) (Sum.inl j) = star (b j) := rfl

@[simp, grind =]
theorem complexHomogQuadMatrix_inr_inr {n : Type*} (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ)
    (u v : Unit) :
    complexHomogQuadMatrix A b c (Sum.inr u) (Sum.inr v) = (c : ℂ) := rfl

/-- If `A` is Hermitian, then `complexHomogQuadMatrix A b c` is Hermitian. -/
theorem isHermitian_complexHomogQuadMatrix {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (b : n → ℂ) (c : ℝ) :
    (complexHomogQuadMatrix A b c).IsHermitian := by
  ext (i | u) (j | v)
  · exact hA.apply i j
  · simp [conjTranspose_apply]
  · simp [conjTranspose_apply]
  · simp [conjTranspose_apply]

/-- Subtraction rule for `complexHomogQuadMatrix` in its coefficients. -/
theorem complexHomogQuadMatrix_sub {n : Type*} (A₁ A₂ : Matrix n n ℂ) (b₁ b₂ : n → ℂ)
    (c₁ c₂ : ℝ) :
    complexHomogQuadMatrix (A₁ - A₂) (b₁ - b₂) (c₁ - c₂) =
      complexHomogQuadMatrix A₁ b₁ c₁ - complexHomogQuadMatrix A₂ b₂ c₂ := by
  ext (i | u) (j | v) <;> simp

/-- Real scalar multiplication rule for `complexHomogQuadMatrix`. -/
theorem complexHomogQuadMatrix_smul_real {n : Type*} (r : ℝ) (A : Matrix n n ℂ) (b : n → ℂ)
    (c : ℝ) :
    complexHomogQuadMatrix ((r : ℂ) • A) ((r : ℂ) • b) (r * c) =
      (r : ℂ) • complexHomogQuadMatrix A b c := by
  ext (i | u) (j | v) <;> simp

/-- Quadratic form identity for `complexHomogQuadMatrix A b c` at
`Sum.elim x (fun _ : Unit ↦ z)`. -/
theorem sumElim_dotProduct_complexHomogQuadMatrix_mulVec {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) (x : n → ℂ) (z : ℂ) :
    (star (Sum.elim x (fun _ : Unit ↦ z)) ⬝ᵥ
        complexHomogQuadMatrix A b c *ᵥ Sum.elim x (fun _ : Unit ↦ z)).re =
      (star x ⬝ᵥ A *ᵥ x).re + 2 * (star z * (star b ⬝ᵥ x)).re + c * Complex.normSq z := by
  rw [complexHomogQuadMatrix_def, Matrix.fromBlocks_mulVec,
    show star (Sum.elim x (fun _ : Unit ↦ z)) = Sum.elim (star x) (fun _ : Unit ↦ star z) by
      ext (i | u) <;> rfl,
    sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have h1 : (Matrix.of fun i (_ : Unit) ↦ b i) *ᵥ (fun _ : Unit ↦ z) = z • b := by
    ext i; simp [mulVec, dotProduct, mul_comm]
  have h2 : (Matrix.of fun (_ : Unit) j ↦ star (b j)) *ᵥ x = fun _ ↦ star b ⬝ᵥ x := by
    ext _; simp [mulVec, dotProduct]
  have h3 : (Matrix.of fun (_ _ : Unit) ↦ (c : ℂ)) *ᵥ (fun _ : Unit ↦ z) =
      fun _ ↦ (c : ℂ) * z := by
    ext _; simp [mulVec, dotProduct]
  rw [h1, h2, h3, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Fintype.sum_unique]
  have hcross : (z * (star x ⬝ᵥ b) + star z * (star b ⬝ᵥ x)).re =
      2 * (star z * (star b ⬝ᵥ x)).re := by
    have hconj : star (star z * (star b ⬝ᵥ x)) = z * (star x ⬝ᵥ b) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [← hconj]
    simp only [Complex.add_re, complex_star_re]
    ring
  have hdiag : (star z * ((c : ℂ) * z)).re = c * Complex.normSq z := by
    calc (star z * ((c : ℂ) * z)).re
        = ((c : ℂ) * (star z * z)).re := by ring_nf
      _ = c * Complex.normSq z := by
          rw [complex_star_mul_self z, Complex.re_ofReal_mul, Complex.ofReal_re]
  simp only [dotProduct] at hcross
  rw [Complex.add_re] at hcross
  simp only [Complex.add_re]
  linarith

/-- Characterization of positive semidefiniteness of `complexHomogQuadMatrix A b c` in terms of
Hermitian symmetry of `A` and global nonnegativity of `complexInhomogQuad A b c`. -/
theorem complexHomogQuadMatrix_posSemidef_iff {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) :
    (complexHomogQuadMatrix A b c).PosSemidef ↔
      A.IsHermitian ∧ ∀ x : n → ℂ, 0 ≤ complexInhomogQuad A b c x := by
  refine ⟨fun h ↦ ⟨?_, fun x ↦ ?_⟩, fun ⟨hA, hx⟩ ↦ ?_⟩
  · ext i j
    exact h.isHermitian.apply (Sum.inl i) (Sum.inl j)
  · have hquad :=
      (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (Sum.elim x (fun _ : Unit ↦ 1)))).1
    rw [sumElim_dotProduct_complexHomogQuadMatrix_mulVec] at hquad
    simpa [complexInhomogQuad_apply] using hquad
  · have hHerm : (complexHomogQuadMatrix A b c).IsHermitian :=
      isHermitian_complexHomogQuadMatrix hA b c
    rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hHerm]
    intro v
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · have hv : v = Sum.elim (fun i ↦ v (Sum.inl i)) (fun _ : Unit ↦ v (Sum.inr ())) := by
        ext (i | ⟨⟩) <;> rfl
      rw [hv, sumElim_dotProduct_complexHomogQuadMatrix_mulVec]
      set x : n → ℂ := fun i ↦ v (Sum.inl i)
      set z : ℂ := v (Sum.inr ())
      by_cases hz : z = 0
      · simp only [hz, star_zero, zero_mul, Complex.zero_re, mul_zero, Complex.normSq_zero,
          add_zero]
        refine nonpos_of_forall_real_quad_nonneg
          (B := 2 * (star b ⬝ᵥ x).re) (C := c) fun t ↦ ?_
        have ht := hx ((t : ℂ) • x)
        rw [complexInhomogQuad_apply] at ht
        have hq : (star ((t : ℂ) • x) ⬝ᵥ A *ᵥ ((t : ℂ) • x)).re =
            (star x ⬝ᵥ A *ᵥ x).re * t ^ 2 := by
          have hstar : star ((t : ℂ) • x) = (t : ℂ) • star x := by
            ext i
            simp [Complex.conj_ofReal]
          rw [hstar, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          have hsq : (t : ℂ) * ((t : ℂ) * (star x ⬝ᵥ A *ᵥ x)) =
              (((t ^ 2 : ℝ) : ℂ)) * (star x ⬝ᵥ A *ᵥ x) := by
            push_cast; ring
          rw [hsq, Complex.re_ofReal_mul]
          ring
        have hl : (star b ⬝ᵥ ((t : ℂ) • x)).re = (star b ⬝ᵥ x).re * t := by
          rw [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]
        rw [hq, hl] at ht
        linarith
      · have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
        have hy := hx (z⁻¹ • x)
        rw [complexInhomogQuad_apply] at hy
        have hmul := mul_nonneg hns.le hy
        have hq : Complex.normSq z * (star (z⁻¹ • x) ⬝ᵥ A *ᵥ (z⁻¹ • x)).re =
            (star x ⬝ᵥ A *ᵥ x).re := by
          have hstar : star (z⁻¹ • x) = star z⁻¹ • star x := by
            ext i; simp
          rw [hstar, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          have hprod : (Complex.normSq z : ℂ) * (z⁻¹ * (star z⁻¹ * (star x ⬝ᵥ A *ᵥ x))) =
              star x ⬝ᵥ A *ᵥ x := by
            have hzz : (Complex.normSq z : ℂ) * (z⁻¹ * star z⁻¹) = 1 := by
              rw [← complex_star_mul_self z, star_inv₀]
              calc (star z * z) * (z⁻¹ * (star z)⁻¹)
                  = (star z * (star z)⁻¹) * (z * z⁻¹) := by ring
                _ = 1 * 1 := by
                    rw [mul_inv_cancel₀ (star_ne_zero.mpr hz), mul_inv_cancel₀ hz]
                _ = 1 := one_mul 1
            calc (Complex.normSq z : ℂ) * (z⁻¹ * (star z⁻¹ * (star x ⬝ᵥ A *ᵥ x)))
                = ((Complex.normSq z : ℂ) * (z⁻¹ * star z⁻¹)) * (star x ⬝ᵥ A *ᵥ x) := by ring
              _ = 1 * (star x ⬝ᵥ A *ᵥ x) := by rw [hzz]
              _ = star x ⬝ᵥ A *ᵥ x := one_mul _
          have hre := congrArg Complex.re hprod
          rw [Complex.re_ofReal_mul] at hre
          exact hre
        have hl : Complex.normSq z * (star b ⬝ᵥ (z⁻¹ • x)).re =
            (star z * (star b ⬝ᵥ x)).re := by
          rw [dotProduct_smul, smul_eq_mul]
          have hprod : (Complex.normSq z : ℂ) * (z⁻¹ * (star b ⬝ᵥ x)) =
              star z * (star b ⬝ᵥ x) := by
            have hzz : (Complex.normSq z : ℂ) * z⁻¹ = star z := by
              rw [← complex_star_mul_self z, mul_assoc, mul_inv_cancel₀ hz, mul_one]
            rw [← mul_assoc, hzz]
          have hre := congrArg Complex.re hprod
          rw [Complex.re_ofReal_mul] at hre
          exact hre
        have hid :
            Complex.normSq z * ((star (z⁻¹ • x) ⬝ᵥ A *ᵥ (z⁻¹ • x)).re +
              2 * (star b ⬝ᵥ (z⁻¹ • x)).re + c) =
              (star x ⬝ᵥ A *ᵥ x).re + 2 * (star z * (star b ⬝ᵥ x)).re +
                c * Complex.normSq z := by
          calc Complex.normSq z * ((star (z⁻¹ • x) ⬝ᵥ A *ᵥ (z⁻¹ • x)).re +
                  2 * (star b ⬝ᵥ (z⁻¹ • x)).re + c)
              = Complex.normSq z * (star (z⁻¹ • x) ⬝ᵥ A *ᵥ (z⁻¹ • x)).re +
                  2 * (Complex.normSq z * (star b ⬝ᵥ (z⁻¹ • x)).re) +
                  c * Complex.normSq z := by ring
            _ = (star x ⬝ᵥ A *ᵥ x).re + 2 * (star z * (star b ⬝ᵥ x)).re +
                  c * Complex.normSq z := by rw [hq, hl]
        rwa [hid] at hmul
    · have hconj :
          star (star v ⬝ᵥ complexHomogQuadMatrix A b c *ᵥ v) =
            star v ⬝ᵥ complexHomogQuadMatrix A b c *ᵥ v := by
        simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hij : star (complexHomogQuadMatrix A b c j i) = complexHomogQuadMatrix A b c i j :=
          hHerm.apply i j
        rw [hij]
        ring
      exact (Complex.conj_eq_iff_im.mp hconj).symm

/-- **Complex Hermitian $\mathcal{S}$-Procedure (Homogenized Block LMI Form)**: for Hermitian
matrices `A₁ A₂ : Matrix n n ℂ`, vectors `b₁ b₂ : n → ℂ`, and real scalars `c₁ c₂ : ℝ`
satisfying Slater strict feasibility `∃ x₀, complexInhomogQuad A₁ b₁ c₁ x₀ < 0`, the quadratic
implication `∀ x, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0` holds
if and only if there exists `lam ≥ 0` such that the `(n ⊕ Unit) × (n ⊕ Unit)` Hermitian block
LMI `((lam : ℂ) • complexHomogQuadMatrix A₁ b₁ c₁ - complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef`
holds. -/
theorem complexHermitian_sProcedure_lmi_iff {n : Type*} [Fintype n] {A₁ A₂ : Matrix n n ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) {b₁ b₂ : n → ℂ} {c₁ c₂ : ℝ}
    (hSlater : ∃ x₀ : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x₀ < 0) :
    (∀ x : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧
        ((lam : ℂ) • complexHomogQuadMatrix A₁ b₁ c₁ -
          complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef := by
  rw [complexHermitian_sProcedure_iff hA₁ hA₂ hSlater]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  rw [← complexHomogQuadMatrix_smul_real, ← complexHomogQuadMatrix_sub,
    complexHomogQuadMatrix_posSemidef_iff]
  have hHerm : ((lam : ℂ) • A₁ - A₂).IsHermitian := by
    ext i j
    have h1 : star (A₁ j i) = A₁ i j := hA₁.apply i j
    have h2 : star (A₂ j i) = A₂ i j := hA₂.apply i j
    simp only [conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      star_sub, star_mul]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, h1, h2, mul_comm]
  rw [and_iff_right hHerm]
  refine forall_congr' fun x ↦ ?_
  have hquad :
      complexInhomogQuad ((lam : ℂ) • A₁ - A₂) ((lam : ℂ) • b₁ - b₂) (lam * c₁ - c₂) x =
        lam * complexInhomogQuad A₁ b₁ c₁ x - complexInhomogQuad A₂ b₂ c₂ x := by
    simp only [complexInhomogQuad_apply, sub_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, star_sub, star_smul]
    rw [Complex.star_def, Complex.conj_ofReal]
    simp only [Complex.sub_re, Complex.re_ofReal_mul]
    ring
  rw [hquad, sub_nonneg]

end ComplexHermitianSProcedure

/-! ### Scalar Complex Disk $\mathcal{S}$-Procedure and Zero-Radius Sharpness -/

section ComplexDiskSProcedure

/-- Soundness of the $2 \times 2$ complex Hermitian LMI relaxation for quadratic constraints over a
closed complex disk `‖e‖ ≤ ε` (valid for all `0 ≤ ε`, including `ε = 0`). -/
theorem complexDisk_sProcedure_sound {α γ ε : ℝ} {β : ℂ} (hε : 0 ≤ ε)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hlmi : (hermTwoByTwo (lam - α) (-β) (-lam * ε ^ 2 - γ)).PosSemidef) :
    ∀ e : ℂ, ‖e‖ ≤ ε → α * Complex.normSq e + 2 * (star β * e).re + γ ≤ 0 := by
  intro e he
  have hquad := hlmi.dotProduct_mulVec_nonneg ![star e, 1]
  rw [dotProduct_hermTwoByTwo_mulVec, Complex.zero_le_real] at hquad
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.normSq_one, star_star, star_neg, mul_one, mul_neg, Complex.neg_re] at hquad
  have hns : Complex.normSq (star e) = Complex.normSq e := Complex.normSq_conj e
  rw [hns, mul_comm e (star β)] at hquad
  have hnorm : Complex.normSq e ≤ ε ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg e]) he
  have hmul : lam * (Complex.normSq e - ε ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hnorm)
  linarith

private lemma hermTwoByTwo_posSemidef_of_forall_quad_nonneg {A D : ℝ} {B : ℂ}
    (h : ∀ e : ℂ, 0 ≤ A * Complex.normSq e + 2 * (star B * e).re + D) :
    (hermTwoByTwo A B D).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right (isHermitian_hermTwoByTwo A B D)]
  simp only [dotProduct_hermTwoByTwo_mulVec, Complex.zero_le_real]
  intro x
  by_cases hx1 : x 1 = 0
  · have hA : 0 ≤ A := by
      refine nonpos_of_forall_real_quad_nonneg (B := 2 * B.re) (C := D) fun t ↦ ?_
      have ht := h (t : ℂ)
      have hre : (star B * (t : ℂ)).re = B.re * t := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, complex_star_re,
          complex_star_im]
        ring
      rw [Complex.normSq_ofReal, hre] at ht
      linarith
    rw [hx1]
    simp only [map_zero, mul_zero, Complex.zero_re, add_zero]
    exact mul_nonneg hA (Complex.normSq_nonneg (x 0))
  · have hns1 : 0 < Complex.normSq (x 1) := Complex.normSq_pos.mpr hx1
    let e : ℂ := star (x 0) / star (x 1)
    have he := h e
    have hmul : 0 ≤ Complex.normSq (x 1) * (A * Complex.normSq e + 2 * (star B * e).re + D) :=
      mul_nonneg (le_of_lt hns1) he
    have hns_e : Complex.normSq (x 1) * Complex.normSq e = Complex.normSq (x 0) := by
      have hns0 : Complex.normSq (star (x 0)) = Complex.normSq (x 0) := Complex.normSq_conj (x 0)
      have hns1' : Complex.normSq (star (x 1)) = Complex.normSq (x 1) := Complex.normSq_conj (x 1)
      simp only [e, Complex.normSq_div, hns0, hns1']
      field_simp [hns1.ne']
    have hcross : Complex.normSq (x 1) * (star B * e).re = (star (x 0) * star B * x 1).re := by
      have hx1_conj : star (x 1) ≠ 0 := star_ne_zero.mpr hx1
      have hceq : ((Complex.normSq (x 1) : ℂ) * (star B * e)) = star (x 0) * star B * x 1 := by
        calc ((Complex.normSq (x 1) : ℂ) * (star B * (star (x 0) / star (x 1))))
            = (star (x 1) * x 1) * (star B * (star (x 0) / star (x 1))) := by
                rw [← complex_star_mul_self (x 1)]
          _ = star (x 0) * star B * (x 1 * (star (x 1) / star (x 1))) := by ring
          _ = star (x 0) * star B * x 1 := by rw [div_self hx1_conj, mul_one]
      have hre := congrArg Complex.re hceq
      simpa using hre
    have hid :
        Complex.normSq (x 1) * (A * Complex.normSq e + 2 * (star B * e).re + D) =
          A * Complex.normSq (x 0) + 2 * (star (x 0) * star B * x 1).re +
            D * Complex.normSq (x 1) := by
      calc Complex.normSq (x 1) * (A * Complex.normSq e + 2 * (star B * e).re + D)
          = A * (Complex.normSq (x 1) * Complex.normSq e) +
              2 * (Complex.normSq (x 1) * (star B * e).re) + D * Complex.normSq (x 1) := by ring
        _ = A * Complex.normSq (x 0) + 2 * (star (x 0) * star B * x 1).re +
              D * Complex.normSq (x 1) := by rw [hns_e, hcross]
    rw [hid] at hmul
    exact hmul

/-- Exact equivalence between a quadratic inequality over a positive-radius complex disk
`‖e‖ ≤ ε` (`0 < ε`) and its $2 \times 2$ complex Hermitian LMI reformulation. -/
theorem complexDisk_sProcedure_iff {α γ ε : ℝ} {β : ℂ} (hε : 0 < ε) :
    (∀ e : ℂ, ‖e‖ ≤ ε → α * Complex.normSq e + 2 * (star β * e).re + γ ≤ 0) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ (hermTwoByTwo (lam - α) (-β) (-lam * ε ^ 2 - γ)).PosSemidef := by
  refine ⟨fun h ↦ ?_, fun ⟨lam, hlam, hlmi⟩ ↦
    complexDisk_sProcedure_sound (le_of_lt hε) hlam hlmi⟩
  let A₁ : Matrix Unit Unit ℂ := 1
  let A₂ : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (α : ℂ)
  let b₁ : Unit → ℂ := 0
  let b₂ : Unit → ℂ := fun _ ↦ β
  let c₁ : ℝ := -ε ^ 2
  let c₂ : ℝ := γ
  have hA₁ : A₁.IsHermitian := isHermitian_one
  have hA₂ : A₂.IsHermitian := by
    ext i j
    simp [A₂, conjTranspose_apply]
  have hquad₁ : ∀ x : Unit → ℂ, complexInhomogQuad A₁ b₁ c₁ x = Complex.normSq (x ()) - ε ^ 2 :=
    fun x ↦ by
      have hunit : x default = x () := rfl
      simp only [complexInhomogQuad_apply, A₁, b₁, c₁, one_mulVec, dotProduct,
        Fintype.sum_unique, Pi.star_apply, hunit, Pi.zero_apply, star_zero, zero_mul,
        Complex.zero_re, mul_zero, add_zero]
      rw [complex_star_mul_self (x ()), Complex.ofReal_re]
      ring
  have hquad₂ : ∀ x : Unit → ℂ,
      complexInhomogQuad A₂ b₂ c₂ x =
        α * Complex.normSq (x ()) + 2 * (star β * x ()).re + γ := fun x ↦ by
    have hunit : x default = x () := rfl
    simp only [complexInhomogQuad_apply, A₂, b₂, c₂, mulVec, dotProduct, Fintype.sum_unique,
      Pi.star_apply, hunit, Matrix.of_apply]
    have hmul : star (x ()) * ((α : ℂ) * x ()) = ((α * Complex.normSq (x ()) : ℝ) : ℂ) := by
      calc star (x ()) * ((α : ℂ) * x ())
          = (α : ℂ) * (star (x ()) * x ()) := by ring
        _ = (α : ℂ) * (Complex.normSq (x ()) : ℂ) := by rw [complex_star_mul_self (x ())]
        _ = ((α * Complex.normSq (x ()) : ℝ) : ℂ) := by push_cast; ring
    rw [hmul, Complex.ofReal_re]
  have hSlater : ∃ x₀ : Unit → ℂ, complexInhomogQuad A₁ b₁ c₁ x₀ < 0 := by
    refine ⟨0, ?_⟩
    rw [hquad₁]
    simp only [Pi.zero_apply, map_zero, zero_sub, neg_lt_zero]
    positivity
  have himp : ∀ x : Unit → ℂ, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 →
      complexInhomogQuad A₂ b₂ c₂ x ≤ 0 := fun x hx ↦ by
    rw [hquad₁] at hx
    rw [hquad₂]
    have hle : ‖x ()‖ ≤ ε := by
      have hsq : ‖x ()‖ ^ 2 ≤ ε ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        linarith
      by_contra! hgt
      have hlt : ε ^ 2 < ‖x ()‖ ^ 2 := by nlinarith [le_of_lt hε]
      linarith
    exact h (x ()) hle
  obtain ⟨lam, hlam, hmul⟩ := (complexHermitian_sProcedure_iff hA₁ hA₂ hSlater).mp himp
  refine ⟨lam, hlam, hermTwoByTwo_posSemidef_of_forall_quad_nonneg fun e ↦ ?_⟩
  have hmul_e := hmul (fun _ ↦ e)
  rw [hquad₁, hquad₂] at hmul_e
  simp only [star_neg, neg_mul, Complex.neg_re]
  linarith

/-- Necessity of positive radius `0 < ε` in `complexDisk_sProcedure_iff`: when `ε = 0`, the disk
collapses to `{0}` where Slater strict feasibility fails, so a quadratic inequality can hold on
`‖e‖ ≤ 0` while no nonnegative multiplier `lam` makes the $2 \times 2$ LMI positive
semidefinite. -/
theorem complexDisk_sProcedure_zeroRadius_counterexample :
    ∃ (α γ : ℝ) (β : ℂ),
      (∀ e : ℂ, ‖e‖ ≤ (0 : ℝ) → α * Complex.normSq e + 2 * (star β * e).re + γ ≤ 0) ∧
      ¬ ∃ lam : ℝ, 0 ≤ lam ∧
        (hermTwoByTwo (lam - α) (-β) (-lam * (0 : ℝ) ^ 2 - γ)).PosSemidef := by
  refine ⟨0, 0, 1, fun e he ↦ ?_, ?_⟩
  · have he0 : e = 0 := norm_le_zero_iff.mp he
    simp [he0]
  · rintro ⟨lam, -, hlmi⟩
    have hbd := (hermTwoByTwo_posSemidef_iff (lam - 0) (-(1 : ℂ)) (-lam * (0 : ℝ) ^ 2 - 0)).mp
      hlmi |>.2.2
    simp only [Complex.normSq_neg, Complex.normSq_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero] at hbd
    linarith

/-- Nontrivial positive-radius witness for `complexDisk_sProcedure_iff`: on the unit complex disk
`‖e‖ ≤ 1`, the quadratic inequality `|e|² + 2 Re(e) - 3 ≤ 0` holds and admits a nonnegative
multiplier certifying the corresponding $2 \times 2$ Hermitian LMI. -/
theorem exists_complexDisk_sProcedure_witness :
    ∃ (α γ ε : ℝ) (β : ℂ), 0 < ε ∧
      (∀ e : ℂ, ‖e‖ ≤ ε → α * Complex.normSq e + 2 * (star β * e).re + γ ≤ 0) ∧
      ∃ lam : ℝ, 0 ≤ lam ∧ (hermTwoByTwo (lam - α) (-β) (-lam * ε ^ 2 - γ)).PosSemidef := by
  refine ⟨1, -3, 1, 1, zero_lt_one, fun e he ↦ ?_, ?_⟩
  · have hns : Complex.normSq (e + 1) = Complex.normSq e + 2 * e.re + 1 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, add_zero]
      ring
    have hnorm : Complex.normSq (e + 1) ≤ 4 := by
      rw [Complex.normSq_eq_norm_sq]
      have htri : ‖e + 1‖ ≤ 2 := by
        calc ‖e + 1‖ ≤ ‖e‖ + ‖(1 : ℂ)‖ := norm_add_le e 1
          _ ≤ 1 + 1 := by simp [he]
          _ = 2 := by norm_num
      nlinarith [norm_nonneg (e + 1)]
    simp only [one_mul, star_one]
    linarith
  · refine ⟨2, by norm_num, (hermTwoByTwo_posSemidef_iff _ _ _).mpr ?_⟩
    norm_num

end ComplexDiskSProcedure

end Papers.arxiv_2101_01302
