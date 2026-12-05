module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Domenici, Cinzia Bernardeschi, "A
   Logic Theory Pattern for Linearized Control Systems", arXiv:2108.02964 (v1),
   https://arxiv.org/abs/2108.02964, DOI: https://doi.org/10.4204/EPTCS.338.7. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DampedOscillation
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2108_02964.Defs

/-!
# Planar Linearization, Eigenvalues, and Equilibrium Stability (`arXiv:2108.02964v1`)

General planar Jacobian trace, determinant, characteristic polynomial, discriminant, and eigenvalue
theory, 1-based and `below(2)` row-major index analysis, and nonlinear autonomous ODE stability and
saddle instability on `EuclideanSpace ℝ (Fin 2)` from Domenici and Bernardeschi, *A Logic Theory
Pattern for Linearized Control Systems* (`arXiv:2108.02964v1`, Section 4.3 ``, Section
4.4 ``, and Section 5 ``).

## Main declarations

* **Planar trace, determinant, characteristic polynomial, and Vieta identities**:
  `trace_fin2_eq`, `det_fin2_eq`, `charpoly_eval_eq_charPolyEval`,
  `charPolyEval_eq_zero_iff_isPlanarCharRoot`, `eigenval1_add_eigenval2`,
  `eigenval1_mul_eigenval2`, `charPolyEval_eq_mul_sub_eigenvals`, `charPolyEval_eigenval1`,
  `charPolyEval_eigenval2`, `charPolyEval_eq_zero_iff`, `charpoly_eval_eq_zero_iff`,
  `charpoly_eq_mul_X_sub_eigenvals`.
* **Discriminant trichotomy and Hurwitz / saddle eigenvalue criteria**:
  `charDiscr_eq_dampedDiscriminant`, `eigenval1_eq_dampedRoot2_of_nonneg`,
  `eigenval2_eq_dampedRoot1_of_nonneg`, `eigenval1_eq_dampedComplexRootMinus_of_neg`,
  `eigenval2_eq_dampedComplexRootPlus_of_neg`, `eigenvals_of_charDiscr_pos`,
  `eigenvals_of_charDiscr_eq_zero`, `eigenvals_of_charDiscr_neg`, `eigenval1_eq_eigenval2_iff`,
  `eigenvals_re_neg_iff_trace_neg_and_det_pos`,
  `eigenval1_re_neg_and_eigenval2_re_pos_of_det_neg`.
* **Row-major index formula analysis (Section 4.3, Erratum 1)**:
  `rowMajorIdx_values`, `pvsRowMajorIdx_values`, `pvsRowMajorIdx_below_two_values`,
  `pvsRowMajorIdx_sub_rowMajorIdx`, `pvsRowMajorIdx_skips_three`,
  `pvsRowMajorIdx_two_two_notMem_one_to_four`.
* **Nonlinear equilibrium stability and saddle instability on `EuclideanSpace ℝ (Fin 2)`**:
  `isLocallyAsymptoticallyStable_euclideanFin2_of_hasFDerivAt_conj_hurwitz`,
  `isLocallyAsymptoticallyStable_euclideanFin2_of_hasFDerivAt_hurwitz`,
  `isLyapunovStable_euclideanFin2_of_hasFDerivAt_hurwitz`,
  `isLocallyAsymptoticallyStable_euclideanFin2_of_hasFDerivAt_eigenvals_re_neg`,
  `not_isLyapunovStable_euclideanFin2_of_contDiffAt_conj_det_neg`,
  `not_isLyapunovStable_euclideanFin2_of_contDiffAt_det_neg`,
  `not_isLocallyAsymptoticallyStable_euclideanFin2_of_contDiffAt_det_neg`.

## Source correspondence

- `f-ide2021pp.tex`:
  - Section 4.3 (``, lines 350–392): `JP1`, `trJP1`, `detJP1`, `charpolJP1`,
    `discrJP1`, `lam1`, `lam2`, and the row-major `COND` table index `idx = 3*(i - 1) + j`.
  - Section 4.4 (``, lines 394–413): discriminant non-oscillation regime (`discr > 0`),
    oscillating regime (`discr < 0`), and equilibrium stability/instability.
  - Section 5 (``, lines 453–479): general linearization and analysis procedure for
    autonomous control systems.

## Formalization Notes

See `README.md#formalization-notes` (Item 1) for the 1-based row-major index stride analysis in
Section 3 below (`pvsRowMajorIdx` vs. `rowMajorIdx`).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_02964

open Filter Matrix Metric Polynomial Set Topology

/-! ### 1. Planar `2 × 2` Trace, Determinant, Characteristic Polynomial, and Eigenvalues -/

/-- Explicit entry formula for the trace of a `2 × 2` real matrix `J` (matching
`trJP1: real = JP1(1, 1) + JP1(2, 2)` in Section 4.3, ``, line 364). -/
theorem trace_fin2_eq (J : Matrix (Fin 2) (Fin 2) ℝ) : J.trace = J 0 0 + J 1 1 :=
  Matrix.trace_fin_two J

/-- Explicit entry formula for the determinant of a `2 × 2` real matrix `J` (matching
`detJP1: real = JP1(1, 1)*JP1(2, 2) - JP1(1, 2)*JP1(2, 1)` in Section 4.3, ``,
line 366). -/
theorem det_fin2_eq (J : Matrix (Fin 2) (Fin 2) ℝ) :
    J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 :=
  Matrix.det_fin_two J

/-- Evaluating Mathlib's characteristic polynomial `(J.map Complex.ofReal).charpoly` at `lam : ℂ`
agrees with `charPolyEval J lam = lam * lam - J.trace * lam + J.det` (Section 4.3, ``,
lines 373–374). -/
theorem charpoly_eval_eq_charPolyEval (J : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ) :
    ((J.map Complex.ofReal).charpoly).eval lam = charPolyEval J lam := by
  rw [Matrix.charpoly_fin_two, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_X,
    eval_C, Matrix.trace_fin_two, Matrix.det_fin_two, charPolyEval_def, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  simp only [Matrix.map_apply, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, sq]

/-- A complex number `lam` is a root of `charPolyEval J` iff it satisfies
`ODE.IsPlanarCharRoot (J 0 0) (J 0 1) (J 1 0) (J 1 1) lam`. -/
theorem charPolyEval_eq_zero_iff_isPlanarCharRoot (J : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ) :
    charPolyEval J lam = 0 ↔ ODE.IsPlanarCharRoot (J 0 0) (J 0 1) (J 1 0) (J 1 1) lam := by
  rw [← charpoly_eval_eq_charPolyEval, ODE.isPlanarCharRoot_iff_charpoly]

/-- Vieta sum identity `eigenval1 J + eigenval2 J = J.trace` for every `2 × 2` real matrix `J`
(Section 4.3, ``, lines 380–387). -/
theorem eigenval1_add_eigenval2 (J : Matrix (Fin 2) (Fin 2) ℝ) :
    eigenval1 J + eigenval2 J = (J.trace : ℂ) := by
  by_cases h : 0 ≤ charDiscr J
  · rw [eigenval1_of_nonneg h, eigenval2_of_nonneg h]; push_cast; ring
  · have hneg : charDiscr J < 0 := not_le.mp h
    rw [eigenval1_of_neg hneg, eigenval2_of_neg hneg]; ring

/-- Vieta product identity `eigenval1 J * eigenval2 J = J.det` for every `2 × 2` real matrix `J`
(Section 4.3, ``, lines 380–387). -/
theorem eigenval1_mul_eigenval2 (J : Matrix (Fin 2) (Fin 2) ℝ) :
    eigenval1 J * eigenval2 J = (J.det : ℂ) := by
  by_cases h : 0 ≤ charDiscr J
  · rw [eigenval1_of_nonneg h, eigenval2_of_nonneg h]
    have hsq : Real.sqrt (charDiscr J) ^ 2 = J.trace ^ 2 - 4 * J.det := by
      rw [Real.sq_sqrt h, charDiscr_def]
    have hreal :
        (J.trace - Real.sqrt (charDiscr J)) / 2 * ((J.trace + Real.sqrt (charDiscr J)) / 2) =
          J.det := by linear_combination -(1 / 4 : ℝ) * hsq
    exact_mod_cast hreal
  · have hneg : charDiscr J < 0 := not_le.mp h
    rw [eigenval1_of_neg hneg, eigenval2_of_neg hneg]
    have hsq : Real.sqrt (-charDiscr J) ^ 2 = 4 * J.det - J.trace ^ 2 := by
      rw [Real.sq_sqrt (neg_nonneg.mpr hneg.le), charDiscr_def]; ring
    have hcsq : ((Real.sqrt (-charDiscr J) : ℂ)) ^ 2 = (4 * J.det - J.trace ^ 2 : ℂ) := by
      exact_mod_cast hsq
    calc
      ((J.trace : ℂ) / 2 - Complex.I * (Real.sqrt (-charDiscr J) : ℂ) / 2) *
          ((J.trace : ℂ) / 2 + Complex.I * (Real.sqrt (-charDiscr J) : ℂ) / 2)
        = ((J.trace : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sqrt (-charDiscr J) : ℂ) ^ 2) / 4 := by ring
      _ = (J.det : ℂ) := by rw [Complex.I_sq, hcsq]; ring

/-- Linear factorization `charPolyEval J lam = (lam - eigenval1 J) * (lam - eigenval2 J)`. -/
theorem charPolyEval_eq_mul_sub_eigenvals (J : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ) :
    charPolyEval J lam = (lam - eigenval1 J) * (lam - eigenval2 J) := by
  rw [charPolyEval_def, ← eigenval1_add_eigenval2 J, ← eigenval1_mul_eigenval2 J]; ring

/-- The first eigenvalue `eigenval1 J` is a root of `charPolyEval J`. -/
@[grind =]
theorem charPolyEval_eigenval1 (J : Matrix (Fin 2) (Fin 2) ℝ) :
    charPolyEval J (eigenval1 J) = 0 := by
  rw [charPolyEval_eq_mul_sub_eigenvals, sub_self, zero_mul]

/-- The second eigenvalue `eigenval2 J` is a root of `charPolyEval J`. -/
@[grind =]
theorem charPolyEval_eigenval2 (J : Matrix (Fin 2) (Fin 2) ℝ) :
    charPolyEval J (eigenval2 J) = 0 := by
  rw [charPolyEval_eq_mul_sub_eigenvals, sub_self, mul_zero]

/-- Complete characterization of the roots of `charPolyEval J`. -/
theorem charPolyEval_eq_zero_iff (J : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ) :
    charPolyEval J lam = 0 ↔ lam = eigenval1 J ∨ lam = eigenval2 J := by
  rw [charPolyEval_eq_mul_sub_eigenvals, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Complete characterization of the complex roots of `(J.map Complex.ofReal).charpoly`. -/
theorem charpoly_eval_eq_zero_iff (J : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ) :
    ((J.map Complex.ofReal).charpoly).eval lam = 0 ↔ lam = eigenval1 J ∨ lam = eigenval2 J := by
  rw [charpoly_eval_eq_charPolyEval, charPolyEval_eq_zero_iff]

/-- Factorization of `(J.map Complex.ofReal).charpoly` in `ℂ[X]` into linear factors
`(X - C (eigenval1 J)) * (X - C (eigenval2 J))`. -/
theorem charpoly_eq_mul_X_sub_eigenvals (J : Matrix (Fin 2) (Fin 2) ℝ) :
    (J.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (eigenval1 J)) *
        (Polynomial.X - Polynomial.C (eigenval2 J)) := by
  have htr : (J.map Complex.ofReal).trace = eigenval1 J + eigenval2 J := by
    rw [eigenval1_add_eigenval2 J, Matrix.trace_fin_two (J.map Complex.ofReal),
      Matrix.trace_fin_two J]; simp
  have hdet : (J.map Complex.ofReal).det = eigenval1 J * eigenval2 J := by
    rw [eigenval1_mul_eigenval2 J, Matrix.det_fin_two (J.map Complex.ofReal),
      Matrix.det_fin_two J]; simp
  rw [Matrix.charpoly_fin_two, htr, hdet]; simp only [map_add, map_mul]; ring

/-! ### 2. Discriminant Regime Trichotomy and Hurwitz / Saddle Eigenvalue Criteria -/

/-- The planar characteristic discriminant `charDiscr J = J.trace ^ 2 - 4 * J.det` coincides with
`ODE.dampedDiscriminant (-J.trace) J.det`. -/
theorem charDiscr_eq_dampedDiscriminant (J : Matrix (Fin 2) (Fin 2) ℝ) :
    charDiscr J = ODE.dampedDiscriminant (-J.trace) J.det := by
  simp

/-- When `0 ≤ charDiscr J`, `eigenval1 J` agrees with `ODE.dampedRoot2 (-J.trace) J.det`. -/
theorem eigenval1_eq_dampedRoot2_of_nonneg {J : Matrix (Fin 2) (Fin 2) ℝ}
    (h : 0 ≤ charDiscr J) : eigenval1 J = (ODE.dampedRoot2 (-J.trace) J.det : ℂ) := by
  rw [eigenval1_of_nonneg h, ODE.dampedRoot2_apply, charDiscr_def]; congr 1; ring_nf

/-- When `0 ≤ charDiscr J`, `eigenval2 J` agrees with `ODE.dampedRoot1 (-J.trace) J.det`. -/
theorem eigenval2_eq_dampedRoot1_of_nonneg {J : Matrix (Fin 2) (Fin 2) ℝ}
    (h : 0 ≤ charDiscr J) : eigenval2 J = (ODE.dampedRoot1 (-J.trace) J.det : ℂ) := by
  rw [eigenval2_of_nonneg h, ODE.dampedRoot1_apply, charDiscr_def]; congr 1; ring_nf

/-- When `charDiscr J < 0`, `eigenval1 J` agrees with
`ODE.dampedComplexRootMinus (-J.trace) J.det`. -/
theorem eigenval1_eq_dampedComplexRootMinus_of_neg {J : Matrix (Fin 2) (Fin 2) ℝ}
    (h : charDiscr J < 0) : eigenval1 J = ODE.dampedComplexRootMinus (-J.trace) J.det := by
  rw [eigenval1_of_neg h]
  apply Complex.ext <;> simp [ODE.dampedComplexRootMinus_re, ODE.dampedComplexRootMinus_im]

/-- When `charDiscr J < 0`, `eigenval2 J` agrees with
`ODE.dampedComplexRootPlus (-J.trace) J.det`. -/
theorem eigenval2_eq_dampedComplexRootPlus_of_neg {J : Matrix (Fin 2) (Fin 2) ℝ}
    (h : charDiscr J < 0) : eigenval2 J = ODE.dampedComplexRootPlus (-J.trace) J.det := by
  rw [eigenval2_of_neg h]
  apply Complex.ext <;> simp [ODE.dampedComplexRootPlus_re, ODE.dampedComplexRootPlus_im]

/-- Real part of `eigenval1 J` when `0 ≤ charDiscr J`. -/
theorem eigenval1_re_of_nonneg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : 0 ≤ charDiscr J) :
    (eigenval1 J).re = (J.trace - Real.sqrt (charDiscr J)) / 2 := by
  rw [eigenval1_of_nonneg h, Complex.ofReal_re]

/-- Real part of `eigenval2 J` when `0 ≤ charDiscr J`. -/
theorem eigenval2_re_of_nonneg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : 0 ≤ charDiscr J) :
    (eigenval2 J).re = (J.trace + Real.sqrt (charDiscr J)) / 2 := by
  rw [eigenval2_of_nonneg h, Complex.ofReal_re]

/-- Imaginary part of `eigenval1 J` vanishes when `0 ≤ charDiscr J`. -/
theorem eigenval1_im_of_nonneg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : 0 ≤ charDiscr J) :
    (eigenval1 J).im = 0 := by rw [eigenval1_of_nonneg h, Complex.ofReal_im]

/-- Imaginary part of `eigenval2 J` vanishes when `0 ≤ charDiscr J`. -/
theorem eigenval2_im_of_nonneg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : 0 ≤ charDiscr J) :
    (eigenval2 J).im = 0 := by rw [eigenval2_of_nonneg h, Complex.ofReal_im]

/-- Strict ordering `(eigenval1 J).re < (eigenval2 J).re` when `0 < charDiscr J`. -/
theorem eigenval1_re_lt_eigenval2_re_of_pos {J : Matrix (Fin 2) (Fin 2) ℝ}
    (h : 0 < charDiscr J) : (eigenval1 J).re < (eigenval2 J).re := by
  rw [eigenval1_re_of_nonneg h.le, eigenval2_re_of_nonneg h.le]; linarith [Real.sqrt_pos.mpr h]

/-- The eigenvalues `eigenval1 J` and `eigenval2 J` are distinct when `0 < charDiscr J`. -/
theorem eigenval1_ne_eigenval2_of_pos {J : Matrix (Fin 2) (Fin 2) ℝ} (h : 0 < charDiscr J) :
    eigenval1 J ≠ eigenval2 J :=
  fun heq ↦ (eigenval1_re_lt_eigenval2_re_of_pos h).ne (congrArg Complex.re heq)

/-- **Positive discriminant regime (`0 < charDiscr J`, non-oscillating / distinct real roots)**
(Section 4.3 lines 380–387 and Section 4.4 lines 399–406). -/
theorem eigenvals_of_charDiscr_pos {J : Matrix (Fin 2) (Fin 2) ℝ} (h : 0 < charDiscr J) :
    (eigenval1 J).im = 0 ∧ (eigenval2 J).im = 0 ∧
      (eigenval1 J).re = (J.trace - Real.sqrt (charDiscr J)) / 2 ∧
      (eigenval2 J).re = (J.trace + Real.sqrt (charDiscr J)) / 2 ∧
      (eigenval1 J).re < (eigenval2 J).re ∧ eigenval1 J ≠ eigenval2 J :=
  ⟨eigenval1_im_of_nonneg h.le, eigenval2_im_of_nonneg h.le,
   eigenval1_re_of_nonneg h.le, eigenval2_re_of_nonneg h.le,
   eigenval1_re_lt_eigenval2_re_of_pos h, eigenval1_ne_eigenval2_of_pos h⟩

/-- When `charDiscr J = 0`, `eigenval1 J = J.trace / 2`. -/
theorem eigenval1_of_charDiscr_eq_zero {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J = 0) :
    eigenval1 J = (J.trace : ℂ) / 2 := by
  rw [eigenval1_of_nonneg (le_of_eq h.symm), h, Real.sqrt_zero, sub_zero]; push_cast; ring

/-- When `charDiscr J = 0`, `eigenval2 J = J.trace / 2`. -/
theorem eigenval2_of_charDiscr_eq_zero {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J = 0) :
    eigenval2 J = (J.trace : ℂ) / 2 := by
  rw [eigenval2_of_nonneg (le_of_eq h.symm), h, Real.sqrt_zero, add_zero]; push_cast; ring

/-- **Zero discriminant regime (`charDiscr J = 0`, repeated real root)**: both `eigenval1 J` and
`eigenval2 J` equal `J.trace / 2`. -/
theorem eigenvals_of_charDiscr_eq_zero {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J = 0) :
    eigenval1 J = (J.trace : ℂ) / 2 ∧ eigenval2 J = (J.trace : ℂ) / 2 ∧
      eigenval1 J = eigenval2 J :=
  have h1 := eigenval1_of_charDiscr_eq_zero h
  have h2 := eigenval2_of_charDiscr_eq_zero h
  ⟨h1, h2, h1.trans h2.symm⟩

/-- Real part of `eigenval1 J` when `charDiscr J < 0`. -/
theorem eigenval1_re_of_neg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J < 0) :
    (eigenval1 J).re = J.trace / 2 := by
  rw [eigenval1_eq_dampedComplexRootMinus_of_neg h, ODE.dampedComplexRootMinus_re, neg_neg]

/-- Real part of `eigenval2 J` when `charDiscr J < 0`. -/
theorem eigenval2_re_of_neg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J < 0) :
    (eigenval2 J).re = J.trace / 2 := by
  rw [eigenval2_eq_dampedComplexRootPlus_of_neg h, ODE.dampedComplexRootPlus_re, neg_neg]

/-- Imaginary part of `eigenval1 J` when `charDiscr J < 0`. -/
theorem eigenval1_im_of_neg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J < 0) :
    (eigenval1 J).im = -Real.sqrt (-charDiscr J) / 2 := by
  rw [eigenval1_of_neg h]; simp [neg_div]

/-- Imaginary part of `eigenval2 J` when `charDiscr J < 0`. -/
theorem eigenval2_im_of_neg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J < 0) :
    (eigenval2 J).im = Real.sqrt (-charDiscr J) / 2 := by
  rw [eigenval2_of_neg h]; simp

/-- Strictly negative imaginary part of `eigenval1 J` when `charDiscr J < 0`. -/
theorem eigenval1_im_neg_of_neg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J < 0) :
    (eigenval1 J).im < 0 := by
  rw [eigenval1_im_of_neg h]; linarith [Real.sqrt_pos.mpr (neg_pos.mpr h)]

/-- Strictly positive imaginary part of `eigenval2 J` when `charDiscr J < 0`. -/
theorem eigenval2_im_pos_of_neg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J < 0) :
    0 < (eigenval2 J).im := by
  rw [eigenval2_im_of_neg h]; linarith [Real.sqrt_pos.mpr (neg_pos.mpr h)]

/-- Complex conjugation maps `eigenval1 J` to `eigenval2 J` when `charDiscr J < 0`. -/
theorem conj_eigenval1_of_neg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J < 0) :
    starRingEnd ℂ (eigenval1 J) = eigenval2 J := by
  apply Complex.ext <;>
    simp [eigenval1_re_of_neg h, eigenval2_re_of_neg h, eigenval1_im_of_neg h,
      eigenval2_im_of_neg h, neg_div]

/-- The complex-conjugate eigenvalues `eigenval1 J` and `eigenval2 J` are distinct when
`charDiscr J < 0`. -/
theorem eigenval1_ne_eigenval2_of_neg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J < 0) :
    eigenval1 J ≠ eigenval2 J := by
  intro heq
  have him := congrArg Complex.im heq
  linarith [eigenval1_im_neg_of_neg h, eigenval2_im_pos_of_neg h]

/-- **Negative discriminant regime (`charDiscr J < 0`, complex-conjugate oscillating roots)**
(Section 4.3 lines 380–387). -/
theorem eigenvals_of_charDiscr_neg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J < 0) :
    (eigenval1 J).re = J.trace / 2 ∧ (eigenval2 J).re = J.trace / 2 ∧
      (eigenval1 J).im = -Real.sqrt (-charDiscr J) / 2 ∧
      (eigenval2 J).im = Real.sqrt (-charDiscr J) / 2 ∧
      (eigenval1 J).im < 0 ∧ 0 < (eigenval2 J).im ∧
      starRingEnd ℂ (eigenval1 J) = eigenval2 J ∧ eigenval1 J ≠ eigenval2 J :=
  ⟨eigenval1_re_of_neg h, eigenval2_re_of_neg h,
   eigenval1_im_of_neg h, eigenval2_im_of_neg h,
   eigenval1_im_neg_of_neg h, eigenval2_im_pos_of_neg h,
   conj_eigenval1_of_neg h, eigenval1_ne_eigenval2_of_neg h⟩

/-- The two eigenvalues `eigenval1 J` and `eigenval2 J` coincide iff `charDiscr J = 0`. -/
theorem eigenval1_eq_eigenval2_iff (J : Matrix (Fin 2) (Fin 2) ℝ) :
    eigenval1 J = eigenval2 J ↔ charDiscr J = 0 := by
  rcases lt_trichotomy (charDiscr J) 0 with hneg | hzero | hpos
  · exact ⟨fun h ↦ (eigenval1_ne_eigenval2_of_neg hneg h).elim, fun h ↦ (hneg.ne h).elim⟩
  · exact ⟨fun _ ↦ hzero, fun h ↦ (eigenvals_of_charDiscr_eq_zero h).2.2⟩
  · exact ⟨fun h ↦ (eigenval1_ne_eigenval2_of_pos hpos h).elim, fun h ↦ (hpos.ne' h).elim⟩

/-- **Planar Hurwitz eigenvalue sign criterion**: both `eigenval1 J` and `eigenval2 J` have
strictly negative real parts if and only if `J.trace < 0` and `0 < J.det`. -/
theorem eigenvals_re_neg_iff_trace_neg_and_det_pos (J : Matrix (Fin 2) (Fin 2) ℝ) :
    ((eigenval1 J).re < 0 ∧ (eigenval2 J).re < 0) ↔ (J.trace < 0 ∧ 0 < J.det) := by
  rw [← ODE.forall_re_neg_of_charpoly_finTwo_iff J]
  constructor
  · rintro ⟨h1, h2⟩ μ hμ
    rcases (charpoly_eval_eq_zero_iff J μ).mp hμ with rfl | rfl
    · exact h1
    · exact h2
  · intro h
    exact ⟨h (eigenval1 J) ((charpoly_eval_eq_zero_iff J _).mpr (Or.inl rfl)),
           h (eigenval2 J) ((charpoly_eval_eq_zero_iff J _).mpr (Or.inr rfl))⟩

/-- **Planar saddle spectrum criterion**: when `J.det < 0`, the discriminant `charDiscr J` is
strictly positive, and `J` has two real eigenvalues of opposite signs:
`(eigenval1 J).re < 0 < (eigenval2 J).re`. -/
theorem eigenval1_re_neg_and_eigenval2_re_pos_of_det_neg {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : J.det < 0) :
    0 < charDiscr J ∧ (eigenval1 J).im = 0 ∧ (eigenval2 J).im = 0 ∧
      (eigenval1 J).re < 0 ∧ 0 < (eigenval2 J).re := by
  have hdisc : 0 < charDiscr J := by rw [charDiscr_def]; nlinarith [sq_nonneg J.trace]
  have habs : |J.trace| < Real.sqrt (charDiscr J) := by
    rw [← Real.sqrt_sq_eq_abs, charDiscr_def]
    exact Real.sqrt_lt_sqrt (sq_nonneg J.trace) (by linarith)
  have h1 : (eigenval1 J).re < 0 := by
    rw [eigenval1_re_of_nonneg hdisc.le]; linarith [le_abs_self J.trace]
  have h2 : 0 < (eigenval2 J).re := by
    rw [eigenval2_re_of_nonneg hdisc.le]; linarith [neg_le_abs J.trace]
  exact ⟨hdisc, eigenval1_im_of_nonneg hdisc.le, eigenval2_im_of_nonneg hdisc.le, h1, h2⟩

/-! ### 3. Row-Major Index Formula Analysis (``, lines 358–362, Erratum 1) -/

/-- The standard `2 × 2` 1-based row-major index formula `rowMajorIdx i j = 2 * (i - 1) + j`
maps `(1, 1), (1, 2), (2, 1), (2, 2)` bijectively onto `1, 2, 3, 4`. -/
theorem rowMajorIdx_values :
    rowMajorIdx 1 1 = 1 ∧ rowMajorIdx 1 2 = 2 ∧
      rowMajorIdx 2 1 = 3 ∧ rowMajorIdx 2 2 = 4 := by
  simp

/-- The PVS index expression `pvsRowMajorIdx i j = 3 * (i - 1) + j` printed in the definition of
`JP1` (Section 4.3, ``, line 359) maps 1-based `(1, 1), (1, 2), (2, 1), (2, 2)` to
`1, 2, 4, 5`. -/
theorem pvsRowMajorIdx_values :
    pvsRowMajorIdx 1 1 = 1 ∧ pvsRowMajorIdx 1 2 = 2 ∧
      pvsRowMajorIdx 2 1 = 4 ∧ pvsRowMajorIdx 2 2 = 5 := by
  simp

/-- On 0-based `below(2)` indices `(i, j) ∈ {0, 1} × {0, 1}` (line 358), `pvsRowMajorIdx` takes
values `-3, -2, 0, 1`, missing all three branches `2, 3, 4` of the `COND` table. -/
theorem pvsRowMajorIdx_below_two_values :
    pvsRowMajorIdx 0 0 = -3 ∧ pvsRowMajorIdx 0 1 = -2 ∧
      pvsRowMajorIdx 1 0 = 0 ∧ pvsRowMajorIdx 1 1 = 1 := by
  simp

/-- Exact difference between the printed stride-3 index `pvsRowMajorIdx` and the standard `2 × 2`
row-major index `rowMajorIdx`: `pvsRowMajorIdx i j - rowMajorIdx i j = i - 1`. -/
theorem pvsRowMajorIdx_sub_rowMajorIdx (i j : ℤ) :
    pvsRowMajorIdx i j - rowMajorIdx i j = i - 1 := by
  simp only [pvsRowMajorIdx_def, rowMajorIdx_def]; ring

/-- For 1-based row and column indices `i, j ∈ {1, 2}`, `pvsRowMajorIdx i j = 3 * (i - 1) + j`
never takes the value `3` (leaving the `idx = 3 -> df2_dx(P1)` branch in Section 4.3, line 361
unreachable under 1-based indexing). -/
theorem pvsRowMajorIdx_skips_three :
    ∀ i ∈ ({1, 2} : Set ℤ), ∀ j ∈ ({1, 2} : Set ℤ), pvsRowMajorIdx i j ≠ 3 := by
  rintro i (rfl | rfl) j (rfl | rfl) <;> simp

/-- At `(i, j) = (2, 2)`, `pvsRowMajorIdx 2 2 = 5` falls outside the four `COND` branches
`{1, 2, 3, 4}` in Section 4.3 (lines 359–362). -/
theorem pvsRowMajorIdx_two_two_notMem_one_to_four :
    pvsRowMajorIdx 2 2 ∉ ({1, 2, 3, 4} : Set ℤ) := by
  simp

/-! ### 4. Nonlinear Equilibrium Stability and Saddle Instability on `EuclideanSpace ℝ (Fin 2)` -/

/-- Private helper transferring a Fréchet derivative on `EuclideanSpace ℝ (Fin 2)` to the
conjugated vector field on `Fin 2 → ℝ`. -/
private lemma hasFDerivAt_conj_euclideanFin2
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hF' : HasFDerivAt F (planarMatrixCLM J) p₀) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦
      (EuclideanSpace.equiv (Fin 2) ℝ) (F ((EuclideanSpace.equiv (Fin 2) ℝ).symm x)))
      J.mulVecLin.toContinuousLinearMap ((EuclideanSpace.equiv (Fin 2) ℝ) p₀) := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  have hF'' : HasFDerivAt F (e.symm.toContinuousLinearMap.comp
      (J.mulVecLin.toContinuousLinearMap.comp e.toContinuousLinearMap)) (e.symm (e p₀)) := by
    rw [planarMatrixCLM_def, matrixCLM_def] at hF'
    simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hF'
  have hcomp := e.hasFDerivAt.comp (e p₀) (hF''.comp (e p₀) e.symm.hasFDerivAt)
  have hclm : J.mulVecLin.toContinuousLinearMap = e.toContinuousLinearMap.comp
      ((e.symm.toContinuousLinearMap.comp
        (J.mulVecLin.toContinuousLinearMap.comp e.toContinuousLinearMap)).comp
          e.symm.toContinuousLinearMap) := by ext x i; simp [e]; rfl
  rw [hclm]; exact hcomp

/-- **Planar Indirect Lyapunov Theorem on `EuclideanSpace ℝ (Fin 2)` (conjugated-derivative form)**:
if `p₀` is an equilibrium point of `F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` whose
coordinate representation on `Fin 2 → ℝ` has Fréchet derivative `J.mulVecLin.toContinuousLinearMap`
with `J.trace < 0` and `0 < J.det`, then `p₀` is locally asymptotically stable for `F`. -/
theorem isLocallyAsymptoticallyStable_euclideanFin2_of_hasFDerivAt_conj_hurwitz
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} (hF0 : IsEquilibriumPoint F p₀)
    (hF' : HasFDerivAt (fun x : Fin 2 → ℝ ↦
      (EuclideanSpace.equiv (Fin 2) ℝ) (F ((EuclideanSpace.equiv (Fin 2) ℝ).symm x)))
      J.mulVecLin.toContinuousLinearMap ((EuclideanSpace.equiv (Fin 2) ℝ) p₀))
    (htr : J.trace < 0) (hdet : 0 < J.det) : ODE.IsLocallyAsymptoticallyStable F p₀ := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  have hf0 : e (F (e.symm (e p₀))) = 0 := by
    rw [e.symm_apply_apply, isEquilibriumPoint_iff.mp hF0, map_zero]
  exact (ODE.isLocallyAsymptoticallyStable_conj_iff e F p₀).mp
    (ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz hf0 hF' htr hdet)

/-- **Planar Indirect Lyapunov Theorem on `EuclideanSpace ℝ (Fin 2)`**: if `p₀` is an equilibrium
point of `F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` with Fréchet derivative
`planarMatrixCLM J` for a Hurwitz Jacobian `J` (`J.trace < 0` and `0 < J.det`), then `p₀` is
locally asymptotically stable for `F` (Section 4.4 `` and Section 5 ``). -/
theorem isLocallyAsymptoticallyStable_euclideanFin2_of_hasFDerivAt_hurwitz
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} (hF0 : IsEquilibriumPoint F p₀)
    (hF' : HasFDerivAt F (planarMatrixCLM J) p₀)
    (htr : J.trace < 0) (hdet : 0 < J.det) : ODE.IsLocallyAsymptoticallyStable F p₀ :=
  isLocallyAsymptoticallyStable_euclideanFin2_of_hasFDerivAt_conj_hurwitz
    hF0 (hasFDerivAt_conj_euclideanFin2 hF') htr hdet

/-- Lyapunov stability corollary of
`isLocallyAsymptoticallyStable_euclideanFin2_of_hasFDerivAt_hurwitz`. -/
theorem isLyapunovStable_euclideanFin2_of_hasFDerivAt_hurwitz
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} (hF0 : IsEquilibriumPoint F p₀)
    (hF' : HasFDerivAt F (planarMatrixCLM J) p₀)
    (htr : J.trace < 0) (hdet : 0 < J.det) : ODE.IsLyapunovStable F p₀ :=
  (isLocallyAsymptoticallyStable_euclideanFin2_of_hasFDerivAt_hurwitz hF0 hF' htr hdet).1

/-- **Eigenvalue-form Planar Indirect Lyapunov Theorem on `EuclideanSpace ℝ (Fin 2)`**: if `p₀` is
an equilibrium point of `F` with Fréchet derivative `planarMatrixCLM J` and both eigenvalues
`eigenval1 J` and `eigenval2 J` have strictly negative real parts, then `p₀` is locally
asymptotically stable for `F`. -/
theorem isLocallyAsymptoticallyStable_euclideanFin2_of_hasFDerivAt_eigenvals_re_neg
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} (hF0 : IsEquilibriumPoint F p₀)
    (hF' : HasFDerivAt F (planarMatrixCLM J) p₀)
    (h1 : (eigenval1 J).re < 0) (h2 : (eigenval2 J).re < 0) :
    ODE.IsLocallyAsymptoticallyStable F p₀ := by
  obtain ⟨htr, hdet⟩ := (eigenvals_re_neg_iff_trace_neg_and_det_pos J).mp ⟨h1, h2⟩
  exact isLocallyAsymptoticallyStable_euclideanFin2_of_hasFDerivAt_hurwitz hF0 hF' htr hdet

/-- **Planar Saddle Instability Theorem on `EuclideanSpace ℝ (Fin 2)` (conjugated-derivative
form)**: if `p₀` is an equilibrium point of a `C¹` vector field `F` whose coordinate representation
on `Fin 2 → ℝ` has Fréchet derivative `J.mulVecLin.toContinuousLinearMap` at `p₀` with `J.det < 0`,
then `p₀` is not Lyapunov stable for `F`. -/
theorem not_isLyapunovStable_euclideanFin2_of_contDiffAt_conj_det_neg
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hF0 : IsEquilibriumPoint F p₀) (hF_c1 : ContDiffAt ℝ 1 F p₀)
    (hF' : HasFDerivAt (fun x : Fin 2 → ℝ ↦
      (EuclideanSpace.equiv (Fin 2) ℝ) (F ((EuclideanSpace.equiv (Fin 2) ℝ).symm x)))
      J.mulVecLin.toContinuousLinearMap ((EuclideanSpace.equiv (Fin 2) ℝ) p₀))
    (hdet : J.det < 0) : ¬ ODE.IsLyapunovStable F p₀ := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  have hf0 : e (F (e.symm (e p₀))) = 0 := by
    rw [e.symm_apply_apply, isEquilibriumPoint_iff.mp hF0, map_zero]
  have hF_at : ContDiffAt ℝ 1 F (e.symm (e p₀)) := by
    simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hF_c1
  have hf_c1 : ContDiffAt ℝ 1 (fun x : Fin 2 → ℝ ↦ e (F (e.symm x))) (e p₀) :=
    e.contDiff.contDiffAt.comp (e p₀) (hF_at.comp (e p₀) e.symm.contDiff.contDiffAt)
  intro hstab
  exact ODE.not_isLyapunovStable_finTwo_of_contDiffAt_det_neg hf0 hf_c1 hF' hdet
    ((ODE.isLyapunovStable_conj_iff e F p₀).mpr hstab)

/-- **Planar Saddle Instability Theorem on `EuclideanSpace ℝ (Fin 2)`**: if `p₀` is an equilibrium
point of a `C¹` vector field `F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` with Fréchet
derivative `planarMatrixCLM J` and `J.det < 0`, then `p₀` is not Lyapunov stable for `F`
(Section 4.4 ``, lines 411–412, and Section 5 ``). -/
theorem not_isLyapunovStable_euclideanFin2_of_contDiffAt_det_neg
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hF0 : IsEquilibriumPoint F p₀) (hF_c1 : ContDiffAt ℝ 1 F p₀)
    (hF' : HasFDerivAt F (planarMatrixCLM J) p₀)
    (hdet : J.det < 0) : ¬ ODE.IsLyapunovStable F p₀ :=
  not_isLyapunovStable_euclideanFin2_of_contDiffAt_conj_det_neg
    hF0 hF_c1 (hasFDerivAt_conj_euclideanFin2 hF') hdet

/-- Local asymptotic instability corollary of
`not_isLyapunovStable_euclideanFin2_of_contDiffAt_det_neg`. -/
theorem not_isLocallyAsymptoticallyStable_euclideanFin2_of_contDiffAt_det_neg
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hF0 : IsEquilibriumPoint F p₀) (hF_c1 : ContDiffAt ℝ 1 F p₀)
    (hF' : HasFDerivAt F (planarMatrixCLM J) p₀)
    (hdet : J.det < 0) : ¬ ODE.IsLocallyAsymptoticallyStable F p₀ :=
  fun h ↦ not_isLyapunovStable_euclideanFin2_of_contDiffAt_det_neg hF0 hF_c1 hF' hdet h.1

end Papers.arxiv_2108_02964

end
