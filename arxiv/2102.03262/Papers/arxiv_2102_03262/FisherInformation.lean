module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Çankaya, "On the estimating
   equations and objective functions for parameters of exponential power distribution:
   Application for disorder", arXiv:2102.03262 (v1), https://arxiv.org/abs/2102.03262. Original
   paper copyright (c) 2021 Mehmet Niyazi Çankaya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03262.DistortedLikelihood
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Score-Derivative Fisher Information Matrices and Positive Semidefiniteness

This module formalizes the score-derivative Fisher information matrices, their Tsallis / difference-
quotient integrand derivations, and their positive semidefiniteness analysis from Mehmet Niyazi
Çankaya, *On the estimating equations and objective functions for parameters of exponential power
distribution: Application for disorder* (`arXiv:2102.03262v1`, Section 5 `\label{FisherEEs}` and
Appendix B `\label{proofofFisher}`, `\label{proofofFisherM}`).

Specifically, we formalize:
1. **Score-derivative Fisher information matrices** (`Section 5`, Equations `\eqref{derivSFisher}`,
   `\eqref{derivSFisherq}`, `\eqref{derivSFisherbeta}`): `scoreOuterFisherMatrix`,
   `combinedScoreFisherMatrix`, `qScoreFisherMatrix`, and `distortedScoreFisherMatrix`, interval
   integral bridges on `Set.Ioo`, exact reductions at $q = 1$ and $\beta = 0$ and across a 3-part
   partition, and variance-covariance inverse (`scoreFisherVarCovar`) and Moore–Penrose
   pseudoinverse bridges (`Matrix.covariancePseudoInverse`, `LinearMap.moorePenroseInverse`).
2. **Appendix B derivation** (`\label{proofofFisher}`, Equation `\eqref{DifKLPsiScore}`):
   directional difference-quotient limits to partial derivatives of $S(x; \theta)$ as $h \to 0$,
   and exact scalar product-rule integrand identities for $S_q = f^{1 - q} S$ and
   $S^D = \frac{f}{\beta + f} S$ when $S = f' / f$.
3. **Appendix B.1 positive semidefiniteness analysis** (`\label{proofofFisherM}`, Equations
   `\eqref{scoresquareS2}`–`\eqref{scoresquareS6}`): quotient-rule identities
   `\eqref{scoresquareS2}` and `\eqref{scoresquareSS}`; unconditional symmetry, Cauchy–Schwarz
   $2 \times 2$ Determinants test, Pivot test, and `Matrix.PosSemidef` for
   `combinedScoreFisherMatrix`; exact algebraic identities and concavity / dominance nonnegativity
   criteria for `\eqref{scoresquareS3}`–`\eqref{scoresquareS6}`; and the quadratic-form positive
   semidefiniteness characterization `IsQuadPosSemidef` for asymmetric real matrices together with
   trace, eigenvalue, and block-lower-triangular determinant properties.

## Main declarations

* `Papers.«arxiv-2102.03262».scoreOuterFisherMatrix`,
  `Papers.«arxiv-2102.03262».combinedScoreFisherMatrix`,
  `Papers.«arxiv-2102.03262».qScoreFisherMatrix`,
  `Papers.«arxiv-2102.03262».distortedScoreFisherMatrix`,
  `Papers.«arxiv-2102.03262».scoreFisherVarCovar`.
* `Papers.«arxiv-2102.03262».qScoreFisherMatrix_one`,
  `Papers.«arxiv-2102.03262».distortedScoreFisherMatrix_zero`,
  `Papers.«arxiv-2102.03262».combinedScoreFisherMatrix_const_eq_scoreOuterFisherMatrix`.
* `Papers.«arxiv-2102.03262».tendsto_coord_diffQuotient_iff_hasDerivAt`,
  `Papers.«arxiv-2102.03262».mul_deriv_rpow_one_sub_mul_score_mul`,
  `Papers.«arxiv-2102.03262».mul_deriv_div_add_mul_score_mul`.
* `Papers.«arxiv-2102.03262».sq_deriv_logScore_eq`,
  `Papers.«arxiv-2102.03262».mul_deriv_logScore_eq`,
  `Papers.«arxiv-2102.03262».posSemidef_combinedScoreFisherMatrix`,
  `Papers.«arxiv-2102.03262».combinedScoreFisherMatrix_determinants_test`,
  `Papers.«arxiv-2102.03262».combinedScoreFisherMatrix_pivot_test`,
  `Papers.«arxiv-2102.03262».qScoreDiagCore_eq_scoresquareS3`,
  `Papers.«arxiv-2102.03262».distortedScoreDiagCore_eq_scoresquareS4`.
* `Papers.«arxiv-2102.03262».IsQuadPosSemidef`,
  `Papers.«arxiv-2102.03262».isQuadPosSemidef_iff_posSemidef_symmPart`,
  `Papers.«arxiv-2102.03262».isQuadPosSemidef_fin_two_iff`,
  `Papers.«arxiv-2102.03262».det_fin_three_of_first_row_zero`.

## Source correspondence

All references are to `EEq.tex` (`arXiv:2102.03262v1`):
* Section 5 (`\label{FisherEEs}`, lines 267–288):
  - `\label{derivSFisher}`: `combinedScoreFisherMatrix`, `combinedScoreFisherMatrix_def`,
    `combinedScoreFisherMatrix_apply`, `combinedScoreFisherMatrix_eq_sum`,
    `combinedScoreFisherMatrix_Ioo_eq_intervalIntegral`.
  - `\label{derivSFisherq}`: `qScoreFisherMatrix`, `qScoreFisherMatrix_def`,
    `qScoreFisherMatrix_apply`, `qScoreFisherMatrix_Ioo_eq_intervalIntegral`.
  - `\label{derivSFisherbeta}`: `distortedScoreFisherMatrix`, `distortedScoreFisherMatrix_def`,
    `distortedScoreFisherMatrix_apply`, `distortedScoreFisherMatrix_Ioo_eq_intervalIntegral`.
  - Specializations $q = 1$, $\beta = 0$, and variance-covariance inverse (line 287):
    `scoreOuterFisherMatrix`, `qScoreFisherMatrix_one`, `distortedScoreFisherMatrix_zero`,
    `qScoreFisherMatrix_one_eq_distortedScoreFisherMatrix_zero`,
    `combinedScoreFisherMatrix_const_eq_scoreOuterFisherMatrix`, `scoreFisherVarCovar`,
    `mul_scoreFisherVarCovar`, `scoreFisherVarCovar_mul`,
    `covariancePseudoInverse_eq_scoreFisherVarCovar_of_posDef`.
* Appendix B (`\label{proofofFisher}`, `\label{DifKLPsiScore}`, lines 412–421):
  `tendsto_coord_diffQuotient_iff_hasDerivAt`, `hasDerivAt_rpow_one_sub_mul_score`,
  `mul_deriv_rpow_one_sub_mul_score_mul`, `mul_deriv_rpow_one_sub_mul_score_self`,
  `hasDerivAt_div_add_mul_score`, `mul_deriv_div_add_mul_score_mul`,
  `mul_deriv_div_add_mul_score_self`.
* Appendix B.1 (`\label{proofofFisherM}`, lines 422–467):
  - `\label{scoresquareS2}` and `\label{scoresquareSS}`: `deriv_div_self_eq_sub_sq`,
    `sq_deriv_logScore_eq`, `sq_deriv_logScore_nonneg`, `mul_deriv_logScore_eq`.
  - Determinants and Pivot tests and `PosSemidef` of $F_{\log}$ (lines 437–444):
    `isSymm_scoreOuterFisherMatrix`, `isSymm_combinedScoreFisherMatrix`,
    `posSemidef_scoreOuterFisherMatrix`, `posSemidef_combinedScoreFisherMatrix`,
    `combinedScoreFisherMatrix_determinants_test`, `combinedScoreFisherMatrix_pivot_test`.
  - `\label{scoresquareS3}`–`\label{scoresquareS6}` (lines 446–462):
    `qScoreDiagCore_eq_scoresquareS3`, `distortedScoreDiagCore_eq_scoresquareS4`,
    `scoresquareS3_nonneg_of_concave`, `scoresquareS3_nonneg_iff`, `distorted_weight_bounds`,
    `scoresquareS4_nonneg_of_concave`, `scoresquareS4_nonneg_iff`,
    `qScoreOffDiagCore_eq_scoresquareS5`, `distortedScoreOffDiagCore_eq_scoresquareS6`.
  - Asymmetric PSD, trace/determinant/eigenvalues, and Moore–Penrose pseudoinverse (line 464):
    `IsQuadPosSemidef`, `isQuadPosSemidef_iff_posSemidef_symmPart`,
    `isQuadPosSemidef_of_isSymm_iff`, `isQuadPosSemidef_fin_two_iff`, `det_symmPart_fin_two`,
    `IsQuadPosSemidef.det_nonneg_fin_two`, `trace_pos_of_diag_pos`,
    `isHermitian_trace_det_posDef_eigenvalues`, `det_fin_two_of_upper_zero`,
    `det_fin_three_of_first_row_zero`, `covariancePseudoInverse_penrose_and_diag_nonneg`,
    `isMoorePenroseInverse_toEuclideanLin`.

## Formalization notes

* **Appendix B.1, line 464 (`arXiv:2102.03262v1`, p. 12)**: Line 464 states that the asymmetric
  square matrices $F_{\log_q}$ and $F_{\log}(S^D)$ are positive semidefinite whenever their leading
  principal minors (diagonal entries and upper submatrix determinants
  $F_{00} F_{11} - F_{01} F_{10}$) are nonnegative, and invokes symmetric-matrix eigenvalue
  positivity without a symmetry hypothesis. For asymmetric real matrices
  $F \in \mathrm{Matrix}\, (\mathrm{Fin}\, d)\, (\mathrm{Fin}\, d)\, \mathbb{R}$, nonnegativity of
  the quadratic form $v^T F v \ge 0$ (`IsQuadPosSemidef F`) is equivalent to `Matrix.PosSemidef` of
  the symmetric part $\frac{1}{2}(F + F^T)$ (`isQuadPosSemidef_iff_posSemidef_symmPart`); for
  $d = 2$ this requires $(F_{01} + F_{10})^2 \le 4 F_{00} F_{11}$ (`isQuadPosSemidef_fin_two_iff`),
  which is strictly stronger than $F_{01} F_{10} \le F_{00} F_{11}$ whenever
  $(F_{01} - F_{10})^2 > 4 \det F$.
-/

public section

open scoped BigOperators ENNReal Matrix Topology
open Filter Finset MeasureTheory Set

namespace Papers.arxiv_2102_03262

/-! ### 1. Score-derivative Fisher information matrices, reductions, and generalized inverses -/

section FisherMatrices

/-- Single-region symmetric outer-product score-derivative Fisher information matrix
$F_{\log}(n, I, \partial S, f)_{r, c} = n \int_I (\partial_r S(x)) (\partial_c S(x)) f(x)\,
\mathrm{d}x$. -/
noncomputable def scoreOuterFisherMatrix {d : ℕ} (n : ℝ) (I : Set ℝ)
    (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦ n * ∫ x in I, dS x r * dS x c * f x

theorem scoreOuterFisherMatrix_def {d : ℕ} (n : ℝ) (I : Set ℝ) (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) :
    scoreOuterFisherMatrix n I dS f =
      Matrix.of fun r c ↦ n * ∫ x in I, dS x r * dS x c * f x := by rfl

@[simp] theorem scoreOuterFisherMatrix_apply {d : ℕ} (n : ℝ) (I : Set ℝ)
    (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) (r c : Fin d) :
    scoreOuterFisherMatrix n I dS f r c = n * ∫ x in I, dS x r * dS x c * f x := by rfl

/-- Three-region combined $\log$-score Fisher information matrix $F_{\log}(S_j; f_2; \theta,
\alpha_j)$ for location and scale parameters (`Fin 2`) from Equation `\eqref{derivSFisher}`. -/
noncomputable def combinedScoreFisherMatrix (n : ℝ) (I : Fin 3 → Set ℝ)
    (dS : Fin 3 → ℝ → Fin 2 → ℝ) (f₂ : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ n * ∑ j : Fin 3, ∫ x in I j, dS j x r * dS j x c * f₂ x

theorem combinedScoreFisherMatrix_def (n : ℝ) (I : Fin 3 → Set ℝ)
    (dS : Fin 3 → ℝ → Fin 2 → ℝ) (f₂ : ℝ → ℝ) :
    combinedScoreFisherMatrix n I dS f₂ =
      Matrix.of fun r c ↦ n * ∑ j : Fin 3, ∫ x in I j, dS j x r * dS j x c * f₂ x := by rfl

@[simp] theorem combinedScoreFisherMatrix_apply (n : ℝ) (I : Fin 3 → Set ℝ)
    (dS : Fin 3 → ℝ → Fin 2 → ℝ) (f₂ : ℝ → ℝ) (r c : Fin 2) :
    combinedScoreFisherMatrix n I dS f₂ r c =
      n * ∑ j : Fin 3, ∫ x in I j, dS j x r * dS j x c * f₂ x := by rfl

/-- Decomposition of `combinedScoreFisherMatrix` as the sum of three `scoreOuterFisherMatrix`
pieces. -/
theorem combinedScoreFisherMatrix_eq_sum (n : ℝ) (I : Fin 3 → Set ℝ)
    (dS : Fin 3 → ℝ → Fin 2 → ℝ) (f₂ : ℝ → ℝ) :
    combinedScoreFisherMatrix n I dS f₂ =
      ∑ j : Fin 3, scoreOuterFisherMatrix n (I j) (dS j) f₂ := by
  ext r c; simp [Matrix.sum_apply, Finset.mul_sum]

/-- Interval specialization of `combinedScoreFisherMatrix` on `I j = Set.Ioo (a j) (b j)` when
$a_j \le b_j$, matching $\int_{a_j}^{b_j}$ in Equation `\eqref{derivSFisher}`. -/
theorem combinedScoreFisherMatrix_Ioo_eq_intervalIntegral (n : ℝ) {a b : Fin 3 → ℝ}
    (hab : ∀ j : Fin 3, a j ≤ b j) (dS : Fin 3 → ℝ → Fin 2 → ℝ) (f₂ : ℝ → ℝ) (r c : Fin 2) :
    combinedScoreFisherMatrix n (fun j ↦ Set.Ioo (a j) (b j)) dS f₂ r c =
      n * ∑ j : Fin 3, ∫ x in a j..b j, dS j x r * dS j x c * f₂ x := by
  rw [combinedScoreFisherMatrix_apply]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_of_le (hab j), MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Deformed $\log_q$-score Fisher information matrix $F_{\log_q}(S_q; f; \theta)$ from Equations
`\eqref{derivSFisherq}` and `\eqref{musigmaalphaFlogq}`. -/
noncomputable def qScoreFisherMatrix {d : ℕ} (n q : ℝ) (I : Set ℝ)
    (S : ℝ → ℝ) (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦
    n * ∫ x in I, ((1 - q) * S x ^ 2 * dS x c + dS x r * dS x c) * f x ^ (2 - q)

theorem qScoreFisherMatrix_def {d : ℕ} (n q : ℝ) (I : Set ℝ)
    (S : ℝ → ℝ) (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) :
    qScoreFisherMatrix n q I S dS f = Matrix.of fun r c ↦
      n * ∫ x in I, ((1 - q) * S x ^ 2 * dS x c + dS x r * dS x c) * f x ^ (2 - q) := by rfl

@[simp] theorem qScoreFisherMatrix_apply {d : ℕ} (n q : ℝ) (I : Set ℝ)
    (S : ℝ → ℝ) (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) (r c : Fin d) :
    qScoreFisherMatrix n q I S dS f r c =
      n * ∫ x in I, ((1 - q) * S x ^ 2 * dS x c + dS x r * dS x c) * f x ^ (2 - q) := by rfl

/-- Interval specialization of `qScoreFisherMatrix` on `Set.Ioo a b` for $a \le b$
(Equation `\eqref{derivSFisherq}`). -/
theorem qScoreFisherMatrix_Ioo_eq_intervalIntegral {d : ℕ} (n q : ℝ) {a b : ℝ} (hab : a ≤ b)
    (S : ℝ → ℝ) (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) (r c : Fin d) :
    qScoreFisherMatrix n q (Set.Ioo a b) S dS f r c =
      n * ∫ x in a..b, ((1 - q) * S x ^ 2 * dS x c + dS x r * dS x c) * f x ^ (2 - q) := by
  rw [qScoreFisherMatrix_apply, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Distorted $\log$-score Fisher information matrix $F_{\log}(S^D; f; \theta)$ from Equation
`\eqref{derivSFisherbeta}`. -/
noncomputable def distortedScoreFisherMatrix {d : ℕ} (n β : ℝ) (I : Set ℝ)
    (S : ℝ → ℝ) (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦ n * ∫ x in I,
    ((β / (β + f x)) * S x ^ 2 * dS x c + dS x r * dS x c) * (f x ^ 2 / (β + f x))

theorem distortedScoreFisherMatrix_def {d : ℕ} (n β : ℝ) (I : Set ℝ)
    (S : ℝ → ℝ) (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) :
    distortedScoreFisherMatrix n β I S dS f = Matrix.of fun r c ↦ n * ∫ x in I,
      ((β / (β + f x)) * S x ^ 2 * dS x c + dS x r * dS x c) * (f x ^ 2 / (β + f x)) := by rfl

@[simp] theorem distortedScoreFisherMatrix_apply {d : ℕ} (n β : ℝ) (I : Set ℝ)
    (S : ℝ → ℝ) (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) (r c : Fin d) :
    distortedScoreFisherMatrix n β I S dS f r c = n * ∫ x in I,
      ((β / (β + f x)) * S x ^ 2 * dS x c + dS x r * dS x c) * (f x ^ 2 / (β + f x)) := by rfl

/-- Interval specialization of `distortedScoreFisherMatrix` on `Set.Ioo a b` for $a \le b$
(Equation `\eqref{derivSFisherbeta}`). -/
theorem distortedScoreFisherMatrix_Ioo_eq_intervalIntegral {d : ℕ} (n β : ℝ) {a b : ℝ}
    (hab : a ≤ b) (S : ℝ → ℝ) (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) (r c : Fin d) :
    distortedScoreFisherMatrix n β (Set.Ioo a b) S dS f r c = n * ∫ x in a..b,
      ((β / (β + f x)) * S x ^ 2 * dS x c + dS x r * dS x c) * (f x ^ 2 / (β + f x)) := by
  rw [distortedScoreFisherMatrix_apply, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Reduction at $q = 1$ (Section 5, line 287): `qScoreFisherMatrix` reduces to
`scoreOuterFisherMatrix`. -/
theorem qScoreFisherMatrix_one {d : ℕ} (n : ℝ) (I : Set ℝ)
    (S : ℝ → ℝ) (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) :
    qScoreFisherMatrix n 1 I S dS f = scoreOuterFisherMatrix n I dS f := by
  ext r c; simp [show (2 : ℝ) - 1 = 1 by ring]

/-- Reduction at $\beta = 0$ (Section 5, line 287): `distortedScoreFisherMatrix` reduces to
`scoreOuterFisherMatrix`. -/
theorem distortedScoreFisherMatrix_zero {d : ℕ} (n : ℝ) (I : Set ℝ)
    (S : ℝ → ℝ) (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) :
    distortedScoreFisherMatrix n 0 I S dS f = scoreOuterFisherMatrix n I dS f := by
  ext r c
  rw [distortedScoreFisherMatrix_apply, scoreOuterFisherMatrix_apply]; congr 1
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hfx : f x = 0 <;> simp [hfx, sq, mul_div_cancel_right₀]

/-- Coincidence of `qScoreFisherMatrix` at $q = 1$ and `distortedScoreFisherMatrix` at $\beta = 0$
(Section 5, line 287). -/
theorem qScoreFisherMatrix_one_eq_distortedScoreFisherMatrix_zero {d : ℕ} (n : ℝ) (I : Set ℝ)
    (S : ℝ → ℝ) (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) :
    qScoreFisherMatrix n 1 I S dS f = distortedScoreFisherMatrix n 0 I S dS f := by
  rw [qScoreFisherMatrix_one, distortedScoreFisherMatrix_zero]

/-- Across a pairwise-disjoint measurable 3-part partition `I : Fin 3 → Set ℝ` with common score
derivative `dS = fun _ ↦ g`, `combinedScoreFisherMatrix` equals `scoreOuterFisherMatrix` on
$\bigcup_j I_j$ (Section 5, line 287). -/
theorem combinedScoreFisherMatrix_const_eq_scoreOuterFisherMatrix (n : ℝ) (I : Fin 3 → Set ℝ)
    (g : ℝ → Fin 2 → ℝ) (f : ℝ → ℝ)
    (hmeas : ∀ j : Fin 3, MeasurableSet (I j))
    (hdisj : Pairwise (Function.onFun Disjoint I))
    (hint : ∀ j : Fin 3, ∀ r c : Fin 2,
      IntegrableOn (fun x ↦ g x r * g x c * f x) (I j) volume) :
    combinedScoreFisherMatrix n I (fun _ ↦ g) f =
      scoreOuterFisherMatrix n (⋃ j : Fin 3, I j) g f := by
  ext r c; rw [combinedScoreFisherMatrix_apply, scoreOuterFisherMatrix_apply]; congr 1
  have hbi : (⋃ j ∈ (Finset.univ : Finset (Fin 3)), I j) = ⋃ j : Fin 3, I j := by simp
  rw [← hbi, MeasureTheory.integral_biUnion_finset Finset.univ (fun j _ ↦ hmeas j)
    (fun _ _ _ _ hij ↦ hdisj hij) (fun j _ ↦ hint j r c)]

/-- Score-Fisher variance-covariance matrix $\mathrm{Var}_S(\hat{\theta}) = F^{-1}$ (Section 5,
line 287). -/
noncomputable def scoreFisherVarCovar {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := F⁻¹

theorem scoreFisherVarCovar_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    scoreFisherVarCovar F = F⁻¹ := by rfl

@[simp] theorem scoreFisherVarCovar_apply {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (r c : Fin d) :
    scoreFisherVarCovar F r c = F⁻¹ r c := by rfl

/-- Right inverse identity $F \cdot \mathrm{Var}_S = I$ when `IsUnit F.det`. -/
theorem mul_scoreFisherVarCovar {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F.det) :
    F * scoreFisherVarCovar F = 1 := Matrix.mul_nonsing_inv F hF

/-- Left inverse identity $\mathrm{Var}_S \cdot F = I$ when `IsUnit F.det`. -/
theorem scoreFisherVarCovar_mul {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F.det) :
    scoreFisherVarCovar F * F = 1 := Matrix.nonsing_inv_mul F hF

/-- For `F.PosDef`, `F.covariancePseudoInverse` coincides with `scoreFisherVarCovar F`. -/
theorem covariancePseudoInverse_eq_scoreFisherVarCovar_of_posDef {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.PosDef) :
    F.covariancePseudoInverse = scoreFisherVarCovar F := Matrix.covariancePseudoInverse_of_posDef hF

/-- For any symmetric positive semidefinite Fisher matrix `F.PosSemidef` (including singular
cases $\det F = 0$), `F.covariancePseudoInverse` satisfies the Moore–Penrose identities and yields
nonnegative diagonal generalized variances (Appendix B.1, line 464). -/
theorem covariancePseudoInverse_penrose_and_diag_nonneg {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.PosSemidef) :
    F * F.covariancePseudoInverse * F = F ∧
      F.covariancePseudoInverse * F * F.covariancePseudoInverse = F.covariancePseudoInverse ∧
      (∀ i : Fin d, 0 ≤ F.covariancePseudoInverse i i) :=
  ⟨Matrix.mul_covariancePseudoInverse_mul hF, Matrix.covariancePseudoInverse_mul_self_mul F,
    fun _ ↦ F.posSemidef_covariancePseudoInverse.diag_nonneg⟩

/-- Operator Moore–Penrose pseudoinverse bridge for arbitrary (possibly singular or asymmetric)
real $d \times d$ Fisher matrices via `LinearMap.moorePenroseInverse` (Appendix B.1, line 464). -/
theorem isMoorePenroseInverse_toEuclideanLin {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    F.toEuclideanLin.IsMoorePenroseInverse F.toEuclideanLin.moorePenroseInverse :=
  LinearMap.isMoorePenroseInverse_moorePenroseInverse F.toEuclideanLin

end FisherMatrices

/-! ### 2. Appendix B derivation (`\label{proofofFisher}`, Equation `\eqref{DifKLPsiScore}`) -/

section AppendixBDerivation

/-- Directional difference-quotient limit characterization (Appendix B, line 420):
$(S(x; \theta + h e_j) - S(x; \theta)) / h \to dS_j$ as $h \to 0$ ($h \ne 0$) iff $t \mapsto
S(x; \theta[j \mapsto t])$ has derivative $dS_j$ at $\theta_j$. -/
theorem tendsto_coord_diffQuotient_iff_hasDerivAt {d : ℕ} (S : ℝ → (Fin d → ℝ) → ℝ)
    (x : ℝ) (θ : Fin d → ℝ) (j : Fin d) (dSj : ℝ) :
    Tendsto (fun h : ℝ ↦ (S x (θ + h • Pi.single j 1) - S x θ) / h) (𝓝[≠] 0) (𝓝 dSj) ↔
      HasDerivAt (fun t ↦ S x (Function.update θ j t)) dSj (θ j) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]; refine tendsto_congr fun h ↦ ?_
  have hupd : θ + h • Pi.single j (1 : ℝ) = Function.update θ j (θ j + h) := by
    ext k; by_cases hkj : k = j <;> [subst hkj; skip] <;> simp [*]
  rw [hupd, Function.update_eq_self, smul_eq_mul, inv_mul_eq_div]

/-- Product-rule derivative of $S_q(u) = f(u)^{1 - q} S(u)$ when $S(\theta) = f' / f(\theta)$ and
$f(\theta) > 0$. -/
theorem hasDerivAt_rpow_one_sub_mul_score (q : ℝ) {f S : ℝ → ℝ} {θ f' S' : ℝ}
    (hf : HasDerivAt f f' θ) (hS : HasDerivAt S S' θ) (hf_pos : 0 < f θ)
    (hS_eq : S θ = f' / f θ) :
    HasDerivAt (fun u ↦ f u ^ (1 - q) * S u)
      (f θ ^ (1 - q) * ((1 - q) * S θ ^ 2 + S')) θ := by
  refine ((hf.rpow_const (p := 1 - q) (Or.inl hf_pos.ne')).mul hS).congr_deriv ?_
  have hf'_eq : f' = S θ * f θ := by rw [hS_eq, div_mul_cancel₀ _ hf_pos.ne']
  have hpow : f θ ^ (1 - q - 1) * f θ = f θ ^ (1 - q) := by
    rw [← Real.rpow_add_one hf_pos.ne', sub_add_cancel]
  calc f' * (1 - q) * f θ ^ (1 - q - 1) * S θ + f θ ^ (1 - q) * S'
      = (1 - q) * (f θ ^ (1 - q - 1) * f θ) * S θ ^ 2 + f θ ^ (1 - q) * S' := by rw [hf'_eq]; ring
    _ = f θ ^ (1 - q) * ((1 - q) * S θ ^ 2 + S') := by rw [hpow]; ring

/-- Exact Appendix B integrand identity (Equation `\eqref{DifKLPsiScore}`): for $f(\theta) > 0$ and
$S(\theta) = f' / f(\theta)$, $f(\theta) \cdot S_q'(\theta) \cdot S'_c$ equals the integrand of
`qScoreFisherMatrix`. -/
theorem mul_deriv_rpow_one_sub_mul_score_mul (q : ℝ) {f S : ℝ → ℝ} {θ f' S' : ℝ} (S'_c : ℝ)
    (hf : HasDerivAt f f' θ) (hS : HasDerivAt S S' θ) (hf_pos : 0 < f θ)
    (hS_eq : S θ = f' / f θ) :
    f θ * deriv (fun u ↦ f u ^ (1 - q) * S u) θ * S'_c =
      ((1 - q) * S θ ^ 2 * S'_c + S' * S'_c) * f θ ^ (2 - q) := by
  rw [(hasDerivAt_rpow_one_sub_mul_score q hf hS hf_pos hS_eq).deriv]
  have hpow : f θ * f θ ^ (1 - q) = f θ ^ (2 - q) := by
    conv_lhs => lhs; rw [← Real.rpow_one (f θ)]
    rw [← Real.rpow_add hf_pos, show (1 : ℝ) + (1 - q) = 2 - q by ring]
  calc f θ * (f θ ^ (1 - q) * ((1 - q) * S θ ^ 2 + S')) * S'_c
      = ((1 - q) * S θ ^ 2 * S'_c + S' * S'_c) * (f θ * f θ ^ (1 - q)) := by ring
    _ = ((1 - q) * S θ ^ 2 * S'_c + S' * S'_c) * f θ ^ (2 - q) := by rw [hpow]

/-- Diagonal Appendix B integrand specialization ($S'_c = S'$) for $S_q$. -/
theorem mul_deriv_rpow_one_sub_mul_score_self (q : ℝ) {f S : ℝ → ℝ} {θ f' S' : ℝ}
    (hf : HasDerivAt f f' θ) (hS : HasDerivAt S S' θ) (hf_pos : 0 < f θ)
    (hS_eq : S θ = f' / f θ) :
    f θ * deriv (fun u ↦ f u ^ (1 - q) * S u) θ * S' =
      f θ ^ (2 - q) * ((1 - q) * S θ ^ 2 + S') * S' := by
  rw [mul_deriv_rpow_one_sub_mul_score_mul q S' hf hS hf_pos hS_eq]; ring

/-- Product-rule derivative of $S^D(u) = \frac{f(u)}{\beta + f(u)} S(u)$ when $\beta \ge 0$,
$f(\theta) > 0$, and $S(\theta) = f' / f(\theta)$. -/
theorem hasDerivAt_div_add_mul_score {β : ℝ} (hβ : 0 ≤ β) {f S : ℝ → ℝ} {θ f' S' : ℝ}
    (hf : HasDerivAt f f' θ) (hS : HasDerivAt S S' θ) (hf_pos : 0 < f θ)
    (hS_eq : S θ = f' / f θ) :
    HasDerivAt (fun u ↦ (f u / (β + f u)) * S u)
      ((f θ / (β + f θ)) * ((β / (β + f θ)) * S θ ^ 2 + S')) θ := by
  have hβf : 0 < β + f θ := add_pos_of_nonneg_of_pos hβ hf_pos
  refine ((hf.div (hf.const_add β) hβf.ne').mul hS).congr_deriv ?_
  have hf'_eq : f' = S θ * f θ := by rw [hS_eq, div_mul_cancel₀ _ hf_pos.ne']
  dsimp only [Pi.div_apply]; rw [hf'_eq]; field_simp [hβf.ne']; ring

/-- Exact Appendix B integrand identity for distorted log-score $S^D$ (Equation
`\eqref{derivSFisherbeta}`). -/
theorem mul_deriv_div_add_mul_score_mul {β : ℝ} (hβ : 0 ≤ β) {f S : ℝ → ℝ} {θ f' S' : ℝ}
    (S'_c : ℝ) (hf : HasDerivAt f f' θ) (hS : HasDerivAt S S' θ) (hf_pos : 0 < f θ)
    (hS_eq : S θ = f' / f θ) :
    f θ * deriv (fun u ↦ (f u / (β + f u)) * S u) θ * S'_c =
      ((β / (β + f θ)) * S θ ^ 2 * S'_c + S' * S'_c) * (f θ ^ 2 / (β + f θ)) := by
  rw [(hasDerivAt_div_add_mul_score hβ hf hS hf_pos hS_eq).deriv]
  have hβf : β + f θ ≠ 0 := (add_pos_of_nonneg_of_pos hβ hf_pos).ne'
  field_simp [hβf]

/-- Diagonal Appendix B integrand specialization ($S'_c = S'$) for $S^D$. -/
theorem mul_deriv_div_add_mul_score_self {β : ℝ} (hβ : 0 ≤ β) {f S : ℝ → ℝ} {θ f' S' : ℝ}
    (hf : HasDerivAt f f' θ) (hS : HasDerivAt S S' θ) (hf_pos : 0 < f θ)
    (hS_eq : S θ = f' / f θ) :
    f θ * deriv (fun u ↦ (f u / (β + f u)) * S u) θ * S' =
      (f θ ^ 2 / (β + f θ)) * ((β / (β + f θ)) * S θ ^ 2 + S') * S' := by
  rw [mul_deriv_div_add_mul_score_mul hβ S' hf hS hf_pos hS_eq]; ring

end AppendixBDerivation

/-! ### 3. Appendix B.1 identities (`\eqref{scoresquareS2}`–`\eqref{scoresquareS6}`) and PSD -/

section AppendixB1

/-- Quotient-rule expansion $(f' / f)'(\theta) = f''(\theta) / f(\theta) -
(f'(\theta) / f(\theta))^2$ for twice-differentiable $f$ with $f(\theta) \ne 0$. -/
theorem deriv_div_self_eq_sub_sq {f : ℝ → ℝ} {θ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hf' : DifferentiableAt ℝ (deriv f) θ) (hfnz : f θ ≠ 0) :
    deriv (fun u ↦ deriv f u / f u) θ = deriv (deriv f) θ / f θ - (deriv f θ / f θ) ^ 2 := by
  rw [show (fun u ↦ deriv f u / f u) = deriv f / f from rfl, deriv_div hf' hf hfnz]
  field_simp [hfnz]

/-- Diagonal log-score derivative square identity (Equation `\eqref{scoresquareS2}`). -/
theorem sq_deriv_logScore_eq {f : ℝ → ℝ} {θ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hf' : DifferentiableAt ℝ (deriv f) θ) (hfnz : f θ ≠ 0) :
    (deriv (fun u ↦ deriv f u / f u) θ) ^ 2 =
      (deriv (deriv f) θ / f θ - (deriv f θ / f θ) ^ 2) ^ 2 := by
  rw [deriv_div_self_eq_sub_sq hf hf' hfnz]

/-- Nonnegativity of Equation `\eqref{scoresquareS2}`. -/
theorem sq_deriv_logScore_nonneg {f : ℝ → ℝ} {θ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hf' : DifferentiableAt ℝ (deriv f) θ) (hfnz : f θ ≠ 0) :
    0 ≤ (deriv (deriv f) θ / f θ - (deriv f θ / f θ) ^ 2) ^ 2 := by
  rw [← sq_deriv_logScore_eq hf hf' hfnz]; exact sq_nonneg _

/-- Cross-parameter log-score derivative product identity (Equation `\eqref{scoresquareSS}`). -/
theorem mul_deriv_logScore_eq {fμ fσ : ℝ → ℝ} {μ σ : ℝ}
    (hfμ : DifferentiableAt ℝ fμ μ) (hfμ' : DifferentiableAt ℝ (deriv fμ) μ) (hμnz : fμ μ ≠ 0)
    (hfσ : DifferentiableAt ℝ fσ σ) (hfσ' : DifferentiableAt ℝ (deriv fσ) σ) (hσnz : fσ σ ≠ 0) :
    deriv (fun u ↦ deriv fμ u / fμ u) μ * deriv (fun v ↦ deriv fσ v / fσ v) σ =
      (deriv (deriv fμ) μ / fμ μ - (deriv fμ μ / fμ μ) ^ 2) *
        (deriv (deriv fσ) σ / fσ σ - (deriv fσ σ / fσ σ) ^ 2) := by
  rw [deriv_div_self_eq_sub_sq hfμ hfμ' hμnz, deriv_div_self_eq_sub_sq hfσ hfσ' hσnz]

/-- Unconditional symmetry (`Matrix.IsSymm`) of `scoreOuterFisherMatrix`. -/
theorem isSymm_scoreOuterFisherMatrix {d : ℕ} (n : ℝ) (I : Set ℝ)
    (dS : ℝ → Fin d → ℝ) (f : ℝ → ℝ) :
    (scoreOuterFisherMatrix n I dS f).IsSymm := by
  ext r c; simp only [Matrix.transpose_apply, scoreOuterFisherMatrix_apply]; congr 1
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Unconditional symmetry (`Matrix.IsSymm`) of `combinedScoreFisherMatrix`. -/
theorem isSymm_combinedScoreFisherMatrix (n : ℝ) (I : Fin 3 → Set ℝ)
    (dS : Fin 3 → ℝ → Fin 2 → ℝ) (f₂ : ℝ → ℝ) :
    (combinedScoreFisherMatrix n I dS f₂).IsSymm := by
  ext r c; simp only [Matrix.transpose_apply, combinedScoreFisherMatrix_apply]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦
    MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma integrable_finset_sum_fin {d : ℕ} (s : Finset (Fin d))
    {μ : Measure ℝ} {g : Fin d → ℝ → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fin {d : ℕ} (s : Finset (Fin d))
    {μ : Measure ℝ} {g : Fin d → ℝ → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hg a (Finset.mem_insert_self a s)
    have hs_int := integrable_finset_sum_fin s (μ := μ) fun i hi ↦
      hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add ha_int hs_int, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Positive semidefiniteness (`Matrix.PosSemidef`) of `scoreOuterFisherMatrix` whenever $n \ge 0$,
$\forall x, 0 \le f(x)$, and the entry integrands are integrable on $I$. -/
theorem posSemidef_scoreOuterFisherMatrix {d : ℕ} {n : ℝ} {I : Set ℝ}
    {dS : ℝ → Fin d → ℝ} {f : ℝ → ℝ} (hn : 0 ≤ n) (hf : ∀ x, 0 ≤ f x)
    (hint : ∀ r c : Fin d, IntegrableOn (fun x ↦ dS x r * dS x c * f x) I volume) :
    (scoreOuterFisherMatrix n I dS f).PosSemidef := by
  have hHerm : (scoreOuterFisherMatrix n I dS f).IsHermitian := by
    ext r c; simpa [Matrix.conjTranspose_apply] using
      congr_fun (congr_fun (isSymm_scoreOuterFisherMatrix n I dS f) r) c
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hquad : star v ⬝ᵥ (scoreOuterFisherMatrix n I dS f *ᵥ v) =
      n * ∫ x in I, (∑ r : Fin d, v r * dS x r) ^ 2 * f x := by
    have hrow : ∀ r : Fin d, IntegrableOn
        (fun x ↦ ∑ c : Fin d, v r * v c * (dS x r * dS x c * f x)) I volume := fun r ↦
      integrable_finset_sum_fin Finset.univ fun c _ ↦ (hint r c).const_mul (v r * v c)
    have hpt : (fun x ↦ (∑ r : Fin d, v r * dS x r) ^ 2 * f x) =
        fun x ↦ ∑ r : Fin d, ∑ c : Fin d, v r * v c * (dS x r * dS x c * f x) := by
      ext x; rw [sq, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hpt, integral_finset_sum_fin Finset.univ fun r _ ↦ hrow r]
    simp only [star_trivial, dotProduct, Matrix.mulVec, scoreOuterFisherMatrix_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finset_sum_fin Finset.univ fun c _ ↦ (hint r c).const_mul (v r * v c),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]; ring
  rw [hquad]
  exact mul_nonneg hn (MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hf x))

/-- Unconditional positive semidefiniteness (`Matrix.PosSemidef`) of `combinedScoreFisherMatrix`
when $n \ge 0$, $\forall x, 0 \le f_2(x)$, and the entry integrands are integrable on $I_j$
(Section 5 line 287 and Appendix B.1 line 444). -/
theorem posSemidef_combinedScoreFisherMatrix {n : ℝ} {I : Fin 3 → Set ℝ}
    {dS : Fin 3 → ℝ → Fin 2 → ℝ} {f₂ : ℝ → ℝ} (hn : 0 ≤ n) (hf₂ : ∀ x, 0 ≤ f₂ x)
    (hint : ∀ j : Fin 3, ∀ r c : Fin 2,
      IntegrableOn (fun x ↦ dS j x r * dS j x c * f₂ x) (I j) volume) :
    (combinedScoreFisherMatrix n I dS f₂).PosSemidef := by
  rw [combinedScoreFisherMatrix_eq_sum]
  exact Matrix.posSemidef_sum Finset.univ fun j _ ↦
    posSemidef_scoreOuterFisherMatrix hn hf₂ (hint j)

/-- Exact algebraic expansion of the unweighted $q$-score Fisher diagonal core into Equation
`\eqref{scoresquareS3}` for $f \ne 0$. -/
theorem qScoreDiagCore_eq_scoresquareS3 (q : ℝ) {f f' f'' : ℝ} (hf : f ≠ 0) :
    (1 - q) * (f' / f) ^ 2 * (f'' / f - (f' / f) ^ 2) + (f'' / f - (f' / f) ^ 2) ^ 2 =
      (f' ^ 4 / f ^ 4) * q - f'' * (f' ^ 2 / f ^ 3) * (q + 1) + f'' ^ 2 / f ^ 2 := by
  field_simp [hf]; ring

/-- Concavity nonnegativity criterion for Equation `\eqref{scoresquareS3}` (Appendix B.1, line 453):
when $f > 0$, $q \ge 0$ (including $q \in (0, 1)$), and $f'' \le 0$, Equation
`\eqref{scoresquareS3}` is nonnegative. -/
theorem scoresquareS3_nonneg_of_concave {q f f' f'' : ℝ}
    (hf : 0 < f) (hq : 0 ≤ q) (hf'' : f'' ≤ 0) :
    0 ≤ (f' ^ 4 / f ^ 4) * q - f'' * (f' ^ 2 / f ^ 3) * (q + 1) + f'' ^ 2 / f ^ 2 := by
  have h1 : 0 ≤ (f' ^ 4 / f ^ 4) * q := mul_nonneg (div_nonneg (by positivity) (by positivity)) hq
  have h2 : 0 ≤ -f'' * (f' ^ 2 / f ^ 3) * (q + 1) :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hf'') (div_nonneg (sq_nonneg f') (by positivity)))
      (by linarith)
  have h3 : 0 ≤ f'' ^ 2 / f ^ 2 := div_nonneg (sq_nonneg f'') (by positivity)
  linarith

/-- Dominance `iff` criterion for Equation `\eqref{scoresquareS3}` (Appendix B.1, line 453). -/
theorem scoresquareS3_nonneg_iff (q f f' f'' : ℝ) :
    0 ≤ (f' ^ 4 / f ^ 4) * q - f'' * (f' ^ 2 / f ^ 3) * (q + 1) + f'' ^ 2 / f ^ 2 ↔
      f'' * (f' ^ 2 / f ^ 3) * (q + 1) ≤ (f' ^ 4 / f ^ 4) * q + f'' ^ 2 / f ^ 2 := by
  constructor <;> intro h <;> linarith

/-- Exact algebraic expansion of the unweighted distorted-score Fisher diagonal core into Equation
`\eqref{scoresquareS4}` for $f \ne 0$ and $\beta + f \ne 0$. -/
theorem distortedScoreDiagCore_eq_scoresquareS4 {β f f' f'' : ℝ} (hf : f ≠ 0) (hβf : β + f ≠ 0) :
    (β / (β + f)) * (f' / f) ^ 2 * (f'' / f - (f' / f) ^ 2) + (f'' / f - (f' / f) ^ 2) ^ 2 =
      (f' ^ 4 / f ^ 3) * (1 / (β + f)) - f'' * (f' ^ 2 / f ^ 3) * (2 - β / (β + f)) +
        f'' ^ 2 / f ^ 2 := by
  field_simp [hf, hβf]; ring

/-- Perturbed-density bounds $0 < \beta + f$ and $0 \le \frac{\beta}{\beta + f} \le 1$ when
$\beta \ge 0$ and $f > 0$ (Appendix B.1, line 453). -/
theorem distorted_weight_bounds {β f : ℝ} (hβ : 0 ≤ β) (hf : 0 < f) :
    0 < β + f ∧ 0 ≤ β / (β + f) ∧ β / (β + f) ≤ 1 := by
  have hpos : 0 < β + f := add_pos_of_nonneg_of_pos hβ hf
  exact ⟨hpos, div_nonneg hβ hpos.le, (div_le_one hpos).mpr (by linarith)⟩

/-- Concavity nonnegativity criterion for Equation `\eqref{scoresquareS4}` (Appendix B.1, line 453):
when $f > 0$, $\beta \ge 0$, and $f'' \le 0$, Equation `\eqref{scoresquareS4}` is nonnegative. -/
theorem scoresquareS4_nonneg_of_concave {β f f' f'' : ℝ}
    (hf : 0 < f) (hβ : 0 ≤ β) (hf'' : f'' ≤ 0) :
    0 ≤ (f' ^ 4 / f ^ 3) * (1 / (β + f)) - f'' * (f' ^ 2 / f ^ 3) * (2 - β / (β + f)) +
      f'' ^ 2 / f ^ 2 := by
  obtain ⟨hpos, _, hw1⟩ := distorted_weight_bounds hβ hf
  have h1 : 0 ≤ (f' ^ 4 / f ^ 3) * (1 / (β + f)) :=
    mul_nonneg (div_nonneg (by positivity) (by positivity)) (one_div_pos.mpr hpos).le
  have h2 : 0 ≤ -f'' * (f' ^ 2 / f ^ 3) * (2 - β / (β + f)) :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hf'') (div_nonneg (sq_nonneg f') (by positivity)))
      (by linarith)
  have h3 : 0 ≤ f'' ^ 2 / f ^ 2 := div_nonneg (sq_nonneg f'') (by positivity)
  linarith

/-- Dominance `iff` criterion for Equation `\eqref{scoresquareS4}` (Appendix B.1, line 453). -/
theorem scoresquareS4_nonneg_iff (β f f' f'' : ℝ) :
    0 ≤ (f' ^ 4 / f ^ 3) * (1 / (β + f)) - f'' * (f' ^ 2 / f ^ 3) * (2 - β / (β + f)) +
        f'' ^ 2 / f ^ 2 ↔
      f'' * (f' ^ 2 / f ^ 3) * (2 - β / (β + f)) ≤
        (f' ^ 4 / f ^ 3) * (1 / (β + f)) + f'' ^ 2 / f ^ 2 := by
  constructor <;> intro h <;> linarith

/-- Off-diagonal unweighted $q$-score Fisher core factorization (`\eqref{scoresquareS5}`). -/
theorem qScoreOffDiagCore_eq_scoresquareS5 (q f f' fμ fμ' fμ'' fσ fσ' fσ'' : ℝ) :
    (1 - q) * (f' / f) ^ 2 * (fσ'' / fσ - (fσ' / fσ) ^ 2) +
        (fμ'' / fμ - (fμ' / fμ) ^ 2) * (fσ'' / fσ - (fσ' / fσ) ^ 2) =
      (fσ'' / fσ - (fσ' / fσ) ^ 2) * ((1 - q) * (f' / f) ^ 2 + fμ'' / fμ - (fμ' / fμ) ^ 2) := by
  ring

/-- Off-diagonal unweighted distorted-score Fisher core factorization (`\eqref{scoresquareS6}`). -/
theorem distortedScoreOffDiagCore_eq_scoresquareS6 (β f f' fμ fμ' fμ'' fσ fσ' fσ'' : ℝ) :
    (β / (β + f)) * (f' / f) ^ 2 * (fσ'' / fσ - (fσ' / fσ) ^ 2) +
        (fμ'' / fμ - (fμ' / fμ) ^ 2) * (fσ'' / fσ - (fσ' / fσ) ^ 2) =
      (fσ'' / fσ - (fσ' / fσ) ^ 2) *
        ((β / (β + f)) * (f' / f) ^ 2 + fμ'' / fμ - (fμ' / fμ) ^ 2) := by ring

/-! ### 4. Quadratic-form PSD for asymmetric matrices, Determinants/Pivot tests, and determinants -/

/-- Quadratic-form positive semidefiniteness $v^T F v \ge 0$ for a real $d \times d$ (possibly
asymmetric) matrix $F$. -/
def IsQuadPosSemidef {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ v : Fin d → ℝ, 0 ≤ dotProduct v (F.mulVec v)

theorem isQuadPosSemidef_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    IsQuadPosSemidef F ↔ ∀ v : Fin d → ℝ, 0 ≤ dotProduct v (F.mulVec v) := by rfl

@[simp] theorem isQuadPosSemidef_iff {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    IsQuadPosSemidef F ↔ ∀ v : Fin d → ℝ, 0 ≤ dotProduct v (F.mulVec v) := by rfl

private lemma dotProduct_transpose_mulVec_self {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    dotProduct v (F.transpose.mulVec v) = dotProduct v (F.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact symmetric-part characterization: a real square matrix $F$ satisfies `IsQuadPosSemidef F`
if and only if its symmetric part $\frac{1}{2}(F + F^T)$ satisfies `Matrix.PosSemidef`. -/
theorem isQuadPosSemidef_iff_posSemidef_symmPart {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    IsQuadPosSemidef F ↔ ((1 / 2 : ℝ) • (F + F.transpose)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : ((1 / 2 : ℝ) • (F + F.transpose)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, star_trivial, smul_eq_mul]
    ring
  have hquad : ∀ v : Fin d → ℝ,
      star v ⬝ᵥ (((1 / 2 : ℝ) • (F + F.transpose)) *ᵥ v) = dotProduct v (F.mulVec v) := fun v ↦ by
    rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add,
      dotProduct_transpose_mulVec_self, smul_eq_mul]; ring
  simp only [isQuadPosSemidef_iff, hHerm, true_and, hquad]

/-- For symmetric real matrices `F.IsSymm`, `IsQuadPosSemidef F` is equivalent to `F.PosSemidef`. -/
theorem isQuadPosSemidef_of_isSymm_iff {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.IsSymm) :
    IsQuadPosSemidef F ↔ F.PosSemidef := by
  rw [isQuadPosSemidef_iff_posSemidef_symmPart, hF.eq]
  have hhalf : (1 / 2 : ℝ) • (F + F) = F := by ext i j; simp; ring
  rw [hhalf]

/-- Sharp $2 \times 2$ quadratic-form positive semidefiniteness criterion for general (possibly
asymmetric) real matrices $F \in \mathrm{Matrix}\, (\mathrm{Fin}\, 2)\, (\mathrm{Fin}\, 2)\,
\mathbb{R}$, repairing line 464 of Appendix B.1. -/
theorem isQuadPosSemidef_fin_two_iff (F : Matrix (Fin 2) (Fin 2) ℝ) :
    IsQuadPosSemidef F ↔ 0 ≤ F 0 0 ∧ 0 ≤ F 1 1 ∧ (F 0 1 + F 1 0) ^ 2 ≤ 4 * F 0 0 * F 1 1 := by
  have hform : ∀ v : Fin 2 → ℝ, dotProduct v (F.mulVec v) =
      F 0 0 * v 0 ^ 2 + (F 0 1 + F 1 0) * v 0 * v 1 + F 1 1 * v 1 ^ 2 := fun v ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  constructor
  · intro hq
    have h00 : 0 ≤ F 0 0 := by simpa [hform] using hq ![1, 0]
    have h11 : 0 ≤ F 1 1 := by simpa [hform] using hq ![0, 1]
    refine ⟨h00, h11, ?_⟩
    by_cases h0 : F 0 0 = 0
    · have hv := hq ![-(F 1 1 + 1), F 0 1 + F 1 0]
      rw [hform] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, zero_mul, zero_add] at hv
      nlinarith [sq_nonneg (F 0 1 + F 1 0)]
    · have hpos : 0 < F 0 0 := lt_of_le_of_ne h00 (Ne.symm h0)
      have hv := hq ![-(F 0 1 + F 1 0), 2 * F 0 0]
      rw [hform] at hv; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
      have hfactor : F 0 0 * (-(F 0 1 + F 1 0)) ^ 2 +
          (F 0 1 + F 1 0) * -(F 0 1 + F 1 0) * (2 * F 0 0) + F 1 1 * (2 * F 0 0) ^ 2 =
          F 0 0 * (4 * F 0 0 * F 1 1 - (F 0 1 + F 1 0) ^ 2) := by ring
      rw [hfactor] at hv; nlinarith
  · rintro ⟨h00, h11, hdisc⟩ v; rw [hform]
    by_cases h0 : F 0 0 = 0
    · rw [h0] at hdisc ⊢
      have hs : F 0 1 + F 1 0 = 0 := by nlinarith [sq_nonneg (F 0 1 + F 1 0)]
      rw [hs]; nlinarith [sq_nonneg (v 1)]
    · have hpos : 0 < F 0 0 := lt_of_le_of_ne h00 (Ne.symm h0)
      have hid : 4 * F 0 0 * (F 0 0 * v 0 ^ 2 + (F 0 1 + F 1 0) * v 0 * v 1 + F 1 1 * v 1 ^ 2) =
          (2 * F 0 0 * v 0 + (F 0 1 + F 1 0) * v 1) ^ 2 +
            (4 * F 0 0 * F 1 1 - (F 0 1 + F 1 0) ^ 2) * v 1 ^ 2 := by ring
      nlinarith [sq_nonneg (2 * F 0 0 * v 0 + (F 0 1 + F 1 0) * v 1), sq_nonneg (v 1)]

/-- Determinant gap between $F$ and its symmetric part $\frac{1}{2}(F + F^T)$ for $2 \times 2$
matrices: $\det(\frac{1}{2}(F + F^T)) = \det F - \frac{1}{4}(F_{01} - F_{10})^2$. -/
theorem det_symmPart_fin_two (F : Matrix (Fin 2) (Fin 2) ℝ) :
    ((1 / 2 : ℝ) • (F + F.transpose)).det = F.det - (F 0 1 - F 1 0) ^ 2 / 4 := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring

/-- Every $2 \times 2$ real matrix satisfying `IsQuadPosSemidef F` has nonnegative determinant
$0 \le \det F$. -/
theorem IsQuadPosSemidef.det_nonneg_fin_two {F : Matrix (Fin 2) (Fin 2) ℝ}
    (hF : IsQuadPosSemidef F) : 0 ≤ F.det := by
  obtain ⟨_, _, hdisc⟩ := (isQuadPosSemidef_fin_two_iff F).mp hF
  rw [Matrix.det_fin_two]; nlinarith [sq_nonneg (F 0 1 - F 1 0)]

/-- Explicit $2 \times 2$ Cauchy–Schwarz Determinants test for `combinedScoreFisherMatrix`
(Appendix B.1, lines 437–441). -/
theorem combinedScoreFisherMatrix_determinants_test {n : ℝ} {I : Fin 3 → Set ℝ}
    {dS : Fin 3 → ℝ → Fin 2 → ℝ} {f₂ : ℝ → ℝ} (hn : 0 ≤ n) (hf₂ : ∀ x, 0 ≤ f₂ x)
    (hint : ∀ j : Fin 3, ∀ r c : Fin 2,
      IntegrableOn (fun x ↦ dS j x r * dS j x c * f₂ x) (I j) volume) :
    let F := combinedScoreFisherMatrix n I dS f₂
    0 ≤ F 0 0 ∧ 0 ≤ F 1 1 ∧ (F 0 1) ^ 2 ≤ F 0 0 * F 1 1 := by
  intro F
  have hpsd : F.PosSemidef := posSemidef_combinedScoreFisherMatrix hn hf₂ hint
  have hsymm : F 1 0 = F 0 1 :=
    congr_fun (congr_fun (isSymm_combinedScoreFisherMatrix n I dS f₂) 0) 1
  obtain ⟨h00, h11, hdisc⟩ := (isQuadPosSemidef_fin_two_iff F).mp
    ((isQuadPosSemidef_of_isSymm_iff (isSymm_combinedScoreFisherMatrix n I dS f₂)).mpr hpsd)
  rw [hsymm] at hdisc; exact ⟨h00, h11, by linarith⟩

/-- Explicit $2 \times 2$ Pivot test for `combinedScoreFisherMatrix` (Appendix B.1, line 442). -/
theorem combinedScoreFisherMatrix_pivot_test {n : ℝ} {I : Fin 3 → Set ℝ}
    {dS : Fin 3 → ℝ → Fin 2 → ℝ} {f₂ : ℝ → ℝ} (hn : 0 ≤ n) (hf₂ : ∀ x, 0 ≤ f₂ x)
    (hint : ∀ j : Fin 3, ∀ r c : Fin 2,
      IntegrableOn (fun x ↦ dS j x r * dS j x c * f₂ x) (I j) volume) :
    let F := combinedScoreFisherMatrix n I dS f₂
    0 ≤ F 0 0 ∧ 0 ≤ (F 0 0)⁻¹ * (F 0 0 * F 1 1 - (F 0 1) ^ 2) := by
  intro F; obtain ⟨h00, _, hcs⟩ := combinedScoreFisherMatrix_determinants_test hn hf₂ hint
  exact ⟨h00, mul_nonneg (inv_nonneg.mpr h00) (sub_nonneg.mpr hcs)⟩

/-- Positive diagonal entries imply strictly positive trace $\mathrm{tr}(F) > 0$ for $d > 0$
(Appendix B.1, line 464). -/
theorem trace_pos_of_diag_pos {d : ℕ} [NeZero d] {F : Matrix (Fin d) (Fin d) ℝ}
    (hdiag : ∀ i : Fin d, 0 < F i i) : 0 < F.trace :=
  Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty

/-- Symmetric spectral summary (Appendix B.1, line 464): for a symmetric real matrix
`hF : F.IsHermitian`, $\mathrm{tr}(F)$ is the sum of its eigenvalues, $\det F$ is the product of
its eigenvalues, and `F.PosDef` holds iff every eigenvalue is strictly positive. -/
theorem isHermitian_trace_det_posDef_eigenvalues {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsHermitian) :
    F.trace = ∑ i : Fin d, hF.eigenvalues i ∧
      F.det = ∏ i : Fin d, hF.eigenvalues i ∧
      (F.PosDef ↔ ∀ i : Fin d, 0 < hF.eigenvalues i) :=
  ⟨hF.trace_eq_sum_eigenvalues, hF.det_eq_prod_eigenvalues, hF.posDef_iff_eigenvalues_pos⟩

/-- Lower-triangular $2 \times 2$ determinant formula when $F_{01} = 0$ (matching
$E_{\mu\sigma} = 0$ in Equation `\eqref{Esmsgq}`). -/
theorem det_fin_two_of_upper_zero {F : Matrix (Fin 2) (Fin 2) ℝ} (h01 : F 0 1 = 0) :
    F.det = F 0 0 * F 1 1 := by rw [Matrix.det_fin_two, h01, zero_mul, sub_zero]

/-- Block-lower-triangular $3 \times 3$ determinant formula when $F_{01} = 0$ and $F_{02} = 0$
(matching $E_{\mu\sigma} = E_{\mu\alpha} = 0$ in Equations `\eqref{musigmaalphaFlogq}`,
`\eqref{Esmsgq}`, and `\eqref{Esmalq}`). -/
theorem det_fin_three_of_first_row_zero {F : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : F 0 1 = 0) (h02 : F 0 2 = 0) :
    F.det = F 0 0 * (F 1 1 * F 2 2 - F 1 2 * F 2 1) := by
  rw [Matrix.det_fin_three, h01, h02]; ring

end AppendixB1

end Papers.arxiv_2102_03262
