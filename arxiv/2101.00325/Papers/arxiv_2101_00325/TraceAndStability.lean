module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, "Faster Stochastic Trace
   Estimation with a Chebyshev Product Identity", arXiv:2101.00325,
   https://arxiv.org/abs/2101.00325. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Papers.arxiv_2101_00325.ChebyshevBasis

/-!
# Spectral Trace, Hutchinson Estimation, Local Stability Bounds, and Witnesses

Formalization of Sections 1, 3.1, and 4 of Eric Hallman, *Faster Stochastic Trace Estimation
with a Chebyshev Product Identity* (`arXiv:2101.00325`):

1. **Spectral trace identity and Hutchinson stochastic trace estimation**:
   proves Equation (1), $\mathrm{tr}(f(A)) = \sum_{i=1}^d f(\lambda_i)$
   (`trace_cfc_eq_sum_eigenvalues`, `trace_aeval_eq_sum_eigenvalues`), links `z ⬝ᵥ (A *ᵥ z)` to
   `ProbabilityTheory.hutchinsonEst` and `ProbabilityTheory.hutchinsonSampleEst`, proves
   unbiasedness and matvec savings ($m \lceil n / 2 \rceil < m n$) for single-sample and $m$-sample
   Rademacher Hutchinson estimators in both bases, and derives the Hanson–Wright concentration
   bound for the $m$-sample two-sided Chebyshev estimator.
2. **Local rounding perturbation bounds (Subsection 3.1)**: proves the Euclidean Cauchy–Schwarz
   bound $|u \cdot v| \le \|u\|_2 \|v\|_2$, defines
   $\mathrm{fl}(u \cdot v) = \sum_i u_i v_i (1 + \delta_i)$, and bounds rounding perturbations of
   $2 (z_j \cdot z_j) - \zeta_0$ and $2 (z_{j-1} \cdot z_j) - \zeta_1$ (including outer
   subtraction roundoff).
3. **Concrete non-vacuity witnesses (Section 4)**: constructs a non-zero symmetric $2 \times 2$
   matrix with spectrum in $[-1, 1]$, verifies degree-4 two-sided vs. one-sided exactness with
   $2 < 4$ matvecs in both bases, and constructs a nontrivial Rademacher probability space
   witness for unbiasedness and the spectral trace formula.

## Main declarations

* `trace_cfc_eq_sum_eigenvalues`, `trace_aeval_eq_sum_eigenvalues`: Equation (1) spectral trace
  identities via the Hermitian continuous functional calculus.
* `hutchinsonEst_eq_dotProduct_mulVec`, `twoSidedStandardHutchinsonEst`,
  `twoSidedChebyshevHutchinsonEst`: two-sided $m$-sample Hutchinson estimators.
* `integral_twoSidedStandardHutchinsonEst_eq_trace_rademacher`,
  `integral_twoSidedChebyshevHutchinsonEst_eq_trace_rademacher`,
  `measureReal_abs_twoSidedChebyshevHutchinsonEst_sub_trace_ge_le_rademacher`: $m$-sample
  unbiasedness and Hanson–Wright concentration.
* `flDotProduct`, `chebyshevEvenTerm_perturbation_bound`, `chebyshevOddTerm_perturbation_bound`,
  `fl_chebyshevEvenTerm_perturbation_bound`, `fl_chebyshevOddTerm_perturbation_bound`,
  `fl_chebyshevEvenTerm_full_perturbation_bound`: Subsection 3.1 rounding bounds.
* `sampleSymmMatrix`, `sampleSymmMatrix_spectrum_subset_Icc`, `exists_nontrivial_twoSided_witness`,
  `exists_nontrivial_twoSided_hutchinson_witness`: Section 4 non-vacuity witnesses.

## Source correspondence

* `ex_article.tex` (`arXiv:2101.00325`): Section 1 (Equation (1.1),
  lines 60–62; Equation (1.2), lines 64–66), Subsection 3.1 (lines 150–152), and Section 4
  (lines 153–161).

## Formalization Notes

* In Equation (1.2) (line 65 of `ex_article.tex`), the summand is printed as
  `(z^{(i)})^T f(A) z_i` with `z^{(i)}` written as `z_i` in the right factor; both factors
  refer to the `i`-th probing vector `z^{(i)}`.
-/

public section

namespace Papers.arxiv_2101_00325

open MeasureTheory Matrix Polynomial ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-! ### 1. Spectral trace identity and Hutchinson stochastic trace estimation -/

/-- A real symmetric matrix is Hermitian. -/
theorem isHermitian_of_isSymm {d : Type*} {A : Matrix d d ℝ} (hA : A.IsSymm) : A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA

section HutchinsonIntegration

variable {d Ω : Type*} [Fintype d]

/-- Express `ProbabilityTheory.hutchinsonEst A X ω` as the matrix-vector quadratic form
`(fun i ↦ X i ω) ⬝ᵥ (A *ᵥ fun i ↦ X i ω)`. -/
theorem hutchinsonEst_eq_dotProduct_mulVec (A : Matrix d d ℝ) (X : d → Ω → ℝ) (ω : Ω) :
    ProbabilityTheory.hutchinsonEst A X ω = (fun i ↦ X i ω) ⬝ᵥ (A *ᵥ fun i ↦ X i ω) := by
  rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Multi-sample Hutchinson trace estimator for a standard-basis polynomial of degree bound `n`
evaluated via `twoSidedStandardEval`. -/
noncomputable def twoSidedStandardHutchinsonEst (A : Matrix d d ℝ) (n : ℕ) (α : ℕ → ℝ) (m : ℕ)
    (X : Fin m → d → Ω → ℝ) (ω : Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ q : Fin m, twoSidedStandardEval A (fun i ↦ X q i ω) n α

/-- Definitional unfolding of `twoSidedStandardHutchinsonEst`. -/
lemma twoSidedStandardHutchinsonEst_def (A : Matrix d d ℝ) (n : ℕ) (α : ℕ → ℝ) (m : ℕ)
    (X : Fin m → d → Ω → ℝ) (ω : Ω) :
    twoSidedStandardHutchinsonEst A n α m X ω =
      (m : ℝ)⁻¹ * ∑ q : Fin m, twoSidedStandardEval A (fun i ↦ X q i ω) n α := by rfl

/-- Multi-sample Hutchinson trace estimator for a Chebyshev-basis polynomial of degree bound `n`
evaluated via `twoSidedChebyshevEval`. -/
noncomputable def twoSidedChebyshevHutchinsonEst (A : Matrix d d ℝ) (n : ℕ) (α : ℕ → ℝ) (m : ℕ)
    (X : Fin m → d → Ω → ℝ) (ω : Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ q : Fin m, twoSidedChebyshevEval A (fun i ↦ X q i ω) n α

/-- Definitional unfolding of `twoSidedChebyshevHutchinsonEst`. -/
lemma twoSidedChebyshevHutchinsonEst_def (A : Matrix d d ℝ) (n : ℕ) (α : ℕ → ℝ) (m : ℕ)
    (X : Fin m → d → Ω → ℝ) (ω : Ω) :
    twoSidedChebyshevHutchinsonEst A n α m X ω =
      (m : ℝ)⁻¹ * ∑ q : Fin m, twoSidedChebyshevEval A (fun i ↦ X q i ω) n α := by rfl

/-- Total matrix-vector product count across `m` Hutchinson sample evaluations using two-sided
evaluation of a degree-`n` polynomial. -/
def hutchinsonTwoSidedMatvecs (m n : ℕ) : ℕ := m * ceilHalf n

/-- Total matrix-vector product count across `m` Hutchinson sample evaluations using one-sided
evaluation of a degree-`n` polynomial. -/
def hutchinsonOneSidedMatvecs (m n : ℕ) : ℕ := m * n

/-- Definitional unfolding of `hutchinsonTwoSidedMatvecs`. -/
lemma hutchinsonTwoSidedMatvecs_def (m n : ℕ) :
    hutchinsonTwoSidedMatvecs m n = m * ceilHalf n := by rfl

/-- Definitional unfolding of `hutchinsonOneSidedMatvecs`. -/
lemma hutchinsonOneSidedMatvecs_def (m n : ℕ) :
    hutchinsonOneSidedMatvecs m n = m * n := by rfl

/-- For `1 ≤ m` and `2 ≤ n`, two-sided Hutchinson trace estimation uses strictly fewer
matrix-vector products than one-sided evaluation. -/
theorem hutchinsonTwoSidedMatvecs_lt {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    hutchinsonTwoSidedMatvecs m n < hutchinsonOneSidedMatvecs m n := by
  rw [hutchinsonTwoSidedMatvecs_def, hutchinsonOneSidedMatvecs_def]
  exact Nat.mul_lt_mul_of_pos_left (ceilHalf_lt hn) hm

section SpectralTraceAndExactness

/-- **Spectral trace formula (Equation (1))**: for any symmetric matrix `A : Matrix d d ℝ` and
function `f : ℝ → ℝ`, $\mathrm{tr}(f(A)) = \sum_{i=1}^d f(\lambda_i)$ where $\lambda_i$ are the
eigenvalues of `A`. -/
theorem trace_cfc_eq_sum_eigenvalues [DecidableEq d] {A : Matrix d d ℝ} (hA : A.IsSymm)
    (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i : d, f ((isHermitian_of_isSymm hA).eigenvalues i) := by
  have hH := isHermitian_of_isSymm hA
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Function.comp_def]

/-- **Polynomial spectral trace formula**: for any symmetric matrix `A : Matrix d d ℝ` and
polynomial `p : ℝ[X]`, $\mathrm{tr}(p(A)) = \sum_{i=1}^d p(\lambda_i)$. -/
theorem trace_aeval_eq_sum_eigenvalues [DecidableEq d] {A : Matrix d d ℝ} (hA : A.IsSymm)
    (p : ℝ[X]) :
    (Polynomial.aeval A p).trace =
      ∑ i : d, p.eval ((isHermitian_of_isSymm hA).eigenvalues i) := by
  have hH := isHermitian_of_isSymm hA
  rw [← cfc_polynomial p A (ha := hH.isSelfAdjoint)]
  exact trace_cfc_eq_sum_eigenvalues hA (fun x ↦ p.eval x)

/-- For symmetric `A` and any polynomial `p` of degree at most `n`, the `m`-sample Hutchinson
estimator using `twoSidedStandardEval` coincides identically with
`ProbabilityTheory.hutchinsonSampleEst (Polynomial.aeval A p) m X ω`. -/
theorem twoSidedStandardHutchinsonEst_eq [DecidableEq d] {A : Matrix d d ℝ} (hA : A.IsSymm)
    {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (m : ℕ) (X : Fin m → d → Ω → ℝ) (ω : Ω) :
    twoSidedStandardHutchinsonEst A n p.coeff m X ω =
      ProbabilityTheory.hutchinsonSampleEst (Polynomial.aeval A p) m X ω := by
  rw [twoSidedStandardHutchinsonEst_def, ProbabilityTheory.hutchinsonSampleEst_def]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [twoSidedStandardEval_eq_dotProduct_aeval hA _ hp, hutchinsonEst_eq_dotProduct_mulVec]

/-- For symmetric `A`, degree bound `n`, and Chebyshev coefficients `α`, the `m`-sample
Hutchinson estimator using `twoSidedChebyshevEval` coincides identically with
`ProbabilityTheory.hutchinsonSampleEst (Polynomial.aeval A (chebyshevCombination n α)) m X ω`. -/
theorem twoSidedChebyshevHutchinsonEst_eq [DecidableEq d] {A : Matrix d d ℝ} (hA : A.IsSymm)
    (n : ℕ) (α : ℕ → ℝ) (m : ℕ) (X : Fin m → d → Ω → ℝ) (ω : Ω) :
    twoSidedChebyshevHutchinsonEst A n α m X ω =
      ProbabilityTheory.hutchinsonSampleEst
        (Polynomial.aeval A (chebyshevCombination n α)) m X ω := by
  rw [twoSidedChebyshevHutchinsonEst_def, ProbabilityTheory.hutchinsonSampleEst_def]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [twoSidedChebyshevEval_eq_dotProduct_aeval hA, hutchinsonEst_eq_dotProduct_mulVec]

/-- **Unbiasedness of two-sided standard-basis Hutchinson estimator**: for symmetric `A`,
polynomial `p` of degree at most `n`, and independent Rademacher probing coordinates `ε`,
$\mathbb{E}[\mathrm{twoSidedStandardEval}\; A\; \varepsilon\; n\; p.\mathrm{coeff}] =
\mathrm{tr}(p(A))$. -/
theorem integral_twoSidedStandardHutchinson_eq_trace_rademacher [DecidableEq d]
    [MeasurableSpace Ω] {P : Measure Ω} {A : Matrix d d ℝ} (hA : A.IsSymm) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) {ε : d → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, twoSidedStandardEval A (fun i ↦ ε i ω) n p.coeff ∂P =
      (Polynomial.aeval A p).trace := by
  have hfun : (fun ω ↦ twoSidedStandardEval A (fun i ↦ ε i ω) n p.coeff) =
      ProbabilityTheory.hutchinsonEst (Polynomial.aeval A p) ε := by
    funext ω
    rw [twoSidedStandardEval_eq_dotProduct_aeval hA _ hp, hutchinsonEst_eq_dotProduct_mulVec]
  rw [hfun]
  exact ProbabilityTheory.integral_hutchinsonEst_eq_trace_rademacher (Polynomial.aeval A p)
    hindep hε

/-- **Unbiasedness of two-sided Chebyshev Hutchinson estimator**: for symmetric `A`, degree
bound `n`, Chebyshev coefficients `α`, and independent Rademacher probing coordinates `ε`,
$\mathbb{E}[\mathrm{twoSidedChebyshevEval}\; A\; \varepsilon\; n\; \alpha] =
\mathrm{tr}\left(\sum_{k=0}^n \alpha_k T_k(A)\right)$. -/
theorem integral_twoSidedChebyshevHutchinson_eq_trace_rademacher [DecidableEq d]
    [MeasurableSpace Ω] {P : Measure Ω} {A : Matrix d d ℝ} (hA : A.IsSymm) (n : ℕ) (α : ℕ → ℝ)
    {ε : d → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, twoSidedChebyshevEval A (fun i ↦ ε i ω) n α ∂P =
      (Polynomial.aeval A (chebyshevCombination n α)).trace := by
  have hfun : (fun ω ↦ twoSidedChebyshevEval A (fun i ↦ ε i ω) n α) =
      ProbabilityTheory.hutchinsonEst (Polynomial.aeval A (chebyshevCombination n α)) ε := by
    funext ω
    rw [twoSidedChebyshevEval_eq_dotProduct_aeval hA, hutchinsonEst_eq_dotProduct_mulVec]
  rw [hfun]
  exact ProbabilityTheory.integral_hutchinsonEst_eq_trace_rademacher
    (Polynomial.aeval A (chebyshevCombination n α)) hindep hε

/-- Spectral eigenvalue expectation identity for single-sample Rademacher Hutchinson estimation
using two-sided standard-basis evaluation. -/
theorem integral_twoSidedStandardHutchinson_eq_sum_eigenvalues [DecidableEq d]
    [MeasurableSpace Ω] {P : Measure Ω} {A : Matrix d d ℝ} (hA : A.IsSymm) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) {ε : d → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, twoSidedStandardEval A (fun i ↦ ε i ω) n p.coeff ∂P =
      ∑ i : d, p.eval ((isHermitian_of_isSymm hA).eigenvalues i) := by
  rw [integral_twoSidedStandardHutchinson_eq_trace_rademacher hA hp hindep hε,
    trace_aeval_eq_sum_eigenvalues hA]

/-- Spectral eigenvalue expectation identity for single-sample Rademacher Hutchinson estimation
using two-sided Chebyshev evaluation. -/
theorem integral_twoSidedChebyshevHutchinson_eq_sum_eigenvalues [DecidableEq d]
    [MeasurableSpace Ω] {P : Measure Ω} {A : Matrix d d ℝ} (hA : A.IsSymm) (n : ℕ) (α : ℕ → ℝ)
    {ε : d → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, twoSidedChebyshevEval A (fun i ↦ ε i ω) n α ∂P =
      ∑ i : d,
        (chebyshevCombination n α).eval ((isHermitian_of_isSymm hA).eigenvalues i) := by
  rw [integral_twoSidedChebyshevHutchinson_eq_trace_rademacher hA n α hindep hε,
    trace_aeval_eq_sum_eigenvalues hA]

private lemma integrable_finset_sum_fun {ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha,
      MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_hutchinsonEst_rademacher [MeasurableSpace Ω] {P : Measure Ω}
    (M : Matrix d d ℝ) {ε : d → Ω → ℝ}
    (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    Integrable (ProbabilityTheory.hutchinsonEst M ε) P := by
  have hmem (i : d) : MemLp (ε i) 2 P :=
    (ProbabilityTheory.hasSubgaussianMGF_of_hasLaw_rademacherMeasure (hε i)).memLp 2
  have hquad : ProbabilityTheory.hutchinsonEst M ε =
      fun ω ↦ ∑ i : d, ∑ j : d, M i j * (ε i ω * ε j ω) := by
    funext ω
    rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  exact integrable_finset_sum_fun _ fun i _ ↦ integrable_finset_sum_fun _ fun j _ ↦
    ((hmem i).integrable_mul (hmem j)).const_mul (M i j)

/-- **Unbiasedness of $m$-sample two-sided standard-basis Hutchinson estimator**: for `0 < m`
and independent Rademacher probing vectors, the $m$-sample
average has expectation $\mathrm{tr}(p(A))$. -/
theorem integral_twoSidedStandardHutchinsonEst_eq_trace_rademacher [DecidableEq d]
    [MeasurableSpace Ω] {P : Measure Ω} {A : Matrix d d ℝ} (hA : A.IsSymm) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) {m : ℕ} (hm : 0 < m) {ε : Fin m → d → Ω → ℝ}
    (hindep : ∀ q, iIndepFun (ε q) P)
    (hε : ∀ q i, HasLaw (ε q i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, twoSidedStandardHutchinsonEst A n p.coeff m ε ω ∂P =
      (Polynomial.aeval A p).trace := by
  simp_rw [twoSidedStandardHutchinsonEst_eq hA hp, ProbabilityTheory.hutchinsonSampleEst_def]
  rw [MeasureTheory.integral_const_mul,
    integral_finset_sum_fun _ fun q _ ↦
      integrable_hutchinsonEst_rademacher (Polynomial.aeval A p) (hε q)]
  simp_rw [ProbabilityTheory.integral_hutchinsonEst_eq_trace_rademacher (Polynomial.aeval A p)
    (hindep _) (hε _)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

/-- **Unbiasedness of $m$-sample two-sided Chebyshev Hutchinson estimator**:
for `0 < m` and independent Rademacher probing vectors, the $m$-sample average has expectation
$\mathrm{tr}\left(\sum_{k=0}^n \alpha_k T_k(A)\right)$. -/
theorem integral_twoSidedChebyshevHutchinsonEst_eq_trace_rademacher [DecidableEq d]
    [MeasurableSpace Ω] {P : Measure Ω} {A : Matrix d d ℝ} (hA : A.IsSymm) (n : ℕ) (α : ℕ → ℝ)
    {m : ℕ} (hm : 0 < m) {ε : Fin m → d → Ω → ℝ} (hindep : ∀ q, iIndepFun (ε q) P)
    (hε : ∀ q i, HasLaw (ε q i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, twoSidedChebyshevHutchinsonEst A n α m ε ω ∂P =
      (Polynomial.aeval A (chebyshevCombination n α)).trace := by
  simp_rw [twoSidedChebyshevHutchinsonEst_eq hA, ProbabilityTheory.hutchinsonSampleEst_def]
  rw [MeasureTheory.integral_const_mul,
    integral_finset_sum_fun _ fun q _ ↦
      integrable_hutchinsonEst_rademacher (Polynomial.aeval A (chebyshevCombination n α)) (hε q)]
  simp_rw [ProbabilityTheory.integral_hutchinsonEst_eq_trace_rademacher
    (Polynomial.aeval A (chebyshevCombination n α)) (hindep _) (hε _)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

/-- Spectral eigenvalue expectation identity for the $m$-sample Rademacher two-sided Chebyshev
Hutchinson estimator. -/
theorem integral_twoSidedChebyshevHutchinsonEst_eq_sum_eigenvalues [DecidableEq d]
    [MeasurableSpace Ω] {P : Measure Ω} {A : Matrix d d ℝ} (hA : A.IsSymm) (n : ℕ) (α : ℕ → ℝ)
    {m : ℕ} (hm : 0 < m) {ε : Fin m → d → Ω → ℝ} (hindep : ∀ q, iIndepFun (ε q) P)
    (hε : ∀ q i, HasLaw (ε q i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, twoSidedChebyshevHutchinsonEst A n α m ε ω ∂P =
      ∑ i : d,
        (chebyshevCombination n α).eval ((isHermitian_of_isSymm hA).eigenvalues i) := by
  rw [integral_twoSidedChebyshevHutchinsonEst_eq_trace_rademacher hA n α hm hindep hε,
    trace_aeval_eq_sum_eigenvalues hA]

/-- **Hanson–Wright concentration for $m$-sample two-sided Chebyshev Hutchinson estimation**:
for symmetric `A`, `0 < m`, `0 ≤ t`, and i.i.d. Rademacher probing vectors `ε`, the deviation
tail of `twoSidedChebyshevHutchinsonEst` around $\mathrm{tr}(p_n(A))$ satisfies the exact
sub-gamma Hanson–Wright bound applied to $M = \sum_{k=0}^n \alpha_k T_k(A)$. -/
theorem measureReal_abs_twoSidedChebyshevHutchinsonEst_sub_trace_ge_le_rademacher
    [DecidableEq d] [MeasurableSpace Ω] {P : Measure Ω} {A : Matrix d d ℝ} (hA : A.IsSymm)
    (n : ℕ) (α : ℕ → ℝ) {m : ℕ} (hm : 0 < m) {ε : Fin m → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin m × d ↦ ε p.1 p.2) P)
    (hε : ∀ q i, HasLaw (ε q i) TauCeti.Probability.rademacherMeasure P) {t : ℝ} (ht : 0 ≤ t) :
    let M := Polynomial.aeval A (chebyshevCombination n α)
    P.real {ω | t ≤ |twoSidedChebyshevHutchinsonEst A n α m ε ω - M.trace|} ≤
      2 * Real.exp (-((m : ℝ) * t ^ 2) /
        (2 * (16 * (∑ i : d, ∑ j : d, M.offDiagPart i j ^ 2) + 4 * ‖M.offDiagPart‖ * t))) := by
  dsimp only
  simp_rw [twoSidedChebyshevHutchinsonEst_eq hA]
  exact ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_rademacher
    (Polynomial.aeval A (chebyshevCombination n α)) hm hindep hε ht

end SpectralTraceAndExactness

end HutchinsonIntegration

/-! ### 2. Local rounding error bounds (Subsection 3.1, Stability) -/

section StabilityBounds

variable {d : Type*} [Fintype d]

/-- Euclidean Cauchy–Schwarz bound for the coordinate dot product:
$|u \cdot v| \le \|u\|_2 \|v\|_2$. -/
theorem abs_dotProduct_le_euclideanNorm_mul (u v : d → ℝ) :
    |u ⬝ᵥ v| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hinner : @inner ℝ (EuclideanSpace ℝ d) _ (WithLp.toLp 2 v) (WithLp.toLp 2 u) =
      u ⬝ᵥ v := by
    rw [PiLp.inner_apply]
    simp [dotProduct]
  rw [← hinner, mul_comm]
  exact abs_real_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 u)

/-- Self dot product equals the squared Euclidean norm: $z \cdot z = \|z\|_2^2$. -/
theorem dotProduct_self_eq_euclideanNorm_sq (z : d → ℝ) :
    z ⬝ᵥ z = ‖WithLp.toLp 2 z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, sq]

/-- Floating-point dot product $\sum_i u_i v_i (1 + \delta_i)$ modeling coordinatewise
inner-product rounding errors $\delta_i$. -/
def flDotProduct (u v δ : d → ℝ) : ℝ :=
  ∑ i : d, u i * v i * (1 + δ i)

/-- Definitional unfolding of `flDotProduct`. -/
lemma flDotProduct_def (u v δ : d → ℝ) :
    flDotProduct u v δ = ∑ i : d, u i * v i * (1 + δ i) := by rfl

/-- Triangle inequality for the coordinate dot product: $|u \cdot v| \le |u| \cdot |v|$. -/
theorem abs_dotProduct_le_abs_dotProduct (u v : d → ℝ) :
    |u ⬝ᵥ v| ≤ (fun i ↦ |u i|) ⬝ᵥ (fun i ↦ |v i|) := by
  rw [dotProduct, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ abs_mul (u i) (v i)

/-- Euclidean Cauchy–Schwarz bound for absolute-value dot products:
$|u| \cdot |v| \le \|u\|_2 \|v\|_2$. -/
theorem abs_dotProduct_abs_le_euclideanNorm_mul (u v : d → ℝ) :
    (fun i ↦ |u i|) ⬝ᵥ (fun i ↦ |v i|) ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hnorm (w : d → ℝ) : ‖WithLp.toLp 2 (fun i ↦ |w i|)‖ = ‖WithLp.toLp 2 w‖ := by
    simp [PiLp.norm_eq_of_L2]
  exact (le_abs_self _).trans
    ((abs_dotProduct_le_euclideanNorm_mul (fun i ↦ |u i|) (fun i ↦ |v i|)).trans_eq
      (by rw [hnorm, hnorm]))

/-- Floating-point dot-product error bound: if $|\delta_i| \le \varepsilon$ for every index `i`,
then $|\mathrm{fl}(u \cdot v) - u \cdot v| \le \varepsilon \|u\|_2 \|v\|_2$. -/
theorem abs_flDotProduct_sub_le (u v : d → ℝ) {δ : d → ℝ} {ε : ℝ}
    (hδ : ∀ i, |δ i| ≤ ε) :
    |flDotProduct u v δ - u ⬝ᵥ v| ≤ ε * (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) := by
  have hdiff : flDotProduct u v δ - u ⬝ᵥ v = ∑ i : d, (u i * v i) * δ i := by
    rw [flDotProduct_def, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]
  calc |∑ i : d, (u i * v i) * δ i|
      ≤ ∑ i : d, |(u i * v i) * δ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : d, (|u i| * |v i|) * |δ i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_mul]
    _ ≤ ∑ i : d, (|u i| * |v i|) * ε := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hδ i) (by positivity)
    _ = ε * ((fun i ↦ |u i|) ⬝ᵥ (fun i ↦ |v i|)) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ε * (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) := by
        by_cases hε : 0 ≤ ε
        · exact mul_le_mul_of_nonneg_left (abs_dotProduct_abs_le_euclideanNorm_mul u v) hε
        · have : IsEmpty d := ⟨fun i ↦ hε ((abs_nonneg (δ i)).trans (hδ i))⟩
          simp [PiLp.norm_eq_of_L2]

/-- Floating-point self-dot-product error bound: if $|\delta_i| \le \varepsilon$ for every `i`,
then $|\mathrm{fl}(z \cdot z) - z \cdot z| \le \varepsilon \|z\|_2^2$. -/
theorem abs_flDotProduct_self_sub_le (z : d → ℝ) {δ : d → ℝ} {ε : ℝ}
    (hδ : ∀ i, |δ i| ≤ ε) :
    |flDotProduct z z δ - z ⬝ᵥ z| ≤ ε * ‖WithLp.toLp 2 z‖ ^ 2 :=
  (abs_flDotProduct_sub_le z z hδ).trans_eq (by ring)

/-- Local perturbation bound for the even Chebyshev quadratic-form update
$2 (z_j \cdot z_j) - \zeta_0$ with $\zeta_0 = z_0 \cdot z_0$ (Subsection 3.1). -/
theorem chebyshevEvenTerm_perturbation_bound (z₀ zⱼ : d → ℝ) (uHat ζ₀Hat ε : ℝ)
    (hu : |uHat - zⱼ ⬝ᵥ zⱼ| ≤ ε * ‖WithLp.toLp 2 zⱼ‖ ^ 2)
    (hζ : |ζ₀Hat - z₀ ⬝ᵥ z₀| ≤ ε * |z₀ ⬝ᵥ z₀|) :
    let ζ₀ := z₀ ⬝ᵥ z₀
    |(2 * uHat - ζ₀Hat) - (2 * (zⱼ ⬝ᵥ zⱼ) - ζ₀)| ≤
      ε * (2 * ‖WithLp.toLp 2 zⱼ‖ ^ 2 + |ζ₀|) := by
  dsimp only
  have hsplit : (2 * uHat - ζ₀Hat) - (2 * (zⱼ ⬝ᵥ zⱼ) - z₀ ⬝ᵥ z₀) =
      2 * (uHat - zⱼ ⬝ᵥ zⱼ) - (ζ₀Hat - z₀ ⬝ᵥ z₀) := by ring
  have h2 : |2 * (uHat - zⱼ ⬝ᵥ zⱼ)| = 2 * |uHat - zⱼ ⬝ᵥ zⱼ| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub (2 * (uHat - zⱼ ⬝ᵥ zⱼ)) (ζ₀Hat - z₀ ⬝ᵥ z₀)
  rw [hsplit]
  linarith

/-- Local perturbation bound for the odd Chebyshev quadratic-form update
$2 (z_{j-1} \cdot z_j) - \zeta_1$ with $\zeta_1 = z_0 \cdot (A z_0)$ (Subsection 3.1). -/
theorem chebyshevOddTerm_perturbation_bound (A : Matrix d d ℝ) (z₀ zPrev zCurr : d → ℝ)
    (vHat ζ₁Hat ε : ℝ)
    (hv : |vHat - zPrev ⬝ᵥ zCurr| ≤ ε * (‖WithLp.toLp 2 zPrev‖ * ‖WithLp.toLp 2 zCurr‖))
    (hζ : |ζ₁Hat - z₀ ⬝ᵥ (A *ᵥ z₀)| ≤ ε * |z₀ ⬝ᵥ (A *ᵥ z₀)|) :
    let ζ₁ := z₀ ⬝ᵥ (A *ᵥ z₀)
    |(2 * vHat - ζ₁Hat) - (2 * (zPrev ⬝ᵥ zCurr) - ζ₁)| ≤
      ε * (2 * (‖WithLp.toLp 2 zPrev‖ * ‖WithLp.toLp 2 zCurr‖) + |ζ₁|) := by
  dsimp only
  have hsplit : (2 * vHat - ζ₁Hat) - (2 * (zPrev ⬝ᵥ zCurr) - z₀ ⬝ᵥ (A *ᵥ z₀)) =
      2 * (vHat - zPrev ⬝ᵥ zCurr) - (ζ₁Hat - z₀ ⬝ᵥ (A *ᵥ z₀)) := by ring
  have h2 : |2 * (vHat - zPrev ⬝ᵥ zCurr)| = 2 * |vHat - zPrev ⬝ᵥ zCurr| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub (2 * (vHat - zPrev ⬝ᵥ zCurr)) (ζ₁Hat - z₀ ⬝ᵥ (A *ᵥ z₀))
  rw [hsplit]
  linarith

/-- Floating-point perturbation bound for the even Chebyshev update
$2 \mathrm{fl}(z_j \cdot z_j) - \mathrm{fl}(\zeta_0)$ with $\zeta_0 = z_0 \cdot z_0$. -/
theorem fl_chebyshevEvenTerm_perturbation_bound (z₀ zⱼ δ₁ δ₀ : d → ℝ) (ε : ℝ)
    (hδ₁ : ∀ i, |δ₁ i| ≤ ε) (hδ₀ : ∀ i, |δ₀ i| ≤ ε) :
    let ζ₀ := z₀ ⬝ᵥ z₀
    |(2 * flDotProduct zⱼ zⱼ δ₁ - flDotProduct z₀ z₀ δ₀) - (2 * (zⱼ ⬝ᵥ zⱼ) - ζ₀)| ≤
      ε * (2 * ‖WithLp.toLp 2 zⱼ‖ ^ 2 + |ζ₀|) := by
  dsimp only
  have hζ₀ : |flDotProduct z₀ z₀ δ₀ - z₀ ⬝ᵥ z₀| ≤ ε * |z₀ ⬝ᵥ z₀| := by
    have hnonneg : 0 ≤ z₀ ⬝ᵥ z₀ := by rw [dotProduct_self_eq_euclideanNorm_sq]; positivity
    exact (abs_flDotProduct_self_sub_le z₀ hδ₀).trans_eq
      (by rw [← dotProduct_self_eq_euclideanNorm_sq, abs_of_nonneg hnonneg])
  exact chebyshevEvenTerm_perturbation_bound z₀ zⱼ _ _ ε
    (abs_flDotProduct_self_sub_le zⱼ hδ₁) hζ₀

/-- Floating-point perturbation bound for the odd Chebyshev update
$2 \mathrm{fl}(z_{j-1} \cdot z_j) - \mathrm{fl}(\zeta_1)$ with $\zeta_1 = z_0 \cdot (A z_0)$. -/
theorem fl_chebyshevOddTerm_perturbation_bound (A : Matrix d d ℝ) (z₀ zPrev zCurr δ₁ δ₀ : d → ℝ)
    (ε : ℝ) (hδ₁ : ∀ i, |δ₁ i| ≤ ε) (hδ₀ : ∀ i, |δ₀ i| ≤ ε) :
    let ζ₁ := z₀ ⬝ᵥ (A *ᵥ z₀)
    |(2 * flDotProduct zPrev zCurr δ₁ - flDotProduct z₀ (A *ᵥ z₀) δ₀) -
        (2 * (zPrev ⬝ᵥ zCurr) - ζ₁)| ≤
      ε * (2 * (‖WithLp.toLp 2 zPrev‖ * ‖WithLp.toLp 2 zCurr‖) +
        ‖WithLp.toLp 2 z₀‖ * ‖WithLp.toLp 2 (A *ᵥ z₀)‖) := by
  dsimp only
  have hsplit : (2 * flDotProduct zPrev zCurr δ₁ - flDotProduct z₀ (A *ᵥ z₀) δ₀) -
      (2 * (zPrev ⬝ᵥ zCurr) - z₀ ⬝ᵥ (A *ᵥ z₀)) =
      2 * (flDotProduct zPrev zCurr δ₁ - zPrev ⬝ᵥ zCurr) -
        (flDotProduct z₀ (A *ᵥ z₀) δ₀ - z₀ ⬝ᵥ (A *ᵥ z₀)) := by ring
  have h2 : |2 * (flDotProduct zPrev zCurr δ₁ - zPrev ⬝ᵥ zCurr)| =
      2 * |flDotProduct zPrev zCurr δ₁ - zPrev ⬝ᵥ zCurr| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub (2 * (flDotProduct zPrev zCurr δ₁ - zPrev ⬝ᵥ zCurr))
    (flDotProduct z₀ (A *ᵥ z₀) δ₀ - z₀ ⬝ᵥ (A *ᵥ z₀))
  have hb1 := abs_flDotProduct_sub_le zPrev zCurr hδ₁
  have hb0 := abs_flDotProduct_sub_le z₀ (A *ᵥ z₀) hδ₀
  rw [hsplit]
  linarith

/-- Full floating-point perturbation bound for the even Chebyshev update including the outer
subtraction roundoff factor `(1 + δSub)` (Subsection 3.1). -/
theorem fl_chebyshevEvenTerm_full_perturbation_bound (z₀ zⱼ δ₁ δ₀ : d → ℝ) (δSub ε : ℝ)
    (hδ₁ : ∀ i, |δ₁ i| ≤ ε) (hδ₀ : ∀ i, |δ₀ i| ≤ ε) (hδSub : |δSub| ≤ ε) :
    let ζ₀ := z₀ ⬝ᵥ z₀
    |(2 * flDotProduct zⱼ zⱼ δ₁ - flDotProduct z₀ z₀ δ₀) * (1 + δSub) -
        (2 * (zⱼ ⬝ᵥ zⱼ) - ζ₀)| ≤
      (2 * ε + ε ^ 2) * (2 * ‖WithLp.toLp 2 zⱼ‖ ^ 2 + |ζ₀|) := by
  dsimp only
  set tHat := 2 * flDotProduct zⱼ zⱼ δ₁ - flDotProduct z₀ z₀ δ₀
  set t := 2 * (zⱼ ⬝ᵥ zⱼ) - z₀ ⬝ᵥ z₀
  set B := 2 * ‖WithLp.toLp 2 zⱼ‖ ^ 2 + |z₀ ⬝ᵥ z₀|
  have hB : 0 ≤ B := by positivity
  have hε : 0 ≤ ε := (abs_nonneg δSub).trans hδSub
  have ht_le : |t| ≤ B := by
    have htri := abs_sub (2 * (zⱼ ⬝ᵥ zⱼ)) (z₀ ⬝ᵥ z₀)
    have h2 : |2 * (zⱼ ⬝ᵥ zⱼ)| = 2 * |zⱼ ⬝ᵥ zⱼ| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnonneg : 0 ≤ zⱼ ⬝ᵥ zⱼ := by rw [dotProduct_self_eq_euclideanNorm_sq]; positivity
    have habs : |zⱼ ⬝ᵥ zⱼ| = ‖WithLp.toLp 2 zⱼ‖ ^ 2 := by
      rw [abs_of_nonneg hnonneg, dotProduct_self_eq_euclideanNorm_sq]
    linarith
  have hdiff : |tHat - t| ≤ ε * B :=
    fl_chebyshevEvenTerm_perturbation_bound z₀ zⱼ δ₁ δ₀ ε hδ₁ hδ₀
  have htHat_le : |tHat| ≤ (1 + ε) * B := by
    have htri := abs_add_le (tHat - t) t
    have heq : (tHat - t) + t = tHat := by ring
    rw [heq] at htri
    linarith
  have hdecomp : tHat * (1 + δSub) - t = (tHat - t) + tHat * δSub := by ring
  have htri2 := abs_add_le (tHat - t) (tHat * δSub)
  have hmul : |tHat * δSub| ≤ ((1 + ε) * B) * ε := by
    rw [abs_mul]
    exact mul_le_mul htHat_le hδSub (abs_nonneg δSub) (by positivity)
  rw [hdecomp]
  linarith

end StabilityBounds

/-! ### 3. Concrete non-vacuity and sanity-check witnesses -/

section NonVacuityWitness

/-- Explicit non-zero symmetric $2 \times 2$ matrix with eigenvalues
$\pm 1 / \sqrt{2} \in [-1, 1]$. -/
noncomputable def sampleSymmMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 / 2 else if i = 1 ∧ j = 1 then -(1 / 2) else 1 / 2

/-- `sampleSymmMatrix` is symmetric. -/
theorem sampleSymmMatrix_isSymm : sampleSymmMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sampleSymmMatrix]

/-- `sampleSymmMatrix` is non-zero. -/
theorem sampleSymmMatrix_ne_zero : sampleSymmMatrix ≠ 0 := by
  intro h
  have h00 : sampleSymmMatrix 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congrFun (congrFun h 0) 0
  simp [sampleSymmMatrix] at h00

/-- Every real eigenvalue of `sampleSymmMatrix` lies in $[-1, 1]$ (its eigenvalues are
$\pm 1 / \sqrt{2}$ since $A_0^2 = \frac{1}{2} I$). -/
theorem sampleSymmMatrix_spectrum_subset_Icc :
    spectrum ℝ sampleSymmMatrix ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro lam hlam
  have hsq : sampleSymmMatrix ^ 2 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sampleSymmMatrix, sq, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hlam2 : lam ^ 2 ∈ spectrum ℝ ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    hsq ▸ spectrum.pow_mem_pow sampleSymmMatrix 2 hlam
  have hsq_eq : lam ^ 2 = 1 / 2 := by
    by_contra hne
    have hsub : lam ^ 2 - 1 / 2 ≠ 0 := sub_ne_zero.mpr hne
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← sub_smul] at hlam2
    exact hlam2 (isUnit_iff_exists_inv.mpr ⟨(lam ^ 2 - 1 / 2)⁻¹ • 1, by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hsub, one_smul, one_mul]⟩)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Concrete non-vacuity witness showing that two-sided Chebyshev and standard evaluations match
$z_0^{\mathsf{T}} p_4(A_0) z_0$ identically for degree $n = 4$ on a non-zero symmetric matrix
while requiring only $2 = \lceil 4 / 2 \rceil < 4$ matrix-vector products. -/
theorem exists_nontrivial_twoSided_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (z₀ : Fin 2 → ℝ) (α : ℕ → ℝ),
      A.IsSymm ∧ A ≠ 0 ∧ z₀ ≠ 0 ∧
        twoSidedChebyshevEval A z₀ 4 α =
          z₀ ⬝ᵥ ((Polynomial.aeval A (chebyshevCombination 4 α)) *ᵥ z₀) ∧
        twoSidedChebyshevMatvecs A z₀ 4 α = 2 ∧
        twoSidedChebyshevMatvecs A z₀ 4 α < oneSidedMatvecs 4 ∧
        twoSidedStandardEval A z₀ 4 α =
          z₀ ⬝ᵥ ((Polynomial.aeval A (standardCombination 4 α)) *ᵥ z₀) ∧
        twoSidedStandardMatvecs A z₀ 4 α = 2 ∧
        twoSidedStandardMatvecs A z₀ 4 α < oneSidedMatvecs 4 := by
  refine ⟨sampleSymmMatrix, ![1, 2], fun k ↦ (k + 1 : ℝ),
    sampleSymmMatrix_isSymm, sampleSymmMatrix_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 : (![1, 2] : Fin 2 → ℝ) 0 = 0 := congrFun h 0; simp at h0
  · exact twoSidedChebyshevEval_eq_dotProduct_aeval sampleSymmMatrix_isSymm ![1, 2] 4 _
  · rw [twoSidedChebyshevMatvecs_eq_ceilHalf, ceilHalf_def]
  · exact twoSidedChebyshevMatvecs_lt_oneSidedMatvecs sampleSymmMatrix ![1, 2] (by norm_num) _
  · exact twoSidedStandardEval_eq_dotProduct_aeval_combination sampleSymmMatrix_isSymm ![1, 2] 4 _
  · rw [twoSidedStandardMatvecs_eq_ceilHalf, ceilHalf_def]
  · exact twoSidedStandardMatvecs_lt_oneSidedMatvecs sampleSymmMatrix ![1, 2] (by norm_num) _

/-- Concrete non-vacuity witness on a non-trivial probability space `(Ω, P)` with non-zero
symmetric $2 \times 2$ matrix `A` and independent Rademacher coordinates `ε : Fin 2 → Ω → ℝ`,
verifying joint satisfiability of `integral_twoSidedChebyshevHutchinson_eq_trace_rademacher` and
`trace_aeval_eq_sum_eigenvalues`. -/
theorem exists_nontrivial_twoSided_hutchinson_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : Fin 2 → Ω → ℝ),
      IsProbabilityMeasure P ∧ ∃ (hA : A.IsSymm), A ≠ 0 ∧
        iIndepFun ε P ∧ (∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) ∧
        (∀ (n : ℕ) (α : ℕ → ℝ),
          ∫ ω, twoSidedChebyshevEval A (fun i ↦ ε i ω) n α ∂P =
            (Polynomial.aeval A (chebyshevCombination n α)).trace) ∧
        (∀ (n : ℕ) (α : ℕ → ℝ),
          (Polynomial.aeval A (chebyshevCombination n α)).trace =
            ∑ i : Fin 2,
              (chebyshevCombination n α).eval ((isHermitian_of_isSymm hA).eigenvalues i)) := by
  rcases ProbabilityTheory.exists_nontrivial_hansonWright_and_hutchinson_witness with
    ⟨Ω, instM, instN, P, A, ε, hP, hA, hAne, _, hindep, hε, _, _⟩
  exact ⟨Ω, instM, instN, P, A, ε, hP, hA, hAne, hindep, hε,
    fun n α ↦ integral_twoSidedChebyshevHutchinson_eq_trace_rademacher hA n α hindep hε,
    fun n α ↦ trace_aeval_eq_sum_eigenvalues hA (chebyshevCombination n α)⟩

end NonVacuityWitness

end Papers.arxiv_2101_00325
